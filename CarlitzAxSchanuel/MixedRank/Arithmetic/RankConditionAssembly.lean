module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.PairVanishesTransfer
public import CarlitzAxSchanuel.MixedRank.Arithmetic.RowTensor
public import CarlitzAxSchanuel.MixedRank.Arithmetic.TopOperator
public import CarlitzAxSchanuel.MixedRank.Arithmetic.SeparationData
public import CarlitzAxSchanuel.MixedRank.Arithmetic.CanonicalLRBlock

@[expose] public section

set_option warningAsError false

/-!
# Conditional rank-condition assembly

From pair-tensor vanishing for the canonical annihilators `(L₀, R₀)` of `M = P + Q·blockOp`
at every block rank, derive pair-tensor vanishing for arbitrary kernel matrices `(L, R)` of
`M` at all retained ranks, together with the nonzero top operator `U^{r,bmax}`.
-/

namespace CarlitzAxSchanuel

open SkewSeries
open scoped TensorProduct

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {C : Type*} [Field C] {p : ℕ} [Fact p.Prime] [CharP C p] [PerfectRing C p]
  [Algebra (RatFunc Fq) C]

omit [Fact p.Prime] [CharP C p] [PerfectRing C p] in
/-- Every retained rank of a matrix `A` is a block rank of `B`. -/
lemma retainedRanks_subset_sepRanks (B : Blocks) {s : ℕ}
    (A : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p)) :
    retainedRanks B A ⊆ sepRanks B := by
  intro r hr
  rw [mem_retainedRanks_iff] at hr
  obtain ⟨i, j, hij, hj⟩ := hr
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hij⟩

/-- Conditional canonical-to-arbitrary pair-tensor transfer and nonzero top
operator `U^{r,bmax}`.  Assume the canonical annihilators `L₀, R₀` of `M = P + Q·blockOp`
represent every kernel of `M` up to a power of `τ`, and suppose the pair tensors of
`(L₀ Q·blockOp, R₀)` vanish over `kBlock C r` for every block rank `r`.  Then:
* the pair tensors of `(L Q·blockOp, R)` vanish for every retained rank of `LQ`;
* if `LQ ≠ 0`, some retained block carries a nonzero top operator `U^{r,bmax}`. -/
theorem pairVanishes_and_top_of_canonical
    (B : Blocks) {s : ℕ}
    (P : Matrix (Fin s) (Fin B.totalInputs) (SkewSeries C p))
    (Q : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p))
    (L : Matrix (Fin s) (Fin s) (SkewSeries C p))
    (R : Matrix (Fin B.totalInputs) (Fin B.totalInputs) (SkewSeries C p))
    (hL : L * (P + Q * blockOp (Fq := Fq) B C p) = 0)
    (hR : (P + Q * blockOp (Fq := Fq) B C p) * R = 0)
    (L₀ : Matrix (Fin s) (Fin s) (SkewSeries C p))
    (R₀ : Matrix (Fin B.totalInputs) (Fin B.totalInputs) (SkewSeries C p))
    (hLfac : ∀ L' : Matrix (Fin s) (Fin s) (SkewSeries C p),
      L' * (P + Q * blockOp (Fq := Fq) B C p) = 0 →
      ∃ (b : ℕ) (X : Matrix (Fin s) (Fin s) (SkewSeries C p)),
        (fun α ν => tau ^ b * L' α ν) = X * L₀)
    (hRfac : ∀ R' : Matrix (Fin B.totalInputs) (Fin B.totalInputs) (SkewSeries C p),
      (P + Q * blockOp (Fq := Fq) B C p) * R' = 0 →
      ∃ (b : ℕ) (Z : Matrix (Fin B.totalInputs) (Fin B.totalInputs) (SkewSeries C p)),
        (fun ν β => R' ν β * tau ^ b) = R₀ * Z)
    (hpair : ∀ r ∈ sepRanks B,
      PairVanishesSubfield (Fq := Fq) (C := C) (p := p) (r := r)
        (L₀ * Q * blockOp (Fq := Fq) B C p) R₀) :
    (∀ r ∈ retainedRanks B (L * Q),
      PairVanishesSubfield (Fq := Fq) (C := C) (p := p) (r := r)
        (L * Q * blockOp (Fq := Fq) B C p) R) ∧
    (L * Q ≠ 0 →
      ∃ (i : Fin B.num), i ∈ retainedBlocks B (L * Q) ∧
        ∃ (α : Fin s) (ν : Fin (B.width i)),
          UrankTop (Fq := Fq) p B (L * Q) i (bmaxRank B (L * Q) (B.rank i)) α ν ≠ 0) := by
  classical
  refine ⟨?_, ?_⟩
  · intro r hr
    exact pairVanishes_block_general (Fq := Fq) (C := C) (p := p) B r Q L L₀ R R₀
      (hLfac L hL) (hRfac R hR)
      (hpair r (retainedRanks_subset_sepRanks B (L * Q) hr))
  · intro hLQ
    obtain ⟨i, j, α, ν, hne, hi, _, _⟩ :=
      lq_block_op_nontrivial B (L * Q) hLQ
    refine ⟨i, hi, ?_⟩
    obtain ⟨α', ν', htop⟩ := (exists_UrankTop_bmax_ne_zero (Fq := Fq) p B (L * Q) i hi).1
    exact ⟨α', ν', htop⟩


/-! ### Conditional row extraction

From the block-restricted top pair tensors of `(U^{r,bmax}, B_r R)` over `kBlock C r` and the
nonvanishing of `U^{r,bmax}`, extracts a nonzero row over `kBlock C r` supported in
the block and killing `R`.  The corresponding `SkewSeries.const` row lies in `blockRows`, and
with the row-span hypothesis of `exists_LR` this gives the `RankCondition` conclusion. -/

/-- The block top operator `U^{r,b}` as a matrix `s × width_i`: column `ν` is `U^{r,b}_{·,ν}`. -/
noncomputable def blockTop (p : ℕ) (B : Blocks) {s : ℕ}
    (A : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p)) (i : Fin B.num) (b : ℕ) :
    Matrix (Fin s) (Fin (B.width i)) (SkewSeries C p) :=
  fun α ν => UrankTop (Fq := Fq) p B A i b α ν

/-- Restriction of the rows of `R` to the input block `i` (`B_r R`). -/
noncomputable def blockRestrict (B : Blocks) {n' : ℕ}
    (R : Matrix (Fin B.totalInputs) (Fin n') (SkewSeries C p)) (i : Fin B.num) :
    Matrix (Fin (B.width i)) (Fin n') (SkewSeries C p) :=
  fun ν β => R (B.inputEquiv ⟨i, ν⟩) β

/-- Coefficient of a left constant multiple in a skew series. -/
lemma coeff_const_mul_left' {p : ℕ} [Fact p.Prime] (a : C) (Y : SkewSeries C p) (j : ℕ) :
    (SkewSeries.const (p := p) a * Y).coeff j = a * Y.coeff j := by
  rw [SkewSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
      (fun ij : ℕ × ℕ => (SkewSeries.const (p := p) a).coeff ij.1 *
        Y.coeff ij.2 ^ (p ^ ij.1))]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ j))]
  · simp [SkewSeries.const]
  · intro i hi hi0
    simp [SkewSeries.const, hi0]

/-- Conditional row extraction.  If the top pair tensors of
`(U^{r,bmax}, B_r R)` vanish over `kBlock C r` for a retained block `i`, then there is a
nonzero row `c` supported in block `i` with `kBlock C r` entries annihilating `R`. -/
theorem exists_blockRow_of_top_pairVanishes
    (B : Blocks) {p : ℕ} [Fact p.Prime] [CharP C p] [PerfectRing C p] {s : ℕ}
    (A : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p))
    (R : Matrix (Fin B.totalInputs) (Fin B.totalInputs) (SkewSeries C p))
    (i : Fin B.num) (hi : i ∈ retainedBlocks B A)
    (hpv : PairVanishesSubfield (Fq := Fq) (C := C) (p := p) (r := B.rank i)
      (blockTop (Fq := Fq) p B A i (bmaxRank B A (B.rank i)))
      (blockRestrict B R i)) :
    ∃ c : Fin B.totalInputs → C,
      c ≠ 0 ∧
      (∀ a : Blocks.InputIdx B, a.1 ≠ i → c (B.inputEquiv a) = 0) ∧
      (∀ a : Blocks.InputIdx B, a.1 = i →
        c (B.inputEquiv a) ∈ kBlock (Fq := Fq) C (B.rank i)) ∧
      (∀ β : Fin B.totalInputs,
        ∑ col : Fin B.totalInputs,
          SkewSeries.const (p := p) (c col) * R col β = 0) := by
  classical
  let r := B.rank i
  let A' := blockTop (Fq := Fq) p B A i (bmaxRank B A (B.rank i))
  let R' := blockRestrict B R i
  -- gives a nonzero top coefficient
  obtain ⟨α₀, ν₀, htop⟩ := (exists_UrankTop_bmax_ne_zero (Fq := Fq) p B A i hi).1
  have htop' : A' α₀ ν₀ ≠ 0 := htop
  have hcoeff : ∃ t : ℕ, (A' α₀ ν₀).coeff t ≠ 0 := by
    by_contra h
    push_neg at h
    apply htop'
    apply SkewSeries.coeff_injective
    funext t
    exact h t
  obtain ⟨t₀, ht₀⟩ := hcoeff
  let U : ℕ → Fin s → Fin (B.width i) → C := fun t α ν =>
    (iterateFrobeniusEquiv C p t).symm ((A' α ν).coeff t)
  let Rcoef : ℕ → Fin (B.width i) → Fin B.totalInputs → C := fun j ν β =>
    (R' ν β).coeff j
  have hU : ∃ t α ν, U t α ν ≠ 0 := by
    refine ⟨t₀, α₀, ν₀, ?_⟩
    intro hzero
    apply ht₀
    have := congrArg (iterateFrobeniusEquiv C p t₀) hzero
    rw [(iterateFrobeniusEquiv C p t₀).apply_symm_apply, map_zero] at this
    exact this
  have hpair : ∀ t j α β,
      (∑ ν, U t α ν ⊗ₜ[kBlock (Fq := Fq) C (B.rank i)] Rcoef j ν β :
        C ⊗[kBlock (Fq := Fq) C (B.rank i)] C) = 0 := by
    intro t j α β
    have h := hpv t j α β
    simpa [U, Rcoef, PairVanishesSubfield, PairVanishesOver, A', R', blockTop,
      blockRestrict] using h
  letI : Algebra (kBlock (Fq := Fq) C (B.rank i)) C :=
    Subfield.toAlgebra (kBlock (Fq := Fq) C (B.rank i))
  obtain ⟨ci, hci_ne, hkill⟩ :=
    exists_kBlockRow_of_tensor (Fq := Fq) (C := C) (r := B.rank i) U Rcoef hU hpair
  -- extend `ci` by zero outside block `i`
  let cIdx : Blocks.InputIdx B → C := fun a =>
    if h : a.1 = i then
      algebraMap (kBlock (Fq := Fq) C r) C (ci (Fin.cast (by rw [h]) a.2))
    else 0
  let cExt : Fin B.totalInputs → C := fun col => cIdx ((B.inputEquiv).symm col)
  have hc_ext_idx : ∀ a : Blocks.InputIdx B, cExt (B.inputEquiv a) = cIdx a := by
    intro a
    simp [cExt]
  have hc_zero : ∀ a : Blocks.InputIdx B, a.1 ≠ i → cExt (B.inputEquiv a) = 0 := by
    intro a ha
    rw [hc_ext_idx a]
    simp [cIdx, ha]
  have hc_mem : ∀ a : Blocks.InputIdx B, a.1 = i →
      cExt (B.inputEquiv a) ∈ kBlock (Fq := Fq) C r := by
    intro a ha
    rw [hc_ext_idx a]
    simp only [cIdx, dif_pos ha]
    change (ci (Fin.cast (by rw [ha]) a.2) : C) ∈ kBlock (Fq := Fq) C r
    exact (ci _).2
  have hc_ne : cExt ≠ 0 := by
    intro hzero
    apply hci_ne
    funext ν
    have hcol := congrFun hzero (B.inputEquiv ⟨i, ν⟩)
    rw [hc_ext_idx ⟨i, ν⟩] at hcol
    have hdiff : (⟨i, ν⟩ : Blocks.InputIdx B).1 = i := rfl
    simp only [cIdx, dif_pos hdiff] at hcol
    have hcast : Fin.cast (by rw [hdiff]) (⟨i, ν⟩ : Blocks.InputIdx B).2 = ν := by
      rfl
    rw [hcast] at hcol
    exact (algebraMap (kBlock (Fq := Fq) C r) C).injective (by simpa using hcol)
  have hkill_series : ∀ β : Fin B.totalInputs,
      ∑ col : Fin B.totalInputs,
        SkewSeries.const (p := p) (cExt col) * R col β = 0 := by
    intro β
    apply SkewSeries.coeff_injective
    funext j
    simp only [SkewSeries.coeff_zero]
    let cH : SkewSeries C p →+ C := ⟨⟨fun a => a.coeff j, rfl⟩, fun _ _ => rfl⟩
    have hsum_coeff : (∑ col : Fin B.totalInputs,
        SkewSeries.const (p := p) (cExt col) * R col β).coeff j =
        ∑ col : Fin B.totalInputs, cExt col * (R col β).coeff j := by
      have := map_sum cH (fun col => SkewSeries.const (p := p) (cExt col) * R col β)
        Finset.univ
      simp only [cH, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
      rw [this]
      refine Finset.sum_congr rfl fun col _ => ?_
      exact coeff_const_mul_left' (p := p) (cExt col) (R col β) j
    rw [hsum_coeff]
    have hreindex : ∑ col : Fin B.totalInputs, cExt col * (R col β).coeff j =
        ∑ a : Blocks.InputIdx B,
          cExt (B.inputEquiv a) * (R (B.inputEquiv a) β).coeff j := by
      rw [← Equiv.sum_comp (e := B.inputEquiv)
        (g := fun col : Fin B.totalInputs => cExt col * (R col β).coeff j)]
    rw [hreindex, Fintype.sum_sigma]
    have hsingle : (∑ k : Fin B.num, ∑ ν : Fin (B.width k),
        cExt (B.inputEquiv ⟨k, ν⟩) * (R (B.inputEquiv ⟨k, ν⟩) β).coeff j) =
        ∑ ν : Fin (B.width i),
          cExt (B.inputEquiv ⟨i, ν⟩) * (R (B.inputEquiv ⟨i, ν⟩) β).coeff j :=
      Finset.sum_eq_single i
        (fun k _ hki => by
          refine Finset.sum_eq_zero fun ν _ => ?_
          have hk : (⟨k, ν⟩ : Blocks.InputIdx B).1 ≠ i := fun h => hki h
          rw [hc_zero ⟨k, ν⟩ hk, zero_mul])
        (fun hnot => absurd (Finset.mem_univ i) hnot)
    rw [hsingle]
    rw [← hkill j β]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [hc_ext_idx ⟨i, ν⟩]
    have hdiff : (⟨i, ν⟩ : Blocks.InputIdx B).1 = i := rfl
    simp only [cIdx, dif_pos hdiff]
    have hcast : Fin.cast (by rw [hdiff]) (⟨i, ν⟩ : Blocks.InputIdx B).2 = ν := by
      rfl
    rw [hcast]
    rfl
  exact ⟨cExt, hc_ne, hc_zero, hc_mem, hkill_series⟩

/-- **Conclusion form.** With the row-span hypothesis of `exists_LR`, the extracted
row gives an exceptional row in `blockRows` lying in the row span of `M = P + Q·blockOp`. -/
theorem rankCondition_conclusion_of_top_pairVanishes
    (B : Blocks) {p : ℕ} [Fact p.Prime] [CharP C p] [PerfectRing C p] {s : ℕ}
    (P : Matrix (Fin s) (Fin B.totalInputs) (SkewSeries C p))
    (Q : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p))
    (A : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p))
    (R : Matrix (Fin B.totalInputs) (Fin B.totalInputs) (SkewSeries C p))
    (i : Fin B.num) (hi : i ∈ retainedBlocks B A)
    (hpv : PairVanishesSubfield (Fq := Fq) (C := C) (p := p) (r := B.rank i)
      (blockTop (Fq := Fq) p B A i (bmaxRank B A (B.rank i)))
      (blockRestrict B R i))
    (hrow : ∀ c : Fin B.totalInputs → C,
      (∀ β : Fin B.totalInputs,
        ∑ col : Fin B.totalInputs,
          SkewSeries.const (p := p) (c col) * R col β = 0) →
      (fun j => ι (SkewSeries.const (p := p) (c j))) ∈
        Submodule.span (SkewLaurent C p)
          (Set.range (fun i : Fin s => fun j =>
            ι ((P + Q * blockOp (Fq := Fq) B C p) i j)))) :
    ∃ c ∈ blockRows (Fq := Fq) B C,
      (fun j => ι (SkewSeries.const (p := p) (c j))) ∈
        Submodule.span (SkewLaurent C p)
          (Set.range (fun i : Fin s => fun j =>
            ι ((P + Q * blockOp (Fq := Fq) B C p) i j))) := by
  obtain ⟨c, hc_ne, hzero, hmem, hkill⟩ :=
    exists_blockRow_of_top_pairVanishes (Fq := Fq) (C := C) (p := p) B A R i hi hpv
  refine ⟨c, ⟨hc_ne, i, fun a => ⟨hzero a, hmem a⟩⟩, hrow c hkill⟩

/-! ### Instantiating inside the `RankCondition` route

Given canonical annihilators `(L₀, R₀)` of `M = P + Q·blockOp` factoring arbitrary `(L, R)` up
to powers of `τ`, the nonzero product `L * Q ≠ 0` forces `L₀ * Q ≠ 0`.  By block retention, `L₀ * Q` has a retained block `i`.  Top-operator pair vanishing for `(L₀ * Q, R₀)` at
`i` yields a nonzero `kBlock C (B.rank i)`-row `c` supported in block `i` annihilating `R₀`, which automatically annihilates `R` by right factorization `R τ^{b'} = R₀ Z`.  For
algebraic polynomial `P, Q`, `exists_canonical_LR_block_pairVanishes` supplies the
canonical pair `(L₀, R₀)` and its top-operator pair vanishing. -/

omit [PerfectRing C p] in
/-- Right-cancellation of `τ^b` in `SkewSeries C p`. -/
lemma eq_zero_of_mul_tau_pow_eq_zero
    {a : SkewSeries C p} {b : ℕ} (h : a * (tau ^ b : SkewSeries C p) = 0) : a = 0 := by
  apply SkewSeries.coeff_injective
  funext n
  have h1 := (SkewSeries.coeff_mul_tau_pow a b n).1
  rw [h, SkewSeries.coeff_zero] at h1
  exact h1.symm

omit [PerfectRing C p] in
/-- Left-cancellation of `τ^b` in `SkewSeries C p` over a field of char `p`. -/
lemma eq_zero_of_tau_pow_mul_eq_zero
    {a : SkewSeries C p} {b : ℕ} (h : (tau ^ b : SkewSeries C p) * a = 0) : a = 0 := by
  rw [SkewSeries.tau_pow_mul] at h
  have h0 : frobTwist b a = 0 := eq_zero_of_mul_tau_pow_eq_zero h
  apply SkewSeries.coeff_injective
  funext n
  have h1 : (frobTwist b a).coeff n = a.coeff n ^ (p ^ b) := rfl
  rw [h0, SkewSeries.coeff_zero] at h1
  exact eq_zero_of_pow_eq_zero h1.symm

omit [PerfectRing C p] in
/-- If `τ^b * L = X * L₀` and `L * Q ≠ 0`, then `L₀ * Q ≠ 0`. -/
lemma mul_Q_ne_zero_of_fac
    (B : Blocks) {s : ℕ}
    (Q : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p))
    (L L₀ : Matrix (Fin s) (Fin s) (SkewSeries C p))
    (hLfac : ∃ (b : ℕ) (X : Matrix (Fin s) (Fin s) (SkewSeries C p)),
      (fun α ν => tau ^ b * L α ν) = X * L₀)
    (hLQ : L * Q ≠ 0) :
    L₀ * Q ≠ 0 := by
  intro hzero
  obtain ⟨b, X, hXb⟩ := hLfac
  apply hLQ
  apply Matrix.ext
  intro α ν
  have hmul : (fun α ν => tau ^ b * ((L * Q) α ν)) = X * (L₀ * Q) := by
    have e1 : X * (L₀ * Q) = (X * L₀) * Q := by rw [← Matrix.mul_assoc]
    rw [e1, ← hXb]
    have e2 : (fun α ν => tau ^ b * L α ν) =
        Matrix.diagonal (fun _ : Fin s => (tau ^ b : SkewSeries C p)) * L := by
      funext α' ν'
      simp [Matrix.diagonal_mul]
    rw [e2, Matrix.mul_assoc]
    funext α' ν'
    simp [Matrix.diagonal_mul]
  have hentry : tau ^ b * ((L * Q) α ν) = 0 := by
    have := congrFun (congrFun hmul α) ν
    rw [hzero, Matrix.mul_zero] at this
    exact this
  exact eq_zero_of_tau_pow_mul_eq_zero hentry

omit [PerfectRing C p] in
/-- A constant row annihilating `R₀` also annihilates `R` whenever `R * τ^{b'} = R₀ * Z`. -/
lemma row_kill_of_right_fac
    (B : Blocks)
    (R R₀ : Matrix (Fin B.totalInputs) (Fin B.totalInputs) (SkewSeries C p))
    (hRfac : ∃ (b' : ℕ) (Z : Matrix (Fin B.totalInputs) (Fin B.totalInputs) (SkewSeries C p)),
      (fun ν β => R ν β * tau ^ b') = R₀ * Z)
    (c : Fin B.totalInputs → C)
    (hkill₀ : ∀ β : Fin B.totalInputs,
      ∑ col : Fin B.totalInputs, SkewSeries.const (p := p) (c col) * R₀ col β = 0) :
    ∀ β : Fin B.totalInputs,
      ∑ col : Fin B.totalInputs, SkewSeries.const (p := p) (c col) * R col β = 0 := by
  obtain ⟨b', Z, hZb⟩ := hRfac
  intro β
  apply eq_zero_of_mul_tau_pow_eq_zero (b := b')
  rw [Finset.sum_mul]
  calc ∑ col : Fin B.totalInputs, SkewSeries.const (p := p) (c col) * R col β * tau ^ b'
      = ∑ col : Fin B.totalInputs, SkewSeries.const (p := p) (c col) * (R col β * tau ^ b') := by
          refine Finset.sum_congr rfl fun col _ => mul_assoc _ _ _
    _ = ∑ col : Fin B.totalInputs, SkewSeries.const (p := p) (c col) * (R₀ * Z) col β := by
          refine Finset.sum_congr rfl fun col _ => ?_
          rw [show R col β * tau ^ b' = (R₀ * Z) col β from congrFun (congrFun hZb col) β]
    _ = ∑ col : Fin B.totalInputs, ∑ γ : Fin B.totalInputs,
          SkewSeries.const (p := p) (c col) * (R₀ col γ * Z γ β) := by
          refine Finset.sum_congr rfl fun col _ => ?_
          rw [Matrix.mul_apply, Finset.mul_sum]
    _ = ∑ γ : Fin B.totalInputs, ∑ col : Fin B.totalInputs,
          (SkewSeries.const (p := p) (c col) * R₀ col γ) * Z γ β := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun col _ =>
            (mul_assoc _ _ _).symm
    _ = ∑ γ : Fin B.totalInputs,
          (∑ col : Fin B.totalInputs, SkewSeries.const (p := p) (c col) * R₀ col γ) * Z γ β := by
          refine Finset.sum_congr rfl fun γ _ => (Finset.sum_mul _ _ _).symm
    _ = 0 := by
          refine Finset.sum_eq_zero fun γ _ => ?_
          rw [hkill₀ γ, zero_mul]

/-- **Canonical top-operator instantiation.** If canonical annihilators `(L₀, R₀)`
factor `(L, R)` up to powers of `τ`, `L * Q ≠ 0`, and the top-operator pair tensors of
`(L₀ * Q, R₀)` vanish for every retained block of `L₀ * Q`, then there is a nonzero
`blockRows` row annihilating `R` (and hence lying in the row span of `M = P + Q·blockOp`
under `hrow`). -/
theorem block_row_of_canonical_top_pairVanishes
    (B : Blocks) {s : ℕ}
    (P : Matrix (Fin s) (Fin B.totalInputs) (SkewSeries C p))
    (Q : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p))
    (L L₀ : Matrix (Fin s) (Fin s) (SkewSeries C p))
    (R R₀ : Matrix (Fin B.totalInputs) (Fin B.totalInputs) (SkewSeries C p))
    (hLQ : L * Q ≠ 0)
    (hLfac : ∃ (b : ℕ) (X : Matrix (Fin s) (Fin s) (SkewSeries C p)),
      (fun α ν => tau ^ b * L α ν) = X * L₀)
    (hRfac : ∃ (b' : ℕ) (Z : Matrix (Fin B.totalInputs) (Fin B.totalInputs) (SkewSeries C p)),
      (fun ν β => R ν β * tau ^ b') = R₀ * Z)
    (hpv : ∀ i ∈ retainedBlocks B (L₀ * Q),
      PairVanishesSubfield (Fq := Fq) (C := C) (p := p) (r := B.rank i)
        (blockTop (Fq := Fq) p B (L₀ * Q) i (bmaxRank B (L₀ * Q) (B.rank i)))
        (blockRestrict B R₀ i))
    (hrow : ∀ c : Fin B.totalInputs → C,
      (∀ β : Fin B.totalInputs,
        ∑ col : Fin B.totalInputs,
          SkewSeries.const (p := p) (c col) * R col β = 0) →
      (fun j => ι (SkewSeries.const (p := p) (c j))) ∈
        Submodule.span (SkewLaurent C p)
          (Set.range (fun i : Fin s => fun j =>
            ι ((P + Q * blockOp (Fq := Fq) B C p) i j)))) :
    ∃ c ∈ blockRows (Fq := Fq) B C,
      (fun j => ι (SkewSeries.const (p := p) (c j))) ∈
        Submodule.span (SkewLaurent C p)
          (Set.range (fun i : Fin s => fun j =>
            ι ((P + Q * blockOp (Fq := Fq) B C p) i j))) := by
  have hL₀Q : L₀ * Q ≠ 0 := mul_Q_ne_zero_of_fac B Q L L₀ hLfac hLQ
  obtain ⟨i, _, _, _, _, hi, _, _⟩ := lq_block_op_nontrivial B (L₀ * Q) hL₀Q
  obtain ⟨c, hc_ne, hzero, hmem, hkill₀⟩ :=
    exists_blockRow_of_top_pairVanishes (Fq := Fq) (C := C) (p := p) B (L₀ * Q) R₀ i hi
      (hpv i hi)
  have hkill : ∀ β : Fin B.totalInputs,
      ∑ col : Fin B.totalInputs, SkewSeries.const (p := p) (c col) * R col β = 0 :=
    row_kill_of_right_fac B R R₀ hRfac c hkill₀
  exact ⟨c, ⟨hc_ne, i, fun a => ⟨hzero a, hmem a⟩⟩, hrow c hkill⟩

/-- **Algebraic `RankCondition` assembly.** For polynomial matrices `P, Q`
with coefficients algebraic over `k = F_q(θ)` giving `D`-independent rows `[P Q]` and
`D`-dependent `M = P + Q·blockOp`, `exists_canonical_LR_block_pairVanishes` combined
with `block_row_of_canonical_top_pairVanishes` yields a member of `blockRows` in the left
`D`-span of `M`.  The only open dependency is (`pairVanishes_multi_of_truncIntegral_of_cofinalCount`). -/
theorem carlitz_blockRankCondition_alg_of_cofinalCount
    (B : Blocks) [IsAlgClosed C] (f : ℕ) (hp : p = ringChar Fq)
    (hf : Fintype.card Fq = p ^ f)
    (hCofinal : CarlitzAxSchanuel.Arithmetic.FrobeniusCountCofinalAll Fq)
    {s : ℕ}
    (P : Matrix (Fin s) (Fin B.totalInputs) (SkewSeries C p))
    (Q : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p))
    (hP : ∀ i j, (P i j).IsPoly) (hQ : ∀ i j, (Q i j).IsPoly)
    (hPa : ∀ i j t, IsAlgebraic (RatFunc Fq) ((P i j).coeff t))
    (hQa : ∀ i j t, IsAlgebraic (RatFunc Fq) ((Q i j).coeff t))
    (hind : LinearIndependent (SkewLaurent C p)
      (fun i : Fin s => Sum.elim (fun j => ι (P i j)) (fun j => ι (Q i j))))
    (hdep : ¬ LinearIndependent (SkewLaurent C p)
      (fun i : Fin s => fun j => ι ((P + Q * blockOp (Fq := Fq) B C p) i j))) :
    ∃ c ∈ blockRows (Fq := Fq) B C,
      (fun j => ι (SkewSeries.const (p := p) (c j))) ∈
        Submodule.span (SkewLaurent C p)
          (Set.range (fun i : Fin s => fun j =>
            ι ((P + Q * blockOp (Fq := Fq) B C p) i j))) := by
  let F := blockOp (Fq := Fq) B C p
  let M := P + Q * F
  obtain ⟨L, R, hL0, hLM, hMR, hrow⟩ := exists_LR M hdep
  have hLQ : L * Q ≠ 0 := mul_Q_ne_zero P Q F hind L hL0 hLM
  obtain ⟨L₀, R₀, _, _, hLfac, hRfac, _, _, _, _, hpv⟩ :=
    exists_canonical_LR_block_pairVanishes (Fq := Fq) B C p f hp hf hCofinal P Q hP hQ hPa hQa
  exact block_row_of_canonical_top_pairVanishes (Fq := Fq) B P Q L L₀ R R₀ hLQ
    (hLfac L hLM) (hRfac R hMR) hpv hrow

end CarlitzAxSchanuel

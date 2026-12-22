module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.SpecializationBlock

@[expose] public section

set_option warningAsError false

set_option maxHeartbeats 1000000

/-!
# Pair-tensor-preserving specialization for `blockOp`

The specialization wrapper of (`mapped_kernel_truncIntegral_block`) maps arbitrary
kernel matrices of the block operator to algebraic kernel matrices with truncated
integrality.  This file adds the pair-tensor-preserving part: for a fixed base block rank
`r`, if `ψ` also fixes `kBlock C r` pointwise and is injective on the `kBlock C r`-spans of
the two coefficient lists of a nonzero pair tensor of `(L Q·blockOp, R)`, then the
coefficientwise image under `φ` (agreeing with `ψ` on a root-closed subring `R`) has the
same nonzero pair tensor over `kBlock C r`.  In addition, the images of `P` and `Q` are
polynomial with algebraic coefficients, ready for the algebraic-case separation theorem.
-/

namespace CarlitzAxSchanuel

open Polynomial CarlitzAxSchanuel.Arithmetic
open scoped TensorProduct

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- First factor `a_ν = (U_{α ν, i})^{p^{-i}}` of the pair tensor for `U = L Q·blockOp`
at `τ`-degree `i₀`. -/
noncomputable def pairFirst (C : Type*) [Field C] [Algebra (RatFunc Fq) C]
    (p : ℕ) [Fact p.Prime] [CharP C p] [PerfectRing C p] (B : Blocks) {s : ℕ}
    (L : Matrix (Fin s) (Fin s) (SkewSeries C p))
    (Q : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p))
    (i₀ : ℕ) (α : Fin s) (ν : Fin B.totalInputs) : C :=
  (iterateFrobeniusEquiv C p i₀).symm
    (((L * Q * blockOp (Fq := Fq) B C p) α ν).coeff i₀)

/-- Second factor `b_ν = (R_{ν β})_{j₀}` of the pair tensor at `τ`-degree `j₀`. -/
noncomputable def pairSecond (C : Type*) [Field C] [Algebra (RatFunc Fq) C]
    (p : ℕ) (B : Blocks)
    (R : Matrix (Fin B.totalInputs) (Fin B.totalInputs) (SkewSeries C p))
    (j₀ : ℕ) (β : Fin B.totalInputs) (ν : Fin B.totalInputs) : C :=
  (R ν β).coeff j₀

/-- **Over an arbitrary base field.** Injective linear maps on the two spans keep a
tensor nonzero. -/
theorem tensor_ne_zero_of_injective_subfield {k : Type*} [Field k]
    {K : Type*} [Field K] [Algebra k K] {r : ℕ} (a b : Fin r → K)
    (φ₁ : Submodule.span k (Set.range a) →ₗ[k] K)
    (φ₂ : Submodule.span k (Set.range b) →ₗ[k] K)
    (h₁ : Function.Injective φ₁) (h₂ : Function.Injective φ₂)
    (hne : (∑ ν, a ν ⊗ₜ[k] b ν : K ⊗[k] K) ≠ 0) :
    (∑ ν, φ₁ ⟨a ν, Submodule.subset_span ⟨ν, rfl⟩⟩ ⊗ₜ[k]
      φ₂ ⟨b ν, Submodule.subset_span ⟨ν, rfl⟩⟩ : K ⊗[k] K) ≠ 0 := by
  let V₁ := Submodule.span k (Set.range a)
  let V₂ := Submodule.span k (Set.range b)
  let w : V₁ ⊗[k] V₂ :=
    ∑ ν, (⟨a ν, Submodule.subset_span ⟨ν, rfl⟩⟩ : V₁) ⊗ₜ[k]
      (⟨b ν, Submodule.subset_span ⟨ν, rfl⟩⟩ : V₂)
  have hw : TensorProduct.map V₁.subtype V₂.subtype w = ∑ ν, a ν ⊗ₜ[k] b ν := by
    simp [w, map_sum]
  have hw0 : w ≠ 0 := by
    intro h0
    apply hne
    rw [← hw, h0, map_zero]
  have hinj := TensorProduct.map_injective_of_flat_flat φ₁ φ₂ h₁ h₂
  have hmap : TensorProduct.map φ₁ φ₂ w =
      ∑ ν, φ₁ ⟨a ν, Submodule.subset_span ⟨ν, rfl⟩⟩ ⊗ₜ[k]
        φ₂ ⟨b ν, Submodule.subset_span ⟨ν, rfl⟩⟩ := by
    simp [w, map_sum]
  rw [← hmap]
  intro h0
  exact hw0 (hinj (h0.trans (map_zero _).symm))

variable {C : Type*} [Field C] {p : ℕ} [Fact p.Prime] [CharP C p] [PerfectRing C p]
  [Algebra (RatFunc Fq) C]

/-- A subring closed under `p`-th roots is closed under `p^k`-th roots. -/
lemma mem_of_pow_mem_of_rootClosed (R : Subring C) (hRroot : ∀ x : C, x ^ p ∈ R → x ∈ R) :
    ∀ (k : ℕ) {x : C}, x ^ (p ^ k) ∈ R → x ∈ R := by
  intro k
  induction k with
  | zero =>
      intro x hx
      simpa using hx
  | succ k ih =>
      intro x hx
      apply hRroot
      have hp : p ^ (k + 1) = p * p ^ k := by rw [pow_succ']
      rw [hp, pow_mul] at hx
      exact ih hx

/-- The coercion of a finite sum in a subring is the sum of the coerced terms. -/
lemma subring_sum_coe (R : Subring C) {ι : Type*} (s : Finset ι) (f : ι → R) :
    ((∑ i ∈ s, f i : R) : C) = ∑ i ∈ s, (f i : C) :=
  map_sum (Subring.subtype R) f s

/-- Pair-tensor-preserving specialization wrapper for `blockOp`.  Hypotheses are
the explicit coefficient-map hypotheses together with: `ψ` fixes the base subfield
`kBlock C r` pointwise, and the relation hypotheses `hrelA`, `hrelB` state that `ψ` induces
injective maps on the `kBlock C r`-spans of the two coefficient lists.  The conclusion is the
mapped kernel pair with truncated integrality, algebraic polynomial images of `P, Q`, and the
nonzero mapped pair tensor over `kBlock C r`. -/
theorem mapped_pairTensor_nonzero_block
    (B : Blocks) (p f : ℕ) [Fact p.Prime] [CharP C p] [PerfectRing C p]
    (hp : p = ringChar Fq) (hf : Fintype.card Fq = p ^ f)
    {r : ℕ} {s : ℕ}
    (P : Matrix (Fin s) (Fin B.totalInputs) (SkewSeries C p))
    (Q : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p))
    (hP : ∀ i j, (P i j).IsPoly) (hQ : ∀ i j, (Q i j).IsPoly)
    (L : Matrix (Fin s) (Fin s) (SkewSeries C p))
    (R : Matrix (Fin B.totalInputs) (Fin B.totalInputs) (SkewSeries C p))
    (hL : L * (P + Q * blockOp (Fq := Fq) B C p) = 0)
    (hR : (P + Q * blockOp (Fq := Fq) B C p) * R = 0)
    (hLc : CoeffControlled (Fq := Fq) (P + Q * blockOp (Fq := Fq) B C p) L)
    (hRc : CoeffControlled (Fq := Fq) (P + Q * blockOp (Fq := Fq) B C p) R)
    (Rsub : Subring C) (hRroot : ∀ x : C, x ^ p ∈ Rsub → x ∈ Rsub)
    (ψ : Rsub →+* C)
    (hk : ∀ c : RatFunc Fq, ∃ h : algebraMap (RatFunc Fq) C c ∈ Rsub,
      ψ ⟨algebraMap (RatFunc Fq) C c, h⟩ = algebraMap (RatFunc Fq) C c)
    (halg : ∀ x : Rsub, IsAlgebraic (RatFunc Fq) (ψ x))
    (hPcoef : ∀ i j t, (P i j).coeff t ∈ Rsub)
    (hQcoef : ∀ i j t, (Q i j).coeff t ∈ Rsub)
    (hcoefL : ∀ i j t, (L i j).coeff t ∈ Rsub)
    (hcoefR : ∀ i j t, (R i j).coeff t ∈ Rsub)
    (hS : ∀ x : C, (∃ k : ℕ, x ^ (p ^ k) ∈
        IntermediateField.adjoin (RatFunc Fq) {y : C | ∃ i j t,
          y = ((P + Q * blockOp (Fq := Fq) B C p) i j).coeff t}) → x ∈ Rsub)
    (φ : C → C) (hφ : ∀ x : Rsub, φ x = ψ x)
    (hk_le : ∀ x ∈ kBlock (Fq := Fq) C r, x ∈ Rsub)
    (hψ_k : ∀ (x : C) (hx : x ∈ kBlock (Fq := Fq) C r),
      ψ ⟨x, hk_le x hx⟩ = x)
    (i₀ j₀ : ℕ) (α : Fin s) (β : Fin B.totalInputs)
    (hne : (∑ ν : Fin B.totalInputs,
      pairFirst (Fq := Fq) C p B L Q i₀ α ν ⊗ₜ[kBlock (Fq := Fq) C r]
        pairSecond (Fq := Fq) C p B R j₀ β ν :
        C ⊗[kBlock (Fq := Fq) C r] C) ≠ 0)
    (hrelA : ∀ c : Fin B.totalInputs → kBlock (Fq := Fq) C r,
      (∑ ν, algebraMap (kBlock (Fq := Fq) C r) C (c ν) *
          φ (pairFirst (Fq := Fq) C p B L Q i₀ α ν) = 0) →
      (∑ ν, algebraMap (kBlock (Fq := Fq) C r) C (c ν) *
          pairFirst (Fq := Fq) C p B L Q i₀ α ν = 0))
    (hrelB : ∀ c : Fin B.totalInputs → kBlock (Fq := Fq) C r,
      (∑ ν, algebraMap (kBlock (Fq := Fq) C r) C (c ν) *
          φ (pairSecond (Fq := Fq) C p B R j₀ β ν) = 0) →
      (∑ ν, algebraMap (kBlock (Fq := Fq) C r) C (c ν) *
          pairSecond (Fq := Fq) C p B R j₀ β ν = 0)) :
    (mapSeriesMatrix (p := p) φ L *
        (mapSeriesMatrix (p := p) φ P +
          mapSeriesMatrix (p := p) φ Q * blockOp (Fq := Fq) B C p) = 0 ∧
      (mapSeriesMatrix (p := p) φ P +
          mapSeriesMatrix (p := p) φ Q * blockOp (Fq := Fq) B C p) *
          mapSeriesMatrix (p := p) φ R = 0 ∧
      TruncIntegral (Fq := Fq) f (mapSeriesMatrix (p := p) φ L) ∧
      TruncIntegral (Fq := Fq) f (mapSeriesMatrix (p := p) φ R) ∧
      (∀ i j, (mapSeriesMatrix (p := p) φ P i j).IsPoly) ∧
      (∀ i j, (mapSeriesMatrix (p := p) φ Q i j).IsPoly) ∧
      (∀ i j t, IsAlgebraic (RatFunc Fq) ((mapSeriesMatrix (p := p) φ P i j).coeff t)) ∧
      (∀ i j t, IsAlgebraic (RatFunc Fq) ((mapSeriesMatrix (p := p) φ Q i j).coeff t)) ∧
      (∑ ν : Fin B.totalInputs,
        (iterateFrobeniusEquiv C p i₀).symm
          (((mapSeriesMatrix (p := p) φ L * mapSeriesMatrix (p := p) φ Q *
              blockOp (Fq := Fq) B C p) α ν).coeff i₀) ⊗ₜ[kBlock (Fq := Fq) C r]
          (mapSeriesMatrix (p := p) φ R ν β).coeff j₀ :
        C ⊗[kBlock (Fq := Fq) C r] C) ≠ 0) := by
  classical
  -- kernel equations and truncated integrality from 
  obtain ⟨hkerL, hkerR, htrL, htrR⟩ :=
    mapped_kernel_truncIntegral_block (Fq := Fq) (K := C) hp B f hf P Q hP hQ L R
      hL hR hLc hRc Rsub hRroot ψ hk halg hPcoef hQcoef hcoefL hcoefR hS φ hφ
  -- block operator coefficients are mapped by `φ` to themselves
  have hF_R : ∀ row col t, (blockOp (Fq := Fq) B C p row col).coeff t ∈ Rsub := by
    intro row col t
    rw [blockOp_apply]
    split_ifs with hcol
    · have hcoeff : (expRankOp (Fq := Fq) C p (B.rank ((B.outputEquiv).symm row).1)
          ((B.outputEquiv).symm row).2.1).coeff t =
          algebraMap (RatFunc Fq) C (expRankCoeff (Fq := Fq)
            (B.rank ((B.outputEquiv).symm row).1) ((B.outputEquiv).symm row).2.1 (p ^ t)) := by
        rw [expRankOp_coeff]
      rw [hcoeff]
      exact (hk _).choose
    · rw [SkewSeries.coeff_zero]
      exact Rsub.zero_mem
  have hFfix : ∀ row col t (h : (blockOp (Fq := Fq) B C p row col).coeff t ∈ Rsub),
      ψ ⟨(blockOp (Fq := Fq) B C p row col).coeff t, h⟩ =
        (blockOp (Fq := Fq) B C p row col).coeff t := by
    intro row col t h
    by_cases hcol : col = B.inputEquiv
        (⟨((B.outputEquiv).symm row).1, ((B.outputEquiv).symm row).2.2⟩ : Blocks.InputIdx B)
    · have hcoeff : (blockOp (Fq := Fq) B C p row col).coeff t =
          algebraMap (RatFunc Fq) C (expRankCoeff (Fq := Fq)
            (B.rank ((B.outputEquiv).symm row).1) ((B.outputEquiv).symm row).2.1 (p ^ t)) := by
        rw [blockOp_apply]
        simp only [hcol, if_true, expRankOp_coeff]
      obtain ⟨hR, hψ⟩ := hk (expRankCoeff (Fq := Fq)
        (B.rank ((B.outputEquiv).symm row).1) ((B.outputEquiv).symm row).2.1 (p ^ t))
      have e : (⟨(blockOp (Fq := Fq) B C p row col).coeff t, h⟩ : Rsub) =
          ⟨algebraMap (RatFunc Fq) C (expRankCoeff (Fq := Fq)
            (B.rank ((B.outputEquiv).symm row).1) ((B.outputEquiv).symm row).2.1 (p ^ t)),
            hR⟩ := Subtype.ext hcoeff
      rw [e, hψ, hcoeff]
    · have hzero : (blockOp (Fq := Fq) B C p row col).coeff t = 0 := by
        rw [blockOp_apply]
        simp only [hcol, if_false]
        rfl
      have e : (⟨(blockOp (Fq := Fq) B C p row col).coeff t, h⟩ : Rsub) = 0 :=
        Subtype.ext hzero
      rw [e, map_zero, hzero]
  have hmpF : mapSeriesMatrix (p := p) φ (blockOp (Fq := Fq) B C p) =
      blockOp (Fq := Fq) B C p := by
    apply Matrix.ext
    intro row col
    apply SkewSeries.coeff_injective
    funext t
    change φ ((blockOp (Fq := Fq) B C p row col).coeff t) =
      (blockOp (Fq := Fq) B C p row col).coeff t
    rw [hφ ⟨_, hF_R row col t⟩, hFfix row col t (hF_R row col t)]
  -- coefficient membership in `Rsub` for matrix products
  have coeffMatrixMul_R : ∀ {a b c : ℕ} (X : Matrix (Fin a) (Fin b) (SkewSeries C p))
      (Y : Matrix (Fin b) (Fin c) (SkewSeries C p)),
      (∀ i j t, (X i j).coeff t ∈ Rsub) → (∀ i j t, (Y i j).coeff t ∈ Rsub) →
      ∀ i j t, ((X * Y) i j).coeff t ∈ Rsub := by
    intro a b c X Y hX hY i j t
    have hsum : ((X * Y) i j).coeff t =
        ∑ k : Fin b, (X i k * Y k j).coeff t := by
      rw [Matrix.mul_apply]
      let cH : SkewSeries C p →+ C := ⟨⟨fun a => a.coeff t, rfl⟩, fun x y => rfl⟩
      exact map_sum cH (fun k => X i k * Y k j) Finset.univ
    rw [hsum]
    refine Subring.sum_mem Rsub fun k _ => ?_
    rw [SkewSeries.coeff_mul]
    refine Subring.sum_mem Rsub fun x _ => ?_
    exact Rsub.mul_mem (hX i k x.1) (Rsub.pow_mem (hY k j x.2) _)
  have hQb_R : ∀ i j t, ((Q * blockOp (Fq := Fq) B C p) i j).coeff t ∈ Rsub :=
    coeffMatrixMul_R Q (blockOp (Fq := Fq) B C p) hQcoef hF_R
  have hLQ_R : ∀ i j t, ((L * Q) i j).coeff t ∈ Rsub :=
    coeffMatrixMul_R L Q hcoefL hQcoef
  have hU_R : ∀ i j t, ((L * Q * blockOp (Fq := Fq) B C p) i j).coeff t ∈ Rsub :=
    coeffMatrixMul_R (L * Q) (blockOp (Fq := Fq) B C p) hLQ_R hF_R
  -- the mapped product equals the product of mapped matrices
  have hU_img : mapSeriesMatrix (p := p) φ (L * Q * blockOp (Fq := Fq) B C p) =
      mapSeriesMatrix (p := p) φ L * mapSeriesMatrix (p := p) φ Q *
        blockOp (Fq := Fq) B C p := by
    have h1 : mapSeriesMatrix (p := p) φ (L * Q * blockOp (Fq := Fq) B C p) =
        mapSeriesMatrix (p := p) φ (L * Q) *
          mapSeriesMatrix (p := p) φ (blockOp (Fq := Fq) B C p) :=
      map_mul_of_subring (p := p) Rsub ψ φ hφ (L * Q) (blockOp (Fq := Fq) B C p)
        hLQ_R hF_R
    have h2 : mapSeriesMatrix (p := p) φ (L * Q) =
        mapSeriesMatrix (p := p) φ L * mapSeriesMatrix (p := p) φ Q :=
      map_mul_of_subring (p := p) Rsub ψ φ hφ L Q hcoefL hQcoef
    rw [h1, h2, hmpF]
  -- coefficient map for the first factor
  have htermA : ∀ ν : Fin B.totalInputs,
      ((mapSeriesMatrix (p := p) φ L * mapSeriesMatrix (p := p) φ Q *
          blockOp (Fq := Fq) B C p) α ν).coeff i₀ =
        φ (((L * Q * blockOp (Fq := Fq) B C p) α ν).coeff i₀) := by
    intro ν
    rw [← hU_img]
    rfl
  -- images of the pair factors
  let a : Fin B.totalInputs → C := fun ν =>
    pairFirst (Fq := Fq) C p B L Q i₀ α ν
  let b : Fin B.totalInputs → C := fun ν =>
    pairSecond (Fq := Fq) C p B R j₀ β ν
  have ha_mem : ∀ ν : Fin B.totalInputs, a ν ∈ Rsub := by
    intro ν
    apply mem_of_pow_mem_of_rootClosed (p := p) Rsub hRroot i₀
    have h1 := (iterateFrobeniusEquiv C p i₀).apply_symm_apply
      (((L * Q * blockOp (Fq := Fq) B C p) α ν).coeff i₀)
    rw [iterateFrobeniusEquiv_def] at h1
    have h2 : (a ν) ^ (p ^ i₀) =
        ((L * Q * blockOp (Fq := Fq) B C p) α ν).coeff i₀ := h1
    rw [h2]
    exact hU_R α ν i₀
  have hb_mem : ∀ ν : Fin B.totalInputs, b ν ∈ Rsub := fun ν => hcoefR ν β j₀
  have hφa : ∀ ν : Fin B.totalInputs,
      (iterateFrobeniusEquiv C p i₀).symm
        (((mapSeriesMatrix (p := p) φ L * mapSeriesMatrix (p := p) φ Q *
            blockOp (Fq := Fq) B C p) α ν).coeff i₀) = φ (a ν) := by
    intro ν
    rw [htermA ν]
    have hu : ((L * Q * blockOp (Fq := Fq) B C p) α ν).coeff i₀ = (a ν) ^ (p ^ i₀) := by
      have h := (iterateFrobeniusEquiv C p i₀).apply_symm_apply
        (((L * Q * blockOp (Fq := Fq) B C p) α ν).coeff i₀)
      rw [iterateFrobeniusEquiv_def] at h
      exact h.symm
    have hφa_pow : φ (((L * Q * blockOp (Fq := Fq) B C p) α ν).coeff i₀) =
        (iterateFrobeniusEquiv C p i₀) (φ (a ν)) := by
      rw [hu]
      have hpow : φ ((a ν) ^ (p ^ i₀)) = (φ (a ν)) ^ (p ^ i₀) := by
        have hR := ha_mem ν
        have e : (⟨(a ν) ^ (p ^ i₀), Rsub.pow_mem hR _⟩ : Rsub) =
            (⟨a ν, hR⟩ : Rsub) ^ (p ^ i₀) := Subtype.ext rfl
        rw [hφ ⟨(a ν) ^ (p ^ i₀), Rsub.pow_mem hR _⟩, e, map_pow,
          ← hφ ⟨a ν, hR⟩]
      rw [hpow, iterateFrobeniusEquiv_def]
    rw [hφa_pow, RingEquiv.symm_apply_apply]
  have hφb : ∀ ν : Fin B.totalInputs,
      (mapSeriesMatrix (p := p) φ R ν β).coeff j₀ = φ (b ν) := fun ν => rfl
  -- algebraic polynomial images of `P, Q`
  have hφ_zero : φ 0 = 0 := by
    have h : φ ((0 : Rsub) : C) = ψ 0 := hφ 0
    rw [map_zero] at h
    simpa using h
  have hφ_alg : ∀ x ∈ Rsub, IsAlgebraic (RatFunc Fq) (φ x) := by
    intro x hx
    rw [hφ ⟨x, hx⟩]
    exact halg ⟨x, hx⟩
  have hmpP_poly : ∀ i j, (mapSeriesMatrix (p := p) φ P i j).IsPoly := by
    intro i j
    obtain ⟨DP, hDP⟩ := hP i j
    refine ⟨DP, fun t ht => ?_⟩
    change φ ((P i j).coeff t) = 0
    rw [hDP t ht, hφ_zero]
  have hmpQ_poly : ∀ i j, (mapSeriesMatrix (p := p) φ Q i j).IsPoly := by
    intro i j
    obtain ⟨DQ, hDQ⟩ := hQ i j
    refine ⟨DQ, fun t ht => ?_⟩
    change φ ((Q i j).coeff t) = 0
    rw [hDQ t ht, hφ_zero]
  have hmpP_alg : ∀ i j t,
      IsAlgebraic (RatFunc Fq) ((mapSeriesMatrix (p := p) φ P i j).coeff t) := by
    intro i j t
    exact hφ_alg _ (hPcoef i j t)
  have hmpQ_alg : ∀ i j t,
      IsAlgebraic (RatFunc Fq) ((mapSeriesMatrix (p := p) φ Q i j).coeff t) := by
    intro i j t
    exact hφ_alg _ (hQcoef i j t)
  -- injective linear maps induced by `ψ` on the two `kBlock C r`-spans
  let k := kBlock (Fq := Fq) C r
  have hVA_R : ∀ x ∈ Submodule.span k (Set.range a), x ∈ Rsub := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨ν, rfl⟩ := hy
        exact ha_mem ν
    | zero => exact Rsub.zero_mem
    | add u v _ _ hu hv => exact Rsub.add_mem hu hv
    | smul c u _ hu =>
        have hcR : algebraMap k C c ∈ Rsub := hk_le c.1 c.2
        have : (c • u : C) = algebraMap k C c * u := by rw [Algebra.smul_def]
        rw [this]
        exact Rsub.mul_mem hcR hu
  have hVB_R : ∀ x ∈ Submodule.span k (Set.range b), x ∈ Rsub := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨ν, rfl⟩ := hy
        exact hb_mem ν
    | zero => exact Rsub.zero_mem
    | add u v _ _ hu hv => exact Rsub.add_mem hu hv
    | smul c u _ hu =>
        have hcR : algebraMap k C c ∈ Rsub := hk_le c.1 c.2
        have : (c • u : C) = algebraMap k C c * u := by rw [Algebra.smul_def]
        rw [this]
        exact Rsub.mul_mem hcR hu
  let φ₁ : Submodule.span k (Set.range a) →ₗ[k] C :=
    { toFun := fun x => ψ ⟨x.1, hVA_R x.1 x.2⟩
      map_add' := by
        intro x y
        have hxy : (⟨((x + y : Submodule.span k (Set.range a)) : C),
            hVA_R _ (x + y).2⟩ : Rsub) =
            ⟨x.1, hVA_R _ x.2⟩ + ⟨y.1, hVA_R _ y.2⟩ := Subtype.ext rfl
        rw [hxy, map_add]
      map_smul' := by
        intro c x
        have hcR : algebraMap k C c ∈ Rsub := hk_le c.1 c.2
        have hsm : (⟨((c • x : Submodule.span k (Set.range a)) : C),
            hVA_R _ (c • x).2⟩ : Rsub) =
            ⟨algebraMap k C c, hcR⟩ * ⟨x.1, hVA_R _ x.2⟩ := by
          apply Subtype.ext
          show ((c • x : Submodule.span k (Set.range a)) : C) = algebraMap k C c * x.1
          rw [Submodule.coe_smul, Algebra.smul_def]
        rw [hsm, map_mul, Algebra.smul_def]
        have hfix : ψ ⟨algebraMap k C c, hcR⟩ = algebraMap k C c := by
          have he : (⟨algebraMap k C c, hcR⟩ : Rsub) =
              ⟨c.1, hk_le c.1 c.2⟩ := Subtype.ext rfl
          rw [he, hψ_k c.1 c.2]
          rfl
        rw [hfix]
        simp }
  let φ₂ : Submodule.span k (Set.range b) →ₗ[k] C :=
    { toFun := fun x => ψ ⟨x.1, hVB_R x.1 x.2⟩
      map_add' := by
        intro x y
        have hxy : (⟨((x + y : Submodule.span k (Set.range b)) : C),
            hVB_R _ (x + y).2⟩ : Rsub) =
            ⟨x.1, hVB_R _ x.2⟩ + ⟨y.1, hVB_R _ y.2⟩ := Subtype.ext rfl
        rw [hxy, map_add]
      map_smul' := by
        intro c x
        have hcR : algebraMap k C c ∈ Rsub := hk_le c.1 c.2
        have hsm : (⟨((c • x : Submodule.span k (Set.range b)) : C),
            hVB_R _ (c • x).2⟩ : Rsub) =
            ⟨algebraMap k C c, hcR⟩ * ⟨x.1, hVB_R _ x.2⟩ := by
          apply Subtype.ext
          show ((c • x : Submodule.span k (Set.range b)) : C) = algebraMap k C c * x.1
          rw [Submodule.coe_smul, Algebra.smul_def]
        rw [hsm, map_mul, Algebra.smul_def]
        have hfix : ψ ⟨algebraMap k C c, hcR⟩ = algebraMap k C c := by
          have he : (⟨algebraMap k C c, hcR⟩ : Rsub) =
              ⟨c.1, hk_le c.1 c.2⟩ := Subtype.ext rfl
          rw [he, hψ_k c.1 c.2]
          rfl
        rw [hfix]
        simp }
  have hVA_inj : ∀ (z : C) (hz : z ∈ Submodule.span k (Set.range a)),
      ψ ⟨z, hVA_R z hz⟩ = 0 → z = 0 := by
    intro z hz h0
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hz
    have hz_eq : (⟨z, hVA_R z hz⟩ : Rsub) =
        ∑ ν : Fin B.totalInputs,
          (⟨algebraMap k C (c ν), hk_le (c ν).1 (c ν).2⟩ : Rsub) *
            ⟨a ν, ha_mem ν⟩ := by
      apply Subtype.ext
      rw [subring_sum_coe]
      simp only [Subring.coe_mul]
      change z = ∑ ν, algebraMap k C (c ν) * a ν
      rw [← hc]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Algebra.smul_def]
    have hsum0 : (∑ ν : Fin B.totalInputs,
        algebraMap k C (c ν) * φ (a ν)) = 0 := by
      rw [hz_eq, map_sum] at h0
      have hterm : ∀ ν : Fin B.totalInputs,
          ψ ((⟨algebraMap k C (c ν), hk_le (c ν).1 (c ν).2⟩ : Rsub) * ⟨a ν, ha_mem ν⟩) =
            algebraMap k C (c ν) * φ (a ν) := by
        intro ν
        rw [map_mul]
        have hfix : ψ ⟨algebraMap k C (c ν), hk_le (c ν).1 (c ν).2⟩ =
            algebraMap k C (c ν) := by
          have he : (⟨algebraMap k C (c ν), hk_le (c ν).1 (c ν).2⟩ : Rsub) =
              ⟨(c ν).1, hk_le (c ν).1 (c ν).2⟩ := Subtype.ext rfl
          rw [he, hψ_k (c ν).1 (c ν).2]
          rfl
        rw [hfix, ← hφ ⟨a ν, ha_mem ν⟩]
      rw [← h0]
      exact Finset.sum_congr rfl fun ν _ => (hterm ν).symm
    have hzrel := hrelA c hsum0
    rw [← hc]
    rw [show (∑ ν : Fin B.totalInputs, c ν • a ν) =
        ∑ ν : Fin B.totalInputs, algebraMap k C (c ν) * a ν by
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Algebra.smul_def]]
    exact hzrel
  have hVB_inj : ∀ (z : C) (hz : z ∈ Submodule.span k (Set.range b)),
      ψ ⟨z, hVB_R z hz⟩ = 0 → z = 0 := by
    intro z hz h0
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hz
    have hz_eq : (⟨z, hVB_R z hz⟩ : Rsub) =
        ∑ ν : Fin B.totalInputs,
          (⟨algebraMap k C (c ν), hk_le (c ν).1 (c ν).2⟩ : Rsub) *
            ⟨b ν, hb_mem ν⟩ := by
      apply Subtype.ext
      rw [subring_sum_coe]
      simp only [Subring.coe_mul]
      change z = ∑ ν, algebraMap k C (c ν) * b ν
      rw [← hc]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Algebra.smul_def]
    have hsum0 : (∑ ν : Fin B.totalInputs,
        algebraMap k C (c ν) * φ (b ν)) = 0 := by
      rw [hz_eq, map_sum] at h0
      have hterm : ∀ ν : Fin B.totalInputs,
          ψ ((⟨algebraMap k C (c ν), hk_le (c ν).1 (c ν).2⟩ : Rsub) * ⟨b ν, hb_mem ν⟩) =
            algebraMap k C (c ν) * φ (b ν) := by
        intro ν
        rw [map_mul]
        have hfix : ψ ⟨algebraMap k C (c ν), hk_le (c ν).1 (c ν).2⟩ =
            algebraMap k C (c ν) := by
          have he : (⟨algebraMap k C (c ν), hk_le (c ν).1 (c ν).2⟩ : Rsub) =
              ⟨(c ν).1, hk_le (c ν).1 (c ν).2⟩ := Subtype.ext rfl
          rw [he, hψ_k (c ν).1 (c ν).2]
          rfl
        rw [hfix, ← hφ ⟨b ν, hb_mem ν⟩]
      rw [← h0]
      exact Finset.sum_congr rfl fun ν _ => (hterm ν).symm
    have hzrel := hrelB c hsum0
    rw [← hc]
    rw [show (∑ ν : Fin B.totalInputs, c ν • b ν) =
        ∑ ν : Fin B.totalInputs, algebraMap k C (c ν) * b ν by
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Algebra.smul_def]]
    exact hzrel
  have hφ₁_inj : Function.Injective φ₁ := by
    intro x y hxy
    have hdiff : φ₁ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hval : ((x - y : Submodule.span k (Set.range a)) : C) = 0 :=
      hVA_inj _ (x - y).2 hdiff
    exact sub_eq_zero.mp (Subtype.ext hval)
  have hφ₂_inj : Function.Injective φ₂ := by
    intro x y hxy
    have hdiff : φ₂ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hval : ((x - y : Submodule.span k (Set.range b)) : C) = 0 :=
      hVB_inj _ (x - y).2 hdiff
    exact sub_eq_zero.mp (Subtype.ext hval)
  have hφ₁_apply : ∀ ν : Fin B.totalInputs,
      φ₁ ⟨a ν, Submodule.subset_span ⟨ν, rfl⟩⟩ = φ (a ν) := by
    intro ν
    change ψ ⟨a ν, hVA_R (a ν) (Submodule.subset_span ⟨ν, rfl⟩)⟩ = φ (a ν)
    have he : (⟨a ν, hVA_R (a ν) (Submodule.subset_span ⟨ν, rfl⟩)⟩ : Rsub) =
        ⟨a ν, ha_mem ν⟩ := Subtype.ext rfl
    rw [he, ← hφ ⟨a ν, ha_mem ν⟩]
  have hφ₂_apply : ∀ ν : Fin B.totalInputs,
      φ₂ ⟨b ν, Submodule.subset_span ⟨ν, rfl⟩⟩ = φ (b ν) := by
    intro ν
    change ψ ⟨b ν, hVB_R (b ν) (Submodule.subset_span ⟨ν, rfl⟩)⟩ = φ (b ν)
    have he : (⟨b ν, hVB_R (b ν) (Submodule.subset_span ⟨ν, rfl⟩)⟩ : Rsub) =
        ⟨b ν, hb_mem ν⟩ := Subtype.ext rfl
    rw [he, ← hφ ⟨b ν, hb_mem ν⟩]
  have hne_pres : (∑ ν : Fin B.totalInputs,
      φ₁ ⟨a ν, Submodule.subset_span ⟨ν, rfl⟩⟩ ⊗ₜ[k]
        φ₂ ⟨b ν, Submodule.subset_span ⟨ν, rfl⟩⟩ :
      C ⊗[k] C) ≠ 0 :=
    tensor_ne_zero_of_injective_subfield (k := k) a b φ₁ φ₂ hφ₁_inj hφ₂_inj hne
  have htarget_eq : (∑ ν : Fin B.totalInputs,
      (iterateFrobeniusEquiv C p i₀).symm
        (((mapSeriesMatrix (p := p) φ L * mapSeriesMatrix (p := p) φ Q *
            blockOp (Fq := Fq) B C p) α ν).coeff i₀) ⊗ₜ[k]
        (mapSeriesMatrix (p := p) φ R ν β).coeff j₀ : C ⊗[k] C) =
      (∑ ν : Fin B.totalInputs,
        φ₁ ⟨a ν, Submodule.subset_span ⟨ν, rfl⟩⟩ ⊗ₜ[k]
          φ₂ ⟨b ν, Submodule.subset_span ⟨ν, rfl⟩⟩ : C ⊗[k] C) := by
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [hφa ν, hφb ν, hφ₁_apply ν, hφ₂_apply ν]
  refine ⟨hkerL, hkerR, htrL, htrR, hmpP_poly, hmpQ_poly, hmpP_alg, hmpQ_alg, ?_⟩
  rw [htarget_eq]
  exact hne_pres

end CarlitzAxSchanuel

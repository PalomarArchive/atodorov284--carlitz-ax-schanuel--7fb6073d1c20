module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.ControlledTruncation
public import CarlitzAxSchanuel.MixedRank.Arithmetic.SeparationData
public import CarlitzAxSchanuel.MixedRank.Arithmetic.PairVanishes
public import CarlitzAxSchanuel.MixedRank.Arithmetic.SeparationPack

@[expose] public section

set_option warningAsError false

/-!
# Canonical annihilators for the block operator

For `M = P + Q · blockOp B C p` with polynomial skew-series matrices `P, Q` whose
coefficients are algebraic over `k = F_q(θ)`, the canonical-annihilator theorem
`exists_canonical_LR` produces `L₀, R₀` solving `L₀ M = 0`, `M R₀ = 0`, factoring every
annihilator up to a power of `τ`, and coefficient-controlled by `M`.

We prove the block-operator analogue of the truncated integrality transfer: control by `P + Q · blockOp` yields `TruncIntegral f`, using the coefficient
integrality of `blockOpTrunc` below `f * N` and the truncation agreement.
Consequently `L₀` and `R₀` are both `CoeffControlled` by `M` and `TruncIntegral f`.
-/

namespace CarlitzAxSchanuel

open Polynomial CarlitzAxSchanuel.Arithmetic SkewSeries

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- Coefficients of `P + Q · blockOp` are algebraic over `k = F_q(θ)` when those of `P, Q` are. -/
theorem isAlgebraic_coeff_blockM (B : Blocks) (C : Type*) [Field C] [Algebra (RatFunc Fq) C]
    (p : ℕ) {s : ℕ} (P : Matrix (Fin s) (Fin B.totalInputs) (SkewSeries C p))
    (Q : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p))
    (hPa : ∀ i j t, IsAlgebraic (RatFunc Fq) ((P i j).coeff t))
    (hQa : ∀ i j t, IsAlgebraic (RatFunc Fq) ((Q i j).coeff t))
    (i : Fin s) (j : Fin B.totalInputs) (t : ℕ) :
    IsAlgebraic (RatFunc Fq) (((P + Q * blockOp (Fq := Fq) B C p) i j).coeff t) := by
  rw [← mem_algebraicClosure_iff]
  have hF : ∀ (ν : Fin B.totalOutputs) (u : ℕ),
      IsAlgebraic (RatFunc Fq) ((blockOp (Fq := Fq) B C p ν j).coeff u) :=
    fun ν u => isAlgebraic_coeff_blockOp (Fq := Fq) B C p ν j u
  have hadd : ((P + Q * blockOp (Fq := Fq) B C p) i j).coeff t =
      (P i j).coeff t + ∑ ν, ((Q i ν * blockOp (Fq := Fq) B C p ν j).coeff t) := by
    show (P i j + (Q * blockOp (Fq := Fq) B C p) i j).coeff t = _
    rw [SkewSeries.coeff_add, Matrix.mul_apply]
    congr 1
    let cH : SkewSeries C p →+ C := ⟨⟨fun a => a.coeff t, rfl⟩, fun a b => rfl⟩
    exact map_sum cH (fun ν => Q i ν * blockOp (Fq := Fq) B C p ν j) Finset.univ
  rw [hadd]
  refine add_mem ((mem_algebraicClosure_iff).mpr (hPa _ _ _)) (sum_mem fun ν _ => ?_)
  rw [SkewSeries.coeff_mul]
  refine sum_mem fun x _ => ?_
  exact mul_mem ((mem_algebraicClosure_iff).mpr (hQa i ν _))
    (pow_mem ((mem_algebraicClosure_iff).mpr (hF ν _)) _)

/-- If `X` is coefficient-controlled by
`M = P + Q · blockOp` with `P, Q` polynomial skew series with algebraic coefficients, then
`X` is `TruncIntegral f`.  The proof follows `truncIntegral_of_controlled`: the
integral-away subring at a prime `π` of degree `N` contains the pivot data `S` for large
`N`, the coefficients of `P, Q` for large `N`, and the coefficients of `blockOp` below
`f * N` (via the truncation agreement ), hence the coefficients of `M` below
`f * N`; control then puts the coefficients of `X` below `f * N - (c + 1)` in that
subring. -/
theorem truncIntegral_of_controlled_blockOp_M
    (B : Blocks) (C : Type*) [Field C] [Algebra (RatFunc Fq) C]
    (p f : ℕ) [Fact p.Prime] [CharP C p] (hp : p = ringChar Fq)
    (hf : Fintype.card Fq = p ^ f)
    {s : ℕ} (P : Matrix (Fin s) (Fin B.totalInputs) (SkewSeries C p))
    (Q : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p))
    (hP : ∀ i j, (P i j).IsPoly) (hQ : ∀ i j, (Q i j).IsPoly)
    (hPa : ∀ i j t, IsAlgebraic (RatFunc Fq) ((P i j).coeff t))
    (hQa : ∀ i j t, IsAlgebraic (RatFunc Fq) ((Q i j).coeff t))
    {a b : ℕ} (X : Matrix (Fin a) (Fin b) (SkewSeries C p))
    (hX : CoeffControlled (Fq := Fq)
      (P + Q * blockOp (Fq := Fq) B C p) X) :
    TruncIntegral (Fq := Fq) f X := by
  classical
  obtain ⟨c, S, hS, hctrl⟩ := hX
  -- the pivot data are algebraic
  have hSalg : ∀ x ∈ S, IsAlgebraic (RatFunc Fq) x := by
    intro x hx
    obtain ⟨k, hk⟩ := hS x hx
    have hle : IntermediateField.adjoin (RatFunc Fq)
        {y : C | ∃ i j t, y = ((P + Q * blockOp (Fq := Fq) B C p) i j).coeff t} ≤
        algebraicClosure (RatFunc Fq) C := by
      rw [IntermediateField.adjoin_le_iff]
      rintro y ⟨i, j, t, rfl⟩
      exact (mem_algebraicClosure_iff).mpr
        (isAlgebraic_coeff_blockM B C p P Q hPa hQa i j t)
    have h1 : IsAlgebraic (RatFunc Fq) (x ^ (p ^ k)) := (mem_algebraicClosure_iff).mp (hle hk)
    exact h1.of_pow (pow_pos (Fact.out : p.Prime).pos k)
  obtain ⟨N₁, hN₁⟩ := exists_N₀_finset (Fq := Fq) S hSalg
  have hP' := fun i j => exists_N₀_poly (Fq := Fq) (P i j) (hP i j) (hPa i j)
  have hQ' := fun i j => exists_N₀_poly (Fq := Fq) (Q i j) (hQ i j) (hQa i j)
  choose NP hNP using hP'
  choose NQ hNQ using hQ'
  refine ⟨c + 1, max N₁ (max (Finset.univ.sup fun ij : Fin s × Fin B.totalInputs => NP ij.1 ij.2)
      (Finset.univ.sup fun ij : Fin s × Fin B.totalOutputs => NQ ij.1 ij.2)), ?_⟩
  intro N hN π hm hi hdeg α β t ht
  subst hdeg
  have hN1 : N₁ ≤ π.natDegree := le_trans (le_max_left _ _) hN
  have hNP' : ∀ i j, NP i j ≤ π.natDegree := fun i j =>
    le_trans (le_trans (Finset.le_sup (f := fun ij : Fin s × Fin B.totalInputs => NP ij.1 ij.2)
      (Finset.mem_univ (i, j))) (le_trans (le_max_left _ _) (le_max_right _ _))) hN
  have hNQ' : ∀ i j, NQ i j ≤ π.natDegree := fun i j =>
    le_trans (le_trans (Finset.le_sup (f := fun ij : Fin s × Fin B.totalOutputs => NQ ij.1 ij.2)
      (Finset.mem_univ (i, j))) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
  obtain ⟨R, hR⟩ := exists_integralAwaySubring (Fq := Fq) (K := C) π hi
  -- every coefficient of `M` below `f * deg π` is integral away
  have hM : ∀ i j t', t' < f * π.natDegree →
      IntegralAway π (((P + Q * blockOp (Fq := Fq) B C p) i j).coeff t') := by
    intro i j t' ht'
    have hadd : ((P + Q * blockOp (Fq := Fq) B C p) i j).coeff t' =
        (P i j).coeff t' + ∑ ν, ((Q i ν * blockOp (Fq := Fq) B C p ν j).coeff t') := by
      show (P i j + (Q * blockOp (Fq := Fq) B C p) i j).coeff t' = _
      rw [SkewSeries.coeff_add, Matrix.mul_apply]
      congr 1
      let cH : SkewSeries C p →+ C := ⟨⟨fun a => a.coeff t', rfl⟩, fun a b => rfl⟩
      exact map_sum cH (fun ν => Q i ν * blockOp (Fq := Fq) B C p ν j) Finset.univ
    rw [hadd, ← hR]
    refine R.add_mem ((hR _).mpr (hNP i j π hi (hNP' i j) t')) (Subring.sum_mem R fun ν _ => ?_)
    rw [hR]
    refine integralAway_coeff_mul_aux (Fq := Fq) hi _ _ t' (fun u _ => hNQ i ν π hi (hNQ' i ν) u)
      (fun u hu => ?_)
    have hltpow : p ^ u < Fintype.card Fq ^ π.natDegree := by
      have hqN : Fintype.card Fq ^ π.natDegree = p ^ (f * π.natDegree) := by
        rw [hf, ← pow_mul]
      rw [hqN]
      exact Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by omega)
    rw [← blockOpTrunc_coeff_of_lt (Fq := Fq) B C p π.natDegree ν j u hltpow]
    exact integralAway_coeff_blockOpTrunc (Fq := Fq) B C p f π.natDegree hf hm hi rfl ν j u (by omega)
  have hroot : ∀ x : C, x ^ p ∈ R → x ∈ R := by
    intro x hx
    rw [hR] at hx ⊢
    have := IntegralAway.of_pow (Fq := Fq) (π := π) (x := x) (by simpa using hx)
    exact this
  have hSR : ∀ x ∈ S, x ∈ R := fun x hx => (hR x).mpr (hN₁ π hi hN1 x hx)
  have := hctrl R hroot hSR (t + 1) (fun i j t' ht' => (hR _).mpr (hM i j t' (by omega))) α β t
    (Nat.lt_succ_self t)
  exact (hR _).mp this

/-- **Canonical annihilators for `M = P + Q · blockOp`.**  For polynomial `P, Q` with
algebraic coefficients, `exists_canonical_LR` yields `L₀, R₀` with `L₀ M = 0`, `M R₀ = 0`,
factorization of every left/right annihilator up to a power of `τ`, coefficient control by
`M`, and truncated integrality `TruncIntegral f` for both `L₀` and `R₀`. -/
theorem exists_canonical_LR_block
    (B : Blocks) (C : Type*) [Field C] [Algebra (RatFunc Fq) C]
    (p f : ℕ) [Fact p.Prime] [CharP C p] [PerfectRing C p] (hp : p = ringChar Fq)
    (hf : Fintype.card Fq = p ^ f)
    {s : ℕ} (P : Matrix (Fin s) (Fin B.totalInputs) (SkewSeries C p))
    (Q : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p))
    (hP : ∀ i j, (P i j).IsPoly) (hQ : ∀ i j, (Q i j).IsPoly)
    (hPa : ∀ i j t, IsAlgebraic (RatFunc Fq) ((P i j).coeff t))
    (hQa : ∀ i j t, IsAlgebraic (RatFunc Fq) ((Q i j).coeff t)) :
    ∃ (L₀ : Matrix (Fin s) (Fin s) (SkewSeries C p))
      (R₀ : Matrix (Fin B.totalInputs) (Fin B.totalInputs) (SkewSeries C p)),
      L₀ * (P + Q * blockOp (Fq := Fq) B C p) = 0 ∧
      (P + Q * blockOp (Fq := Fq) B C p) * R₀ = 0 ∧
      (∀ L : Matrix (Fin s) (Fin s) (SkewSeries C p),
        L * (P + Q * blockOp (Fq := Fq) B C p) = 0 →
        ∃ (b : ℕ) (X : Matrix (Fin s) (Fin s) (SkewSeries C p)),
          (fun α ν => tau ^ b * L α ν) = X * L₀) ∧
      (∀ R : Matrix (Fin B.totalInputs) (Fin B.totalInputs) (SkewSeries C p),
        (P + Q * blockOp (Fq := Fq) B C p) * R = 0 →
        ∃ (b : ℕ) (Z : Matrix (Fin B.totalInputs) (Fin B.totalInputs) (SkewSeries C p)),
          (fun ν β => R ν β * tau ^ b) = R₀ * Z) ∧
      CoeffControlled (Fq := Fq) (P + Q * blockOp (Fq := Fq) B C p) L₀ ∧
      CoeffControlled (Fq := Fq) (P + Q * blockOp (Fq := Fq) B C p) R₀ ∧
      TruncIntegral (Fq := Fq) f L₀ ∧ TruncIntegral (Fq := Fq) f R₀ := by
  obtain ⟨L₀, R₀, h1, h2, h3, h4, hLc, hRc⟩ :=
    exists_canonical_LR (Fq := Fq) (K := C) (p := p)
      (P + Q * blockOp (Fq := Fq) B C p)
  exact ⟨L₀, R₀, h1, h2, h3, h4, hLc, hRc,
    truncIntegral_of_controlled_blockOp_M B C p f hp hf P Q hP hQ hPa hQa L₀ hLc,
    truncIntegral_of_controlled_blockOp_M B C p f hp hf P Q hP hQ hPa hQa R₀ hRc⟩


/-- Pair-tensor vanishing for the canonical annihilators of `M = P + Q · blockOp`.
Combines (`exists_canonical_LR_block`) with the interface
`pairVanishes_multi_of_truncIntegral_of_cofinalCount`: the canonical annihilators `L₀, R₀`
have vanishing top-operator pair tensors `U^{r,bmax}` paired with `B_r R₀` over `kBlock C r`
for every retained block of `L₀ * Q`. -/
theorem exists_canonical_LR_block_pairVanishes
    (B : Blocks) (C : Type*) [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (p f : ℕ) [Fact p.Prime] [CharP C p] (hp : p = ringChar Fq)
    (hf : Fintype.card Fq = p ^ f)
    (hCofinal : CarlitzAxSchanuel.Arithmetic.FrobeniusCountCofinalAll Fq)
    {s : ℕ} (P : Matrix (Fin s) (Fin B.totalInputs) (SkewSeries C p))
    (Q : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p))
    (hP : ∀ i j, (P i j).IsPoly) (hQ : ∀ i j, (Q i j).IsPoly)
    (hPa : ∀ i j t, IsAlgebraic (RatFunc Fq) ((P i j).coeff t))
    (hQa : ∀ i j t, IsAlgebraic (RatFunc Fq) ((Q i j).coeff t)) :
    ∃ (L₀ : Matrix (Fin s) (Fin s) (SkewSeries C p))
      (R₀ : Matrix (Fin B.totalInputs) (Fin B.totalInputs) (SkewSeries C p)),
      L₀ * (P + Q * blockOp (Fq := Fq) B C p) = 0 ∧
      (P + Q * blockOp (Fq := Fq) B C p) * R₀ = 0 ∧
      (∀ L : Matrix (Fin s) (Fin s) (SkewSeries C p),
        L * (P + Q * blockOp (Fq := Fq) B C p) = 0 →
        ∃ (b : ℕ) (X : Matrix (Fin s) (Fin s) (SkewSeries C p)),
          (fun α ν => tau ^ b * L α ν) = X * L₀) ∧
      (∀ R : Matrix (Fin B.totalInputs) (Fin B.totalInputs) (SkewSeries C p),
        (P + Q * blockOp (Fq := Fq) B C p) * R = 0 →
        ∃ (b : ℕ) (Z : Matrix (Fin B.totalInputs) (Fin B.totalInputs) (SkewSeries C p)),
          (fun ν β => R ν β * tau ^ b) = R₀ * Z) ∧
      CoeffControlled (Fq := Fq) (P + Q * blockOp (Fq := Fq) B C p) L₀ ∧
      CoeffControlled (Fq := Fq) (P + Q * blockOp (Fq := Fq) B C p) R₀ ∧
      TruncIntegral (Fq := Fq) f L₀ ∧ TruncIntegral (Fq := Fq) f R₀ ∧
      ∀ i ∈ retainedBlocks B (L₀ * Q),
        PairVanishesSubfield (Fq := Fq) (C := C) (p := p) (r := B.rank i)
          (fun α ν => UrankTop (Fq := Fq) p B (L₀ * Q) i
            (bmaxRank B (L₀ * Q) (B.rank i)) α ν)
          (fun ν β => R₀ (B.inputEquiv ⟨i, ν⟩) β) := by
  classical
  haveI : PerfectRing C p := IsAlgClosed.perfectRing C p
  obtain ⟨L₀, R₀, h1, h2, h3, h4, hLc, hRc, htrL, htrR⟩ :=
    exists_canonical_LR_block (Fq := Fq) B C p f hp hf P Q hP hQ hPa hQa
  refine ⟨L₀, R₀, h1, h2, h3, h4, hLc, hRc, htrL, htrR, ?_⟩
  exact pairVanishes_multi_of_truncIntegral_of_cofinalCount (Fq := Fq) (K := C) (p := p)
    hCofinal hp B f hf P Q hP hQ hPa hQa L₀ R₀ h1 h2 htrL htrR

/-- Canonical annihilator pair-vanishing assembly for `M = P + Q·blockOp` under
the cofinal Chebotarev count (alias/wrapper of `exists_canonical_LR_block_pairVanishes`). -/
theorem exists_canonical_LR_pairVanishes_block_of_cofinalCount
    (B : Blocks) (C : Type*) [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (p f : ℕ) [Fact p.Prime] [CharP C p] (hp : p = ringChar Fq)
    (hf : Fintype.card Fq = p ^ f)
    (hCofinal : CarlitzAxSchanuel.Arithmetic.FrobeniusCountCofinalAll Fq)
    {s : ℕ} (P : Matrix (Fin s) (Fin B.totalInputs) (SkewSeries C p))
    (Q : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p))
    (hP : ∀ i j, (P i j).IsPoly) (hQ : ∀ i j, (Q i j).IsPoly)
    (hPa : ∀ i j t, IsAlgebraic (RatFunc Fq) ((P i j).coeff t))
    (hQa : ∀ i j t, IsAlgebraic (RatFunc Fq) ((Q i j).coeff t)) :
    ∃ (L₀ : Matrix (Fin s) (Fin s) (SkewSeries C p))
      (R₀ : Matrix (Fin B.totalInputs) (Fin B.totalInputs) (SkewSeries C p)),
      L₀ * (P + Q * blockOp (Fq := Fq) B C p) = 0 ∧
      (P + Q * blockOp (Fq := Fq) B C p) * R₀ = 0 ∧
      (∀ L : Matrix (Fin s) (Fin s) (SkewSeries C p),
        L * (P + Q * blockOp (Fq := Fq) B C p) = 0 →
        ∃ (b : ℕ) (X : Matrix (Fin s) (Fin s) (SkewSeries C p)),
          (fun α ν => tau ^ b * L α ν) = X * L₀) ∧
      (∀ R : Matrix (Fin B.totalInputs) (Fin B.totalInputs) (SkewSeries C p),
        (P + Q * blockOp (Fq := Fq) B C p) * R = 0 →
        ∃ (b : ℕ) (Z : Matrix (Fin B.totalInputs) (Fin B.totalInputs) (SkewSeries C p)),
          (fun ν β => R ν β * tau ^ b) = R₀ * Z) ∧
      CoeffControlled (Fq := Fq) (P + Q * blockOp (Fq := Fq) B C p) L₀ ∧
      CoeffControlled (Fq := Fq) (P + Q * blockOp (Fq := Fq) B C p) R₀ ∧
      TruncIntegral (Fq := Fq) f L₀ ∧ TruncIntegral (Fq := Fq) f R₀ ∧
      ∀ i ∈ retainedBlocks B (L₀ * Q),
        PairVanishesSubfield (Fq := Fq) (C := C) (p := p) (r := B.rank i)
          (fun α ν => UrankTop (Fq := Fq) p B (L₀ * Q) i
            (bmaxRank B (L₀ * Q) (B.rank i)) α ν)
          (fun ν β => R₀ (B.inputEquiv ⟨i, ν⟩) β) :=
  exists_canonical_LR_block_pairVanishes (Fq := Fq) B C p f hp hf hCofinal
    P Q hP hQ hPa hQa


end CarlitzAxSchanuel

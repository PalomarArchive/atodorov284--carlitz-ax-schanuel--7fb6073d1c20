module

public import CarlitzAxSchanuel.MixedRank.RankFactorial
public import CarlitzAxSchanuel.Arithmetic.RankCondition

@[expose] public section

set_option warningAsError false

set_option maxHeartbeats 1000000

/-!
#: coefficientwise maps for the block operator

Coefficient facts for `expRankOp` and `blockOp` needed by the specialization argument
(generalized to blocks):

* `isAlgebraic_coeff_expRankOp`, `isAlgebraic_coeff_blockOp`: every coefficient of the
  block operator lies in the algebraic closure of `k = F_q(θ)`.
* `mapCoeff_expRankOp`, `mapCoeff_blockOp_apply`, `mapCoeff_blockOp`: a `k`-algebra map of
  coefficient fields commutes with `SkewSeries.mapCoeff` on `expRankOp` and `blockOp`.
* Coefficientwise API for `SkewSeries.mapCoeff`: composition, identity, injectivity, and
  behaviour on constants and coefficients, giving the specialization-compatible facts.
-/

namespace CarlitzAxSchanuel



variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-! ### Coefficientwise map API for skew series -/

section MapCoeff

variable {p : ℕ}

/-- Coefficient formula for `SkewSeries.mapCoeff`. -/
@[simp] theorem SkewSeries.mapCoeff_coeff {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (a : SkewSeries A p) (t : ℕ) :
    (SkewSeries.mapCoeff φ a).coeff t = φ (a.coeff t) := rfl

/-- `SkewSeries.mapCoeff` fixes the zero series. -/
@[simp] theorem SkewSeries.mapCoeff_zero {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) : SkewSeries.mapCoeff (p := p) φ 0 = 0 := by
  ext t
  simp [SkewSeries.mapCoeff]

/-- `SkewSeries.mapCoeff` is additive. -/
theorem SkewSeries.mapCoeff_add {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (a b : SkewSeries A p) :
    SkewSeries.mapCoeff φ (a + b) = SkewSeries.mapCoeff φ a + SkewSeries.mapCoeff φ b := by
  ext t
  simp [SkewSeries.mapCoeff]

/-- `SkewSeries.mapCoeff` is compatible with composition of coefficient ring maps. -/
theorem SkewSeries.mapCoeff_comp {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (φ : A →+* B) (ψ : B →+* C) (a : SkewSeries A p) :
    SkewSeries.mapCoeff ψ (SkewSeries.mapCoeff φ a) = SkewSeries.mapCoeff (ψ.comp φ) a := rfl

/-- `SkewSeries.mapCoeff` of the identity is the identity. -/
@[simp] theorem SkewSeries.mapCoeff_id {A : Type*} [CommRing A] (a : SkewSeries A p) :
    SkewSeries.mapCoeff (RingHom.id A) a = a := rfl

/-- An injective coefficient map induces an injective `SkewSeries.mapCoeff`. -/
theorem SkewSeries.mapCoeff_injective {A B : Type*} [CommRing A] [CommRing B]
    {φ : A →+* B} (hφ : Function.Injective φ) :
    Function.Injective (SkewSeries.mapCoeff (p := p) φ) := by
  intro a b hab
  apply SkewSeries.coeff_injective
  funext t
  exact hφ (congrArg (fun c : SkewSeries B p => c.coeff t) hab)

/-- `SkewSeries.mapCoeff` sends a constant series to the mapped constant. -/
theorem SkewSeries.mapCoeff_const {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (c : A) :
    SkewSeries.mapCoeff (p := p) φ (SkewSeries.const (p := p) c) =
      SkewSeries.const (p := p) (φ c) := by
  ext t
  by_cases h : t = 0 <;> simp [SkewSeries.mapCoeff, SkewSeries.const, h]

end MapCoeff

/-! ### Coefficients of `expRankOp` and `blockOp` -/

/-- Every coefficient of `expRankOp` is algebraic over `k = F_q(θ)`. -/
theorem isAlgebraic_coeff_expRankOp (C : Type*) [Field C] [Algebra (RatFunc Fq) C]
    (p r j t : ℕ) :
    IsAlgebraic (RatFunc Fq) ((expRankOp (Fq := Fq) C p r j).coeff t) := by
  rw [expRankOp_coeff]
  exact isAlgebraic_algebraMap _

/-- Entry formula for `blockOp`, with the output index written explicitly. -/
theorem blockOp_apply (B : Blocks) (C : Type*) [Field C] [Algebra (RatFunc Fq) C]
    (p : ℕ) (row : Fin B.totalOutputs) (col : Fin B.totalInputs) :
    blockOp (Fq := Fq) B C p row col =
      if col = B.inputEquiv
          (⟨((B.outputEquiv).symm row).1, ((B.outputEquiv).symm row).2.2⟩ :
            Blocks.InputIdx B) then
        expRankOp (Fq := Fq) C p (B.rank ((B.outputEquiv).symm row).1)
          ((B.outputEquiv).symm row).2.1
      else 0 := rfl

/-- Every coefficient of the block operator `blockOp B C p` is algebraic over
`k = F_q(θ)`. -/
theorem isAlgebraic_coeff_blockOp (B : Blocks) (C : Type*) [Field C] [Algebra (RatFunc Fq) C]
    (p : ℕ) (row : Fin B.totalOutputs) (col : Fin B.totalInputs) (t : ℕ) :
    IsAlgebraic (RatFunc Fq) ((blockOp (Fq := Fq) B C p row col).coeff t) := by
  classical
  rw [blockOp_apply]
  split_ifs with h
  · exact isAlgebraic_coeff_expRankOp C p (B.rank ((B.outputEquiv).symm row).1)
      ((B.outputEquiv).symm row).2.1 t
  · exact isAlgebraic_zero

/-- A `k`-algebra map of coefficient fields commutes with `SkewSeries.mapCoeff` on
`expRankOp`. -/
theorem mapCoeff_expRankOp {C D : Type*} [Field C] [Field D]
    [Algebra (RatFunc Fq) C] [Algebra (RatFunc Fq) D]
    (φ : C →ₐ[RatFunc Fq] D) (p r j : ℕ) :
    SkewSeries.mapCoeff (φ : C →+* D) (expRankOp (Fq := Fq) C p r j) =
      expRankOp (Fq := Fq) D p r j := by
  apply SkewSeries.coeff_injective
  funext t
  rw [SkewSeries.mapCoeff_coeff, expRankOp_coeff, expRankOp_coeff]
  exact AlgHom.commutes φ _

/-- A `k`-algebra map of coefficient fields commutes with `SkewSeries.mapCoeff` on
each entry of `blockOp`. -/
theorem mapCoeff_blockOp_apply {C D : Type*} [Field C] [Field D]
    [Algebra (RatFunc Fq) C] [Algebra (RatFunc Fq) D]
    (φ : C →ₐ[RatFunc Fq] D) (B : Blocks) (p : ℕ)
    (row : Fin B.totalOutputs) (col : Fin B.totalInputs) :
    SkewSeries.mapCoeff (φ : C →+* D) (blockOp (Fq := Fq) B C p row col) =
      blockOp (Fq := Fq) B D p row col := by
  classical
  unfold blockOp
  simp only [Matrix.of_apply]
  split_ifs with h
  · exact mapCoeff_expRankOp φ p _ _
  · exact SkewSeries.mapCoeff_zero (φ : C →+* D)

/-- A `k`-algebra map of coefficient fields commutes with `SkewSeries.mapCoeff` on the
whole block operator matrix. -/
theorem mapCoeff_blockOp {C D : Type*} [Field C] [Field D]
    [Algebra (RatFunc Fq) C] [Algebra (RatFunc Fq) D]
    (φ : C →ₐ[RatFunc Fq] D) (B : Blocks) (p : ℕ) :
    (blockOp (Fq := Fq) B C p).map (SkewSeries.mapCoeff (φ : C →+* D)) =
      blockOp (Fq := Fq) B D p := by
  apply Matrix.ext
  intro row col
  rw [Matrix.map_apply]
  exact mapCoeff_blockOp_apply φ B p row col

end CarlitzAxSchanuel

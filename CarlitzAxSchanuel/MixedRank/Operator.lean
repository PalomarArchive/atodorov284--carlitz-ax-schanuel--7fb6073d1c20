module

public import CarlitzAxSchanuel.MixedRank.Defs
public import CarlitzAxSchanuel.Skew.Basic

@[expose] public section

/-!
# Skew-series operators of the mixed-rank exponentials

The operator `expRankOp` of each series `E_{r,j}`, the block operator matrix `blockOp` of all
outputs against all inputs, and the set `blockRows` of exceptional rows (nonzero rows supported
in one block with coefficients in `k_r`). The rank condition is stated in terms of these.
-/

namespace CarlitzAxSchanuel

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- The skew-series operator of `E_{r,j}` over any coefficient field `C ⊇ k`. -/
noncomputable def expRankOp (C : Type*) [Field C] [Algebra (RatFunc Fq) C] (p r j : ℕ) :
    SkewSeries C p :=
  ⟨fun t => algebraMap (RatFunc Fq) C (expRankCoeff (Fq := Fq) r j (p ^ t))⟩

/-- The operator matrix of all outputs `E_{r,j}(u_{i,ν})` against all inputs. -/
noncomputable def blockOp (B : Blocks) (C : Type*) [Field C] [Algebra (RatFunc Fq) C] (p : ℕ) :
    Matrix (Fin B.totalOutputs) (Fin B.totalInputs) (SkewSeries C p) :=
  Matrix.of fun row col =>
    let o := (B.outputEquiv).symm row
    if col = B.inputEquiv (⟨o.1, o.2.2⟩ : Blocks.InputIdx B) then
      expRankOp (Fq := Fq) C p (B.rank o.1) o.2.1
    else 0

/-- The exceptional rows: nonzero rows supported in one block with coefficients in `k_r`. -/
def blockRows (B : Blocks) (C : Type*) [Field C] [Algebra (RatFunc Fq) C] :
    Set (Fin B.totalInputs → C) :=
  { c | c ≠ 0 ∧ ∃ i : Fin B.num, ∀ a : Blocks.InputIdx B,
      (a.1 ≠ i → c (B.inputEquiv a) = 0) ∧
      (a.1 = i → c (B.inputEquiv a) ∈ kBlock (Fq := Fq) C (B.rank i)) }

end CarlitzAxSchanuel

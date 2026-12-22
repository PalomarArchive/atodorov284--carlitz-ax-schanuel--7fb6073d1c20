module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.RankConditionAssembly
public import CarlitzAxSchanuel.MixedRank.Arithmetic.CanonicalLRBlock
public import CarlitzAxSchanuel.MixedRank.Arithmetic.ControlledSpecialization
public import CarlitzAxSchanuel.MixedRank.Interfaces

@[expose] public section

set_option warningAsError false

/-!
# Final block rank condition assembly

Generic assembly of the block rank condition from a controlled top-operator pair-vanishing
input.  It instantiates the canonical annihilators `exists_canonical_LR`, the nonzero-product
lemma `mul_Q_ne_zero` and the canonical row extraction
`block_row_of_canonical_top_pairVanishes`.
-/

namespace CarlitzAxSchanuel

open Polynomial CarlitzAxSchanuel.Arithmetic
open scoped TensorProduct

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- **Generic assembly.** If controlled kernel matrices for polynomial coprime
`[P Q]` have top-operator pair tensors vanishing over every retained block of `L*Q`, then the
block rank condition holds for `blockOp` and exceptional rows `blockRows`. -/
theorem carlitz_blockRankCondition_of_controlled_topPairVanishes
    (B : Blocks)
    {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (p : ℕ) [Fact p.Prime] [CharP C p] (hp : p = ringChar Fq)
    (hPV : ∀ {s : ℕ}
      (P : Matrix (Fin s) (Fin B.totalInputs) (SkewSeries C p))
      (Q : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p)),
      (∀ i j, (P i j).IsPoly) → (∀ i j, (Q i j).IsPoly) →
      ∀ (L : Matrix (Fin s) (Fin s) (SkewSeries C p))
        (R : Matrix (Fin B.totalInputs) (Fin B.totalInputs) (SkewSeries C p)),
        L * (P + Q * blockOp (Fq := Fq) B C p) = 0 →
        (P + Q * blockOp (Fq := Fq) B C p) * R = 0 →
        CoeffControlled (Fq := Fq) (P + Q * blockOp (Fq := Fq) B C p) L →
        CoeffControlled (Fq := Fq) (P + Q * blockOp (Fq := Fq) B C p) R →
        ∀ i ∈ retainedBlocks B (L * Q),
          PairVanishesSubfield (Fq := Fq) (C := C) (p := p) (r := B.rank i)
            (fun α ν => UrankTop (Fq := Fq) p B (L * Q) i
              (bmaxRank B (L * Q) (B.rank i)) α ν)
            (fun ν β => R (B.inputEquiv ⟨i, ν⟩) β)) :
    RankCondition (blockOp (Fq := Fq) B C p) (blockRows (Fq := Fq) B C) := by
  classical
  haveI : PerfectRing C p := IsAlgClosed.perfectRing C p
  intro s P Q hP hQ hind hdep
  let F := blockOp (Fq := Fq) B C p
  let M := P + Q * F
  obtain ⟨L, R, hLne, hLM, hMR, hrow⟩ := exists_LR (p := p) M hdep
  have hLQ : L * Q ≠ 0 := mul_Q_ne_zero P Q F hind L hLne hLM
  obtain ⟨L₀, R₀, hL₀M, hMR₀, hLfac, hRfac, hLc, hRc⟩ := exists_canonical_LR (Fq := Fq) M
  have hpv : ∀ i ∈ retainedBlocks B (L₀ * Q),
      PairVanishesSubfield (Fq := Fq) (C := C) (p := p) (r := B.rank i)
        (blockTop (Fq := Fq) p B (L₀ * Q) i (bmaxRank B (L₀ * Q) (B.rank i)))
        (blockRestrict B R₀ i) := by
    intro i hi
    exact hPV P Q hP hQ L₀ R₀ hL₀M hMR₀ hLc hRc i hi
  exact block_row_of_canonical_top_pairVanishes (Fq := Fq) B P Q L L₀ R R₀ hLQ
    (hLfac L hLM) (hRfac R hMR) hpv hrow

/-- **Final cofinal instantiation.** Combining the generic controlled top-operator
assembly with (`pairVanishes_of_controlled_block_of_cofinalCount`) proves the block
rank condition under the cofinal Chebotarev hypothesis. -/
theorem carlitz_blockRankCondition_of_cofinalCount
    (B : Blocks)
    {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (p : ℕ) [Fact p.Prime] [CharP C p] (hp : p = ringChar Fq)
    (hCofinal : CarlitzAxSchanuel.Arithmetic.FrobeniusCountCofinalAll Fq) :
    RankCondition (blockOp (Fq := Fq) B C p) (blockRows (Fq := Fq) B C) := by
  classical
  haveI hcharFq : CharP Fq p := hp ▸ ringChar.charP Fq
  letI : Algebra (ZMod p) Fq := ZMod.algebra Fq p
  haveI : Finite Fq := Finite.of_fintype Fq
  let f : ℕ := Module.finrank (ZMod p) Fq
  have hf : Fintype.card Fq = p ^ f := (FiniteField.pow_finrank_eq_card p Fq).symm
  letI : Algebra Fq C :=
    ((algebraMap (RatFunc Fq) C).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
  haveI : IsScalarTower Fq (RatFunc Fq) C :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra Fq[X] C :=
    ((algebraMap (RatFunc Fq) C).comp (algebraMap Fq[X] (RatFunc Fq))).toAlgebra
  haveI : IsScalarTower Fq Fq[X] C :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower Fq[X] (RatFunc Fq) C :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  refine carlitz_blockRankCondition_of_controlled_topPairVanishes (Fq := Fq) B p hp ?_
  intro s P Q hP hQ L R hL hR hLc hRc i hi
  exact pairVanishes_of_controlled_block_of_cofinalCount (Fq := Fq) (C := C)
    hCofinal p hp B f hf P Q hP hQ L R hL hR hLc hRc i hi


end CarlitzAxSchanuel

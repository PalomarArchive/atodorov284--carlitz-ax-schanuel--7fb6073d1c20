module

public import CarlitzAxSchanuel.MixedRank.Defs
public import CarlitzAxSchanuel.MixedRank.Components
public import CarlitzAxSchanuel.MixedRank.ReducedTheorem
public import CarlitzAxSchanuel.MixedRank.Arithmetic.RankConditionFinal
public import CarlitzAxSchanuel.Chebotarev.FrobeniusCountCofinal

@[expose] public section

/-!
# Formal Ax-Schanuel for mixed ranks and coefficient hyperderivatives

Fix finitely many distinct positive ranks `r_i`, and for each rank the exponential series
`E_{r_i,j}(X) = ∑_a ∂^{[j]}(D_{r_i,a}⁻¹) X^{q^{r_i a}}` for `0 ≤ j ≤ J_i`, where `∂^{[j]}` is the
`j`-th hyperderivative in `θ`. For `r = 1`, `j = 0` this is the Carlitz exponential.

* `carlitz_ax_schanuel_mixed_of_linearIndependent`: if the inputs of each block `i` are linearly
  independent over `k_{r_i} = 𝔽_{q^{r_i}}(θ)`, then `trdeg_C C(graph) ≥ dim S + ∑_i (J_i+1) n_i`.
* `carlitz_ax_schanuel_mixed`: without any independence hypothesis,
  `trdeg_C C(graph) ≥ dim S + ∑_i (J_i+1) ρ_i`, where `ρ_i` is the `k_{r_i}`-rank of block `i`.

Both are stated in the finite-subset form used for the ordinary Carlitz exponential in
`CarlitzAxSchanuel.carlitz_ax_schanuel`.
-/

namespace CarlitzAxSchanuel

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- The block rank condition, unconditionally: the cofinal Frobenius count is supplied by
`Chebotarev.frobeniusCountCofinalAll`. -/
theorem carlitz_blockRankCondition
    {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (B : Blocks) (p : ℕ) [Fact p.Prime] [CharP C p] (hp : p = ringChar Fq) :
    RankCondition (blockOp (Fq := Fq) B C p) (blockRows (Fq := Fq) B C) :=
  carlitz_blockRankCondition_of_cofinalCount (Fq := Fq) (C := C) B p hp
    (Chebotarev.frobeniusCountCofinalAll Fq)

/-- **Formal Ax-Schanuel, mixed ranks, independent blocks.**

Let `C ⊇ k = 𝔽_q(θ)` be algebraically closed, `𝔭` a prime of `C⟦X₁,…,X_N⟧` (one variable for
each input coordinate of the blocks `B`) and `S = C⟦X⟧ ⧸ 𝔭`. If the inputs of every block `i`
are linearly independent over `k_{r_i} = 𝔽_{q^{r_i}}(θ)`, then for every `h ≤ dim S` there are
`h + ∑_i (J_i+1) n_i` graph coordinates among `x_{i,ν}` and `E_{r_i,j}(x_{i,ν})` (`0 ≤ j ≤ J_i`)
that are algebraically independent over `C` in `Frac(S)`. -/
theorem carlitz_ax_schanuel_mixed_of_linearIndependent
    (B : Blocks)
    {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (𝔭 : Ideal (MvPowerSeries (Fin B.totalInputs) C)) [𝔭.IsPrime]
    (hx : ∀ i : Fin B.num,
      LinearIndependent (kBlock (Fq := Fq)
        (FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)) (B.rank i))
        (fun ν : Fin (B.width i) => graphBlock (Fq := Fq) B 𝔭 (Sum.inl ⟨i, ν⟩)))
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)) :
    ∃ s : Finset (Blocks.InputIdx B ⊕ Blocks.OutputIdx B),
      s.card = h + B.totalOutputs ∧
      AlgebraicIndependent C (fun j : s => graphBlock (Fq := Fq) B 𝔭 j.1) := by
  classical
  let p := ringChar Fq
  have : Fact p.Prime := ⟨CharP.char_is_prime Fq p⟩
  have : CharP C p :=
    charP_of_injective_ringHom ((algebraMap (RatFunc Fq) C).comp
      (algebraMap Fq (RatFunc Fq))).injective p
  exact mixed_of_linearIndependent_of_rankCondition (Fq := Fq) B p rfl
    (carlitz_blockRankCondition (Fq := Fq) (C := C) B p rfl) 𝔭 hx h hh

/-- **Formal Ax-Schanuel, mixed ranks and coefficient hyperderivatives.**

The same setting with no independence hypothesis. With the block ranks
`ρ_i = dim_{k_{r_i}} Span_{k_{r_i}}(x_{i,1},…,x_{i,n_i})`, for every `h ≤ dim S` there are
`h + ∑_i (J_i+1) ρ_i` graph coordinates that are algebraically independent over `C` in `Frac(S)`.
In other words, `trdeg_C C(graph) ≥ dim S + ∑_i (J_i+1) ρ_i`. -/
theorem carlitz_ax_schanuel_mixed
    (B : Blocks)
    {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (𝔭 : Ideal (MvPowerSeries (Fin B.totalInputs) C)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)) :
    ∃ s : Finset (Blocks.InputIdx B ⊕ Blocks.OutputIdx B),
      s.card = h + ∑ i : Fin B.num, B.weight i * blockRank (Fq := Fq) B 𝔭 i ∧
      AlgebraicIndependent C (fun j : s => graphBlock (Fq := Fq) B 𝔭 j.1) := by
  classical
  refine mixed_of_rankCondition (Fq := Fq) B 𝔭 h hh ?_
  intro B' p' hfact hchar hp'
  exact @carlitz_blockRankCondition Fq _ _ C _ _ _ B' p' hfact hchar hp'

end CarlitzAxSchanuel

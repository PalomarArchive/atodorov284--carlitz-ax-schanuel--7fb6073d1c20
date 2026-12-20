module

public import CarlitzAxSchanuel.Core.Forward
public import CarlitzAxSchanuel.Arithmetic.RankCondition
public import CarlitzAxSchanuel.Chebotarev.FrobeniusCountCofinal

@[expose] public section

/-!
# Formal Ax–Schanuel for the ordinary Carlitz exponential
-/

namespace CarlitzAxSchanuel

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- **Formal Ax–Schanuel for the Carlitz exponential.**

Let `C ⊇ k` be algebraically closed and `𝔭` a prime of `C⟦X₁,…,Xₙ⟧`, with `S = C⟦X⟧ ⧸ 𝔭`.
If the inputs `x₁,…,xₙ` are linearly independent over `k` and `h ≤ dim S`, then among the
`2n` graph coordinates `xᵢ, E(xᵢ)` there are `n + h` that are algebraically independent over `C`
in `Frac(S)`. In other words, `trdeg_C C(x, E(x)) ≥ n + dim S`. -/
theorem carlitz_ax_schanuel
    {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) C)) [𝔭.IsPrime]
    (hx : LinearIndependent (RatFunc Fq) (x 𝔭))
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (MvPowerSeries (Fin n) C ⧸ 𝔭)) :
    ∃ s : Finset (Fin n ⊕ Fin n), s.card = n + h ∧
      AlgebraicIndependent C (fun i : s => graph (Fq := Fq) 𝔭 i.1) := by
  classical
  set p := ringChar Fq with hp
  have : Fact p.Prime := ⟨CharP.char_is_prime Fq p⟩
  have : CharP C p := charP_of_injective_ringHom
    ((algebraMap (RatFunc Fq) C).comp (algebraMap Fq (RatFunc Fq))).injective p
  have : CharP (FractionRing (MvPowerSeries (Fin n) C ⧸ 𝔭)) p := charP_of_injective_ringHom
    (algebraMap C (FractionRing (MvPowerSeries (Fin n) C ⧸ 𝔭))).injective p
  obtain ⟨s, hs, hind⟩ := forward_criterion (K := C) (p := p)
    (carlitz_rankCondition_of_cofinalCount (K := C)
      (Chebotarev.frobeniusCountCofinalAll Fq) hp n)
    (fieldData_of_prime (Fq := Fq) hp 𝔭 h hh)
    (free_of_linearIndependent (Fq := Fq) 𝔭 hx)
  refine ⟨s, hs, ?_⟩
  convert hind using 2 with i
  rcases i with ⟨i | i, _⟩ <;> rfl

end CarlitzAxSchanuel

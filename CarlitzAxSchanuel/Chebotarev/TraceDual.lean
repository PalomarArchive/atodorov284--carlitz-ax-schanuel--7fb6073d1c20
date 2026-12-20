module

public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.RingTheory.Trace.Basic

@[expose] public section

/-! # Integral coordinates in a constant-extension basis -/

namespace CarlitzAxSchanuel.Arithmetic

open Algebra Module

/-- A coordinate in a basis is integral over the base ring if both the element and the
corresponding trace-dual basis vector are integral. -/
theorem isIntegral_repr_of_isIntegral_traceDual {R T L ι : Type*} [CommRing R]
    [Field T] [Field L] [Algebra T L] [Algebra R T] [Algebra R L] [IsScalarTower R T L]
    [FiniteDimensional T L] [Algebra.IsSeparable T L] [Finite ι] [DecidableEq ι]
    (b : Basis ι T L) {y : L} (hy : IsIntegral R y) (i : ι)
    (hi : IsIntegral R (b.traceDual i)) : IsIntegral R (b.repr y i) := by
  rw [← b.traceDual_traceDual, Basis.traceDual_repr_apply, Algebra.traceForm_apply]
  exact Algebra.isIntegral_trace (hy.mul hi)

section ConstantExtension

variable {B L ι : Type*} [Field B] [Field L] [Algebra B L] [FiniteDimensional B L]
  {T D : IntermediateField B L} [FiniteDimensional T L] [Algebra.IsSeparable T L]
  [FiniteDimensional B D] [Algebra.IsSeparable B D] [Finite ι] [DecidableEq ι]

/-- The trace-dual vectors of a constant basis remain trace-dual after extending scalars
across a linearly disjoint compositum. -/
theorem traceDual_basisOfBasisRight (h : T.LinearDisjoint D)
    (hspan : T.toSubalgebra ⊔ D.toSubalgebra = ⊤) (b : Basis ι B D) :
    ((h.basisOfBasisRight hspan b).traceDual : ι → L) = algebraMap D L ∘ b.traceDual := by
  have htop : T ⊔ D = ⊤ := by
    rwa [← IntermediateField.sup_toSubalgebra_of_isAlgebraic_right,
      ← IntermediateField.top_toSubalgebra, IntermediateField.toSubalgebra_inj] at hspan
  apply Basis.traceDual_eq_iff.mpr
  intro i j
  rw [Function.comp_apply, h.basisOfBasisRight_apply, Algebra.traceForm_apply, ← map_mul,
    h.trace_algebraMap htop, b.trace_traceDual_mul]
  split <;> simp

/-- Every coordinate of an integral element in a lifted constant basis is integral over
the original base ring. This supplies the integral coordinates for the constant base-change
map on integral closures. -/
theorem isIntegral_repr_basisOfBasisRight {R : Type*} [CommRing R]
    [Algebra B R] [Algebra R T] [Algebra R L] [IsScalarTower B R L] [IsScalarTower R T L]
    (h : T.LinearDisjoint D) (hspan : T.toSubalgebra ⊔ D.toSubalgebra = ⊤) (b : Basis ι B D)
    {y : L} (hy : IsIntegral R y) (i : ι) :
    IsIntegral R ((h.basisOfBasisRight hspan b).repr y i) := by
  apply isIntegral_repr_of_isIntegral_traceDual _ hy i
  rw [congrFun (traceDual_basisOfBasisRight h hspan b) i]
  exact ((Algebra.IsIntegral.isIntegral (R := B) (b.traceDual i)).map
    (IsScalarTower.toAlgHom B D L)).tower_top

end ConstantExtension

end CarlitzAxSchanuel.Arithmetic

module

public import CarlitzAxSchanuel.Chebotarev.TwoChartInfinityBound

@[expose] public section

set_option linter.style.haveILetI false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

/-! # G04b-1: points outside the affine chart are the fiber above infinity

For the two-chart model `X` of `T / B` with parameter `x`, a codimension-one point lies off
the finite affine chart `Spec O_x` exactly when its place restricts to the place at infinity
of `B(x)` (the fiber above infinity). This is the point-level form of G02b-2. -/

namespace CarlitzAxSchanuel.Chebotarev

open IntermediateField Polynomial AlgebraicGeometry

universe u

variable {B T : Type u} [Field B] [Field T] [Algebra B T]

/-- **G04b-1.** A codimension-one point of `twoChartModel hF hx` lies on the finite affine
chart exactly when its place is not in the fiber above infinity. -/
theorem mem_range_ιFinite_iff_restrict_ne_infty
    (hF : TauCeti.IsFunctionField B T) {x : T} (hx : x ≠ 0)
    (hxt : Transcendental B x) [Algebra.IsIntegral B⟮x⟯ T] :
    let Pinf : TauCeti.Place B B⟮x⟯ :=
      (TauCeti.Place.infty B).map (RatFunc.algEquivOfTranscendental x hxt)
    ∀ p : TauCeti.AlgebraicGeometry.CodimensionOnePoint
        (TauCeti.AlgebraicGeometry.twoChartModel hF hx),
      (p : TauCeti.AlgebraicGeometry.twoChartModel hF hx) ∈
          Set.range (TauCeti.AlgebraicGeometry.twoChartModel.ιFinite hF hx) ↔
        (TauCeti.AlgebraicGeometry.twoChartModel.equivPlace
          (hF := hF) (hx := hx) hxt p).restrict B B⟮x⟯ ≠ Pinf := by
  classical
  intro Pinf p
  have hmem := TauCeti.AlgebraicGeometry.twoChartModel.mem_range_ιFinite_iff hxt p
  have hset := setOf_not_mem_integers_eq_setOf_restrict_eq_infty
    (B := B) (T := T) hxt
  have hiff : x ∉ (TauCeti.AlgebraicGeometry.twoChartModel.equivPlace
      (hF := hF) (hx := hx) hxt p).integers ↔
      (TauCeti.AlgebraicGeometry.twoChartModel.equivPlace
        (hF := hF) (hx := hx) hxt p).restrict B B⟮x⟯ = Pinf := by
    simpa [Pinf] using (Set.ext_iff.mp hset
      (TauCeti.AlgebraicGeometry.twoChartModel.equivPlace
        (hF := hF) (hx := hx) hxt p))
  rw [hmem]
  constructor
  · intro hxmem hEq
    exact (hiff.mpr hEq) hxmem
  · intro hne
    by_contra hxnot
    exact hne (hiff.mp hxnot)

/-- **G04b-1, complement form.** A codimension-one point lies outside the finite affine
chart exactly when its place is the fiber above infinity. -/
theorem not_mem_range_ιFinite_iff_restrict_eq_infty
    (hF : TauCeti.IsFunctionField B T) {x : T} (hx : x ≠ 0)
    (hxt : Transcendental B x) [Algebra.IsIntegral B⟮x⟯ T] :
    let Pinf : TauCeti.Place B B⟮x⟯ :=
      (TauCeti.Place.infty B).map (RatFunc.algEquivOfTranscendental x hxt)
    ∀ p : TauCeti.AlgebraicGeometry.CodimensionOnePoint
        (TauCeti.AlgebraicGeometry.twoChartModel hF hx),
      (p : TauCeti.AlgebraicGeometry.twoChartModel hF hx) ∉
          Set.range (TauCeti.AlgebraicGeometry.twoChartModel.ιFinite hF hx) ↔
        (TauCeti.AlgebraicGeometry.twoChartModel.equivPlace
          (hF := hF) (hx := hx) hxt p).restrict B B⟮x⟯ = Pinf := by
  intro Pinf p
  have h := mem_range_ιFinite_iff_restrict_ne_infty hF hx hxt (B := B) (T := T) p
  constructor
  · intro hoff
    by_contra hne
    exact hoff (h.mpr hne)
  · intro hEq hmem
    exact (h.mp hmem) hEq

end CarlitzAxSchanuel.Chebotarev

module

public import CarlitzAxSchanuel.Chebotarev.TwistThetaCurveModel
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Proper
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic

@[expose] public section

set_option linter.style.haveILetI false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

/-! # G02b-2: bounded fiber above infinity

For an algebraic function field `T / B` with parameter `θ`, the places of `T` at which `θ`
has a pole are exactly the places above the place at infinity of `B(θ)`. Tau Ceti's
`TauCeti.Place.ncard_setOf_restrict_eq_le_finrank` bounds the number of such places by
`[T : B(θ)]`. This is the bound on the points of the two-chart model outside the finite
affine chart. -/

namespace CarlitzAxSchanuel.Chebotarev

open IntermediateField Polynomial AlgebraicGeometry

universe u

section PlaceBound

variable {B T : Type u} [Field B] [Field T] [Algebra B T]

/-- The places of `T / B` where `θ` has a pole are exactly the places lying over infinity
of `B(θ)`. -/
theorem setOf_not_mem_integers_eq_setOf_restrict_eq_infty
    {θ : T} [Algebra.IsIntegral B⟮θ⟯ T] (hθtr : Transcendental B θ) :
    {P : TauCeti.Place B T | θ ∉ P.integers} =
      {P : TauCeti.Place B T | P.restrict B B⟮θ⟯ =
        (TauCeti.Place.infty B).map (RatFunc.algEquivOfTranscendental θ hθtr)} := by
  classical
  let K := B⟮θ⟯
  let e : RatFunc B ≃ₐ[B] K := RatFunc.algEquivOfTranscendental θ hθtr
  let Pinf : TauCeti.Place B K := (TauCeti.Place.infty B).map e
  let θK : K := ⟨θ, by
    change θ ∈ IntermediateField.adjoin B {θ}
    exact IntermediateField.subset_adjoin B {θ} (Set.mem_singleton θ)⟩
  have hθK_coe : (θK : T) = θ := rfl
  have heθ : e (RatFunc.X : RatFunc B) = θK := by
    apply Subtype.ext
    change ((RatFunc.algEquivOfTranscendental θ hθtr) RatFunc.X : T) = θ
    exact RatFunc.algEquivOfTranscendental_X θ hθtr
  have hXinfty : (RatFunc.X : RatFunc B) ∉ (TauCeti.Place.infty B).integers :=
    (TauCeti.Place.X_notMem_integers_iff_eq_infty (k := B)).mpr rfl
  ext P
  constructor
  · intro hP
    change P.restrict B K = Pinf
    have hmem : θK ∉ (P.restrict B K).integers := by
      intro h
      exact hP ((TauCeti.Place.mem_integers_restrict_iff B K P θK).mp h)
    let Q : TauCeti.Place B (RatFunc B) := (P.restrict B K).map e.symm
    have hQX : (RatFunc.X : RatFunc B) ∉ Q.integers := by
      intro h
      have h' : e.symm.symm (RatFunc.X : RatFunc B) ∈ (P.restrict B K).integers :=
        (TauCeti.Place.mem_integers_map_iff e.symm (P.restrict B K)).mp h
      rw [AlgEquiv.symm_symm, heθ] at h'
      exact hmem h'
    have hQ : Q = TauCeti.Place.infty B :=
      (TauCeti.Place.X_notMem_integers_iff_eq_infty (k := B)).mp hQX
    have hmap := congrArg (fun R : TauCeti.Place B (RatFunc B) => R.map e) hQ
    change ((P.restrict B K).map e.symm).map e = (TauCeti.Place.infty B).map e at hmap
    rwa [TauCeti.Place.map_map_symm e (P.restrict B K)] at hmap
  · intro hrestrict hmem
    change P.restrict B K = Pinf at hrestrict
    have hθK : θK ∈ (P.restrict B K).integers :=
      (TauCeti.Place.mem_integers_restrict_iff B K P θK).mpr hmem
    rw [hrestrict] at hθK
    have hX : e.symm θK ∈ (TauCeti.Place.infty B).integers :=
      (TauCeti.Place.mem_integers_map_iff e (TauCeti.Place.infty B)).mp hθK
    have heθ' : e.symm θK = (RatFunc.X : RatFunc B) := by
      apply e.injective
      rw [e.apply_symm_apply, heθ]
    rw [heθ'] at hX
    exact hXinfty hX

/-- **G02b-2 (place form).** The number of places outside the finite chart, i.e. at which `θ`
has a pole, is at most `[T : B(θ)]`. -/
theorem ncard_places_not_mem_integers_le_finrank
    (hF : TauCeti.IsFunctionField B T) {θ : T} (hθtr : Transcendental B θ) :
    {P : TauCeti.Place B T | θ ∉ P.integers}.ncard ≤ Module.finrank B⟮θ⟯ T := by
  classical
  haveI : FiniteDimensional B⟮θ⟯ T := hF.finiteDimensional_adjoin hθtr
  haveI : Algebra.IsIntegral B⟮θ⟯ T := inferInstance
  let K := B⟮θ⟯
  let e : RatFunc B ≃ₐ[B] K := RatFunc.algEquivOfTranscendental θ hθtr
  let Pinf : TauCeti.Place B K := (TauCeti.Place.infty B).map e
  rw [setOf_not_mem_integers_eq_setOf_restrict_eq_infty (B := B) (T := T) hθtr]
  exact TauCeti.Place.ncard_setOf_restrict_eq_le_finrank (k := B) (F := K) (F' := T) Pinf


/-- **G02b-2 (curve form).** The codimension-one points of the two-chart model outside the
finite affine chart are bounded by `[T : B(x)]` (independently of any base-field extension
degree). -/
theorem ncard_points_off_finiteChart_le_finrank
    (hF : TauCeti.IsFunctionField B T) {x : T} (hx : x ≠ 0) (hxt : Transcendental B x) :
    {p : TauCeti.AlgebraicGeometry.CodimensionOnePoint
        (TauCeti.AlgebraicGeometry.twoChartModel hF hx) |
      (p : TauCeti.AlgebraicGeometry.twoChartModel hF hx) ∉
        Set.range (TauCeti.AlgebraicGeometry.twoChartModel.ιFinite hF hx)}.ncard ≤
      Module.finrank B⟮x⟯ T := by
  classical
  haveI : FiniteDimensional B⟮x⟯ T := hF.finiteDimensional_adjoin hxt
  haveI : Algebra.IsIntegral B⟮x⟯ T := inferInstance
  let X := TauCeti.AlgebraicGeometry.twoChartModel hF hx
  let e := TauCeti.AlgebraicGeometry.twoChartModel.equivPlace
    (hF := hF) (hx := hx) hxt
  have hbij : Set.BijOn e
      {p : TauCeti.AlgebraicGeometry.CodimensionOnePoint X |
        (p : X) ∉ Set.range (TauCeti.AlgebraicGeometry.twoChartModel.ιFinite hF hx)}
      {P : TauCeti.Place B T | x ∉ P.integers} := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      change x ∉ (e p).integers
      intro hmem
      exact hp ((TauCeti.AlgebraicGeometry.twoChartModel.mem_range_ιFinite_iff hxt p).mpr hmem)
    · intro p hp q hq hpq
      exact e.injective hpq
    · intro P hP
      refine ⟨e.symm P, ?_, e.apply_symm_apply P⟩
      change (e.symm P : X) ∉ Set.range (TauCeti.AlgebraicGeometry.twoChartModel.ιFinite hF hx)
      intro hmem
      have hxmem : x ∈ P.integers := by
        have h := (TauCeti.AlgebraicGeometry.twoChartModel.mem_range_ιFinite_iff hxt
          (e.symm P)).mp hmem
        rw [show e (e.symm P) = P from e.apply_symm_apply P] at h
        exact h
      exact hP hxmem
  exact (Set.BijOn.ncard_eq hbij).trans_le
    (ncard_places_not_mem_integers_le_finrank hF hxt)

end PlaceBound

end CarlitzAxSchanuel.Chebotarev

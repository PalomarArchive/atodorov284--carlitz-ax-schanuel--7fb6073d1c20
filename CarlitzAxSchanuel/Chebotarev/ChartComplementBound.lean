module

public import CarlitzAxSchanuel.Chebotarev.TwoChartInfinityFiber
public import CarlitzAxSchanuel.Chebotarev.TwistFiniteChart
public import CarlitzAxSchanuel.Chebotarev.FiberCount
public import TauCeti.FieldTheory.FunctionField.AffineModel.IntegralClosure
public import TauCeti.FieldTheory.FunctionField.HolomorphyRing.Localization
public import TauCeti.RingTheory.IntegralClosure.MvPolynomial
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

@[expose] public section

set_option linter.style.haveILetI false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

/-! # G04b-2: the chart complement is bounded by the function-field degree -/

namespace CarlitzAxSchanuel.Chebotarev

open IntermediateField Polynomial AlgebraicGeometry CategoryTheory
open scoped nonZeroDivisors

universe u

section FiniteFreeRankNoSeparability

/-- A finite extension of the rational function field is finite free over `B[X]` at the
integral closure, with rank equal to the extension degree, without assuming separability. -/
theorem integralClosure_finite_free_rank_of_finite
    {B K : Type*} [Field B] [Field K]
    [Algebra (RatFunc B) K] [Algebra B[X] K] [IsScalarTower B[X] (RatFunc B) K]
    [FiniteDimensional (RatFunc B) K] :
    Module.Finite B[X] (integralClosure B[X] K) ∧
      Module.Free B[X] (integralClosure B[X] K) ∧
      Module.finrank B[X] (integralClosure B[X] K) = Module.finrank (RatFunc B) K := by
  let A := B[X]
  let C := integralClosure A K
  have hfin : Module.Finite A C :=
    TauCeti.IsIntegralClosure.finite_polynomial (R := B) (K := RatFunc B) (L := K) C
  have htfK : Module.IsTorsionFree A K := Module.isTorsionFree_iff_algebraMap_injective.mpr (by
    rw [IsScalarTower.algebraMap_eq A (RatFunc B) K]
    exact (FaithfulSMul.algebraMap_injective (RatFunc B) K).comp
      (IsFractionRing.injective A (RatFunc B)))
  have htf : Module.IsTorsionFree A C := inferInstance
  have hfree : Module.Free A C := Module.free_of_finite_type_torsion_free'
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid C A⁰) K :=
    IsIntegralClosure.isLocalization A (RatFunc B) K C
  letI : IsLocalizedModule A⁰ (IsScalarTower.toAlgHom A C K).toLinearMap := inferInstance
  have h1 : Module.finrank A K = Module.finrank A C :=
    IsLocalizedModule.finrank_eq (p := A⁰)
      (f := (IsScalarTower.toAlgHom A C K).toLinearMap) le_rfl
  have h2 : Module.finrank (RatFunc B) K = Module.finrank A K :=
    IsFractionRing.finrank_right_eq A (RatFunc B) K
  exact ⟨hfin, hfree, h1.symm.trans h2.symm⟩


/-- Evaluation fibers of the integral closure have cardinality at most the extension degree,
without assuming separability. -/
theorem cardinalMk_integralClosure_evalFiber_le_degree_of_finite
    {B K F : Type*} [Field B] [Field K]
    [Algebra (RatFunc B) K] [Algebra B[X] K] [IsScalarTower B[X] (RatFunc B) K]
    [FiniteDimensional (RatFunc B) K]
    [Algebra B (integralClosure B[X] K)] [IsScalarTower B B[X] (integralClosure B[X] K)]
    [Field F] [Algebra B F] (x : F) :
    Cardinal.mk {φ : integralClosure B[X] K →ₐ[B] F //
      φ (algebraMap B[X] (integralClosure B[X] K) X) = x} ≤ Module.finrank (RatFunc B) K := by
  obtain ⟨hfinite, hfree, hrank⟩ :=
    integralClosure_finite_free_rank_of_finite (B := B) (K := K)
  rw [← hrank]
  exact CarlitzAxSchanuel.Arithmetic.cardinalMk_evalFiber_le_finrank x

/-- Transfer an integral closure along a ring equivalence compatible with the maps to the
ambient field. -/
noncomputable def integralClosureRingEquivOfRingEquiv
    {R S U : Type*} [CommRing R] [CommRing S] [Field U]
    [Algebra R U] [Algebra S U] (e : R ≃+* S)
    (hcompat : (algebraMap S U).comp e.toRingHom = algebraMap R U) :
    integralClosure R U ≃+* integralClosure S U where
  toFun x := ⟨x.1, by
    obtain ⟨p, hp, hroot⟩ := x.2
    refine ⟨p.map e.toRingHom, hp.map e.toRingHom, ?_⟩
    rw [Polynomial.eval₂_map]
    change Polynomial.eval₂ ((algebraMap S U).comp e.toRingHom) x.1 p = 0
    rw [hcompat]
    exact hroot⟩
  invFun x := ⟨x.1, by
    have hcompatSym : (algebraMap R U).comp e.symm.toRingHom = algebraMap S U := by
      apply RingHom.ext
      intro s
      obtain ⟨r, rfl⟩ := e.surjective s
      change algebraMap R U (e.symm (e r)) = algebraMap S U (e r)
      rw [e.symm_apply_apply]
      exact (congrArg (fun φ : R →+* U => φ r) hcompat).symm
    obtain ⟨p, hp, hroot⟩ := x.2
    refine ⟨p.map e.symm.toRingHom, hp.map e.symm.toRingHom, ?_⟩
    rw [Polynomial.eval₂_map]
    change Polynomial.eval₂ ((algebraMap R U).comp e.symm.toRingHom) x.1 p = 0
    rw [hcompatSym]
    exact hroot⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Integrality over the polynomial ring in `y` and over `B[y]` agree when the polynomial
algebra structure evaluates `X` to `y`. -/
theorem isIntegral_polynomial_iff_adjoin
    {B T : Type*} [Field B] [Field T] [Algebra B T] {y : T} (hy : Transcendental B y)
    [Algebra (Polynomial B) T]
    (hcomp : (algebraMap (Algebra.adjoin B {y}) T).comp
      (Polynomial.algEquivOfTranscendental B y hy).toRingHom = algebraMap (Polynomial B) T)
    (z : T) :
    IsIntegral (Polynomial B) z ↔ IsIntegral (Algebra.adjoin B {y}) z := by
  let ePoly : Polynomial B ≃+* Algebra.adjoin B {y} :=
    (Polynomial.algEquivOfTranscendental B y hy).toRingEquiv
  have hcompatSym : (algebraMap (Polynomial B) T).comp ePoly.symm.toRingHom =
      algebraMap (Algebra.adjoin B {y}) T := by
    apply RingHom.ext
    intro s
    obtain ⟨r, rfl⟩ := ePoly.surjective s
    change algebraMap (Polynomial B) T (ePoly.symm (ePoly r)) =
      algebraMap (Algebra.adjoin B {y}) T (ePoly r)
    rw [ePoly.symm_apply_apply]
    exact (congrArg (fun φ : Polynomial B →+* T => φ r) hcomp).symm
  constructor
  · rintro ⟨p, hp, hroot⟩
    refine ⟨p.map ePoly.toRingHom, hp.map ePoly.toRingHom, ?_⟩
    rw [Polynomial.eval₂_map]
    change Polynomial.eval₂ ((algebraMap (Algebra.adjoin B {y}) T).comp ePoly.toRingHom) z p = 0
    rw [hcomp]
    exact hroot
  · rintro ⟨p, hp, hroot⟩
    refine ⟨p.map ePoly.symm.toRingHom, hp.map ePoly.symm.toRingHom, ?_⟩
    rw [Polynomial.eval₂_map]
    change Polynomial.eval₂ ((algebraMap (Polynomial B) T).comp ePoly.symm.toRingHom) z p = 0
    rw [hcompatSym]
    exact hroot

/-- The ring equivalence between the holomorphy ring at a transcendental parameter and the
integral closure of the polynomial ring in that parameter. -/
noncomputable def holomorphyRingEquivIntegralClosurePolynomial
    {B T : Type*} [Field B] [Field T] [Algebra B T]
    (hF : TauCeti.IsFunctionField B T) {y : T} (hy : Transcendental B y)
    [Algebra (Polynomial B) T]
    (hcomp : (algebraMap (Algebra.adjoin B {y}) T).comp
      (Polynomial.algEquivOfTranscendental B y hy).toRingHom = algebraMap (Polynomial B) T) :
    TauCeti.holomorphyRing {P : TauCeti.Place B T | y ∈ P.integers} ≃+*
      integralClosure (Polynomial B) T where
  toFun a := ⟨a.1, (isIntegral_polynomial_iff_adjoin hy hcomp a.1).mpr
    ((TauCeti.mem_integralClosure_adjoin_iff hF).mpr
      (TauCeti.mem_holomorphyRing_iff.mp a.2))⟩
  invFun a := ⟨a.1, TauCeti.mem_holomorphyRing_iff.mpr
    ((TauCeti.mem_integralClosure_adjoin_iff hF).mp
      ((isIntegral_polynomial_iff_adjoin hy hcomp a.1).mp a.2))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl


/-- Evaluation fibers of the holomorphy ring at a transcendental parameter are bounded by the
function-field extension degree. -/
theorem cardinalMk_holomorphyRing_evalFiber_le_finrank
    {B T L : Type*} [Field B] [Field T] [Algebra B T]
    (hF : TauCeti.IsFunctionField B T) {y : T} (hy : Transcendental B y)
    [Algebra (Polynomial B) T]
    (hcomp : (algebraMap (Algebra.adjoin B {y}) T).comp
      (Polynomial.algEquivOfTranscendental B y hy).toRingHom = algebraMap (Polynomial B) T)
    [Field L] [Algebra B L] (c : L) :
    Cardinal.mk {φ : TauCeti.holomorphyRing {P : TauCeti.Place B T | y ∈ P.integers} →ₐ[B] L //
      φ ⟨y, TauCeti.mem_holomorphyRing_iff.mpr fun _ hP => hP⟩ = c} ≤
      Module.finrank B⟮y⟯ T := by
  classical
  let A := TauCeti.holomorphyRing {P : TauCeti.Place B T | y ∈ P.integers}
  let O := integralClosure (Polynomial B) T
  let yA : A := ⟨y, TauCeti.mem_holomorphyRing_iff.mpr fun _ hP => hP⟩
  let eRat : RatFunc B ≃ₐ[B] B⟮y⟯ := RatFunc.algEquivOfTranscendental y hy
  letI : Algebra (RatFunc B) B⟮y⟯ := eRat.toRingEquiv.toRingHom.toAlgebra
  letI : Algebra (RatFunc B) T :=
    ((IntermediateField.val (B⟮y⟯)).comp eRat).toRingHom.toAlgebra
  have heval_poly (p : Polynomial B) :
      algebraMap (Polynomial B) T p = Polynomial.eval₂ (algebraMap B T) y p := by
    have hval : ((Polynomial.algEquivOfTranscendental B y hy p : Algebra.adjoin B {y}) : T) =
        Polynomial.eval₂ (algebraMap B T) y p := by
      rw [Polynomial.algEquivOfTranscendental_apply (R := B) (s := y) hy]
      change ((Polynomial.aeval (⟨y, Algebra.self_mem_adjoin_singleton B y⟩ :
          Algebra.adjoin B {y}) p : Algebra.adjoin B {y}) : T) = _
      rw [Polynomial.aeval_subalgebra_coe, Polynomial.aeval_def]
    rw [← hval]
    exact (congrArg (fun φ : Polynomial B →+* T => φ p) hcomp).symm
  have hsc : IsScalarTower (Polynomial B) (RatFunc B) T := by
    refine IsScalarTower.of_algebraMap_eq fun p => ?_
    rw [heval_poly p]
    change (Polynomial.eval₂ (algebraMap B T) y p) =
      ((eRat (algebraMap (Polynomial B) (RatFunc B) p) : B⟮y⟯) : T)
    rw [RatFunc.algEquivOfTranscendental_algebraMap]
    rw [IntermediateField.AdjoinSimple.coe_aeval_gen_apply, Polynomial.aeval_def]
  letI : IsScalarTower (Polynomial B) (RatFunc B) T := hsc
  haveI hfinYT : FiniteDimensional B⟮y⟯ T := hF.finiteDimensional_adjoin hy
  haveI hfinBase : Module.Finite (RatFunc B) B⟮y⟯ :=
    Module.Finite.of_surjective (Algebra.linearMap (RatFunc B) B⟮y⟯) eRat.surjective
  have hscRat : IsScalarTower (RatFunc B) B⟮y⟯ T :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower (RatFunc B) B⟮y⟯ T := hscRat
  haveI hfinRT : FiniteDimensional (RatFunc B) T := Module.Finite.trans B⟮y⟯ T
  have hfr : Module.finrank (RatFunc B) T = Module.finrank B⟮y⟯ T := by
    have hc : (algebraMap B⟮y⟯ T).comp eRat.toRingEquiv.toRingHom =
        (RingEquiv.refl T).toRingHom.comp (algebraMap (RatFunc B) T) := by
      apply RingHom.ext
      intro r
      rfl
    exact Algebra.finrank_eq_of_equiv_equiv (R₀ := RatFunc B) (S₀ := T)
      (R₁ := B⟮y⟯) (S₁ := T) eRat.toRingEquiv (RingEquiv.refl T) hc
  letI : Algebra B O := Algebra.restrictScalars B (Polynomial B) O
  letI : IsScalarTower B (Polynomial B) O := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let eRing : A ≃+* O := holomorphyRingEquivIntegralClosurePolynomial hF hy hcomp
  have he_coe : ∀ a : A, (eRing a : T) = (a : T) := fun _ => rfl
  have hO_B_coe (b : B) : ((algebraMap B O b : O) : T) = algebraMap B T b := by
    change ((algebraMap (Polynomial B) O (algebraMap B (Polynomial B) b) : O) : T) = _
    rw [Subalgebra.coe_algebraMap]
    rw [show algebraMap B (Polynomial B) b = Polynomial.C b from rfl]
    rw [heval_poly (Polynomial.C b)]
    simp
  let eAlg : A ≃ₐ[B] O :=
    { toRingEquiv := eRing
      commutes' := fun b => by
        apply Subtype.ext
        change (eRing (algebraMap B A b) : T) = (algebraMap B O b : T)
        rw [he_coe, hO_B_coe]
        rfl }
  let xO : O := algebraMap (Polynomial B) O X
  have hxO_coe : (xO : T) = y := by
    change (algebraMap (Polynomial B) T X) = y
    rw [heval_poly X]
    simp
  have hyA_eq : eAlg yA = xO := by
    apply Subtype.ext
    rw [show ((eAlg yA : O) : T) = (yA : T) from rfl, hxO_coe]
  let toFiber : {φ : A →ₐ[B] L // φ yA = c} →
      {ψ : O →ₐ[B] L // ψ (algebraMap (Polynomial B) O X) = c} :=
    fun φ => by
      refine ⟨φ.1.comp eAlg.symm.toAlgHom, ?_⟩
      have hsymm : eAlg.symm xO = yA := by
        rw [← hyA_eq, eAlg.symm_apply_apply]
      change φ.1 (eAlg.symm xO) = c
      rw [hsymm]
      exact φ.2
  have htoFiber_inj : Function.Injective toFiber := by
    intro φ1 φ2 h
    apply Subtype.ext
    apply AlgHom.ext
    intro a
    have h' := congrArg (fun ψ : {ψ : O →ₐ[B] L //
      ψ (algebraMap (Polynomial B) O X) = c} => ψ.1 (eAlg a)) h
    change φ1.1 (eAlg.symm (eAlg a)) = φ2.1 (eAlg.symm (eAlg a)) at h'
    simpa [AlgEquiv.symm_apply_apply] using h'
  have hcard := Cardinal.mk_le_of_injective (f := toFiber) htoFiber_inj
  refine hcard.trans ?_
  rw [← hfr]
  exact cardinalMk_integralClosure_evalFiber_le_degree_of_finite (B := B) (K := T) (F := L) c


/-- The canonical evaluation-fiber bound for the holomorphy ring, with the polynomial algebra
structure induced by evaluation at `y`. -/
theorem cardinalMk_holomorphyRing_evalFiber_le_finrank_aeval
    {B T L : Type*} [Field B] [Field T] [Algebra B T]
    (hF : TauCeti.IsFunctionField B T) {y : T} (hy : Transcendental B y)
    [Field L] [Algebra B L] (c : L) :
    Cardinal.mk {φ : TauCeti.holomorphyRing {P : TauCeti.Place B T | y ∈ P.integers} →ₐ[B] L //
      φ ⟨y, TauCeti.mem_holomorphyRing_iff.mpr fun _ hP => hP⟩ = c} ≤
      Module.finrank B⟮y⟯ T := by
  letI : Algebra (Polynomial B) T := (Polynomial.aeval y).toRingHom.toAlgebra
  have hcomp : (algebraMap (Algebra.adjoin B {y}) T).comp
      (Polynomial.algEquivOfTranscendental B y hy).toRingHom = algebraMap (Polynomial B) T := by
    apply RingHom.ext
    intro p
    change ((Polynomial.algEquivOfTranscendental B y hy p : Algebra.adjoin B {y}) : T) =
      Polynomial.eval₂ (algebraMap B T) y p
    rw [Polynomial.algEquivOfTranscendental_apply (R := B) (s := y) hy]
    change ((Polynomial.aeval (⟨y, Algebra.self_mem_adjoin_singleton B y⟩ :
      Algebra.adjoin B {y}) p : Algebra.adjoin B {y}) : T) = _
    rw [Polynomial.aeval_subalgebra_coe, Polynomial.aeval_def]
  exact cardinalMk_holomorphyRing_evalFiber_le_finrank hF hy hcomp c

end FiniteFreeRankNoSeparability

section SchemeComplement

variable {B T L : Type u} [Field B] [Field T] [Algebra B T]

/-- A rational point of the two-chart model outside the finite chart lifts through the chart at
infinity to an algebra homomorphism sending the inverse coordinate to zero. -/
theorem exists_algHom_of_not_mem_finiteChart
    (hF : TauCeti.IsFunctionField B T) {x : T} (hx : x ≠ 0)
    (hxt : Transcendental B x) [Field L] [Algebra B L]
    (f : Spec (CommRingCat.of L) ⟶
      TauCeti.AlgebraicGeometry.twoChartModel hF hx)
    (hfover : f ≫ (TauCeti.AlgebraicGeometry.twoChartModel hF hx ↘ Spec (.of B)) =
      Spec.map (CommRingCat.ofHom (algebraMap B L)))
    (hfoff : ¬ Set.range f ⊆ Set.range
      (TauCeti.AlgebraicGeometry.twoChartModel.ιFinite hF hx)) :
    let V := TauCeti.holomorphyRing {P : TauCeti.Place B T | x⁻¹ ∈ P.integers}
    ∃ φ : V →ₐ[B] L,
      φ ⟨x⁻¹, TauCeti.mem_holomorphyRing_iff.mpr fun _ hP => hP⟩ = 0 ∧
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
        TauCeti.AlgebraicGeometry.twoChartModel.ιInfinity hF hx = f := by
  classical
  intro V
  let X := TauCeti.AlgebraicGeometry.twoChartModel hF hx
  let ιFin := TauCeti.AlgebraicGeometry.twoChartModel.ιFinite hF hx
  let ιInf := TauCeti.AlgebraicGeometry.twoChartModel.ιInfinity hF hx
  let y := x⁻¹
  have hxinv : y ≠ 0 := inv_ne_zero hx
  have hytr : Transcendental B y := by
    intro h
    apply hxt
    simpa [y] using h.inv
  let yV : V := ⟨y, TauCeti.mem_holomorphyRing_iff.mpr fun _ hP => hP⟩
  have hsub : Set.range f ⊆ Set.range ιInf := by
    classical
    haveI : Subsingleton (Spec (CommRingCat.of L)) := inferInstance
    intro p hp
    obtain ⟨s, rfl⟩ := hp
    have hunion : f s ∈ Set.range ιFin ∪ Set.range ιInf := by
      have h := TauCeti.AlgebraicGeometry.twoChartModel.range_ιFinite_union_range_ιInfinity
        (hF := hF) (hx := hx)
      rw [h]
      trivial
    rcases hunion with hpfin | hpinf
    · exfalso
      apply hfoff
      intro q hq
      obtain ⟨t, rfl⟩ := hq
      have hts : t = s := Subsingleton.elim t s
      rw [hts]
      exact hpfin
    · exact hpinf
  let liftF : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of V) :=
    IsOpenImmersion.lift ιInf f hsub
  have hlift_fac : liftF ≫ ιInf = f := IsOpenImmersion.lift_fac ιInf f hsub
  let φRing : V →+* L := (Spec.preimage liftF).hom
  have hφ_spec : Spec.map (CommRingCat.ofHom φRing) = liftF := by
    change Spec.map (Spec.preimage liftF) = liftF
    exact Spec.map_preimage liftF
  have hφ_B (b : B) : φRing (algebraMap B V b) = algebraMap B L b := by
    have hover : liftF ≫ Spec.map (CommRingCat.ofHom (algebraMap B V)) =
        Spec.map (CommRingCat.ofHom (algebraMap B L)) := by
      have hoverInf : ιInf ≫ (X ↘ Spec (.of B)) =
          Spec.map (CommRingCat.ofHom (algebraMap B V)) :=
        TauCeti.AlgebraicGeometry.twoChartModel.ιInfinity_over (hF := hF) (hx := hx)
      calc liftF ≫ Spec.map (CommRingCat.ofHom (algebraMap B V))
          = liftF ≫ (ιInf ≫ (X ↘ Spec (.of B))) := by rw [hoverInf]
        _ = (liftF ≫ ιInf) ≫ (X ↘ Spec (.of B)) := by rw [Category.assoc]
        _ = f ≫ (X ↘ Spec (.of B)) := by rw [hlift_fac]
        _ = Spec.map (CommRingCat.ofHom (algebraMap B L)) := hfover
    have hpre := congrArg Spec.preimage hover
    simp only [Spec.preimage_comp, Spec.preimage_map] at hpre
    have hval := congrArg (fun g : CommRingCat.of B ⟶ CommRingCat.of L => g.hom b) hpre
    simpa [φRing, CommRingCat.ofHom_hom] using hval
  let φ : V →ₐ[B] L := { toRingHom := φRing, commutes' := hφ_B }
  have hφ_map : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ ιInf = f := by
    change Spec.map (CommRingCat.ofHom φRing) ≫ ιInf = f
    rw [hφ_spec]
    exact hlift_fac
  have hφ_zero : φ yV = 0 := by
    by_contra hne
    let incVW : V →ₐ[B] (TauCeti.holomorphyRing
        ({P : TauCeti.Place B T | x ∈ P.integers} ∩
          {P : TauCeti.Place B T | x⁻¹ ∈ P.integers})) :=
      TauCeti.AlgebraicGeometry.twoChartModel.infinityChartRestriction (k := B) x
    let W := TauCeti.holomorphyRing
      ({P : TauCeti.Place B T | x ∈ P.integers} ∩
        {P : TauCeti.Place B T | x⁻¹ ∈ P.integers})
    letI : Algebra V W := incVW.toRingHom.toAlgebra
    have hVWT : IsScalarTower V W T := by
      refine IsScalarTower.of_algebraMap_eq fun a => ?_
      rfl
    letI : IsScalarTower V W T := hVWT
    have hTset : ({P : TauCeti.Place B T | x ∈ P.integers} ∩
        {P : TauCeti.Place B T | x⁻¹ ∈ P.integers}) =
        {P : TauCeti.Place B T | x⁻¹ ∈ P.integers} ∩
          {P : TauCeti.Place B T | (yV : T)⁻¹ ∈ P.integers} := by
      ext P
      simp [yV, y, Set.inter_comm]
    have hloc : IsLocalization.Away yV W :=
      TauCeti.isLocalization_away_holomorphyRing_inter (k := B) (F := T) hF
        yV (by simpa [yV, y] using hxinv) hTset
    have hunit : IsUnit (φRing yV) := isUnit_iff_ne_zero.mpr (by simpa [φ] using hne)
    let ψRing : W →+* L := IsLocalization.Away.lift (R := V) (S := W) yV
      (g := φRing) hunit
    have hψcomp : ψRing.comp (algebraMap V W) = φRing :=
      IsLocalization.Away.lift_comp (R := V) (S := W) yV (g := φRing) hunit
    have hψ_lift : Spec.map (CommRingCat.ofHom ψRing) ≫
        Spec.map (CommRingCat.ofHom incVW.toRingHom) = liftF := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      change Spec.map (CommRingCat.ofHom (ψRing.comp incVW.toRingHom)) = liftF
      rw [show ψRing.comp incVW.toRingHom = φRing from hψcomp]
      exact hφ_spec
    let finRestr := TauCeti.AlgebraicGeometry.twoChartModel.finiteChartRestriction (k := B) x
    let toFin : Spec (CommRingCat.of L) ⟶
        Spec (CommRingCat.of (TauCeti.holomorphyRing
          {P : TauCeti.Place B T | x ∈ P.integers})) :=
      Spec.map (CommRingCat.ofHom ψRing) ≫ Spec.map (CommRingCat.ofHom finRestr.toRingHom)
    have hfactor : toFin ≫ ιFin = f := by
      calc toFin ≫ ιFin
          = Spec.map (CommRingCat.ofHom ψRing) ≫
              (Spec.map (CommRingCat.ofHom finRestr.toRingHom) ≫ ιFin) := by
            rw [Category.assoc]
        _ = Spec.map (CommRingCat.ofHom ψRing) ≫
              (Spec.map (CommRingCat.ofHom incVW.toRingHom) ≫ ιInf) := by
            rw [TauCeti.AlgebraicGeometry.twoChartModel.condition]
        _ = (Spec.map (CommRingCat.ofHom ψRing) ≫
              Spec.map (CommRingCat.ofHom incVW.toRingHom)) ≫ ιInf := by
            rw [Category.assoc]
        _ = liftF ≫ ιInf := by rw [hψ_lift]
        _ = f := hlift_fac
    apply hfoff
    intro p hp
    rcases hp with ⟨s, rfl⟩
    refine ⟨toFin s, ?_⟩
    rw [← Scheme.Hom.comp_apply, hfactor]
  exact ⟨φ, hφ_zero, hφ_map⟩


/-- **G04b-2 (scheme form).** The rational points of the two-chart model over `L` lying outside
the finite affine chart have cardinality at most `[T : B(x)]`. -/
theorem cardinalMk_rationalPointsOffFiniteChart_le_finrank
    (hF : TauCeti.IsFunctionField B T) {x : T} (hx : x ≠ 0)
    (hxt : Transcendental B x) [Field L] [Algebra B L] :
    let X := TauCeti.AlgebraicGeometry.twoChartModel hF hx
    Cardinal.mk {f : Spec (CommRingCat.of L) ⟶ X //
      f ≫ (X ↘ Spec (.of B)) = Spec.map (CommRingCat.ofHom (algebraMap B L)) ∧
      ¬ Set.range f ⊆ Set.range (TauCeti.AlgebraicGeometry.twoChartModel.ιFinite hF hx)} ≤
      Module.finrank B⟮x⟯ T := by
  classical
  intro X
  let V := TauCeti.holomorphyRing {P : TauCeti.Place B T | x⁻¹ ∈ P.integers}
  let y := x⁻¹
  have hxinv : y ≠ 0 := inv_ne_zero hx
  have hytr : Transcendental B y := by
    intro h
    apply hxt
    simpa [y] using h.inv
  let yV : V := ⟨y, TauCeti.mem_holomorphyRing_iff.mpr fun _ hP => hP⟩
  let toFiber :
      {f : Spec (CommRingCat.of L) ⟶ X //
        f ≫ (X ↘ Spec (.of B)) = Spec.map (CommRingCat.ofHom (algebraMap B L)) ∧
        ¬ Set.range f ⊆ Set.range
          (TauCeti.AlgebraicGeometry.twoChartModel.ιFinite hF hx)} →
      {φ : V →ₐ[B] L // φ yV = 0} :=
    fun f =>
      let h := exists_algHom_of_not_mem_finiteChart (B := B) (T := T) (L := L)
        hF hx hxt f.1 f.2.1 f.2.2
      ⟨h.choose, by simpa [yV, y] using h.choose_spec.1⟩
  have htoFiber_inj : Function.Injective toFiber := by
    intro f1 f2 hEq
    apply Subtype.ext
    have hval : (toFiber f1).1 = (toFiber f2).1 := congrArg Subtype.val hEq
    have hprop1 : Spec.map (CommRingCat.ofHom (toFiber f1).1.toRingHom) ≫
        TauCeti.AlgebraicGeometry.twoChartModel.ιInfinity hF hx = f1.1 := by
      change Spec.map (CommRingCat.ofHom
        (Classical.choose (exists_algHom_of_not_mem_finiteChart (B := B) (T := T) (L := L)
          hF hx hxt f1.1 f1.2.1 f1.2.2)).toRingHom) ≫
          TauCeti.AlgebraicGeometry.twoChartModel.ιInfinity hF hx = f1.1
      exact (Classical.choose_spec (exists_algHom_of_not_mem_finiteChart
        (B := B) (T := T) (L := L) hF hx hxt f1.1 f1.2.1 f1.2.2)).2
    have hprop2 : Spec.map (CommRingCat.ofHom (toFiber f2).1.toRingHom) ≫
        TauCeti.AlgebraicGeometry.twoChartModel.ιInfinity hF hx = f2.1 := by
      change Spec.map (CommRingCat.ofHom
        (Classical.choose (exists_algHom_of_not_mem_finiteChart (B := B) (T := T) (L := L)
          hF hx hxt f2.1 f2.2.1 f2.2.2)).toRingHom) ≫
          TauCeti.AlgebraicGeometry.twoChartModel.ιInfinity hF hx = f2.1
      exact (Classical.choose_spec (exists_algHom_of_not_mem_finiteChart
        (B := B) (T := T) (L := L) hF hx hxt f2.1 f2.2.1 f2.2.2)).2
    calc f1.1 = Spec.map (CommRingCat.ofHom (toFiber f1).1.toRingHom) ≫
          TauCeti.AlgebraicGeometry.twoChartModel.ιInfinity hF hx := hprop1.symm
      _ = Spec.map (CommRingCat.ofHom (toFiber f2).1.toRingHom) ≫
          TauCeti.AlgebraicGeometry.twoChartModel.ιInfinity hF hx := by rw [hval]
      _ = f2.1 := hprop2
  have hcard := Cardinal.mk_le_of_injective (f := toFiber) htoFiber_inj
  refine hcard.trans ?_
  have hbound := cardinalMk_holomorphyRing_evalFiber_le_finrank_aeval
    (B := B) (T := T) (L := L) hF hytr (0 : L)
  have hfield : B⟮x⁻¹⟯ = B⟮x⟯ := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst z
      exact (B⟮x⟯).inv_mem
        (IntermediateField.subset_adjoin B {x} (Set.mem_singleton x))
    · rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst z
      have hxmem : x⁻¹ ∈ B⟮x⁻¹⟯ :=
        IntermediateField.subset_adjoin B {x⁻¹} (Set.mem_singleton x⁻¹)
      simpa using (B⟮x⁻¹⟯).inv_mem hxmem
  have hfr : Module.finrank B⟮y⟯ T = Module.finrank B⟮x⟯ T := by
    rw [show y = x⁻¹ from rfl, hfield]
  rw [hfr] at hbound
  simpa [yV, y] using hbound


/-- **G04b-2 (natural-cardinality form).** -/
theorem natCard_rationalPointsOffFiniteChart_le_finrank
    (hF : TauCeti.IsFunctionField B T) {x : T} (hx : x ≠ 0)
    (hxt : Transcendental B x) [Field L] [Algebra B L] :
    let X := TauCeti.AlgebraicGeometry.twoChartModel hF hx
    Nat.card {f : Spec (CommRingCat.of L) ⟶ X //
      f ≫ (X ↘ Spec (.of B)) = Spec.map (CommRingCat.ofHom (algebraMap B L)) ∧
      ¬ Set.range f ⊆ Set.range (TauCeti.AlgebraicGeometry.twoChartModel.ιFinite hF hx)} ≤
      Module.finrank B⟮x⟯ T := by
  classical
  intro X
  have h := cardinalMk_rationalPointsOffFiniteChart_le_finrank (B := B) (T := T) (L := L)
    hF hx hxt
  have hto := Cardinal.toNat_le_toNat h (Cardinal.natCast_lt_aleph0 (n := Module.finrank B⟮x⟯ T))
  rwa [Cardinal.toNat_mk, Cardinal.toNat_natCast] at hto

end SchemeComplement



end CarlitzAxSchanuel.Chebotarev

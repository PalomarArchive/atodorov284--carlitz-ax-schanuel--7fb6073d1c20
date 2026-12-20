module

public import CarlitzAxSchanuel.Chebotarev.ChartComplementBound

@[expose] public section

set_option linter.style.haveILetI false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

/-! # Rational points on the finite affine chart and algebra homomorphisms (G04a)

A rational point of the two-chart model over a field `L` which lies on the finite affine chart
lifts uniquely through the finite chart open immersion to a morphism into the spectrum of the
holomorphy ring `𝒪_x`. Taking the preimage under `Spec` gives a `B`-algebra homomorphism
`𝒪_x →ₐ[B] L`. This file implements the forward map; the inverse laws are proved separately. -/

namespace CarlitzAxSchanuel.Chebotarev

open IntermediateField Polynomial AlgebraicGeometry CategoryTheory
open scoped nonZeroDivisors

universe u

section FiniteChartPoints

variable {B T L : Type u} [Field B] [Field T] [Algebra B T]

/-- The holomorphy ring of the places at which `x` is regular. -/
abbrev finiteChartRing (B T : Type u) [Field B] [Field T] [Algebra B T] (x : T) :=
  TauCeti.holomorphyRing {P : TauCeti.Place B T | x ∈ P.integers}

/-- Rational points of the two-chart model over `L` lying on the finite affine chart. -/
abbrev finiteChartPoints
    (hF : TauCeti.IsFunctionField B T) {x : T} (hx : x ≠ 0) [Field L] [Algebra B L] :=
  {f : Spec (CommRingCat.of L) ⟶
      TauCeti.AlgebraicGeometry.twoChartModel hF hx //
    f ≫ (TauCeti.AlgebraicGeometry.twoChartModel hF hx ↘ Spec (.of B)) =
      Spec.map (CommRingCat.ofHom (algebraMap B L)) ∧
    Set.range f ⊆ Set.range (TauCeti.AlgebraicGeometry.twoChartModel.ιFinite hF hx)}

/-- **G04a-1.** A rational point of the two-chart model lying on the finite affine chart
produces a `B`-algebra homomorphism from the finite chart ring `𝒪_x`. -/
noncomputable def finiteChartPointToAlgHom
    (hF : TauCeti.IsFunctionField B T) {x : T} (hx : x ≠ 0)
    [Field L] [Algebra B L]
    (f : finiteChartPoints (B := B) (T := T) (L := L) hF hx) :
    finiteChartRing B T x →ₐ[B] L := by
  classical
  let X := TauCeti.AlgebraicGeometry.twoChartModel hF hx
  let ιFin := TauCeti.AlgebraicGeometry.twoChartModel.ιFinite hF hx
  let U := finiteChartRing B T x
  let liftF : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of U) :=
    IsOpenImmersion.lift ιFin f.1 f.2.2
  let φRing : U →+* L := (Spec.preimage liftF).hom
  have hφ_B (b : B) : φRing (algebraMap B U b) = algebraMap B L b := by
    have hover : liftF ≫ Spec.map (CommRingCat.ofHom (algebraMap B U)) =
        Spec.map (CommRingCat.ofHom (algebraMap B L)) := by
      have hoverFin : ιFin ≫ (X ↘ Spec (.of B)) =
          Spec.map (CommRingCat.ofHom (algebraMap B U)) :=
        TauCeti.AlgebraicGeometry.twoChartModel.ιFinite_over (hF := hF) (hx := hx)
      calc liftF ≫ Spec.map (CommRingCat.ofHom (algebraMap B U))
          = liftF ≫ (ιFin ≫ (X ↘ Spec (.of B))) := by rw [hoverFin]
        _ = (liftF ≫ ιFin) ≫ (X ↘ Spec (.of B)) := by rw [Category.assoc]
        _ = f.1 ≫ (X ↘ Spec (.of B)) := by
            rw [IsOpenImmersion.lift_fac ιFin f.1 f.2.2]
        _ = Spec.map (CommRingCat.ofHom (algebraMap B L)) := f.2.1
    have hpre := congrArg Spec.preimage hover
    simp only [Spec.preimage_comp, Spec.preimage_map] at hpre
    have hval := congrArg (fun g : CommRingCat.of B ⟶ CommRingCat.of L => g.hom b) hpre
    simpa [φRing, CommRingCat.ofHom_hom] using hval
  exact { toRingHom := φRing, commutes' := hφ_B }


/-- **G04a-2.** A `B`-algebra homomorphism from the finite chart ring `𝒪_x` produces a rational
point of the two-chart model on the finite affine chart. -/
noncomputable def finiteChartAlgHomToPoint
    (hF : TauCeti.IsFunctionField B T) {x : T} (hx : x ≠ 0)
    [Field L] [Algebra B L]
    (φ : finiteChartRing B T x →ₐ[B] L) :
    finiteChartPoints (B := B) (T := T) (L := L) hF hx := by
  classical
  let X := TauCeti.AlgebraicGeometry.twoChartModel hF hx
  let ιFin := TauCeti.AlgebraicGeometry.twoChartModel.ιFinite hF hx
  let U := finiteChartRing B T x
  let f : Spec (CommRingCat.of L) ⟶ X :=
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ ιFin
  have hover : f ≫ (X ↘ Spec (.of B)) =
      Spec.map (CommRingCat.ofHom (algebraMap B L)) := by
    have hoverFin : ιFin ≫ (X ↘ Spec (.of B)) =
        Spec.map (CommRingCat.ofHom (algebraMap B U)) :=
      TauCeti.AlgebraicGeometry.twoChartModel.ιFinite_over (hF := hF) (hx := hx)
    calc f ≫ (X ↘ Spec (.of B))
        = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
            (ιFin ≫ (X ↘ Spec (.of B))) := by
          simp only [f, Category.assoc]
      _ = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap B U)) := by rw [hoverFin]
      _ = Spec.map (CommRingCat.ofHom (φ.toRingHom.comp (algebraMap B U))) := by
          rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      _ = Spec.map (CommRingCat.ofHom (algebraMap B L)) := by
          congr 2
          apply RingHom.ext
          intro b
          exact φ.commutes b
  have hrange : Set.range f ⊆ Set.range ιFin := by
    rintro p ⟨s, rfl⟩
    exact ⟨Spec.map (CommRingCat.ofHom φ.toRingHom) s, rfl⟩
  exact ⟨f, hover, hrange⟩

/-- Left inverse law: mapping a finite-chart rational point to an algebra homomorphism and back
recovers the point. -/
theorem finiteChartAlgHomToPoint_toAlgHom
    (hF : TauCeti.IsFunctionField B T) {x : T} (hx : x ≠ 0)
    [Field L] [Algebra B L]
    (f : finiteChartPoints (B := B) (T := T) (L := L) hF hx) :
    finiteChartAlgHomToPoint hF hx (finiteChartPointToAlgHom hF hx f) = f := by
  classical
  let ιFin := TauCeti.AlgebraicGeometry.twoChartModel.ιFinite hF hx
  let φ := finiteChartPointToAlgHom hF hx f
  let liftF : Spec (CommRingCat.of L) ⟶
      Spec (CommRingCat.of (finiteChartRing B T x)) :=
    IsOpenImmersion.lift ιFin f.1 f.2.2
  have hφ_spec : Spec.map (CommRingCat.ofHom φ.toRingHom) = liftF := by
    change Spec.map (Spec.preimage liftF) = liftF
    exact Spec.map_preimage liftF
  apply Subtype.ext
  show (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ ιFin) = f.1
  rw [hφ_spec]
  exact IsOpenImmersion.lift_fac ιFin f.1 f.2.2

/-- Right inverse law: mapping an algebra homomorphism to a rational point and back recovers the
homomorphism. -/
theorem finiteChartPointToAlgHom_algHomToPoint
    (hF : TauCeti.IsFunctionField B T) {x : T} (hx : x ≠ 0)
    [Field L] [Algebra B L]
    (φ : finiteChartRing B T x →ₐ[B] L) :
    finiteChartPointToAlgHom hF hx (finiteChartAlgHomToPoint hF hx φ) = φ := by
  classical
  let ιFin := TauCeti.AlgebraicGeometry.twoChartModel.ιFinite hF hx
  let f := finiteChartAlgHomToPoint hF hx φ
  let liftF : Spec (CommRingCat.of L) ⟶
      Spec (CommRingCat.of (finiteChartRing B T x)) :=
    IsOpenImmersion.lift ιFin f.1 f.2.2
  have hlift : Spec.map (CommRingCat.ofHom φ.toRingHom) = liftF := by
    apply IsOpenImmersion.lift_uniq ιFin f.1 f.2.2
    rfl
  let φ' := finiteChartPointToAlgHom hF hx f
  apply AlgHom.ext
  intro z
  have hpre : Spec.preimage liftF = CommRingCat.ofHom φ.toRingHom := by
    rw [← hlift, Spec.preimage_map]
  have hval := congrArg (fun g : CommRingCat.of (finiteChartRing B T x) ⟶
      CommRingCat.of L => g.hom z) hpre
  change (Spec.preimage liftF).hom z = φ.toRingHom z
  simpa [CommRingCat.ofHom_hom] using hval

/-- **G04a-1/G04a-2.** Rational points of the two-chart model on the finite affine chart are in
bijection with `B`-algebra homomorphisms from the finite chart ring `𝒪_x`. -/
noncomputable def finiteChartPointsEquivAlgHom
    (hF : TauCeti.IsFunctionField B T) {x : T} (hx : x ≠ 0)
    [Field L] [Algebra B L] :
    finiteChartPoints (B := B) (T := T) (L := L) hF hx ≃
      (finiteChartRing B T x →ₐ[B] L) where
  toFun := finiteChartPointToAlgHom hF hx
  invFun := finiteChartAlgHomToPoint hF hx
  left_inv := finiteChartAlgHomToPoint_toAlgHom hF hx
  right_inv := finiteChartPointToAlgHom_algHomToPoint hF hx


/-- Cardinality form of `finiteChartPointsEquivAlgHom`. -/
theorem natCard_finiteChartPoints_eq_algHom
    (hF : TauCeti.IsFunctionField B T) {x : T} (hx : x ≠ 0)
    [Field L] [Algebra B L] :
    Nat.card (finiteChartPoints (B := B) (T := T) (L := L) hF hx) =
      Nat.card (finiteChartRing B T x →ₐ[B] L) :=
  Nat.card_congr (finiteChartPointsEquivAlgHom hF hx)

/-- Cardinal form of `finiteChartPointsEquivAlgHom`. -/
theorem cardinalMk_finiteChartPoints_eq_algHom
    (hF : TauCeti.IsFunctionField B T) {x : T} (hx : x ≠ 0)
    [Field L] [Algebra B L] :
    Cardinal.mk (finiteChartPoints (B := B) (T := T) (L := L) hF hx) =
      Cardinal.mk (finiteChartRing B T x →ₐ[B] L) :=
  Cardinal.mk_congr (finiteChartPointsEquivAlgHom hF hx)

end FiniteChartPoints

end CarlitzAxSchanuel.Chebotarev

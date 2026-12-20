module

public import CarlitzAxSchanuel.Chebotarev.FiniteChartRationalPointEquiv

@[expose] public section

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

/-! # Affine point counts from the chart decomposition (G05b)

For the two-chart model `X` of `T / B` with parameter `x`, the `L`-valued points of `X` over
`B` split into points on the finite affine chart and points outside it. The outside part has
cardinality at most `[T : B(x)]` (G04b-2), while the chart part is in bijection with
`B`-algebra homomorphisms from the finite chart ring (G04a). Hence the number of affine
points (or of algebra homomorphisms) is at least the total number of curve points minus
`[T : B(x)]`. Threshold arithmetic then turns any lower bound
`#X(L) ≥ |L|/2 + [T : B(x)]` into `#affine(L) ≥ |L|/2`. -/

namespace CarlitzAxSchanuel.Chebotarev

open IntermediateField Polynomial AlgebraicGeometry CategoryTheory
open scoped nonZeroDivisors

universe u

/-- The set of `B`-algebra homomorphisms from a finitely generated `B`-algebra to a finite
field is finite (each hom is determined by the images of finitely many generators). -/
theorem finite_algHom_of_finiteType_of_finite
    {B A F : Type*} [Field B] [CommRing A] [Algebra B A] [Algebra.FiniteType B A]
    [Field F] [Algebra B F] [Finite F] :
    Finite (A →ₐ[B] F) := by
  classical
  have hft : Algebra.FiniteType B A := inferInstance
  obtain ⟨n, f, hsurj⟩ :=
    (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := B) (S := A)).mp hft
  let evalMap : (A →ₐ[B] F) → (Fin n → F) := fun φ i =>
    φ (f (MvPolynomial.X i))
  refine Finite.of_injective evalMap ?_
  intro φ ψ hφψ
  apply AlgHom.ext
  intro a
  obtain ⟨p, rfl⟩ := hsurj a
  have hcomp : φ.comp f = ψ.comp f := by
    apply MvPolynomial.algHom_ext
    intro i
    exact congrFun hφψ i
  exact congrArg (fun g : MvPolynomial (Fin n) B →ₐ[B] F => g p) hcomp

section CurvePointCount

variable {B T L : Type u} [Field B] [Field T] [Algebra B T]

/-- All `L`-valued points of the two-chart model over `B`. -/
abbrev curvePoints
    (hF : TauCeti.IsFunctionField B T) {x : T} (hx : x ≠ 0) [Field L] [Algebra B L] :=
  {f : Spec (CommRingCat.of L) ⟶
      TauCeti.AlgebraicGeometry.twoChartModel hF hx //
    f ≫ (TauCeti.AlgebraicGeometry.twoChartModel hF hx ↘ Spec (.of B)) =
      Spec.map (CommRingCat.ofHom (algebraMap B L))}

/-- `L`-valued points of the two-chart model lying outside the finite affine chart. -/
abbrev offChartPoints
    (hF : TauCeti.IsFunctionField B T) {x : T} (hx : x ≠ 0) [Field L] [Algebra B L] :=
  {f : Spec (CommRingCat.of L) ⟶
      TauCeti.AlgebraicGeometry.twoChartModel hF hx //
    f ≫ (TauCeti.AlgebraicGeometry.twoChartModel hF hx ↘ Spec (.of B)) =
      Spec.map (CommRingCat.ofHom (algebraMap B L)) ∧
    ¬ Set.range f ⊆ Set.range (TauCeti.AlgebraicGeometry.twoChartModel.ιFinite hF hx)}

/-- The decomposition of curve points into finite-chart and off-chart points. -/
noncomputable def curvePointsEquivSum
    (hF : TauCeti.IsFunctionField B T) {x : T} (hx : x ≠ 0)
    [Field L] [Algebra B L] :
    curvePoints (B := B) (T := T) (L := L) hF hx ≃
      finiteChartPoints (B := B) (T := T) (L := L) hF hx ⊕
        offChartPoints (B := B) (T := T) (L := L) hF hx := by
  classical
  let ιFin := TauCeti.AlgebraicGeometry.twoChartModel.ιFinite hF hx
  refine
    { toFun := fun f =>
        if h : Set.range f.1 ⊆ Set.range ιFin then
          Sum.inl ⟨f.1, f.2, h⟩
        else
          Sum.inr ⟨f.1, f.2, h⟩
      invFun := fun s =>
        match s with
        | Sum.inl f => ⟨f.1, f.2.1⟩
        | Sum.inr f => ⟨f.1, f.2.1⟩
      left_inv := fun f => by
        by_cases h : Set.range f.1 ⊆ Set.range ιFin <;> simp [h]
      right_inv := fun s => by
        rcases s with f | f
        · have h : Set.range f.1 ⊆ Set.range ιFin := f.2.2
          simp [h]
        · have h : ¬ Set.range f.1 ⊆ Set.range ιFin := f.2.2
          simp [h] }

/-- Every off-chart rational point is bounded by the extension degree `[T : B(x)]`. -/
theorem natCard_offChartPoints_le_finrank
    (hF : TauCeti.IsFunctionField B T) {x : T} (hx : x ≠ 0)
    (hxt : Transcendental B x) [Field L] [Algebra B L] :
    Nat.card (offChartPoints (B := B) (T := T) (L := L) hF hx) ≤
      Module.finrank B⟮x⟯ T :=
  natCard_rationalPointsOffFiniteChart_le_finrank (B := B) (T := T) (L := L) hF hx hxt

/-- Finite-chart rational points over a finite field are finite. -/
theorem finite_finiteChartPoints_of_finite
    (hF : TauCeti.IsFunctionField B T) {x : T} (hx : x ≠ 0)
    [Field L] [Finite L] [Algebra B L] :
    Finite (finiteChartPoints (B := B) (T := T) (L := L) hF hx) := by
  haveI : Algebra.FiniteType B (finiteChartRing B T x) :=
    TauCeti.finiteType_holomorphyRing_setOf_mem hF x
  haveI : Finite (finiteChartRing B T x →ₐ[B] L) :=
    finite_algHom_of_finiteType_of_finite
  exact Finite.of_injective (finiteChartPointsEquivAlgHom hF hx)
    (finiteChartPointsEquivAlgHom hF hx).injective

/-- Off-chart rational points are finite from the chart-complement cardinal bound. -/
theorem finite_offChartPoints
    (hF : TauCeti.IsFunctionField B T) {x : T} (hx : x ≠ 0)
    (hxt : Transcendental B x) [Field L] [Algebra B L] :
    Finite (offChartPoints (B := B) (T := T) (L := L) hF hx) := by
  have hcard := cardinalMk_rationalPointsOffFiniteChart_le_finrank
    (B := B) (T := T) (L := L) hF hx hxt
  exact Cardinal.lt_aleph0_iff_finite.mp
    (lt_of_le_of_lt hcard (Cardinal.natCast_lt_aleph0
      (n := Module.finrank B⟮x⟯ T)))

/-- All curve points over a finite field are finite. -/
theorem finite_curvePoints_of_finite
    (hF : TauCeti.IsFunctionField B T) {x : T} (hx : x ≠ 0)
    (hxt : Transcendental B x) [Field L] [Finite L] [Algebra B L] :
    Finite (curvePoints (B := B) (T := T) (L := L) hF hx) := by
  classical
  haveI : Finite (finiteChartPoints (B := B) (T := T) (L := L) hF hx) :=
    finite_finiteChartPoints_of_finite (B := B) (T := T) (L := L) hF hx
  haveI : Finite (offChartPoints (B := B) (T := T) (L := L) hF hx) :=
    finite_offChartPoints (B := B) (T := T) (L := L) hF hx hxt
  haveI : Finite (finiteChartPoints (B := B) (T := T) (L := L) hF hx ⊕
      offChartPoints (B := B) (T := T) (L := L) hF hx) := inferInstance
  let e := curvePointsEquivSum (B := B) (T := T) (L := L) hF hx
  exact Finite.of_injective (fun x => e x) e.injective

/-- **G05b-1 (generic count form).** The number of curve points is at most the number of
finite-chart algebra homomorphisms plus `[T : B(x)]`. -/
theorem natCard_curvePoints_le_algHom_add_finrank
    (hF : TauCeti.IsFunctionField B T) {x : T} (hx : x ≠ 0)
    (hxt : Transcendental B x) [Field L] [Algebra B L]
    [Finite (curvePoints (B := B) (T := T) (L := L) hF hx)] :
    Nat.card (curvePoints (B := B) (T := T) (L := L) hF hx) ≤
      Nat.card (finiteChartRing B T x →ₐ[B] L) + Module.finrank B⟮x⟯ T := by
  classical
  let CP := curvePoints (B := B) (T := T) (L := L) hF hx
  let FP := finiteChartPoints (B := B) (T := T) (L := L) hF hx
  let OP := offChartPoints (B := B) (T := T) (L := L) hF hx
  haveI : Finite FP := Finite.of_injective
    (fun f : FP => (⟨f.1, f.2.1⟩ : CP))
    (fun f g h => Subtype.ext (congrArg (fun z : CP => z.1) h))
  haveI : Finite OP := Finite.of_injective
    (fun f : OP => (⟨f.1, f.2.1⟩ : CP))
    (fun f g h => Subtype.ext (congrArg (fun z : CP => z.1) h))
  have hsum : Nat.card CP = Nat.card FP + Nat.card OP := by
    calc Nat.card CP = Nat.card (FP ⊕ OP) :=
          Nat.card_congr (curvePointsEquivSum (B := B) (T := T) (L := L) hF hx)
      _ = Nat.card FP + Nat.card OP := Nat.card_sum
  have hon : Nat.card FP = Nat.card (finiteChartRing B T x →ₐ[B] L) :=
    natCard_finiteChartPoints_eq_algHom (B := B) (T := T) (L := L) hF hx
  have hoff : Nat.card OP ≤ Module.finrank B⟮x⟯ T :=
    natCard_offChartPoints_le_finrank (B := B) (T := T) (L := L) hF hx hxt
  calc Nat.card CP = Nat.card FP + Nat.card OP := hsum
    _ = Nat.card (finiteChartRing B T x →ₐ[B] L) + Nat.card OP := by rw [hon]
    _ ≤ Nat.card (finiteChartRing B T x →ₐ[B] L) + Module.finrank B⟮x⟯ T :=
        Nat.add_le_add_left hoff _

/-- **G05b-1 (subtraction form).** The number of finite-chart points (hence algebra
homomorphisms) is at least the number of curve points minus `[T : B(x)]`. -/
theorem natCard_curvePoints_sub_finrank_le_algHom
    (hF : TauCeti.IsFunctionField B T) {x : T} (hx : x ≠ 0)
    (hxt : Transcendental B x) [Field L] [Algebra B L]
    [Finite (curvePoints (B := B) (T := T) (L := L) hF hx)] :
    Nat.card (curvePoints (B := B) (T := T) (L := L) hF hx) -
        Module.finrank B⟮x⟯ T ≤
      Nat.card (finiteChartRing B T x →ₐ[B] L) := by
  have h := natCard_curvePoints_le_algHom_add_finrank (B := B) (T := T) (L := L)
    hF hx hxt
  omega

/-- **G05b-1 (finite-field form).** For finite `L`, the affine hom count is at least the
curve point count minus `[T : B(x)]`, with no separate finiteness hypothesis. -/
theorem natCard_curvePoints_sub_finrank_le_algHom_of_finite
    (hF : TauCeti.IsFunctionField B T) {x : T} (hx : x ≠ 0)
    (hxt : Transcendental B x) [Field L] [Finite L] [Algebra B L] :
    Nat.card (curvePoints (B := B) (T := T) (L := L) hF hx) -
        Module.finrank B⟮x⟯ T ≤
      Nat.card (finiteChartRing B T x →ₐ[B] L) := by
  haveI : Finite (curvePoints (B := B) (T := T) (L := L) hF hx) :=
    finite_curvePoints_of_finite (B := B) (T := T) (L := L) hF hx hxt
  exact natCard_curvePoints_sub_finrank_le_algHom (B := B) (T := T) (L := L) hF hx hxt

/-- **G05b-1 (finite-field addition form).** -/
theorem natCard_curvePoints_le_algHom_add_finrank_of_finite
    (hF : TauCeti.IsFunctionField B T) {x : T} (hx : x ≠ 0)
    (hxt : Transcendental B x) [Field L] [Finite L] [Algebra B L] :
    Nat.card (curvePoints (B := B) (T := T) (L := L) hF hx) ≤
      Nat.card (finiteChartRing B T x →ₐ[B] L) + Module.finrank B⟮x⟯ T := by
  haveI : Finite (curvePoints (B := B) (T := T) (L := L) hF hx) :=
    finite_curvePoints_of_finite (B := B) (T := T) (L := L) hF hx hxt
  exact natCard_curvePoints_le_algHom_add_finrank (B := B) (T := T) (L := L) hF hx hxt

/-- **G05b-2 (threshold arithmetic).** If the curve point count is at least
`|L|/2 + [T : B(x)]`, then the affine evaluation/hom count is at least `|L|/2`. -/
theorem half_card_le_natCard_algHom
    (hF : TauCeti.IsFunctionField B T) {x : T} (hx : x ≠ 0)
    (hxt : Transcendental B x) [Field L] [Finite L] [Algebra B L]
    (hcurve : Nat.card L / 2 + Module.finrank B⟮x⟯ T ≤
      Nat.card (curvePoints (B := B) (T := T) (L := L) hF hx)) :
    Nat.card L / 2 ≤ Nat.card (finiteChartRing B T x →ₐ[B] L) := by
  have hcount := natCard_curvePoints_sub_finrank_le_algHom_of_finite
    (B := B) (T := T) (L := L) hF hx hxt
  omega

end CurvePointCount

section Thresholds

/-- Generic threshold lemma: if `curve ≤ affine + C` and `Q/2 + C ≤ curve`, then
`Q/2 ≤ affine`. -/
theorem half_le_of_le_add_of_half_add_le {curve affine C Q : ℕ}
    (hcount : curve ≤ affine + C) (hcurve : Q / 2 + C ≤ curve) :
    Q / 2 ≤ affine := by
  omega

/-- For any eventual positive fraction `1/2` at the threshold `C`; the same form for an
arbitrary denominator when `Q` is divisible accordingly. -/
theorem quarter_le_of_le_add_of_quarter_add_le {curve affine C Q : ℕ}
    (hcount : curve ≤ affine + C) (hcurve : Q / 4 + C ≤ curve) :
    Q / 4 ≤ affine := by
  omega

end Thresholds

end CarlitzAxSchanuel.Chebotarev

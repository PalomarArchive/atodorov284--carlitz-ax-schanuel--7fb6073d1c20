module

public import CarlitzAxSchanuel.Chebotarev.ZetaEulerProduct
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Fibre
public import Mathlib.FieldTheory.Finite.GaloisField

/-! # Rational point counts and the Euler logarithmic derivative -/

@[expose] public section

namespace CarlitzAxSchanuel.Chebotarev

open TauCeti AlgebraicGeometry PowerSeries

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The filtered place-degree sum equals the logarithmic derivative coefficient. -/
lemma sum_places_dvd_eq (hF : IsFunctionField k F) [Finite k] (m : ℕ) :
    (∑ P ∈ ((Place.finite_setOf_degree_le hF m).toFinset.filter
        (fun P : Place k F => P.degree ∣ m)), P.degree) =
      logDerivCoeffNat (k := k) (F := F) m := by
  classical
  let S := (Place.finite_setOf_degree_le hF m).toFinset
  rw [logDerivCoeffNat_eq_placeSum hF m]
  rw [← Finset.sum_filter (p := fun P => P.degree ∣ m) (f := fun P => P.degree) (s := S)]

/-- A rational place of a constant extension gives an embedding of the residue field of the
restricted place into the new constants. -/
noncomputable def residueEmbeddingOfDegreeOne
    {k' F' : Type*} [Field k'] [Field F'] [Algebra k k'] [Algebra k F'] [Algebra k' F']
    [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
    [Algebra.IsIntegral F F']
    (P' : Place k' F') (hP' : P'.degree = 1) :
    (P'.restrict k F).ResidueField →ₐ[k] k' := by
  letI : Algebra k P'.ResidueField :=
    ((algebraMap k' P'.ResidueField).comp (algebraMap k k')).toAlgebra
  haveI : IsScalarTower k k' P'.ResidueField :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower k (P'.restrict k F).ResidueField P'.ResidueField :=
    IsScalarTower.of_algebraMap_eq fun c =>
      (Place.algebraMap_residueField_algebraMap P' c).symm
  let ι : (P'.restrict k F).ResidueField →ₐ[k] P'.ResidueField :=
    IsScalarTower.toAlgHom k _ _
  let e : P'.ResidueField ≃ₐ[k'] k' :=
    (Place.residueFieldEquivOfDegreeEqOne P' hP').symm
  exact (e.restrictScalars k).toAlgHom.comp ι

/-- **Rational point counts from the Euler logarithmic derivative.** For a finite exact constant
field, the number of degree-one places in any finite constant extension `F' = F · k'` of degree
`m` over `k` equals the `m`-th coefficient `∑_{d | m} d · (#places of degree d)` of the Euler
logarithmic derivative of the curve zeta function. -/
theorem ncard_rationalPlaces_eq_logDerivCoeffNat
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) [Finite k]
    {k' F' : Type*} [Field k'] [Finite k'] [Algebra k k']
    [Field F'] [Algebra k' F'] [Algebra F F'] [Algebra k F']
    [IsScalarTower k k' F'] [IsScalarTower k F F']
    [Normal k k']
    (hcomp : constantCompositum F k' F' = ⊤) (m : ℕ)
    (hfin : Module.finrank k k' = m) :
    Nat.card {P' : Place k' F' // P'.degree = 1} =
      logDerivCoeffNat (k := k) (F := F) m := by
  classical
  have : FiniteDimensional k k' := Module.Finite.of_finite
  have : Algebra.IsAlgebraic k k' := Algebra.IsAlgebraic.of_finite k k'
  have : FiniteDimensional F F' := finiteDimensional_of_constantCompositum_eq_top
    (k := k) (k' := k') (F := F) (F' := F') hcomp
  have : Algebra.IsIntegral F F' := Algebra.IsIntegral.of_finite F F'
  have : Algebra.IsIntegral k k' := Algebra.IsAlgebraic.isIntegral
  have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top hcomp
  have hm : 0 < m := by
    rw [← hfin]
    exact Module.finrank_pos
  let Pdeg := {P : Place k F // P.degree ∣ m}
  have hSfin : Finite {P : Place k F // P.degree ≤ m} :=
    (Place.finite_setOf_degree_le hF m).to_subtype
  have hPdegFin : Finite Pdeg := by
    refine Finite.of_injective
      (fun P : Pdeg => (⟨P.1, Nat.le_of_dvd hm P.2⟩ : {P : Place k F // P.degree ≤ m})) ?_
    intro a b h
    exact Subtype.ext (congrArg (fun z : {P : Place k F // P.degree ≤ m} => z.1) h)
  let : Fintype Pdeg := Fintype.ofFinite Pdeg
  let rmap : {P' : Place k' F' // P'.degree = 1} → Pdeg := fun P' =>
    ⟨P'.1.restrict k F, by
      have hφ : Nonempty ((P'.1.restrict k F).ResidueField →ₐ[k] k') :=
        ⟨residueEmbeddingOfDegreeOne P'.1 P'.2⟩
      have hdvd := (FiniteField.nonempty_algHom_iff_finrank_dvd).mp hφ
      rw [Place.degree_eq_finrank, ← hfin]
      exact hdvd⟩
  let Rat := {P' : Place k' F' // P'.degree = 1}
  have hRatFin : Finite Rat := by
    have hR1 : Finite {P' : Place k' F' // P'.degree ≤ 1} :=
      (Place.finite_setOf_degree_le hF' 1).to_subtype
    refine Finite.of_injective
      (fun P' : Rat => (⟨P'.1, le_of_eq P'.2⟩ : {P' : Place k' F' // P'.degree ≤ 1})) ?_
    intro a b h
    exact Subtype.ext (congrArg (fun z : {P : Place k' F' // P.degree ≤ 1} => z.1) h)
  have hfib : ∀ P : Pdeg,
      Nat.card {P' : {P' : Place k' F' // P'.degree = 1} // rmap P' = P} = P.1.degree := by
    intro P
    have hdvd : Module.finrank k P.1.ResidueField ∣ Module.finrank k k' := by
      have h1 : Module.finrank k P.1.ResidueField = P.1.degree :=
        (Place.degree_eq_finrank P.1).symm
      rw [h1, hfin]
      exact P.2
    obtain ⟨φ⟩ := (FiniteField.nonempty_algHom_iff_finrank_dvd).mpr hdvd
    have hcard := Place.ncard_setOf_restrict_eq_eq_degree_of_constantCompositum_eq_top
      hF hex hcomp P.1 φ
    let e : {P' : {P' : Place k' F' // P'.degree = 1} // rmap P' = P} ≃
        {P' : Place k' F' // P'.restrict k F = P.1} :=
      { toFun := fun P' => ⟨P'.1.1, by
          have h := congrArg Subtype.val P'.2
          simpa [rmap] using h⟩
        invFun := fun P' =>
          ⟨⟨P'.1, Place.degree_eq_one_of_constantCompositum_eq_top hF hex hcomp P'.1 (by
              rw [P'.2]; exact φ)⟩,
            Subtype.ext P'.2⟩
        left_inv := fun P' => by apply Subtype.ext; rfl
        right_inv := fun P' => by apply Subtype.ext; rfl }
    rw [Nat.card_congr e, ← Set.ncard_ofPred, hcard]
  have hcardRat : Nat.card {P' : Place k' F' // P'.degree = 1} =
      ∑ P : Pdeg, P.1.degree := by
    rw [Nat.card_congr (Equiv.sigmaFiberEquiv rmap).symm, Nat.card_sigma]
    exact Finset.sum_congr rfl fun P _ => hfib P
  rw [hcardRat]
  let S := (Place.finite_setOf_degree_le hF m).toFinset
  have himg : S.filter (fun P => P.degree ∣ m) =
      Finset.univ.image (fun P : Pdeg => P.1) := by
    ext P
    simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨⟨P, h.2⟩, rfl⟩
    · rintro ⟨Q, rfl⟩
      exact ⟨Nat.le_of_dvd hm Q.2, Q.2⟩
  have hsumImage : (∑ P ∈ S.filter (fun P => P.degree ∣ m), P.degree) =
      ∑ P : Pdeg, P.1.degree := by
    rw [himg, Finset.sum_image (f := fun P : Place k F => P.degree)
      (g := fun P : Pdeg => P.1) (by intro a _ b _ h; exact Subtype.ext h)]
  rw [← hsumImage, sum_places_dvd_eq hF m]

end CarlitzAxSchanuel.Chebotarev

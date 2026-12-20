module

public import CarlitzAxSchanuel.Chebotarev.TwistFrobeniusCount
public import CarlitzAxSchanuel.Chebotarev.ZetaThreeQuarters
public import CarlitzAxSchanuel.Chebotarev.ZetaUnconditional
public import CarlitzAxSchanuel.Chebotarev.DegreeIndexOne
public import CarlitzAxSchanuel.Chebotarev.Constants
public import CarlitzAxSchanuel.Chebotarev.TwoChartModelGeometricIntegral
public import CarlitzAxSchanuel.Chebotarev.TwistFunctionFieldData
public import Mathlib.FieldTheory.Finite.Extension
public import CarlitzAxSchanuel.Chebotarev.TwoChartInfinityBound
public import TauCeti.FieldTheory.FunctionField.Place.BoundedDegree
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Degree
public import TauCeti.FieldTheory.FunctionField.Place.Zeros
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order

@[expose] public section

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 800000

/-! # I01a assembly: cofinal Frobenius counts from the twist and zeta count -/

namespace CarlitzAxSchanuel.Chebotarev

open Polynomial PowerSeries Filter Topology IntermediateField

universe u

/-- Existence of a finite normal constant extension of any prescribed finite degree. -/
theorem exists_constantExtension_degree_normal
    {k F : Type*} [Field k] [Field F] [Algebra k F] [Finite k]
    (n : ℕ) [NeZero n] :
    ∃ (F' : IntermediateField F (AlgebraicClosure F)) (k' : IntermediateField k F'),
      Normal k k' ∧ FiniteDimensional k k' ∧ Module.finrank k k' = n ∧
        TauCeti.constantCompositum F k' F' = ⊤ := by
  classical
  obtain ⟨p, hp⟩ := CharP.exists k
  haveI : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  let f : Polynomial k := Polynomial.X ^ (Nat.card k ^ n) - Polynomial.X
  obtain ⟨F', k', hfin, hnorm, _, _, htop⟩ :=
    TauCeti.exists_finiteDimensional_normal_splits_constantCompositum_eq_top
      (k := k) (F := F) f
  refine ⟨F', k', hnorm, hfin, ?_, htop⟩
  let E := FiniteField.Extension k p n
  let e1 : k' ≃ₐ[k] Polynomial.SplittingField f :=
    Polynomial.IsSplittingField.algEquiv (K := k) (L := k') f
  let e2 : E ≃ₐ[k] Polynomial.SplittingField f :=
    Polynomial.IsSplittingField.algEquiv (K := k) (L := E) f
  have h1 : Module.finrank k k' = Module.finrank k E :=
    (e1.trans e2.symm).toLinearEquiv.finrank_eq
  rw [h1, FiniteField.finrank_extension]


/-- The full constant field `algebraicClosure Fq T` of the twist fixed field is finite. -/
theorem finite_algebraicClosure_fixedField
    {Fq : Type u} [Field Fq] [Fintype Fq]
    (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
    (K : Type u) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K]
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K) :
    let T : IntermediateField (RatFunc Fq) (twistCompositum (Fq := Fq) p n K) :=
      twistFixedField (Fq := Fq) p n K Δ
    Finite (algebraicClosure Fq T) := by
  classical
  intro T
  letI : Algebra (RatFunc Fq) T := inferInstance
  letI : Algebra Fq[X] T :=
    ((algebraMap (RatFunc Fq) T).comp (algebraMap Fq[X] (RatFunc Fq))).toAlgebra
  haveI : IsScalarTower Fq[X] (RatFunc Fq) T :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FiniteDimensional (RatFunc Fq) T :=
    IntermediateField.finiteDimensional_left T
  exact finite_constantField (Fq := Fq) (K := T)

/-- Over a finite exact constant field, the degree index of a finite Galois constant
extension of a rational function field is one. -/
theorem degreeIndex_one_swap_test
    {k F : Type*} [Field k] [Field F] [Algebra k F] [Finite k]
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    degreeIndex hF = 1 :=
  degreeIndex_eq_one_of_isIntegrallyClosedIn hF hex

/-- The fixed field `T = L ^ <Δ>` has degree index one over its full constant field
`LA = algebraicClosure Fq T`. -/
theorem degreeIndex_algebraicClosure_fixedField_eq_one
    {Fq : Type u} [Field Fq] [Fintype Fq]
    (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
    (K : Type u) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K) :
    degreeIndex (isFunctionField_algebraicClosure_fixedField
      (Fq := Fq) p n K Δ) = 1 := by
  classical
  let T : IntermediateField (RatFunc Fq) (twistCompositum (Fq := Fq) p n K) :=
    twistFixedField (Fq := Fq) p n K Δ
  let LA : IntermediateField Fq T := algebraicClosure Fq T
  let L := twistCompositum (Fq := Fq) p n K
  letI : Algebra (RatFunc Fq) T := inferInstance
  letI : Algebra Fq[X] T :=
    ((algebraMap (RatFunc Fq) T).comp (algebraMap Fq[X] (RatFunc Fq))).toAlgebra
  haveI : IsScalarTower Fq[X] (RatFunc Fq) T :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FiniteDimensional (RatFunc Fq) T :=
    IntermediateField.finiteDimensional_left T
  haveI : Finite LA := finite_constantField (Fq := Fq) (K := T)
  exact degreeIndex_eq_one_of_isIntegrallyClosedIn
    (isFunctionField_algebraicClosure_fixedField (Fq := Fq) p n K Δ)
    (isIntegrallyClosedIn_algebraicClosure (k := Fq) (F := T))


/-- **Finite-chart rational places after subtracting the pole places.** If a constant
extension `F' = F · k'` has at least `3/4 |k'|` rational places, then at least
`3/4 |k'| - [F : k(x)]` of them are finite at `x`. -/
theorem finiteChart_places_ge_three_quarters_sub_finrank
    {k F k' F' : Type u} [Field k] [Field F] [Field k'] [Field F']
    [Algebra k F] [Algebra k k'] [Algebra k' F'] [Algebra F F'] [Algebra k F']
    [IsScalarTower k k' F'] [IsScalarTower k F F']
    [Finite k] [Finite k'] [FiniteDimensional k k']
    (hF : TauCeti.IsFunctionField k F) (_hex : IsIntegrallyClosedIn k F)
    (hcomp : TauCeti.constantCompositum F k' F' = ⊤)
    {x : F} (_hx : Transcendental k x)
    (hx' : Transcendental k' (algebraMap F F' x))
    (hD : Module.finrank k'⟮algebraMap F F' x⟯ F' = Module.finrank k⟮x⟯ F)
    (hcount : (3 / 4 : ℝ) * (Nat.card k' : ℝ) ≤
      (Nat.card {P' : TauCeti.Place k' F' // P'.degree = 1} : ℝ)) :
    (3 / 4 : ℝ) * (Nat.card k' : ℝ) - Module.finrank k⟮x⟯ F ≤
      (Nat.card {P' : TauCeti.Place k' F' // P'.degree = 1 ∧
        algebraMap F F' x ∈ P'.integers} : ℝ) := by
  classical
  let hF' : TauCeti.IsFunctionField k' F' := hF.of_constantCompositum_eq_top hcomp
  let Total : Set (TauCeti.Place k' F') := {P' | P'.degree = 1}
  let Fin : Set (TauCeti.Place k' F') :=
    {P' | P'.degree = 1 ∧ algebraMap F F' x ∈ P'.integers}
  let Off : Set (TauCeti.Place k' F') :=
    {P' | P'.degree = 1 ∧ algebraMap F F' x ∉ P'.integers}
  have hTotal_fin : Total.Finite :=
    (TauCeti.Place.finite_setOf_degree_le hF' 1).subset (by
      intro P hP
      exact le_of_eq hP)
  have hFin_fin : Fin.Finite := hTotal_fin.subset (by intro P hP; exact hP.1)
  have hOff_fin : Off.Finite := hTotal_fin.subset (by intro P hP; exact hP.1)
  have hdisj : Disjoint Fin Off := by
    rw [Set.disjoint_left]
    intro P h1 h2
    exact h2.2 h1.2
  have hunion : Total = Fin ∪ Off := by
    ext P
    simp only [Total, Fin, Off, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro hd
      by_cases hmem : algebraMap F F' x ∈ P.integers
      · exact Or.inl ⟨hd, hmem⟩
      · exact Or.inr ⟨hd, hmem⟩
    · rintro (⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
  have hsum : Total.ncard = Fin.ncard + Off.ncard := by
    rw [hunion, Set.ncard_union_eq hdisj hFin_fin hOff_fin]
  have hTotalReal : (3 / 4 : ℝ) * (Nat.card k' : ℝ) ≤ (Total.ncard : ℝ) := by
    change (3 / 4 : ℝ) * (Nat.card k' : ℝ) ≤
      (({P' : TauCeti.Place k' F' | P'.degree = 1}).ncard : ℝ)
    rw [Set.ncard_ofPred]
    exact hcount
  have hOffReal : (Off.ncard : ℝ) ≤ (Module.finrank k⟮x⟯ F : ℝ) := by
    have hoff := ncard_places_not_mem_integers_le_finrank hF' hx'
    have hOffAllFin : {P' : TauCeti.Place k' F' |
        algebraMap F F' x ∉ P'.integers}.Finite := by
      refine (TauCeti.Place.finite_setOf_ord_neg hF'
        (algebraMap F F' x)).subset ?_
      intro P hP
      rw [Set.mem_ofPred_eq] at hP ⊢
      rw [P.mem_integers_iff_ord_nonneg] at hP
      exact lt_of_not_ge hP
    have hsub : Off.ncard ≤ {P' : TauCeti.Place k' F' |
        algebraMap F F' x ∉ P'.integers}.ncard := by
      apply Set.ncard_le_ncard (ht := hOffAllFin)
      intro P hP
      exact hP.2
    have hD' := hsub.trans hoff
    rw [hD] at hD'
    exact_mod_cast hD'
  have hFinReal : (Fin.ncard : ℝ) =
      (Nat.card {P' : TauCeti.Place k' F' // P'.degree = 1 ∧
        algebraMap F F' x ∈ P'.integers} : ℝ) := by
    rw [Set.ncard_ofPred]
  have hcast : (Total.ncard : ℝ) ≤ (Fin.ncard : ℝ) + (Off.ncard : ℝ) := by
    exact_mod_cast (le_of_eq hsum)
  rw [← hFinReal]
  linarith


/-- Packaged data for a finite normal constant extension with many finite-chart rational
places. -/
structure ConstantExtensionPlaceData
    (k F : Type u) [Field k] [Field F] [Algebra k F] (x : F) (r j : ℕ) where
  k' : Type u
  F' : Type u
  [fieldK' : Field k']
  [fieldF' : Field F']
  [algebraKK' : Algebra k k']
  [algebraK'F' : Algebra k' F']
  [algebraFF' : Algebra F F']
  [algebraKF' : Algebra k F']
  [towerKK'F' : IsScalarTower k k' F']
  [towerKFF' : IsScalarTower k F F']
  normal : Normal k k'
  finiteDim : FiniteDimensional k k'
  finrank_eq : Module.finrank k k' = 1 + r * j
  compositum_top : TauCeti.constantCompositum F k' F' = ⊤
  card_eq : Nat.card k' = Nat.card k ^ (1 + r * j)
  places_lower : (Nat.card k' : ℝ) / 2 ≤
    (Nat.card {P' : TauCeti.Place k' F' // P'.degree = 1 ∧
      algebraMap F F' x ∈ P'.integers} : ℝ)

/-- **Cofinal finite-chart rational places.** If `F / k` is a function field over a finite
exact constant field with degree index one and `x` is transcendental, then for arbitrarily
large extension degrees `m = 1 + r*j` (with `r > 0`) there is a normal constant extension
`F' = F · k'` whose `F'/k'` has at least `|k'|/2` degree-one places finite at `x`. -/
theorem exists_cofinal_finiteChart_places
    {k F : Type u} [Field k] [Field F] [Algebra k F] [Finite k]
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hdeg : degreeIndex hF = 1)
    (P : Polynomial ℚ)
    (hP : curveZetaSeries k F *
      (zetaDenominator (Nat.card k : ℚ) (degreeIndex hF) : PowerSeries ℚ) =
        (P : PowerSeries ℚ))
    {x : F} (hx : Transcendental k x)
    (r : ℕ) (hr : 0 < r) (j₀ : ℕ) :
    ∃ j ≥ j₀, ∃ (F' : IntermediateField F (AlgebraicClosure F))
      (k' : IntermediateField k F'),
      Normal k k' ∧ FiniteDimensional k k' ∧
        Module.finrank k k' = 1 + r * j ∧
        TauCeti.constantCompositum F k' F' = ⊤ ∧
        (Nat.card k' : ℝ) / 2 ≤
          (Nat.card {P' : TauCeti.Place k' F' // P'.degree = 1 ∧
            algebraMap F F' x ∈ P'.integers} : ℝ) := by
  classical
  let C : ℕ := Module.finrank k⟮x⟯ F
  have hCpos : 0 < C := by
    haveI : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx
    dsimp [C]
    exact Module.finrank_pos
  let j₀' : ℕ := max j₀ (4 * C)
  obtain ⟨j, hj, hcount⟩ :=
    exists_cofinal_rationalPlaces_ge_three_quarters_shift_unconditional
      (k := k) (F := F) hF hex hdeg P hP 1 (by norm_num) r hr j₀'
  refine ⟨j, le_trans (le_max_left _ _) hj, ?_⟩
  let m : ℕ := 1 + r * j
  have hmpos : 0 < m := by dsimp [m]; omega
  haveI : NeZero m := ⟨hmpos.ne'⟩
  obtain ⟨F', k', hnorm, hfin, hrank, htop⟩ :=
    exists_constantExtension_degree_normal (k := k) (F := F) m
  haveI : FiniteDimensional k k' := hfin
  haveI : Normal k k' := hnorm
  haveI : Finite k' := Module.finite_of_finite k
  refine ⟨F', k', hnorm, hfin, hrank, htop, ?_⟩
  have hrankr : Module.finrank k k' = 1 + r * j := by simpa [m] using hrank
  have hplaces := hcount k' F' htop hrankr
  have hcardk' : Nat.card k' = Nat.card k ^ (1 + r * j) := by
    rw [Module.natCard_eq_pow_finrank (K := k) (V := k'), hrankr]
  have hcount' : (3 / 4 : ℝ) * (Nat.card k' : ℝ) ≤
      (Nat.card {P' : TauCeti.Place k' F' // P'.degree = 1} : ℝ) := by
    rw [hcardk']
    push_cast
    exact hplaces
  have hxL : Transcendental k (algebraMap F F' x) :=
    (transcendental_algebraMap_iff (algebraMap F F').injective).mpr hx
  haveI : Algebra.IsAlgebraic k k' := Algebra.IsAlgebraic.of_finite k k'
  have hx' : Transcendental k' (algebraMap F F' x) :=
    (Algebra.IsAlgebraic.transcendental_iff k k').mp hxL
  haveI : PerfectField k := inferInstance
  haveI : Algebra.IsSeparable k k' := inferInstance
  have hD : Module.finrank k'⟮algebraMap F F' x⟯ F' = Module.finrank k⟮x⟯ F :=
    TauCeti.finrank_over_adjoin_simple_eq_of_constantCompositum_eq_top
      (k := k) (F := F) (k' := k') (F' := F') hex htop x
  have hcf := finiteChart_places_ge_three_quarters_sub_finrank (k := k) (F := F)
    (k' := k') (F' := F') hF hex htop hx hx' hD hcount'
  -- Exponential domination: `[F : k(x)] ≤ |k'| / 4` for the chosen `j`.
  have hq2 : 2 ≤ Nat.card k := by
    have h := Finite.one_lt_card (α := k)
    omega
  have hjm : j ≤ m := by
    have h1 : j ≤ r * j := by
      simpa [mul_comm] using Nat.le_mul_of_pos_left j hr
    dsimp [m]
    omega
  have hqpow_ge : 2 ^ j ≤ Nat.card k ^ m := by
    calc
      2 ^ j ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hjm
      _ ≤ Nat.card k ^ m := Nat.pow_le_pow_left hq2 _
  have hjC : 4 * C ≤ j := (le_max_right j₀ (4 * C)).trans hj
  have hlarge_nat : 4 * C < Nat.card k ^ m := by
    have hlt : 4 * C < 2 ^ (4 * C) := Nat.lt_two_pow_self
    have hpowle : 2 ^ (4 * C) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hjC
    exact lt_of_lt_of_le hlt (le_trans hpowle hqpow_ge)
  have hcardk'q : Nat.card k' = Nat.card k ^ m := by
    rw [hcardk']
  have hCsmall : (Module.finrank k⟮x⟯ F : ℝ) ≤ (Nat.card k' : ℝ) / 4 := by
    rw [hcardk'q]
    have hcast : (4 * Module.finrank k⟮x⟯ F : ℕ) < Nat.card k ^ m := by
      simpa [C] using hlarge_nat
    have hcastR : (4 * Module.finrank k⟮x⟯ F : ℝ) < (Nat.card k ^ m : ℝ) := by
      exact_mod_cast hcast
    rw [Nat.cast_pow]
    linarith
  have hfinal := hcf
  linarith


/-- Packaged form of `exists_cofinal_finiteChart_places`. -/
theorem exists_cofinal_finiteChart_places_data
    {k F : Type u} [Field k] [Field F] [Algebra k F] [Finite k]
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hdeg : degreeIndex hF = 1)
    (P : Polynomial ℚ)
    (hP : curveZetaSeries k F *
      (zetaDenominator (Nat.card k : ℚ) (degreeIndex hF) : PowerSeries ℚ) =
        (P : PowerSeries ℚ))
    {x : F} (hx : Transcendental k x)
    (r : ℕ) (hr : 0 < r) (j₀ : ℕ) :
    ∃ j ≥ j₀, Nonempty (ConstantExtensionPlaceData k F x r j) := by
  obtain ⟨j, hj, F', k', hnorm, hfin, hrank, htop, hplaces⟩ :=
    exists_cofinal_finiteChart_places hF hex hdeg P hP hx r hr j₀
  refine ⟨j, hj, ?_⟩
  haveI : Finite k' := Module.finite_of_finite k
  refine ⟨{
    k' := k'
    F' := F'
    normal := hnorm
    finiteDim := hfin
    finrank_eq := hrank
    compositum_top := htop
    card_eq := ?_
    places_lower := hplaces }⟩
  have hcardk' : Nat.card k' = Nat.card k ^ (1 + r * j) := by
    rw [Module.natCard_eq_pow_finrank (K := k) (V := k'), hrank]
  exact hcardk' 


/-- Finite-chart degree-one places with residue value `c` at a transcendental `x` form a subset
of one fibre of the restriction map to `k(x)`, hence number at most `[F : k(x)]`. -/
theorem ncard_degreeOne_places_residue_eq_le
    {k F : Type u} [Field k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) {x : F} (hx : Transcendental k x) (c : k) :
    {P' : TauCeti.Place k F | P'.degree = 1 ∧
      ∃ hxP : x ∈ P'.integers,
        IsLocalRing.residue P'.integers ⟨x, hxP⟩ =
          algebraMap k P'.ResidueField c}.ncard ≤
      Module.finrank k⟮x⟯ F := by
  classical
  let E0 : IntermediateField k F := k⟮x⟯
  let xE : E0 := ⟨x, IntermediateField.subset_adjoin k {x} (Set.mem_singleton x)⟩
  let eRat : RatFunc k ≃ₐ[k] E0 := RatFunc.algEquivOfTranscendental x hx
  have heRat_X : eRat RatFunc.X = xE := by
    apply Subtype.ext
    exact RatFunc.algEquivOfTranscendental_X x hx
  let Qc : TauCeti.Place k E0 :=
    (TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C c)).map eRat
  haveI : FiniteDimensional E0 F := by
    simpa [E0] using hF.finiteDimensional_adjoin hx
  have hsubset : {P' : TauCeti.Place k F | P'.degree = 1 ∧
      ∃ hxP : x ∈ P'.integers,
        IsLocalRing.residue P'.integers ⟨x, hxP⟩ =
          algebraMap k P'.ResidueField c} ⊆
      {P' : TauCeti.Place k F | P'.restrict k E0 = Qc} := by
    intro P' hP'
    rcases hP' with ⟨hdegP, hxP, hresP⟩
    let Q : TauCeti.Place k E0 := P'.restrict k E0
    haveI : Algebra.IsIntegral E0 F := Algebra.IsIntegral.of_finite E0 F
    have hrelPos : 1 ≤ TauCeti.Place.relativeDegree k E0 P' :=
      TauCeti.Place.one_le_relativeDegree (k := k) (k' := k) (F := E0) (F' := F) P' 
    have hQdeg : Q.degree = 1 := by
      have hformula := TauCeti.Place.finrank_mul_degree_eq_relativeDegree_mul_degree_restrict
        (k := k) (k' := k) (F := E0) (F' := F) P'
      rw [Module.finrank_self, one_mul, hdegP] at hformula
      dsimp [Q]
      exact Nat.eq_one_of_dvd_one ⟨TauCeti.Place.relativeDegree k E0 P', by rw [mul_comm]; exact hformula⟩
    have hQxE : xE ∈ Q.integers := by
      dsimp [Q]
      exact (TauCeti.Place.mem_integers_restrict_iff (k := k) (F := E0) P' xE).mpr (by
        simpa [xE] using hxP)
    let R : TauCeti.Place k (RatFunc k) := Q.map eRat.symm
    have hRdeg : R.degree = 1 := by
      dsimp [R]
      rw [TauCeti.Place.degree_map, hQdeg]
    have hXmemR : (RatFunc.X : RatFunc k) ∈ R.integers := by
      rw [show R = Q.map eRat.symm from rfl, TauCeti.Place.mem_integers_map_iff]
      -- (eRat.symm).symm X = eRat X
      simpa [heRat_X, TauCeti.Place.coe_algebraMap_integers] using hQxE
    have hRne : R ≠ TauCeti.Place.infty k := by
      intro hRinfty
      have hnot := (TauCeti.Place.X_notMem_integers_iff_eq_infty (k := k)).mpr hRinfty
      exact hnot hXmemR
    obtain ⟨a, hRa⟩ :=
      (TauCeti.Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C hRdeg).resolve_left hRne
    have hQdegAff : Q.degree = 1 := hQdeg
    have hb_exists := (TauCeti.Place.degree_eq_one_iff_algebraMap_surjective Q).mp hQdegAff
    let resQ : Q.ResidueField :=
      IsLocalRing.residue Q.integers ⟨xE, hQxE⟩
    obtain ⟨b, hb⟩ := hb_exists resQ
    letI : Algebra Q.ResidueField P'.ResidueField :=
      (inferInstance : Algebra (P'.restrict k E0).ResidueField P'.ResidueField)
    have hresCompat : algebraMap Q.ResidueField P'.ResidueField resQ =
        IsLocalRing.residue P'.integers ⟨x, hxP⟩ := by
      dsimp [resQ]
      rfl
    let eRes := TauCeti.Place.residueFieldEquivMap eRat.symm Q
    have hXresR : eRes resQ = (IsLocalRing.residue R.integers ⟨RatFunc.X, hXmemR⟩) := by
      dsimp [eRes, R]
      rw [TauCeti.Place.residueFieldEquivMap_residue]
      congr 1
      apply Subtype.ext
      rw [TauCeti.Place.coe_integersEquivMap]
      change (eRat.symm xE : RatFunc k) = RatFunc.X
      rw [← heRat_X, AlgEquiv.symm_apply_apply]
    have hb_alg : algebraMap k R.ResidueField b =
        (IsLocalRing.residue R.integers ⟨RatFunc.X, hXmemR⟩) := by
      calc
        algebraMap k R.ResidueField b = eRes (algebraMap k Q.ResidueField b) := by
          symm
          exact eRes.commutes b
        _ = eRes resQ := by rw [← hb]
        _ = _ := hXresR
    have ha_res : (IsLocalRing.residue R.integers ⟨RatFunc.X, hXmemR⟩) =
        algebraMap k R.ResidueField a := by
      have hgeneral : ∀ (P : TauCeti.Place k (RatFunc k))
          (hX : RatFunc.X ∈ P.integers),
          P = TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C a) →
          (IsLocalRing.residue P.integers ⟨RatFunc.X, hX⟩) =
            algebraMap k P.ResidueField a := by
        rintro P hX rfl
        exact TauCeti.Place.residue_X_adicOfIrreducible_X_sub_C (k := k) a
      exact hgeneral R hXmemR hRa
    have hba : b = a := by
      apply (algebraMap k R.ResidueField).injective
      rw [hb_alg, ha_res]
    have hbc : b = c := by
      apply (algebraMap k P'.ResidueField).injective
      have htower := TauCeti.Place.algebraMap_residueField_algebraMap
        (k := k) (k' := k) (F := E0) (F' := F) P' b
      have h1 : algebraMap Q.ResidueField P'.ResidueField resQ =
          algebraMap k P'.ResidueField b := by
        rw [← hb]
        simpa using htower
      rw [hresCompat, hresP] at h1
      exact h1.symm
    have hac : a = c := hba.symm.trans hbc
    have hRac : R = TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C c) := by
      calc R = TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C a) := hRa
        _ = TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C c) := by rw [hac]
    change Q = Qc
    have hQmap : Q = R.map eRat := (TauCeti.Place.map_map_symm eRat Q).symm
    rw [hQmap, hRac]
  refine (Set.ncard_le_ncard hsubset (TauCeti.Place.finite_setOf_restrict_eq (k' := k) (F' := F) k E0 Qc)).trans ?_
  exact TauCeti.Place.ncard_setOf_restrict_eq_le_finrank (k' := k) (F' := F) k E0 Qc

end CarlitzAxSchanuel.Chebotarev



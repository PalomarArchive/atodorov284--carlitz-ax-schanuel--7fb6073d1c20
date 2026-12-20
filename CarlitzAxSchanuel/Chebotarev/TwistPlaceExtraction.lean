module

public import CarlitzAxSchanuel.Chebotarev.FrobeniusCountAssembly
public import CarlitzAxSchanuel.Chebotarev.RationalPlaceHom

@[expose] public section

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 800000

namespace CarlitzAxSchanuel.Chebotarev

open Polynomial PowerSeries Filter Topology IntermediateField

universe u


variable {Fq : Type u} [Field Fq] [Fintype Fq]

/-- The set of monic degree-`N` polynomials over a finite field is finite. -/
lemma finite_monic_natDegree_place' {Fq : Type*} [Field Fq] [Fintype Fq] (N : ℕ) :
    {p : Fq[X] | p.Monic ∧ p.natDegree = N}.Finite := by
  classical
  let coeffFun : {p : Fq[X] // p.Monic ∧ p.natDegree = N} → (Fin (N + 1) → Fq) :=
    fun p i => p.1.coeff i.val
  have hinj : Function.Injective coeffFun := by
    intro p q hpq
    apply Subtype.ext
    apply AddMonoidAlgebra.ext
    ext k
    by_cases hk : k ≤ N
    · exact congrFun hpq ⟨k, Nat.lt_succ_of_le hk⟩
    · have hklt : N < k := Nat.lt_of_not_le hk
      have hp : p.1.coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa [p.2.2] using hklt)
      have hq : q.1.coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa [q.2.2] using hklt)
      rw [hp, hq]
  haveI : Finite {p : Fq[X] // p.Monic ∧ p.natDegree = N} :=
    Finite.of_injective coeffFun hinj
  exact Set.toFinite _

/-- Residue value of `θ` at a finite-chart degree-one place, read in the constant field `k'`. -/
noncomputable def placeResidueEval
    {k' F' : Type u} [Field k'] [Field F'] [Algebra k' F'] (θ' : F')
    (P : {P' : TauCeti.Place k' F' // P'.degree = 1 ∧ θ' ∈ P'.integers}) : k' :=
  (TauCeti.Place.residueFieldEquivOfDegreeEqOne P.1 P.2.1).symm
    (IsLocalRing.residue P.1.integers ⟨θ', P.2.2⟩)


/-- Cofinal finite-chart rational places for the twist fixed field `T` over its full constant
field `LA = algebraicClosure Fq T`, packaged as `ConstantExtensionPlaceData`. -/
theorem exists_cofinal_twistPlaceData
    (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
    (K : Type u) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K)
    (r : ℕ) (hr : 0 < r) (j₀ : ℕ) :
    ∃ j ≥ j₀, Nonempty (ConstantExtensionPlaceData
      (algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ))
      (twistFixedField (Fq := Fq) p n K Δ)
      (fixedFieldTheta (Fq := Fq) p n K Δ) r j) := by
  classical
  let T : IntermediateField (RatFunc Fq) (twistCompositum (Fq := Fq) p n K) :=
    twistFixedField (Fq := Fq) p n K Δ
  let LA : IntermediateField Fq T := algebraicClosure Fq T
  let θ : T := fixedFieldTheta (Fq := Fq) p n K Δ
  haveI : Finite LA := finite_algebraicClosure_fixedField (Fq := Fq) p n K Δ
  have hF : TauCeti.IsFunctionField LA T :=
    isFunctionField_algebraicClosure_fixedField (Fq := Fq) p n K Δ
  have hex : IsIntegrallyClosedIn LA T :=
    isIntegrallyClosedIn_algebraicClosure (k := Fq) (F := T)
  have hdeg : degreeIndex hF = 1 :=
    degreeIndex_algebraicClosure_fixedField_eq_one (Fq := Fq) p n K Δ
  obtain ⟨P, hP, -, -⟩ := exists_curveZetaSeries_rational hF hex
  have hx : Transcendental LA θ :=
    fixedFieldTheta_transcendental (Fq := Fq) p n K Δ
  exact exists_cofinal_finiteChart_places_data hF hex hdeg P hP hx r hr j₀

/-- **I01a steps 3/4 (fixed twist, one degree).** From at least `|k'|/2` finite-chart
degree-one places in a finite constant extension `k' / LA` of degree `m`, the extraction
argument produces a Frobenius-prime lower bound for `σ` at degree `a * m`. -/
theorem prime_count_lower_of_twistPlaceData
    (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
    (K : Type u) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (a : ℕ) (hdvd : a ∣ n)
    (hdiv : Module.finrank Fq (algebraicClosure Fq K) ∣ n)
    (σ : K ≃ₐ[RatFunc Fq] K)
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K)
    (hΔD : ∀ d : twistConstants (Fq := Fq) p n,
      Δ (twistConstantsToCompositum (Fq := Fq) p n K d) =
        twistConstantsToCompositum (Fq := Fq) p n K
          (((FiniteField.frobeniusAlgEquivOfAlgebraic Fq
            (twistConstants (Fq := Fq) p n)) ^ a) d))
    (hΔK : ∀ x : K, Δ (embedKToCompositum (Fq := Fq) p n K x) =
      embedKToCompositum (Fq := Fq) p n K (σ x))
    (hord : orderOf Δ = n / a)
    (j m : ℕ) (hm : 0 < m) (hmod : m ≡ 1 [MOD n / a])
    (hmj : m = 1 + (n / a) * j)
    (data : ConstantExtensionPlaceData
      (algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ))
      (twistFixedField (Fq := Fq) p n K Δ)
      (fixedFieldTheta (Fq := Fq) p n K Δ) (n / a) j)
    (deg : ℕ)
    (hdeg : deg = Module.finrank
      (algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ))⟮
        fixedFieldTheta (Fq := Fq) p n K Δ⟯
      (twistFixedField (Fq := Fq) p n K Δ))
    (hLarge : (deg : ℝ) * (((a * m) / 2 : ℕ) : ℝ) *
      ((Fintype.card Fq : ℝ) ^ ((a * m) / 2)) ≤
      ((Fintype.card Fq : ℝ) ^ (a * m)) / 8) :
    ((Fintype.card Fq : ℝ) ^ (a * m)) /
        (8 * (deg : ℝ) * ((a * m : ℕ) : ℝ)) ≤
      ((Arithmetic.frobPrimes (Fq := Fq) K σ (a * m)).ncard : ℝ) := by
  classical
  haveI : Finite (algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ)) := finite_algebraicClosure_fixedField (Fq := Fq) p n K Δ
  have hF : TauCeti.IsFunctionField (algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ)) (twistFixedField (Fq := Fq) p n K Δ) :=
    isFunctionField_algebraicClosure_fixedField (Fq := Fq) p n K Δ
  have hex : IsIntegrallyClosedIn (algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ)) (twistFixedField (Fq := Fq) p n K Δ) :=
    isIntegrallyClosedIn_algebraicClosure (k := Fq) (F := (twistFixedField (Fq := Fq) p n K Δ))
  -- the finite constant extension supplied by the rational-place count
  letI : Field data.k' := data.fieldK'
  letI : Field data.F' := data.fieldF'
  letI : Algebra (algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ)) data.k' :=
    data.algebraKK'
  letI : Algebra data.k' data.F' := data.algebraK'F'
  letI : Algebra (twistFixedField (Fq := Fq) p n K Δ) data.F' := data.algebraFF'
  letI : Algebra (algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ)) data.F' :=
    data.algebraKF'
  letI : SMul (algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ)) data.k' :=
    data.algebraKK'.toSMul
  letI : SMul data.k' data.F' := data.algebraK'F'.toSMul
  letI : SMul (twistFixedField (Fq := Fq) p n K Δ) data.F' := data.algebraFF'.toSMul
  letI : SMul (algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ)) data.F' :=
    data.algebraKF'.toSMul
  letI : IsScalarTower (algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ)) data.k' data.F' :=
    data.towerKK'F'
  letI : IsScalarTower (algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ))
      (twistFixedField (Fq := Fq) p n K Δ) data.F' := data.towerKFF'
  haveI : FiniteDimensional (algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ)) data.k' :=
    data.finiteDim
  haveI : Normal (algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ)) data.k' :=
    data.normal
  haveI : Finite data.k' := Module.finite_of_finite (algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ))
  letI : Fintype data.k' := Fintype.ofFinite data.k'
  haveI : Algebra.IsAlgebraic (algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ)) data.k' := Algebra.IsAlgebraic.of_finite (algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ)) data.k'
  have hF' : TauCeti.IsFunctionField data.k' data.F' := hF.of_constantCompositum_eq_top data.compositum_top
  have hxLA : Transcendental (algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ)) (fixedFieldTheta (Fq := Fq) p n K Δ) := fixedFieldTheta_transcendental (Fq := Fq) p n K Δ
  have hxLA' : Transcendental (algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ)) (algebraMap (twistFixedField (Fq := Fq) p n K Δ) data.F' (fixedFieldTheta (Fq := Fq) p n K Δ)) :=
    (transcendental_algebraMap_iff (algebraMap (twistFixedField (Fq := Fq) p n K Δ) data.F').injective).mpr hxLA
  have hx' : Transcendental data.k' (algebraMap (twistFixedField (Fq := Fq) p n K Δ) data.F' (fixedFieldTheta (Fq := Fq) p n K Δ)) :=
    (Algebra.IsAlgebraic.transcendental_iff (algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ)) data.k').mp hxLA'
  haveI : PerfectField (algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ)) := inferInstance
  haveI : Algebra.IsSeparable (algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ)) data.k' := inferInstance
  -- the canonical isomorphism `(algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ)) ≃+* (twistFixedConstantsField (Fq := Fq) p n K a)` and the `(twistFixedConstantsField (Fq := Fq) p n K a)`-algebra structures
  let eB : (algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ)) ≃+* (twistFixedConstantsField (Fq := Fq) p n K a) :=
    twistFixedConstantsEquivAlgebraicClosure (Fq := Fq) p n K a hdiv Δ hΔD
  letI : Algebra (twistFixedConstantsField (Fq := Fq) p n K a) data.k' :=
    (((algebraMap (algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ)) data.k').comp eB.symm.toRingHom)).toAlgebra
  letI : Algebra (twistFixedConstantsField (Fq := Fq) p n K a) data.F' :=
    (((algebraMap (algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ)) data.F').comp eB.symm.toRingHom)).toAlgebra
  letI : Algebra (twistFixedConstantsField (Fq := Fq) p n K a) (twistFixedField (Fq := Fq) p n K Δ) :=
    twistFixedConstantsAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
  letI : Algebra (twistFixedConstantsField (Fq := Fq) p n K a) (twistConstants (Fq := Fq) p n) :=
    twistFixedConstantsAlgebraTwist (Fq := Fq) p n K a
  letI : Algebra (Polynomial (twistFixedConstantsField (Fq := Fq) p n K a)) (twistFixedField (Fq := Fq) p n K Δ) :=
    twistFixedConstantsPolynomialAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
  letI : Algebra (Polynomial (twistConstants (Fq := Fq) p n)) (twistCompositum (Fq := Fq) p n K) :=
    twistPolynomialAlgebraTwistCompositum (Fq := Fq) p n K
  letI : IsScalarTower (twistFixedConstantsField (Fq := Fq) p n K a) (Polynomial (twistFixedConstantsField (Fq := Fq) p n K a)) (twistFixedField (Fq := Fq) p n K Δ) :=
    twistFixedConstantsPolynomialAlgebraFixedField_isScalarTower
      (Fq := Fq) p n K a Δ hΔD
  letI : IsScalarTower (twistConstants (Fq := Fq) p n) (Polynomial (twistConstants (Fq := Fq) p n)) (twistCompositum (Fq := Fq) p n K) :=
    twistPolynomialAlgebraTwistCompositum_isScalarTower (Fq := Fq) p n K
  letI : IsScalarTower (twistFixedConstantsField (Fq := Fq) p n K a) (twistConstants (Fq := Fq) p n) (twistCompositum (Fq := Fq) p n K) :=
    twistFixedConstants_isScalarTower_twist (Fq := Fq) p n K a
  letI : IsScalarTower (twistFixedConstantsField (Fq := Fq) p n K a) (twistFixedField (Fq := Fq) p n K Δ) (twistCompositum (Fq := Fq) p n K) :=
    twistFixedConstants_isScalarTower_fixedField (Fq := Fq) p n K a Δ hΔD
  letI : Algebra (twistFixedConstantsField (Fq := Fq) p n K a) (integralClosure (Polynomial (twistConstants (Fq := Fq) p n)) (twistCompositum (Fq := Fq) p n K)) :=
    Algebra.restrictScalars (twistFixedConstantsField (Fq := Fq) p n K a) (twistConstants (Fq := Fq) p n) (integralClosure (Polynomial (twistConstants (Fq := Fq) p n)) (twistCompositum (Fq := Fq) p n K))
  letI : IsScalarTower (twistFixedConstantsField (Fq := Fq) p n K a) (twistConstants (Fq := Fq) p n) (integralClosure (Polynomial (twistConstants (Fq := Fq) p n)) (twistCompositum (Fq := Fq) p n K)) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra Fq (integralClosure (Polynomial Fq) K) :=
    ((algebraMap (Polynomial Fq) (integralClosure (Polynomial Fq) K)).comp
      (algebraMap Fq (Polynomial Fq))).toAlgebra
  letI : IsScalarTower Fq (Polynomial Fq) (integralClosure (Polynomial Fq) K) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra Fq data.k' := ((algebraMap (twistFixedConstantsField (Fq := Fq) p n K a) data.k').comp (algebraMap Fq (twistFixedConstantsField (Fq := Fq) p n K a))).toAlgebra
  -- scalar towers involving `(twistFixedConstantsField (Fq := Fq) p n K a)`, `data.k'`, and `data.F'`
  haveI hBk'F' : IsScalarTower (twistFixedConstantsField (Fq := Fq) p n K a) data.k' data.F' := by
    apply IsScalarTower.of_algebraMap_eq
    intro b
    change algebraMap (algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ)) data.F' (eB.symm b) =
      algebraMap data.k' data.F' (algebraMap (algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ)) data.k' (eB.symm b))
    exact IsScalarTower.algebraMap_apply (algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ)) data.k' data.F' (eB.symm b)
  haveI hBTF' : IsScalarTower (twistFixedConstantsField (Fq := Fq) p n K a) (twistFixedField (Fq := Fq) p n K Δ) data.F' := by
    apply IsScalarTower.of_algebraMap_eq
    intro b
    change algebraMap (algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ)) data.F' (eB.symm b) =
      algebraMap (twistFixedField (Fq := Fq) p n K Δ) data.F' (algebraMap (twistFixedConstantsField (Fq := Fq) p n K a) (twistFixedField (Fq := Fq) p n K Δ) b)
    have hcomp := congrArg (fun g : (algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ)) →+* (twistFixedField (Fq := Fq) p n K Δ) => g (eB.symm b))
      (algebraMap_twistFixedConstants_comp_equiv (Fq := Fq) p n K a hdiv Δ hΔD)
    have hBT : algebraMap (twistFixedConstantsField (Fq := Fq) p n K a) (twistFixedField (Fq := Fq) p n K Δ) b = algebraMap (algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ)) (twistFixedField (Fq := Fq) p n K Δ) (eB.symm b) := by
      have hcomp' : algebraMap (twistFixedConstantsField (Fq := Fq) p n K a) (twistFixedField (Fq := Fq) p n K Δ) (eB (eB.symm b)) = algebraMap (algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ)) (twistFixedField (Fq := Fq) p n K Δ) (eB.symm b) := by
        change ((algebraMap (twistFixedConstantsField (Fq := Fq) p n K a) (twistFixedField (Fq := Fq) p n K Δ)).comp (RingEquiv.toRingHom eB)) (eB.symm b) = _
        exact hcomp
      have hb : eB (eB.symm b) = b := eB.apply_symm_apply b
      simpa [hb] using hcomp' 
    rw [hBT]
    exact IsScalarTower.algebraMap_apply (algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ)) (twistFixedField (Fq := Fq) p n K Δ) data.F' (eB.symm b)
  let OT := integralClosure (Polynomial (twistFixedConstantsField (Fq := Fq) p n K a)) (twistFixedField (Fq := Fq) p n K Δ)
  -- cardinal of `data.k'` and finite-field structure over `Fq`
  have hkcard_nat : Nat.card data.k' = Fintype.card Fq ^ (a * m) := by
    have hLAcard : Nat.card (algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ)) =
        Fintype.card Fq ^ a :=
      natCard_algebraicClosure_fixedField (Fq := Fq) p n K a hdiv hdvd Δ hΔD
    calc
      Nat.card data.k' = Nat.card data.k' := rfl
      _ = Nat.card (algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ)) ^
            (1 + (n / a) * j) := data.card_eq
      _ = (Fintype.card Fq ^ a) ^ (1 + (n / a) * j) := by rw [hLAcard]
      _ = Fintype.card Fq ^ (a * (1 + (n / a) * j)) := by rw [← pow_mul]
      _ = Fintype.card Fq ^ (a * m) := by rw [hmj]
  have hcard : Fintype.card data.k' = Fintype.card Fq ^ (a * m) := by
    rw [← Nat.card_eq_fintype_card]
    exact hkcard_nat
  have ha_pos : 0 < a :=
    Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero (NeZero.ne n))
  have hNpos : 0 < a * m := Nat.mul_pos ha_pos hm
  have hfinFqk' : Module.finrank Fq data.k' = a * m := by
    have hq2 : 2 ≤ Fintype.card Fq := by
      have := Fintype.one_lt_card (α := Fq); omega
    have hc := Module.card_eq_pow_finrank (K := Fq) (V := data.k')
    have hpow : Fintype.card Fq ^ Module.finrank Fq data.k' =
        Fintype.card Fq ^ (a * m) := hc.symm.trans hcard
    exact Nat.pow_right_injective hq2 hpow
  haveI : Algebra.IsAlgebraic Fq data.k' := Field.isAlgebraic_of_finite_intermediateField Fq data.k'
  haveI hIntF : Algebra.IsIntegral Fq data.k' := Algebra.IsAlgebraic.isIntegral
  -- the finite-chart place set as a type and its cardinal
  let α := {P' : TauCeti.Place data.k' data.F' // P'.degree = 1 ∧ algebraMap (twistFixedField (Fq := Fq) p n K Δ) data.F' (fixedFieldTheta (Fq := Fq) p n K Δ) ∈ P'.integers}
  haveI : Finite α := by
    have hfin : Finite {P' : TauCeti.Place data.k' data.F' // P'.degree ≤ 1} :=
      (TauCeti.Place.finite_setOf_degree_le hF' 1).to_subtype
    refine Finite.of_injective
      (fun P : α => (⟨P.1, le_of_eq P.2.1⟩ :
        {P' : TauCeti.Place data.k' data.F' // P'.degree ≤ 1})) ?_
    intro P Q h
    exact Subtype.ext (congrArg (fun z :
      {P' : TauCeti.Place data.k' data.F' // P'.degree ≤ 1} => z.1) h)
  let f : α → data.k' := fun P => placeResidueEval (algebraMap (twistFixedField (Fq := Fq) p n K Δ) data.F' (fixedFieldTheta (Fq := Fq) p n K Δ)) P
  have hpoints : ((Fintype.card Fq : ℝ) ^ (a * m)) / 2 ≤
      ((Set.univ : Set α).ncard : ℝ) := by
    rw [Set.ncard_univ]
    have hcardR : (Fintype.card data.k' : ℝ) = (Fintype.card Fq : ℝ) ^ (a * m) := by
      exact_mod_cast hcard
    rw [← hcardR]
    have hNK : (Nat.card data.k' : ℝ) = (Fintype.card data.k' : ℝ) := by
      rw [Nat.card_eq_fintype_card]
    rw [← hNK]
    change (Nat.card data.k' : ℝ) / 2 ≤ (Nat.card {P' : TauCeti.Place data.k' data.F' //
      P'.degree = 1 ∧ algebraMap (twistFixedField (Fq := Fq) p n K Δ) data.F'
        (fixedFieldTheta (Fq := Fq) p n K Δ) ∈ P'.integers} : ℝ)
    exact data.places_lower
  let g : data.k' → Fq[X] := fun b => minpoly Fq b
  let bad : Set data.k' := {b | (minpoly Fq b).natDegree < a * m}
  let Primes : Set Fq[X] := Arithmetic.frobPrimes (Fq := Fq) K σ (a * m)
  have hbad_le : bad.ncard ≤ ((a * m) / 2) * Fintype.card Fq ^ ((a * m) / 2) := by
    simpa [bad] using ncard_minpoly_natDegree_lt_le (Fq := Fq) (E := data.k') hfinFqk'
  have hbadR : (bad.ncard : ℝ) ≤
      (((a * m) / 2 : ℕ) : ℝ) * ((Fintype.card Fq : ℝ) ^ ((a * m) / 2)) := by
    exact_mod_cast hbad_le
  have hexcl : (deg : ℝ) * (bad.ncard : ℝ) ≤
      ((Fintype.card Fq : ℝ) ^ (a * m)) / 8 := by
    calc
      (deg : ℝ) * (bad.ncard : ℝ) ≤
          (deg : ℝ) * ((((a * m) / 2 : ℕ) : ℝ) *
            ((Fintype.card Fq : ℝ) ^ ((a * m) / 2))) :=
        mul_le_mul_of_nonneg_left hbadR (Nat.cast_nonneg deg)
      _ = (deg : ℝ) * (((a * m) / 2 : ℕ) : ℝ) *
            ((Fintype.card Fq : ℝ) ^ ((a * m) / 2)) := by ring
      _ ≤ ((Fintype.card Fq : ℝ) ^ (a * m)) / 8 := hLarge
  -- the restriction degree `[data.F' : data.k'((fixedFieldTheta (Fq := Fq) p n K Δ))]` equals `deg = [(twistFixedField (Fq := Fq) p n K Δ) : (algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ))((fixedFieldTheta (Fq := Fq) p n K Δ))]`
  have hD_eq : Module.finrank data.k'⟮algebraMap (twistFixedField (Fq := Fq) p n K Δ) data.F' (fixedFieldTheta (Fq := Fq) p n K Δ)⟯ data.F' =
      Module.finrank (algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ))⟮(fixedFieldTheta (Fq := Fq) p n K Δ)⟯ (twistFixedField (Fq := Fq) p n K Δ) :=
    TauCeti.finrank_over_adjoin_simple_eq_of_constantCompositum_eq_top
      (k := (algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ))) (F := (twistFixedField (Fq := Fq) p n K Δ)) (k' := data.k') (F' := data.F') hex data.compositum_top (fixedFieldTheta (Fq := Fq) p n K Δ)
  haveI : FiniteDimensional (algebraicClosure Fq (twistFixedField (Fq := Fq) p n K Δ))⟮(fixedFieldTheta (Fq := Fq) p n K Δ)⟯ (twistFixedField (Fq := Fq) p n K Δ) := hF.finiteDimensional_adjoin hxLA
  have hdegpos : 0 < deg := by
    rw [hdeg]
    exact Module.finrank_pos
  -- fiber bound for the residue map
  have hf : ∀ b ∈ f '' (Set.univ : Set α),
      {P ∈ (Set.univ : Set α) | f P = b}.ncard ≤ deg := by
    intro b _
    let Bset : Set (TauCeti.Place data.k' data.F') :=
      {P' | P'.degree = 1 ∧
        ∃ hxP : algebraMap (twistFixedField (Fq := Fq) p n K Δ) data.F' (fixedFieldTheta (Fq := Fq) p n K Δ) ∈ P'.integers,
          IsLocalRing.residue P'.integers ⟨algebraMap (twistFixedField (Fq := Fq) p n K Δ) data.F' (fixedFieldTheta (Fq := Fq) p n K Δ), hxP⟩ =
            algebraMap data.k' P'.ResidueField b}
    have hBfin : Bset.Finite :=
      (TauCeti.Place.finite_setOf_degree_le hF' 1).subset (by
        intro P' hP'; exact le_of_eq hP'.1)
    have hvalinj : Set.InjOn (Subtype.val : α → TauCeti.Place data.k' data.F')
        {P ∈ (Set.univ : Set α) | f P = b} := by
      intro x _ y _ h; exact Subtype.ext h
    have hsub : (Subtype.val : α → TauCeti.Place data.k' data.F') ''
        {P ∈ (Set.univ : Set α) | f P = b} ⊆ Bset := by
      rintro P' ⟨P, hP, rfl⟩
      have hfb : f P = b := hP.2
      refine ⟨P.2.1, P.2.2, ?_⟩
      have hfb' : (TauCeti.Place.residueFieldEquivOfDegreeEqOne P.1 P.2.1).symm
          (IsLocalRing.residue P.1.integers ⟨algebraMap (twistFixedField (Fq := Fq) p n K Δ) data.F' (fixedFieldTheta (Fq := Fq) p n K Δ), P.2.2⟩) = b := by
        simpa [f, placeResidueEval] using hfb
      have h := congrArg (TauCeti.Place.residueFieldEquivOfDegreeEqOne P.1 P.2.1) hfb'
      rw [AlgEquiv.apply_symm_apply] at h
      rw [h, TauCeti.Place.residueFieldEquivOfDegreeEqOne_apply]
    have hleB : (Subtype.val ''
        {P ∈ (Set.univ : Set α) | f P = b}).ncard ≤ Bset.ncard :=
      Set.ncard_le_ncard hsub hBfin
    have hlemma := ncard_degreeOne_places_residue_eq_le (k := data.k') (F := data.F') hF' hx' b
    calc
      {P ∈ (Set.univ : Set α) | f P = b}.ncard
          = (Subtype.val '' {P ∈ (Set.univ : Set α) | f P = b}).ncard :=
              hvalinj.ncard_image.symm
      _ ≤ Bset.ncard := hleB
      _ ≤ Module.finrank data.k'⟮algebraMap (twistFixedField (Fq := Fq) p n K Δ) data.F' (fixedFieldTheta (Fq := Fq) p n K Δ)⟯ data.F' := hlemma
      _ = deg := by rw [hD_eq, ← hdeg]
  -- excluded minimal-polynomial degrees are bounded by the P02 count
  have hgood_degree : ∀ b ∈ (f '' (Set.univ : Set α)) \ bad,
      (minpoly Fq b).Monic ∧ Irreducible (minpoly Fq b) ∧
        (minpoly Fq b).natDegree = a * m := by
    intro b hb
    have hb_notlt : ¬ (minpoly Fq b).natDegree < a * m := hb.2
    have hdvd := minpoly_natDegree_dvd_finrank Fq data.k' b
    rw [hfinFqk'] at hdvd
    have hle : (minpoly Fq b).natDegree ≤ a * m := Nat.le_of_dvd hNpos hdvd
    have hge : a * m ≤ (minpoly Fq b).natDegree := by omega
    have hdegree : (minpoly Fq b).natDegree = a * m := le_antisymm hle hge
    exact ⟨minpoly.monic (hIntF.isIntegral b),
      minpoly.irreducible (hIntF.isIntegral b), hdegree⟩
  have hminpoly_fiber : ∀ c ∈ g '' ((f '' (Set.univ : Set α)) \ bad),
      {b ∈ (f '' (Set.univ : Set α)) \ bad | g b = c}.ncard ≤ a * m := by
    intro c hc
    obtain ⟨b, hb, rfl⟩ := hc
    have hb_notlt : ¬ (minpoly Fq b).natDegree < a * m := hb.2
    have hdvd := minpoly_natDegree_dvd_finrank Fq data.k' b
    rw [hfinFqk'] at hdvd
    have hle : (minpoly Fq b).natDegree ≤ a * m := Nat.le_of_dvd hNpos hdvd
    have hge : a * m ≤ (minpoly Fq b).natDegree := by omega
    have hdegree : (minpoly Fq b).natDegree = a * m := le_antisymm hle hge
    have hne : minpoly Fq b ≠ 0 := minpoly.ne_zero (hIntF.isIntegral b)
    have hfib := ncard_minpoly_fiber_le_natDegree (k := Fq) (E := data.k')
      ((f '' (Set.univ : Set α)) \ bad) hne
    rw [hdegree] at hfib
    exact hfib
  -- each good value yields a prime in `frobPrimes`
  have himage : g '' ((f '' (Set.univ : Set α)) \ bad) ⊆ Primes := by
    intro c hc
    obtain ⟨b, hb, rfl⟩ := hc
    obtain ⟨P, _, hfPb⟩ := hb.1
    obtain ⟨hmonic, hirr, hdegree⟩ := hgood_degree b hb
    let P' := P.1
    have hdegP : P'.degree = 1 := P.2.1
    have hmemP : algebraMap (twistFixedField (Fq := Fq) p n K Δ) data.F' (fixedFieldTheta (Fq := Fq) p n K Δ) ∈ P'.integers := P.2.2
    have hθX : algebraMap (Polynomial (twistFixedConstantsField (Fq := Fq) p n K a)) (twistFixedField (Fq := Fq) p n K Δ) Polynomial.X = (fixedFieldTheta (Fq := Fq) p n K Δ) := by
      change Polynomial.eval₂ (algebraMap (twistFixedConstantsField (Fq := Fq) p n K a) (twistFixedField (Fq := Fq) p n K Δ))
        (algebraMap (RatFunc Fq) (twistFixedField (Fq := Fq) p n K Δ) RatFunc.X) Polynomial.X = (fixedFieldTheta (Fq := Fq) p n K Δ)
      rw [Polynomial.eval₂_X]
      apply Subtype.ext
      rfl
    obtain ⟨φ, hφXbr⟩ := exists_algHom_integralClosure_of_rationalPlace
      (B := (twistFixedConstantsField (Fq := Fq) p n K a)) (T := (twistFixedField (Fq := Fq) p n K Δ)) (F := data.k') (F' := data.F') (θ := (fixedFieldTheta (Fq := Fq) p n K Δ)) hθX P' hdegP hmemP
    have hφXb : φ (algebraMap (Polynomial (twistFixedConstantsField (Fq := Fq) p n K a)) (integralClosure (Polynomial (twistFixedConstantsField (Fq := Fq) p n K a)) (twistFixedField (Fq := Fq) p n K Δ)) Polynomial.X) = b := by
      rw [hφXbr]
      simpa [f, placeResidueEval] using hfPb
    let Ω := AlgebraicClosure data.k'
    haveI : IsAlgClosed Ω := inferInstance
    let φΩ : OT →+* Ω := (algebraMap data.k' Ω).comp φ.toRingHom
    obtain ⟨ψ, hψcomp⟩ := exists_twistIntegralClosure_evaluation_extend
      (Fq := Fq) p n K a Δ hΔD Ω φΩ
    have hψ : ∀ x : OT,
        ψ (integralClosureMap (B := (twistFixedConstantsField (Fq := Fq) p n K a)) (D := (twistConstants (Fq := Fq) p n)) (T := (twistFixedField (Fq := Fq) p n K Δ)) (L := (twistCompositum (Fq := Fq) p n K))
            (twistPolynomialAlgebra_compatibility (Fq := Fq) p n K a Δ hΔD) x) =
          algebraMap data.k' Ω (φ x) := by
      intro x
      have h := RingHom.congr_fun hψcomp x
      simpa [φΩ] using h
    have hmem := twistEvaluation_minpoly_mem_frobPrimes (Fq := Fq) p n K a hdvd
      σ Δ hΔD hΔK hord m hm hmod data.k' hcard φ ψ hψ ?_
    · simpa [hφXb, Primes, g] using hmem
    · rw [hφXb]
      exact hdegree
  -- finite sets for the extraction interface
  have hSfin : ((Set.univ : Set α)).Finite := Set.toFinite _
  have hbadfin : bad.Finite := Set.toFinite _
  have hPrFin : Primes.Finite := by
    have hsubset : Primes ⊆ {p : Fq[X] | p.Monic ∧ p.natDegree = a * m} := by
      intro p hp; exact ⟨hp.1, hp.2.2.1⟩
    exact (finite_monic_natDegree_place' (Fq := Fq) (a * m)).subset hsubset
  have hcount := ncard_le_excluded_add_mul_ncard_of_fiber_le
    (S := (Set.univ : Set α)) hSfin (f := f) (g := g) (bad := bad) hbadfin
    (T := Primes) hPrFin (D := deg) (N := a * m) (B := bad.ncard) le_rfl
    hf hminpoly_fiber himage
  have hcountR : ((Set.univ : Set α).ncard : ℝ) ≤
      (deg : ℝ) * (bad.ncard : ℝ) +
        ((deg : ℝ) * ((a * m : ℕ) : ℝ)) * (Primes.ncard : ℝ) := by
    exact_mod_cast hcount
  have hqpow_nonneg : 0 ≤ (Fintype.card Fq : ℝ) ^ (a * m) := by positivity
  have hineq : ((Fintype.card Fq : ℝ) ^ (a * m)) / 8 ≤
      (deg : ℝ) * ((a * m : ℕ) : ℝ) * (Primes.ncard : ℝ) := by
    nlinarith [hpoints, hexcl, hcountR, hqpow_nonneg]
  have hdenpos : 0 < 8 * (deg : ℝ) * ((a * m : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hdenpos]
  nlinarith [hineq]

end CarlitzAxSchanuel.Chebotarev

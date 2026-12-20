module

public import CarlitzAxSchanuel.Chebotarev.TwistEvaluationRestriction
public import CarlitzAxSchanuel.Chebotarev.TwistAffinePointCount
public import CarlitzAxSchanuel.Chebotarev.PointCountExtraction
public import CarlitzAxSchanuel.Chebotarev.DegreeCount
public import Mathlib.FieldTheory.PrimitiveElement

@[expose] public section

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 4000000

namespace CarlitzAxSchanuel.Chebotarev

open Polynomial IntermediateField
open scoped TensorProduct

universe u

variable {Fq : Type u} [Field Fq] [Fintype Fq]
variable (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
variable (K : Type u) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
  [IsScalarTower Fq (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
  [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]

set_option maxHeartbeats 10000000 in
/-- The evaluation fiber at `X` of `B[θ]`-algebra homs `O_T → F` is bounded by the
function-field degree `[T : B_alg(θ)]`, where `B_alg = algebraicClosure Fq T`. -/
theorem cardinalMk_twistOT_evalFiber_le_finrank
    (a : ℕ) (hdiv : Module.finrank Fq (algebraicClosure Fq K) ∣ n)
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K)
    (hΔD : ∀ d : twistConstants (Fq := Fq) p n,
      Δ (twistConstantsToCompositum (Fq := Fq) p n K d) =
        twistConstantsToCompositum (Fq := Fq) p n K
          (((FiniteField.frobeniusAlgEquivOfAlgebraic Fq
            (twistConstants (Fq := Fq) p n)) ^ a) d))
    (F : Type u) [Field F]
    [Algebra (twistFixedConstantsField (Fq := Fq) p n K a) F] (c : F) :
    let T := twistFixedField (Fq := Fq) p n K Δ
    let B := twistFixedConstantsField (Fq := Fq) p n K a
    let LA := algebraicClosure Fq T
    let θ := fixedFieldTheta (Fq := Fq) p n K Δ
    letI : Algebra B T := twistFixedConstantsAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
    letI : Algebra (Polynomial B) T :=
      twistFixedConstantsPolynomialAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
    letI : IsScalarTower B (Polynomial B) T :=
      twistFixedConstantsPolynomialAlgebraFixedField_isScalarTower
        (Fq := Fq) p n K a Δ hΔD
    Cardinal.mk {φ : integralClosure (Polynomial B) T →ₐ[B] F //
      φ (algebraMap (Polynomial B) (integralClosure (Polynomial B) T) Polynomial.X) = c} ≤
      Module.finrank LA⟮θ⟯ T := by
  classical
  intro T B LA θ
  letI : Algebra B T := twistFixedConstantsAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
  letI : Algebra (Polynomial B) T :=
    twistFixedConstantsPolynomialAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
  letI : IsScalarTower B (Polynomial B) T :=
    twistFixedConstantsPolynomialAlgebraFixedField_isScalarTower
      (Fq := Fq) p n K a Δ hΔD
  let O := integralClosure (Polynomial B) T
  let U := finiteChartRing LA T θ
  let eB : LA ≃+* B :=
    twistFixedConstantsEquivAlgebraicClosure (Fq := Fq) p n K a hdiv Δ hΔD
  letI : Algebra (Polynomial LA) T := (Polynomial.aeval θ).toRingHom.toAlgebra
  letI : Algebra LA F := ((algebraMap B F).comp eB.toRingHom).toAlgebra
  let eTheta : U ≃+* O :=
    twistFiniteChartRingEquivOT (Fq := Fq) p n K a hdiv Δ hΔD
  have heTheta_coe : ∀ z : U, (eTheta z : T) = (z : T) := fun _ => rfl
  have hbase (β : LA) :
      eTheta (algebraMap LA U β) = algebraMap B O (eB β) := by
    apply Subtype.ext
    rw [heTheta_coe, Subalgebra.coe_algebraMap]
    change (algebraMap LA T β) = algebraMap B T (eB β)
    exact (congrArg (fun g : LA →+* T => g β)
      (algebraMap_twistFixedConstants_comp_equiv
        (Fq := Fq) p n K a hdiv Δ hΔD)).symm
  let xO : O := algebraMap (Polynomial B) O Polynomial.X
  have hxO_coe : (xO : T) = θ := by
    change (algebraMap (Polynomial B) T Polynomial.X) = θ
    change Polynomial.eval₂ (algebraMap B T)
      (algebraMap (RatFunc Fq) T RatFunc.X) Polynomial.X = θ
    rw [Polynomial.eval₂_X]
    apply Subtype.ext
    rfl
  let θU : U := ⟨θ, TauCeti.mem_holomorphyRing_iff.mpr fun _ hP => hP⟩
  have heTheta_theta : eTheta θU = xO := by
    apply Subtype.ext
    rw [heTheta_coe]
    change θ = (xO : T)
    exact hxO_coe.symm
  let FibO := {φ : O →ₐ[B] F // φ xO = c}
  let FibU := {ψ : U →ₐ[LA] F // ψ θU = c}
  let toU : FibO → FibU := fun φ =>
    let ψ : U →ₐ[LA] F :=
      { toRingHom := φ.1.toRingHom.comp eTheta.toRingHom
        commutes' := fun β => by
          change φ.1 (eTheta (algebraMap LA U β)) = algebraMap LA F β
          rw [hbase β]
          change φ.1 (algebraMap B O (eB β)) = algebraMap B F (eB β)
          exact φ.1.commutes (eB β) }
    ⟨ψ, by
      have hψval : ψ θU = φ.1 (eTheta θU) := rfl
      rw [hψval, heTheta_theta]
      exact φ.2⟩
  let fromU : FibU → FibO := fun ψ =>
    let φ : O →ₐ[B] F :=
      { toRingHom := ψ.1.toRingHom.comp eTheta.symm.toRingHom
        commutes' := fun b => by
          change ψ.1 (eTheta.symm (algebraMap B O b)) = algebraMap B F b
          have hsym : eTheta.symm (algebraMap B O b) =
              algebraMap LA U (eB.symm b) := by
            apply eTheta.injective
            rw [eTheta.apply_symm_apply, hbase (eB.symm b), eB.apply_symm_apply]
          rw [hsym]
          have hψcomm := ψ.1.commutes (eB.symm b)
          rw [hψcomm]
          change algebraMap B F (eB (eB.symm b)) = algebraMap B F b
          rw [eB.apply_symm_apply] }
    ⟨φ, by
      have hval : φ xO = ψ.1 (eTheta.symm xO) := rfl
      rw [hval]
      have hs : eTheta.symm xO = θU := by
        rw [← heTheta_theta, eTheta.symm_apply_apply]
      rw [hs]
      exact ψ.2⟩
  have hleft : ∀ φ, fromU (toU φ) = φ := by
    intro φ
    apply Subtype.ext
    apply AlgHom.ext
    intro z
    change φ.1 (eTheta (eTheta.symm z)) = φ.1 z
    rw [eTheta.apply_symm_apply]
  have hright : ∀ ψ, toU (fromU ψ) = ψ := by
    intro ψ
    apply Subtype.ext
    apply AlgHom.ext
    intro z
    dsimp [toU, fromU]
    exact congrArg ψ.1 (eTheta.symm_apply_apply z)
  let eFib : FibO ≃ FibU :=
    { toFun := toU, invFun := fromU, left_inv := hleft, right_inv := hright }
  have hmk : Cardinal.mk FibO = Cardinal.mk FibU := Cardinal.mk_congr eFib
  rw [show (Cardinal.mk {φ : O →ₐ[B] F // φ xO = c}) = Cardinal.mk FibO from rfl]
  rw [hmk]
  exact cardinalMk_holomorphyRing_evalFiber_le_finrank_aeval
    (B := LA) (T := T) (L := F)
    (isFunctionField_algebraicClosure_fixedField (Fq := Fq) p n K Δ)
    (fixedFieldTheta_transcendental (Fq := Fq) p n K Δ) c

/-- A floor-half cardinal bound on `F` is at least a quarter of `|F|` in the reals. -/
lemma cast_div_two_le_of_two_le (n : ℕ) (hn : 2 ≤ n) :
    (n : ℝ) / 4 ≤ ((n / 2 : ℕ) : ℝ) := by
  have h4 : n ≤ 4 * (n / 2) := by omega
  have h4r : (n : ℝ) ≤ 4 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast h4
  linarith

/-- The set of monic degree-`N` polynomials over a finite field is finite. -/
lemma finite_monic_natDegree' {Fq : Type*} [Field Fq] [Fintype Fq] (N : ℕ) :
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

set_option maxHeartbeats 12000000 in
/-- **I01a extraction half (single degree).** For fixed twist data and a finite field `F` of
cardinality `q^(am)`, if at least `|F|/2` algebra homomorphisms `O_T →ₐ[B] F` exist and the
`P02` exclusion contribution is below `q^(am)/8`, then at least
`q^(am)/(8 * [T : B_alg(θ)] * (am))` primes of degree `am` lie in `frobPrimes K σ (am)`. -/
theorem twist_prime_count_lower_of_homCount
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
    (m : ℕ) (hm : 0 < m) (hmod : m ≡ 1 [MOD n / a])
    (F : Type u) [Field F] [Fintype F]
    [Algebra (twistFixedConstantsField (Fq := Fq) p n K a) F]
    (hcard : Fintype.card F = Fintype.card Fq ^ (a * m)) :
    let B := twistFixedConstantsField (Fq := Fq) p n K a
    let D := twistConstants (Fq := Fq) p n
    let L := twistCompositum (Fq := Fq) p n K
    let T := twistFixedField (Fq := Fq) p n K Δ
    letI : Algebra B T := twistFixedConstantsAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
    letI : Algebra B D := twistFixedConstantsAlgebraTwist (Fq := Fq) p n K a
    letI : Algebra (Polynomial B) T :=
      twistFixedConstantsPolynomialAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
    letI : Algebra (Polynomial D) L :=
      twistPolynomialAlgebraTwistCompositum (Fq := Fq) p n K
    letI : IsScalarTower B (Polynomial B) T :=
      twistFixedConstantsPolynomialAlgebraFixedField_isScalarTower
        (Fq := Fq) p n K a Δ hΔD
    letI : IsScalarTower D (Polynomial D) L :=
      twistPolynomialAlgebraTwistCompositum_isScalarTower (Fq := Fq) p n K
    letI : IsScalarTower B D L :=
      twistFixedConstants_isScalarTower_twist (Fq := Fq) p n K a
    letI : IsScalarTower B T L :=
      twistFixedConstants_isScalarTower_fixedField (Fq := Fq) p n K a Δ hΔD
    letI : Algebra B (integralClosure (Polynomial D) L) :=
      Algebra.restrictScalars B D (integralClosure (Polynomial D) L)
    letI : IsScalarTower B D (integralClosure (Polynomial D) L) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI : Algebra Fq (integralClosure (Polynomial Fq) K) :=
      ((algebraMap (Polynomial Fq) (integralClosure (Polynomial Fq) K)).comp
        (algebraMap Fq (Polynomial Fq))).toAlgebra
    letI : IsScalarTower Fq (Polynomial Fq) (integralClosure (Polynomial Fq) K) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI : Algebra Fq F := ((algebraMap B F).comp (algebraMap Fq B)).toAlgebra
    let LA := algebraicClosure Fq T
    let θ := fixedFieldTheta (Fq := Fq) p n K Δ
    let deg : ℕ := Module.finrank LA⟮θ⟯ T
    (hHom : Fintype.card F / 2 ≤
      Nat.card (integralClosure (Polynomial B) T →ₐ[B] F)) →
    (hLarge : (deg : ℝ) * (((a * m) / 2 : ℕ) : ℝ) *
      ((Fintype.card Fq : ℝ) ^ ((a * m) / 2)) ≤
      ((Fintype.card Fq : ℝ) ^ (a * m)) / 8) →
    ((Fintype.card Fq : ℝ) ^ (a * m)) /
        (8 * (deg : ℝ) * ((a * m : ℕ) : ℝ)) ≤
      ((Arithmetic.frobPrimes (Fq := Fq) K σ (a * m)).ncard : ℝ) := by
  classical
  intro B D L T
  letI : Algebra B T := twistFixedConstantsAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
  letI : Algebra B D := twistFixedConstantsAlgebraTwist (Fq := Fq) p n K a
  letI : Algebra (Polynomial B) T :=
    twistFixedConstantsPolynomialAlgebraFixedField (Fq := Fq) p n K a Δ hΔD
  letI : Algebra (Polynomial D) L :=
    twistPolynomialAlgebraTwistCompositum (Fq := Fq) p n K
  letI : IsScalarTower B (Polynomial B) T :=
    twistFixedConstantsPolynomialAlgebraFixedField_isScalarTower
      (Fq := Fq) p n K a Δ hΔD
  letI : IsScalarTower D (Polynomial D) L :=
    twistPolynomialAlgebraTwistCompositum_isScalarTower (Fq := Fq) p n K
  letI : IsScalarTower B D L :=
    twistFixedConstants_isScalarTower_twist (Fq := Fq) p n K a
  letI : IsScalarTower B T L :=
    twistFixedConstants_isScalarTower_fixedField (Fq := Fq) p n K a Δ hΔD
  letI : Algebra B (integralClosure (Polynomial D) L) :=
    Algebra.restrictScalars B D (integralClosure (Polynomial D) L)
  letI : IsScalarTower B D (integralClosure (Polynomial D) L) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra Fq (integralClosure (Polynomial Fq) K) :=
    ((algebraMap (Polynomial Fq) (integralClosure (Polynomial Fq) K)).comp
      (algebraMap Fq (Polynomial Fq))).toAlgebra
  letI : IsScalarTower Fq (Polynomial Fq) (integralClosure (Polynomial Fq) K) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra Fq F := ((algebraMap B F).comp (algebraMap Fq B)).toAlgebra
  intro LA θ deg hHom hLarge
  let Ω := AlgebraicClosure F
  let OK := integralClosure (Polynomial Fq) K
  let OL := integralClosure (Polynomial D) L
  let OT := integralClosure (Polynomial B) T
  let α := OT →ₐ[B] F
  let f : α → F := fun φ =>
    φ (algebraMap (Polynomial B) OT Polynomial.X)
  let g : F → Fq[X] := fun x => minpoly Fq x
  let S : Set α := Set.univ
  let bad : Set F := {x | (minpoly Fq x).natDegree < a * m}
  let Primes : Set Fq[X] := Arithmetic.frobPrimes (Fq := Fq) K σ (a * m)
  have ha_pos : 0 < a :=
    Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero (NeZero.ne n))
  have hNpos : 0 < a * m := Nat.mul_pos ha_pos hm
  haveI hfiniteθ : Module.Finite LA⟮θ⟯ T :=
    (isFunctionField_algebraicClosure_fixedField (Fq := Fq) p n K Δ).finiteDimensional_adjoin
      (fixedFieldTheta_transcendental (Fq := Fq) p n K Δ)
  have hDpos : 0 < deg := by
    dsimp [deg]
    exact Module.finrank_pos
  -- The cardinal of each `θ`-evaluation fiber is bounded by `deg`.
  have hfiber_card (b : F) :
      Cardinal.mk {φ : α // f φ = b} ≤ deg := by
    have h : Cardinal.mk {φ : OT →ₐ[B] F // f φ = b} ≤ deg :=
      cardinalMk_twistOT_evalFiber_le_finrank (Fq := Fq) p n K a hdiv Δ hΔD F b
    exact h
  have hfibfin (b : F) : Finite {φ : α // f φ = b} := by
    have hcard := hfiber_card b
    exact Cardinal.lt_aleph0_iff_finite.mp
      (lt_of_le_of_lt hcard (Cardinal.natCast_lt_aleph0 (n := deg)))
  letI : ∀ b : F, Finite {φ : α // f φ = b} := hfibfin
  have hFiniteα : Finite α := by
    let toSigma : α → Σ b : F, {φ : α // f φ = b} :=
      fun a => ⟨f a, ⟨a, rfl⟩⟩
    have hinj : Function.Injective toSigma := by
      intro x y hxy
      exact congrArg (fun s : Σ b : F, {φ : α // f φ = b} => s.2.1) hxy
    exact Finite.of_injective toSigma hinj
  haveI : Finite α := hFiniteα
  -- The `θ`-map fiber bound used by the extraction lemma.
  have hfiber_le (b : F) :
      {a ∈ S | f a = b}.ncard ≤ deg := by
    have hset : {a ∈ S | f a = b} = {a : α | f a = b} := by
      ext a; simp [S]
    rw [hset, Set.ncard_ofPred]
    have hcard := hfiber_card b
    have hto := Cardinal.toNat_le_toNat hcard
      (Cardinal.natCast_lt_aleph0 (n := deg))
    simpa using hto
  -- `Fq`-algebra data on the finite field `F`.
  haveI : Finite F := Finite.of_fintype F
  haveI : Algebra.IsAlgebraic Fq F := Field.isAlgebraic_of_finite_intermediateField Fq F
  haveI hIntF : Algebra.IsIntegral Fq F := Algebra.IsAlgebraic.isIntegral
  have hfinFqF : Module.finrank Fq F = a * m := by
    have hq2 : 2 ≤ Fintype.card Fq := by
      have := Fintype.one_lt_card (α := Fq); omega
    have hc := Module.card_eq_pow_finrank (K := Fq) (V := F)
    have hpow : Fintype.card Fq ^ Module.finrank Fq F =
        Fintype.card Fq ^ (a * m) := hc.symm.trans hcard
    exact Nat.pow_right_injective hq2 hpow
  have hbad_le : bad.ncard ≤ ((a * m) / 2) * Fintype.card Fq ^ ((a * m) / 2) := by
    simpa [bad] using ncard_minpoly_natDegree_lt_le Fq F hfinFqF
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
  -- P02 fiber bound for the minimal-polynomial map.
  have hminpoly_fiber : ∀ c ∈ g '' ((f '' S) \ bad),
      {b ∈ (f '' S) \ bad | g b = c}.ncard ≤ a * m := by
    intro c hc
    obtain ⟨b, hb, rfl⟩ := hc
    have hb_notlt : ¬ (minpoly Fq b).natDegree < a * m := hb.2
    have hdvd := minpoly_natDegree_dvd_finrank Fq F b
    rw [hfinFqF] at hdvd
    have hle : (minpoly Fq b).natDegree ≤ a * m := Nat.le_of_dvd hNpos hdvd
    have hge : a * m ≤ (minpoly Fq b).natDegree := by omega
    have hdeg : (minpoly Fq b).natDegree = a * m := le_antisymm hle hge
    have hne : minpoly Fq b ≠ 0 := minpoly.ne_zero (hIntF.isIntegral b)
    have hfib := ncard_minpoly_fiber_le_natDegree (k := Fq) (E := F)
      ((f '' S) \ bad) hne
    rw [hdeg] at hfib
    exact hfib
  -- Every good coordinate yields a prime in `frobPrimes` via T05a-2 and T05c.
  have hgood_degree : ∀ b ∈ (f '' S) \ bad,
      (minpoly Fq b).Monic ∧ Irreducible (minpoly Fq b) ∧
        (minpoly Fq b).natDegree = a * m := by
    intro b hb
    have hb_notlt : ¬ (minpoly Fq b).natDegree < a * m := hb.2
    have hdvd := minpoly_natDegree_dvd_finrank Fq F b
    rw [hfinFqF] at hdvd
    have hle : (minpoly Fq b).natDegree ≤ a * m := Nat.le_of_dvd hNpos hdvd
    have hge : a * m ≤ (minpoly Fq b).natDegree := by omega
    have hdeg : (minpoly Fq b).natDegree = a * m := le_antisymm hle hge
    exact ⟨minpoly.monic (hIntF.isIntegral b),
      minpoly.irreducible (hIntF.isIntegral b), hdeg⟩
  have himage : g '' ((f '' S) \ bad) ⊆ Primes := by
    intro c hc
    obtain ⟨b, hb, rfl⟩ := hc
    obtain ⟨φ, hφS, hφb⟩ := hb.1
    obtain ⟨hmonic, hirr, hdeg⟩ := hgood_degree b hb
    haveI : IsAlgClosed Ω := inferInstance
    let φOT : OT →ₐ[B] F := φ
    let φΩ : OT →+* Ω := (algebraMap F Ω).comp φOT.toRingHom
    obtain ⟨ψ, hψcomp⟩ := exists_twistIntegralClosure_evaluation_extend
      (Fq := Fq) p n K a Δ hΔD Ω φΩ
    have hψ : ∀ x : OT,
        ψ (integralClosureMap (B := B) (D := D) (T := T) (L := L)
            (twistPolynomialAlgebra_compatibility (Fq := Fq) p n K a Δ hΔD) x) =
          algebraMap F Ω (φOT x) := by
      intro x
      have h := RingHom.congr_fun hψcomp x
      simpa [φΩ] using h
    have hmem : minpoly Fq b ∈ Primes := by
      apply twistEvaluation_mem_frobPrimes_of_root (Fq := Fq) p n K a hdvd σ Δ hΔD
        hΔK hord m hm hmod F hcard φOT ψ hψ (minpoly Fq b) hmonic hirr hdeg
      have hval : aeval (φOT (algebraMap (Polynomial B) OT Polynomial.X))
          (minpoly Fq b) = 0 := by
        have hfb : φOT (algebraMap (Polynomial B) OT Polynomial.X) = b := by
          simpa [f] using hφb
        rw [hfb]
        exact minpoly.aeval Fq b
      exact hval
    exact hmem
  -- Finiteness of the target prime set.
  have hPrFin : Primes.Finite := by
    have hsubset : Primes ⊆ {p : Fq[X] | p.Monic ∧ p.natDegree = a * m} := by
      intro p hp
      exact ⟨hp.1, hp.2.2.1⟩
    exact (finite_monic_natDegree' (Fq := Fq) (a * m)).subset hsubset
  -- Apply the extraction/fiber-count interface.
  have hSfin : S.Finite := Set.toFinite _
  have hbadfin : bad.Finite := Set.toFinite _
  have hcount := ncard_le_excluded_add_mul_ncard_of_fiber_le
    (S := S) hSfin (f := f) (g := g) (bad := bad) hbadfin (T := Primes) hPrFin
    (D := deg) (N := a * m) (B := bad.ncard) le_rfl (fun b _ => hfiber_le b) hminpoly_fiber himage
  have hcountR : (S.ncard : ℝ) ≤
      (deg : ℝ) * (bad.ncard : ℝ) +
        ((deg : ℝ) * ((a * m : ℕ) : ℝ)) * (Primes.ncard : ℝ) := by
    exact_mod_cast hcount
  -- Point count from the hom lower bound.
  have hSfloor : Fintype.card F / 2 ≤ S.ncard := by
    rw [show S.ncard = Nat.card α from Set.ncard_univ α]
    exact hHom
  have hcardF2 : 2 ≤ Fintype.card F := by
    rw [hcard]
    have hq2 : 2 ≤ Fintype.card Fq := by
      have := Fintype.one_lt_card (α := Fq); omega
    have hpowpos : 0 < a * m := hNpos
    have hbase : Fintype.card Fq ≤ Fintype.card Fq ^ (a * m) :=
      Nat.le_self_pow (n := a * m) (Nat.ne_of_gt hNpos) (Fintype.card Fq)
    omega
  have hpointsR : ((Fintype.card Fq : ℝ) ^ (a * m)) / 4 ≤ (S.ncard : ℝ) := by
    have hfloorR : (((Fintype.card F / 2 : ℕ)) : ℝ) ≤ (S.ncard : ℝ) := by
      exact_mod_cast hSfloor
    have hquarter : (Fintype.card F : ℝ) / 4 ≤ ((Fintype.card F / 2 : ℕ) : ℝ) :=
      cast_div_two_le_of_two_le (Fintype.card F) hcardF2
    have hcardR : (Fintype.card F : ℝ) = (Fintype.card Fq : ℝ) ^ (a * m) := by
      exact_mod_cast hcard
    linarith
  -- Numerical extraction.
  have hineq : ((Fintype.card Fq : ℝ) ^ (a * m)) / 8 ≤
      ((deg : ℝ) * ((a * m : ℕ) : ℝ)) * (Primes.ncard : ℝ) := by
    nlinarith [hpointsR, hexcl, hcountR]
  have hdegpos : (0 : ℝ) < (deg : ℝ) := by exact_mod_cast hDpos
  have hNposR : (0 : ℝ) < ((a * m : ℕ) : ℝ) := by exact_mod_cast hNpos
  have hdenpos : (0 : ℝ) < 8 * (deg : ℝ) * ((a * m : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hdenpos]
  nlinarith [hineq]

end CarlitzAxSchanuel.Chebotarev

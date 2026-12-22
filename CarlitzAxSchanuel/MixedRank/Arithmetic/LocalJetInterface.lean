module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.SeparationAssembly
public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Smooth.Fiber
public import Mathlib.RingTheory.Unramified.LocalRing
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure

@[expose] public section

set_option warningAsError false

set_option maxHeartbeats 2000000

/-!
# Local-jet interface

The interface for the higher-precision local-jet argument that proves the separation theorem
without an inactivity hypothesis.

* `ThetaShiftJets Fq K B` packages the truncated Taylor jets of `y ∈ K` under the formal shift
  `θ ↦ θ + Z`, to precision `Z^{B+1}`.
* `LocalExpansion P B` packages the local expansion at a prime `P` of `O_K` into a Hahn series
  field over the residue field, normalized so `θ` maps to `λ + s`, and compatible with the
  algebraic Taylor jets modulo `P`.
* `nonempty_thetaShiftJets` and `nonempty_localExpansion` construct these data; the collision
  arguments use only this interface.
-/

namespace CarlitzAxSchanuel

open Polynomial CarlitzAxSchanuel.Arithmetic
open scoped nonZeroDivisors

variable {Fq : Type*} [Field Fq]

universe uK

/-- Truncated Taylor jets of elements of a field `K` under the formal shift `θ ↦ θ + Z`,
encoded directly by coefficient functions `jet y j ∈ K` for `0 ≤ j ≤ B`. -/
structure ThetaShiftJets (K : Type*) [Field K] [Algebra (RatFunc Fq) K] (B : ℕ) where
  jet : K → ℕ → K
  jet_eq_zero : ∀ y j, B < j → jet y j = 0
  jet_zero : ∀ j, jet 0 j = 0
  jet_one : jet 1 0 = 1 ∧ ∀ j, 0 < j → jet 1 j = 0
  jet_add : ∀ x y j, j ≤ B → jet (x + y) j = jet x j + jet y j
  jet_mul : ∀ x y j, j ≤ B →
    jet (x * y) j = ∑ a ∈ Finset.range (j + 1), jet x a * jet y (j - a)
  jet_zero_order : ∀ y : K, jet y 0 = y
  jet_theta_zero : jet (algebraMap (RatFunc Fq) K RatFunc.X) 0 =
    algebraMap (RatFunc Fq) K RatFunc.X
  jet_theta_one : 1 ≤ B → jet (algebraMap (RatFunc Fq) K RatFunc.X) 1 = 1
  jet_theta_gt : ∀ j, 2 ≤ j → jet (algebraMap (RatFunc Fq) K RatFunc.X) j = 0
  jet_fq_zero : ∀ c : Fq, jet (algebraMap (RatFunc Fq) K (RatFunc.C c)) 0 =
    algebraMap (RatFunc Fq) K (RatFunc.C c)
  jet_fq_pos : ∀ c : Fq, ∀ j, 0 < j → jet (algebraMap (RatFunc Fq) K (RatFunc.C c)) j = 0

/-- Existence of the truncated algebraic Taylor-shift jets on a finite dimensional extension
`K / Fq(θ)`. -/
theorem nonempty_thetaShiftJets (K : Type*) [Field K] [Algebra (RatFunc Fq) K]
    [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [Algebra.IsSeparable (RatFunc Fq) K] (B : ℕ) :
    Nonempty (ThetaShiftJets (Fq := Fq) K B) := by
  classical
  -- The truncated shift ring `B = K⟦Z⟧ / (Z ^ (B+1))`, with nilpotent ideal `(Z)`.
  let n : ℕ := B + 1
  let I0 : Ideal (PowerSeries K) := Ideal.span {PowerSeries.X ^ n}
  let B' := PowerSeries K ⧸ I0
  let mkB : PowerSeries K →+* B' := Ideal.Quotient.mk I0
  let θK : K := algebraMap Fq[X] K Polynomial.X
  -- The algebraic Taylor shift on polynomials, `p(θ) ↦ p(θ + Z)`.
  let cK : Fq →+* K := (algebraMap Fq[X] K).comp Polynomial.C
  let φ : Fq[X] →+* PowerSeries K :=
    Polynomial.eval₂RingHom (PowerSeries.C.comp cK)
      (PowerSeries.C θK + PowerSeries.X)
  have hconstφ : (PowerSeries.constantCoeff (R := K)).comp φ = algebraMap Fq[X] K := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [φ, cK]
    · simp [φ, θK]
  have hinj_poly : Function.Injective (algebraMap Fq[X] K) := by
    have hcomp : (algebraMap Fq[X] K) =
        (algebraMap (RatFunc Fq) K).comp (algebraMap Fq[X] (RatFunc Fq)) :=
      IsScalarTower.algebraMap_eq Fq[X] (RatFunc Fq) K
    rw [hcomp]
    exact (RingHom.injective (algebraMap (RatFunc Fq) K)).comp
      (RatFunc.algebraMap_injective (K := Fq))
  -- The image of a nonzero polynomial is a unit in the truncated power-series ring.
  have hunit_phi : ∀ p : Fq[X], p ∈ (Fq[X])⁰ → IsUnit (mkB (φ p)) := by
    intro p hp
    have hpne : p ≠ 0 := nonZeroDivisors.ne_zero hp
    -- `mkB (φ p)` is the image of the unit `φ p` in the quotient ring.
    have hup : IsUnit (φ p) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      have hne : (PowerSeries.constantCoeff.comp φ) p ≠ 0 := by
        rw [hconstφ]
        exact fun h => hpne (hinj_poly (by simpa using h))
      exact isUnit_iff_ne_zero.mpr hne
    exact hup.map mkB
  let φB : Fq[X] →+* B' := mkB.comp φ
  have hunit_φB : ∀ p : (Fq[X])⁰, IsUnit (φB (p : Fq[X])) := by
    intro p
    exact hunit_phi p p.2
  -- Localize at polynomials to obtain the `Fq(θ)`-algebra structure with θ ↦ θ + Z.
  let baseShift : RatFunc Fq →+* B' :=
    IsLocalization.lift (M := (Fq[X])⁰) (S := RatFunc Fq) (P := B') (g := φB) hunit_φB
  letI : Algebra (RatFunc Fq) B' := baseShift.toAlgebra
  -- Evaluation at `Z = 0` descends to `B' → K`.
  have hkerI0 : I0 ≤ RingHom.ker (PowerSeries.constantCoeff (R := K)) := by
    rw [Ideal.span_le]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    simp [RingHom.mem_ker, PowerSeries.constantCoeff_X]
  let evalB : B' →+* K :=
    Ideal.Quotient.lift I0 (PowerSeries.constantCoeff (R := K)) hkerI0
  have evalB_mkB : ∀ f : PowerSeries K, evalB (mkB f) = PowerSeries.constantCoeff f := by
    intro f
    rfl
  have hker_eq : RingHom.ker evalB = Ideal.span {mkB PowerSeries.X} := by
    apply le_antisymm
    · intro z hz
      obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective z
      rw [← hf] at hz ⊢
      have hz_f : PowerSeries.constantCoeff f = 0 := by
        rw [← evalB_mkB f]
        exact RingHom.mem_ker.mp hz
      rw [Ideal.mem_span_singleton']
      refine ⟨mkB (PowerSeries.mk fun p => PowerSeries.coeff (p + 1) f), ?_⟩
      have hf_eq : f = PowerSeries.X *
          PowerSeries.mk (fun p => PowerSeries.coeff (p + 1) f) := by
        calc f = PowerSeries.X * PowerSeries.mk (fun p => PowerSeries.coeff (p + 1) f) +
              PowerSeries.C (PowerSeries.constantCoeff f) :=
              PowerSeries.eq_X_mul_shift_add_const f
          _ = PowerSeries.X * PowerSeries.mk (fun p => PowerSeries.coeff (p + 1) f) := by
              rw [hz_f, map_zero, add_zero]
      calc mkB (PowerSeries.mk fun p => PowerSeries.coeff (p + 1) f) * mkB PowerSeries.X
          = mkB ((PowerSeries.mk fun p => PowerSeries.coeff (p + 1) f) * PowerSeries.X) := by
            rw [map_mul]
        _ = mkB (PowerSeries.X * PowerSeries.mk (fun p => PowerSeries.coeff (p + 1) f)) := by
            rw [mul_comm]
        _ = mkB f := by rw [← hf_eq]
    · rw [Ideal.span_le]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst z
      simp [RingHom.mem_ker, evalB_mkB, PowerSeries.constantCoeff_X]
  have hker_nil : IsNilpotent (RingHom.ker evalB) := by
    rw [hker_eq]
    refine ⟨n, ?_⟩
    rw [Ideal.span_singleton_pow]
    have hx : (mkB PowerSeries.X) ^ n = 0 := by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton _)
    rw [hx]
    simp
  have hsurj : Function.Surjective evalB := by
    intro y
    refine ⟨mkB (PowerSeries.C y), ?_⟩
    rw [evalB_mkB, PowerSeries.constantCoeff_C]
  -- `evalB` is a `RatFunc Fq`-algebra hom.
  have heval_base : ∀ c : RatFunc Fq, evalB (baseShift c) = algebraMap (RatFunc Fq) K c := by
    have hcomp : evalB.comp baseShift = (algebraMap (RatFunc Fq) K) := by
      apply IsLocalization.ringHom_ext (M := (Fq[X])⁰) (S := RatFunc Fq) (P := K)
      refine RingHom.ext fun p => ?_
      change evalB (baseShift (algebraMap Fq[X] (RatFunc Fq) p)) =
        algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) p)
      have hlift : baseShift (algebraMap Fq[X] (RatFunc Fq) p) = φB p :=
        IsLocalization.lift_eq hunit_φB p
      rw [hlift]
      change evalB (Ideal.Quotient.mk I0 (φ p)) =
        algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) p)
      rw [evalB_mkB, show PowerSeries.constantCoeff (φ p) = algebraMap Fq[X] K p from
        RingHom.congr_fun hconstφ p]
      exact IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K p
    intro c
    exact RingHom.congr_fun hcomp c
  let g : B' →ₐ[RatFunc Fq] K :=
    { toRingHom := evalB
      commutes' := fun c => by
        change evalB (baseShift c) = algebraMap (RatFunc Fq) K c
        exact heval_base c }
  haveI : Algebra.FormallyEtale (RatFunc Fq) K :=
    Algebra.FormallyEtale.of_isSeparable (RatFunc Fq) K
  -- Formal smoothness lifts the identity `K → B'/(Z) = K` to `K → B'`, realizing θ ↦ θ + Z.
  have hker_g : IsNilpotent (RingHom.ker (g : B' →+* K)) := by
    simpa [g] using hker_nil
  let Φ : K →ₐ[RatFunc Fq] B' :=
    Algebra.FormallySmooth.liftOfSurjective (R := RatFunc Fq) (A := K) (B := B') (C := K)
      (f := AlgHom.id (RatFunc Fq) K) (g := g) hsurj hker_g
  have hΦ_eval : ∀ y : K, evalB (Φ y) = y := by
    intro y
    simpa [g] using Algebra.FormallySmooth.liftOfSurjective_apply (R := RatFunc Fq) (A := K) (B := B')
      (C := K) (f := AlgHom.id (RatFunc Fq) K) (g := g) hsurj hker_g y
  -- Coefficient extraction `Z^j` on `B'` for `j ≤ B`.
  let coeffB : ℕ → B' → K := fun j z =>
    PowerSeries.coeff j (Classical.choose (Ideal.Quotient.mk_surjective z))
  have coeffB_mk : ∀ (j : ℕ) (f : PowerSeries K), j ≤ B → coeffB j (mkB f) = PowerSeries.coeff j f := by
    intro j f hj
    let f' : PowerSeries K := Classical.choose (Ideal.Quotient.mk_surjective (mkB f))
    have hf' : mkB f' = mkB f := Classical.choose_spec (Ideal.Quotient.mk_surjective (mkB f))
    have hdiff : f' - f ∈ I0 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hf', sub_self]
    rw [Ideal.mem_span_singleton'] at hdiff
    obtain ⟨q, hq⟩ := hdiff
    have hq' : f' - f = PowerSeries.X ^ n * q := by
      calc f' - f = q * PowerSeries.X ^ n := hq.symm
        _ = PowerSeries.X ^ n * q := mul_comm _ _
    change PowerSeries.coeff j f' = PowerSeries.coeff j f
    have hzero : PowerSeries.coeff j (PowerSeries.X ^ n * q) = 0 := by
      rw [PowerSeries.coeff_X_pow_mul']
      have : ¬ n ≤ j := by omega
      simp [this]
    have hsub : f' = f + PowerSeries.X ^ n * q := by rw [← hq']; abel
    rw [hsub, map_add, hzero, add_zero]
  have coeffB_eq_of_mk : ∀ {j : ℕ} {f : PowerSeries K} {z : B'}, j ≤ B →
      mkB f = z → coeffB j z = PowerSeries.coeff j f := by
    intro j f z hj hz
    rw [← hz]
    exact coeffB_mk j f hj
  have coeffB_add : ∀ {j : ℕ}, j ≤ B → ∀ a b : B',
      coeffB j (a + b) = coeffB j a + coeffB j b := by
    intro j hj a b
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective b
    have hfg : mkB (f + g) = a + b := by
      rw [map_add, hf, hg]
    rw [coeffB_eq_of_mk hj hf, coeffB_eq_of_mk hj hg, coeffB_eq_of_mk hj hfg]
    simpa using (PowerSeries.coeff j).map_add f g
  have coeffB_mul : ∀ {j : ℕ}, j ≤ B → ∀ a b : B',
      coeffB j (a * b) = ∑ i ∈ Finset.range (j + 1), coeffB i a * coeffB (j - i) b := by
    intro j hj a b
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective b
    have hfg : mkB (f * g) = a * b := by
      rw [map_mul, hf, hg]
    rw [coeffB_eq_of_mk hj hfg, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun x y => PowerSeries.coeff x f * PowerSeries.coeff y g) j]
    apply Finset.sum_congr rfl
    intro i hi
    have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hji : j - i ≤ B := by omega
    rw [coeffB_eq_of_mk (j := i) (f := f) (z := a) (by omega) hf,
        coeffB_eq_of_mk (j := j - i) (f := g) (z := b) hji hg]
  have coeffB_zero : ∀ {j : ℕ}, j ≤ B → coeffB j (0 : B') = 0 := by
    intro j hj
    have h : mkB (0 : PowerSeries K) = (0 : B') := map_zero _
    rw [coeffB_eq_of_mk hj h]
    simp
  have coeffB_one : ∀ {j : ℕ}, j ≤ B → coeffB j (1 : B') = if j = 0 then 1 else 0 := by
    intro j hj
    have h : mkB (1 : PowerSeries K) = (1 : B') := map_one _
    rw [coeffB_eq_of_mk hj h]
    simp [PowerSeries.coeff_one]
  have coeffB_zero_eq_eval : ∀ z : B', coeffB 0 z = evalB z := by
    intro z
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective z
    rw [coeffB_eq_of_mk (Nat.zero_le B) hf]
    rw [← hf, evalB_mkB]
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  -- The algebraic endpoint θ and its shift realization in `B'`.
  have hθ_eq : θK = algebraMap (RatFunc Fq) K RatFunc.X := by
    rw [← RatFunc.algebraMap_X]
    exact IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K Polynomial.X
  have hΦ_theta : Φ (algebraMap (RatFunc Fq) K RatFunc.X) =
      mkB (PowerSeries.C (algebraMap (RatFunc Fq) K RatFunc.X) + PowerSeries.X) := by
    have hcomm : Φ (algebraMap (RatFunc Fq) K RatFunc.X) =
        algebraMap (RatFunc Fq) B' RatFunc.X := AlgHom.commutes Φ RatFunc.X
    rw [hcomm]
    change baseShift RatFunc.X = _
    have hbaseX : baseShift RatFunc.X = φB Polynomial.X := by
      rw [show RatFunc.X = algebraMap Fq[X] (RatFunc Fq) Polynomial.X from
        (RatFunc.algebraMap_X).symm]
      exact IsLocalization.lift_eq hunit_φB Polynomial.X
    rw [hbaseX]
    change mkB (φ Polynomial.X) = _
    have hφX : φ Polynomial.X = PowerSeries.C θK + PowerSeries.X := by
      simp [φ]
    rw [hφX, hθ_eq]
  have hΦ_fq : ∀ c : Fq, Φ (algebraMap (RatFunc Fq) K (RatFunc.C c)) =
      mkB (PowerSeries.C (algebraMap (RatFunc Fq) K (RatFunc.C c))) := by
    intro c
    have hcomm : Φ (algebraMap (RatFunc Fq) K (RatFunc.C c)) =
        algebraMap (RatFunc Fq) B' (RatFunc.C c) := AlgHom.commutes Φ (RatFunc.C c)
    rw [hcomm]
    change baseShift (RatFunc.C c) = _
    have hC : RatFunc.C c = algebraMap Fq[X] (RatFunc Fq) (Polynomial.C c) :=
      (RatFunc.algebraMap_C c).symm
    have hbaseC : baseShift (RatFunc.C c) = φB (Polynomial.C c) := by
      rw [hC]
      exact IsLocalization.lift_eq hunit_φB (Polynomial.C c)
    rw [hbaseC]
    change mkB (φ (Polynomial.C c)) = _
    have hφC : φ (Polynomial.C c) = PowerSeries.C (algebraMap Fq[X] K (Polynomial.C c)) := by
      simp [φ, cK]
    rw [hφC]
    have hc : algebraMap Fq[X] K (Polynomial.C c) =
        algebraMap (RatFunc Fq) K (RatFunc.C c) := by
      rw [IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K (Polynomial.C c), hC]
    rw [hc]
  let jetFun : K → ℕ → K := fun y j =>
    if j ≤ B then coeffB j (Φ y) else 0
  refine ⟨
    {
      jet := jetFun
      jet_eq_zero := by
        intro y j hj
        simp [jetFun, Nat.not_le.mpr hj]
      jet_zero := by
        intro j
        by_cases hj : j ≤ B
        · simp only [jetFun, if_pos hj, map_zero, coeffB_zero hj]
        · simp only [jetFun, if_neg hj]
      jet_one := by
        constructor
        · simp only [jetFun, if_pos (Nat.zero_le B), map_one]
          rw [coeffB_one (j := 0) (Nat.zero_le B)]
          simp
        · intro j hj
          by_cases hjB : j ≤ B
          · simp only [jetFun, if_pos hjB, map_one]
            rw [coeffB_one (j := j) hjB]
            simp [hj.ne']
          · simp only [jetFun, if_neg hjB]
      jet_add := by
        intro x y j hj
        simp only [jetFun, if_pos hj]
        rw [map_add Φ x y, coeffB_add hj]
      jet_mul := by
        intro x y j hj
        simp only [jetFun, if_pos hj]
        rw [map_mul Φ x y, coeffB_mul hj]
        apply Finset.sum_congr rfl
        intro a ha
        have haj : a ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have haB : a ≤ B := le_trans haj hj
        have hjaB : j - a ≤ B := by omega
        rw [if_pos haB, if_pos hjaB]
      jet_zero_order := by
        intro y
        simp only [jetFun, if_pos (Nat.zero_le B)]
        rw [coeffB_zero_eq_eval, hΦ_eval]
      jet_theta_zero := by
        have h0 : (0 : ℕ) ≤ B := Nat.zero_le B
        simp only [jetFun, if_pos h0]
        rw [hΦ_theta, coeffB_mk 0
          (PowerSeries.C (algebraMap (RatFunc Fq) K RatFunc.X) + PowerSeries.X) h0]
        simp [PowerSeries.coeff_C, PowerSeries.coeff_X]
      jet_theta_one := by
        intro hB
        have h1 : (1 : ℕ) ≤ B := hB
        simp only [jetFun, if_pos h1]
        rw [hΦ_theta, coeffB_mk 1
          (PowerSeries.C (algebraMap (RatFunc Fq) K RatFunc.X) + PowerSeries.X) h1]
        simp [PowerSeries.coeff_C, PowerSeries.coeff_X]
      jet_theta_gt := by
        intro j hj
        by_cases hjB : j ≤ B
        · simp only [jetFun, if_pos hjB]
          rw [hΦ_theta, coeffB_mk j
            (PowerSeries.C (algebraMap (RatFunc Fq) K RatFunc.X) + PowerSeries.X) hjB]
          have hj0 : j ≠ 0 := by omega
          have hj1 : j ≠ 1 := by omega
          simp [PowerSeries.coeff_C, PowerSeries.coeff_X, hj0, hj1]
        · simp only [jetFun, if_neg hjB]
      jet_fq_zero := by
        intro c
        have h0 : (0 : ℕ) ≤ B := Nat.zero_le B
        simp only [jetFun, if_pos h0]
        rw [hΦ_fq c, coeffB_mk 0
          (PowerSeries.C (algebraMap (RatFunc Fq) K (RatFunc.C c))) h0]
        simp [PowerSeries.coeff_C, PowerSeries.coeff_X]
      jet_fq_pos := by
        intro c j hj
        by_cases hjB : j ≤ B
        · simp only [jetFun, if_pos hjB]
          rw [hΦ_fq c, coeffB_mk j
            (PowerSeries.C (algebraMap (RatFunc Fq) K (RatFunc.C c))) hjB]
          simp [PowerSeries.coeff_C, hj.ne']
        · simp only [jetFun, if_neg hjB]
    }⟩

/-- Local expansion data at a prime `P` of `O_K`, compatible with the algebraic Taylor jets
`J`.  `loc` is the embedding of `K` into the Hahn-series local field over the residue field
`κ`; `θ` is normalized to `θ_residue + s`. -/
structure LocalExpansion {K : Type uK} [Field K] [Algebra (RatFunc Fq) K]
    [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (B : ℕ) (J : ThetaShiftJets (Fq := Fq) K B) where
  κ : Type uK
  [fieldκ : Field κ]
  [fintypeκ : Fintype κ]
  [charPκ : CharP κ p]
  loc : K →+* HahnSeries ℤ κ
  thetaResidue : κ
  loc_theta : loc (algebraMap (RatFunc Fq) K RatFunc.X) =
    HahnSeries.single (0 : ℤ) thetaResidue + HahnSeries.single (1 : ℤ) 1
  loc_taylor : ∀ (y : K) (j : ℕ), j ≤ B →
    (loc y).coeff (j : ℤ) = (loc (J.jet y j)).coeff 0
  loc_jet_hasse : ∀ (y : K) (j : ℕ), j ≤ B →
    loc (J.jet y j) = LaurentSeries.hasseDeriv κ j (loc y)
  loc_integralAt_iff : ∀ y : K,
    CarlitzAxSchanuel.Arithmetic.IntegralAt P y ↔
      ∀ n : ℤ, n < 0 → (loc y).coeff n = 0
  loc_inPrime_iff : ∀ y : K,
    CarlitzAxSchanuel.Arithmetic.InPrime P y ↔
      (∀ n : ℤ, n < 0 → (loc y).coeff n = 0) ∧ (loc y).coeff 0 = 0

attribute [instance] LocalExpansion.fieldκ LocalExpansion.fintypeκ
  LocalExpansion.charPκ

section LocalExpansionHelpers

open scoped TensorProduct

/-! ### Step A: `LaurentSeries.hasseDeriv` Leibniz rule and truncated Taylor shift -/

private lemma ring_choose_add_int (a b : ℤ) (j : ℕ) :
    Ring.choose (a + b) j =
      ∑ i ∈ Finset.range (j + 1), Ring.choose a i * Ring.choose b (j - i) := by
  rw [Ring.add_choose_eq j (Commute.all a b)]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun x y => Ring.choose a x * Ring.choose b y) j

private lemma laurentSeries_hasseDeriv_one (κ : Type*) [Field κ] (j : ℕ) :
    LaurentSeries.hasseDeriv κ j (1 : LaurentSeries κ) =
      if j = 0 then (1 : LaurentSeries κ) else 0 := by
  ext n
  rw [LaurentSeries.hasseDeriv_coeff]
  by_cases hj : j = 0
  · subst hj
    simp
  · simp only [if_neg hj]
    change Ring.choose (n + j) j • (HahnSeries.single (0 : ℤ) (1 : κ)).coeff (n + j) = 0
    rw [HahnSeries.coeff_single]
    split_ifs with h
    · rw [h, show (0 : ℤ) = (0 : ℕ) from rfl, Ring.choose_natCast,
        Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]
      simp
    · simp

private lemma laurentSeries_hasseDeriv_zero_single (κ : Type*) [Field κ] (c : κ) (j : ℕ) :
    LaurentSeries.hasseDeriv κ j (HahnSeries.single (0 : ℤ) c) =
      if j = 0 then HahnSeries.single (0 : ℤ) c else 0 := by
  ext n
  rw [LaurentSeries.hasseDeriv_coeff, HahnSeries.coeff_single]
  by_cases hj : j = 0
  · subst hj
    simp [HahnSeries.coeff_single]
  · simp only [if_neg hj]
    split_ifs with h
    · rw [h, show (0 : ℤ) = (0 : ℕ) from rfl, Ring.choose_natCast,
        Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]
      simp
    · simp

private lemma laurentSeries_hasseDeriv_single_one (κ : Type*) [Field κ] (j : ℕ) :
    LaurentSeries.hasseDeriv κ j (HahnSeries.single (1 : ℤ) (1 : κ)) =
      if j = 0 then HahnSeries.single (1 : ℤ) 1
      else if j = 1 then HahnSeries.single (0 : ℤ) 1
      else 0 := by
  ext n
  rw [LaurentSeries.hasseDeriv_coeff, HahnSeries.coeff_single]
  by_cases hj0 : j = 0
  · subst hj0
    simp [HahnSeries.coeff_single]
  · by_cases hj1 : j = 1
    · subst hj1
      simp only [if_neg hj0, if_pos rfl, HahnSeries.coeff_single]
      by_cases hn : n = 0
      · subst hn; simp
      · have h1 : n + 1 ≠ 1 := by omega
        simp [hn, h1]
    · simp only [if_neg hj0, if_neg hj1, HahnSeries.coeff_zero]
      split_ifs with h
      · rw [h]
        have hch : Ring.choose (1 : ℤ) j = 0 := by
          rw [show (1 : ℤ) = (1 : ℕ) from rfl, Ring.choose_natCast]
          exact_mod_cast Nat.choose_eq_zero_of_lt (by omega)
        simp [hch]
      · simp

private lemma laurentSeries_hasseDeriv_mul (κ : Type*) [Field κ] (j : ℕ)
    (f g : LaurentSeries κ) :
    LaurentSeries.hasseDeriv κ j (f * g) =
      ∑ a ∈ Finset.range (j + 1),
        LaurentSeries.hasseDeriv κ a f * LaurentSeries.hasseDeriv κ (j - a) g := by
  classical
  ext n
  rw [LaurentSeries.hasseDeriv_coeff, HahnSeries.coeff_mul, HahnSeries.coeff_sum]
  simp_rw [HahnSeries.coeff_mul, LaurentSeries.hasseDeriv_coeff]
  rw [Finset.smul_sum]
  -- Expand LHS using Vandermonde (`ring_choose_add_int`) and swap sums.
  have hanti_eq : ∀ (x y : LaurentSeries κ) (a : ℤ),
      @Finset.antidiagonal ℤ _ _ _ x.support y.support x.isPWO_support y.isPWO_support a =
        @Finset.antidiagonal ℤ _ _ _ x.support y.support x.isPWO_support y.isPWO_support a := fun _ _ _ => rfl
  rw [show ∑ y ∈ @Finset.antidiagonal ℤ _ _ _ f.support g.support f.isPWO_support g.isPWO_support (n + (j : ℤ)),
      Ring.choose (n + (j : ℤ)) j • (f.coeff y.1 * g.coeff y.2) =
      ∑ a ∈ Finset.range (j + 1),
        ∑ y ∈ @Finset.antidiagonal ℤ _ _ _ f.support g.support f.isPWO_support g.isPWO_support (n + (j : ℤ)),
          (Ring.choose y.1 a * Ring.choose y.2 (j - a)) • (f.coeff y.1 * g.coeff y.2) by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y hy
    rw [Finset.mem_antidiagonal] at hy
    rw [← hy.2.2, ring_choose_add_int y.1 y.2 j, Finset.sum_smul]]
  apply Finset.sum_congr rfl
  intro a ha
  have ha_le : a ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  let A_small := @Finset.antidiagonal ℤ _ _ _
    (LaurentSeries.hasseDeriv κ a f).support
    (LaurentSeries.hasseDeriv κ (j - a) g).support
    (LaurentSeries.hasseDeriv κ a f).isPWO_support
    (LaurentSeries.hasseDeriv κ (j - a) g).isPWO_support n
  let A_big := @Finset.antidiagonal ℤ _ _ _ f.support g.support f.isPWO_support g.isPWO_support (n + (j : ℤ))
  let φ : ℤ × ℤ → ℤ × ℤ := fun x => (x.1 + (a : ℤ), x.2 + ((j - a : ℕ) : ℤ))
  have hsub : A_small.image φ ⊆ A_big := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    rw [Finset.mem_antidiagonal] at hx ⊢
    refine ⟨?_, ?_, ?_⟩
    · have hfx := hx.1
      rw [HahnSeries.mem_support, LaurentSeries.hasseDeriv_coeff] at hfx
      rw [HahnSeries.mem_support]
      dsimp [φ]; intro h0; exact hfx (by rw [h0, smul_zero])
    · have hgx := hx.2.1
      rw [HahnSeries.mem_support, LaurentSeries.hasseDeriv_coeff] at hgx
      rw [HahnSeries.mem_support]
      dsimp [φ]; intro h0; exact hgx (by rw [h0, smul_zero])
    · have hsum := hx.2.2; dsimp [φ]; omega
  symm
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro x _
      dsimp [φ]
      simp only [zsmul_eq_mul, Int.cast_mul]
      ring
    · intro x₁ _ x₂ _ h
      dsimp [φ] at h
      have h1 := congr_arg Prod.fst h
      have h2 := congr_arg Prod.snd h
      exact Prod.ext (by omega) (by omega)
  · intro y hy hnot
    have hvan : Ring.choose y.1 a • f.coeff y.1 = 0 ∨
        Ring.choose y.2 (j - a) • g.coeff y.2 = 0 := by
      by_contra hall
      push_neg at hall
      apply hnot
      refine Finset.mem_image.mpr ⟨(y.1 - (a : ℤ), y.2 - ((j - a : ℕ) : ℤ)), ?_, ?_⟩
      · rw [Finset.mem_antidiagonal] at hy ⊢
        refine ⟨?_, ?_, ?_⟩
        · rw [HahnSeries.mem_support, LaurentSeries.hasseDeriv_coeff, sub_add_cancel]
          exact hall.1
        · rw [HahnSeries.mem_support, LaurentSeries.hasseDeriv_coeff, sub_add_cancel]
          exact hall.2
        · have := hy.2.2; omega
      · dsimp [φ]; exact Prod.ext (sub_add_cancel _ _) (sub_add_cancel _ _)
    rcases hvan with h1 | h2
    · rw [show (Ring.choose y.1 a * Ring.choose y.2 (j - a)) • (f.coeff y.1 * g.coeff y.2) =
          (Ring.choose y.1 a • f.coeff y.1) * (Ring.choose y.2 (j - a) • g.coeff y.2) by
        simp only [zsmul_eq_mul, Int.cast_mul]; ring, h1, zero_mul]
    · rw [show (Ring.choose y.1 a * Ring.choose y.2 (j - a)) • (f.coeff y.1 * g.coeff y.2) =
          (Ring.choose y.1 a • f.coeff y.1) * (Ring.choose y.2 (j - a) • g.coeff y.2) by
        simp only [zsmul_eq_mul, Int.cast_mul]; ring, h2, mul_zero]

/-! ### Step B: `loc_taylor` for all `y ∈ K` (including poles) via formal unramifiedness -/

private lemma loc_jet_hasse_of_loc {Fq K κ : Type*} [Field Fq] [Field K] [Field κ]
    [Algebra (RatFunc Fq) K] [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [Algebra.IsSeparable (RatFunc Fq) K]
    {B : ℕ} (J : ThetaShiftJets (Fq := Fq) K B)
    (loc : K →+* LaurentSeries κ) (thetaResidue : κ)
    (loc_theta : loc (algebraMap (RatFunc Fq) K RatFunc.X) =
      HahnSeries.single (0 : ℤ) thetaResidue + HahnSeries.single (1 : ℤ) 1)
    (loc_fq : ∀ c : Fq, ∃ c' : κ,
      loc (algebraMap (RatFunc Fq) K (RatFunc.C c)) = HahnSeries.single (0 : ℤ) c') :
    ∀ (y : K) (j : ℕ), j ≤ B →
      loc (J.jet y j) = LaurentSeries.hasseDeriv κ j (loc y) := by
  classical
  let L := LaurentSeries κ
  let n : ℕ := B + 1
  let I0 : Ideal (PowerSeries L) := Ideal.span {PowerSeries.X ^ n}
  let T := PowerSeries L ⧸ I0
  let mkT : PowerSeries L →+* T := Ideal.Quotient.mk I0
  -- Coefficient extraction on `T` for `j ≤ B`.
  let coeffT : ℕ → T → L := fun j z =>
    PowerSeries.coeff j (Classical.choose (Ideal.Quotient.mk_surjective z))
  have coeffT_mk : ∀ (j : ℕ) (f : PowerSeries L), j ≤ B →
      coeffT j (mkT f) = PowerSeries.coeff j f := by
    intro j f hj
    let f' := Classical.choose (Ideal.Quotient.mk_surjective (mkT f))
    have hf' : mkT f' = mkT f := Classical.choose_spec (Ideal.Quotient.mk_surjective (mkT f))
    have hdiff : f' - f ∈ I0 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hf', sub_self]
    rw [Ideal.mem_span_singleton'] at hdiff
    obtain ⟨q, hq⟩ := hdiff
    have hq' : f' = f + PowerSeries.X ^ n * q := by
      have : f' - f = PowerSeries.X ^ n * q := hq.symm.trans (mul_comm _ _)
      rw [← this]; abel
    change PowerSeries.coeff j f' = PowerSeries.coeff j f
    rw [hq', map_add, PowerSeries.coeff_X_pow_mul']
    have : ¬ n ≤ j := by omega
    simp [this]
  have mkT_eq_of_coeff : ∀ (f g : PowerSeries L),
      (∀ j ≤ B, PowerSeries.coeff j f = PowerSeries.coeff j g) → mkT f = mkT g := by
    intro f g hfg
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
    refine ⟨PowerSeries.mk (fun k => PowerSeries.coeff (k + n) (f - g)), ?_⟩
    ext k
    rw [mul_comm, PowerSeries.coeff_X_pow_mul']
    by_cases hk : n ≤ k
    · rw [if_pos hk, PowerSeries.coeff_mk, show k - n + n = k by omega]
    · rw [if_neg hk]
      have hkB : k ≤ B := by omega
      simp [hfg k hkB]
  -- Evaluation at `Z = 0`: `T →+* L`, with nilpotent kernel `(Z)`.
  have hkerI0 : I0 ≤ RingHom.ker (PowerSeries.constantCoeff (R := L)) := by
    rw [Ideal.span_le]
    intro z hz
    rw [Set.mem_singleton_iff] at hz; subst z
    simp [RingHom.mem_ker, PowerSeries.constantCoeff_X]
  let evalT : T →+* L :=
    Ideal.Quotient.lift I0 (PowerSeries.constantCoeff (R := L)) hkerI0
  have hker_nil : IsNilpotent (RingHom.ker evalT) := by
    have hker_eq : RingHom.ker evalT = Ideal.span {mkT PowerSeries.X} := by
      apply le_antisymm
      · intro z hz
        obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective z
        rw [← hf] at hz ⊢
        have hz_f : PowerSeries.constantCoeff f = 0 := by
          change evalT (mkT f) = 0 at hz; exact hz
        rw [Ideal.mem_span_singleton']
        refine ⟨mkT (PowerSeries.mk fun k => PowerSeries.coeff (k + 1) f), ?_⟩
        rw [← map_mul, mul_comm]
        have hf_eq : PowerSeries.X * PowerSeries.mk (fun k => PowerSeries.coeff (k + 1) f) = f := by
          have := PowerSeries.eq_X_mul_shift_add_const f
          rw [hz_f, map_zero, add_zero] at this
          exact this.symm
        change mkT (PowerSeries.X * PowerSeries.mk (fun k => PowerSeries.coeff (k + 1) f)) = mkT f
        rw [hf_eq]
      · rw [Ideal.span_le]
        intro z hz
        rw [Set.mem_singleton_iff] at hz; subst z
        change PowerSeries.constantCoeff (PowerSeries.X : PowerSeries L) = 0
        exact PowerSeries.constantCoeff_X
    rw [hker_eq]
    refine ⟨n, ?_⟩
    rw [Ideal.span_singleton_pow]
    have hx : (mkT PowerSeries.X) ^ n = 0 := by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton _)
    rw [hx]; simp
  -- First ring hom `ψ₁: K →+* T` via `loc` applied to `J.jet`.
  let ψ₁ : K →+* T :=
    { toFun := fun y => mkT (PowerSeries.mk fun j => loc (J.jet y j))
      map_one' := by
        apply mkT_eq_of_coeff
        intro j _
        rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
        by_cases hj : j = 0
        · subst hj; simp [J.jet_one.1]
        · simp [hj, J.jet_one.2 j (Nat.pos_of_ne_zero hj)]
      map_mul' := fun x y => by
        rw [← map_mul]
        apply mkT_eq_of_coeff
        intro j hj
        rw [PowerSeries.coeff_mk, J.jet_mul x y j hj, map_sum, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun a b => PowerSeries.coeff a (PowerSeries.mk fun k => loc (J.jet x k)) *
                        PowerSeries.coeff b (PowerSeries.mk fun k => loc (J.jet y k))) j]
        apply Finset.sum_congr rfl
        intro a _
        simp [PowerSeries.coeff_mk, map_mul]
      map_zero' := by
        apply mkT_eq_of_coeff
        intro j _
        simp [PowerSeries.coeff_mk, J.jet_zero j]
      map_add' := fun x y => by
        rw [← map_add]
        apply mkT_eq_of_coeff
        intro j hj
        simp [PowerSeries.coeff_mk, J.jet_add x y j hj, map_add] }
  -- Second ring hom `ψ₂: K →+* T` via `hasseDeriv` composed with `loc`.
  let taylorShift : L →+* T :=
    { toFun := fun f => mkT (PowerSeries.mk fun j => LaurentSeries.hasseDeriv κ j f)
      map_one' := by
        apply mkT_eq_of_coeff
        intro j _
        rw [PowerSeries.coeff_mk, PowerSeries.coeff_one, laurentSeries_hasseDeriv_one]
      map_mul' := fun f g => by
        rw [← map_mul]
        apply mkT_eq_of_coeff
        intro j _
        rw [PowerSeries.coeff_mk, laurentSeries_hasseDeriv_mul κ j f g, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun a b => PowerSeries.coeff a (PowerSeries.mk fun k => LaurentSeries.hasseDeriv κ k f) *
                        PowerSeries.coeff b (PowerSeries.mk fun k => LaurentSeries.hasseDeriv κ k g)) j]
        apply Finset.sum_congr rfl
        intro a _
        simp [PowerSeries.coeff_mk]
      map_zero' := by
        apply mkT_eq_of_coeff
        intro j _
        simp [PowerSeries.coeff_mk]
      map_add' := fun f g => by
        rw [← map_add]
        apply mkT_eq_of_coeff
        intro j _
        simp [PowerSeries.coeff_mk] }
  let ψ₂ : K →+* T := taylorShift.comp loc
  -- Equip `T` with the `RatFunc Fq`-algebra structure induced by `ψ₁`.
  letI : Algebra (RatFunc Fq) T := (ψ₁.comp (algebraMap (RatFunc Fq) K)).toAlgebra
  -- Show `ψ₁` and `ψ₂` agree on `RatFunc Fq`, hence both are `RatFunc Fq`-alg homs!
  have hagree_base : ψ₁.comp (algebraMap (RatFunc Fq) K) = ψ₂.comp (algebraMap (RatFunc Fq) K) := by
    apply IsLocalization.ringHom_ext (M := (Fq[X])⁰) (S := RatFunc Fq) (P := T)
    apply Polynomial.ringHom_ext
    · intro c
      change ψ₁ (algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) (Polynomial.C c))) =
        ψ₂ (algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) (Polynomial.C c)))
      rw [RatFunc.algebraMap_C]
      obtain ⟨c', hc'⟩ := loc_fq c
      change mkT (PowerSeries.mk fun j => loc (J.jet (algebraMap (RatFunc Fq) K (RatFunc.C c)) j)) =
        mkT (PowerSeries.mk fun j => LaurentSeries.hasseDeriv κ j (loc (algebraMap (RatFunc Fq) K (RatFunc.C c))))
      apply mkT_eq_of_coeff
      intro j _
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, hc', laurentSeries_hasseDeriv_zero_single]
      by_cases hj : j = 0
      · subst hj; rw [J.jet_fq_zero c, hc']; simp
      · rw [J.jet_fq_pos c j (Nat.pos_of_ne_zero hj), map_zero]; simp [hj]
    · change ψ₁ (algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) Polynomial.X)) =
        ψ₂ (algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) Polynomial.X))
      rw [RatFunc.algebraMap_X]
      change mkT (PowerSeries.mk fun j => loc (J.jet (algebraMap (RatFunc Fq) K RatFunc.X) j)) =
        mkT (PowerSeries.mk fun j => LaurentSeries.hasseDeriv κ j (loc (algebraMap (RatFunc Fq) K RatFunc.X)))
      apply mkT_eq_of_coeff
      intro j hj
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, loc_theta, map_add,
        laurentSeries_hasseDeriv_zero_single, laurentSeries_hasseDeriv_single_one]
      by_cases hj0 : j = 0
      · subst hj0
        rw [J.jet_theta_zero, loc_theta]
        simp
      · by_cases hj1 : j = 1
        · subst hj1
          rw [J.jet_theta_one hj, map_one]
          simp [HahnSeries.single_zero_one]
        · rw [J.jet_theta_gt j (by omega), map_zero]
          simp [hj0, hj1]
  let ψ₁_alg : K →ₐ[RatFunc Fq] T :=
    { toRingHom := ψ₁
      commutes' := fun _ => rfl }
  let ψ₂_alg : K →ₐ[RatFunc Fq] T :=
    { toRingHom := ψ₂
      commutes' := fun c => (RingHom.congr_fun hagree_base c).symm }
  -- Both reduce to `loc` modulo the nilpotent ideal `ker evalT`.
  have heval_eq : ∀ y : K, evalT (ψ₁_alg y) = evalT (ψ₂_alg y) := by
    intro y
    change evalT (mkT (PowerSeries.mk fun j => loc (J.jet y j))) =
      evalT (mkT (PowerSeries.mk fun j => LaurentSeries.hasseDeriv κ j (loc y)))
    change PowerSeries.constantCoeff (PowerSeries.mk fun j => loc (J.jet y j)) =
      PowerSeries.constantCoeff (PowerSeries.mk fun j => LaurentSeries.hasseDeriv κ j (loc y))
    rw [PowerSeries.constantCoeff_mk, PowerSeries.constantCoeff_mk, J.jet_zero_order y,
      LaurentSeries.hasseDeriv_zero]
    rfl
  haveI : Algebra.FormallyEtale (RatFunc Fq) K :=
    Algebra.FormallyEtale.of_isSeparable (RatFunc Fq) K
  have hψ_eq : ψ₁_alg = ψ₂_alg :=
    Algebra.FormallyUnramified.ext' evalT hker_nil ψ₁_alg ψ₂_alg heval_eq
  intro y j hj
  have hy : ψ₁ y = ψ₂ y := AlgHom.congr_fun hψ_eq y
  have hc : coeffT j (ψ₁ y) = coeffT j (ψ₂ y) := congr_arg (coeffT j) hy
  rw [show coeffT j (ψ₁ y) = loc (J.jet y j) by
        change coeffT j (mkT (PowerSeries.mk fun k => loc (J.jet y k))) = _
        rw [coeffT_mk j _ hj, PowerSeries.coeff_mk],
      show coeffT j (ψ₂ y) = LaurentSeries.hasseDeriv κ j (loc y) by
        change coeffT j (mkT (PowerSeries.mk fun k => LaurentSeries.hasseDeriv κ k (loc y))) = _
        rw [coeffT_mk j _ hj, PowerSeries.coeff_mk]] at hc
  exact hc

/-! ### Step C: Constructing `loc: K →+* LaurentSeries κ` via formal étaleness of `O_{K,P}` -/

private lemma finite_of_surj_from_finite {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Module.Finite R A] (f : A →+* B)
    (hf_alg : ∀ r : R, f (algebraMap R A r) = algebraMap R B r)
    (hf_surj : Function.Surjective f) :
    Module.Finite R B :=
  Module.Finite.of_surjective
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun r x => by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, f.map_mul, hf_alg r] }
    hf_surj

private lemma finite_quotient_of_module_finite {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Module.Finite R A] (p₀ : Ideal R) (P : Ideal A)
    (h : p₀ ≤ P.comap (algebraMap R A)) [Finite (R ⧸ p₀)] :
    Finite (A ⧸ P) := by
  classical
  haveI : Module.Finite R (A ⧸ P) :=
    finite_of_surj_from_finite (Ideal.Quotient.mk P) (fun _ => rfl) Ideal.Quotient.mk_surjective
  let f_quot : R ⧸ p₀ →+* A ⧸ P := Ideal.quotientMap P (algebraMap R A) h
  obtain ⟨s, hs⟩ := ‹Module.Finite R (A ⧸ P)›.fg_top
  refine Finite.of_surjective
    (fun c : s → (R ⧸ p₀) => ∑ x : s, f_quot (c x) * x.1) ?_
  intro y
  have hy : y ∈ Submodule.span R (s : Set (A ⧸ P)) := by rw [hs]; trivial
  induction hy using Submodule.span_induction with
  | mem z hz =>
    refine ⟨fun x => if x.1 = z then 1 else 0, ?_⟩
    change (∑ x : s, f_quot (if x.1 = z then 1 else 0) * x.1) = z
    rw [Finset.sum_eq_single ⟨z, hz⟩]
    · simp
    · intro b _ hb; simp [show b.1 ≠ z from fun h => hb (Subtype.ext h)]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  | zero => exact ⟨0, by simp⟩
  | add a b _ _ ha hb =>
    rcases ha with ⟨ca, rfl⟩
    rcases hb with ⟨cb, rfl⟩
    exact ⟨ca + cb, by simp [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]⟩
  | smul r a _ ha =>
    rcases ha with ⟨ca, rfl⟩
    refine ⟨fun x => Ideal.Quotient.mk p₀ r * ca x, ?_⟩
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [map_mul, mul_assoc]
    change f_quot (Ideal.Quotient.mk p₀ r) * (f_quot (ca x) * x.1) =
      r • (f_quot (ca x) * x.1)
    rw [Ideal.quotientMap_mk, Algebra.smul_def]
    rfl

private lemma finite_residueField_atPrime {A : Type*} [CommRing A]
    (P : Ideal A) [P.IsPrime] [P.IsMaximal] [Finite (A ⧸ P)] :
    Finite (IsLocalRing.ResidueField (Localization.AtPrime P)) := by
  haveI : P.LiesOver P := ⟨rfl⟩
  let e1 : (A ⧸ P) ≃+*
      (Localization.AtPrime P ⧸ P.map (algebraMap A (Localization.AtPrime P))) :=
    IsLocalization.AtPrime.equivQuotientMapOfIsMaximal P (Localization.AtPrime P) P
  let e2 : (Localization.AtPrime P ⧸ P.map (algebraMap A (Localization.AtPrime P))) ≃+*
      IsLocalRing.ResidueField (Localization.AtPrime P) :=
    Ideal.quotEquivOfEq (Localization.AtPrime.map_eq_maximalIdeal (I := P))
  exact Finite.of_equiv (A ⧸ P) (e1.trans e2).toEquiv

private lemma isSeparable_of_finite_residueField {k L : Type*} [Field k] [Field L]
    [Finite k] [Finite L] [Algebra k L] :
    Algebra.IsSeparable k L := by
  haveI : PerfectField k := inferInstance
  haveI : Fintype L := Fintype.ofFinite _
  haveI : Module.Finite k L := Module.Finite.of_finite
  haveI : Algebra.IsAlgebraic k L := Algebra.IsAlgebraic.of_finite k L
  infer_instance

private lemma mem_maximalIdeal_not_sq_of_not_mem_sq {A : Type*} [CommRing A] [IsDomain A]
    (P : Ideal A) [P.IsPrime] [P.IsMaximal] {a : A} (ha : a ∉ P ^ 2) :
    algebraMap A (Localization.AtPrime P) a ∉
      (IsLocalRing.maximalIdeal (Localization.AtPrime P)) ^ 2 := by
  intro hmem
  have h1 : algebraMap A (Localization.AtPrime P) a ∈
      (P.map (algebraMap A (Localization.AtPrime P))) ^ 2 := by
    rwa [Localization.AtPrime.map_eq_maximalIdeal]
  rw [← Ideal.map_pow, IsLocalization.mem_map_algebraMap_iff P.primeCompl (Localization.AtPrime P)] at h1
  obtain ⟨⟨c, b⟩, hcb⟩ := h1
  have hcb' : algebraMap A (Localization.AtPrime P) (b.1 * a) =
      algebraMap A (Localization.AtPrime P) c.1 := by
    rw [map_mul, mul_comm]; exact hcb
  have hmul : a * b.1 ∈ P ^ 2 := by
    have : b.1 * a = c.1 :=
      IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors hcb'
    rw [mul_comm, this]; exact c.2
  have hb_cop : IsCoprime (Ideal.span {b.1}) (P ^ 2) := by
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    have hPM : P ≤ M := fun x hx =>
      hM.isPrime.mem_of_pow_mem 2 (hle (Ideal.mem_sup_right (Ideal.pow_mem_pow hx 2)))
    rw [(‹P.IsMaximal›.eq_of_le hM.ne_top hPM).symm] at hle
    exact b.2 (hle (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))))
  rw [Ideal.isCoprime_iff_sup_eq] at hb_cop
  rcases Submodule.mem_sup.mp (show (1 : A) ∈ Ideal.span {b.1} ⊔ P ^ 2 by rw [hb_cop]; trivial)
    with ⟨u, hu, v, hv, huv⟩
  rcases Ideal.mem_span_singleton'.mp hu with ⟨r, rfl⟩
  exact ha (by
    rw [show a = r * (a * b.1) + a * v by
        calc a = a * (r * b.1 + v) := by rw [huv, mul_one]
          _ = r * (a * b.1) + a * v := by ring]
    exact (P ^ 2).add_mem ((P ^ 2).mul_mem_left r hmul) ((P ^ 2).mul_mem_left a hv))

private lemma exists_powerSeries_hom_of_formallySmooth {Fq κ S₀ : Type*}
    [Field Fq] [CommRing κ] [CommRing S₀] [Algebra Fq[X] S₀]
    [Algebra.FormallySmooth Fq[X] S₀]
    (cκ : Fq →+* κ) (θ_bar : κ) (φ0_ring : S₀ →+* κ)
    (hφ0_X : φ0_ring (algebraMap Fq[X] S₀ Polynomial.X) = θ_bar)
    (hφ0_C : ∀ c : Fq, φ0_ring (algebraMap Fq[X] S₀ (Polynomial.C c)) = cκ c) :
    ∃ loc₀ : S₀ →+* PowerSeries κ,
      (∀ x : S₀, PowerSeries.constantCoeff (loc₀ x) = φ0_ring x) ∧
      loc₀ (algebraMap Fq[X] S₀ Polynomial.X) = PowerSeries.C θ_bar + PowerSeries.X ∧
      (∀ c : Fq, loc₀ (algebraMap Fq[X] S₀ (Polynomial.C c)) = PowerSeries.C (cκ c)) := by
  classical
  let I : ℕ → Ideal (PowerSeries κ) := fun n => Ideal.span {(PowerSeries.X : PowerSeries κ) ^ (n + 1)}
  let Rn : ℕ → Type _ := fun n => PowerSeries κ ⧸ I n
  let mkR : ∀ n, PowerSeries κ →+* Rn n := fun n => Ideal.Quotient.mk (I n)
  let shiftPS : Fq[X] →+* PowerSeries κ :=
    Polynomial.eval₂RingHom (PowerSeries.C.comp cκ) (PowerSeries.C θ_bar + PowerSeries.X)
  letI algR : ∀ n, Algebra Fq[X] (Rn n) := fun n => ((mkR n).comp shiftPS).toAlgebra
  have hI_le : ∀ n, I (n + 1) ≤ I n := fun n => by
    rw [Ideal.span_le]
    intro z hz
    rw [Set.mem_singleton_iff] at hz; subst z
    exact Ideal.mem_span_singleton.mpr ⟨PowerSeries.X, by ring⟩
  let proj : ∀ n, Rn (n + 1) →ₐ[Fq[X]] Rn n := fun n =>
    { toRingHom := Ideal.Quotient.factor (hI_le n)
      commutes' := fun _ => rfl }
  have hproj_surj : ∀ n, Function.Surjective (proj n) := fun n =>
    Ideal.Quotient.factor_surjective (hI_le n)
  have hproj_ker_nil : ∀ n, IsNilpotent (RingHom.ker (proj n : Rn (n + 1) →+* Rn n)) := fun n => by
    refine ⟨2, ?_⟩
    rw [show (RingHom.ker (proj n : Rn (n + 1) →+* Rn n)) ^ 2 =
        RingHom.ker (proj n : Rn (n + 1) →+* Rn n) *
        RingHom.ker (proj n : Rn (n + 1) →+* Rn n) from pow_two _]
    apply le_bot_iff.mp
    rw [Ideal.mul_le]
    intro a ha b hb
    obtain ⟨fa, hfa⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨fb, hfb⟩ := Ideal.Quotient.mk_surjective b
    rw [← hfa] at ha ⊢
    rw [← hfb] at hb ⊢
    have hfa_mem : fa ∈ I n := by
      change Ideal.Quotient.factor (hI_le n) (mkR (n + 1) fa) = 0 at ha
      exact (Ideal.Quotient.eq_zero_iff_mem).mp ha
    have hfb_mem : fb ∈ I n := by
      change Ideal.Quotient.factor (hI_le n) (mkR (n + 1) fb) = 0 at hb
      exact (Ideal.Quotient.eq_zero_iff_mem).mp hb
    rw [Ideal.mem_span_singleton] at hfa_mem hfb_mem
    obtain ⟨qa, rfl⟩ := hfa_mem
    obtain ⟨qb, rfl⟩ := hfb_mem
    rw [Ideal.mem_bot, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    refine ⟨PowerSeries.X ^ n * qa * qb, ?_⟩
    ring
  let coeffR : ∀ n, ℕ → Rn n → κ := fun n k z =>
    PowerSeries.coeff k (Classical.choose (Ideal.Quotient.mk_surjective z))
  have coeffR_mk : ∀ n k (f : PowerSeries κ), k ≤ n →
      coeffR n k (mkR n f) = PowerSeries.coeff k f := by
    intro n k f hk
    let f' := Classical.choose (Ideal.Quotient.mk_surjective (mkR n f))
    have hf' : mkR n f' = mkR n f := Classical.choose_spec (Ideal.Quotient.mk_surjective (mkR n f))
    have hdiff : f' - f ∈ I n := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hf', sub_self]
    rw [Ideal.mem_span_singleton'] at hdiff
    obtain ⟨q, hq⟩ := hdiff
    have hq' : f' = f + PowerSeries.X ^ (n + 1) * q := by
      have : f' - f = PowerSeries.X ^ (n + 1) * q := hq.symm.trans (mul_comm _ _)
      rw [← this]; abel
    change PowerSeries.coeff k f' = PowerSeries.coeff k f
    rw [hq', map_add, PowerSeries.coeff_X_pow_mul']
    have : ¬ (n + 1) ≤ k := by omega
    simp [this]
  have coeffR_proj : ∀ n k (z : Rn (n + 1)), k ≤ n →
      coeffR n k (proj n z) = coeffR (n + 1) k z := by
    intro n k z hk
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective z
    rw [← hf]
    change coeffR n k (mkR n f) = coeffR (n + 1) k (mkR (n + 1) f)
    rw [coeffR_mk n k f hk, coeffR_mk (n + 1) k f (by omega)]
  let φ0 : S₀ →ₐ[Fq[X]] Rn 0 :=
    { toRingHom := (mkR 0).comp (PowerSeries.C.comp φ0_ring)
      commutes' := fun a => by
        change mkR 0 (PowerSeries.C (φ0_ring (algebraMap Fq[X] S₀ a))) = mkR 0 (shiftPS a)
        induction a using Polynomial.induction_on' with
        | add p q hp hq =>
          rw [(algebraMap Fq[X] S₀).map_add, φ0_ring.map_add, PowerSeries.C.map_add,
              (mkR 0).map_add, shiftPS.map_add, (mkR 0).map_add, hp, hq]
        | monomial d c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial,
              (algebraMap Fq[X] S₀).map_mul, φ0_ring.map_mul, PowerSeries.C.map_mul,
              (mkR 0).map_mul, shiftPS.map_mul, (mkR 0).map_mul,
              (algebraMap Fq[X] S₀).map_pow, φ0_ring.map_pow, PowerSeries.C.map_pow,
              (mkR 0).map_pow, shiftPS.map_pow, (mkR 0).map_pow, hφ0_C c, hφ0_X]
          have hC : mkR 0 (PowerSeries.C (cκ c)) = mkR 0 (shiftPS (Polynomial.C c)) := by
            change mkR 0 (PowerSeries.C (cκ c)) =
              mkR 0 (Polynomial.eval₂ (PowerSeries.C.comp cκ) (PowerSeries.C θ_bar + PowerSeries.X) (Polynomial.C c))
            rw [Polynomial.eval₂_C]
            rfl
          have hX : mkR 0 (PowerSeries.C θ_bar) = mkR 0 (shiftPS Polynomial.X) := by
            change mkR 0 (PowerSeries.C θ_bar) =
              mkR 0 (Polynomial.eval₂ (PowerSeries.C.comp cκ) (PowerSeries.C θ_bar + PowerSeries.X) Polynomial.X)
            rw [Polynomial.eval₂_X, map_add]
            have hX0 : mkR 0 PowerSeries.X = 0 := by
              rw [Ideal.Quotient.eq_zero_iff_mem]
              exact Ideal.subset_span (by simp [I])
            rw [hX0, add_zero]
          rw [hC, hX] }
  let φ : ∀ n, S₀ →ₐ[Fq[X]] Rn n :=
    Nat.rec φ0 fun n prev =>
      Algebra.FormallySmooth.liftOfSurjective (R := Fq[X]) (A := S₀) (B := Rn (n + 1)) (C := Rn n)
        (f := prev) (g := proj n) (hproj_surj n) (hproj_ker_nil n)
  have hφ_compat : ∀ n (x : S₀), proj n (φ (n + 1) x) = φ n x := fun n x =>
    Algebra.FormallySmooth.liftOfSurjective_apply (R := Fq[X]) (A := S₀) (B := Rn (n + 1)) (C := Rn n)
      (f := φ n) (g := proj n) (hproj_surj n) (hproj_ker_nil n) x
  have hφ_coeff_compat : ∀ {m n : ℕ} (hmn : m ≤ n) (k : ℕ) (hk : k ≤ m) (x : S₀),
      coeffR n k (φ n x) = coeffR m k (φ m x) := by
    intro m n hmn
    induction hmn with
    | refl => intro _ _ _; rfl
    | @step n hmn ih =>
      intro k hk x
      rw [← coeffR_proj n k (φ (n + 1) x) (le_trans hk hmn), hφ_compat n x, ih k hk x]
  let loc₀ : S₀ →+* PowerSeries κ :=
    { toFun := fun x => PowerSeries.mk (fun n => coeffR n n (φ n x))
      map_one' := by
        ext n
        rw [PowerSeries.coeff_mk, map_one, PowerSeries.coeff_one]
        change coeffR n n (mkR n 1) = _
        rw [coeffR_mk n n 1 le_rfl, PowerSeries.coeff_one]
      map_mul' := fun x y => by
        ext n
        rw [PowerSeries.coeff_mk, map_mul, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun a b => PowerSeries.coeff a (PowerSeries.mk fun k => coeffR k k (φ k x)) *
                        PowerSeries.coeff b (PowerSeries.mk fun k => coeffR k k (φ k y))) n]
        obtain ⟨fx, hfx⟩ := Ideal.Quotient.mk_surjective (φ n x)
        obtain ⟨fy, hfy⟩ := Ideal.Quotient.mk_surjective (φ n y)
        have hmul : mkR n (fx * fy) = φ n x * φ n y := by rw [map_mul, hfx, hfy]
        rw [show coeffR n n (φ n x * φ n y) = PowerSeries.coeff n (fx * fy) by
              rw [← hmul, coeffR_mk n n (fx * fy) le_rfl],
            PowerSeries.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun a b => PowerSeries.coeff a fx * PowerSeries.coeff b fy) n]
        apply Finset.sum_congr rfl
        intro a ha
        have ha_le : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        simp only [PowerSeries.coeff_mk]
        rw [← hφ_coeff_compat ha_le a le_rfl x, ← hφ_coeff_compat (Nat.sub_le n a) (n - a) le_rfl y,
            ← hfx, ← hfy, coeffR_mk n a fx ha_le, coeffR_mk n (n - a) fy (Nat.sub_le n a)]
      map_zero' := by
        ext n
        rw [PowerSeries.coeff_mk, map_zero, map_zero]
        change coeffR n n (mkR n 0) = 0
        rw [coeffR_mk n n 0 le_rfl, map_zero]
      map_add' := fun x y => by
        ext n
        rw [PowerSeries.coeff_mk, map_add, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
        obtain ⟨fx, hfx⟩ := Ideal.Quotient.mk_surjective (φ n x)
        obtain ⟨fy, hfy⟩ := Ideal.Quotient.mk_surjective (φ n y)
        have hadd : mkR n (fx + fy) = φ n x + φ n y := by rw [map_add, hfx, hfy]
        rw [show coeffR n n (φ n x + φ n y) = PowerSeries.coeff n (fx + fy) by
              rw [← hadd, coeffR_mk n n (fx + fy) le_rfl],
            show coeffR n n (φ n x) = PowerSeries.coeff n fx by
              rw [← hfx, coeffR_mk n n fx le_rfl],
            show coeffR n n (φ n y) = PowerSeries.coeff n fy by
              rw [← hfy, coeffR_mk n n fy le_rfl],
            map_add] }
  refine ⟨loc₀, ?_, ?_, ?_⟩
  · intro x
    change PowerSeries.constantCoeff (PowerSeries.mk fun n => coeffR n n (φ n x)) = φ0_ring x
    rw [PowerSeries.constantCoeff_mk]
    change coeffR 0 0 (mkR 0 (PowerSeries.C (φ0_ring x))) = φ0_ring x
    rw [coeffR_mk 0 0 (PowerSeries.C (φ0_ring x)) le_rfl, PowerSeries.coeff_zero_C]
  · ext n
    change PowerSeries.coeff n (PowerSeries.mk fun k => coeffR k k (φ k (algebraMap Fq[X] S₀ Polynomial.X))) = _
    rw [PowerSeries.coeff_mk]
    have hcomm := AlgHom.commutes (φ n) Polynomial.X
    rw [hcomm]
    change coeffR n n (mkR n (shiftPS Polynomial.X)) = _
    rw [coeffR_mk n n (shiftPS Polynomial.X) le_rfl]
    simp [shiftPS]
  · intro c
    ext n
    change PowerSeries.coeff n (PowerSeries.mk fun k => coeffR k k (φ k (algebraMap Fq[X] S₀ (Polynomial.C c)))) = _
    rw [PowerSeries.coeff_mk]
    have hcomm := AlgHom.commutes (φ n) (Polynomial.C c)
    rw [hcomm]
    change coeffR n n (mkR n (shiftPS (Polynomial.C c))) = _
    rw [coeffR_mk n n (shiftPS (Polynomial.C c)) le_rfl]
    simp [shiftPS]

private lemma irreducible_of_mem_maximalIdeal_not_sq {S₀ : Type*}
    [CommRing S₀] [IsDomain S₀] [IsDiscreteValuationRing S₀]
    {a : S₀} (ha_mem : a ∈ IsLocalRing.maximalIdeal S₀)
    (ha_not_sq : a ∉ (IsLocalRing.maximalIdeal S₀) ^ 2) :
    Irreducible a := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible S₀
  have hmaxϖ : IsLocalRing.maximalIdeal S₀ = Ideal.span {ϖ} := hϖ.maximalIdeal_eq
  rw [hmaxϖ, Ideal.mem_span_singleton] at ha_mem
  obtain ⟨u, hu⟩ := ha_mem
  have hu_unit : IsUnit u := by
    by_contra hnu
    have hum : u ∈ IsLocalRing.maximalIdeal S₀ := (IsLocalRing.mem_maximalIdeal u).mpr hnu
    rw [hmaxϖ, Ideal.mem_span_singleton] at hum
    obtain ⟨w, rfl⟩ := hum
    apply ha_not_sq
    rw [hmaxϖ, Ideal.span_singleton_pow, hu, Ideal.mem_span_singleton]
    exact ⟨w, by ring⟩
  rw [hu]
  exact Associated.irreducible ⟨hu_unit.unit, rfl⟩ hϖ

private lemma formallySmooth_atPrime_of_unramified
    {R O_K : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [IsNoetherianRing R]
    [CommRing O_K] [IsDedekindDomain O_K] [Algebra R O_K] [Module.Finite R O_K]
    (hinj : Function.Injective (algebraMap R O_K))
    (p₀ : Ideal R) [p₀.IsPrime] [p₀.IsMaximal] [Finite (R ⧸ p₀)]
    (P : Ideal O_K) [P.IsPrime] [P.IsMaximal]
    (hPπ : P.comap (algebraMap R O_K) = p₀)
    (hmax_eq : (IsLocalRing.maximalIdeal (Localization.AtPrime p₀)).map
      (Localization.localRingHom p₀ P (algebraMap R O_K) hPπ.symm) =
      IsLocalRing.maximalIdeal (Localization.AtPrime P)) :
    Algebra.FormallySmooth R (Localization.AtPrime P) := by
  classical
  let R₀ := Localization.AtPrime p₀
  let S₀ := Localization.AtPrime P
  letI : Algebra R₀ S₀ :=
    (Localization.localRingHom p₀ P (algebraMap R O_K) hPπ.symm).toAlgebra
  haveI : IsScalarTower R R₀ S₀ :=
    IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap R S₀ x =
        Localization.localRingHom p₀ P (algebraMap R O_K) hPπ.symm (algebraMap R R₀ x)
      rw [Localization.localRingHom_to_map]
      exact IsScalarTower.algebraMap_apply R O_K S₀ x
  haveI : IsLocalHom (algebraMap R₀ S₀) :=
    Localization.isLocalHom_localRingHom p₀ P (algebraMap R O_K) hPπ.symm
  haveI : Finite (IsLocalRing.ResidueField R₀) :=
    finite_residueField_atPrime p₀
  haveI : Finite (O_K ⧸ P) :=
    finite_quotient_of_module_finite p₀ P (by rw [← hPπ])
  haveI : Finite (IsLocalRing.ResidueField S₀) :=
    finite_residueField_atPrime P
  haveI : Algebra.IsSeparable (IsLocalRing.ResidueField R₀) (IsLocalRing.ResidueField S₀) :=
    isSeparable_of_finite_residueField
  let M₀ : Submonoid O_K := Algebra.algebraMapSubmonoid O_K p₀.primeCompl
  let P_mid := Localization M₀
  have hM₀_le : M₀ ≤ P.primeCompl := by
    rintro _ ⟨a, ha, rfl⟩ hmem
    apply ha
    have : a ∈ P.comap (algebraMap R O_K) := hmem
    rwa [hPπ] at this
  letI : Algebra P_mid S₀ :=
    (IsLocalization.map S₀ (RingHom.id O_K) (M := M₀) (T := P.primeCompl) hM₀_le).toAlgebra
  haveI : IsScalarTower O_K P_mid S₀ :=
    IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap O_K S₀ x =
        IsLocalization.map S₀ (RingHom.id O_K) hM₀_le (algebraMap O_K P_mid x)
      exact (IsLocalization.map_eq (M := M₀) (T := P.primeCompl) (g := RingHom.id O_K) hM₀_le x).symm
  haveI : IsScalarTower R₀ P_mid S₀ :=
    IsScalarTower.of_algebraMap_eq fun x => by
      have hcomp : (algebraMap P_mid S₀).comp (algebraMap R₀ P_mid) = algebraMap R₀ S₀ := by
        apply IsLocalization.ringHom_ext (M := p₀.primeCompl) (S := R₀) (P := S₀)
        refine RingHom.ext fun a => ?_
        change algebraMap P_mid S₀ (algebraMap R₀ P_mid (algebraMap R R₀ a)) =
          algebraMap R₀ S₀ (algebraMap R R₀ a)
        rw [← IsScalarTower.algebraMap_apply R R₀ P_mid a,
            ← IsScalarTower.algebraMap_apply R R₀ S₀ a,
            IsScalarTower.algebraMap_apply R O_K P_mid a,
            ← IsScalarTower.algebraMap_apply O_K P_mid S₀,
            IsScalarTower.algebraMap_apply R O_K S₀ a]
      exact (RingHom.congr_fun hcomp x).symm
  let M_S : Submonoid P_mid := P.primeCompl.map (algebraMap O_K P_mid)
  haveI : IsLocalization M_S S₀ :=
    IsLocalization.isLocalization_of_submonoid_le P_mid S₀ M₀ P.primeCompl hM₀_le
  haveI : Module.Finite R₀ P_mid := inferInstance
  haveI : IsNoetherianRing R₀ :=
    IsLocalization.isNoetherianRing p₀.primeCompl R₀ inferInstance
  haveI : Algebra.FinitePresentation R₀ P_mid :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  haveI : Module.IsTorsionFree R O_K := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro a x hax
    by_cases ha0 : a = 0
    · exact Or.inl ha0
    · right
      have hmul : algebraMap R O_K a * x = 0 := by
        simpa [Algebra.smul_def] using hax
      exact (mul_eq_zero.mp hmul).resolve_left
        (fun h => ha0 (hinj (h.trans (map_zero _).symm)))
  haveI : Module.Free R O_K := Module.free_of_finite_type_torsion_free'
  haveI : Module.Flat R O_K := inferInstance
  haveI : Module.Flat R₀ S₀ := inferInstance
  haveI : Algebra.FormallySmooth (IsLocalRing.ResidueField R₀)
      (IsLocalRing.ResidueField R₀ ⊗[R₀] S₀) := by
    letI : Algebra (IsLocalRing.ResidueField R₀)
        (S₀ ⧸ (IsLocalRing.maximalIdeal R₀).map (algebraMap R₀ S₀)) :=
      (Ideal.quotientMap ((IsLocalRing.maximalIdeal R₀).map (algebraMap R₀ S₀))
        (algebraMap R₀ S₀) Ideal.le_comap_map).toAlgebra
    let e1 : (IsLocalRing.ResidueField R₀ ⊗[R₀] S₀) ≃ₐ[IsLocalRing.ResidueField R₀]
        (S₀ ⧸ (IsLocalRing.maximalIdeal R₀).map (algebraMap R₀ S₀)) :=
      AlgEquiv.ofRingEquiv
        (f := (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S₀
          (IsLocalRing.maximalIdeal R₀)).symm.toRingEquiv)
        (fun r => by
          obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective r
          rw [← ha]
          change (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S₀
            (IsLocalRing.maximalIdeal R₀)).symm (Ideal.Quotient.mk _ a ⊗ₜ[R₀] 1) =
              Ideal.Quotient.mk _ (algebraMap R₀ S₀ a)
          apply (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S₀
            (IsLocalRing.maximalIdeal R₀)).injective
          rw [AlgEquiv.apply_symm_apply, Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk]
          change Ideal.Quotient.mk _ a ⊗ₜ[R₀] (1 : S₀) = (1 : IsLocalRing.ResidueField R₀) ⊗ₜ[R₀] algebraMap R₀ S₀ a
          symm
          rw [show algebraMap R₀ S₀ a = a • (1 : S₀) by rw [Algebra.smul_def, mul_one],
              ← TensorProduct.smul_tmul]
          congr 1
          change a • (1 : IsLocalRing.ResidueField R₀) = Ideal.Quotient.mk _ a
          rw [Algebra.smul_def, mul_one]
          rfl)
    let e2 : (S₀ ⧸ (IsLocalRing.maximalIdeal R₀).map (algebraMap R₀ S₀)) ≃ₐ[IsLocalRing.ResidueField R₀]
        IsLocalRing.ResidueField S₀ :=
      AlgEquiv.ofRingEquiv (f := Ideal.quotEquivOfEq hmax_eq) (fun r => by
        obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective r
        rw [← ha]; rfl)
    haveI : Algebra.FormallyEtale (IsLocalRing.ResidueField R₀) (IsLocalRing.ResidueField S₀) :=
      Algebra.FormallyEtale.of_isSeparable _ _
    exact Algebra.FormallySmooth.of_equiv (e1.trans e2).symm
  haveI : Algebra.FormallySmooth R₀ S₀ :=
    Algebra.FormallySmooth.of_formallySmooth_residueField_tensor M_S
  haveI : Algebra.FormallySmooth R R₀ :=
    Algebra.FormallySmooth.of_isLocalization p₀.primeCompl
  exact Algebra.FormallySmooth.comp R R₀ (Localization.AtPrime P)

private lemma exists_formal_powerSeries_hom {Fq K : Type*} [Field Fq] [Fintype Fq]
    [Field K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (π : Fq[X]) (hm : π.Monic) (hi : Irreducible π)
    (hPπ : P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π})
    (hunram : algebraMap Fq[X] (integralClosure Fq[X] K) π ∉ P ^ 2) :
    ∃ loc₀ : Localization.AtPrime P →+* PowerSeries (integralClosure Fq[X] K ⧸ P),
      (∀ y : integralClosure Fq[X] K,
        PowerSeries.constantCoeff (loc₀ (algebraMap (integralClosure Fq[X] K) (Localization.AtPrime P) y)) =
          Ideal.Quotient.mk P y) ∧
      loc₀ (algebraMap Fq[X] (Localization.AtPrime P) Polynomial.X) =
        PowerSeries.C (Ideal.Quotient.mk P (algebraMap Fq[X] (integralClosure Fq[X] K) Polynomial.X)) +
          PowerSeries.X ∧
      (∀ c : Fq, loc₀ (algebraMap Fq[X] (Localization.AtPrime P) (Polynomial.C c)) =
        PowerSeries.C (Ideal.Quotient.mk P (algebraMap Fq[X] (integralClosure Fq[X] K) (Polynomial.C c)))) := by
  classical
  let O_K := integralClosure Fq[X] K
  haveI : IsDedekindDomain O_K :=
    IsIntegralClosure.isDedekindDomain Fq[X] (RatFunc Fq) K O_K
  haveI : IsFractionRing O_K K :=
    integralClosure.isFractionRing_of_finite_extension (RatFunc Fq) K
  haveI : Module.Finite Fq[X] O_K :=
    IsIntegralClosure.finite Fq[X] (RatFunc Fq) K O_K
  have hπ_ne : π ≠ 0 := hi.ne_zero
  have hinj_OK : Function.Injective (algebraMap Fq[X] O_K) := by
    intro a b hab
    have hK : algebraMap Fq[X] K a = algebraMap Fq[X] K b := by
      have h1 : algebraMap O_K K (algebraMap Fq[X] O_K a) =
          algebraMap O_K K (algebraMap Fq[X] O_K b) := congr_arg (algebraMap O_K K) hab
      exact (IsScalarTower.algebraMap_apply Fq[X] O_K K a).symm.trans
        (h1.trans (IsScalarTower.algebraMap_apply Fq[X] O_K K b))
    have hRF : algebraMap Fq[X] (RatFunc Fq) a = algebraMap Fq[X] (RatFunc Fq) b := by
      apply (algebraMap (RatFunc Fq) K).injective
      exact (IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K a).symm.trans
        (hK.trans (IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K b))
    exact RatFunc.algebraMap_injective Fq hRF
  have hπ_mem_P : algebraMap Fq[X] O_K π ∈ P := by
    have : π ∈ P.comap (algebraMap Fq[X] O_K) := by
      rw [hPπ]; exact Ideal.subset_span (Set.mem_singleton π)
    exact this
  have hP_ne_bot : P ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot] at hπ_mem_P
    exact hπ_ne (hinj_OK (hπ_mem_P.trans (map_zero _).symm))
  haveI hP_max : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP_ne_bot ‹_›
  let p₀ : Ideal Fq[X] := Ideal.span {π}
  haveI : p₀.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hi
  let R₀ := Localization.AtPrime p₀
  let S₀ := Localization.AtPrime P
  letI : Algebra R₀ S₀ :=
    (Localization.localRingHom p₀ P (algebraMap Fq[X] O_K) hPπ.symm).toAlgebra
  haveI : IsScalarTower Fq[X] R₀ S₀ :=
    IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap Fq[X] S₀ x =
        Localization.localRingHom p₀ P (algebraMap Fq[X] O_K) hPπ.symm
          (algebraMap Fq[X] R₀ x)
      rw [Localization.localRingHom_to_map]
      exact IsScalarTower.algebraMap_apply Fq[X] O_K S₀ x
  haveI : IsLocalHom (algebraMap R₀ S₀) :=
    Localization.isLocalHom_localRingHom p₀ P (algebraMap Fq[X] O_K) hPπ.symm
  -- Show `S₀` is a DVR and `π` generates `maximalIdeal S₀`.
  haveI : IsDiscreteValuationRing S₀ :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain O_K hP_ne_bot S₀
  let πS : S₀ := algebraMap Fq[X] S₀ π
  have hπS_mem : πS ∈ IsLocalRing.maximalIdeal S₀ := by
    have : πS = algebraMap O_K S₀ (algebraMap Fq[X] O_K π) :=
      IsScalarTower.algebraMap_apply Fq[X] O_K S₀ π
    rw [this, ← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ hπ_mem_P
  have hπS_not_sq : πS ∉ (IsLocalRing.maximalIdeal S₀) ^ 2 := by
    rw [show πS = algebraMap O_K S₀ (algebraMap Fq[X] O_K π) from
          IsScalarTower.algebraMap_apply Fq[X] O_K S₀ π]
    exact mem_maximalIdeal_not_sq_of_not_mem_sq P hunram
  have hmax_eq : (IsLocalRing.maximalIdeal R₀).map (algebraMap R₀ S₀) =
      IsLocalRing.maximalIdeal S₀ := by
    apply le_antisymm
    · exact ((IsLocalRing.local_hom_tfae (algebraMap R₀ S₀)).out 1 3 rfl rfl).mp inferInstance
    · have hspan : IsLocalRing.maximalIdeal S₀ = Ideal.span {πS} := by
        obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible S₀
        have hmaxϖ : IsLocalRing.maximalIdeal S₀ = Ideal.span {ϖ} :=
          hϖ.maximalIdeal_eq
        rw [hmaxϖ] at hπS_mem hπS_not_sq ⊢
        rw [Ideal.mem_span_singleton] at hπS_mem
        obtain ⟨u, hu⟩ := hπS_mem
        have hu_unit : IsUnit u := by
          by_contra hnu
          have hum : u ∈ IsLocalRing.maximalIdeal S₀ :=
            (IsLocalRing.mem_maximalIdeal u).mpr hnu
          rw [hmaxϖ, Ideal.mem_span_singleton] at hum
          apply hπS_not_sq
          rw [Ideal.span_singleton_pow, hu]
          obtain ⟨w, rfl⟩ := hum
          exact Ideal.mem_span_singleton.mpr ⟨w, by ring⟩
        rw [hu]
        exact (Ideal.span_singleton_mul_right_unit hu_unit ϖ).symm
      rw [hspan, Ideal.span_le]
      intro z hz
      rw [Set.mem_singleton_iff] at hz; subst z
      change algebraMap Fq[X] S₀ π ∈ _
      rw [IsScalarTower.algebraMap_apply Fq[X] R₀ S₀ π]
      apply Ideal.mem_map_of_mem
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_singleton π))
  -- Residue field of `R₀` is finite, hence perfect, so `κ / ResidueField R₀` is separable.
  haveI : Fintype (Fq[X] ⧸ p₀) := by
    haveI : Module.Finite Fq (Fq[X] ⧸ p₀) := (AdjoinRoot.powerBasis hπ_ne).finite
    haveI : Finite (Fq[X] ⧸ p₀) := Module.finite_of_finite Fq
    exact Fintype.ofFinite _
  haveI : Algebra.FormallySmooth Fq[X] S₀ :=
    formallySmooth_atPrime_of_unramified hinj_OK p₀ P hPπ hmax_eq
  let κ := O_K ⧸ P
  let mkP : O_K →+* κ := Ideal.Quotient.mk P
  let θ_bar : κ := mkP (algebraMap Fq[X] O_K Polynomial.X)
  let cκ : Fq →+* κ := mkP.comp ((algebraMap Fq[X] O_K).comp Polynomial.C)
  have hunit_mkP : ∀ b : P.primeCompl, IsUnit (mkP (b : O_K)) := by
    intro b
    have hfield : IsField κ := (Ideal.Quotient.maximal_ideal_iff_isField_quotient P).mp hP_max
    have hne : mkP b.1 ≠ 0 := fun h0 => b.2 ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
    obtain ⟨inv, hinv⟩ := hfield.mul_inv_cancel hne
    exact ⟨⟨mkP b.1, inv, hinv, (hfield.mul_comm inv (mkP b.1)).trans hinv⟩, rfl⟩
  let φ0_ring : S₀ →+* κ :=
    @IsLocalization.lift O_K _ P.primeCompl S₀ _ _ κ _ _ mkP hunit_mkP
  have hφ0_X : φ0_ring (algebraMap Fq[X] S₀ Polynomial.X) = θ_bar := by
    rw [IsScalarTower.algebraMap_apply Fq[X] O_K S₀ Polynomial.X]
    exact IsLocalization.lift_eq hunit_mkP (algebraMap Fq[X] O_K Polynomial.X)
  have hφ0_C : ∀ c : Fq, φ0_ring (algebraMap Fq[X] S₀ (Polynomial.C c)) = cκ c := fun c => by
    rw [IsScalarTower.algebraMap_apply Fq[X] O_K S₀ (Polynomial.C c)]
    exact IsLocalization.lift_eq hunit_mkP (algebraMap Fq[X] O_K (Polynomial.C c))
  obtain ⟨loc₀, hconst, hX, hC⟩ :=
    exists_powerSeries_hom_of_formallySmooth (Fq := Fq) (κ := O_K ⧸ P) (S₀ := S₀)
      cκ θ_bar φ0_ring hφ0_X hφ0_C
  refine ⟨loc₀, fun y => ?_, hX, hC⟩
  rw [hconst]
  exact IsLocalization.lift_eq hunit_mkP y

private lemma powerSeries_eval_coeff_one {κ : Type*} [Field κ] (p : Polynomial κ) (a : κ) :
    PowerSeries.coeff 1 (p.eval₂ PowerSeries.C (PowerSeries.C a + PowerSeries.X)) =
      p.derivative.eval a := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.derivative_mul,
        Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_X_pow]
    cases n with
    | zero => simp [PowerSeries.coeff_C]
    | succ k =>
      have hpow : ∀ m : ℕ,
          PowerSeries.coeff 0 ((PowerSeries.C a + PowerSeries.X) ^ m) = a ^ m ∧
          PowerSeries.coeff 1 ((PowerSeries.C a + PowerSeries.X) ^ m) = m * a ^ (m - 1) := by
        intro m
        induction m with
        | zero => simp [PowerSeries.coeff_one]
        | succ m ih =>
          rw [pow_succ]
          constructor
          · rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_add,
                PowerSeries.constantCoeff_C,
                PowerSeries.constantCoeff_X, add_zero, ← PowerSeries.coeff_zero_eq_constantCoeff,
                ih.1, pow_succ]
          · rw [mul_add, map_add, PowerSeries.coeff_succ_mul_X, ih.1,
                PowerSeries.coeff_mul_C, ih.2]
            cases m with
            | zero => simp
            | succ m' =>
              push_cast
              ring
      rw [PowerSeries.coeff_C_mul, (hpow (k + 1)).2]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, Nat.add_sub_cancel, Polynomial.eval_natCast]

private lemma nonempty_localExpansion_of_fintype [Fintype Fq]
    {K : Type*} [Field K] [Algebra (RatFunc Fq) K]
    [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (π : Fq[X]) (hm : π.Monic) (hi : Irreducible π)
    (hPπ : P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π})
    (hunram : algebraMap Fq[X] (integralClosure Fq[X] K) π ∉ P ^ 2)
    (B : ℕ) (J : ThetaShiftJets (Fq := Fq) K B) :
    Nonempty (LocalExpansion (Fq := Fq) p P B J) := by
  classical
  let O_K := integralClosure Fq[X] K
  haveI : IsDedekindDomain O_K :=
    IsIntegralClosure.isDedekindDomain Fq[X] (RatFunc Fq) K O_K
  haveI : IsFractionRing O_K K :=
    integralClosure.isFractionRing_of_finite_extension (RatFunc Fq) K
  haveI : Module.Finite Fq[X] O_K :=
    IsIntegralClosure.finite Fq[X] (RatFunc Fq) K O_K
  have hπ_ne : π ≠ 0 := hi.ne_zero
  have hinj_OK : Function.Injective (algebraMap Fq[X] O_K) := by
    intro a b hab
    have hK : algebraMap Fq[X] K a = algebraMap Fq[X] K b := by
      have h1 : algebraMap O_K K (algebraMap Fq[X] O_K a) =
          algebraMap O_K K (algebraMap Fq[X] O_K b) := congr_arg (algebraMap O_K K) hab
      exact (IsScalarTower.algebraMap_apply Fq[X] O_K K a).symm.trans
        (h1.trans (IsScalarTower.algebraMap_apply Fq[X] O_K K b))
    have hRF : algebraMap Fq[X] (RatFunc Fq) a = algebraMap Fq[X] (RatFunc Fq) b := by
      apply (algebraMap (RatFunc Fq) K).injective
      exact (IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K a).symm.trans
        (hK.trans (IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K b))
    exact RatFunc.algebraMap_injective Fq hRF
  have hπ_mem_P : algebraMap Fq[X] O_K π ∈ P := by
    have : π ∈ P.comap (algebraMap Fq[X] O_K) := by
      rw [hPπ]; exact Ideal.subset_span (Set.mem_singleton π)
    exact this
  have hP_ne_bot : P ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot] at hπ_mem_P
    exact hπ_ne (hinj_OK (hπ_mem_P.trans (map_zero _).symm))
  haveI : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP_ne_bot ‹_›
  let κ := O_K ⧸ P
  letI : Field κ := Ideal.Quotient.field P
  let mkP : O_K →+* κ := Ideal.Quotient.mk P
  let cκ : Fq →+* κ := mkP.comp ((algebraMap Fq[X] O_K).comp Polynomial.C)
  let θ_bar : κ := mkP (algebraMap Fq[X] O_K Polynomial.X)
  -- `CharP κ p` from `Fq ↪ K` and `Fq → κ`.
  haveI : CharP Fq p :=
    (RingHom.charP_iff_charP (f := (algebraMap (RatFunc Fq) K).comp RatFunc.C) p).mpr inferInstance
  haveI : CharP κ p :=
    (RingHom.charP_iff_charP (f := cκ) p).mp inferInstance
  -- `Fintype κ` since `κ` is finite over `Fq[X] ⧸ (π)`, which is finite over `Fq`.
  haveI : Fintype κ := by
    let p₀ : Ideal Fq[X] := Ideal.span {π}
    haveI : p₀.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hi
    haveI : Module.Finite Fq (Fq[X] ⧸ p₀) := (AdjoinRoot.powerBasis hπ_ne).finite
    haveI : Finite (Fq[X] ⧸ p₀) := Module.finite_of_finite Fq
    haveI : Fintype (Fq[X] ⧸ p₀) := Fintype.ofFinite _
    letI : Algebra (Fq[X] ⧸ p₀) κ :=
      (Ideal.quotientMap P (algebraMap Fq[X] O_K) (by
        intro a ha
        change a ∈ P.comap (algebraMap Fq[X] O_K)
        rwa [hPπ])).toAlgebra
    haveI : Module.Finite (Fq[X] ⧸ p₀) κ := by
      haveI : Module.Finite Fq[X] κ := Module.Finite.of_surjective
        (Ideal.Quotient.mkₐ Fq[X] P).toLinearMap Ideal.Quotient.mk_surjective
      obtain ⟨s, hs⟩ := ‹Module.Finite Fq[X] κ›.fg_top
      refine ⟨s, eq_top_iff.mpr fun x _ => ?_⟩
      have hx : x ∈ Submodule.span Fq[X] (s : Set κ) := by rw [hs]; trivial
      refine Submodule.span_induction (p := fun y _ => y ∈ Submodule.span (Fq[X] ⧸ p₀) (s : Set κ))
        (fun y hy => Submodule.subset_span hy)
        (zero_mem _)
        (fun _ _ _ _ ha hb => add_mem ha hb)
        (fun r y _ hy => by
          have : r • y = (Ideal.Quotient.mk p₀ r) • y := by
            rw [Algebra.smul_def, Algebra.smul_def]
            congr 1
          rw [this]
          exact Submodule.smul_mem _ _ hy) hx
    haveI : Finite κ := Module.finite_of_finite (Fq[X] ⧸ p₀)
    exact Fintype.ofFinite _
  -- Obtain the formal power series embedding `loc₀: S₀ →+* PowerSeries κ`.
  let S₀ := Localization.AtPrime P
  haveI : IsLocalization P.primeCompl S₀ := inferInstance
  have hunit_alg : ∀ b : P.primeCompl, IsUnit (algebraMap O_K K (b : O_K)) := by
    intro b
    rw [isUnit_iff_ne_zero]
    intro h0
    have hzero : (b : O_K) = 0 := IsFractionRing.injective O_K K (by simpa using h0)
    exact b.2 (by rw [hzero]; exact P.zero_mem)
  letI : Algebra S₀ K :=
    (IsLocalization.lift (M := P.primeCompl) (S := S₀) (g := algebraMap O_K K) hunit_alg).toAlgebra
  haveI : IsScalarTower O_K S₀ K := IsScalarTower.of_algebraMap_eq' (by
    rw [← IsLocalization.lift_comp (M := P.primeCompl) (S := S₀) hunit_alg]
    rfl)
  haveI : IsScalarTower Fq[X] O_K K := by infer_instance
  haveI : IsScalarTower Fq[X] O_K S₀ := by infer_instance
  haveI : IsScalarTower Fq[X] S₀ K := IsScalarTower.of_algebraMap_eq (by
    intro x
    rw [IsScalarTower.algebraMap_apply Fq[X] O_K S₀ x]
    rw [← IsScalarTower.algebraMap_apply O_K S₀ K (algebraMap Fq[X] O_K x)]
    rw [IsScalarTower.algebraMap_apply Fq[X] O_K K x])
  have mk'_mul_cancel : ∀ (a b : O_K) (hb : b ∈ P.primeCompl),
      IsLocalization.mk' S₀ (b * a) (⟨b, hb⟩ : P.primeCompl) = algebraMap O_K S₀ a := by
    intro a b hb
    simpa using IsLocalization.mk'_mul_cancel_left (S := S₀) (M := P.primeCompl) a
      (⟨b, hb⟩ : P.primeCompl)
  haveI : IsDiscreteValuationRing S₀ :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain O_K hP_ne_bot S₀
  obtain ⟨loc₀, hloc₀_const, hloc₀_X, hloc₀_C⟩ :=
    exists_formal_powerSeries_hom P π hm hi hPπ hunram
  -- Check `loc₀ (π) = X * unit`.
  let πS : S₀ := algebraMap Fq[X] S₀ π
  have hloc₀_π_eq : loc₀ πS = (π.map cκ).eval₂ PowerSeries.C (PowerSeries.C θ_bar + PowerSeries.X) := by
    have hstep : ∀ q : Fq[X],
        loc₀ (algebraMap Fq[X] S₀ q) =
          (q.map cκ).eval₂ PowerSeries.C (PowerSeries.C θ_bar + PowerSeries.X) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [(algebraMap Fq[X] S₀).map_add, loc₀.map_add, Polynomial.map_add,
            Polynomial.eval₂_add, hp, hq]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, (algebraMap Fq[X] S₀).map_mul, loc₀.map_mul,
            (algebraMap Fq[X] S₀).map_pow, loc₀.map_pow,
            Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
            Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X,
            hloc₀_C c, hloc₀_X]
        rfl
    exact hstep π
  have hloc₀_π_const : PowerSeries.constantCoeff (loc₀ πS) = 0 := by
    rw [show πS = algebraMap O_K S₀ (algebraMap Fq[X] O_K π) from
          IsScalarTower.algebraMap_apply Fq[X] O_K S₀ π,
        hloc₀_const]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr hπ_mem_P
  have hloc₀_π_coeff1 : PowerSeries.coeff 1 (loc₀ πS) ≠ 0 := by
    rw [hloc₀_π_eq, powerSeries_eval_coeff_one]
    have hsep : π.Separable := PerfectField.separable_of_irreducible hi
    have hcop : IsCoprime π π.derivative := hsep
    have hπ_zero : (π.map cκ).eval θ_bar = 0 := by
      have hconst_eval : ∀ q : Polynomial κ,
          PowerSeries.constantCoeff (q.eval₂ PowerSeries.C (PowerSeries.C θ_bar + PowerSeries.X)) =
            q.eval θ_bar := by
        intro q
        induction q using Polynomial.induction_on' with
        | add p q hp hq =>
          rw [Polynomial.eval₂_add, (PowerSeries.constantCoeff (R := κ)).map_add,
              Polynomial.eval_add, hp, hq]
        | monomial n c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
              Polynomial.eval₂_C, Polynomial.eval₂_X,
              (PowerSeries.constantCoeff (R := κ)).map_mul,
              (PowerSeries.constantCoeff (R := κ)).map_pow,
              (PowerSeries.constantCoeff (R := κ)).map_add,
              PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_C,
              PowerSeries.constantCoeff_X, add_zero, Polynomial.eval_mul, Polynomial.eval_pow,
              Polynomial.eval_C, Polynomial.eval_X]
      rw [← hconst_eval (π.map cκ), ← hloc₀_π_eq, hloc₀_π_const]
    rcases hcop with ⟨u, v, huv⟩
    intro h0
    have h1 : (1 : κ) = 0 := by
      have := congr_arg (fun f : Fq[X] => (f.map cκ).eval θ_bar) huv
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_one,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_one] at this
      have hderiv : ((π.derivative).map cκ).eval θ_bar = ((π.map cκ).derivative).eval θ_bar := by
        rw [Polynomial.derivative_map]
      rw [hπ_zero, hderiv, h0, mul_zero, mul_zero, add_zero] at this
      exact this.symm
    exact one_ne_zero h1
  let uπ_ps : PowerSeries κ := PowerSeries.mk fun n => PowerSeries.coeff (n + 1) (loc₀ πS)
  have hloc₀_π_fac : loc₀ πS = PowerSeries.X * uπ_ps := by
    have := PowerSeries.eq_X_mul_shift_add_const (loc₀ πS)
    rw [hloc₀_π_const, map_zero, add_zero] at this
    exact this
  have huπ_unit : IsUnit uπ_ps := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have : PowerSeries.constantCoeff uπ_ps = PowerSeries.coeff 1 (loc₀ πS) := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff.symm, PowerSeries.coeff_mk]
    rw [this]
    exact isUnit_iff_ne_zero.mpr hloc₀_π_coeff1
  -- Show `πS` generates `maximalIdeal S₀`.
  have hπS_mem : πS ∈ IsLocalRing.maximalIdeal S₀ := by
    rw [show πS = algebraMap O_K S₀ (algebraMap Fq[X] O_K π) from
          IsScalarTower.algebraMap_apply Fq[X] O_K S₀ π,
        ← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ hπ_mem_P
  have hπS_not_sq : πS ∉ (IsLocalRing.maximalIdeal S₀) ^ 2 := by
    rw [show πS = algebraMap O_K S₀ (algebraMap Fq[X] O_K π) from
          IsScalarTower.algebraMap_apply Fq[X] O_K S₀ π]
    exact mem_maximalIdeal_not_sq_of_not_mem_sq P hunram
  have hπS_irred : @Irreducible S₀ ((inferInstance : CommRing S₀).toCommSemiring.toMonoid) πS := by
    refine irreducible_of_mem_maximalIdeal_not_sq (S₀ := S₀) (a := πS) ?_ ?_
    · exact hπS_mem
    · exact hπS_not_sq
  -- Every nonzero `x ∈ S₀` has `loc₀ x = X^m * unit` in `PowerSeries κ`.
  have hloc₀_unit_of_unit : ∀ u : S₀, IsUnit u → IsUnit (loc₀ u) := fun u hu => hu.map loc₀
  have hloc₀_decomp : ∀ x : S₀, x ≠ 0 →
      ∃ (m : ℕ) (u : (PowerSeries κ)ˣ), loc₀ x = PowerSeries.X ^ m * (u : PowerSeries κ) := by
    intro x hx
    obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hπS_irred
    refine ⟨m, huπ_unit.unit ^ m * (hloc₀_unit_of_unit u u.isUnit).unit, ?_⟩
    rw [map_mul, map_pow, hloc₀_π_fac, mul_pow]
    push_cast
    rw [huπ_unit.unit_spec, (hloc₀_unit_of_unit u u.isUnit).unit_spec]
    ring
  -- Extend `loc₀` to `loc: K →+* LaurentSeries κ`.
  let toL : PowerSeries κ →+* LaurentSeries κ := algebraMap (PowerSeries κ) (LaurentSeries κ)
  have coeff_toL_of_neg : ∀ (f : PowerSeries κ) (n : ℤ), n < 0 → (toL f).coeff n = 0 := by
    intro f n hn
    change ((f : LaurentSeries κ).coeff n) = 0
    rw [PowerSeries.coeff_coe, if_pos hn]
  have coeff_toL_zero : ∀ f : PowerSeries κ,
      (toL f).coeff 0 = PowerSeries.constantCoeff f := by
    intro f
    change ((f : LaurentSeries κ).coeff (0 : ℤ)) = _
    rw [show (0 : ℤ) = (0 : ℕ) from rfl, LaurentSeries.coeff_coe_powerSeries,
        PowerSeries.coeff_zero_eq_constantCoeff]
  let loc₀_L : S₀ →+* LaurentSeries κ := toL.comp loc₀
  have hloc₀_L_unit : ∀ s : nonZeroDivisors S₀, IsUnit (loc₀_L s.1) := by
    intro s
    have hne : s.1 ≠ 0 := nonZeroDivisors.ne_zero s.2
    obtain ⟨m, u, hmu⟩ := hloc₀_decomp s.1 hne
    change IsUnit (toL (loc₀ s.1))
    rw [hmu, map_mul, map_pow]
    have hX : IsUnit (toL PowerSeries.X) := by
      have hsingle : toL PowerSeries.X = HahnSeries.single (1 : ℤ) (1 : κ) := by
        simp [toL]
      rw [hsingle]
      refine ⟨⟨HahnSeries.single (1 : ℤ) (1 : κ), HahnSeries.single (-1 : ℤ) (1 : κ), ?_, ?_⟩, rfl⟩
      · rw [HahnSeries.single_mul_single]; simp
      · rw [HahnSeries.single_mul_single]; simp
    exact (hX.pow m).mul (u.isUnit.map toL)
  haveI : IsFractionRing S₀ K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.primeCompl S₀ K
  let loc : K →+* LaurentSeries κ :=
    IsLocalization.lift (M := nonZeroDivisors S₀) (S := K) (g := loc₀_L) hloc₀_L_unit
  -- Verify `loc_theta`, `loc_fq`, `loc_integralAt_iff`, `loc_inPrime_iff`, `loc_taylor`.
  have hloc_theta : loc (algebraMap (RatFunc Fq) K RatFunc.X) =
      HahnSeries.single (0 : ℤ) θ_bar + HahnSeries.single (1 : ℤ) 1 := by
    rw [← RatFunc.algebraMap_X, ← IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K Polynomial.X,
        IsScalarTower.algebraMap_apply Fq[X] S₀ K Polynomial.X]
    rw [IsLocalization.lift_eq]
    change toL (loc₀ (algebraMap Fq[X] S₀ Polynomial.X)) = _
    rw [hloc₀_X]
    change toL (PowerSeries.C θ_bar + PowerSeries.X) = _
    rw [RingHom.map_add]
    have hC : toL (PowerSeries.C θ_bar) = HahnSeries.single (0 : ℤ) θ_bar := by
      change HahnSeries.ofPowerSeries ℤ κ (PowerSeries.C θ_bar) = _
      rw [HahnSeries.ofPowerSeries_C]
      rfl
    have hX : toL PowerSeries.X = HahnSeries.single (1 : ℤ) (1 : κ) := by
      change HahnSeries.ofPowerSeries ℤ κ PowerSeries.X = _
      rw [HahnSeries.ofPowerSeries_X]
    rw [hC, hX]
  have hloc_fq : ∀ c : Fq, ∃ c' : κ,
      loc (algebraMap (RatFunc Fq) K (RatFunc.C c)) = HahnSeries.single (0 : ℤ) c' := by
    intro c
    refine ⟨cκ c, ?_⟩
    rw [← RatFunc.algebraMap_C, ← IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K (Polynomial.C c),
        IsScalarTower.algebraMap_apply Fq[X] S₀ K (Polynomial.C c), IsLocalization.lift_eq]
    change toL (loc₀ (algebraMap Fq[X] S₀ (Polynomial.C c))) = _
    rw [hloc₀_C c]
    have hC : toL (PowerSeries.C (mkP (algebraMap Fq[X] O_K (Polynomial.C c)))) =
        HahnSeries.single (0 : ℤ) (cκ c) := by
      change HahnSeries.ofPowerSeries ℤ κ (PowerSeries.C (mkP (algebraMap Fq[X] O_K (Polynomial.C c)))) = _
      rw [HahnSeries.ofPowerSeries_C]
      rfl
    rw [hC]
  have hloc_neg_zero_of_S0 : ∀ x : S₀, ∀ n : ℤ, n < 0 → (loc (algebraMap S₀ K x)).coeff n = 0 := by
    intro x n hn
    rw [IsLocalization.lift_eq]
    exact coeff_toL_of_neg (loc₀ x) n hn
  have hloc_coeff0_of_S0 : ∀ x : S₀,
      (loc (algebraMap S₀ K x)).coeff 0 = PowerSeries.constantCoeff (loc₀ x) := by
    intro x
    rw [IsLocalization.lift_eq]
    exact coeff_toL_zero (loc₀ x)
  have hmem_S0_iff_integralAt : ∀ y : K,
      IntegralAt P y ↔ ∃ x : S₀, algebraMap S₀ K x = y := by
    intro y
    constructor
    · rintro ⟨a, b, hbP, hbx⟩
      refine ⟨IsLocalization.mk' S₀ a (⟨b, hbP⟩ : P.primeCompl), ?_⟩
      have hb0 : (b : K) ≠ 0 := by
        intro h0
        exact hbP ((IsFractionRing.injective O_K K (by simpa using h0)) ▸ P.zero_mem)
      apply mul_left_cancel₀ hb0
      calc (b : K) * algebraMap S₀ K (IsLocalization.mk' S₀ a (⟨b, hbP⟩ : P.primeCompl))
          = algebraMap S₀ K (algebraMap O_K S₀ b * IsLocalization.mk' S₀ a (⟨b, hbP⟩ : P.primeCompl)) := by
              rw [map_mul, ← IsScalarTower.algebraMap_apply O_K S₀ K]
              rfl
        _ = algebraMap S₀ K (algebraMap O_K S₀ a) := by
              rw [IsLocalization.mul_mk'_eq_mk'_of_mul]
              exact congrArg (algebraMap S₀ K) (mk'_mul_cancel a b hbP)
        _ = (a : K) := (IsScalarTower.algebraMap_apply O_K S₀ K a).symm
        _ = (b : K) * y := hbx.symm
    · rintro ⟨x, rfl⟩
      obtain ⟨a, ⟨b, hbP⟩, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl x
      refine ⟨a, b, hbP, ?_⟩
      calc (b : K) * algebraMap S₀ K (IsLocalization.mk' S₀ a (⟨b, hbP⟩ : P.primeCompl))
          = algebraMap S₀ K (algebraMap O_K S₀ b * IsLocalization.mk' S₀ a (⟨b, hbP⟩ : P.primeCompl)) := by
              rw [map_mul, ← IsScalarTower.algebraMap_apply O_K S₀ K]
              rfl
        _ = algebraMap S₀ K (algebraMap O_K S₀ a) := by
              rw [IsLocalization.mul_mk'_eq_mk'_of_mul]
              exact congrArg (algebraMap S₀ K) (mk'_mul_cancel a b hbP)
        _ = (a : K) := (IsScalarTower.algebraMap_apply O_K S₀ K a).symm
  have hloc_integralAt_iff : ∀ y : K,
      IntegralAt P y ↔ ∀ n : ℤ, n < 0 → (loc y).coeff n = 0 := by
    intro y
    rw [hmem_S0_iff_integralAt]
    constructor
    · rintro ⟨x, rfl⟩ n hn
      exact hloc_neg_zero_of_S0 x n hn
    · intro hneg
      by_contra hnot
      -- `y ≠ 0`, and since `S₀` is a DVR, `y⁻¹ ∈ maximalIdeal S₀`.
      have hy0 : y ≠ 0 := fun h0 => hnot ⟨0, by simp [h0]⟩
      obtain ⟨a, ⟨b, hb0⟩, hy_eq⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors S₀) y
      have ha0 : a ≠ 0 := by
        intro ha
        apply hy0
        rw [← hy_eq, ha, IsLocalization.mk'_zero]
      obtain ⟨ma, ua, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hπS_irred
      obtain ⟨mb, ub, hmb⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
        (nonZeroDivisors.ne_zero hb0) hπS_irred
      have hlt : ma < mb := by
        by_contra hge
        push_neg at hge
        apply hnot
        refine ⟨(ua.1 * ((ub⁻¹ : S₀ˣ) : S₀) : S₀) * πS ^ (ma - mb), ?_⟩
        have hbK : algebraMap S₀ K b ≠ 0 :=
          fun h0 => nonZeroDivisors.ne_zero hb0 (IsFractionRing.injective S₀ K (by simpa using h0))
        rw [← hy_eq, eq_comm]
        apply IsLocalization.mk'_eq_iff_eq_mul.mpr
        rw [← map_mul]
        refine congrArg (algebraMap S₀ K) ?_
        change (ua.1 : S₀) * πS ^ ma =
          ((ua.1 : S₀) * ((ub⁻¹ : S₀ˣ) : S₀) * πS ^ (ma - mb)) * b
        rw [hmb]
        have hpow : πS ^ (ma - mb) * πS ^ mb = πS ^ ma := by
          rw [← pow_add, Nat.sub_add_cancel hge]
        have hunit : ((ub⁻¹ : S₀ˣ) : S₀) * ub.1 = 1 := by simp
        rw [show ((ua.1 : S₀) * ((ub⁻¹ : S₀ˣ) : S₀) * πS ^ (ma - mb)) * (ub.1 * πS ^ mb) =
            (ua.1 : S₀) * πS ^ ma * (((ub⁻¹ : S₀ˣ) : S₀) * ub.1) by
              rw [← hpow]; ring]
        rw [hunit, mul_one]
      -- Now `loc y = single (ma - mb) 1 * (unit in PowerSeries κ)`, so coeff `(ma - mb)` ≠ 0.
      let d : ℕ := mb - ma
      have hd_pos : 0 < d := by omega
      have hcoeff := hneg (-(d : ℤ)) (by omega)
      have hmul : (loc y) * (loc (algebraMap S₀ K (πS ^ d))) =
          loc (algebraMap S₀ K (ua.1 * ((ub⁻¹ : S₀ˣ) : S₀))) := by
        rw [← map_mul, ← hy_eq]
        have hb_ne : algebraMap S₀ K b ≠ 0 :=
          fun h0 => nonZeroDivisors.ne_zero hb0 (IsFractionRing.injective S₀ K (by simpa using h0))
        congr 1
        apply mul_left_cancel₀ hb_ne
        calc algebraMap S₀ K b * (IsLocalization.mk' K (ua.1 * πS ^ ma) ⟨b, hb0⟩ * algebraMap S₀ K (πS ^ d))
            = algebraMap S₀ K (ua.1 * πS ^ ma) * algebraMap S₀ K (πS ^ d) := by
                rw [← mul_assoc]
                have hspec : algebraMap S₀ K b * IsLocalization.mk' K (ua.1 * πS ^ ma) ⟨b, hb0⟩ =
                    algebraMap S₀ K (ua.1 * πS ^ ma) := by
                  simpa using IsLocalization.mk'_spec' K (ua.1 * πS ^ ma) ⟨b, hb0⟩
                rw [hspec]
          _ = algebraMap S₀ K (ua.1 * πS ^ mb) := by
                rw [← map_mul]; congr 1
                rw [mul_assoc, ← pow_add, show ma + d = mb by omega]
          _ = algebraMap S₀ K b * algebraMap S₀ K (ua.1 * ((ub⁻¹ : S₀ˣ) : S₀)) := by
                rw [← map_mul, hmb]
                congr 1
                have hunit : ub.1 * ((ub⁻¹ : S₀ˣ) : S₀) = 1 := by simp
                rw [show (ub.1 * πS ^ mb) * ((ua.1 : S₀) * ((ub⁻¹ : S₀ˣ) : S₀)) =
                    (ua.1 : S₀) * πS ^ mb * (ub.1 * ((ub⁻¹ : S₀ˣ) : S₀)) by ring]
                rw [hunit, mul_one]
      have hunit_rhs : IsUnit (PowerSeries.constantCoeff (loc₀ (ua.1 * ((ub⁻¹ : S₀ˣ) : S₀)))) :=
        (PowerSeries.isUnit_iff_constantCoeff).mp ((ua.isUnit.mul (ub⁻¹ : S₀ˣ).isUnit).map loc₀)
      have hconst_rhs : (loc (algebraMap S₀ K (ua.1 * ((ub⁻¹ : S₀ˣ) : S₀)))).coeff 0 ≠ 0 := by
        rw [hloc_coeff0_of_S0]
        exact IsUnit.ne_zero hunit_rhs
      apply hconst_rhs
      rw [← hmul]
      have hπd : loc (algebraMap S₀ K (πS ^ d)) =
          HahnSeries.single (d : ℤ) 1 * toL (uπ_ps ^ d) := by
        rw [IsLocalization.lift_eq]
        change toL (loc₀ (πS ^ d)) = _
        rw [map_pow, hloc₀_π_fac, mul_pow, map_mul, map_pow]
        congr 1
        simp [toL, HahnSeries.single_pow]
      rw [hπd, ← mul_assoc, HahnSeries.coeff_mul]
      -- Since `loc y * single d 1` has coeff `0` equal to `(loc y).coeff (-d) = 0`,
      -- and `uπ_ps ^ d` has all negative coeffs `0`, the product has coeff `0` equal to `0`!
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_antidiagonal] at hx
      have hx2_nonneg : 0 ≤ x.2 := by
        by_contra hlt2
        push_neg at hlt2
        have hmem := hx.2.1
        rw [HahnSeries.mem_support] at hmem
        exact hmem (coeff_toL_of_neg (uπ_ps ^ d) x.2 hlt2)
      have hx1_nonpos : x.1 ≤ 0 := by omega
      have hcoeff_y : (loc y * HahnSeries.single (d : ℤ) (1 : κ)).coeff x.1 = 0 := by
        rw [HahnSeries.coeff_mul_single]
        simp only [mul_one]
        exact hneg (x.1 - (d : ℤ)) (by omega)
      rw [hcoeff_y, zero_mul]
  have hloc_inPrime_iff : ∀ y : K,
      InPrime P y ↔ (∀ n : ℤ, n < 0 → (loc y).coeff n = 0) ∧ (loc y).coeff 0 = 0 := by
    intro y
    constructor
    · rintro ⟨a, b, haP, hbP, hbx⟩
      have hint : IntegralAt P y := ⟨a, b, hbP, hbx⟩
      refine ⟨(hloc_integralAt_iff y).mp hint, ?_⟩
      obtain ⟨x, hx⟩ := (hmem_S0_iff_integralAt y).mp hint
      have hx_eq : x = IsLocalization.mk' S₀ a (⟨b, hbP⟩ : P.primeCompl) := by
        apply IsFractionRing.injective S₀ K
        have hb0 : (b : K) ≠ 0 :=
          fun h0 => hbP ((IsFractionRing.injective O_K K (by simpa using h0)) ▸ P.zero_mem)
        apply mul_left_cancel₀ hb0
        calc (b : K) * algebraMap S₀ K x
            = (b : K) * y := by rw [hx]
          _ = (a : K) := hbx
          _ = algebraMap S₀ K (algebraMap O_K S₀ a) :=
                IsScalarTower.algebraMap_apply O_K S₀ K a
          _ = algebraMap S₀ K (algebraMap O_K S₀ b *
                IsLocalization.mk' S₀ a (⟨b, hbP⟩ : P.primeCompl)) := by
                rw [IsLocalization.mk'_spec' S₀ a (⟨b, hbP⟩ : P.primeCompl)]
          _ = (b : K) * algebraMap S₀ K (IsLocalization.mk' S₀ a (⟨b, hbP⟩ : P.primeCompl)) := by
                rw [map_mul, ← IsScalarTower.algebraMap_apply O_K S₀ K b]
                rfl
      have hx_mem : x ∈ IsLocalRing.maximalIdeal S₀ := by
        rw [hx_eq, ← Localization.AtPrime.map_eq_maximalIdeal]
        exact IsLocalization.mem_map_algebraMap_iff P.primeCompl S₀ |>.mpr
          ⟨⟨⟨a, haP⟩, ⟨b, hbP⟩⟩, by
            simpa using (IsLocalization.mk'_spec S₀ a (⟨b, hbP⟩ : P.primeCompl))⟩
      rw [← hx, hloc_coeff0_of_S0]
      rw [← Localization.AtPrime.map_eq_maximalIdeal,
          IsLocalization.mem_map_algebraMap_iff P.primeCompl S₀] at hx_mem
      obtain ⟨⟨⟨c, hcP⟩, ⟨d, hdP⟩⟩, hcd⟩ := hx_mem
      have hcd' : algebraMap O_K S₀ d * x = algebraMap O_K S₀ c := by
        rw [mul_comm]; exact hcd
      have hmul : loc₀ (algebraMap O_K S₀ d) * loc₀ x = loc₀ (algebraMap O_K S₀ c) := by
        rw [← map_mul]; exact congr_arg loc₀ hcd' 
      have hconst := congr_arg PowerSeries.constantCoeff hmul
      rw [map_mul, hloc₀_const d, hloc₀_const c, (Ideal.Quotient.eq_zero_iff_mem).mpr hcP] at hconst
      have hd_ne : mkP d ≠ 0 := fun h0 => hdP ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
      exact (mul_eq_zero.mp hconst).resolve_left hd_ne
    · rintro ⟨hneg, h0⟩
      have hint : IntegralAt P y := (hloc_integralAt_iff y).mpr hneg
      obtain ⟨x, rfl⟩ := (hmem_S0_iff_integralAt y).mp hint
      rw [hloc_coeff0_of_S0] at h0
      obtain ⟨a, ⟨b, hbP⟩, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl x
      have hmul : loc₀ (algebraMap O_K S₀ b) * loc₀ (IsLocalization.mk' S₀ a (⟨b, hbP⟩ : P.primeCompl)) =
          loc₀ (algebraMap O_K S₀ a) := by
        rw [← map_mul, IsLocalization.mul_mk'_eq_mk'_of_mul]
        exact congrArg loc₀ (mk'_mul_cancel a b hbP)
      have hconst := congr_arg PowerSeries.constantCoeff hmul
      rw [map_mul, h0, mul_zero, hloc₀_const a] at hconst
      have haP : a ∈ P := (Ideal.Quotient.eq_zero_iff_mem).mp hconst.symm
      refine ⟨a, b, haP, hbP, ?_⟩
      calc (b : K) * algebraMap S₀ K (IsLocalization.mk' S₀ a (⟨b, hbP⟩ : P.primeCompl))
          = algebraMap S₀ K (algebraMap O_K S₀ b * IsLocalization.mk' S₀ a (⟨b, hbP⟩ : P.primeCompl)) := by
              rw [map_mul, ← IsScalarTower.algebraMap_apply O_K S₀ K]
              rfl
        _ = algebraMap S₀ K (algebraMap O_K S₀ a) := by
              rw [IsLocalization.mul_mk'_eq_mk'_of_mul]
              exact congrArg (algebraMap S₀ K) (mk'_mul_cancel a b hbP)
        _ = (a : K) := (IsScalarTower.algebraMap_apply O_K S₀ K a).symm
  have hjet_hasse : ∀ (y : K) (j : ℕ), j ≤ B →
      loc (J.jet y j) = LaurentSeries.hasseDeriv κ j (loc y) :=
    loc_jet_hasse_of_loc J loc θ_bar hloc_theta hloc_fq
  exact ⟨{
    κ := κ
    loc := loc
    thetaResidue := θ_bar
    loc_theta := hloc_theta
    loc_taylor := fun y j hj => by
      rw [hjet_hasse y j hj, LaurentSeries.hasseDeriv_coeff, zero_add,
        show Ring.choose (j : ℤ) j = 1 by rw [Ring.choose_natCast, Nat.choose_self]; simp,
        one_smul]
    loc_jet_hasse := hjet_hasse
    loc_integralAt_iff := hloc_integralAt_iff
    loc_inPrime_iff := hloc_inPrime_iff
  }⟩

end LocalExpansionHelpers

/-- Existence of the local expansion at an unramified prime `P` above a monic irreducible `π`, compatible with the algebraic Taylor jets and Frobenius/valuation data. -/
theorem nonempty_localExpansion
    [Fintype Fq]
    {K : Type*} [Field K] [Algebra (RatFunc Fq) K]
    [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (π : Fq[X]) (hm : π.Monic) (hi : Irreducible π)
    (hPπ : P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π})
    (hunram : algebraMap Fq[X] (integralClosure Fq[X] K) π ∉ P ^ 2)
    (B : ℕ) (J : ThetaShiftJets (Fq := Fq) K B) :
    Nonempty (LocalExpansion (Fq := Fq) p P B J) :=
  nonempty_localExpansion_of_fintype p P π hm hi hPπ hunram B J

/-- The algebraic Taylor jets of an integral element are integral at `P` (for the local
expansion provided by `nonempty_localExpansion`). -/
theorem integralAt_jet_of_localExpansion
    {Fq : Type*} [Field Fq] [Fintype Fq]
    {K : Type*} [Field K] [Algebra (RatFunc Fq) K]
    [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (B : ℕ) (J : ThetaShiftJets (Fq := Fq) K B)
    (L : LocalExpansion (Fq := Fq) p P B J)
    {y : K} (hy : IntegralAt P y) (j : ℕ) :
    IntegralAt P (J.jet y j) := by
  classical
  by_cases hj : j ≤ B
  · apply (L.loc_integralAt_iff (J.jet y j)).mpr
    intro n hn
    rw [L.loc_jet_hasse y j hj, LaurentSeries.hasseDeriv_coeff]
    have hneg : ∀ n : ℤ, n < 0 → (L.loc y).coeff n = 0 := (L.loc_integralAt_iff y).mp hy
    by_cases hnj : n + (j : ℤ) < 0
    · rw [hneg (n + (j : ℤ)) hnj]
      simp
    · push_neg at hnj
      have hnat : ∃ m : ℕ, n + (j : ℤ) = (m : ℤ) := ⟨(n + (j : ℤ)).toNat, by omega⟩
      obtain ⟨m, hm⟩ := hnat
      have hlt : m < j := by omega
      rw [hm, Ring.choose_natCast, Nat.choose_eq_zero_of_lt hlt]
      simp
  · have hzero : J.jet y j = 0 := J.jet_eq_zero y j (not_le.mp hj)
    rw [hzero]
    exact integralAt_zero' (Fq := Fq) (K := K) (P := P)

/-- If `σ` is Frobenius-congruent to the power `q^N` modulo `P` on integral elements, then
it preserves `P`-integrality. -/
theorem integralAt_sigma_of_frob
    {Fq : Type*} [Field Fq] [Fintype Fq]
    {K : Type*} [Field K] [Algebra (RatFunc Fq) K]
    [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (σ : K ≃ₐ[RatFunc Fq] K) (N : ℕ)
    (hfrob : ∀ y : K, IntegralAt P y →
      InPrime P (σ y - y ^ (Fintype.card Fq ^ N)))
    {y : K} (hy : IntegralAt P y) :
    IntegralAt P (σ y) := by
  have hpow : IntegralAt P (y ^ (Fintype.card Fq ^ N)) := integralAt_pow hy _
  have hdiff : IntegralAt P (σ y - y ^ (Fintype.card Fq ^ N)) :=
    integralAt_of_inPrime (hfrob y hy)
  have hsum := integralAt_add hdiff hpow
  simpa using hsum

end CarlitzAxSchanuel

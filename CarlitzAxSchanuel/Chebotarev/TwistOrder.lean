module

public import CarlitzAxSchanuel.Chebotarev.Compositum
public import CarlitzAxSchanuel.Chebotarev.TwistLift
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

set_option linter.style.haveILetI false
set_option maxHeartbeats 800000

/-! # Orders of lifts of twist automorphisms (T02b-2a, T02b-2b)

Let `L = twistCompositum` be the compositum of `K` and `D(θ)` inside the common algebraic
closure. We prove the order bookkeeping for an automorphism `Δ` of `L / Fq(θ)` whose
restrictions to the two factors are `σ` on `K` and `τ` on `D(θ)`:
* `algEquiv_pow_orderOf_eq_one`: if `τ ^ orderOf σ = 1`, then `Δ ^ orderOf σ = 1`
  (T02b-2a);
* `orderOf_eq_orderOf_of_restrict`: if `Δ ^ orderOf σ = 1`, then
  `orderOf Δ = orderOf σ` (T02b-2b).
The final instantiation takes `τ = twistFrobeniusRatFunc` and uses `τ ^ orderOf σ = 1`.
-/

namespace CarlitzAxSchanuel.Chebotarev

open Polynomial

variable {Fq : Type*} [Field Fq] [Fintype Fq]

lemma pow_apply_embedKToCompositum
    (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra (RatFunc Fq) K] [FiniteDimensional (RatFunc Fq) K]
    (σ : K ≃ₐ[RatFunc Fq] K)
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K)
    (hΔK : ∀ x : K,
      Δ (embedKToCompositum (Fq := Fq) p n K x) =
        embedKToCompositum (Fq := Fq) p n K (σ x))
    (m : ℕ) (x : K) :
    (Δ ^ m) (embedKToCompositum (Fq := Fq) p n K x) =
      embedKToCompositum (Fq := Fq) p n K ((σ ^ m) x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, hΔK]
    simp [pow_succ']

lemma pow_apply_embedTwistRationalToCompositum
    (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra (RatFunc Fq) K] [FiniteDimensional (RatFunc Fq) K]
    (τ : twistRational (Fq := Fq) p n ≃ₐ[RatFunc Fq] twistRational (Fq := Fq) p n)
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K)
    (hΔD : ∀ y : twistRational (Fq := Fq) p n,
      Δ (embedTwistRationalToCompositum (Fq := Fq) p n K y) =
        embedTwistRationalToCompositum (Fq := Fq) p n K (τ y))
    (m : ℕ) (y : twistRational (Fq := Fq) p n) :
    (Δ ^ m) (embedTwistRationalToCompositum (Fq := Fq) p n K y) =
      embedTwistRationalToCompositum (Fq := Fq) p n K ((τ ^ m) y) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, hΔD]
    simp [pow_succ']

theorem algEquiv_zpow_apply_eq_of_apply_eq
    {R L : Type*} [Field R] [Field L] [Algebra R L]
    (g : L ≃ₐ[R] L) {x : L} (h : g x = x) (k : ℤ) :
    ((g ^ k : L ≃ₐ[R] L) x = x) := by
  have hinv : g⁻¹ x = x := by
    apply g.injective
    simp [h]
  refine zpow_induction_right (g := g) (P := fun f : L ≃ₐ[R] L => f x = x) ?_ ?_ ?_ k
  · simp
  · intro f hf
    rw [AlgEquiv.mul_apply, h, hf]
  · intro f hf
    rw [AlgEquiv.mul_apply, hinv, hf]

/-- **T02b-2a (generic restriction form).** If `Δ` restricts to `σ` on `K` and to `τ` on
`D(θ)`, and `τ ^ orderOf σ = 1`, then `Δ ^ orderOf σ = 1`. -/
theorem algEquiv_pow_orderOf_eq_one
    (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra (RatFunc Fq) K] [FiniteDimensional (RatFunc Fq) K]
    (σ : K ≃ₐ[RatFunc Fq] K)
    (τ : twistRational (Fq := Fq) p n ≃ₐ[RatFunc Fq] twistRational (Fq := Fq) p n)
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K)
    (hΔK : ∀ x : K,
      Δ (embedKToCompositum (Fq := Fq) p n K x) =
        embedKToCompositum (Fq := Fq) p n K (σ x))
    (hΔD : ∀ y : twistRational (Fq := Fq) p n,
      Δ (embedTwistRationalToCompositum (Fq := Fq) p n K y) =
        embedTwistRationalToCompositum (Fq := Fq) p n K (τ y))
    (hτ : τ ^ orderOf σ = 1) :
    Δ ^ orderOf σ = 1 := by
  classical
  let L := twistCompositum (Fq := Fq) p n K
  let d := orderOf σ
  let g : L ≃ₐ[RatFunc Fq] L := Δ ^ d
  let E : IntermediateField (RatFunc Fq) L :=
    IntermediateField.fixedField (Subgroup.zpowers g)
  have hK_fixed : ∀ x : K, g (embedKToCompositum (Fq := Fq) p n K x) =
      embedKToCompositum (Fq := Fq) p n K x := by
    intro x
    change (Δ ^ d) (embedKToCompositum (Fq := Fq) p n K x) =
      embedKToCompositum (Fq := Fq) p n K x
    rw [pow_apply_embedKToCompositum (Fq := Fq) p n K σ Δ hΔK d x]
    simp [d]
  have hD_fixed : ∀ y : twistRational (Fq := Fq) p n,
      g (embedTwistRationalToCompositum (Fq := Fq) p n K y) =
        embedTwistRationalToCompositum (Fq := Fq) p n K y := by
    intro y
    change (Δ ^ d) (embedTwistRationalToCompositum (Fq := Fq) p n K y) =
      embedTwistRationalToCompositum (Fq := Fq) p n K y
    rw [pow_apply_embedTwistRationalToCompositum (Fq := Fq) p n K τ Δ hΔD d y]
    simp [d, hτ]
  have hmemK : ∀ x : K, embedKToCompositum (Fq := Fq) p n K x ∈ E := by
    intro x
    rw [IntermediateField.mem_fixedField_iff]
    intro f hf
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hf
    exact algEquiv_zpow_apply_eq_of_apply_eq g (hK_fixed x) k
  have hmemD : ∀ y : twistRational (Fq := Fq) p n,
      embedTwistRationalToCompositum (Fq := Fq) p n K y ∈ E := by
    intro y
    rw [IntermediateField.mem_fixedField_iff]
    intro f hf
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hf
    exact algEquiv_zpow_apply_eq_of_apply_eq g (hD_fixed y) k
  have hmap : IntermediateField.map (IntermediateField.val L) E =
      twistCompositum (Fq := Fq) p n K := by
    apply le_antisymm
    · rintro z ⟨y, hyE, rfl⟩
      exact y.2
    · rw [twistCompositum_le_iff]
      constructor
      · intro x
        exact (IntermediateField.mem_map (S := E)
          (f := IntermediateField.val L)).mpr
          ⟨embedKToCompositum (Fq := Fq) p n K x, hmemK x, rfl⟩
      · intro y
        exact (IntermediateField.mem_map (S := E)
          (f := IntermediateField.val L)).mpr
          ⟨embedTwistRationalToCompositum (Fq := Fq) p n K y, hmemD y, rfl⟩
  have hEtop : E = ⊤ := by
    apply IntermediateField.ext
    intro z
    constructor
    · intro _hz
      exact IntermediateField.mem_top (F := RatFunc Fq) (x := z)
    · intro _hz
      have hz : (z : commonAlgebraicClosure Fq) ∈
          IntermediateField.map (IntermediateField.val L) E := by
        rw [hmap]
        exact z.2
      obtain ⟨y, hyE, hyz⟩ := hz
      have hyz' : y = z := Subtype.val_injective hyz
      rw [← hyz']
      exact hyE
  ext z
  have hzE : z ∈ E := by
    rw [hEtop]
    exact IntermediateField.mem_top (F := RatFunc Fq) (x := z)
  have hfix : g z = z :=
    (IntermediateField.mem_fixedField_iff (H := Subgroup.zpowers g) (x := z)).mp hzE
      g (Subgroup.mem_zpowers g)
  simpa [g, d] using hfix

/-- **T02b-2b (generic restriction form).** For `σ` of finite positive order, if `Δ` restricts
to `σ` on `K` and `Δ ^ orderOf σ = 1`, then `orderOf Δ = orderOf σ`. -/
theorem orderOf_eq_orderOf_of_restrict
    (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra (RatFunc Fq) K] [FiniteDimensional (RatFunc Fq) K]
    (σ : K ≃ₐ[RatFunc Fq] K)
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K)
    (hΔK : ∀ x : K,
      Δ (embedKToCompositum (Fq := Fq) p n K x) =
        embedKToCompositum (Fq := Fq) p n K (σ x))
    (hpow : Δ ^ orderOf σ = 1) :
    orderOf Δ = orderOf σ := by
  apply Nat.dvd_antisymm
  · exact orderOf_dvd_of_pow_eq_one hpow
  · have hΔpowK : ∀ x : K,
        (Δ ^ orderOf Δ) (embedKToCompositum (Fq := Fq) p n K x) =
          embedKToCompositum (Fq := Fq) p n K x := by
      intro x
      rw [pow_orderOf_eq_one, AlgEquiv.one_apply]
    have hσpow : σ ^ orderOf Δ = 1 := by
      ext x
      have hx := hΔpowK x
      rw [pow_apply_embedKToCompositum (Fq := Fq) p n K σ Δ hΔK
        (orderOf Δ) x] at hx
      exact embedKToCompositum_injective (Fq := Fq) p n K hx
    exact orderOf_dvd_of_pow_eq_one hσpow

section TwistFrobeniusOrder

/-- On the constants `D = F_{q^n}`, the `q^a`-Frobenius has order dividing `m` whenever
`a * m = n`. -/
theorem twistFrobeniusConstants_pow_eq_one
    (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n] (a m : ℕ) (h : a * m = n) :
    (twistFrobeniusConstants (Fq := Fq) p n a) ^ m = 1 := by
  classical
  let D := twistConstants (Fq := Fq) p n
  let g : Gal(D/Fq) := FiniteField.frobeniusAlgEquivOfAlgebraic Fq D
  have htw : twistFrobeniusConstants (Fq := Fq) p n a = g ^ a := rfl
  rw [htw, ← pow_mul, h]
  have hord : orderOf g = n := by
    rw [FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, finrank_twistConstants]
  have hcast : g ^ n = g ^ orderOf g := congrArg (fun k => g ^ k) hord.symm
  rw [hcast]
  exact pow_orderOf_eq_one g

/-- The coefficientwise `q^a`-Frobenius automorphism of `D(θ)` has order dividing `m`
whenever `a * m = n`. -/
theorem twistFrobeniusRatFunc_pow_eq_one
    (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n] (a m : ℕ) (h : a * m = n) :
    (twistFrobeniusRatFunc (Fq := Fq) p n a) ^ m = 1 := by
  classical
  let D := twistConstants (Fq := Fq) p n
  let R := twistRational (Fq := Fq) p n
  let f : R ≃ₐ[RatFunc Fq] R := twistFrobeniusRatFunc (Fq := Fq) p n a
  have hc : (twistFrobeniusConstants (Fq := Fq) p n a) ^ m = 1 :=
    twistFrobeniusConstants_pow_eq_one (Fq := Fq) p n a m h
  have hconstpow : ∀ k (c : D),
      (f ^ k) (algebraMap D R c) =
        algebraMap D R (((twistFrobeniusConstants (Fq := Fq) p n a) ^ k) c) := by
    intro k
    induction k with
    | zero =>
      intro c
      simp
    | succ k ih =>
      intro c
      rw [pow_succ', AlgEquiv.mul_apply, ih]
      rw [twistFrobeniusRatFunc_apply_algebraMap]
      congr 1
      rw [pow_succ']
      rfl
  let efix : R ≃ₐ[RatFunc Fq] R := f ^ m
  let E : IntermediateField (RatFunc Fq) R :=
    IntermediateField.fixedField (Subgroup.zpowers efix)
  have hle : (⊤ : IntermediateField (RatFunc Fq) R) ≤ E := by
    rw [← ratFunc_eq_adjoin_constants (Fq := Fq) p n]
    rw [IntermediateField.adjoin_le_iff]
    rintro x ⟨c, rfl⟩
    change algebraMap D R c ∈ E
    rw [IntermediateField.mem_fixedField_iff]
    intro g hg
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    have hfix : efix (algebraMap D R c) = algebraMap D R c := by
      change (f ^ m) (algebraMap D R c) = _
      rw [hconstpow m c, hc]
      simp
    exact algEquiv_zpow_apply_eq_of_apply_eq efix hfix k
  have htop : E = ⊤ := le_antisymm le_top hle
  ext x
  have hxE : x ∈ E := by
    rw [htop]
    exact IntermediateField.mem_top (F := RatFunc Fq) (x := x)
  have hfix : efix x = x :=
    (IntermediateField.mem_fixedField_iff (H := Subgroup.zpowers efix)
      (x := x)).mp hxE efix (Subgroup.mem_zpowers efix)
  simpa [efix, f] using hfix

end TwistFrobeniusOrder

section CompatibleLiftOrder

/-- **T02b-2a (compatible lift form).** If `Δ` restricts to `σ` on `K` and to the
`q^a`-Frobenius on `D(θ)`, with `n = a * orderOf σ`, then `Δ ^ orderOf σ = 1`. -/
theorem compatible_lift_pow_orderOf_eq_one
    (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra (RatFunc Fq) K] [FiniteDimensional (RatFunc Fq) K]
    (σ : K ≃ₐ[RatFunc Fq] K) {a : ℕ} (hn : n = a * orderOf σ)
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K)
    (hΔK : ∀ x : K,
      Δ (embedKToCompositum (Fq := Fq) p n K x) =
        embedKToCompositum (Fq := Fq) p n K (σ x))
    (hΔD : ∀ y : twistRational (Fq := Fq) p n,
      Δ (embedTwistRationalToCompositum (Fq := Fq) p n K y) =
        embedTwistRationalToCompositum (Fq := Fq) p n K
          (twistFrobeniusRatFunc (Fq := Fq) p n a y)) :
    Δ ^ orderOf σ = 1 := by
  have hτ : (twistFrobeniusRatFunc (Fq := Fq) p n a) ^ orderOf σ = 1 :=
    twistFrobeniusRatFunc_pow_eq_one (Fq := Fq) p n a (orderOf σ) hn.symm
  exact algEquiv_pow_orderOf_eq_one (Fq := Fq) p n K σ
    (twistFrobeniusRatFunc (Fq := Fq) p n a) Δ hΔK hΔD hτ

/-- **T02b-2b (compatible lift form).** If `Δ` restricts to `σ` on `K` and
`Δ ^ orderOf σ = 1`, then `orderOf Δ = orderOf σ`. -/
theorem compatible_lift_orderOf_eq
    (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra (RatFunc Fq) K] [FiniteDimensional (RatFunc Fq) K]
    (σ : K ≃ₐ[RatFunc Fq] K)
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K)
    (hΔK : ∀ x : K,
      Δ (embedKToCompositum (Fq := Fq) p n K x) =
        embedKToCompositum (Fq := Fq) p n K (σ x))
    (hpow : Δ ^ orderOf σ = 1) :
    orderOf Δ = orderOf σ :=
  orderOf_eq_orderOf_of_restrict (Fq := Fq) p n K σ Δ hΔK hpow

/-- **T02b-1b + T02b-2.** For a positive compatible degree `a`, there exists a compatible
lift `Δ` of `σ` and the `q^a`-Frobenius to `L` with `Δ ^ orderOf σ = 1` and
`orderOf Δ = orderOf σ`. -/
theorem exists_compatible_lift_twistCompositum_orderOf
    (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (σ : K ≃ₐ[RatFunc Fq] K) {a : ℕ} (ha : 0 < a)
    (hcompat : ∀ y ∈ algebraicClosure Fq K, σ y = y ^ (Fintype.card Fq ^ a)) :
    letI : NeZero (a * orderOf σ) := neZero_mul_orderOf (Fq := Fq) σ ha
    ∃ Δ : twistCompositum (Fq := Fq) p (a * orderOf σ) K ≃ₐ[RatFunc Fq]
        twistCompositum (Fq := Fq) p (a * orderOf σ) K,
      (∀ x : K, Δ (embedKToCompositum (Fq := Fq) p (a * orderOf σ) K x) =
        embedKToCompositum (Fq := Fq) p (a * orderOf σ) K (σ x)) ∧
      (∀ y : twistRational (Fq := Fq) p (a * orderOf σ),
        Δ (embedTwistRationalToCompositum (Fq := Fq) p (a * orderOf σ) K y) =
          embedTwistRationalToCompositum (Fq := Fq) p (a * orderOf σ) K
            (twistFrobeniusRatFunc (Fq := Fq) p (a * orderOf σ) a y)) ∧
      Δ ^ orderOf σ = 1 ∧ orderOf Δ = orderOf σ := by
  letI : NeZero (a * orderOf σ) := neZero_mul_orderOf (Fq := Fq) σ ha
  obtain ⟨Δ, hK, hD⟩ :=
    exists_compatible_lift_twistCompositum (Fq := Fq) p K σ ha hcompat
  have hD' : ∀ y : twistRational (Fq := Fq) p (a * orderOf σ),
      Δ (embedTwistRationalToCompositum (Fq := Fq) p (a * orderOf σ) K y) =
        embedTwistRationalToCompositum (Fq := Fq) p (a * orderOf σ) K
          (twistFrobeniusRatFunc (Fq := Fq) p (a * orderOf σ) a y) := by
    intro y
    exact hD y
  have hpow : Δ ^ orderOf σ = 1 :=
    compatible_lift_pow_orderOf_eq_one (Fq := Fq) p (a * orderOf σ) K σ
      (by rfl) Δ hK hD'
  exact ⟨Δ, hK, hD', hpow,
    compatible_lift_orderOf_eq (Fq := Fq) p (a * orderOf σ) K σ Δ hK hpow⟩

end CompatibleLiftOrder

end CarlitzAxSchanuel.Chebotarev

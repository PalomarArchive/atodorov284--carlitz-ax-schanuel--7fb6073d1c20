module

public import CarlitzAxSchanuel.Arithmetic.SeparationProof

@[expose] public section

/-! # The constant subfield and a compatible degree -/

namespace CarlitzAxSchanuel.Chebotarev

open Polynomial

variable {Fq K : Type*} [Field Fq] [Fintype Fq] [Field K] [Algebra Fq K]

/-- Over a finite field, the algebraic elements in an extension are precisely the
elements fixed by a positive power of arithmetic Frobenius. -/
theorem mem_constantField_iff_exists_pow_eq {y : K} :
    y ∈ algebraicClosure Fq K ↔ ∃ m ≥ 1, y ^ (Fintype.card Fq ^ m) = y := by
  rw [mem_algebraicClosure_iff']
  constructor
  · intro hy
    refine ⟨(minpoly Fq y).natDegree, minpoly.natDegree_pos hy, ?_⟩
    have hdiv := (minpoly.irreducible hy).natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp dvd_rfl
    have hzero := aeval_eq_zero_of_dvd_aeval_eq_zero hdiv (minpoly.aeval Fq y)
    simpa [← Fintype.card_eq_nat_card, sub_eq_zero] using hzero
  · rintro ⟨m, hm, hy⟩
    have hq : 1 < Fintype.card Fq ^ m := Nat.one_lt_pow (by omega) Fintype.one_lt_card
    refine ⟨X ^ (Fintype.card Fq ^ m) - X, monic_X_pow_sub (by
      rw [degree_X]
      exact_mod_cast hq), ?_⟩
    simp [hy]

variable [Algebra (RatFunc Fq) K] [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
  [FiniteDimensional (RatFunc Fq) K]

/-- The full constant subfield of a finite extension of `𝔽_q(θ)` is finite. -/
theorem finite_constantField : Finite (algebraicClosure Fq K) := by
  obtain ⟨m, hm, hfix⟩ := Arithmetic.exists_constant_exponent (Fq := Fq) (K := K)
  have hq : 1 < Fintype.card Fq ^ m := Nat.one_lt_pow (by omega) Fintype.one_lt_card
  let f : K[X] := X ^ (Fintype.card Fq ^ m) - X
  have hf : f ≠ 0 := X_pow_sub_X_ne_zero hq
  let toRoot (y : algebraicClosure Fq K) : f.rootSet K :=
    ⟨y, (mem_rootSet_of_ne hf).mpr (by
      have hy := hfix y (mem_constantField_iff_exists_pow_eq.mp y.property)
      simp [f, hy])⟩
  apply Finite.of_injective toRoot
  intro y z h
  exact Subtype.ext (congrArg (fun root : f.rootSet K => (root : K)) h)

/-- A positive degree compatible with `σ` on the full constants. -/
theorem exists_positive_compatible_degree_on_constants (σ : K ≃ₐ[RatFunc Fq] K) :
    ∃ a : ℕ, 0 < a ∧
      ∀ y ∈ algebraicClosure Fq K, σ y = y ^ (Fintype.card Fq ^ a) := by
  obtain ⟨offset, period, hperiod, hcompat⟩ := Arithmetic.exists_frobenius_progression σ
  let a := period + offset
  have ha : 0 < a := by dsimp [a]; omega
  refine ⟨a, ha, fun y hy => ?_⟩
  exact hcompat a (by simp [a]) y (mem_constantField_iff_exists_pow_eq.mp hy)

/-- The constants have degree over `𝔽_q` dividing `a * order(σ)` for every positive
compatible degree `a`. -/
theorem finrank_constantField_dvd_mul_orderOf (σ : K ≃ₐ[RatFunc Fq] K) {a : ℕ}
    (ha : ∀ y ∈ algebraicClosure Fq K, σ y = y ^ (Fintype.card Fq ^ a)) :
    Module.finrank Fq (algebraicClosure Fq K) ∣ a * orderOf σ := by
  have : Finite (algebraicClosure Fq K) := finite_constantField (Fq := Fq) (K := K)
  have hpow (y : K) (hy : y ∈ algebraicClosure Fq K) (n : ℕ) :
      (σ ^ n) y = y ^ (Fintype.card Fq ^ (a * n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, ha y hy, ← pow_mul, ← pow_add,
        Nat.mul_succ, Nat.add_comm]
  let frob := FiniteField.frobeniusAlgEquivOfAlgebraic Fq (algebraicClosure Fq K)
  rw [← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic Fq (algebraicClosure Fq K)]
  apply orderOf_dvd_iff_pow_eq_one.mpr
  ext y
  have hp := hpow (y : K) y.property (orderOf σ)
  rw [pow_orderOf_eq_one, AlgEquiv.one_apply] at hp
  have hFrob : ((frob ^ (a * orderOf σ)) y : algebraicClosure Fq K) =
      y ^ (Fintype.card Fq ^ (a * orderOf σ)) := by
    rw [AlgEquiv.coe_pow]
    dsimp [frob]
    rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
  rw [hFrob]
  simpa using hp.symm

/-- A positive degree compatible with `σ` on constants. The full constant degree
divides this degree times the order of `σ`, so the constants embed in the field
used for the cyclic twist. -/
theorem exists_positive_compatible_degree (σ : K ≃ₐ[RatFunc Fq] K) :
    ∃ a : ℕ, 0 < a ∧
      (∀ y ∈ algebraicClosure Fq K, σ y = y ^ (Fintype.card Fq ^ a)) ∧
      Module.finrank Fq (algebraicClosure Fq K) ∣ a * orderOf σ := by
  obtain ⟨a, ha, hcompat⟩ := exists_positive_compatible_degree_on_constants (Fq := Fq) σ
  exact ⟨a, ha, hcompat, finrank_constantField_dvd_mul_orderOf σ hcompat⟩

end CarlitzAxSchanuel.Chebotarev

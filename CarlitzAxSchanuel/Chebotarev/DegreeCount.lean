module

public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.FieldTheory.Finite.Extension

/-! # Counting elements of non-full degree in a finite field extension -/

@[expose] public section

namespace CarlitzAxSchanuel.Chebotarev

open Polynomial

/-- The equation `x^n = x` has at most `n` solutions in a field if `1 < n`. -/
theorem ncard_pow_eq_self_le (E : Type*) [Field E] (n : ℕ) (hn : 1 < n) :
    {x : E | x ^ n = x}.ncard ≤ n := by
  have hroots : {x : E | x ^ n = x} = (X ^ n - X : E[X]).rootSet E := by
    ext x
    rw [Set.mem_ofPred_eq, mem_rootSet_of_ne (X_pow_sub_X_ne_zero hn)]
    simp [sub_eq_zero]
  rw [hroots]
  exact (ncard_rootSet_le (X ^ n - X : E[X]) E).trans_eq (natDegree_X_pow_sub_X hn)

variable (Fq E : Type*) [Field Fq] [Fintype Fq] [Field E] [Fintype E] [Algebra Fq E]

/-- The degree of an element over a finite field divides the degree of the ambient extension. -/
theorem minpoly_natDegree_dvd_finrank (x : E) :
    (minpoly Fq x).natDegree ∣ Module.finrank Fq E := by
  have hirr := minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := Fq) x)
  refine hirr.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X (minpoly.dvd Fq x ?_)
  simp [← Module.card_eq_pow_finrank (K := Fq) (V := E),
    FiniteField.pow_card]

/-- The Frobenius power with exponent the degree of an element fixes that element. -/
theorem pow_card_pow_minpoly_natDegree (x : E) :
    x ^ (Fintype.card Fq ^ (minpoly Fq x).natDegree) = x := by
  have hirr := minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := Fq) x)
  have hdiv := hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp dvd_rfl
  have hzero := aeval_eq_zero_of_dvd_aeval_eq_zero hdiv (minpoly.aeval Fq x)
  simpa [← Fintype.card_eq_nat_card, sub_eq_zero] using hzero

/-- Every element of degree below `N` in a degree-`N` finite field extension is a root of
`X^(q^d) - X` for some `1 ≤ d ≤ N/2`. This bounds the number to discard when extracting
points whose image has degree exactly `N`. -/
theorem ncard_minpoly_natDegree_lt_le_sum {N : ℕ} (hN : Module.finrank Fq E = N) :
    {x : E | (minpoly Fq x).natDegree < N}.ncard ≤
      ∑ d ∈ Finset.Icc 1 (N / 2), Fintype.card Fq ^ d := by
  classical
  let fixed (d : ℕ) : Set E := {x | x ^ (Fintype.card Fq ^ d) = x}
  calc
    {x : E | (minpoly Fq x).natDegree < N}.ncard ≤
        (⋃ d ∈ Finset.Icc 1 (N / 2), fixed d).ncard := by
      apply Set.ncard_le_ncard _ (Set.toFinite _)
      intro x hx
      let d := (minpoly Fq x).natDegree
      have hdpos : 0 < d := (minpoly.irreducible
        (Algebra.IsIntegral.isIntegral (R := Fq) x)).natDegree_pos
      have hdlt : d < N := hx
      obtain ⟨k, hk⟩ := hN ▸ minpoly_natDegree_dvd_finrank Fq E x
      change N = d * k at hk
      have hk₂ : 2 ≤ k := by
        by_contra! h
        interval_cases k <;> simp_all
      have hdle : d ≤ N / 2 := by
        apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
        exact hk ▸ Nat.mul_le_mul_left d hk₂
      exact Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr
        ⟨Finset.mem_Icc.mpr ⟨hdpos, hdle⟩, pow_card_pow_minpoly_natDegree Fq E x⟩⟩
    _ ≤ ∑ d ∈ Finset.Icc 1 (N / 2), (fixed d).ncard := Finset.set_ncard_biUnion_le _ _
    _ ≤ ∑ d ∈ Finset.Icc 1 (N / 2), Fintype.card Fq ^ d := by
      apply Finset.sum_le_sum
      intro d hd
      have hdpos := (Finset.mem_Icc.mp hd).1
      exact ncard_pow_eq_self_le E _ (Nat.one_lt_pow (by omega) Fintype.one_lt_card)

/-- A simpler bound for elements of non-full degree, convenient for asymptotic comparisons. -/
theorem ncard_minpoly_natDegree_lt_le {N : ℕ} (hN : Module.finrank Fq E = N) :
    {x : E | (minpoly Fq x).natDegree < N}.ncard ≤
      (N / 2) * Fintype.card Fq ^ (N / 2) := by
  refine (ncard_minpoly_natDegree_lt_le_sum Fq E hN).trans ?_
  calc
    ∑ d ∈ Finset.Icc 1 (N / 2), Fintype.card Fq ^ d ≤
        ∑ _d ∈ Finset.Icc 1 (N / 2), Fintype.card Fq ^ (N / 2) := by
      apply Finset.sum_le_sum
      intro d hd
      exact Nat.pow_le_pow_right Fintype.card_pos (Finset.mem_Icc.mp hd).2
    _ = _ := by simp

end CarlitzAxSchanuel.Chebotarev

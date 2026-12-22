module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.Conjugate

@[expose] public section

set_option warningAsError false

set_option maxHeartbeats 500000

/-!
# Derivative of the Frobenius-orbit product at a root

For a polynomial `g` over `Fql` and `r ∣ l`, the product of the twists
`g^{(a)}` (`a < l`, `r ∣ a`) has derivative at a root `λ` of `g` equal to
`g'(λ) · ∏_{0 < a < l, r ∣ a} (g^{(a)} − g)(λ)`.
-/

namespace CarlitzAxSchanuel

open Polynomial

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Fql : Type*} [Field Fql] [Algebra Fq Fql] [FiniteDimensional Fq Fql]
  [Algebra.IsAlgebraic Fq Fql]

/-- The product of the Frobenius twists `frobTwistPoly a g` over `a < l` with `r ∣ a`. -/
noncomputable def twistOrbitProduct (l r : ℕ) (g : Fql[X]) : Fql[X] :=
  ∏ a ∈ (Finset.range l).filter (fun a => r ∣ a), frobTwistPoly (Fq := Fq) a g

/-- Derivative of the twist-orbit product at a root `λ` of `g`:
`(∏_{a<l, r∣a} g^{(a)})'(λ) = g'(λ) · ∏_{0<a<l, r∣a} (g^{(a)} − g)(λ)`. -/
theorem aeval_derivative_twistOrbitProduct
    {L : Type*} [Field L] [Algebra Fq L] [Algebra Fql L]
    [IsScalarTower Fq Fql L]
    (l r : ℕ) (_hr : 0 < r) (hl : 0 < l) (_hrl : r ∣ l)
    (g : Fql[X]) (lam : L) (hroot : Polynomial.aeval lam g = 0) :
    Polynomial.aeval lam (Polynomial.derivative (twistOrbitProduct (Fq := Fq) l r g)) =
      Polynomial.aeval lam (Polynomial.derivative g) *
        ∏ a ∈ (Finset.range l).filter (fun a => r ∣ a ∧ a ≠ 0),
          Polynomial.aeval lam (frobTwistPoly (Fq := Fq) a g - g) := by
  classical
  let S : Finset ℕ := (Finset.range l).filter (fun a => r ∣ a)
  have h0mem : 0 ∈ S := by
    simp [S, Finset.mem_range, hl, dvd_zero]
  have hf0 : Polynomial.aeval lam (frobTwistPoly (Fq := Fq) 0 g) = 0 := by
    rw [frobTwistPoly_zero]
    exact hroot
  have hderiv : Polynomial.derivative (twistOrbitProduct (Fq := Fq) l r g) =
      ∑ a ∈ S, (∏ b ∈ S.erase a, frobTwistPoly (Fq := Fq) b g) *
        Polynomial.derivative (frobTwistPoly (Fq := Fq) a g) := by
    dsimp only [twistOrbitProduct, S]
    exact Polynomial.derivative_prod_finset
  rw [hderiv, map_sum, Finset.sum_eq_single 0]
  · rw [map_mul, frobTwistPoly_zero]
    have hprodEq :
        Polynomial.aeval lam (∏ b ∈ S.erase 0, frobTwistPoly (Fq := Fq) b g) =
          ∏ a ∈ (Finset.range l).filter (fun a => r ∣ a ∧ a ≠ 0),
            Polynomial.aeval lam (frobTwistPoly (Fq := Fq) a g - g) := by
      have hset : S.erase 0 =
          (Finset.range l).filter (fun a => r ∣ a ∧ a ≠ 0) := by
        ext a
        simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨ha0, hl', hdiv⟩
          exact ⟨hl', hdiv, ha0⟩
        · rintro ⟨hl', hdiv, ha0⟩
          exact ⟨ha0, hl', hdiv⟩
      rw [hset, map_prod]
      refine Finset.prod_congr rfl fun a _ => ?_
      have hsub : Polynomial.aeval lam (frobTwistPoly (Fq := Fq) a g) =
          Polynomial.aeval lam (frobTwistPoly (Fq := Fq) a g - g) := by
        rw [map_sub, hroot, sub_zero]
      exact hsub
    rw [hprodEq, mul_comm]
  · intro a ha ha0
    have h0erase : 0 ∈ S.erase a := by
      rw [Finset.mem_erase]
      exact ⟨Ne.symm ha0, h0mem⟩
    have hprod0 :
        Polynomial.aeval lam (∏ b ∈ S.erase a, frobTwistPoly (Fq := Fq) b g) = 0 := by
      rw [map_prod]
      exact Finset.prod_eq_zero h0erase hf0
    rw [map_mul, hprod0, zero_mul]
  · intro hnot
    exact absurd h0mem hnot

end CarlitzAxSchanuel

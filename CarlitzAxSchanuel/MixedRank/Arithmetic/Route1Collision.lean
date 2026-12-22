module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.LocalJets
public import CarlitzAxSchanuel.MixedRank.Arithmetic.FullLocalCollision

@[expose] public section

set_option warningAsError false

set_option maxHeartbeats 2000000

/-!
# Full-top collision wrappers

`FullCollision.lean` provides the full-top collision polynomial
`fullCollisionPoly` for `fullJetCoeff`.  This file adds:

* `fullCollisionPolyOption` and its nonvanishing;
* `exists_cleared_norm_polynomial_fullJetFamily` (norm descent to `F_{q^l}(θ)`);
* generic support lemmas used by the full-top collision specialization.
-/

namespace CarlitzAxSchanuel

open Polynomial CarlitzAxSchanuel.Arithmetic

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {K : Type*} [Field K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
  [IsScalarTower Fq[X] (RatFunc Fq) K]

/-- Full collision polynomial with the `none` variable unused. -/
noncomputable def helioCollisionPolyOption
    (B : ℕ) (J : ThetaShiftJets (Fq := Fq) K B)
    (p m l : ℕ) [Fact p.Prime] (hl : 0 < l)
    {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) : MvPolynomial (Option (Fin l)) K :=
  MvPolynomial.rename (Option.some : Fin l → Option (Fin l))
    (fullCollisionPoly (Fq := Fq) B J p m l hl bmax R I a c σ)

lemma helioCollisionPolyOption_ne_zero
    (B : ℕ) (J : ThetaShiftJets (Fq := Fq) K B)
    (p m l : ℕ) [Fact p.Prime] (hl : 0 < l)
    {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (hRpos : ∀ r ∈ R, 0 < r) (hrlR : ∀ r ∈ R, r ∣ l)
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K)
    (hJne : (jetTopSet (Fq := Fq) B J p m bmax R I a c σ).Nonempty) :
    helioCollisionPolyOption (Fq := Fq) (K := K) B J p m l hl bmax R I a c σ ≠ 0 := by
  classical
  have hPne := fullCollisionPoly_ne_zero (Fq := Fq) B J p m l hl bmax R I hRpos hrlR a c σ hJne
  intro h0
  apply hPne
  have hinj := MvPolynomial.rename_injective (R := K)
    (Option.some : Fin l → Option (Fin l)) (Option.some_injective (Fin l))
  apply hinj
  rw [map_zero]
  exact h0

/-- Norm descent for the full-top collision polynomial. -/
theorem exists_cleared_norm_polynomial_fullJetFamily
    {Fql : Type*} [Field Fql]
    [Algebra (RatFunc Fql) K] [Algebra Fql K] [IsScalarTower Fql (RatFunc Fql) K]
    [Algebra (Polynomial Fql) K] [IsScalarTower (Polynomial Fql) (RatFunc Fql) K]
    [FiniteDimensional (RatFunc Fql) K] [IsGalois (RatFunc Fql) K]
    [Fintype (K ≃ₐ[RatFunc Fql] K)]
    (B : ℕ) (J : ThetaShiftJets (Fq := Fq) K B)
    (p m l : ℕ) [Fact p.Prime] (hl : 0 < l)
    {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (hRpos : ∀ r ∈ R, 0 < r) (hrlR : ∀ r ∈ R, r ∣ l)
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K)
    (hJne : (jetTopSet (Fq := Fq) B J p m bmax R I a c σ).Nonempty) :
    ∃ (d : Polynomial Fql) (G' : MvPolynomial (Option (Fin l)) (Polynomial Fql))
      (G : MvPolynomial (Option (Fin l)) Fql),
      d ≠ 0 ∧ G' ≠ 0 ∧ G ≠ 0 ∧
      G = clearedNormPolynomial (Fql := Fql) l G' ∧
      MvPolynomial.map (algebraMap (Polynomial Fql) K) G' =
        ∏ τ : K ≃ₐ[RatFunc Fql] K,
          MvPolynomial.C (algebraMap (Polynomial Fql) K d) *
            MvPolynomial.map (τ : K →+* K)
              (helioCollisionPolyOption (Fq := Fq) (K := K) B J p m l hl bmax R I a c σ) ∧
      (∀ (τ : K ≃ₐ[RatFunc Fql] K) (μ : Option (Fin l) →₀ ℕ),
        IsIntegral (Polynomial Fql)
          (algebraMap (Polynomial Fql) K d * τ (
            (helioCollisionPolyOption (Fq := Fq) (K := K) B J p m l hl bmax R I a c σ).coeff μ))) := by
  classical
  let P : MvPolynomial (Fin l) K :=
    fullCollisionPoly (Fq := Fq) B J p m l hl bmax R I a c σ
  let Gs : MvPolynomial (Option (Fin l)) K :=
    helioCollisionPolyOption (Fq := Fq) (K := K) B J p m l hl bmax R I a c σ
  have hPne : P ≠ 0 :=
    fullCollisionPoly_ne_zero (Fq := Fq) B J p m l hl bmax R I hRpos hrlR a c σ hJne
  have hGsne : Gs ≠ 0 := by
    intro h
    apply hPne
    have hinj := MvPolynomial.rename_injective (R := K)
      (Option.some : Fin l → Option (Fin l)) (Option.some_injective (Fin l))
    apply hinj
    rw [map_zero]
    exact h
  obtain ⟨d, G', hd, hG'0, hnorm, hint⟩ :=
    exists_galois_norm_mpoly (Fql := Fql) (K := K) l Gs hGsne
  have hsomenone : ∀ m : Option (Fin l) →₀ ℕ, m none ≠ 0 → Gs.coeff m = 0 := by
    intro m hm
    exact noNone_rename_some P m hm
  have hinjPolyK : Function.Injective (algebraMap (Polynomial Fql) K) := by
    intro a b hab
    rw [IsScalarTower.algebraMap_apply (Polynomial Fql) (RatFunc Fql) K a,
      IsScalarTower.algebraMap_apply (Polynomial Fql) (RatFunc Fql) K b] at hab
    exact IsFractionRing.injective (Polynomial Fql) (RatFunc Fql)
      ((algebraMap (RatFunc Fql) K).injective hab)
  have hC_no : ∀ (τ : K ≃ₐ[RatFunc Fql] K) (m : Option (Fin l) →₀ ℕ), m none ≠ 0 →
      (MvPolynomial.C (algebraMap (Polynomial Fql) K d) *
        MvPolynomial.map (τ : K →+* K) Gs).coeff m = 0 := by
    intro τ m hm
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, hsomenone m hm, map_zero, mul_zero]
  have hmulNo : ∀ (A B : MvPolynomial (Option (Fin l)) K),
      (∀ m, m none ≠ 0 → A.coeff m = 0) →
      (∀ m, m none ≠ 0 → B.coeff m = 0) →
      ∀ m, m none ≠ 0 → (A * B).coeff m = 0 := by
    intro A B hA hB m hm
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hxsum : x.1 + x.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    by_cases h1 : x.1 none = 0
    · have h2 : x.2 none ≠ 0 := by
        intro h2
        apply hm
        rw [← hxsum]
        simp only [Finsupp.add_apply, h1, h2, add_zero]
      rw [hB x.2 h2, mul_zero]
    · rw [hA x.1 h1, zero_mul]
  have hprodNo : ∀ s : Finset (K ≃ₐ[RatFunc Fql] K),
      ∀ m : Option (Fin l) →₀ ℕ, m none ≠ 0 →
        (∏ τ ∈ s, MvPolynomial.C (algebraMap (Polynomial Fql) K d) *
          MvPolynomial.map (τ : K →+* K) Gs).coeff m = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro m hm
        simp only [Finset.prod_empty]
        rw [MvPolynomial.coeff_one]
        split_ifs with h0
        · subst h0; simp at hm
        · rfl
    | insert a s ha ih =>
        intro m hm
        rw [Finset.prod_insert ha]
        exact hmulNo _ _ (hC_no a) ih m hm
  have hG'_noNone : ∀ m : Option (Fin l) →₀ ℕ, m none ≠ 0 → G'.coeff m = 0 := by
    intro m hm
    have hcoeff := congrArg (fun Q : MvPolynomial (Option (Fin l)) K => Q.coeff m) hnorm
    rw [MvPolynomial.coeff_map] at hcoeff
    rw [hprodNo Finset.univ m hm] at hcoeff
    exact hinjPolyK (by simpa using hcoeff)
  let G : MvPolynomial (Option (Fin l)) Fql := clearedNormPolynomial (Fql := Fql) l G'
  have hGne : G ≠ 0 := by
    intro hG0
    have hK0 : MvPolynomial.killCompl (Option.some_injective (Fin l)) G' = 0 := by
      have h := congrArg (MvPolynomial.optionEquivRight Fql (Fin l)) hG0
      rw [map_zero] at h
      have hGapply : (MvPolynomial.optionEquivRight Fql (Fin l)) G =
          MvPolynomial.killCompl (Option.some_injective (Fin l)) G' := by
        dsimp only [G, clearedNormPolynomial]
        exact (MvPolynomial.optionEquivRight Fql (Fin l)).apply_symm_apply _
      rwa [hGapply] at h
    have hren0 := congrArg (MvPolynomial.rename (Option.some : Fin l → Option (Fin l))) hK0
    rw [map_zero] at hren0
    have hren := rename_some_killCompl_eq_of_noNone G' hG'_noNone
    rw [hren] at hren0
    exact hG'0 hren0
  exact ⟨d, G', G, hd, hG'0, hGne, rfl, hnorm, hint⟩

end CarlitzAxSchanuel

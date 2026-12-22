module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.CollisionPolynomial
public import CarlitzAxSchanuel.MixedRank.Arithmetic.Count

@[expose] public section

set_option warningAsError false

set_option maxHeartbeats 2000000

/-!
# Norm descent of the collision polynomial

Apply (`exists_galois_norm_mpoly`) to the nonzero cleared collision polynomial over `K`,
take the norm down to `F_{q^l}(θ)` and clear fixed denominators, obtaining a nonzero polynomial
`G ∈ F_{q^l}[θ, Z_0, ..., Z_{l-1}]` (encoded in `MvPolynomial (Option (Fin l)) Fql` with `none`
the `θ` variable).
-/

namespace CarlitzAxSchanuel

open Polynomial CarlitzAxSchanuel.Arithmetic

variable {Fq : Type*} [Field Fq] [Fintype Fq]

lemma mapDomain_some_none_zero {l : ℕ} (s : Fin l →₀ ℕ) :
    (Finsupp.mapDomain (Option.some : Fin l → Option (Fin l)) s) none = 0 := by
  apply Finsupp.mapDomain_notin_range
  rintro ⟨a, ha⟩
  cases ha

lemma mapDomain_some_apply_some {l : ℕ} (s : Fin l →₀ ℕ) (a : Fin l) :
    (Finsupp.mapDomain (Option.some : Fin l → Option (Fin l)) s) (some a) = s a := by
  let e : Fin l ↪ Option (Fin l) := ⟨Option.some, Option.some_injective (Fin l)⟩
  have h := Finsupp.embDomain_eq_mapDomain e s
  change (Finsupp.mapDomain e s) (some a) = s a
  rw [← h]
  rw [Finsupp.embDomain_apply]
  have hex : ∃ b : Fin l, e b = some a := ⟨a, rfl⟩
  rw [dif_pos hex]
  have hch : hex.choose = a := Option.some_injective (Fin l) hex.choose_spec
  rw [hch]

lemma exists_mapDomain_some_of_none_eq_zero {l : ℕ} (m : Option (Fin l) →₀ ℕ)
    (hm : m none = 0) :
    ∃ s : Fin l →₀ ℕ, Finsupp.mapDomain (Option.some : Fin l → Option (Fin l)) s = m := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : Fin l →₀ ℕ, ∀ a, s a = m (some a) := by
    refine ⟨Finsupp.comapDomain (Option.some : Fin l → Option (Fin l)) m ?_, ?_⟩
    · intro a _ b _ hab
      exact Option.some_injective (Fin l) hab
    · intro a
      exact Finsupp.comapDomain_apply _ _ _ a
  refine ⟨s, ?_⟩
  ext o
  cases o with
  | none => rw [mapDomain_some_none_zero, hm]
  | some a => rw [mapDomain_some_apply_some, hs]

lemma coefficient_rename_some_eq_zero_of_none_ne_zero {K : Type*} [CommSemiring K]
    {l : ℕ} (P : MvPolynomial (Fin l) K) (m : Option (Fin l) →₀ ℕ) (hm : m none ≠ 0) :
    (MvPolynomial.rename (Option.some : Fin l → Option (Fin l)) P).coeff m = 0 := by
  classical
  refine MvPolynomial.coeff_rename_eq_zero (Option.some : Fin l → Option (Fin l)) P m ?_
  intro u hu
  exfalso
  have hnone : (Finsupp.mapDomain (Option.some : Fin l → Option (Fin l)) u) none = 0 :=
    mapDomain_some_none_zero u
  rw [hu] at hnone
  exact hm hnone

lemma noNone_rename_some {K : Type*} [CommSemiring K] {l : ℕ} (P : MvPolynomial (Fin l) K) :
    ∀ m : Option (Fin l) →₀ ℕ, m none ≠ 0 →
      (MvPolynomial.rename (Option.some : Fin l → Option (Fin l)) P).coeff m = 0 :=
  fun m hm => coefficient_rename_some_eq_zero_of_none_ne_zero P m hm

lemma rename_some_killCompl_eq_of_noNone {K : Type*} [CommSemiring K] {l : ℕ}
    (G : MvPolynomial (Option (Fin l)) K)
    (hno : ∀ m : Option (Fin l) →₀ ℕ, m none ≠ 0 → G.coeff m = 0) :
    MvPolynomial.rename (Option.some : Fin l → Option (Fin l))
      (MvPolynomial.killCompl (Option.some_injective (Fin l)) G) = G := by
  classical
  apply MvPolynomial.ext
  intro m
  by_cases hm : m none = 0
  · obtain ⟨s, hs⟩ := exists_mapDomain_some_of_none_eq_zero m hm
    have h1 : (MvPolynomial.rename (Option.some : Fin l → Option (Fin l))
        (MvPolynomial.killCompl (Option.some_injective (Fin l)) G)).coeff m =
        (MvPolynomial.killCompl (Option.some_injective (Fin l)) G).coeff s := by
      have h := MvPolynomial.coeff_rename_mapDomain
        (Option.some : Fin l → Option (Fin l)) (Option.some_injective (Fin l))
        (MvPolynomial.killCompl (Option.some_injective (Fin l)) G) s
      rw [hs] at h
      exact h
    rw [h1, MvPolynomial.coeff_killCompl (Option.some_injective (Fin l)), hs]
  · rw [coefficient_rename_some_eq_zero_of_none_ne_zero
      (MvPolynomial.killCompl (Option.some_injective (Fin l)) G) m hm, hno m hm]

/-- Convert an `Fql[θ][Z]` collision polynomial (with `θ` represented as the coefficient
polynomial variable) into `Fql[θ, Z]` with `θ` as the variable `none`.  This is
`optionEquivRight` after killing the unused `none` variable of the norm output. -/
noncomputable def clearedNormPolynomial {Fql : Type*} [Field Fql] (l : ℕ)
    (G' : MvPolynomial (Option (Fin l)) (Polynomial Fql)) :
    MvPolynomial (Option (Fin l)) Fql :=
  (MvPolynomial.optionEquivRight Fql (Fin l)).symm
    (MvPolynomial.killCompl (Option.some_injective (Fin l)) G')


/-- The cleared collision polynomial viewed with `Option (Fin l)` variables (the `none`
variable is unused). -/
noncomputable def collisionPolyOption (p m l : ℕ) [Fact p.Prime] (hl : 0 < l)
    {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    {K : Type*} [Field K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq[X] (RatFunc Fq) K]
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) : MvPolynomial (Option (Fin l)) K :=
  MvPolynomial.rename (Option.some : Fin l → Option (Fin l))
    (normalizedCollisionPolynomial (Fq := Fq) (K := K) p m l hl bmax R I γ c σ)

/-- Norm descent of the cleared collision polynomial.  For a finite Galois
extension `K / Fql(θ)` containing the collision coefficients, the nonzero polynomial
`collisionPolyOption` has a nonzero norm over `F_{q^l}(θ)`; clearing fixed denominators gives a
nonzero `G' ∈ Fql[θ][Z]` and (by moving `θ` to the `none` variable) a nonzero
`G ∈ Fql[θ, Z_0, ..., Z_{l-1}]`. -/
theorem exists_cleared_norm_polynomial
    {Fql K : Type*} [Field Fql] [Field K]
    [Algebra (RatFunc Fql) K] [Algebra Fql K] [IsScalarTower Fql (RatFunc Fql) K]
    [Algebra (Polynomial Fql) K] [IsScalarTower (Polynomial Fql) (RatFunc Fql) K]
    [FiniteDimensional (RatFunc Fql) K] [IsGalois (RatFunc Fql) K]
    [Fintype (K ≃ₐ[RatFunc Fql] K)]
    [Algebra (RatFunc Fq) K] [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    (p m l : ℕ) [Fact p.Prime] (hl : 0 < l)
    {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (hRpos : ∀ r ∈ R, 0 < r) (hrlR : ∀ r ∈ R, r ∣ l)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K)
    (hJne : (topCollisionSet (Fq := Fq) (K := K) p m bmax R I γ c σ).Nonempty) :
    ∃ (d : Polynomial Fql) (G' : MvPolynomial (Option (Fin l)) (Polynomial Fql))
      (G : MvPolynomial (Option (Fin l)) Fql),
      d ≠ 0 ∧ G' ≠ 0 ∧ G ≠ 0 ∧
      G = clearedNormPolynomial (Fql := Fql) l G' ∧
      MvPolynomial.map (algebraMap (Polynomial Fql) K) G' =
        ∏ τ : K ≃ₐ[RatFunc Fql] K,
          MvPolynomial.C (algebraMap (Polynomial Fql) K d) *
            MvPolynomial.map (τ : K →+* K)
              (collisionPolyOption (Fq := Fq) (K := K) p m l hl bmax R I γ c σ) ∧
      (∀ (τ : K ≃ₐ[RatFunc Fql] K) (μ : Option (Fin l) →₀ ℕ),
        IsIntegral (Polynomial Fql)
          (algebraMap (Polynomial Fql) K d * τ (
            (collisionPolyOption (Fq := Fq) (K := K) p m l hl bmax R I γ c σ).coeff μ))) := by
  classical
  let P : MvPolynomial (Fin l) K :=
    normalizedCollisionPolynomial (Fq := Fq) (K := K) p m l hl bmax R I γ c σ
  let Gs : MvPolynomial (Option (Fin l)) K :=
    collisionPolyOption (Fq := Fq) (K := K) p m l hl bmax R I γ c σ
  have hPne : P ≠ 0 :=
    normalizedCollisionPolynomial_ne_zero (Fq := Fq) (K := K) p m l hl bmax R I
      hRpos hrlR γ c σ hJne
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

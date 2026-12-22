module

public import CarlitzAxSchanuel.MixedRank.Operator

@[expose] public section

set_option warningAsError false

/-!
# Conjugate-factor counting

The arithmetic counting lemma replacing the single-derivative count. For a finite
field extension `Fql / Fq` of degree `l` (so `|Fql| = q^l`), a nonzero polynomial `G` in `θ` and
`l` variables `Z_0, ..., Z_{l-1}`, the number of degree-`N` primes over `Fq` having a
degree-`N/l` factor `g` over `Fql` with `g ∣ G(θ, g', g^{(1)}−g, ..., g^{(l-1)}−g)` is bounded by
a fixed constant times `q^{N-ceil(N/(lp))} + q^{N-N/l+ceil(N/(lp))}`, hence `o(q^N/N)`.
-/

namespace CarlitzAxSchanuel

open Polynomial

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- The `q^a`-Frobenius coefficient twist on `Fql` (from the Frobenius of the finite field
extension). -/
noncomputable def frobTwistPoly {Fql : Type*} [Field Fql] [Algebra Fq Fql]
    [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql] (a : ℕ) (g : Fql[X]) : Fql[X] :=
  let e : Fql ≃ₐ[Fq] Fql :=
    (FiniteField.frobeniusAlgEquivOfAlgebraic Fq Fql) ^ a
  Polynomial.map (e.toRingHom : Fql →+* Fql) g

/-- The `l` evaluation entries `g', g^{(1)}−g, ..., g^{(l-1)}−g`. -/
noncomputable def conjEntry {Fql : Type*} [Field Fql] [Algebra Fq Fql]
    [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql] (l : ℕ) (g : Fql[X]) :
    Fin l → Fql[X] := fun a =>
  if a.1 = 0 then derivative g else frobTwistPoly (Fq := Fq) a.1 g - g

/-- Evaluate `G ∈ Fql[θ, Z_0, ..., Z_{l-1}]` at
`(θ, g', g^{(1)}−g, ..., g^{(l-1)}−g)` in `Fql[θ]`. -/
noncomputable def evalConj {Fql : Type*} [Field Fql] [Algebra Fq Fql]
    [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql] (l : ℕ)
    (G : MvPolynomial (Option (Fin l)) Fql) (g : Fql[X]) : Fql[X] :=
  MvPolynomial.aeval (fun o : Option (Fin l) =>
    match o with
    | none => (Polynomial.X : Fql[X])
    | some a => conjEntry (Fq := Fq) l g a) G

/-- For a finite Galois extension of `Fql(θ)`, the product of all conjugates of a
nonzero multivariate polynomial over `K` can be cleared to a nonzero polynomial over `Fql[θ]`.
The same denominator clears every conjugate of each coefficient to an integral element. -/
theorem exists_galois_norm_mpoly
    {Fql K : Type*} [Field Fql] [Field K]
    [Algebra (RatFunc Fql) K] [Algebra Fql K] [IsScalarTower Fql (RatFunc Fql) K]
    [Algebra (Polynomial Fql) K] [IsScalarTower (Polynomial Fql) (RatFunc Fql) K]
    [FiniteDimensional (RatFunc Fql) K] [IsGalois (RatFunc Fql) K]
    [Fintype (K ≃ₐ[RatFunc Fql] K)]
    (l : ℕ) (G : MvPolynomial (Option (Fin l)) K) (hG : G ≠ 0) :
    ∃ (d : Polynomial Fql) (G' : MvPolynomial (Option (Fin l)) (Polynomial Fql)),
      d ≠ 0 ∧ G' ≠ 0 ∧
        MvPolynomial.map (algebraMap (Polynomial Fql) K) G' =
          ∏ τ : K ≃ₐ[RatFunc Fql] K,
            MvPolynomial.C (algebraMap (Polynomial Fql) K d) *
              MvPolynomial.map (τ : K →+* K) G ∧
        ∀ (τ : K ≃ₐ[RatFunc Fql] K) (m : (Option (Fin l) →₀ ℕ)),
          IsIntegral (Polynomial Fql)
            (algebraMap (Polynomial Fql) K d * τ (G.coeff m)) := by
  classical
  letI algebraicK : Algebra.IsAlgebraic (RatFunc Fql) K :=
    Algebra.IsAlgebraic.of_finite (RatFunc Fql) K
  letI algebraicA : Algebra.IsAlgebraic (Polynomial Fql) K :=
    (IsFractionRing.comap_isAlgebraic_iff (A := Polynomial Fql)
      (K := RatFunc Fql) (C := K)).mpr algebraicK
  let s : Finset ((K ≃ₐ[RatFunc Fql] K) × (Option (Fin l) →₀ ℕ)) :=
    Finset.univ.product G.support
  let d : Polynomial Fql :=
    ∏ i ∈ s, Algebra.denominator (Polynomial Fql) (i.1 (G.coeff i.2))
  have hd : d ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact (Algebra.IsAlgebraic.isAlgebraic (i.1 (G.coeff i.2))).denominator_ne_zero
  have hint (τ : K ≃ₐ[RatFunc Fql] K) (m : (Option (Fin l) →₀ ℕ)) :
      IsIntegral (Polynomial Fql) (algebraMap (Polynomial Fql) K d * τ (G.coeff m)) := by
    by_cases hm : m ∈ G.support
    · let i : (K ≃ₐ[RatFunc Fql] K) × (Option (Fin l) →₀ ℕ) := (τ, m)
      have hi : i ∈ s := by simp [i, s, hm]
      have hdiv : Algebra.denominator (Polynomial Fql) (τ (G.coeff m)) ∣ d := by
        simpa [d, i] using (Finset.dvd_prod_of_mem
          (fun j : (K ≃ₐ[RatFunc Fql] K) × (Option (Fin l) →₀ ℕ) =>
            Algebra.denominator (Polynomial Fql) (j.1 (G.coeff j.2))) hi)
      have hInt := (Algebra.denominator_dvd_iff (R := Polynomial Fql) (S := K)).mp hdiv
      simpa [Algebra.smul_def, mul_comm] using hInt
    · have hzero : G.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
      rw [hzero, map_zero, mul_zero]
      exact isIntegral_zero
  let O := integralClosure (Polynomial Fql) K
  have hAK : Function.Injective (algebraMap (Polynomial Fql) K) := by
    intro a b hab
    have h : algebraMap (RatFunc Fql) K
        (algebraMap (Polynomial Fql) (RatFunc Fql) a) =
        algebraMap (RatFunc Fql) K (algebraMap (Polynomial Fql) (RatFunc Fql) b) := by
      simpa only [IsScalarTower.algebraMap_apply (Polynomial Fql) (RatFunc Fql) K] using hab
    exact IsFractionRing.injective (Polynomial Fql) (RatFunc Fql)
      ((algebraMap (RatFunc Fql) K).injective h)
  have hdk : algebraMap (Polynomial Fql) K d ≠ 0 := by
    intro h
    apply hd
    exact hAK (by simpa using h)
  let fK (τ : K ≃ₐ[RatFunc Fql] K) : MvPolynomial (Option (Fin l)) K :=
    MvPolynomial.C (algebraMap (Polynomial Fql) K d) *
      MvPolynomial.map (τ : K →+* K) G
  let fO (τ : K ≃ₐ[RatFunc Fql] K) : MvPolynomial (Option (Fin l)) O :=
    ∑ m ∈ G.support, MvPolynomial.monomial m
      ⟨algebraMap (Polynomial Fql) K d * τ (G.coeff m), by
        change IsIntegral (Polynomial Fql) _
        exact hint τ m⟩
  have hmapG (τ : K ≃ₐ[RatFunc Fql] K) :
      MvPolynomial.map (τ : K →+* K) G =
        ∑ m ∈ G.support, MvPolynomial.monomial m (τ (G.coeff m)) := by
    calc
      MvPolynomial.map (τ : K →+* K) G =
          MvPolynomial.map (τ : K →+* K)
            (∑ m ∈ G.support, MvPolynomial.monomial m (G.coeff m)) :=
              congrArg (MvPolynomial.map (τ : K →+* K)) G.as_sum
      _ = ∑ m ∈ G.support, MvPolynomial.monomial m (τ (G.coeff m)) := by
            simp only [map_sum, MvPolynomial.map_monomial]
            rfl
  have hfO (τ : K ≃ₐ[RatFunc Fql] K) :
      MvPolynomial.map (algebraMap O K) (fO τ) = fK τ := by
    dsimp [fO, fK]
    simp only [map_sum, MvPolynomial.map_monomial]
    calc
      (∑ m ∈ G.support, MvPolynomial.monomial m
          (algebraMap (Polynomial Fql) K d * τ (G.coeff m))) =
          MvPolynomial.C (algebraMap (Polynomial Fql) K d) *
            ∑ m ∈ G.support, MvPolynomial.monomial m (τ (G.coeff m)) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro m hm
              simp [MvPolynomial.C_mul_monomial]
      _ = MvPolynomial.C (algebraMap (Polynomial Fql) K d) *
          MvPolynomial.map (τ : K →+* K) G := by rw [hmapG τ]
  let HO : MvPolynomial (Option (Fin l)) O :=
    ∏ τ : K ≃ₐ[RatFunc Fql] K, fO τ
  let H : MvPolynomial (Option (Fin l)) K :=
    ∏ τ : K ≃ₐ[RatFunc Fql] K, fK τ
  have hmapH : MvPolynomial.map (algebraMap O K) HO = H := by
    dsimp [HO, H]
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro τ hτ
    exact hfO τ
  have hHne : H ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro τ hτ
    apply mul_ne_zero
    · exact MvPolynomial.C_ne_zero.mpr hdk
    · have hmapne : MvPolynomial.map (τ : K →+* K) G ≠ 0 := by
        intro hmap
        apply hG
        apply MvPolynomial.map_injective (τ : K →+* K) τ.injective
        simpa using hmap
      exact hmapne
  have hfixd (σ : K ≃ₐ[RatFunc Fql] K) :
      σ (algebraMap (Polynomial Fql) K d) = algebraMap (Polynomial Fql) K d := by
    rw [IsScalarTower.algebraMap_apply (Polynomial Fql) (RatFunc Fql) K d]
    exact σ.commutes _
  have hfKmap (σ τ : K ≃ₐ[RatFunc Fql] K) :
      MvPolynomial.map (σ : K →+* K) (fK τ) = fK (σ * τ) := by
    dsimp [fK]
    rw [map_mul, MvPolynomial.map_C]
    have hfixd' : (σ : K →+* K) (algebraMap (Polynomial Fql) K d) =
        algebraMap (Polynomial Fql) K d := by simpa using hfixd σ
    rw [hfixd', MvPolynomial.map_map]
    have hcomp : (σ : K →+* K).comp (τ : K →+* K) =
        (σ * τ : K ≃ₐ[RatFunc Fql] K) := by
      ext x
      rfl
    rw [hcomp]
  have hHfixed (σ : K ≃ₐ[RatFunc Fql] K) :
      MvPolynomial.map (σ : K →+* K) H = H := by
    dsimp [H]
    rw [map_prod]
    calc
      (∏ τ : K ≃ₐ[RatFunc Fql] K,
          MvPolynomial.map (σ : K →+* K) (fK τ)) =
          ∏ τ : K ≃ₐ[RatFunc Fql] K, fK (σ * τ) := by
            apply Finset.prod_congr rfl
            intro τ hτ
            exact hfKmap σ τ
      _ = ∏ τ : K ≃ₐ[RatFunc Fql] K, fK τ := by
            exact Finset.prod_bijective (fun τ => σ * τ) (Group.mulLeft_bijective σ)
              (by simp) (by intro τ hτ; rfl)
  have hCoeffInt (m : (Option (Fin l) →₀ ℕ)) :
      IsIntegral (Polynomial Fql) (H.coeff m) := by
    rw [← hmapH, MvPolynomial.coeff_map]
    exact (HO.coeff m).property
  have hCoeffRange (m : (Option (Fin l) →₀ ℕ)) :
      ∃ a : Polynomial Fql, algebraMap (Polynomial Fql) K a = H.coeff m := by
    have hfixed : ∀ σ : K ≃ₐ[RatFunc Fql] K, σ (H.coeff m) = H.coeff m := by
      intro σ
      have h := congrArg (fun p : MvPolynomial (Option (Fin l)) K => p.coeff m) (hHfixed σ)
      rw [MvPolynomial.coeff_map] at h
      change (σ : K →+* K) (H.coeff m) = H.coeff m
      exact h
    obtain ⟨c, hc⟩ := (IsGalois.mem_range_algebraMap_iff_fixed
      (F := RatFunc Fql) (E := K) (H.coeff m)).2 hfixed
    have hcInt : IsIntegral (Polynomial Fql) c := by
      apply (isIntegral_algHom_iff (IsScalarTower.toAlgHom (Polynomial Fql) (RatFunc Fql) K)
        (algebraMap (RatFunc Fql) K).injective).mp
      simpa [hc] using hCoeffInt m
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hcInt
    refine ⟨a, ?_⟩
    rw [IsScalarTower.algebraMap_apply (Polynomial Fql) (RatFunc Fql) K a, ha, hc]
  let a (m : (Option (Fin l) →₀ ℕ)) : Polynomial Fql := Classical.choose (hCoeffRange m)
  have ha (m : (Option (Fin l) →₀ ℕ)) :
      algebraMap (Polynomial Fql) K (a m) = H.coeff m := Classical.choose_spec (hCoeffRange m)
  let G' : MvPolynomial (Option (Fin l)) (Polynomial Fql) :=
    ∑ m ∈ H.support, MvPolynomial.monomial m (a m)
  have hGmap : MvPolynomial.map (algebraMap (Polynomial Fql) K) G' = H := by
    dsimp [G']
    simp only [map_sum, MvPolynomial.map_monomial]
    calc
      (∑ m ∈ H.support, MvPolynomial.monomial m
          (algebraMap (Polynomial Fql) K (a m))) =
          ∑ m ∈ H.support, MvPolynomial.monomial m (H.coeff m) := by
            apply Finset.sum_congr rfl
            intro m hm
            rw [ha]
      _ = H := H.as_sum.symm
  have hG'ne : G' ≠ 0 := by
    intro hzero
    apply hHne
    simpa [hzero] using hGmap.symm
  exact ⟨d, G', hd, hG'ne, hGmap, hint⟩

/-- The coefficient table of a monic degree-`v` polynomial over `Fql`, expressed in a chosen
`Fq`-basis of `Fql`. Regrouping the table by its second index gives the `l` lower-coefficient
polynomials in `Fq[X]`, each supported in degrees `< v`. -/
def monicLowerCoeffTable {Fql : Type*} [Field Fql] [Algebra Fq Fql]
    (l v : ℕ) (e : Module.Basis (Fin l) Fq Fql)
    (g : Polynomial.MonicDegreeEq Fql v) : Fin v → Fin l → Fq :=
  fun n j => e.repr (g.1.coeff n) j

/-- Decode a basis-coordinate function as an element of the finite extension. -/
noncomputable def s3f1Decode {Fql : Type*} [Field Fql] [Algebra Fq Fql]
    {l : ℕ} (e : Module.Basis (Fin l) Fq Fql) (c : Fin l → Fq) : Fql :=
  e.repr.symm (Finsupp.equivFunOnFinite.symm c)

/-- Reassemble a finite table of lower coefficients into one polynomial over the extension. -/
noncomputable def s3f1LowerPolynomial {Fql : Type*} [Field Fql] [Algebra Fq Fql]
    {l v : ℕ} (e : Module.Basis (Fin l) Fq Fql) (c : Fin v → Fin l → Fq) : Polynomial Fql :=
  ∑ n : Fin v, Polynomial.monomial n.1 (s3f1Decode e (c n))

/-- Coefficients of the reconstructed polynomial below the prescribed degree. -/
lemma s3f1LowerPolynomial_coeff {Fql : Type*} [Field Fql] [Algebra Fq Fql]
    {l v : ℕ} (e : Module.Basis (Fin l) Fq Fql) (c : Fin v → Fin l → Fq)
    (n : ℕ) (hn : n < v) :
    (s3f1LowerPolynomial e c).coeff n = s3f1Decode e (c ⟨n, hn⟩) := by
  classical
  simp only [s3f1LowerPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single ⟨n, hn⟩]
  · simp
  · intro i hi hne
    have hneq : (i : ℕ) ≠ n := fun h => hne (Fin.ext h)
    simp [hneq]
  · simp

/-- The reconstructed lower polynomial has no coefficients at or above degree `v`. -/
lemma s3f1LowerPolynomial_coeff_eq_zero {Fql : Type*} [Field Fql] [Algebra Fq Fql]
    {l v : ℕ} (e : Module.Basis (Fin l) Fq Fql) (c : Fin v → Fin l → Fq)
    (n : ℕ) (hn : v ≤ n) :
    (s3f1LowerPolynomial e c).coeff n = 0 := by
  classical
  simp only [s3f1LowerPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  apply Finset.sum_eq_zero
  intro i hi
  have hne : (i : ℕ) ≠ n := Nat.ne_of_lt (lt_of_lt_of_le i.isLt hn)
  simp [hne]

/-- For any `Fq`-basis of `Fql`, the lower coefficient table gives a bijection from
monic degree-`v` polynomials over `Fql` to `v` rows of `l` base-field coordinates. The rows,
regrouped by basis coordinate, are precisely the coefficients of `l` polynomials in `Fq[X]` of
degree `< v`; taking a basis beginning with `1` yields the `1, η₁, …` convention. -/
theorem monicLowerCoeffTable_bijective {Fql : Type*} [Field Fql] [Algebra Fq Fql]
    (l v : ℕ) (e : Module.Basis (Fin l) Fq Fql) :
    Function.Bijective (monicLowerCoeffTable (Fq := Fq) l v e) := by
  classical
  constructor
  · intro g h htable
    apply Subtype.ext
    apply Polynomial.ext
    intro n
    by_cases hn : n < v
    · have hrow := congrFun htable ⟨n, hn⟩
      have hcoords : e.repr (g.1.coeff n) = e.repr (h.1.coeff n) := by
        apply Finsupp.ext
        intro j
        simpa [monicLowerCoeffTable] using congrFun hrow j
      exact e.repr.injective hcoords
    · have hge : v ≤ n := Nat.le_of_not_gt hn
      rw [g.coeff_of_ge n hge, h.coeff_of_ge n hge]
  · intro c
    let q : Polynomial Fql := s3f1LowerPolynomial e c
    have hqzero (n : ℕ) (hn : v ≤ n) : q.coeff n = 0 :=
      s3f1LowerPolynomial_coeff_eq_zero e c n hn
    let g : Polynomial.MonicDegreeEq Fql v :=
      ⟨Polynomial.X ^ v + q, by
        constructor
        · simp [hqzero]
        · intro n hn
          rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, hqzero n (le_of_lt hn)]
          simp [Nat.ne_of_gt hn]⟩
    refine ⟨g, ?_⟩
    funext n
    funext j
    change e.repr ((Polynomial.X ^ v + q).coeff n.1) j = c n j
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
    have hn : n.1 < v := n.isLt
    rw [if_neg (Nat.ne_of_lt hn), s3f1LowerPolynomial_coeff e c n.1 hn]
    simpa [s3f1Decode] using congrFun (e.repr.apply_symm_apply
      (Finsupp.equivFunOnFinite.symm (c n))) j

/-- The image in `Fql(θ)` of the polynomials over `Fq` supported in degrees `< v`. -/
noncomputable def s3f3PolynomialGrid {Fql : Type*} [Field Fql] [Algebra Fq Fql]
    (v : ℕ) : Finset (RatFunc Fql) := by
  classical
  letI : Finite (Polynomial.degreeLT Fq v) :=
    Finite.of_equiv _ (Polynomial.degreeLTEquiv Fq v).symm.toEquiv
  letI : Fintype (Polynomial.degreeLT Fq v) := Fintype.ofFinite _
  exact Finset.univ.image fun b : Polynomial.degreeLT Fq v =>
    algebraMap (Polynomial Fql) (RatFunc Fql)
      (Polynomial.map (algebraMap Fq Fql) (b : Polynomial Fq))

/-- A nonzero polynomial in `l - 1` variables over `Fql(θ)` vanishes on at most a
`totalDegree / q^v` fraction of the grid of polynomials over `Fq` of degree `< v`. This is the
uniform `O_G(q^{-v})` grid bound used after the Moore change of variables. -/
theorem s3f3_grid_vanishing_bound {Fql : Type*} [Field Fql] [Algebra Fq Fql]
    (l v : ℕ) (G : MvPolynomial (Fin (l - 1)) (RatFunc Fql)) (hG : G ≠ 0) :
    (({b : Fin (l - 1) → RatFunc Fql |
        (∀ i, b i ∈ s3f3PolynomialGrid (Fq := Fq) v) ∧ MvPolynomial.eval b G = 0} :
        Set (Fin (l - 1) → RatFunc Fql)).ncard : ℚ≥0) /
      ((Fintype.card Fq : ℚ≥0) ^ v) ^ (l - 1) ≤
      (G.totalDegree : ℚ≥0) / (Fintype.card Fq : ℚ≥0) ^ v := by
  classical
  letI : Finite (Polynomial.degreeLT Fq v) :=
    Finite.of_equiv _ (Polynomial.degreeLTEquiv Fq v).symm.toEquiv
  letI : Fintype (Polynomial.degreeLT Fq v) := Fintype.ofFinite _
  let S : Finset (RatFunc Fql) := s3f3PolynomialGrid (Fq := Fq) v
  have hmapinj : Function.Injective (fun b : Polynomial.degreeLT Fq v =>
      algebraMap (Polynomial Fql) (RatFunc Fql)
        (Polynomial.map (algebraMap Fq Fql) (b : Polynomial Fq))) := by
    intro b c h
    apply Subtype.ext
    apply Polynomial.map_injective (algebraMap Fq Fql) (algebraMap Fq Fql).injective
    apply (IsFractionRing.injective (Polynomial Fql) (RatFunc Fql))
    exact h
  have hcardDegree : Fintype.card (Polynomial.degreeLT Fq v) = Fintype.card Fq ^ v := by
    calc
      Fintype.card (Polynomial.degreeLT Fq v) = Fintype.card (Fin v → Fq) :=
        Fintype.card_congr (Polynomial.degreeLTEquiv Fq v).toEquiv
      _ = Fintype.card Fq ^ v := by simp
  have hcardS : S.card = Fintype.card Fq ^ v := by
    dsimp [S, s3f3PolynomialGrid]
    rw [Finset.card_image_of_injective _ hmapinj, Finset.card_univ, hcardDegree]
  let P : Finset (Fin (l - 1) → RatFunc Fql) := Fintype.piFinset (fun _ => S)
  let Z : Finset (Fin (l - 1) → RatFunc Fql) :=
    P.filter fun b => MvPolynomial.eval b G = 0
  have hset :
      ({b : Fin (l - 1) → RatFunc Fql |
        (∀ i, b i ∈ S) ∧ MvPolynomial.eval b G = 0} :
        Set (Fin (l - 1) → RatFunc Fql)) = (Z : Set (Fin (l - 1) → RatFunc Fql)) := by
    ext b
    simp [Z, P]
  have hnum :
      ({b : Fin (l - 1) → RatFunc Fql |
        (∀ i, b i ∈ S) ∧ MvPolynomial.eval b G = 0} :
        Set (Fin (l - 1) → RatFunc Fql)).ncard = Z.card := by
    rw [hset, Set.ncard_coe_finset]
  have hsz : (Z.card : ℚ≥0) / (S.card : ℚ≥0) ^ (l - 1) ≤
      (G.totalDegree : ℚ≥0) / S.card := by
    simpa [Z, P] using
      (MvPolynomial.schwartz_zippel_totalDegree (p := G) hG S)
  simpa [S, hnum, hcardS, Nat.cast_pow] using hsz

/-- The Moore twist-difference matrix for the nonconstant vectors of a basis beginning with `1`.
Its rows are indexed by twists `a = 1, …, l - 1`, and its columns by the basis vectors
`η_j = e (j + 1)`. -/
noncomputable def s3f2TwistDifferenceMatrix {Fql : Type*} [Field Fql] [Algebra Fq Fql]
    (l : ℕ) (hl : 0 < l) (e : Module.Basis (Fin l) Fq Fql) :
    Matrix (Fin (l - 1)) (Fin (l - 1)) Fql :=
  fun a j =>
    (e (Fin.cast (Nat.sub_add_cancel (Nat.succ_le_iff.mpr hl)) j.succ)) ^
      (Fintype.card Fq ^ (a.1 + 1)) -
      e (Fin.cast (Nat.sub_add_cancel (Nat.succ_le_iff.mpr hl)) j.succ)

/-- A nonzero polynomial over a field has at most its degree many roots. -/
theorem s3f2_root_count_bound {K : Type*} [Field K]
    (P : Polynomial K) (hP : P ≠ 0) :
    ({a : K | P.eval a = 0} : Set K).ncard ≤ P.natDegree := by
  classical
  let r : Finset K := P.roots.toFinset
  have hr : ({a : K | P.eval a = 0} : Set K) = (r : Set K) := by
    ext a
    simp [r, Polynomial.mem_roots hP, Polynomial.IsRoot]
  rw [hr, Set.ncard_coe_finset]
  have hcard := Multiset.toFinset_card_le P.roots
  have hdegree := Polynomial.card_roots hP
  have hdegree' : P.roots.card ≤ P.natDegree := by
    exact_mod_cast (show (P.roots.card : WithBot ℕ) ≤ (P.natDegree : WithBot ℕ) by
      simpa [Polynomial.degree_eq_natDegree hP] using hdegree)
  exact hcard.trans hdegree'

/-- The twist-difference matrix associated to a finite-field basis beginning with `1`
is invertible. Equivalently, the Moore matrix `(η_j^{q^a} - η_j)_{1≤a,j<l}` has nonzero
determinant. -/
theorem s3f2_twistDifferenceMatrix_det_ne_zero {Fql : Type*} [Field Fql]
    [Algebra Fq Fql] [FiniteDimensional Fq Fql] (l : ℕ) (hl : 0 < l)
    (hfinrank : Module.finrank Fq Fql = l) (e : Module.Basis (Fin l) Fq Fql)
    (he0 : e ⟨0, hl⟩ = 1) :
    (s3f2TwistDifferenceMatrix (Fq := Fq) l hl e).det ≠ 0 := by
  classical
  let q : ℕ := Fintype.card Fq
  let M := s3f2TwistDifferenceMatrix (Fq := Fq) l hl e
  by_cases hlone : l = 1
  · clear hfinrank
    subst l
    simp [s3f2TwistDifferenceMatrix]
  · have hl2 : 2 ≤ l := by omega
    by_contra hdet
    have hdet0 : M.det = 0 := by simpa using hdet
    obtain ⟨c, hc, hcM⟩ := (Matrix.exists_vecMul_eq_zero_iff (M := M)).mpr hdet0
    let η (j : Fin (l - 1)) : Fql :=
      e (Fin.cast (Nat.sub_add_cancel (Nat.succ_le_iff.mpr hl)) j.succ)
    have hrow (j : Fin (l - 1)) : ∑ a : Fin (l - 1), c a * M a j = 0 := by
      have hj := congrFun hcM j
      simpa [Matrix.vecMul, dotProduct, M] using hj
    let P : Polynomial Fql :=
      ∑ a : Fin (l - 1), Polynomial.C (c a) *
        (Polynomial.X ^ (q ^ (a.1 + 1)) - Polynomial.X)
    have hPη (j : Fin (l - 1)) : P.eval (η j) = 0 := by
      dsimp [P]
      rw [Polynomial.eval_finsetSum]
      simpa [η, M, s3f2TwistDifferenceMatrix, q] using hrow j
    have hPone : P.eval 1 = 0 := by
      dsimp [P]
      simp [Polynomial.eval_finsetSum]
    letI : Algebra.IsAlgebraic Fq Fql := Algebra.IsAlgebraic.of_finite Fq Fql
    let ψ (n : ℕ) : Fql ≃ₐ[Fq] Fql :=
      (FiniteField.frobeniusAlgEquivOfAlgebraic Fq Fql) ^ n
    have hψeval (n : ℕ) (x : Fql) : ψ n x = x ^ (q ^ n) := by
      simp [ψ, q, AlgEquiv.coe_pow,
        FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
    have hψadd (n : ℕ) (x y : Fql) :
        (x + y) ^ (q ^ n) = x ^ (q ^ n) + y ^ (q ^ n) := by
      rw [← hψeval n (x + y), map_add, hψeval, hψeval]
    have hψsmul (n : ℕ) (r : Fq) (x : Fql) :
        (algebraMap Fq Fql r * x) ^ (q ^ n) =
          algebraMap Fq Fql r * x ^ (q ^ n) := by
      calc
        (algebraMap Fq Fql r * x) ^ (q ^ n) = ψ n (algebraMap Fq Fql r * x) :=
          (hψeval n _).symm
        _ = ψ n (algebraMap Fq Fql r) * ψ n x := (ψ n).map_mul _ _
        _ = algebraMap Fq Fql r * x ^ (q ^ n) := by
          rw [(ψ n).commutes r, hψeval]
    have hPadd (x y : Fql) : P.eval (x + y) = P.eval x + P.eval y := by
      dsimp [P]
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      rw [hψadd (a.1 + 1) x y]
      ring
    have hPsmul (r : Fq) (x : Fql) :
        P.eval (algebraMap Fq Fql r * x) = algebraMap Fq Fql r * P.eval x := by
      dsimp [P]
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      rw [hψsmul (a.1 + 1) r x]
      ring
    let L : Fql →ₗ[Fq] Fql :=
      { toFun := P.eval
        map_add' := hPadd
        map_smul' := by
          intro r x
          change P.eval (r • x) = r • P.eval x
          simpa [Algebra.smul_def] using hPsmul r x }
    have hPbasis (i : Fin l) : P.eval (e i) = 0 := by
      by_cases hi : i = ⟨0, hl⟩
      · rw [hi, he0]
        exact hPone
      · let hcast := Nat.sub_add_cancel (Nat.succ_le_iff.mpr hl)
        let i' : Fin ((l - 1) + 1) := Fin.cast hcast.symm i
        have hi' : i' ≠ 0 := by
          intro hzero
          apply hi
          apply Fin.ext
          have := congrArg (fun z : Fin ((l - 1) + 1) => (Fin.cast hcast z).1) hzero
          simpa [i', hcast] using this
        obtain ⟨j, hj⟩ := Fin.exists_succ_eq_of_ne_zero hi'
        have hiEq : i = Fin.cast hcast j.succ := by
          apply Fin.ext
          simpa [i', hcast] using
            (congrArg (fun z : Fin ((l - 1) + 1) => (Fin.cast hcast z).1) hj).symm
        rw [hiEq]
        exact hPη j
    have hPzero (x : Fql) : P.eval x = 0 := by
      have hrepr := e.sum_repr x
      have hx : P.eval x = ∑ i : Fin l,
          algebraMap Fq Fql (e.repr x i) * P.eval (e i) := by
        change L x = _
        rw [← hrepr]
        simp only [map_sum, map_smul]
        simp [L, Algebra.smul_def]
      rw [hx]
      apply Finset.sum_eq_zero
      intro i hi
      simp [hPbasis i]
    have hq : 2 ≤ q := by
      dsimp [q]
      exact Fintype.one_lt_card
    have hcnz : ∃ a : Fin (l - 1), c a ≠ 0 := by
      by_contra hn
      push_neg at hn
      apply hc
      funext a
      exact hn a
    obtain ⟨a, hca⟩ := hcnz
    let n : ℕ := q ^ (a.1 + 1)
    have hnOne : n ≠ 1 := by
      dsimp [n]
      have : 1 < q ^ (a.1 + 1) := Nat.one_lt_pow (by omega) (by omega)
      omega
    have hpowEq (b : Fin (l - 1)) (h : q ^ (b.1 + 1) = n) : b = a := by
      apply Fin.ext
      have := (Nat.pow_right_injective hq) h
      omega
    have hcoeff : P.coeff n = c a := by
      rw [Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single a]
      · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_sub,
          Polynomial.coeff_X_pow, Polynomial.coeff_X]
        have hpowNe1 : q ^ (a.1 + 1) ≠ 1 := by simpa [n] using hnOne
        have hnEq : n = q ^ (a.1 + 1) := rfl
        rw [hnEq, if_neg hpowNe1.symm]
        simp
      · intro b hb hba
        have hne : q ^ (a.1 + 1) ≠ q ^ (b.1 + 1) := by
          intro h
          exact hba (hpowEq b h.symm)
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_sub,
          Polynomial.coeff_X_pow, Polynomial.coeff_X]
        have hpowNe1 : q ^ (a.1 + 1) ≠ 1 := by simpa [n] using hnOne
        have hnEq : n = q ^ (a.1 + 1) := rfl
        have hneqn : n ≠ q ^ (b.1 + 1) := by rw [hnEq]; exact hne
        rw [if_neg hneqn, if_neg hnOne.symm]
        simp
      · intro ha
        exact (ha (Finset.mem_univ a)).elim
    have hPne : P ≠ 0 := by
      intro hzero
      have := congrArg (fun R : Polynomial Fql => R.coeff n) hzero
      rw [hcoeff] at this
      exact hca this
    have hdeg : P.natDegree ≤ q ^ (l - 1) := by
      dsimp [P]
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro b hb
      have hexp : q ^ (b.1 + 1) ≤ q ^ (l - 1) :=
        Nat.pow_le_pow_right (by omega : 0 < q) (by omega)
      have hpowdeg : (Polynomial.X ^ (q ^ (b.1 + 1)) : Polynomial Fql).natDegree ≤
          q ^ (l - 1) := (Polynomial.natDegree_X_pow_le _).trans hexp
      have hXdeg : (Polynomial.X : Polynomial Fql).natDegree ≤ q ^ (l - 1) := by
        calc
          _ ≤ 1 := Polynomial.natDegree_X_le
          _ ≤ q ^ (l - 1) := by
            apply Nat.one_le_pow
            omega
      have hsubdeg :
          (Polynomial.X ^ (q ^ (b.1 + 1)) - Polynomial.X : Polynomial Fql).natDegree ≤
            q ^ (l - 1) :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le hpowdeg hXdeg)
      calc
        _ ≤ (Polynomial.C (c b)).natDegree +
            (Polynomial.X ^ (q ^ (b.1 + 1)) - Polynomial.X : Polynomial Fql).natDegree :=
              Polynomial.natDegree_mul_le
        _ ≤ 0 + q ^ (l - 1) :=
          add_le_add (Polynomial.natDegree_C (c b)).le hsubdeg
        _ = q ^ (l - 1) := Nat.zero_add _
    have hroot := s3f2_root_count_bound P hPne
    letI : Fintype Fql := Fintype.ofEquiv (Fin l →₀ Fq) e.repr.toEquiv.symm
    have hroots : ({x : Fql | P.eval x = 0} : Set Fql).ncard = Fintype.card Fql := by
      have hset : ({x : Fql | P.eval x = 0} : Set Fql) = Set.univ := by
        ext x
        simp [hPzero x]
      rw [hset, Set.ncard_univ, Nat.card_eq_fintype_card]
    have hcard : Fintype.card Fql = q ^ l := by
      dsimp [q]
      rw [← hfinrank]
      exact Module.card_eq_pow_finrank (K := Fq) (V := Fql)
    have hcardle : q ^ l ≤ P.natDegree := by
      rw [← hcard, ← hroots]
      exact hroot
    have hlt : q ^ (l - 1) < q ^ l :=
      Nat.pow_lt_pow_right hq (by omega)
    omega

/-- The invertible linear map represented by the twist-difference matrix. -/
noncomputable def s3f2TwistDifferenceEquiv {Fql : Type*} [Field Fql]
    [Algebra Fq Fql] [FiniteDimensional Fq Fql] (l : ℕ) (hl : 0 < l)
    (hfinrank : Module.finrank Fq Fql = l) (e : Module.Basis (Fin l) Fq Fql)
    (he0 : e ⟨0, hl⟩ = 1) : (Fin (l - 1) → Fql) ≃ₗ[Fql] (Fin (l - 1) → Fql) :=
  (s3f2TwistDifferenceMatrix (Fq := Fq) l hl e).toLinearEquiv
    (Pi.basisFun Fql (Fin (l - 1)))
    (isUnit_iff_ne_zero.mpr
      (s3f2_twistDifferenceMatrix_det_ne_zero (Fq := Fq) l hl hfinrank e he0))

/-- The polynomials over `Fq` supported in degrees `< v`. -/
noncomputable def s3f4LowerPolynomialGrid (v : ℕ) : Finset Fq[X] := by
  classical
  letI : Finite (Polynomial.degreeLT Fq v) :=
    Finite.of_equiv _ (Polynomial.degreeLTEquiv Fq v).symm.toEquiv
  letI : Fintype (Polynomial.degreeLT Fq v) := Fintype.ofFinite _
  exact Finset.univ.image fun b : Polynomial.degreeLT Fq v => (b : Fq[X])

/-- The fiber of the derivative map on polynomials supported in degrees `< v`. -/
noncomputable def s3f4DerivativeFiber (v : ℕ) (y : Fq[X]) : Finset Fq[X] := by
  classical
  exact (s3f4LowerPolynomialGrid (Fq := Fq) v).filter
    (fun b => Polynomial.derivative b = y)

/-- Multiplying `ceil(v / p)` by a positive `p` gives a number at least `v`. -/
lemma s3f4_ceil_mul_lower (p v : ℕ) (hp : 0 < p) :
    v ≤ p * ((v + p - 1) / p) := by
  have hdiv := Nat.mod_add_div (v + p - 1) p
  have hmod := Nat.mod_lt (v + p - 1) hp
  omega

/-- A multiple `p * k` at least `v` has quotient index at least `ceil(v / p)`. -/
lemma s3f4_ceil_le_of_mul (p v k : ℕ) (hp : 0 < p)
    (hk : v ≤ p * k) : (v + p - 1) / p ≤ k := by
  by_contra h
  have hkm : k + 1 ≤ (v + p - 1) / p := Nat.succ_le_of_lt (Nat.lt_of_not_ge h)
  have hmul : p * (k + 1) ≤ p * ((v + p - 1) / p) := Nat.mul_le_mul_left p hkm
  rw [Nat.mul_succ] at hmul
  have hdiv := Nat.mod_add_div (v + p - 1) p
  have hmod := Nat.mod_lt (v + p - 1) hp
  omega

/-- Expanding by `p` sends degree `< ceil(v/p)` polynomials to degree `< v`. -/
lemma s3f4_expand_mem_degreeLT (p v : ℕ) (hp : 0 < p)
    (f : Polynomial.degreeLT Fq ((v + p - 1) / p)) :
    Polynomial.expand Fq p (f : Fq[X]) ∈ Polynomial.degreeLT Fq v := by
  rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
  intro n hn
  rw [Polynomial.coeff_expand hp]
  by_cases hd : p ∣ n
  · rw [if_pos hd]
    obtain ⟨k, rfl⟩ := hd
    have hk : v ≤ p * k := by simpa [Nat.mul_comm] using hn
    have hm : (v + p - 1) / p ≤ k := s3f4_ceil_le_of_mul p v k hp hk
    have hm' : (v + p - 1) / p ≤ p * k / p := by
      simpa [Nat.mul_div_cancel_left k hp] using hm
    have hm'' : (((v + p - 1) / p : ℕ) : WithBot ℕ) ≤ (p * k / p : WithBot ℕ) := by
      exact_mod_cast hm'
    exact Polynomial.coeff_eq_zero_of_degree_lt
      (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp f.property) hm'')
  · simp [hd]

/-- Contracting exponents by `p` sends degree `< v` polynomials to degree `< ceil(v/p)`. -/
lemma s3f4_contract_mem_degreeLT (p v : ℕ) (hp : 0 < p)
    (f : Polynomial.degreeLT Fq v) :
    Polynomial.contract p (f : Fq[X]) ∈
      Polynomial.degreeLT Fq ((v + p - 1) / p) := by
  rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
  intro n hn
  rw [Polynomial.coeff_contract hp.ne']
  have hv : v ≤ n * p := by
    have hm := s3f4_ceil_mul_lower p v hp
    exact hm.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left p hn)
  have hv' : (v : WithBot ℕ) ≤ (n * p : WithBot ℕ) := by exact_mod_cast hv
  exact Polynomial.coeff_eq_zero_of_degree_lt
    (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp f.property) hv')

/-- The degree-bounded polynomials whose derivative is the specified polynomial. -/
abbrev s3f4DegreeLTFiber (v : ℕ) (y : Fq[X]) :=
  {b : Polynomial.degreeLT Fq v // Polynomial.derivative (b : Fq[X]) = y}

/-- The kernel of the derivative on polynomials of degree below `v`. -/
abbrev s3f4DerivativeKernel (v : ℕ) :=
  {b : Polynomial.degreeLT Fq v // Polynomial.derivative (b : Fq[X]) = 0}

/-- In characteristic `p`, the derivative kernel is parameterized by `p`-expanded polynomials. -/
noncomputable def s3f4KernelEquiv (p v : ℕ) [CharP Fq p] [Fact p.Prime] :
    Polynomial.degreeLT Fq ((v + p - 1) / p) ≃ s3f4DerivativeKernel (Fq := Fq) v := by
  classical
  have hp : 0 < p := Nat.Prime.pos Fact.out
  have hp0 : p ≠ 0 := hp.ne'
  let φ : Polynomial.degreeLT Fq ((v + p - 1) / p) →
      s3f4DerivativeKernel (Fq := Fq) v := fun f => by
    refine ⟨⟨Polynomial.expand Fq p (f : Fq[X]), s3f4_expand_mem_degreeLT p v hp f⟩, ?_⟩
    rw [Polynomial.derivative_expand]
    simp
  apply Equiv.ofBijective φ
  constructor
  · intro f g h
    apply Subtype.ext
    have hpoly : Polynomial.expand Fq p (f : Fq[X]) =
        Polynomial.expand Fq p (g : Fq[X]) := congrArg (fun z : s3f4DerivativeKernel
          (Fq := Fq) v => (z.1 : Fq[X])) h
    have hcontract := congrArg (Polynomial.contract p) hpoly
    simpa [φ, Polynomial.contract_expand p hp0] using hcontract
  · intro b
    refine ⟨⟨Polynomial.contract p (b.1 : Fq[X]),
      s3f4_contract_mem_degreeLT p v hp b.1⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact Polynomial.expand_contract p b.2 hp0

/-- Every nonempty fiber of the formal derivative on the polynomials supported below
`v` has exactly `q^ceil(v/p)` elements. -/
theorem s3f4_derivative_fiber_card (p v : ℕ) [Fact p.Prime]
    (hp : p = ringChar Fq) (y : Fq[X]) :
    (s3f4DerivativeFiber (Fq := Fq) v y).card = 0 ∨
      (s3f4DerivativeFiber (Fq := Fq) v y).card =
        Fintype.card Fq ^ ((v + p - 1) / p) := by
  classical
  letI : CharP Fq p := hp ▸ (inferInstance : CharP Fq (ringChar Fq))
  letI : Finite (Polynomial.degreeLT Fq v) :=
    Finite.of_equiv _ (Polynomial.degreeLTEquiv Fq v).symm.toEquiv
  letI : Fintype (Polynomial.degreeLT Fq v) := Fintype.ofFinite _
  letI : Finite (Polynomial.degreeLT Fq ((v + p - 1) / p)) :=
    Finite.of_equiv _ (Polynomial.degreeLTEquiv Fq ((v + p - 1) / p)).symm.toEquiv
  letI : Fintype (Polynomial.degreeLT Fq ((v + p - 1) / p)) := Fintype.ofFinite _
  let B := s3f4DegreeLTFiber (Fq := Fq) v y
  let T : Finset (Polynomial.degreeLT Fq v) :=
    Finset.univ.filter fun b => Polynomial.derivative (b : Fq[X]) = y
  have hcard : (s3f4DerivativeFiber (Fq := Fq) v y).card = Fintype.card B := by
    have heq : s3f4DerivativeFiber (Fq := Fq) v y =
        Finset.image (fun b : Polynomial.degreeLT Fq v => (b : Fq[X])) T := by
      ext b
      simp [s3f4DerivativeFiber, s3f4LowerPolynomialGrid, T, and_comm]
    calc
      (s3f4DerivativeFiber (Fq := Fq) v y).card =
          (Finset.image (fun b : Polynomial.degreeLT Fq v => (b : Fq[X])) T).card :=
            congrArg Finset.card heq
      _ = T.card := by
        exact Finset.card_image_of_injective T Subtype.val_injective
      _ = Fintype.card B := by
        change T.card = Fintype.card {b : Polynomial.degreeLT Fq v //
          Polynomial.derivative (b : Fq[X]) = y}
        rw [Fintype.card_subtype]
  by_cases hB : Nonempty B
  · right
    obtain ⟨b₀⟩ := hB
    let e : B ≃ s3f4DerivativeKernel (Fq := Fq) v :=
      { toFun := fun b => ⟨b.1 - b₀.1, by
          change Polynomial.derivative ((b.1 : Fq[X]) - (b₀.1 : Fq[X])) = 0
          simp [b.2, b₀.2]
        ⟩
        invFun := fun b => ⟨b.1 + b₀.1, by
          change Polynomial.derivative ((b.1 : Fq[X]) + (b₀.1 : Fq[X])) = y
          simp [b.2, b₀.2]
        ⟩
        left_inv := by
          intro b
          apply Subtype.ext
          apply Subtype.ext
          simp
        right_inv := by
          intro b
          apply Subtype.ext
          apply Subtype.ext
          simp }
    have hker : Fintype.card (s3f4DerivativeKernel (Fq := Fq) v) =
        Fintype.card Fq ^ ((v + p - 1) / p) := by
      calc
        Fintype.card (s3f4DerivativeKernel (Fq := Fq) v) =
            Fintype.card (Polynomial.degreeLT Fq ((v + p - 1) / p)) :=
          Fintype.card_congr (s3f4KernelEquiv (Fq := Fq) p v).symm
        _ = Fintype.card Fq ^ ((v + p - 1) / p) := by
          rw [Fintype.card_congr (Polynomial.degreeLTEquiv Fq ((v + p - 1) / p)).toEquiv]
          simp
    calc
      (s3f4DerivativeFiber (Fq := Fq) v y).card = Fintype.card B := hcard
      _ = Fintype.card (s3f4DerivativeKernel (Fq := Fq) v) := Fintype.card_congr e
      _ = Fintype.card Fq ^ ((v + p - 1) / p) := hker
  · left
    haveI : IsEmpty B := ⟨fun b => hB ⟨b⟩⟩
    rw [hcard]
    simp

/-- With the other tuple entries fixed, the specialization in `Z_0` has at most its degree many
exceptional values; this is the univariate root bound. -/
theorem s3f4_exceptional_values_le {K : Type*} [Field K]
    (P : Polynomial K) (hP : P ≠ 0) :
    ({a : K | P.eval a = 0} : Set K).ncard ≤ P.natDegree := by
  classical
  let r : Finset K := P.roots.toFinset
  have hr : ({a : K | P.eval a = 0} : Set K) = (r : Set K) := by
    ext a
    simp [r, Polynomial.mem_roots hP, Polynomial.IsRoot]
  rw [hr, Set.ncard_coe_finset]
  have hcard := Multiset.toFinset_card_le P.roots
  have hdegree := Polynomial.card_roots hP
  have hdegree' : P.roots.card ≤ P.natDegree := by
    exact_mod_cast (show (P.roots.card : WithBot ℕ) ≤ (P.natDegree : WithBot ℕ) by
      simpa [Polynomial.degree_eq_natDegree hP] using hdegree)
  exact hcard.trans hdegree'

/-- If a nonzero polynomial has degree at most `C * v`, then it has at most `C`
monic irreducible divisors of degree `v`. In particular, a polynomial in `θ` whose degree is
linear in the factor degree `v` contributes only a bounded number of degree-`v` factors. -/
theorem s3f5_irreducible_factor_count_le {K : Type*} [Field K] [Fintype K]
    (P : Polynomial K) (hP : P ≠ 0) (v C : ℕ) (hv : 0 < v)
    (hdeg : P.natDegree ≤ C * v) :
    ({π : Polynomial K | π.Monic ∧ Irreducible π ∧ π.natDegree = v ∧ π ∣ P} :
      Set (Polynomial K)).ncard ≤ C := by
  classical
  let S : Set K[X] := {π : K[X] | π.Monic ∧ Irreducible π ∧ π.natDegree = v ∧ π ∣ P}
  haveI : Fintype {g : K[X] // g.Monic ∧ g ∣ P} :=
    Polynomial.fintypeSubtypeMonicDvd P hP
  have hSfin : S.Finite := by
    have hsub : S ⊆ (fun g : {g : K[X] // g.Monic ∧ g ∣ P} => (g : K[X])) ''
        Set.univ := by
      intro π hπ
      exact ⟨⟨π, hπ.1, hπ.2.2.2⟩, Set.mem_univ _, rfl⟩
    exact (Set.finite_univ.image _).subset hsub
  let t : Finset K[X] := hSfin.toFinset
  have htcard : t.card = S.ncard := (Set.ncard_eq_toFinset_card S hSfin).symm
  have hpair : (t : Set K[X]).Pairwise (fun x y => IsCoprime x y) := by
    intro x hx y hy hne
    have hxS := hSfin.mem_toFinset.mp hx
    have hyS := hSfin.mem_toFinset.mp hy
    rw [hxS.2.1.coprime_iff_not_dvd]
    intro hdvd
    rcases (hyS.2.1.dvd_iff).mp hdvd with hunit | hassoc
    · exact hxS.2.1.not_isUnit hunit
    · exact hne (Polynomial.eq_of_monic_of_associated hxS.1 hyS.1 hassoc.symm)
  have hprod_dvd : t.prod id ∣ P := by
    refine Finset.prod_dvd_of_coprime hpair ?_
    intro π hπ
    exact (hSfin.mem_toFinset.mp hπ).2.2.2
  have hprod_ne : t.prod id ≠ 0 := by
    intro hzero
    rcases hprod_dvd with ⟨Q, hQ⟩
    rw [hzero, zero_mul] at hQ
    exact hP hQ
  have hprod_degree : (t.prod id).natDegree = t.card * v := by
    have hmonic : ∀ π ∈ t, (id π : K[X]).Monic := by
      intro π hπ
      exact (hSfin.mem_toFinset.mp hπ).1
    rw [Polynomial.natDegree_prod_of_monic t id hmonic]
    have hsum : (∑ π ∈ t, (id π).natDegree) = ∑ π ∈ t, v := by
      apply Finset.sum_congr rfl
      intro π hπ
      exact (hSfin.mem_toFinset.mp hπ).2.2.1
    rw [hsum]
    simp [mul_comm]
  have hprod_le : t.card * v ≤ P.natDegree := by
    rw [← hprod_degree]
    exact Polynomial.natDegree_le_of_dvd hprod_dvd hP
  have hcount : S.ncard ≤ P.natDegree / v := by
    rw [← htcard]
    exact (Nat.le_div_iff_mul_le hv).mpr hprod_le
  exact hcount.trans (Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using hdeg))

/-- Degree-`N` primes over `Fq` with a degree-`N/l` factor `g` over `Fql` dividing
`G(θ, g', g^{(1)}−g, ..., g^{(l-1)}−g)`. -/
def conjugateBadPrimes {Fql : Type*} [Field Fql] [Algebra Fq Fql]
    [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    (l : ℕ) (G : MvPolynomial (Option (Fin l)) Fql) (N : ℕ) : Set Fq[X] :=
  {π | π.Monic ∧ Irreducible π ∧ π.natDegree = N ∧
    ∃ g : Fql[X], g.Monic ∧ g.natDegree = N / l ∧
      g ∣ Polynomial.map (algebraMap Fq Fql) π ∧
      g ∣ evalConj (Fq := Fq) l G g}

/-- Choose a finite-extension basis whose first vector is `1`, for the coefficient coordinates
used in the count. -/
theorem s3f6a_exists_basis_one {Fql : Type*} [Field Fql] [Algebra Fq Fql]
    [FiniteDimensional Fq Fql] (l : ℕ) (hl : 0 < l)
    (hdeg : Module.finrank Fq Fql = l) :
    ∃ e : Module.Basis (Fin l) Fq Fql, e ⟨0, hl⟩ = 1 := by
  classical
  let s : Set Fql := {1}
  have hs : LinearIndepOn Fq id s := by
    rw [linearIndepOn_singleton_iff]
    exact one_ne_zero
  let β := Module.Basis.extend hs
  letI : Fintype {x // x ∈ hs.extend (Set.subset_univ s)} := inferInstance
  have hcard : Fintype.card {x // x ∈ hs.extend (Set.subset_univ s)} = l := by
    calc
      _ = Module.finrank Fq Fql := (Module.finrank_eq_card_basis β).symm
      _ = l := hdeg
  let E : {x // x ∈ hs.extend (Set.subset_univ s)} ≃ Fin l :=
    Fintype.equivFinOfCardEq hcard
  let i0 : {x // x ∈ hs.extend (Set.subset_univ s)} :=
    ⟨1, hs.subset_extend (Set.subset_univ s) (by simp [s])⟩
  let φ : {x // x ∈ hs.extend (Set.subset_univ s)} ≃ Fin l :=
    (Equiv.swap i0 (E.symm ⟨0, hl⟩)).trans E
  let e : Module.Basis (Fin l) Fq Fql := β.reindex φ
  refine ⟨e, ?_⟩
  have hφ : φ i0 = ⟨0, hl⟩ := by simp [φ]
  have hsymm : φ.symm ⟨0, hl⟩ = i0 := φ.symm_apply_eq.mpr hφ.symm
  rw [Module.Basis.reindex_apply, hsymm]
  change β ⟨1, hs.subset_extend (Set.subset_univ s) (by simp [s])⟩ = 1
  exact Module.Basis.extend_apply_self hs _

/-- The `j`th base-field coordinate polynomial of a lower coefficient table. -/
noncomputable def s3f6aCoordinatePolynomial {v l : ℕ}
    (c : Fin v → Fin l → Fq) (j : Fin l) : Fq[X] :=
  ∑ n : Fin v, Polynomial.monomial n.1 (c n j)

theorem s3f6aCoordinatePolynomial_coeff {v l : ℕ}
    (c : Fin v → Fin l → Fq) (j : Fin l) (n : ℕ) (hn : n < v) :
    (s3f6aCoordinatePolynomial c j).coeff n = c ⟨n, hn⟩ j := by
  classical
  simp only [s3f6aCoordinatePolynomial, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single ⟨n, hn⟩]
  · simp
  · intro i hi hne
    have hne' : (i : ℕ) ≠ n := fun h => hne (Fin.ext h)
    simp [hne']
  · intro hi
    have hi' : (⟨n, hn⟩ : Fin v) ∈ Finset.univ := Finset.mem_univ _
    exact (hi hi').elim

theorem s3f6aCoordinatePolynomial_coeff_eq_zero {v l : ℕ}
    (c : Fin v → Fin l → Fq) (j : Fin l) (n : ℕ) (hn : v ≤ n) :
    (s3f6aCoordinatePolynomial c j).coeff n = 0 := by
  classical
  simp only [s3f6aCoordinatePolynomial, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial]
  apply Finset.sum_eq_zero
  intro i hi
  have hne : (i : ℕ) ≠ n := Nat.ne_of_lt (lt_of_lt_of_le i.isLt hn)
  simp [hne]

theorem s3f6a_degreeLTEquiv_symm_eq_coordinatePolynomial {v : ℕ}
    (b : Fin v → Fq) :
    ((Polynomial.degreeLTEquiv Fq v).symm b : Fq[X]) =
      ∑ n : Fin v, Polynomial.monomial n.1 (b n) := by
  classical
  apply Polynomial.ext
  intro n
  by_cases hn : n < v
  · simp [Polynomial.degreeLTEquiv]
  · simp [Polynomial.degreeLTEquiv, Nat.le_of_not_gt hn]

/-- Reassembling the base-field coordinate polynomials recovers the lower polynomial over `Fql`.-/
theorem s3f6a_lowerPolynomial_eq_coords {Fql : Type*} [Field Fql] [Algebra Fq Fql]
    {v l : ℕ} (e : Module.Basis (Fin l) Fq Fql) (c : Fin v → Fin l → Fq) :
    s3f1LowerPolynomial e c =
      ∑ j : Fin l, Polynomial.C (e j) *
        Polynomial.map (algebraMap Fq Fql) (s3f6aCoordinatePolynomial c j) := by
  classical
  apply Polynomial.ext
  intro n
  by_cases hn : n < v
  · let i : Fin v := ⟨n, hn⟩
    rw [s3f1LowerPolynomial_coeff e c n hn]
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_map]
    simp_rw [s3f6aCoordinatePolynomial_coeff c _ n hn]
    change s3f1Decode e (c i) =
      ∑ j : Fin l, e j * algebraMap Fq Fql (c i j)
    calc
      s3f1Decode e (c i) = ∑ j : Fin l,
          algebraMap Fq Fql (c i j) * e j := by
        rw [← e.sum_repr (s3f1Decode e (c i))]
        simp [s3f1Decode, Algebra.smul_def]
      _ = ∑ j : Fin l, e j * algebraMap Fq Fql (c i j) := by
        apply Finset.sum_congr rfl
        intro j hj
        ring
  · have hv : v ≤ n := Nat.le_of_not_gt hn
    rw [s3f1LowerPolynomial_coeff_eq_zero e c n hv]
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_map]
    simp_rw [s3f6aCoordinatePolynomial_coeff_eq_zero c _ n hv]
    simp

/-- A monic degree-`v` polynomial is its leading monomial plus the polynomial reconstructed
from its lower coefficient table. -/
theorem s3f6a_monic_eq_Xpow_add_lower {Fql : Type*} [Field Fql] [Algebra Fq Fql]
    {v l : ℕ} (e : Module.Basis (Fin l) Fq Fql) (g : Polynomial.MonicDegreeEq Fql v) :
    g.1 = Polynomial.X ^ v +
      s3f1LowerPolynomial e (monicLowerCoeffTable (Fq := Fq) l v e g) := by
  classical
  apply Polynomial.ext
  intro n
  by_cases hn : n < v
  · simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow,
      if_neg (Nat.ne_of_lt hn), zero_add]
    rw [s3f1LowerPolynomial_coeff e _ n hn]
    have hc : Finsupp.equivFunOnFinite (e.repr (g.1.coeff n)) =
        monicLowerCoeffTable (Fq := Fq) l v e g ⟨n, hn⟩ := by
      ext j
      rfl
    have hcoeff : s3f1Decode e
        (monicLowerCoeffTable (Fq := Fq) l v e g ⟨n, hn⟩) = g.1.coeff n := by
      dsimp [s3f1Decode]
      rw [← hc]
      simp
    exact hcoeff.symm
  · by_cases heq : n = v
    · subst n
      simpa [Polynomial.coeff_add, Polynomial.coeff_X_pow,
        s3f1LowerPolynomial_coeff_eq_zero e _ v le_rfl] using g.2.1
    · have hlt : v < n := lt_of_le_of_ne (Nat.le_of_not_gt hn) (Ne.symm heq)
      rw [Polynomial.coeff_add,
        s3f1LowerPolynomial_coeff_eq_zero e _ n hlt.le]
      simpa [Polynomial.coeff_X_pow, heq] using g.2.2 n hlt

/-- Reconstruct the monic degree-`v` polynomial over `Fql` from its base-field coefficient
table `c: Fin v → Fin l → Fq` (the inverse of the `monicLowerCoeffTable`). -/
noncomputable def s3f6aMonicOfTable {Fql : Type*} [Field Fql] [Algebra Fq Fql]
    {v l : ℕ} (e : Module.Basis (Fin l) Fq Fql) (c : Fin v → Fin l → Fq) : Fql[X] :=
  Polynomial.X ^ v + s3f1LowerPolynomial e c

theorem s3f6aMonicOfTable_coeff_lt {Fql : Type*} [Field Fql] [Algebra Fq Fql]
    {v l : ℕ} (e : Module.Basis (Fin l) Fq Fql) (c : Fin v → Fin l → Fq)
    (n : ℕ) (hn : n < v) :
    (s3f6aMonicOfTable (Fq := Fq) e c).coeff n = s3f1Decode e (c ⟨n, hn⟩) := by
  classical
  simp only [s3f6aMonicOfTable, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    if_neg (Nat.ne_of_lt hn), zero_add]
  exact s3f1LowerPolynomial_coeff e c n hn

theorem s3f6aMonicOfTable_coeff_ge {Fql : Type*} [Field Fql] [Algebra Fq Fql]
    {v l : ℕ} (e : Module.Basis (Fin l) Fq Fql) (c : Fin v → Fin l → Fq)
    (n : ℕ) (hn : v ≤ n) :
    (s3f6aMonicOfTable (Fq := Fq) e c).coeff n = if n = v then 1 else 0 := by
  classical
  simp only [s3f6aMonicOfTable, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    s3f1LowerPolynomial_coeff_eq_zero e c n hn, add_zero]

theorem s3f6aMonicOfTable_monic {Fql : Type*} [Field Fql] [Algebra Fq Fql]
    {v l : ℕ} (e : Module.Basis (Fin l) Fq Fql) (c : Fin v → Fin l → Fq) :
    (s3f6aMonicOfTable (Fq := Fq) e c).Monic := by
  classical
  rw [Polynomial.Monic, Polynomial.leadingCoeff]
  have hdeg : (s3f6aMonicOfTable (Fq := Fq) e c).natDegree = v := by
    apply le_antisymm
    · have hlow : (s3f1LowerPolynomial e c).natDegree ≤ v := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro n hn
        exact s3f1LowerPolynomial_coeff_eq_zero e c n (Nat.le_of_lt hn)
      exact (Polynomial.natDegree_add_le _ _).trans
        (max_le (Polynomial.natDegree_X_pow_le _) hlow)
    · apply le_natDegree_of_ne_zero
      rw [s3f6aMonicOfTable_coeff_ge e c v le_rfl, if_pos rfl]
      exact one_ne_zero
  rw [hdeg, s3f6aMonicOfTable_coeff_ge e c v le_rfl, if_pos rfl]

theorem s3f6aMonicOfTable_natDegree {Fql : Type*} [Field Fql] [Algebra Fq Fql]
    {v l : ℕ} (e : Module.Basis (Fin l) Fq Fql) (c : Fin v → Fin l → Fq) :
    (s3f6aMonicOfTable (Fq := Fq) e c).natDegree = v := by
  apply le_antisymm
  · have hlow : (s3f1LowerPolynomial e c).natDegree ≤ v := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro n hn
      exact s3f1LowerPolynomial_coeff_eq_zero e c n (Nat.le_of_lt hn)
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (Polynomial.natDegree_X_pow_le _) hlow)
  · apply le_natDegree_of_ne_zero
    have hcoeff : (s3f6aMonicOfTable (Fq := Fq) e c).coeff v = 1 := by
      rw [s3f6aMonicOfTable_coeff_ge e c v le_rfl, if_pos rfl]
    rw [hcoeff]
    exact one_ne_zero

theorem s3f6aMonicOfTable_table {Fql : Type*} [Field Fql] [Algebra Fq Fql]
    {v l : ℕ} (e : Module.Basis (Fin l) Fq Fql) (c : Fin v → Fin l → Fq) :
    monicLowerCoeffTable (Fq := Fq) l v e
      (Polynomial.MonicDegreeEq.mk (s3f6aMonicOfTable (Fq := Fq) e c)
        (s3f6aMonicOfTable_monic e c) (s3f6aMonicOfTable_natDegree e c)) = c := by
  classical
  funext n j
  change e.repr ((s3f6aMonicOfTable (Fq := Fq) e c).coeff n.1) j = c n j
  rw [s3f6aMonicOfTable_coeff_lt e c n.1 n.isLt]
  have hrepr : e.repr (s3f1Decode e (c n)) = Finsupp.equivFunOnFinite.symm (c n) := by
    dsimp [s3f1Decode]
    exact e.repr.apply_symm_apply _
  rw [hrepr]
  rfl

theorem s3f6a_frobTwist_map_base {Fql : Type*} [Field Fql] [Algebra Fq Fql]
    [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    (a : ℕ) (b : Fq[X]) :
    frobTwistPoly (Fq := Fq) a (Polynomial.map (algebraMap Fq Fql) b) =
      Polynomial.map (algebraMap Fq Fql) b := by
  classical
  let ψ : Fql ≃ₐ[Fq] Fql := (FiniteField.frobeniusAlgEquivOfAlgebraic Fq Fql) ^ a
  have hmap : (ψ : Fql →+* Fql).comp (algebraMap Fq Fql) = algebraMap Fq Fql := by
    ext x
    exact ψ.commutes x
  simp [frobTwistPoly, ψ, Polynomial.map_map, hmap]

theorem s3f6a_frobTwist_coord {Fql : Type*} [Field Fql] [Algebra Fq Fql]
    [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    (a : ℕ) (c : Fql) (b : Fq[X]) :
    frobTwistPoly (Fq := Fq) a
        (Polynomial.C c * Polynomial.map (algebraMap Fq Fql) b) =
      Polynomial.C (c ^ (Fintype.card Fq ^ a)) *
        Polynomial.map (algebraMap Fq Fql) b := by
  classical
  let ψ : Fql ≃ₐ[Fq] Fql := (FiniteField.frobeniusAlgEquivOfAlgebraic Fq Fql) ^ a
  have hψ (x : Fql) : ψ x = x ^ (Fintype.card Fq ^ a) := by
    simp [ψ, AlgEquiv.coe_pow,
      FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
  have hmap : Polynomial.map (ψ : Fql →+* Fql)
      (Polynomial.map (algebraMap Fq Fql) b) =
        Polynomial.map (algebraMap Fq Fql) b := by
    rw [Polynomial.map_map]
    congr 1
    ext x
    exact ψ.commutes x
  change Polynomial.map (ψ : Fql →+* Fql)
      (Polynomial.C c * Polynomial.map (algebraMap Fq Fql) b) = _
  rw [Polynomial.map_mul, Polynomial.map_C, hmap]
  change Polynomial.C (ψ c) * Polynomial.map (algebraMap Fq Fql) b = _
  rw [hψ c]

theorem s3f6a_frobTwist_lower {Fql : Type*} [Field Fql] [Algebra Fq Fql]
    [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    {v l : ℕ} (e : Module.Basis (Fin l) Fq Fql) (c : Fin v → Fin l → Fq) (a : ℕ) :
    frobTwistPoly (Fq := Fq) a (s3f1LowerPolynomial e c) =
      ∑ j : Fin l, Polynomial.C ((e j) ^ (Fintype.card Fq ^ a)) *
        Polynomial.map (algebraMap Fq Fql) (s3f6aCoordinatePolynomial c j) := by
  classical
  rw [s3f6a_lowerPolynomial_eq_coords]
  let ψ : Fql ≃ₐ[Fq] Fql := (FiniteField.frobeniusAlgEquivOfAlgebraic Fq Fql) ^ a
  change Polynomial.map (ψ : Fql →+* Fql) _ = _
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  exact s3f6a_frobTwist_coord (Fq := Fq) a (e j)
    (s3f6aCoordinatePolynomial c j)

theorem s3f6a_frobTwist_X_pow {Fql : Type*} [Field Fql] [Algebra Fq Fql]
    [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    (a v : ℕ) : frobTwistPoly (Fq := Fq) a (Polynomial.X ^ v : Fql[X]) =
      Polynomial.X ^ v := by
  simp [frobTwistPoly]

theorem s3f6a_twist_difference {Fql : Type*} [Field Fql] [Algebra Fq Fql]
    [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    {v l : ℕ} (e : Module.Basis (Fin l) Fq Fql) (c : Fin v → Fin l → Fq) (a : ℕ) :
    frobTwistPoly (Fq := Fq) a
        (Polynomial.X ^ v + s3f1LowerPolynomial e c) -
          (Polynomial.X ^ v + s3f1LowerPolynomial e c) =
      ∑ j : Fin l, Polynomial.C ((e j) ^ (Fintype.card Fq ^ a) - e j) *
        Polynomial.map (algebraMap Fq Fql) (s3f6aCoordinatePolynomial c j) := by
  classical
  have htwist : frobTwistPoly (Fq := Fq) a
      (Polynomial.X ^ v + s3f1LowerPolynomial e c) =
      Polynomial.X ^ v +
        ∑ j : Fin l, Polynomial.C ((e j) ^ (Fintype.card Fq ^ a)) *
          Polynomial.map (algebraMap Fq Fql) (s3f6aCoordinatePolynomial c j) := by
    let ψ : Fql ≃ₐ[Fq] Fql := (FiniteField.frobeniusAlgEquivOfAlgebraic Fq Fql) ^ a
    change Polynomial.map (ψ : Fql →+* Fql)
      (Polynomial.X ^ v + s3f1LowerPolynomial e c) = _
    rw [Polynomial.map_add]
    have hX : Polynomial.map (ψ : Fql →+* Fql) (Polynomial.X ^ v) =
        Polynomial.X ^ v := by
      change frobTwistPoly (Fq := Fq) a (Polynomial.X ^ v) = _
      exact s3f6a_frobTwist_X_pow a v
    have hlow : Polynomial.map (ψ : Fql →+* Fql) (s3f1LowerPolynomial e c) =
        ∑ j : Fin l, Polynomial.C ((e j) ^ (Fintype.card Fq ^ a)) *
          Polynomial.map (algebraMap Fq Fql) (s3f6aCoordinatePolynomial c j) := by
      change frobTwistPoly (Fq := Fq) a (s3f1LowerPolynomial e c) = _
      exact s3f6a_frobTwist_lower e c a
    rw [hX, hlow]
  rw [htwist, s3f6a_lowerPolynomial_eq_coords]
  have hsum :
      Polynomial.X ^ v +
          (∑ j : Fin l, Polynomial.C ((e j) ^ (Fintype.card Fq ^ a)) *
            Polynomial.map (algebraMap Fq Fql) (s3f6aCoordinatePolynomial c j)) -
        (Polynomial.X ^ v +
          ∑ j : Fin l, Polynomial.C (e j) *
            Polynomial.map (algebraMap Fq Fql) (s3f6aCoordinatePolynomial c j)) =
        (∑ j : Fin l, Polynomial.C ((e j) ^ (Fintype.card Fq ^ a)) *
            Polynomial.map (algebraMap Fq Fql) (s3f6aCoordinatePolynomial c j)) -
          ∑ j : Fin l, Polynomial.C (e j) *
            Polynomial.map (algebraMap Fq Fql) (s3f6aCoordinatePolynomial c j) := by
    abel
  rw [hsum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Polynomial.C_sub]
  ring

theorem s3f6a_derivative_lower {Fql : Type*} [Field Fql] [Algebra Fq Fql]
    {v l : ℕ} (e : Module.Basis (Fin l) Fq Fql) (c : Fin v → Fin l → Fq) :
    Polynomial.derivative (Polynomial.X ^ v + s3f1LowerPolynomial e c) =
      Polynomial.C (v : Fql) * Polynomial.X ^ (v - 1) +
        ∑ j : Fin l, Polynomial.C (e j) *
          Polynomial.map (algebraMap Fq Fql)
            (Polynomial.derivative (s3f6aCoordinatePolynomial c j)) := by
  classical
  rw [Polynomial.derivative_add, Polynomial.derivative_X_pow,
    s3f6a_lowerPolynomial_eq_coords, Polynomial.derivative_sum]
  simp only [Polynomial.derivative_C_mul, Polynomial.derivative_map]

theorem s3f6a_derivative_range_card (p v : ℕ) [Fact p.Prime]
    (hp : p = ringChar Fq) :
    {y : Fq[X] | y ∈ Set.range
      (fun b : Polynomial.degreeLT Fq v => Polynomial.derivative (b : Fq[X]))}.ncard =
      Fintype.card Fq ^ (v - (v + p - 1) / p) := by
  classical
  let B := Polynomial.degreeLT Fq v
  letI : Finite B := Finite.of_equiv _ (Polynomial.degreeLTEquiv Fq v).symm.toEquiv
  letI : Fintype B := Fintype.ofFinite _
  let f : B → Fq[X] := fun b => Polynomial.derivative (b : Fq[X])
  let Y := {y : Fq[X] // y ∈ Set.range f}
  have hY : (Set.range f).Finite := Set.finite_range f
  letI : Fintype Y := hY.fintype
  let φ : B → Y := fun b => ⟨f b, Set.mem_range_self b⟩
  let Fiber (y : Y) := {b : B // φ b = y}
  have hFiber (y : Y) : Fintype.card (Fiber y) = Fintype.card Fq ^ ((v + p - 1) / p) := by
    let B' := {b : Polynomial.degreeLT Fq v // Polynomial.derivative (b : Fq[X]) = y.1}
    letI : Fintype B' := Fintype.ofFinite _
    let e : Fiber y ≃ B' := {
      toFun := fun b => ⟨b.1, by
        have hb := congrArg Subtype.val b.2
        simpa [Fiber, φ, f] using hb⟩
      invFun := fun b => ⟨b.1, by
        apply Subtype.ext
        simpa [φ, f] using b.2⟩
      left_inv := by intro b; apply Subtype.ext; rfl
      right_inv := by intro b; apply Subtype.ext; rfl }
    have hcard : (s3f4DerivativeFiber (Fq := Fq) v y.1).card = Fintype.card B' := by
      let T : Finset (Polynomial.degreeLT Fq v) :=
        Finset.univ.filter fun b => Polynomial.derivative (b : Fq[X]) = y.1
      have heq : s3f4DerivativeFiber (Fq := Fq) v y.1 =
          Finset.image (fun b : Polynomial.degreeLT Fq v => (b : Fq[X])) T := by
        ext z
        simp [s3f4DerivativeFiber, s3f4LowerPolynomialGrid, T, and_comm, and_left_comm]
      calc
        _ = (Finset.image (fun b : Polynomial.degreeLT Fq v => (b : Fq[X])) T).card :=
          congrArg Finset.card heq
        _ = T.card := Finset.card_image_of_injective _ Subtype.val_injective
        _ = Fintype.card B' := by
          change T.card = Fintype.card
            {b : Polynomial.degreeLT Fq v // Polynomial.derivative (b : Fq[X]) = y.1}
          rw [Fintype.card_subtype]
    calc
      Fintype.card (Fiber y) = Fintype.card B' := Fintype.card_congr e
      _ = (s3f4DerivativeFiber (Fq := Fq) v y.1).card := hcard.symm
      _ = Fintype.card Fq ^ ((v + p - 1) / p) := by
        rcases s3f4_derivative_fiber_card (Fq := Fq) p v hp y.1 with hz | hcount
        · have hpos : 0 < (s3f4DerivativeFiber (Fq := Fq) v y.1).card := by
            obtain ⟨b, hb⟩ := y.2
            have hbgrid : b.1 ∈ s3f4LowerPolynomialGrid (Fq := Fq) v := by
              simp [s3f4LowerPolynomialGrid]
            have hderiv : Polynomial.derivative (b.1 : Fq[X]) = y.1 := by
              change f b = y.1
              exact hb
            have hbfiber : b.1 ∈ s3f4DerivativeFiber (Fq := Fq) v y.1 := by
              simp only [s3f4DerivativeFiber, Finset.mem_filter]
              exact ⟨hbgrid, hderiv⟩
            exact Finset.card_pos.mpr ⟨b.1, hbfiber⟩
          omega
        · exact hcount
  have hsum : Fintype.card (Σ y : Y, Fiber y) = Fintype.card B :=
    Fintype.card_congr (Equiv.sigmaFiberEquiv φ)
  rw [Fintype.card_sigma] at hsum
  have hBcard : Fintype.card B = Fintype.card Fq ^ v := by
    rw [Fintype.card_congr (Polynomial.degreeLTEquiv Fq v).toEquiv]
    simp
  have hsum' : Fintype.card Y * Fintype.card Fq ^ ((v + p - 1) / p) =
      Fintype.card Fq ^ v := by
    simpa [hFiber, hBcard] using hsum
  have hp0 : 0 < p := (Fact.out : Nat.Prime p).pos
  have hu : (v + p - 1) / p ≤ v := by
    rw [Nat.div_le_iff_le_mul_add_pred hp0]
    have hp1 : 1 ≤ p := (Fact.out : Nat.Prime p).one_le
    have hmul : v ≤ p * v := by
      calc
        v = 1 * v := by simp
        _ ≤ p * v := Nat.mul_le_mul_right v hp1
    omega
  have hpow : Fintype.card Fq ^ v =
      Fintype.card Fq ^ (v - (v + p - 1) / p) *
        Fintype.card Fq ^ ((v + p - 1) / p) := by
    rw [← pow_add, Nat.sub_add_cancel hu]
  rw [hpow] at hsum'
  have hcardY : Fintype.card Y = Fintype.card Fq ^ (v - (v + p - 1) / p) :=
    Nat.mul_right_cancel (pow_pos Fintype.card_pos _) hsum'
  change (Set.range f).ncard = _
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  exact hcardY

/-- A linear form used to express a linear change of variables in an `MvPolynomial`. -/
noncomputable def s3f6aLinearForm {K : Type*} [Field K] {n : ℕ}
    (v : Fin n → K) : MvPolynomial (Fin n) K :=
  ∑ i, MvPolynomial.C (v i) * MvPolynomial.X i

theorem s3f6a_aeval_linearForm {K S : Type*} [Field K] [CommSemiring S]
    [Algebra K S] {n : ℕ} (f : Fin n → S) (v : Fin n → K) :
    MvPolynomial.aeval f (s3f6aLinearForm v) =
      ∑ i, algebraMap K S (v i) * f i := by
  simp [s3f6aLinearForm]

noncomputable def s3f6aLinearFormLinear {K : Type*} [Field K] {n : ℕ} :
    (Fin n → K) →ₗ[K] MvPolynomial (Fin n) K where
  toFun := s3f6aLinearForm
  map_add' v w := by simp [s3f6aLinearForm, Finset.sum_add_distrib, add_mul]
  map_smul' a v := by
    simp [s3f6aLinearForm, Algebra.smul_def, Finset.mul_sum, mul_assoc]

theorem s3f6a_linearForm_equiv {K : Type*} [Field K] {n : ℕ}
    (e : (Fin n → K) ≃ₗ[K] (Fin n → K)) (v : Fin n → K) :
    s3f6aLinearForm (e v) =
      ∑ i, MvPolynomial.C (v i) * s3f6aLinearForm (e (Pi.single i 1)) := by
  classical
  have hrepr : v = ∑ i, v i • (Pi.single i (1 : K)) := by
    funext j
    simp [Pi.single_apply]
  have he : e v = ∑ i, v i • e (Pi.single i 1) := by
    rw [show e v = e (∑ i, v i • Pi.single i 1) by exact congrArg e hrepr]
    rw [map_sum]
    simp only [e.map_smul]
  calc
    s3f6aLinearForm (e v) =
        s3f6aLinearForm (∑ i, v i • e (Pi.single i 1)) := by rw [he]
    _ = ∑ i, v i • s3f6aLinearForm (e (Pi.single i 1)) := by
      change s3f6aLinearFormLinear (∑ i, v i • e (Pi.single i 1)) = _
      rw [map_sum]
      simp only [map_smul]
      rfl
    _ = _ := by simp [Algebra.smul_def]

noncomputable def s3f6aSubstForward {K : Type*} [Field K] {n : ℕ}
    (e : (Fin n → K) ≃ₗ[K] (Fin n → K)) (i : Fin n) : MvPolynomial (Fin n) K :=
  s3f6aLinearForm (e (Pi.single i 1))

noncomputable def s3f6aSubstBackward {K : Type*} [Field K] {n : ℕ}
    (e : (Fin n → K) ≃ₗ[K] (Fin n → K)) (i : Fin n) : MvPolynomial (Fin n) K :=
  s3f6aLinearForm (e.symm (Pi.single i 1))

theorem s3f6a_subst_comp {K : Type*} [Field K] {n : ℕ}
    (e : (Fin n → K) ≃ₗ[K] (Fin n → K)) (i : Fin n) :
    MvPolynomial.aeval (s3f6aSubstForward e) (s3f6aSubstBackward e i) =
      MvPolynomial.X i := by
  change MvPolynomial.aeval (s3f6aSubstForward e)
    (s3f6aLinearForm (e.symm (Pi.single i 1))) = _
  change MvPolynomial.aeval (fun j => s3f6aLinearForm (e (Pi.single j 1)))
    (s3f6aLinearForm (e.symm (Pi.single i 1))) = _
  rw [s3f6a_aeval_linearForm]
  have h := s3f6a_linearForm_equiv e (e.symm (Pi.single i 1))
  calc
    (∑ j, algebraMap K (MvPolynomial (Fin n) K)
        (e.symm (Pi.single i 1) j) * s3f6aLinearForm (e (Pi.single j 1))) =
        ∑ j, MvPolynomial.C (e.symm (Pi.single i 1) j) *
          s3f6aLinearForm (e (Pi.single j 1)) := by simp
    _ = s3f6aLinearForm (e (e.symm (Pi.single i 1))) := h.symm
    _ = MvPolynomial.X i := by
      simp [s3f6aLinearForm, Pi.single_apply]

noncomputable def s3f6aSubstEquiv {K : Type*} [Field K] {n : ℕ}
    (e : (Fin n → K) ≃ₗ[K] (Fin n → K)) :
    MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K :=
  AlgEquiv.ofAlgHom (MvPolynomial.aeval (s3f6aSubstForward e))
    (MvPolynomial.aeval (s3f6aSubstBackward e))
    (by
      apply MvPolynomial.algHom_ext
      intro i
      simpa only [AlgHom.comp_apply, MvPolynomial.aeval_X, AlgHom.id_apply] using
        s3f6a_subst_comp e i)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      have hF : s3f6aSubstForward e.symm = s3f6aSubstBackward e := rfl
      have hB : s3f6aSubstBackward e.symm = s3f6aSubstForward e := rfl
      simpa only [AlgHom.comp_apply, MvPolynomial.aeval_X, AlgHom.id_apply, hF, hB] using
        s3f6a_subst_comp e.symm i)

/-- Extend a change of variables on `Fin (l - 1)` by fixing variable zero. -/
noncomputable def s3f6aBlockEquiv {K : Type*} [Field K] (l : ℕ) (hl : 0 < l)
    (e : (Fin (l - 1) → K) ≃ₗ[K] (Fin (l - 1) → K)) :
    (Fin l → K) ≃ₗ[K] (Fin l → K) := by
  let h : (l - 1) + 1 = l := Nat.sub_add_cancel (Nat.succ_le_iff.mpr hl)
  let q : Fin l ≃ Option (Fin (l - 1)) :=
    (Fin.castOrderIso h.symm).toEquiv.trans (finSuccEquiv (l - 1))
  let eFun : (Fin l → K) ≃ₗ[K] (Option (Fin (l - 1)) → K) :=
    (LinearEquiv.funCongrLeft K K q).symm
  let eSplit : (Option (Fin (l - 1)) → K) ≃ₗ[K]
      K × (Fin (l - 1) → K) := LinearEquiv.piOptionEquivProd K
  exact eFun.trans (eSplit.trans ((LinearEquiv.prodCongr (LinearEquiv.refl K K) e).trans
    (eSplit.symm.trans eFun.symm)))

theorem s3f6aBlockEquiv_zero {K : Type*} [Field K] (l : ℕ) (hl : 0 < l)
    (e : (Fin (l - 1) → K) ≃ₗ[K] (Fin (l - 1) → K)) (x : Fin l → K) :
    s3f6aBlockEquiv l hl e x ⟨0, hl⟩ = x ⟨0, hl⟩ := by
  classical
  simp [s3f6aBlockEquiv, LinearEquiv.trans_apply,
    LinearEquiv.piOptionEquivProd, Equiv.piOptionEquivProd,
    LinearEquiv.funCongrLeft, finSuccEquiv, finSuccEquiv']
  apply congrArg x
  apply Fin.ext
  rfl

theorem s3f6aBlockEquiv_succ {K : Type*} [Field K] (l : ℕ) (hl : 0 < l)
    (e : (Fin (l - 1) → K) ≃ₗ[K] (Fin (l - 1) → K)) (x : Fin l → K)
    (i : Fin (l - 1)) :
    s3f6aBlockEquiv l hl e x
        (Fin.cast (Nat.sub_add_cancel (Nat.succ_le_iff.mpr hl)) i.succ) =
      e (fun j => x (Fin.cast (Nat.sub_add_cancel (Nat.succ_le_iff.mpr hl)) j.succ)) i := by
  classical
  simp [s3f6aBlockEquiv, LinearEquiv.trans_apply,
    LinearEquiv.piOptionEquivProd, Equiv.piOptionEquivProd,
    LinearEquiv.funCongrLeft, finSuccEquiv, finSuccEquiv', Fin.zero_succAbove]

/-- The transpose action on coefficient vectors corresponding to a substitution automorphism. -/
noncomputable def s3f6aTransposeEquiv {K : Type*} [Field K] {n : ℕ}
    (e : (Fin n → K) ≃ₗ[K] (Fin n → K)) :
    (Fin n → K) ≃ₗ[K] (Fin n → K) := by
  let b := Pi.basisFun K (Fin n)
  let A := LinearMap.toMatrix b b e.toLinearMap
  have hA : IsUnit A.det := LinearEquiv.isUnit_det e b b
  have hAt : IsUnit A.transpose.det := by simpa [Matrix.det_transpose] using hA
  exact A.transpose.toLinearEquiv b hAt

theorem s3f6a_transpose_involutive {K : Type*} [Field K] {n : ℕ}
    (e : (Fin n → K) ≃ₗ[K] (Fin n → K)) (x : Fin n → K) :
    s3f6aTransposeEquiv (s3f6aTransposeEquiv e) x = e x := by
  classical
  let b := Pi.basisFun K (Fin n)
  let A := LinearMap.toMatrix b b e.toLinearMap
  have hA : IsUnit A.det := LinearEquiv.isUnit_det e b b
  have hAt : IsUnit A.transpose.det := by simpa [Matrix.det_transpose] using hA
  have h1 : (s3f6aTransposeEquiv e).toLinearMap = Matrix.toLin b b A.transpose := by
    change Matrix.toLin b b A.transpose = Matrix.toLin b b A.transpose
    rfl
  have hmat : LinearMap.toMatrix b b (s3f6aTransposeEquiv e).toLinearMap = A.transpose := by
    rw [h1, LinearMap.toMatrix_toLin]
  have h2 : (s3f6aTransposeEquiv (s3f6aTransposeEquiv e)).toLinearMap =
      Matrix.toLin b b A.transpose.transpose := by
    change Matrix.toLin b b
      (LinearMap.toMatrix b b (s3f6aTransposeEquiv e).toLinearMap).transpose =
        Matrix.toLin b b A.transpose.transpose
    rw [hmat]
  change (s3f6aTransposeEquiv (s3f6aTransposeEquiv e)).toLinearMap x = e.toLinearMap x
  rw [h2]
  rw [Matrix.transpose_transpose]
  change Matrix.toLin b b (LinearMap.toMatrix b b e.toLinearMap) x = e x
  rw [Matrix.toLin_toMatrix]
  rfl

theorem s3f6a_subst_eval_var {K : Type*} [Field K] {n : ℕ}
    (e : (Fin n → K) ≃ₗ[K] (Fin n → K)) (x : Fin n → K) (i : Fin n) :
    MvPolynomial.aeval x (s3f6aSubstForward e i) =
      s3f6aTransposeEquiv e x i := by
  classical
  let b := Pi.basisFun K (Fin n)
  let A := LinearMap.toMatrix b b e.toLinearMap
  change MvPolynomial.aeval x (s3f6aLinearForm (e (Pi.single i 1))) = _
  rw [s3f6a_aeval_linearForm]
  have hcoeff (j : Fin n) : e (Pi.single i (1 : K)) j = A j i := by
    simp [A, b]
  change (∑ j : Fin n, e (Pi.single i (1 : K)) j * x j) = _
  have hAt : IsUnit A.transpose.det := by
    have hA : IsUnit A.det := LinearEquiv.isUnit_det e b b
    simpa [Matrix.det_transpose] using hA
  change (∑ j : Fin n, e (Pi.single i (1 : K)) j * x j) =
    (A.transpose.toLinearEquiv b hAt) x i
  rw [Matrix.toLinearEquiv_apply, Matrix.toLin_eq_toLin', Matrix.toLin'_apply]
  simp [hcoeff, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]

theorem s3f6a_eval_subst {K : Type*} [Field K] {n : ℕ}
    (e : (Fin n → K) ≃ₗ[K] (Fin n → K)) (x : Fin n → K)
    (p : MvPolynomial (Fin n) K) :
    MvPolynomial.aeval x (s3f6aSubstEquiv e p) =
      MvPolynomial.aeval (s3f6aTransposeEquiv e x) p := by
  have hhom : (MvPolynomial.aeval x).comp (s3f6aSubstEquiv e).toAlgHom =
      MvPolynomial.aeval (s3f6aTransposeEquiv e x) := by
    apply MvPolynomial.algHom_ext
    intro i
    simpa [AlgHom.comp_apply, s3f6aSubstEquiv] using s3f6a_subst_eval_var e x i
  exact congrArg (fun f : MvPolynomial (Fin n) K →ₐ[K] K => f p) hhom

/-- Evaluation after `optionEquivRight` is evaluation at `θ` and the remaining variables. -/
theorem s3f6a_eval_optionEquivRight {Fql : Type*} [Field Fql]
    (l : ℕ) (x : Fin l → RatFunc Fql) (G : MvPolynomial (Option (Fin l)) Fql) :
    MvPolynomial.aeval x
        (MvPolynomial.mapAlgHom (Polynomial.aeval (RatFunc.X : RatFunc Fql))
          ((MvPolynomial.optionEquivRight Fql (Fin l)) G)) =
      MvPolynomial.eval₂ (algebraMap Fql (RatFunc Fql))
        (fun o : Option (Fin l) => o.elim RatFunc.X x) G := by
  let f₁ : MvPolynomial (Fin l) (Polynomial Fql) →ₐ[Fql]
      MvPolynomial (Fin l) (RatFunc Fql) :=
    MvPolynomial.mapAlgHom (Polynomial.aeval (RatFunc.X : RatFunc Fql))
  let f₂ : MvPolynomial (Option (Fin l)) Fql →+* RatFunc Fql :=
    (MvPolynomial.aeval x).toRingHom.comp f₁.toRingHom |>.comp
      (MvPolynomial.optionEquivRight Fql (Fin l)).toRingEquiv.toRingHom
  let f₃ : MvPolynomial (Option (Fin l)) Fql →+* RatFunc Fql :=
    MvPolynomial.eval₂Hom (algebraMap Fql (RatFunc Fql))
      (fun o : Option (Fin l) => o.elim RatFunc.X x)
  have hhom : f₂ = f₃ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [f₂, f₃, f₁]
    · intro o
      cases o with
      | none => simp [f₂, f₃, f₁]
      | some i => simp [f₂, f₃, f₁]
  exact congrArg (fun f : MvPolynomial (Option (Fin l)) Fql →+* RatFunc Fql => f G) hhom

/-- The Moore matrix over `Fql(θ)`, with orientation chosen for polynomial substitution. -/
noncomputable def s3f6aMappedMooreEquiv {Fql : Type*} [Field Fql]
    [Algebra Fq Fql] [FiniteDimensional Fq Fql]
    (l : ℕ) (hl : 0 < l) (hdeg : Module.finrank Fq Fql = l)
    (e : Module.Basis (Fin l) Fq Fql) (he0 : e ⟨0, hl⟩ = 1) :
    (Fin (l - 1) → RatFunc Fql) ≃ₗ[RatFunc Fql] (Fin (l - 1) → RatFunc Fql) := by
  let M := s3f2TwistDifferenceMatrix (Fq := Fq) l hl e
  let R : Matrix (Fin (l - 1)) (Fin (l - 1)) (RatFunc Fql) :=
    fun i j => algebraMap Fql (RatFunc Fql) (M i j)
  have hdetM : M.det ≠ 0 :=
    s3f2_twistDifferenceMatrix_det_ne_zero (Fq := Fq) l hl hdeg e he0
  have hdetR : R.det ≠ 0 := by
    intro hz
    apply hdetM
    have hdet_eq : R.det = algebraMap Fql (RatFunc Fql) M.det := by
      calc
        R.det = (M.map (algebraMap Fql (RatFunc Fql))).det := by
          rfl
        _ = algebraMap Fql (RatFunc Fql) M.det := (RingHom.map_det _ _).symm
    have hz' : algebraMap Fql (RatFunc Fql) M.det =
        algebraMap Fql (RatFunc Fql) 0 := by simpa [hdet_eq] using hz
    exact (algebraMap Fql (RatFunc Fql)).injective hz'
  exact R.toLinearEquiv (Pi.basisFun (RatFunc Fql) (Fin (l - 1)))
    (isUnit_iff_ne_zero.mpr hdetR)

/-- Put `G(θ,Z₀,…,Zₗ₋₁)` in the rational-function coefficient polynomial ring. -/
noncomputable def s3f6aPolyToRatFunc {Fql : Type*} [Field Fql] :
    Polynomial Fql →ₐ[Fql] RatFunc Fql :=
  Polynomial.aeval (RatFunc.X : RatFunc Fql)

theorem s3f6a_mapAlgHom_injective {R A B ι : Type*} [CommSemiring R]
    [CommSemiring A] [CommSemiring B] [Algebra R A] [Algebra R B]
    (f : A →ₐ[R] B) (hf : Function.Injective f) :
    Function.Injective (MvPolynomial.mapAlgHom f : MvPolynomial ι A →ₐ[R]
      MvPolynomial ι B) := by
  intro p q hpq
  exact MvPolynomial.map_injective f.toRingHom hf hpq

noncomputable def s3f6aMapOptionPolynomial {Fql : Type*} [Field Fql]
    (l : ℕ) (G : MvPolynomial (Option (Fin l)) Fql) :
    MvPolynomial (Fin l) (RatFunc Fql) :=
  MvPolynomial.mapAlgHom (s3f6aPolyToRatFunc (Fql := Fql))
    ((MvPolynomial.optionEquivRight Fql (Fin l)) G)

/-- Apply the Moore change to all non-derivative variables, fixing the derivative variable. -/
noncomputable def s3f6aCollisionTransform {Fql : Type*} [Field Fql]
    [Algebra Fq Fql] [FiniteDimensional Fq Fql]
    (l : ℕ) (hl : 0 < l) (hdeg : Module.finrank Fq Fql = l)
    (e : Module.Basis (Fin l) Fq Fql) (he0 : e ⟨0, hl⟩ = 1)
    (G : MvPolynomial (Option (Fin l)) Fql) : MvPolynomial (Fin l) (RatFunc Fql) :=
  s3f6aSubstEquiv
    (s3f6aTransposeEquiv
      (s3f6aBlockEquiv l hl (s3f6aMappedMooreEquiv l hl hdeg e he0)))
    (s3f6aMapOptionPolynomial l G)

theorem s3f6aCollisionTransform_eval {Fql : Type*} [Field Fql]
    [Algebra Fq Fql] [FiniteDimensional Fq Fql]
    (l : ℕ) (hl : 0 < l) (hdeg : Module.finrank Fq Fql = l)
    (e : Module.Basis (Fin l) Fq Fql) (he0 : e ⟨0, hl⟩ = 1)
    (G : MvPolynomial (Option (Fin l)) Fql) (x : Fin l → RatFunc Fql) :
    MvPolynomial.aeval x
        (s3f6aCollisionTransform (Fq := Fq) l hl hdeg e he0 G) =
      MvPolynomial.aeval (s3f6aBlockEquiv l hl
        (s3f6aMappedMooreEquiv l hl hdeg e he0) x)
        (s3f6aMapOptionPolynomial l G) := by
  rw [s3f6aCollisionTransform, s3f6a_eval_subst,
    s3f6a_transpose_involutive]

/-- Split off variable zero as the outer polynomial variable. -/
noncomputable def s3f6aSplitAtZero {K : Type*} [Field K]
    (l : ℕ) (hl : 0 < l) (P : MvPolynomial (Fin l) K) :
    Polynomial (MvPolynomial (Fin (l - 1)) K) := by
  let h : (l - 1) + 1 = l := Nat.sub_add_cancel (Nat.succ_le_iff.mpr hl)
  let q : Fin l ≃ Fin ((l - 1) + 1) := (Fin.castOrderIso h.symm).toEquiv
  exact MvPolynomial.finSuccEquiv K (l - 1)
    ((MvPolynomial.renameEquiv K q) P)

theorem s3f6aSplitAtZero_ne_zero {K : Type*} [Field K]
    (l : ℕ) (hl : 0 < l) (P : MvPolynomial (Fin l) K) (hP : P ≠ 0) :
    s3f6aSplitAtZero l hl P ≠ 0 := by
  intro hzero
  apply hP
  let q : Fin l ≃ Fin ((l - 1) + 1) :=
    (Fin.castOrderIso (Nat.sub_add_cancel (Nat.succ_le_iff.mpr hl)).symm).toEquiv
  have hzero' : MvPolynomial.finSuccEquiv K (l - 1)
      ((MvPolynomial.renameEquiv K q) P) = 0 := by
    simpa [s3f6aSplitAtZero, q] using hzero
  have h1 : (MvPolynomial.renameEquiv K q) P = 0 := by
    apply (MvPolynomial.finSuccEquiv K (l - 1)).injective
    simpa using hzero'
  have h2 : P = 0 := by
    apply (MvPolynomial.renameEquiv K q).injective
    simpa using h1
  exact h2

theorem s3f6a_eval_finSucc {K : Type*} [Field K] (n : ℕ)
    (x₀ : K) (u : Fin n → K) (P : MvPolynomial (Fin (n + 1)) K) :
    MvPolynomial.eval (Fin.cases x₀ u) P =
      Polynomial.eval x₀ (Polynomial.map (MvPolynomial.eval₂Hom (RingHom.id K) u)
        ((MvPolynomial.finSuccEquiv K n) P)) := by
  let f₁ : MvPolynomial (Fin (n + 1)) K →+* K :=
    MvPolynomial.eval₂Hom (RingHom.id K) (Fin.cases x₀ u)
  let f₂ : MvPolynomial (Fin (n + 1)) K →+* K :=
    (Polynomial.evalRingHom x₀).comp
      ((Polynomial.mapRingHom (MvPolynomial.eval₂Hom (RingHom.id K) u)).comp
        (MvPolynomial.finSuccEquiv K n).toRingEquiv.toRingHom)
  have hhom : f₁ = f₂ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [f₁, f₂, MvPolynomial.finSuccEquiv]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [f₁, f₂, MvPolynomial.finSuccEquiv_X_zero]
      · simp [f₁, f₂, MvPolynomial.finSuccEquiv_X_succ]
  simpa [f₁, f₂] using congrArg (fun f : MvPolynomial (Fin (n + 1)) K →+* K => f P) hhom

/-- Regroup the coefficient table into the zeroth polynomial and the remaining coordinates. -/
noncomputable def s3f6aTableProductEquiv {v l : ℕ} (hl : 0 < l) :
    (Fin v → Fin l → Fq) ≃
      (Fin v → Fq) × (Fin (l - 1) → Fin v → Fq) := by
  let h : (l - 1) + 1 = l := Nat.sub_add_cancel (Nat.succ_le_iff.mpr hl)
  let q : Fin l ≃ Option (Fin (l - 1)) :=
    (Fin.castOrderIso h.symm).toEquiv.trans (finSuccEquiv (l - 1))
  exact (Equiv.piComm (fun _ _ => Fq)).trans
    ((Equiv.piCongrLeft' (fun _ : Fin l => Fin v → Fq) q).trans
      (Equiv.piOptionEquivProd))

noncomputable def s3f6aTableOfPair {v l : ℕ} (hl : 0 < l)
    (b : Fin v → Fq) (u : Fin (l - 1) → Fin v → Fq) : Fin v → Fin l → Fq := by
  let hCast : (l - 1) + 1 = l := Nat.sub_add_cancel (Nat.succ_le_iff.mpr hl)
  let q : Fin l ≃ Option (Fin (l - 1)) :=
    (Fin.castOrderIso hCast.symm).toEquiv.trans (finSuccEquiv (l - 1))
  exact fun n i => (q i).elim (b n) fun j => u j n

theorem s3f6a_tableProductEquiv_tableOfPair {v l : ℕ} (hl : 0 < l)
    (b : Fin v → Fq) (u : Fin (l - 1) → Fin v → Fq) :
    s3f6aTableProductEquiv (Fq := Fq) hl (s3f6aTableOfPair hl b u) = (b, u) := by
  classical
  let hCast : (l - 1) + 1 = l := Nat.sub_add_cancel (Nat.succ_le_iff.mpr hl)
  let q : Fin l ≃ Option (Fin (l - 1)) :=
    (Fin.castOrderIso hCast.symm).toEquiv.trans (finSuccEquiv (l - 1))
  have hzeroCast : Fin.cast hCast (0 : Fin ((l - 1) + 1)) = (⟨0, hl⟩ : Fin l) := by
    apply Fin.ext
    rfl
  have huncastZero : Fin.cast hCast.symm (⟨0, hl⟩ : Fin l) = 0 := by
    apply Fin.ext
    rfl
  have hsuccCast (j : Fin (l - 1)) :
      Fin.cast hCast.symm (Fin.cast hCast j.succ) = j.succ := by
    apply Fin.ext
    rfl
  have hq0 : q ⟨0, hl⟩ = none := by simp [q, hCast, finSuccEquiv, finSuccEquiv']
  have hqS (j : Fin (l - 1)) :
      q (Fin.cast hCast j.succ) = some j := by
    simp [q, hCast, finSuccEquiv, finSuccEquiv', Fin.zero_succAbove]
  apply Prod.ext
  · funext n
    change (Fin.cons (α := fun _ : Fin ((l - 1) + 1) => Option (Fin (l - 1)) )
      none (fun i : Fin (l - 1) => some i)
      (Fin.cast hCast.symm (⟨0, hl⟩ : Fin l))).elim
      (b n) (fun j => u j n) = b n
    rw [huncastZero]
    rfl
  · funext j
    funext n
    change (Fin.cons (α := fun _ : Fin ((l - 1) + 1) => Option (Fin (l - 1)))
      none (fun i : Fin (l - 1) => some i) (Fin.cast hCast.symm
      (Fin.cast hCast j.succ))).elim (b n) (fun j => u j n) = u j n
    rw [hsuccCast]
    rfl

theorem s3f6a_tableProductEquiv_symm_zero {v l : ℕ} (hl : 0 < l)
    (b : Fin v → Fq) (u : Fin (l - 1) → Fin v → Fq) (n : Fin v) :
    (s3f6aTableProductEquiv (Fq := Fq) hl).symm (b, u) n ⟨0, hl⟩ = b n := by
  rw [← s3f6a_tableProductEquiv_tableOfPair hl b u]
  simp [s3f6aTableOfPair, finSuccEquiv, finSuccEquiv']

theorem s3f6a_tableProductEquiv_symm_succ {v l : ℕ} (hl : 0 < l)
    (b : Fin v → Fq) (u : Fin (l - 1) → Fin v → Fq) (n : Fin v)
    (j : Fin (l - 1)) :
    (s3f6aTableProductEquiv (Fq := Fq) hl).symm (b, u) n
        (Fin.cast (Nat.sub_add_cancel (Nat.succ_le_iff.mpr hl)) j.succ) = u j n := by
  rw [← s3f6a_tableProductEquiv_tableOfPair hl b u]
  simp [s3f6aTableOfPair, finSuccEquiv, finSuccEquiv', Fin.zero_succAbove]

theorem s3f6aCollisionTransform_ne_zero {Fql : Type*} [Field Fql]
    [Algebra Fq Fql] [FiniteDimensional Fq Fql]
    (l : ℕ) (hl : 0 < l) (hdeg : Module.finrank Fq Fql = l)
    (e : Module.Basis (Fin l) Fq Fql) (he0 : e ⟨0, hl⟩ = 1)
    (G : MvPolynomial (Option (Fin l)) Fql) (hG : G ≠ 0) :
    s3f6aCollisionTransform (Fq := Fq) l hl hdeg e he0 G ≠ 0 := by
  have hφ : Function.Injective (s3f6aPolyToRatFunc (Fql := Fql)) := by
    have heval : (s3f6aPolyToRatFunc (Fql := Fql)).toRingHom =
        algebraMap (Polynomial Fql) (RatFunc Fql) := by
      apply Polynomial.ringHom_ext
      · intro c
        simp [s3f6aPolyToRatFunc]
      · simp [s3f6aPolyToRatFunc]
    intro a b hab
    change (s3f6aPolyToRatFunc (Fql := Fql)).toRingHom a =
      (s3f6aPolyToRatFunc (Fql := Fql)).toRingHom b at hab
    rw [heval] at hab
    exact IsFractionRing.injective (Polynomial Fql) (RatFunc Fql) hab
  have hmap : Function.Injective (MvPolynomial.mapAlgHom
      (s3f6aPolyToRatFunc (Fql := Fql)) :
      MvPolynomial (Fin l) (Polynomial Fql) →ₐ[Fql]
        MvPolynomial (Fin l) (RatFunc Fql)) :=
    s3f6a_mapAlgHom_injective (ι := Fin l)
      (s3f6aPolyToRatFunc (Fql := Fql)) hφ
  have hbase : s3f6aMapOptionPolynomial l G ≠ 0 := by
    intro hzero
    apply hG
    apply (MvPolynomial.optionEquivRight Fql (Fin l)).injective
    apply hmap
    rw [map_zero, map_zero]
    exact hzero
  intro hzero
  apply hbase
  exact (s3f6aSubstEquiv
    (s3f6aTransposeEquiv
      (s3f6aBlockEquiv l hl (s3f6aMappedMooreEquiv l hl hdeg e he0)))).injective hzero

end CarlitzAxSchanuel

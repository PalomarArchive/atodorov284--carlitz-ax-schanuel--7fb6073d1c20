module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.Route1Collision
public import CarlitzAxSchanuel.MixedRank.Arithmetic.FullCollision
public import CarlitzAxSchanuel.MixedRank.Arithmetic.CollisionDivisibility

@[expose] public section

set_option warningAsError false

set_option maxHeartbeats 2000000

/-!
# Per-prime factor divisibility for full local-jet collision polynomial

Adapts the norm-descent divisibility proof of `CollisionDivisibility.lean` to the full
local-jet collision polynomial `fullCollisionPolyOption` (from `FullCollision.lean` /
`Route1Collision.lean`) and the `hInactive`-free collision equation `inPrime_full_top_collision`
(from `FullLocalCollision.lean`).

Main theorem: `g_dvd_evalConj_of_full_collision` — at every unramified prime `P` above a
monic irreducible `π` of degree `N` with degree-`N/l` factor `g` over `Fql`, we get
`g ∣ evalConj l G g` with NO `hInactive` hypothesis.
-/

namespace CarlitzAxSchanuel

open Polynomial CarlitzAxSchanuel.Arithmetic

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- Full-collision analogue of `inPrime_aeval_normalizedCollisionPolynomial`: if the
full-top collision sum vanishes modulo `P`, then the denominator-cleared polynomial
`fullNormalizedCollisionPolynomial` evaluated at the conjugate-factor tuple vanishes
modulo `P`. -/
lemma inPrime_aeval_fullNormalizedCollisionPolynomial
    {Fql K : Type*} [Field Fql] [Fintype Fql] [Field K]
    [Algebra (RatFunc Fql) K] [Algebra Fql K] [IsScalarTower Fql (RatFunc Fql) K]
    [Algebra (Polynomial Fql) K] [IsScalarTower (Polynomial Fql) (RatFunc Fql) K]
    [Algebra Fq Fql] [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    [Algebra (RatFunc Fq) K] [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (p m l N : ℕ) [Fact p.Prime] [CharP K p]
    (hl : 0 < l) (hfinrank : Module.finrank Fq Fql = l) (hlN : l ∣ N) (hN : 0 < N)
    {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (hRpos : ∀ r ∈ R, 0 < r) (hrlR : ∀ r ∈ R, r ∣ l) (hRdvd : ∀ r ∈ R, r ∣ N)
    (Jc : ℕ → ℕ → ℕ → K)
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π) (hd : π.natDegree = N)
    (hPπ : P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π})
    {g : Fql[X]} (hgirr : Irreducible g) (hgmonic : g.Monic)
    (hgdeg : g.natDegree = N / l) (hgdvd : g ∣ π.map (algebraMap Fq Fql))
    (hθeq : algebraMap (Polynomial Fql) K Polynomial.X =
      algebraMap (RatFunc Fq) K RatFunc.X)
    (hFqcompat : ∀ a : Fq, algebraMap Fql K (algebraMap Fq Fql a) =
      algebraMap Fq[X] K (Polynomial.C a))
    (hP_g : ∀ h : Fql[X],
      InPrime P (Polynomial.aeval (algebraMap (RatFunc Fq) K RatFunc.X)
        (h.map (algebraMap Fql K))) ↔ g ∣ h)
    (hJc_int : ∀ x ∈ fullTopSet p m bmax R I Jc, IntegralAt P (Jc x.1 x.2.1 x.2.2))
    (hColl : InPrime P
      (∑ x ∈ fullTopSet p m bmax R I Jc,
        (((algebraMap Fq[X] K (Urank (Fq := Fq) x.1 N))⁻¹) ^ (p ^ m) *
          Jc x.1 x.2.1 x.2.2) ^ (p ^ x.2.1))) :
    InPrime P
      (MvPolynomial.aeval (fun a : Fin l =>
          Polynomial.aeval (algebraMap (RatFunc Fq) K RatFunc.X)
            ((conjEntry (Fq := Fq) l g a).map (algebraMap Fql K)))
        (fullNormalizedCollisionPolynomial (K := K) p m l hl bmax R I Jc)) := by
  classical
  let θK : K := algebraMap (RatFunc Fq) K RatFunc.X
  let z : Fin l → K := fun a =>
    Polynomial.aeval θK ((conjEntry (Fq := Fq) l g a).map (algebraMap Fql K))
  let JT := fullTopSet p m bmax R I Jc
  let D : ℕ × ℕ × ℕ → K := fun y => MvPolynomial.aeval z (collisionDenom p m l hl K y)
  let U : ℕ × ℕ × ℕ → K := fun y =>
    ((algebraMap Fq[X] K (Urank (Fq := Fq) y.1 N)) ^ (p ^ m)) ^ (p ^ y.2.1)
  have hD_sub_U : ∀ y ∈ JT, InPrime P (D y - U y) := by
    intro y hy
    have hyO := ((mem_fullTopSet p m bmax R I Jc).mp hy).1
    have hyR : y.1 ∈ R := ((mem_fullOrderSet p m bmax R I Jc).mp hyO).1
    have h1 := inPrime_aeval_orbitDenom_sub_Urank_pow (Fq := Fq) (Fql := Fql) (K := K)
      p m l N hl hfinrank hlN y.1 (hRpos y.1 hyR) (hrlR y.1 hyR) (hRdvd y.1 hyR)
      hm hi hd P hθeq hFqcompat hgirr hgmonic hgdeg hgdvd hP_g
    let a : K := MvPolynomial.aeval z (orbitDenom K l hl (p ^ m) y.1)
    let b : K := (algebraMap Fq[X] K (Urank (Fq := Fq) y.1 N)) ^ (p ^ m)
    have ha_int : IntegralAt P a :=
      integralAt_aeval_orbitDenom (Fq := Fq) (Fql := Fql) (K := K)
        l hl (p ^ m) y.1 g θK (integralAt_theta P)
        (fun c => integralAt_algebraMap_Fql (Fq := Fq) (Fql := Fql) (K := K) hFqcompat P c)
    have hb_int : IntegralAt P b :=
      integralAt_pow (integralAt_of_mem
        (algebraMap Fq[X] (integralClosure Fq[X] K) (Urank (Fq := Fq) y.1 N))) _
    have hD_eq : D y = a ^ (p ^ y.2.1) := by
      dsimp only [D, collisionDenom, a]
      rw [map_pow]
    rw [hD_eq]
    have hpow_sub : a ^ (p ^ y.2.1) - b ^ (p ^ y.2.1) =
        (a - b) * ∑ k ∈ Finset.range (p ^ y.2.1), a ^ k * b ^ (p ^ y.2.1 - 1 - k) := by
      have hqpos : 0 < p ^ y.2.1 := pow_pos (Fact.out : p.Prime).pos _
      obtain ⟨q', hq'⟩ : ∃ q', p ^ y.2.1 = q' + 1 := ⟨p ^ y.2.1 - 1, by omega⟩
      conv_lhs => rw [hq']
      conv_rhs => rw [hq']
      rw [← geom_sum₂_mul, mul_comm]
    rw [hpow_sub]
    have hgeom_int : IntegralAt P
        (∑ k ∈ Finset.range (p ^ y.2.1), a ^ k * b ^ (p ^ y.2.1 - 1 - k)) :=
      integralAt_sum' _ _ fun k _ =>
        integralAt_mul (integralAt_pow ha_int k) (integralAt_pow hb_int _)
    simpa only [mul_comm] using inPrime_mul_left hgeom_int h1
  have hD_int : ∀ y ∈ JT, IntegralAt P (D y) := by
    intro y hy
    have hsub : IntegralAt P (D y - U y) := integralAt_of_inPrime (hD_sub_U y hy)
    have hU : IntegralAt P (U y) :=
      integralAt_pow (integralAt_pow (integralAt_of_mem
        (algebraMap Fq[X] (integralClosure Fq[X] K) (Urank (Fq := Fq) y.1 N))) _) _
    have := integralAt_add hsub hU
    rwa [sub_add_cancel] at this
  have hU_not_P : ∀ y ∈ JT, ¬ InPrime P (U y) := by
    intro y hy
    have hyO := ((mem_fullTopSet p m bmax R I Jc).mp hy).1
    have hyR : y.1 ∈ R := ((mem_fullOrderSet p m bmax R I Jc).mp hyO).1
    have hnot_mem := algebraMap_Urank_not_mem (Fq := Fq) (K := K) N hN hm hi hd P hPπ
      y.1 (hRpos y.1 hyR) (hRdvd y.1 hyR)
    have hnot_base := not_inPrime_of_not_mem _ hnot_mem
    have h1 := not_inPrime_pow_of_not_inPrime
      (integralAt_of_mem (algebraMap Fq[X] (integralClosure Fq[X] K) (Urank (Fq := Fq) y.1 N)))
      hnot_base (p ^ m)
    exact not_inPrime_pow_of_not_inPrime
      (integralAt_pow (integralAt_of_mem
        (algebraMap Fq[X] (integralClosure Fq[X] K) (Urank (Fq := Fq) y.1 N))) _)
      h1 (p ^ y.2.1)
  have hD_ne : ∀ y ∈ JT, D y ≠ 0 := by
    intro y hy h0
    have hU_inP : InPrime P (U y) := by
      have h := inPrime_sub' (inPrime_of_mem 0 P.zero_mem) (hD_sub_U y hy)
      have heq : (0 : K) - (D y - U y) = U y := by rw [h0]; ring
      change InPrime P ((0 : K) - (D y - U y)) at h
      rwa [heq] at h
    exact hU_not_P y hy hU_inP
  have hU_ne : ∀ y ∈ JT, U y ≠ 0 := fun y hy h0 =>
    hU_not_P y hy (by rw [h0]; exact inPrime_of_mem 0 P.zero_mem)
  have hU_inv_int : ∀ y ∈ JT, IntegralAt P (U y)⁻¹ := fun y hy =>
    integralAt_inv_of_not_inPrime
      (integralAt_pow (integralAt_pow (integralAt_of_mem
        (algebraMap Fq[X] (integralClosure Fq[X] K) (Urank (Fq := Fq) y.1 N))) _) _)
      (hU_not_P y hy)
  have hD_inv_int : ∀ y ∈ JT, IntegralAt P (D y)⁻¹ := by
    intro y hy
    have hD_not_P : ¬ InPrime P (D y) := by
      intro hDP
      have h := inPrime_sub' hDP (hD_sub_U y hy)
      have heq : D y - (D y - U y) = U y := by ring
      rw [heq] at h
      exact hU_not_P y hy h
    exact integralAt_inv_of_not_inPrime (hD_int y hy) hD_not_P
  -- Show the difference between the `D`-sum and the `U`-sum is in `P`.
  have hsum_diff : InPrime P
      ((∑ x ∈ JT, (Jc x.1 x.2.1 x.2.2) ^ (p ^ x.2.1) / D x) -
       (∑ x ∈ JT, (((algebraMap Fq[X] K (Urank (Fq := Fq) x.1 N))⁻¹) ^ (p ^ m) *
          Jc x.1 x.2.1 x.2.2) ^ (p ^ x.2.1))) := by
    rw [← Finset.sum_sub_distrib]
    refine inPrime_sum' _ _ fun x hx => ?_
    have hterm_eq : (((algebraMap Fq[X] K (Urank (Fq := Fq) x.1 N))⁻¹) ^ (p ^ m) *
          Jc x.1 x.2.1 x.2.2) ^ (p ^ x.2.1) =
        (Jc x.1 x.2.1 x.2.2) ^ (p ^ x.2.1) / U x := by
      dsimp only [U]
      rw [mul_pow, inv_pow, inv_pow, div_eq_mul_inv, mul_comm]
    rw [hterm_eq]
    have hdiff_eq : (Jc x.1 x.2.1 x.2.2) ^ (p ^ x.2.1) / D x -
        (Jc x.1 x.2.1 x.2.2) ^ (p ^ x.2.1) / U x =
        -((Jc x.1 x.2.1 x.2.2) ^ (p ^ x.2.1) * (D x)⁻¹ * (U x)⁻¹) * (D x - U x) := by
      have hDx := hD_ne x hx
      have hUx := hU_ne x hx
      field_simp [hDx, hUx]
      ring
    rw [hdiff_eq]
    have hfac_int : IntegralAt P
        (-((Jc x.1 x.2.1 x.2.2) ^ (p ^ x.2.1) * (D x)⁻¹ * (U x)⁻¹)) := by
      have h1 : IntegralAt P ((Jc x.1 x.2.1 x.2.2) ^ (p ^ x.2.1) * (D x)⁻¹ * (U x)⁻¹) :=
        integralAt_mul (integralAt_mul (integralAt_pow (hJc_int x hx) _) (hD_inv_int x hx))
          (hU_inv_int x hx)
      have hneg := integralAt_mul (integralAt_of_mem (P := P) (-1)) h1
      simpa using hneg
    simpa only [mul_comm] using inPrime_mul_left hfac_int (hD_sub_U x hx)
  have hDsum_inP : InPrime P (∑ x ∈ JT, (Jc x.1 x.2.1 x.2.2) ^ (p ^ x.2.1) / D x) := by
    have h := inPrime_add hsum_diff hColl
    simpa only [JT, sub_add_cancel] using h
  have hclear := aeval_fullNormalizedCollisionPolynomial (K := K) p m l hl bmax R I Jc z hD_ne
  rw [show MvPolynomial.aeval z
      (fullNormalizedCollisionPolynomial (K := K) p m l hl bmax R I Jc) =
      (∏ y ∈ JT, D y) * ∑ x ∈ JT, (Jc x.1 x.2.1 x.2.2) ^ (p ^ x.2.1) / D x from hclear]
  exact inPrime_mul_left (integralAt_prod' JT D hD_int) hDsum_inP

/-- Full-collision analogue of `dvd_evalConj_of_inPrime_aeval` (no `hInactive`). -/
theorem dvd_evalConj_of_inPrime_aeval_full
    {Fql K : Type*} [Field Fql] [Field K]
    [Algebra (RatFunc Fql) K] [Algebra Fql K] [IsScalarTower Fql (RatFunc Fql) K]
    [Algebra (Polynomial Fql) K] [IsScalarTower (Polynomial Fql) (RatFunc Fql) K]
    [FiniteDimensional (RatFunc Fql) K] [IsGalois (RatFunc Fql) K]
    [Fintype (K ≃ₐ[RatFunc Fql] K)]
    [Algebra (RatFunc Fq) K] [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    [Algebra Fq Fql] [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    (p m l : ℕ) [Fact p.Prime] (hl : 0 < l)
    {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (Jc : ℕ → ℕ → ℕ → K)
    (d : Polynomial Fql) (G' : MvPolynomial (Option (Fin l)) (Polynomial Fql))
    (G : MvPolynomial (Option (Fin l)) Fql)
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (g : Fql[X])
    (hGdecomp : G = clearedNormPolynomial (Fql := Fql) l G')
    (hnorm : MvPolynomial.map (algebraMap (Polynomial Fql) K) G' =
      ∏ τ : K ≃ₐ[RatFunc Fql] K,
        MvPolynomial.C (algebraMap (Polynomial Fql) K d) *
          MvPolynomial.map (τ : K →+* K)
            (fullCollisionPolyOption (K := K) p m l hl bmax R I Jc))
    (hno : ∀ μ : Option (Fin l) →₀ ℕ, μ none ≠ 0 → G'.coeff μ = 0)
    (hθeq : algebraMap (Polynomial Fql) K Polynomial.X =
      algebraMap (RatFunc Fq) K RatFunc.X)
    (hdint : IntegralAt P (algebraMap (Polynomial Fql) K d))
    (hEvalP : InPrime P
      (MvPolynomial.aeval
        (fun o : Option (Fin l) => match o with
          | none => algebraMap (RatFunc Fq) K RatFunc.X
          | some a => Polynomial.aeval (algebraMap (RatFunc Fq) K RatFunc.X)
              ((conjEntry (Fq := Fq) l g a).map (algebraMap Fql K)))
        (fullCollisionPolyOption (K := K) p m l hl bmax R I Jc)))
    (hfacint : ∀ τ : K ≃ₐ[RatFunc Fql] K,
      IntegralAt P (algebraMap (Polynomial Fql) K d *
        τ (MvPolynomial.aeval
          (fun o : Option (Fin l) => match o with
            | none => algebraMap (RatFunc Fq) K RatFunc.X
            | some a => Polynomial.aeval (algebraMap (RatFunc Fq) K RatFunc.X)
                ((conjEntry (Fq := Fq) l g a).map (algebraMap Fql K)))
          (fullCollisionPolyOption (K := K) p m l hl bmax R I Jc))))
    (hcomap_g : ∀ h : Fql[X],
      InPrime P (Polynomial.aeval (algebraMap (RatFunc Fq) K RatFunc.X)
        (h.map (algebraMap Fql K))) → g ∣ h) :
    g ∣ evalConj (Fq := Fq) l G g := by
  classical
  set θK : K := algebraMap (RatFunc Fq) K RatFunc.X with hθKdef
  set z : Fin l → K := fun a => Polynomial.aeval θK
    ((conjEntry (Fq := Fq) l g a).map (algebraMap Fql K)) with hzdef
  set tup : Option (Fin l) → K := fun o =>
    match o with | none => θK | some a => z a with htupdef
  let Gs : MvPolynomial (Option (Fin l)) K :=
    fullCollisionPolyOption (K := K) p m l hl bmax R I Jc
  have hθfix : ∀ τ : K ≃ₐ[RatFunc Fql] K, τ θK = θK := by
    intro τ
    have hA : algebraMap (Polynomial Fql) K Polynomial.X = θK := by rw [hθKdef]; exact hθeq
    have hB : algebraMap (Polynomial Fql) K Polynomial.X =
        algebraMap (RatFunc Fql) K RatFunc.X := by
      rw [IsScalarTower.algebraMap_apply (Polynomial Fql) (RatFunc Fql) K]; rfl
    rw [hA.symm.trans hB]; exact τ.commutes _
  have htupfix : ∀ τ : K ≃ₐ[RatFunc Fql] K, ∀ o, τ (tup o) = tup o := by
    intro τ o; cases o with
    | none => simp only [tup]; exact hθfix τ
    | some a =>
      simp only [tup, z]
      exact algEquiv_fix_polynomial_aeval τ θK (hθfix τ) (conjEntry (Fq := Fq) l g a)
  have hmap_eval : MvPolynomial.aeval tup
      (MvPolynomial.map (algebraMap (Polynomial Fql) K) G') =
      ∏ τ : K ≃ₐ[RatFunc Fql] K,
        (algebraMap (Polynomial Fql) K d) * τ (MvPolynomial.aeval tup Gs) := by
    rw [hnorm]
    have hprod : ∀ s : Finset (K ≃ₐ[RatFunc Fql] K),
        (MvPolynomial.aeval tup)
            (∏ τ ∈ s, MvPolynomial.C (algebraMap (Polynomial Fql) K d) *
              MvPolynomial.map (τ : K →+* K) Gs) =
          ∏ τ ∈ s, (algebraMap (Polynomial Fql) K d) * τ (MvPolynomial.aeval tup Gs) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, map_mul, ih, map_mul,
            MvPolynomial.aeval_C, aeval_map_algEquiv_fix (Fql := Fql) l a tup (htupfix a) Gs]
        simp only [Algebra.algebraMap_self_apply]
    exact hprod Finset.univ
  have hprodint : InPrime P
      (∏ τ : K ≃ₐ[RatFunc Fql] K,
        (algebraMap (Polynomial Fql) K d) * τ (MvPolynomial.aeval tup Gs)) := by
    let f : (K ≃ₐ[RatFunc Fql] K) → K := fun τ =>
      algebraMap (Polynomial Fql) K d * τ (MvPolynomial.aeval tup Gs)
    have h1 : InPrime P (f 1) := by
      simp only [f, AlgEquiv.one_apply]
      exact inPrime_mul_left hdint hEvalP
    have hrest : IntegralAt P (∏ τ ∈ Finset.univ.erase (1 : K ≃ₐ[RatFunc Fql] K), f τ) :=
      Finset.prod_induction f (IntegralAt P) (fun x y hx hy => integralAt_mul hx hy)
        integralAt_one (fun τ _ => hfacint τ)
    have h2' : InPrime P (f 1 * ∏ τ ∈ Finset.univ.erase (1 : K ≃ₐ[RatFunc Fql] K), f τ) := by
      simpa only [mul_comm] using inPrime_mul_left hrest h1
    rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ (1 : K ≃ₐ[RatFunc Fql] K))]
    exact h2'
  have hLeftP : InPrime P
      (MvPolynomial.aeval tup (MvPolynomial.map (algebraMap (Polynomial Fql) K) G')) := by
    rw [hmap_eval]; exact hprodint
  let α : Polynomial Fql →+* K := algebraMap (Polynomial Fql) K
  let φ : Polynomial Fql →+* K := Polynomial.eval₂RingHom (algebraMap Fql K) θK
  have hαφ : α = φ := by
    apply Polynomial.ringHom_ext
    · intro c
      change algebraMap (Polynomial Fql) K (algebraMap Fql (Polynomial Fql) c) =
        Polynomial.eval₂ (algebraMap Fql K) θK (Polynomial.C c)
      rw [IsScalarTower.algebraMap_apply (Polynomial Fql) (RatFunc Fql) K,
          ← IsScalarTower.algebraMap_apply Fql (Polynomial Fql) (RatFunc Fql) c,
          ← IsScalarTower.algebraMap_apply Fql (RatFunc Fql) K c, Polynomial.eval₂_C]
    · change algebraMap (Polynomial Fql) K Polynomial.X =
        Polynomial.eval₂ (algebraMap Fql K) θK Polynomial.X
      rw [hθeq]; simp [Polynomial.eval₂_X, hθKdef]
  have hleft_eq :
      MvPolynomial.aeval tup (MvPolynomial.map (algebraMap (Polynomial Fql) K) G') =
        Polynomial.aeval θK ((evalConj (Fq := Fq) l G g).map (algebraMap Fql K)) := by
    rw [show MvPolynomial.map (algebraMap (Polynomial Fql) K) = MvPolynomial.map α from rfl,
        aeval_map_eq_eval₂Hom α tup G', hαφ]
    let P0 : MvPolynomial (Fin l) (Polynomial Fql) :=
      MvPolynomial.killCompl (Option.some_injective (Fin l)) G'
    have hP0 : MvPolynomial.eval₂Hom φ z P0 = MvPolynomial.eval₂Hom φ tup G' := by
      convert eval₂Hom_killCompl_eq_of_noNone (Fql := Fql) (K := K) l G' hno φ θK z
    have hE : MvPolynomial.eval₂Hom (algebraMap Fql K) tup
        ((MvPolynomial.optionEquivRight Fql (Fin l)).symm P0) =
        MvPolynomial.eval₂Hom φ z P0 := by
      convert eval₂_optionEquivRight_symm (Fql := Fql) (K := K) l P0 θK z
    rw [← hP0, ← hE,
        show (MvPolynomial.optionEquivRight Fql (Fin l)).symm P0 =
          clearedNormPolynomial (Fql := Fql) l G' from rfl,
        ← hGdecomp,
        polynomial_aeval_map_evalConj (Fq := Fq) (Fql := Fql) (K := K) l G g θK]
    rfl
  exact hcomap_g (evalConj (Fq := Fq) l G g) (by rwa [← hleft_eq])

/-- **Main theorem.** Per-prime factor divisibility `g ∣ evalConj l G g` for the
full local-jet collision polynomial `fullCollisionPolyOption`, with NO `hInactive`
hypothesis. -/
theorem g_dvd_evalConj_of_full_collision
    {Fql K : Type*} [Field Fql] [Fintype Fql] [Field K]
    [Algebra (RatFunc Fql) K] [Algebra Fql K] [IsScalarTower Fql (RatFunc Fql) K]
    [Algebra (Polynomial Fql) K] [IsScalarTower (Polynomial Fql) (RatFunc Fql) K]
    [FiniteDimensional (RatFunc Fql) K] [IsGalois (RatFunc Fql) K]
    [Fintype (K ≃ₐ[RatFunc Fql] K)]
    [Algebra (RatFunc Fq) K] [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    [Algebra Fq Fql] [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    (p m l N : ℕ) [Fact p.Prime] [CharP K p]
    (hl : 0 < l) (hfinrank : Module.finrank Fq Fql = l) (hlN : l ∣ N) (hN : 0 < N)
    {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (hRpos : ∀ r ∈ R, 0 < r) (hrlR : ∀ r ∈ R, r ∣ l) (hRdvd : ∀ r ∈ R, r ∣ N)
    (Jc : ℕ → ℕ → ℕ → K)
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π) (hd : π.natDegree = N)
    (hPπ : P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π})
    {g : Fql[X]} (hgirr : Irreducible g) (hgmonic : g.Monic)
    (hgdeg : g.natDegree = N / l) (hgdvd : g ∣ π.map (algebraMap Fq Fql))
    (d : Polynomial Fql) (G' : MvPolynomial (Option (Fin l)) (Polynomial Fql))
    (G : MvPolynomial (Option (Fin l)) Fql)
    (hGdecomp : G = clearedNormPolynomial (Fql := Fql) l G')
    (hnorm : MvPolynomial.map (algebraMap (Polynomial Fql) K) G' =
      ∏ τ : K ≃ₐ[RatFunc Fql] K,
        MvPolynomial.C (algebraMap (Polynomial Fql) K d) *
          MvPolynomial.map (τ : K →+* K)
            (fullCollisionPolyOption (K := K) p m l hl bmax R I Jc))
    (hcoeff_int : ∀ (τ : K ≃ₐ[RatFunc Fql] K) (μ : Option (Fin l) →₀ ℕ),
      IsIntegral (Polynomial Fql)
        (algebraMap (Polynomial Fql) K d * τ (
          (fullCollisionPolyOption (K := K) p m l hl bmax R I Jc).coeff μ)))
    (hθeq : algebraMap (Polynomial Fql) K Polynomial.X =
      algebraMap (RatFunc Fq) K RatFunc.X)
    (hFqcompat : ∀ a : Fq, algebraMap Fql K (algebraMap Fq Fql a) =
      algebraMap Fq[X] K (Polynomial.C a))
    (hP_g : ∀ h : Fql[X],
      InPrime P (Polynomial.aeval (algebraMap (RatFunc Fq) K RatFunc.X)
        (h.map (algebraMap Fql K))) ↔ g ∣ h)
    (hJc_int : ∀ x ∈ fullTopSet p m bmax R I Jc, IntegralAt P (Jc x.1 x.2.1 x.2.2))
    (hColl : InPrime P
      (∑ x ∈ fullTopSet p m bmax R I Jc,
        (((algebraMap Fq[X] K (Urank (Fq := Fq) x.1 N))⁻¹) ^ (p ^ m) *
          Jc x.1 x.2.1 x.2.2) ^ (p ^ x.2.1))) :
    g ∣ evalConj (Fq := Fq) l G g := by
  classical
  let Gs : MvPolynomial (Option (Fin l)) K :=
    fullCollisionPolyOption (K := K) p m l hl bmax R I Jc
  let tup : Option (Fin l) → K := fun o =>
    match o with
    | none => algebraMap (RatFunc Fq) K RatFunc.X
    | some a => Polynomial.aeval (algebraMap (RatFunc Fq) K RatFunc.X)
        ((conjEntry (Fq := Fq) l g a).map (algebraMap Fql K))
  have hno_gs : ∀ μ : Option (Fin l) →₀ ℕ, μ none ≠ 0 → Gs.coeff μ = 0 := by
    intro μ hμ
    dsimp only [Gs, fullCollisionPolyOption]
    exact noNone_rename_some (fullNormalizedCollisionPolynomial (K := K) p m l hl bmax R I Jc) μ hμ
  have hno : ∀ μ : Option (Fin l) →₀ ℕ, μ none ≠ 0 → G'.coeff μ = 0 :=
    noNone_coeff_of_norm_eq (Fql := Fql) (K := K) (l := l) d G' Gs hno_gs hnorm
  have hEvalP : InPrime P (MvPolynomial.aeval tup Gs) := by
    have hren : MvPolynomial.aeval tup Gs =
        MvPolynomial.aeval (fun a : Fin l => tup (some a))
          (fullNormalizedCollisionPolynomial (K := K) p m l hl bmax R I Jc) := by
      dsimp only [Gs, fullNormalizedCollisionPolynomial, fullCollisionPolyOption]
      exact aeval_rename_some_option (fun a : Fin l => tup (some a)) (tup none) _
    rw [hren]
    exact inPrime_aeval_fullNormalizedCollisionPolynomial (n := n) p m l N hl hfinrank hlN hN
      bmax R I hRpos hrlR hRdvd Jc P hm hi hd hPπ hgirr hgmonic hgdeg hgdvd hθeq hFqcompat hP_g
      hJc_int hColl
  have hdint : IntegralAt P (algebraMap (Polynomial Fql) K d) :=
    integralAt_of_isIntegral_poly_Fql (Fql := Fql) (K := K) (P := P) hFqcompat hθeq
      (isIntegral_algebraMap (R := Polynomial Fql) (A := K) (x := d))
  have hfacint : ∀ τ : K ≃ₐ[RatFunc Fql] K,
      IntegralAt P (algebraMap (Polynomial Fql) K d * τ (MvPolynomial.aeval tup Gs)) := by
    intro τ
    exact integralAt_norm_factor_aeval (Fql := Fql) (K := K) (Fq := Fq)
      hθeq hFqcompat P d Gs hcoeff_int τ
  exact dvd_evalConj_of_inPrime_aeval_full (n := n) p m l hl bmax R I Jc d G' G P g hGdecomp hnorm hno
    hθeq hdint hEvalP hfacint (fun h hh => (hP_g h).mp hh)

end CarlitzAxSchanuel

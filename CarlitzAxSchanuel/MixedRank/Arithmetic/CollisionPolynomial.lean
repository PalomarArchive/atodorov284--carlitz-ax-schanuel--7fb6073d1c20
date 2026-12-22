module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.LeadingCollision
public import CarlitzAxSchanuel.MixedRank.Arithmetic.Count
public import CarlitzAxSchanuel.MixedRank.Arithmetic.UrankResidue

@[expose] public section

set_option warningAsError false

set_option maxHeartbeats 2000000

/-!
# Denominator-cleared collision polynomial

From the leading cancellation equation we construct the polynomial
`normalizedCollisionPolynomial` over `K` in the conjugate-factor variables
`Z_0, ..., Z_{l-1}`.  The denominator attached to a triple `(r, i, b)` is the monomial
`(Z_0 * ∏_{r | a, a > 0} Z_a)^{p^m * p^i}`: by this monomial specializes at a
root `λ` of `g` to `(Urank r N)(λ)^{p^m p^i} = π_r'(λ)^{p^m p^i}`.  Clearing the denominators
by multiplying by the product of all denominator monomials yields the collision polynomial.
-/

namespace CarlitzAxSchanuel

open Polynomial CarlitzAxSchanuel.Arithmetic

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- The conjugate-factor monomial `(Z_0 ∏_{r | a, a > 0} Z_a)^e` in `l` variables. -/
noncomputable def orbitDenom (K : Type*) [Field K] (l : ℕ) (hl : 0 < l) (e r : ℕ) :
    MvPolynomial (Fin l) K :=
  (MvPolynomial.X (⟨0, hl⟩ : Fin l) *
    ∏ a ∈ (Finset.univ : Finset (Fin l)).filter (fun a => r ∣ a.1 ∧ a.1 ≠ 0),
      MvPolynomial.X a) ^ e

/-- The denominator `(Z_0 ∏_{r | a, a > 0} Z_a)^{p^m p^i}` attached to a triple `(r, i, b)`. -/
noncomputable def collisionDenom (p m l : ℕ) [Fact p.Prime] (hl : 0 < l)
    (K : Type*) [Field K] (x : ℕ × ℕ × ℕ) : MvPolynomial (Fin l) K :=
  orbitDenom K l hl (p ^ m) x.1 ^ (p ^ x.2.1)

/-- The numerator coefficient `J_{r i ρ}^{p^i}` of the cleared collision polynomial, with
`ρ = p^m (b + 1) - h₀(r,i,b)`. -/
noncomputable def collisionCoeff (p m : ℕ) [Fact p.Prime] {n : ℕ → ℕ}
    (bmax : ℕ → ℕ) {K : Type*} [Field K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq[X] (RatFunc Fq) K]
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) (x : ℕ × ℕ × ℕ) : K :=
  (leadCoeff (Fq := Fq) (K := K) p m bmax γ c σ x.1 x.2.1
    (p ^ m * (x.2.2 + 1) -
      firstJetF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2)) ^ (p ^ x.2.1)

/-- The denominator-cleared collision polynomial over `K` in the conjugate-factor
variables `Z_0, ..., Z_{l-1}`: from the fixed top set `J = topCollisionSet ...` and the
collision coefficients `J_{r i ρ}^{p^i}`, multiply the cancellation sum by the product of all
denominators and expand. -/
noncomputable def normalizedCollisionPolynomial (p m l : ℕ) [Fact p.Prime] (hl : 0 < l)
    {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    {K : Type*} [Field K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq[X] (RatFunc Fq) K]
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) : MvPolynomial (Fin l) K := by
  classical
  let J := topCollisionSet (Fq := Fq) (K := K) p m bmax R I γ c σ
  exact ∑ x ∈ J,
    MvPolynomial.C (collisionCoeff (Fq := Fq) (K := K) p m bmax γ c σ x) *
      ∏ y ∈ J.erase x, collisionDenom p m l hl K y

/-- **Clearing identity.** If all denominator monomials evaluate nonzero at `z`, then
the evaluation of the cleared collision polynomial equals the product of all denominators times
the (cleared) cancellation sum of the equation. -/
lemma aeval_normalizedCollisionPolynomial (p m l : ℕ) [Fact p.Prime] (hl : 0 < l)
    {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    {K : Type*} [Field K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq[X] (RatFunc Fq) K]
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) (z : Fin l → K)
    (hz : ∀ y ∈ topCollisionSet (Fq := Fq) (K := K) p m bmax R I γ c σ,
      MvPolynomial.aeval z (collisionDenom p m l hl K y) ≠ 0) :
    MvPolynomial.aeval z
        (normalizedCollisionPolynomial (Fq := Fq) (K := K) p m l hl bmax R I γ c σ) =
      (∏ y ∈ topCollisionSet (Fq := Fq) (K := K) p m bmax R I γ c σ,
          MvPolynomial.aeval z (collisionDenom p m l hl K y)) *
        ∑ x ∈ topCollisionSet (Fq := Fq) (K := K) p m bmax R I γ c σ,
          collisionCoeff (Fq := Fq) (K := K) p m bmax γ c σ x /
            MvPolynomial.aeval z (collisionDenom p m l hl K x) := by
  classical
  let J := topCollisionSet (Fq := Fq) (K := K) p m bmax R I γ c σ
  let D : ℕ × ℕ × ℕ → K := fun y =>
    MvPolynomial.aeval z (collisionDenom p m l hl K y)
  have hG : MvPolynomial.aeval z
        (normalizedCollisionPolynomial (Fq := Fq) (K := K) p m l hl bmax R I γ c σ) =
      ∑ x ∈ J, collisionCoeff (Fq := Fq) (K := K) p m bmax γ c σ x *
        ∏ y ∈ J.erase x, D y := by
    dsimp only [normalizedCollisionPolynomial, J]
    rw [map_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [map_mul, MvPolynomial.aeval_C, map_prod]
    rfl
  rw [hG, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hsplit : (∏ y ∈ J, D y) = D x * ∏ y ∈ J.erase x, D y :=
    (Finset.mul_prod_erase J D hx).symm
  rw [hsplit, mul_assoc]
  have hDx : D x ≠ 0 := hz x hx
  have hD : (MvPolynomial.aeval z) (collisionDenom p m l hl K x) = D x := rfl
  rw [hD, div_eq_mul_inv]
  field_simp [hDx]


/-- **Factorization.** At a root `λ` of the degree-`N/l` factor `g` of `π` over
`Fql`, the conjugate-factor monomial `orbitDenom` evaluates to `(Urank r N)(λ)^e`, using the
derivative factorization of `twistOrbitProduct` and the residue identity. -/
lemma aeval_orbitDenom_eq_aeval_Urank
    {Fql : Type*} [Field Fql] [Fintype Fql] [Algebra Fq Fql]
    [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    (l N r e : ℕ) (hl : 0 < l) (hr : 0 < r) (hrl : r ∣ l)
    (hfinrank : Module.finrank Fq Fql = l) (hdiv : l ∣ N)
    {π : Fq[X]} (hπmonic : π.Monic) (hπirr : Irreducible π) (hπdeg : π.natDegree = N)
    {g : Fql[X]} (hgirr : Irreducible g) (hgmonic : g.Monic)
    (hgdeg : g.natDegree = N / l) (hgdvd : g ∣ π.map (algebraMap Fq Fql)) :
    let L := AdjoinRoot g
    letI : Fact (Irreducible g) := ⟨hgirr⟩
    letI : IsScalarTower Fq Fql L := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let lam : L := AdjoinRoot.root g
    MvPolynomial.aeval (fun a : Fin l =>
        Polynomial.aeval lam (conjEntry (Fq := Fq) l g a))
      (orbitDenom Fql l hl e r) =
      (Polynomial.aeval lam (Urank (Fq := Fq) r N)) ^ e := by
  classical
  let L := AdjoinRoot g
  letI : Fact (Irreducible g) := ⟨hgirr⟩
  letI : IsScalarTower Fq Fql L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let lam : L := AdjoinRoot.root g
  have hroot : Polynomial.aeval lam g = 0 := by
    change Polynomial.aeval (AdjoinRoot.root g) g = 0
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  let z : Fin l → L := fun a => Polynomial.aeval lam (conjEntry (Fq := Fq) l g a)
  have hz0 : z ⟨0, hl⟩ = Polynomial.aeval lam (Polynomial.derivative g) := by
    dsimp only [z, conjEntry]
    simp
  have hzpos : ∀ a ∈ (Finset.univ : Finset (Fin l)).filter
      (fun a => r ∣ a.1 ∧ a.1 ≠ 0),
      z a = Polynomial.aeval lam (frobTwistPoly (Fq := Fq) a.1 g - g) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    dsimp only [z, conjEntry]
    rw [if_neg ha.2]
  have hprod_reindex :
      (∏ a ∈ (Finset.univ : Finset (Fin l)).filter (fun a => r ∣ a.1 ∧ a.1 ≠ 0), z a) =
        ∏ a ∈ (Finset.range l).filter (fun a => r ∣ a ∧ a ≠ 0),
          Polynomial.aeval lam (frobTwistPoly (Fq := Fq) a g - g) := by
    refine Finset.prod_bij (fun a _ => a.1) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨a.2, ha.1, ha.2⟩
    · intro a₁ _ a₂ _ h
      exact Fin.ext h
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_range] at hb
      refine ⟨⟨b, hb.1⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hb.2.1, hb.2.2⟩
    · intro a ha
      exact hzpos a ha
  have hderiv := aeval_derivative_twistOrbitProduct (Fq := Fq) (Fql := Fql) (L := L)
    l r hr hl hrl g lam hroot
  have hUrank := aeval_derivative_twistOrbitProduct_eq_aeval_Urank
    (Fq := Fq) (l := l) (N := N) (r := r) hl hfinrank hdiv hr hrl hπmonic hπirr hπdeg
    hgirr hgmonic hgdeg hgdvd
  have hprodval :
      Polynomial.aeval lam (Polynomial.derivative g) *
        (∏ a ∈ (Finset.univ : Finset (Fin l)).filter
          (fun a => r ∣ a.1 ∧ a.1 ≠ 0), z a) =
      Polynomial.aeval lam (Urank (Fq := Fq) r N) := by
    rw [hprod_reindex]
    rw [← hderiv]
    exact hUrank
  change (MvPolynomial.aeval z : MvPolynomial (Fin l) Fql →ₐ[Fql] L)
      ((MvPolynomial.X (⟨0, hl⟩ : Fin l) *
        ∏ a ∈ (Finset.univ : Finset (Fin l)).filter
          (fun a => r ∣ a.1 ∧ a.1 ≠ 0), MvPolynomial.X a) ^ e) =
    (Polynomial.aeval lam (Urank (Fq := Fq) r N)) ^ e
  rw [map_pow, map_mul, map_prod]
  simp only [MvPolynomial.aeval_X, hz0]
  rw [show Polynomial.aeval lam (Polynomial.derivative g) *
      (∏ a ∈ (Finset.univ : Finset (Fin l)).filter
        (fun a => r ∣ a.1 ∧ a.1 ≠ 0), z a) =
      Polynomial.aeval lam (Urank (Fq := Fq) r N) from hprodval]


/-- The set of variables occurring in the rank-`r` denominator monomial: `Z_0` together with
`Z_a` for positive multiples `a < l` of `r`. -/
def denomSupport (l : ℕ) (hl : 0 < l) (r : ℕ) : Finset (Fin l) :=
  insert ⟨0, hl⟩ ((Finset.univ : Finset (Fin l)).filter (fun a => r ∣ a.1 ∧ a.1 ≠ 0))

/-- Exponent vector of the denominator monomial attached to the triple `x = (r, i, b)`. -/
noncomputable def denomExp (p m l : ℕ) (hl : 0 < l) (x : ℕ × ℕ × ℕ) : Fin l →₀ ℕ :=
  (p ^ x.2.1 * p ^ m) • Finsupp.indicator (denomSupport l hl x.1) (fun _ _ => (1 : ℕ))

lemma orbitDenom_eq_monomial (K : Type*) [Field K] (l : ℕ) (hl : 0 < l) (e r : ℕ) :
    orbitDenom K l hl e r =
      MvPolynomial.monomial
        (e • Finsupp.indicator (denomSupport l hl r) (fun _ _ => (1 : ℕ))) (1 : K) := by
  classical
  unfold orbitDenom denomSupport
  have h0not : (⟨0, hl⟩ : Fin l) ∉
      (Finset.univ : Finset (Fin l)).filter (fun a => r ∣ a.1 ∧ a.1 ≠ 0) := by
    simp
  rw [← Finset.prod_insert h0not]
  have hprod : (∏ a ∈ insert (⟨0, hl⟩ : Fin l)
        ((Finset.univ : Finset (Fin l)).filter (fun a => r ∣ a.1 ∧ a.1 ≠ 0)),
        MvPolynomial.X a : MvPolynomial (Fin l) K) =
      MvPolynomial.monomial
        (Finsupp.indicator (insert (⟨0, hl⟩ : Fin l)
          ((Finset.univ : Finset (Fin l)).filter (fun a => r ∣ a.1 ∧ a.1 ≠ 0)))
          (fun _ _ => (1 : ℕ))) (1 : K) := by
    have h := MvPolynomial.prod_X_pow (R := K) (fun _ : Fin l => (1 : ℕ))
      (insert (⟨0, hl⟩ : Fin l)
        ((Finset.univ : Finset (Fin l)).filter (fun a => r ∣ a.1 ∧ a.1 ≠ 0)))
    simpa only [pow_one] using h
  rw [hprod, MvPolynomial.monomial_pow]
  simp only [one_pow]

lemma collisionDenom_eq_monomial (p m l : ℕ) [Fact p.Prime] (hl : 0 < l)
    (K : Type*) [Field K] (x : ℕ × ℕ × ℕ) :
    collisionDenom p m l hl K x =
      MvPolynomial.monomial (denomExp p m l hl x) (1 : K) := by
  classical
  unfold collisionDenom denomExp
  rw [orbitDenom_eq_monomial]
  rw [MvPolynomial.monomial_pow]
  rw [smul_smul, one_pow]

lemma monomial_one_eq_of_eq {K : Type*} [Field K] {σ : Type*} [DecidableEq σ]
    {s t : σ →₀ ℕ}
    (h : (MvPolynomial.monomial s (1 : K) : MvPolynomial σ K) =
      MvPolynomial.monomial t (1 : K)) : s = t := by
  classical
  by_contra hne
  have hcoeff := congrArg (fun P : MvPolynomial σ K => P.coeff s) h
  rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, if_pos rfl,
    if_neg (fun hst => hne hst.symm)] at hcoeff
  exact one_ne_zero hcoeff

/-- The pattern of positive divisors below `l` determines a positive divisor of `l`. -/
lemma eq_of_divisor_pattern {l r r' : ℕ} (hl : 0 < l) (hr : 0 < r) (hr' : 0 < r')
    (hrl : r ∣ l) (hr'l : r' ∣ l)
    (h : ∀ k, 0 < k → k < l → (r ∣ k ↔ r' ∣ k)) : r = r' := by
  rcases lt_or_ge r l with hlt | hge
  · have hrr' : r' ∣ r := (h r hr hlt).mp dvd_rfl
    have hr'le : r' ≤ r := Nat.le_of_dvd hr hrr'
    have hr'lt : r' < l := lt_of_le_of_lt hr'le hlt
    have hr'r : r ∣ r' := (h r' hr' hr'lt).mpr dvd_rfl
    exact Nat.dvd_antisymm hr'r hrr'
  · have hle : r ≤ l := Nat.le_of_dvd hl hrl
    have hrl_eq : r = l := le_antisymm hle hge
    by_contra hne
    have hle' : r' ≤ l := Nat.le_of_dvd hl hr'l
    have hr'ne : r' ≠ l := by
      intro h; apply hne; rw [hrl_eq, h]
    have hr'lt : r' < l := lt_of_le_of_ne hle' hr'ne
    have hr'r : r ∣ r' := (h r' hr' hr'lt).mpr dvd_rfl
    have hle_rd : r ≤ r' := Nat.le_of_dvd hr' hr'r
    omega

lemma topCollisionSet_pair_injective (p m : ℕ) [Fact p.Prime] {n : ℕ → ℕ}
    (bmax : ℕ → ℕ) (R I : Finset ℕ)
    {K : Type*} [Field K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq[X] (RatFunc Fq) K]
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) {x y : ℕ × ℕ × ℕ}
    (hx : x ∈ topCollisionSet (Fq := Fq) (K := K) p m bmax R I γ c σ)
    (hy : y ∈ topCollisionSet (Fq := Fq) (K := K) p m bmax R I γ c σ)
    (hri : x.1 = y.1 ∧ x.2.1 = y.2.1) : x = y := by
  classical
  obtain ⟨hxall, hactx, hxw⟩ :=
    (mem_topCollisionSet (Fq := Fq) (K := K) p m bmax R I γ c σ).mp hx
  obtain ⟨hyall, hacty, hyw⟩ :=
    (mem_topCollisionSet (Fq := Fq) (K := K) p m bmax R I γ c σ).mp hy
  obtain ⟨hxR, hxI, hxb⟩ := mem_allTripleSet.mp hxall
  obtain ⟨hyR, hyI, hyb⟩ := mem_allTripleSet.mp hyall
  rcases x with ⟨rx, ix, bx⟩
  rcases y with ⟨ry, iy, by_⟩
  simp only [Prod.mk.injEq] at hri
  obtain ⟨rfl, rfl⟩ := hri
  have hbeq : bx = by_ := by
    by_contra hne
    have hweq : poleWeightF (Fq := Fq) (K := K) p m γ c σ rx ix bx =
        poleWeightF (Fq := Fq) (K := K) p m γ c σ rx ix by_ := by
      rw [hxw, hyw]
    rw [poleWeightF_of_active (Fq := Fq) (K := K) p m γ c σ rx ix bx hactx,
      poleWeightF_of_active (Fq := Fq) (K := K) p m γ c σ rx ix by_ hacty] at hweq
    have hqpos : 0 < p ^ ix := pow_pos (Fact.out : p.Prime).pos _
    have hcancel := Nat.mul_left_cancel hqpos hweq
    have hhx : firstJetF (Fq := Fq) (K := K) p m γ c σ rx ix bx < p ^ m :=
      firstJetF_lt (Fq := Fq) (K := K) p m γ c σ rx ix bx hactx
    have hhy : firstJetF (Fq := Fq) (K := K) p m γ c σ rx ix by_ < p ^ m :=
      firstJetF_lt (Fq := Fq) (K := K) p m γ c σ rx ix by_ hacty
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : bx + 1 ≤ by_ := by omega
      have hm := Nat.mul_le_mul_left (p ^ m) hle
      have hsplit : p ^ m * (by_ + 1) = p ^ m * by_ + p ^ m := by ring
      have hsub1 : p ^ m * (bx + 1) - firstJetF (Fq := Fq) (K := K) p m γ c σ rx ix bx ≤
          p ^ m * by_ := by
        have h' : p ^ m * (bx + 1) - firstJetF (Fq := Fq) (K := K) p m γ c σ rx ix bx ≤
            p ^ m * (bx + 1) := Nat.sub_le _ _
        omega
      have hsub2 : p ^ m * by_ + 1 ≤
          p ^ m * (by_ + 1) - firstJetF (Fq := Fq) (K := K) p m γ c σ rx ix by_ := by
        rw [hsplit]; omega
      omega
    · have hle : by_ + 1 ≤ bx := by omega
      have hm := Nat.mul_le_mul_left (p ^ m) hle
      have hsplit : p ^ m * (bx + 1) = p ^ m * bx + p ^ m := by ring
      have hsub1 : p ^ m * (by_ + 1) - firstJetF (Fq := Fq) (K := K) p m γ c σ rx ix by_ ≤
          p ^ m * bx := by
        have h' : p ^ m * (by_ + 1) - firstJetF (Fq := Fq) (K := K) p m γ c σ rx ix by_ ≤
            p ^ m * (by_ + 1) := Nat.sub_le _ _
        omega
      have hsub2 : p ^ m * bx + 1 ≤
          p ^ m * (bx + 1) - firstJetF (Fq := Fq) (K := K) p m γ c σ rx ix bx := by
        rw [hsplit]; omega
      omega
  subst hbeq
  rfl

/-- **Monomial distinctness.** On the fixed top set `J`, distinct triples have distinct
denominator monomials `(Z_0 ∏_{r | a, a > 0} Z_a)^{p^m p^i}`. -/
lemma denomExp_apply (p m l : ℕ) (hl : 0 < l) (x : ℕ × ℕ × ℕ) (a : Fin l) :
    denomExp p m l hl x a =
      if a = ⟨0, hl⟩ ∨ (x.1 ∣ a.1 ∧ a.1 ≠ 0) then p ^ x.2.1 * p ^ m else 0 := by
  classical
  by_cases h : a = ⟨0, hl⟩ ∨ (x.1 ∣ a.1 ∧ a.1 ≠ 0)
  · have hmem : a ∈ denomSupport l hl x.1 := by
      rcases h with rfl | hx
      · simp [denomSupport]
      · simp [denomSupport, hx.1, hx.2]
    simp only [denomExp, Finsupp.smul_apply, Finsupp.indicator_apply, hmem,
      dif_pos, smul_eq_mul, mul_one, if_pos h]
  · have hnotmem : a ∉ denomSupport l hl x.1 := by
      simp only [denomSupport, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
        true_and]
      tauto
    simp only [denomExp, Finsupp.smul_apply, Finsupp.indicator_apply, hnotmem,
      dif_neg, smul_eq_mul, mul_zero]
    simp [h]

lemma collisionDenom_injective_on_top (p m l : ℕ) [Fact p.Prime] (hl : 0 < l)
    {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (hRpos : ∀ r ∈ R, 0 < r) (hrlR : ∀ r ∈ R, r ∣ l)
    {K : Type*} [Field K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq[X] (RatFunc Fq) K]
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) {x y : ℕ × ℕ × ℕ}
    (hx : x ∈ topCollisionSet (Fq := Fq) (K := K) p m bmax R I γ c σ)
    (hy : y ∈ topCollisionSet (Fq := Fq) (K := K) p m bmax R I γ c σ)
    (hden : collisionDenom p m l hl K x = collisionDenom p m l hl K y) : x = y := by
  classical
  have hexp : denomExp p m l hl x = denomExp p m l hl y := by
    apply monomial_one_eq_of_eq (K := K)
    rw [← collisionDenom_eq_monomial p m l hl K x,
      ← collisionDenom_eq_monomial p m l hl K y]
    exact hden
  obtain ⟨hxall, _, _⟩ :=
    (mem_topCollisionSet (Fq := Fq) (K := K) p m bmax R I γ c σ).mp hx
  obtain ⟨hyall, _, _⟩ :=
    (mem_topCollisionSet (Fq := Fq) (K := K) p m bmax R I γ c σ).mp hy
  obtain ⟨hxR, -, -⟩ := mem_allTripleSet.mp hxall
  obtain ⟨hyR, -, -⟩ := mem_allTripleSet.mp hyall
  have hval0 := congrArg (fun f : Fin l →₀ ℕ => f ⟨0, hl⟩) hexp
  simp only [denomExp, Finsupp.smul_apply, Finsupp.indicator_apply, denomSupport,
    Finset.mem_insert, true_or, dif_pos, smul_eq_mul, mul_one] at hval0
  -- hval0: p^{ix} * p^m = p^{iy} * p^m
  have hpmpos : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have hpow_eq : p ^ x.2.1 = p ^ y.2.1 := Nat.mul_right_cancel hpmpos hval0
  have hi_eq : x.2.1 = y.2.1 :=
    Nat.pow_right_injective (Fact.out : p.Prime).two_le hpow_eq
  have hpat : ∀ k : ℕ, 0 < k → k < l → (x.1 ∣ k ↔ y.1 ∣ k) := by
    have key : ∀ (u v : ℕ × ℕ × ℕ), denomExp p m l hl u = denomExp p m l hl v →
        ∀ k : ℕ, 0 < k → k < l → u.1 ∣ k → v.1 ∣ k := by
      intro u v huv k hk hkl huk
      have ha := congrArg (fun f : Fin l →₀ ℕ => f ⟨k, hkl⟩) huv
      rw [denomExp_apply, denomExp_apply] at ha
      have hku : (⟨k, hkl⟩ : Fin l) = ⟨0, hl⟩ ∨ (u.1 ∣ k ∧ k ≠ 0) :=
        Or.inr ⟨huk, hk.ne'⟩
      rw [if_pos hku] at ha
      by_contra hvk
      have hkv : ¬ ((⟨k, hkl⟩ : Fin l) = ⟨0, hl⟩ ∨ (v.1 ∣ k ∧ k ≠ 0)) := by
        intro h
        rcases h with h0 | ⟨h1, -⟩
        · have := congrArg Fin.val h0; simp at this; omega
        · exact hvk h1
      rw [if_neg hkv] at ha
      have hpos : 0 < p ^ u.2.1 * p ^ m :=
        mul_pos (pow_pos (Fact.out : p.Prime).pos _) hpmpos
      exact (ne_of_gt hpos) ha
    intro k hk hkl
    exact ⟨key x y hexp k hk hkl, key y x hexp.symm k hk hkl⟩
  have hr_eq : x.1 = y.1 := eq_of_divisor_pattern hl (hRpos x.1 hxR) (hRpos y.1 hyR)
    (hrlR x.1 hxR) (hrlR y.1 hyR) hpat
  have hri : x.1 = y.1 ∧ x.2.1 = y.2.1 := ⟨hr_eq, hi_eq⟩
  exact topCollisionSet_pair_injective (Fq := Fq) (K := K) p m bmax R I γ c σ hx hy hri

lemma collisionCoeff_ne_zero_of_mem_top (p m : ℕ) [Fact p.Prime] {n : ℕ → ℕ}
    (bmax : ℕ → ℕ) (R I : Finset ℕ)
    {K : Type*} [Field K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq[X] (RatFunc Fq) K]
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) {x : ℕ × ℕ × ℕ}
    (hx : x ∈ topCollisionSet (Fq := Fq) (K := K) p m bmax R I γ c σ) :
    collisionCoeff (Fq := Fq) (K := K) p m bmax γ c σ x ≠ 0 := by
  obtain ⟨hxall, hactx, _⟩ :=
    (mem_topCollisionSet (Fq := Fq) (K := K) p m bmax R I γ c σ).mp hx
  obtain ⟨-, -, hxb⟩ := mem_allTripleSet.mp hxall
  unfold collisionCoeff
  exact pow_ne_zero _ (leadCoeff_ne_zero_of_active (Fq := Fq) (K := K) p m bmax γ c σ
    x.1 x.2.1 x.2.2 hxb hactx)

lemma prod_collisionDenom_eq_monomial (p m l : ℕ) [Fact p.Prime] (hl : 0 < l)
    (K : Type*) [Field K] (J : Finset (ℕ × ℕ × ℕ))
    (A : (ℕ × ℕ × ℕ) → MvPolynomial (Fin l) K) :
    (∀ x, A x = MvPolynomial.monomial (denomExp p m l hl x) (1 : K)) →
    ∀ s : Finset (ℕ × ℕ × ℕ),
      ∏ x ∈ s, A x = MvPolynomial.monomial (∑ x ∈ s, denomExp p m l hl x) (1 : K) := by
  intro hA s
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      have h1 : (MvPolynomial.monomial (0 : Fin l →₀ ℕ) (1 : K) :
          MvPolynomial (Fin l) K) = 1 := by
        simpa using congrFun (MvPolynomial.monomial_zero' (σ := Fin l) (R := K)) (1 : K)
      rw [← h1]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, Finset.sum_insert ha]
      rw [hA a, MvPolynomial.monomial_mul, mul_one]

/-- The cleared collision polynomial is nonzero: the denominator monomials are
distinct, and each leading coefficient `J_{r i ρ}^{p^i}` is nonzero. -/
theorem normalizedCollisionPolynomial_ne_zero (p m l : ℕ) [Fact p.Prime] (hl : 0 < l)
    {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (hRpos : ∀ r ∈ R, 0 < r) (hrlR : ∀ r ∈ R, r ∣ l)
    {K : Type*} [Field K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq[X] (RatFunc Fq) K]
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K)
    (hJne : (topCollisionSet (Fq := Fq) (K := K) p m bmax R I γ c σ).Nonempty) :
    normalizedCollisionPolynomial (Fq := Fq) (K := K) p m l hl bmax R I γ c σ ≠ 0 := by
  classical
  let J := topCollisionSet (Fq := Fq) (K := K) p m bmax R I γ c σ
  have hcoeffne : ∀ x ∈ J, collisionCoeff (Fq := Fq) (K := K) p m bmax γ c σ x ≠ 0 :=
    fun x hx => collisionCoeff_ne_zero_of_mem_top (Fq := Fq) (K := K) p m bmax R I γ c σ hx
  -- choose a top triple `x0`
  obtain ⟨x0, hx0⟩ := hJne
  let R0 : Fin l →₀ ℕ := ∑ y ∈ J.erase x0, denomExp p m l hl y
  have hdistinct : ∀ x ∈ J, x ≠ x0 →
      (∑ y ∈ J.erase x, denomExp p m l hl y) ≠ R0 := by
    intro x hx hne hex
    -- if erase-sums equal, then denomExps equal (using total sum)
    have htotx := Finset.add_sum_erase J (fun y => denomExp p m l hl y) hx
    have htot0 := Finset.add_sum_erase J (fun y => denomExp p m l hl y) hx0
    have hsum_eq : denomExp p m l hl x = denomExp p m l hl x0 := by
      have h1 : denomExp p m l hl x + (∑ y ∈ J.erase x, denomExp p m l hl y) =
          denomExp p m l hl x0 + R0 := by
        rw [htotx, htot0]
      have h2 : denomExp p m l hl x + R0 = denomExp p m l hl x0 + R0 := by
        simpa only [hex] using h1
      ext a
      have ha := congrArg (fun f : Fin l →₀ ℕ => f a) h2
      simp only [Finsupp.add_apply] at ha
      exact Nat.add_right_cancel ha
    have hden : collisionDenom p m l hl K x = collisionDenom p m l hl K x0 := by
      rw [collisionDenom_eq_monomial p m l hl K x,
        collisionDenom_eq_monomial p m l hl K x0, hsum_eq]
    exact hne (collisionDenom_injective_on_top p m l hl bmax R I hRpos hrlR γ c σ
      hx hx0 hden)
  -- coefficient of `R0` in the cleared polynomial equals `collisionCoeff x0`
  have hcoeffR0 : (normalizedCollisionPolynomial (Fq := Fq) (K := K) p m l hl bmax R I γ c σ).coeff R0 =
      collisionCoeff (Fq := Fq) (K := K) p m bmax γ c σ x0 := by
    unfold normalizedCollisionPolynomial
    rw [MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single x0]
    · have hprod := prod_collisionDenom_eq_monomial p m l hl K J
        (fun y => collisionDenom p m l hl K y)
        (fun y => collisionDenom_eq_monomial p m l hl K y) (J.erase x0)
      have hprod' : (∏ y ∈ (topCollisionSet (Fq := Fq) (K := K) p m bmax R I γ c σ).erase x0,
          collisionDenom p m l hl K y) = MvPolynomial.monomial R0 (1 : K) := by
        simpa only [J, R0] using hprod
      rw [hprod', MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
      simp
    · intro x hxJ hne
      have hprod := prod_collisionDenom_eq_monomial p m l hl K J
        (fun y => collisionDenom p m l hl K y)
        (fun y => collisionDenom_eq_monomial p m l hl K y) (J.erase x)
      have hprod' : (∏ y ∈ (topCollisionSet (Fq := Fq) (K := K) p m bmax R I γ c σ).erase x,
          collisionDenom p m l hl K y) =
          MvPolynomial.monomial (∑ y ∈ (topCollisionSet (Fq := Fq) (K := K) p m bmax R I γ c σ).erase x,
            denomExp p m l hl y) (1 : K) := by
        simpa only [J] using hprod
      rw [hprod', MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
      have hne' : (∑ y ∈ (topCollisionSet (Fq := Fq) (K := K) p m bmax R I γ c σ).erase x,
            denomExp p m l hl y) ≠ R0 := hdistinct x hxJ hne
      rw [if_neg hne']
    · intro hnot
      exact absurd hx0 hnot
  intro hzero
  have hc0 : collisionCoeff (Fq := Fq) (K := K) p m bmax γ c σ x0 = 0 := by
    rw [← hcoeffR0, hzero]
    simp
  exact hcoeffne x0 hx0 hc0

end CarlitzAxSchanuel

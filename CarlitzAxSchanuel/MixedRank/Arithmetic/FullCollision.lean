module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.LocalJetInterface

@[expose] public section

set_option warningAsError false

set_option maxHeartbeats 2000000

/-!
# Full local-jet collision data

Generic combinatorial layer for the full collision coefficients `J_{r i rho}` produced by the
local-jet expansion. For any coefficient family `Jc: ℕ → ℕ → ℕ → K`, this file defines:

* the largest pole order `fullPairTopOrder r i` with `Jc r i rho ≠ 0`;
* the full top set of triples `(r,i,rho)` maximizing `p^i * rho`;
* the denominator-cleared collision polynomial `fullNormalizedCollisionPolynomial`;
* its nonzero theorem, clearing identity, and norm-descent wrapper.

No assumption on `Jc` beyond nonzero top coefficients is used here; `LocalJets.lean` supplies the
interpretation of `Jc` as the full local-jet coefficients.
-/

namespace CarlitzAxSchanuel

open Polynomial CarlitzAxSchanuel.Arithmetic
open scoped TensorProduct

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {K : Type*} [Field K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
  [IsScalarTower Fq[X] (RatFunc Fq) K]

/-- Largest pole order `rho ∈ [1, p^m*(bmax r+1)]` with nonzero full coefficient; `0` if no
coefficient in that range is nonzero. -/
noncomputable def fullPairTopOrder (p m : ℕ) [Fact p.Prime] (bmax : ℕ → ℕ)
    (Jc : ℕ → ℕ → ℕ → K) (r i : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 (p ^ m * (bmax r + 1))).filter (fun ρ => Jc r i ρ ≠ 0)).sup (fun ρ : ℕ => ρ)

lemma le_fullPairTopOrder (p m : ℕ) [Fact p.Prime] (bmax : ℕ → ℕ)
    (Jc : ℕ → ℕ → ℕ → K) {r i ρ : ℕ} (h1 : 1 ≤ ρ)
    (h2 : ρ ≤ p ^ m * (bmax r + 1)) (hne : Jc r i ρ ≠ 0) :
    ρ ≤ fullPairTopOrder p m bmax Jc r i := by
  classical
  unfold fullPairTopOrder
  exact Finset.le_sup (f := fun ρ : ℕ => ρ) (by simp [h1, h2, hne])

lemma fullPairTopOrder_eq_zero_imp (p m : ℕ) [Fact p.Prime] (bmax : ℕ → ℕ)
    (Jc : ℕ → ℕ → ℕ → K) {r i : ℕ}
    (h : fullPairTopOrder p m bmax Jc r i = 0) {ρ : ℕ} (h1 : 1 ≤ ρ)
    (h2 : ρ ≤ p ^ m * (bmax r + 1)) : Jc r i ρ = 0 := by
  by_contra hne
  have := le_fullPairTopOrder p m bmax Jc h1 h2 hne
  omega

lemma fullPairTopOrder_pos_of_ne (p m : ℕ) [Fact p.Prime] (bmax : ℕ → ℕ)
    (Jc : ℕ → ℕ → ℕ → K) {r i ρ : ℕ} (h1 : 1 ≤ ρ)
    (h2 : ρ ≤ p ^ m * (bmax r + 1)) (hne : Jc r i ρ ≠ 0) :
    0 < fullPairTopOrder p m bmax Jc r i := by
  have := le_fullPairTopOrder p m bmax Jc h1 h2 hne
  omega

lemma fullPairTopOrder_mem (p m : ℕ) [Fact p.Prime] (bmax : ℕ → ℕ)
    (Jc : ℕ → ℕ → ℕ → K) {r i : ℕ}
    (hpos : 0 < fullPairTopOrder p m bmax Jc r i) :
    1 ≤ fullPairTopOrder p m bmax Jc r i ∧
    fullPairTopOrder p m bmax Jc r i ≤ p ^ m * (bmax r + 1) ∧
    Jc r i (fullPairTopOrder p m bmax Jc r i) ≠ 0 := by
  classical
  let S := (Finset.Icc 1 (p ^ m * (bmax r + 1))).filter
    (fun ρ => Jc r i ρ ≠ 0)
  have hSne : S.Nonempty := by
    by_contra hne
    have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have : fullPairTopOrder p m bmax Jc r i = 0 := by
      unfold fullPairTopOrder
      change S.sup (fun ρ : ℕ => ρ) = 0
      rw [hempty]
      simp
    omega
  obtain ⟨ρ, hρ, hsup⟩ := Finset.exists_mem_eq_sup S hSne (fun ρ : ℕ => ρ)
  have htop : fullPairTopOrder p m bmax Jc r i = ρ := by
    unfold fullPairTopOrder
    change S.sup (fun ρ : ℕ => ρ) = ρ
    exact hsup
  have hmem : ρ ∈ S := hρ
  rw [htop]
  have hhmem := Finset.mem_filter.mp hmem
  exact ⟨(Finset.mem_Icc.mp hhmem.1).1, (Finset.mem_Icc.mp hhmem.1).2, hhmem.2⟩

lemma fullPairTopOrder_le_bmax_of_not_pos (p m : ℕ) [Fact p.Prime] (bmax : ℕ → ℕ)
    (Jc : ℕ → ℕ → ℕ → K) {r i : ℕ}
    (h : fullPairTopOrder p m bmax Jc r i = 0) : 0 ≤ bmax r := Nat.zero_le _

lemma fullPairTopOrder_gt_bmax_of_ne (p m : ℕ) [Fact p.Prime] (bmax : ℕ → ℕ)
    (Jc : ℕ → ℕ → ℕ → K) {r i h : ℕ} (hh : h < p ^ m)
    (hne : Jc r i (p ^ m * (bmax r + 1) - h) ≠ 0) :
    bmax r < fullPairTopOrder p m bmax Jc r i := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have he : 0 < p ^ m := pow_pos hp m
  have hsplit : p ^ m * (bmax r + 1) = p ^ m * bmax r + p ^ m := by ring
  have hsub_pos : 1 ≤ p ^ m - h := by
    have hh_le : h + 1 ≤ p ^ m := Nat.succ_le_of_lt hh
    omega
  have h1 : 1 ≤ p ^ m * (bmax r + 1) - h := by
    rw [hsplit]
    omega
  have h2 : p ^ m * (bmax r + 1) - h ≤ p ^ m * (bmax r + 1) := Nat.sub_le _ _
  have hle := le_fullPairTopOrder p m bmax Jc h1 h2 hne
  have hgt : bmax r < p ^ m * (bmax r + 1) - h := by
    have hb_le : bmax r ≤ p ^ m * bmax r := Nat.le_mul_of_pos_left _ he
    rw [hsplit]
    omega
  omega

/-- The set of triples `(r,i,rho)` for pairs `(r,i) ∈ R × I` with `rho = fullPairTopOrder r i > 0`. -/
noncomputable def fullOrderSet (p m : ℕ) [Fact p.Prime] (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (Jc : ℕ → ℕ → ℕ → K) : Finset (ℕ × ℕ × ℕ) := by
  classical
  exact (pairSet R I).filter (fun x => 0 < fullPairTopOrder p m bmax Jc x.1 x.2) |>.image
    (fun x => (x.1, x.2, fullPairTopOrder p m bmax Jc x.1 x.2))

lemma mem_fullOrderSet (p m : ℕ) [Fact p.Prime] (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (Jc : ℕ → ℕ → ℕ → K) {x : ℕ × ℕ × ℕ} :
    x ∈ fullOrderSet p m bmax R I Jc ↔
      x.1 ∈ R ∧ x.2.1 ∈ I ∧ 0 < fullPairTopOrder p m bmax Jc x.1 x.2.1 ∧
      x.2.2 = fullPairTopOrder p m bmax Jc x.1 x.2.1 := by
  classical
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨⟨r', i'⟩, hmem, heq⟩
    rw [Finset.mem_filter] at hmem
    obtain ⟨hpair, hpos⟩ := hmem
    rw [mem_pairSet] at hpair
    obtain ⟨hr', hi'⟩ := hpair
    cases heq
    exact ⟨hr', hi', hpos, rfl⟩
  · rintro ⟨hr, hi, hpos, hρ⟩
    refine Finset.mem_image.mpr ⟨(x.1, x.2.1), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨mem_pairSet.mpr ⟨hr, hi⟩, hpos⟩
    · apply Prod.ext
      · rfl
      · apply Prod.ext
        · rfl
        · exact hρ.symm

lemma fullOrderSet_nonempty_iff (p m : ℕ) [Fact p.Prime] (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (Jc : ℕ → ℕ → ℕ → K) :
    (fullOrderSet p m bmax R I Jc).Nonempty ↔
      ∃ r ∈ R, ∃ i ∈ I, 0 < fullPairTopOrder p m bmax Jc r i := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    rw [mem_fullOrderSet] at hx
    exact ⟨x.1, hx.1, x.2.1, hx.2.1, hx.2.2.1⟩
  · rintro ⟨r, hr, i, hi, hpos⟩
    exact ⟨(r, i, fullPairTopOrder p m bmax Jc r i),
      (mem_fullOrderSet p m bmax R I Jc).mpr ⟨hr, hi, hpos, rfl⟩⟩

/-- Full top set: triples `(r,i,rho)` with `rho = fullPairTopOrder r i > 0` maximizing
`p^i * rho`. -/
noncomputable def fullTopSet (p m : ℕ) [Fact p.Prime] (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (Jc : ℕ → ℕ → ℕ → K) : Finset (ℕ × ℕ × ℕ) := by
  classical
  let S := fullOrderSet p m bmax R I Jc
  exact S.filter (fun x => p ^ x.2.1 * x.2.2 = S.sup (fun y => p ^ y.2.1 * y.2.2))

lemma mem_fullTopSet (p m : ℕ) [Fact p.Prime] (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (Jc : ℕ → ℕ → ℕ → K) {x : ℕ × ℕ × ℕ} :
    x ∈ fullTopSet p m bmax R I Jc ↔
      x ∈ fullOrderSet p m bmax R I Jc ∧
      p ^ x.2.1 * x.2.2 =
        (fullOrderSet p m bmax R I Jc).sup (fun y => p ^ y.2.1 * y.2.2) := by
  classical
  simp [fullTopSet]

lemma fullTopSet_nonempty (p m : ℕ) [Fact p.Prime] (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (Jc : ℕ → ℕ → ℕ → K)
    (hne : (fullOrderSet p m bmax R I Jc).Nonempty) :
    (fullTopSet p m bmax R I Jc).Nonempty := by
  classical
  let S := fullOrderSet p m bmax R I Jc
  obtain ⟨x, hx, hmax⟩ := Finset.exists_mem_eq_sup S hne
    (fun y => p ^ y.2.1 * y.2.2)
  refine ⟨x, ?_⟩
  rw [mem_fullTopSet]
  exact ⟨hx, hmax.symm⟩

lemma fullTopSet_pair_injective (p m : ℕ) [Fact p.Prime] (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (Jc : ℕ → ℕ → ℕ → K) {x y : ℕ × ℕ × ℕ}
    (hx : x ∈ fullTopSet p m bmax R I Jc)
    (hy : y ∈ fullTopSet p m bmax R I Jc)
    (hri : x.1 = y.1 ∧ x.2.1 = y.2.1) : x = y := by
  classical
  rcases x with ⟨rx, ix, ρx⟩
  rcases y with ⟨ry, iy, ρy⟩
  simp only [Prod.mk.injEq] at hri ⊢
  obtain ⟨rfl, rfl⟩ := hri
  obtain ⟨hxS, _⟩ := (mem_fullTopSet p m bmax R I Jc).mp hx
  obtain ⟨hyS, _⟩ := (mem_fullTopSet p m bmax R I Jc).mp hy
  obtain ⟨_, _, _, hxρ⟩ := (mem_fullOrderSet p m bmax R I Jc).mp hxS
  obtain ⟨_, _, _, hyρ⟩ := (mem_fullOrderSet p m bmax R I Jc).mp hyS
  have hxρ' : ρx = fullPairTopOrder p m bmax Jc rx ix := by simpa using hxρ
  have hyρ' : ρy = fullPairTopOrder p m bmax Jc rx ix := by simpa using hyρ
  exact ⟨rfl, rfl, hxρ'.trans hyρ'.symm⟩

/-- Full collision coefficient at triple `x=(r,i,rho)`. -/
noncomputable def fullCollisionCoeff (p m : ℕ) [Fact p.Prime]
    (Jc : ℕ → ℕ → ℕ → K) (x : ℕ × ℕ × ℕ) : K :=
  (Jc x.1 x.2.1 x.2.2) ^ (p ^ x.2.1)

lemma fullCollisionCoeff_ne_zero_of_mem_top (p m : ℕ) [Fact p.Prime] (bmax : ℕ → ℕ)
    (R I : Finset ℕ) (Jc : ℕ → ℕ → ℕ → K) {x : ℕ × ℕ × ℕ}
    (hx : x ∈ fullTopSet p m bmax R I Jc) : fullCollisionCoeff p m Jc x ≠ 0 := by
  classical
  obtain ⟨hxS, _⟩ := (mem_fullTopSet p m bmax R I Jc).mp hx
  obtain ⟨_, _, hpos, hxρ⟩ := (mem_fullOrderSet p m bmax R I Jc).mp hxS
  unfold fullCollisionCoeff
  rw [hxρ]
  obtain ⟨_, _, hne⟩ := fullPairTopOrder_mem p m bmax Jc hpos
  exact pow_ne_zero _ hne

/-- Denominator-cleared full collision polynomial over `K` in the conjugate-factor variables
`Z_0,...,Z_{l-1}`.  The third coordinate of each triple in `fullTopSet` is its pole order
`rho`; denominators are the same orbit monomials. -/
noncomputable def fullNormalizedCollisionPolynomial (p m l : ℕ) [Fact p.Prime] (hl : 0 < l)
    (bmax : ℕ → ℕ) (R I : Finset ℕ) (Jc : ℕ → ℕ → ℕ → K) :
    MvPolynomial (Fin l) K := by
  classical
  let T := fullTopSet p m bmax R I Jc
  exact ∑ x ∈ T,
    MvPolynomial.C (fullCollisionCoeff p m Jc x) *
      ∏ y ∈ T.erase x, collisionDenom p m l hl K y

/-- Clearing identity for the full collision polynomial. -/
lemma aeval_fullNormalizedCollisionPolynomial (p m l : ℕ) [Fact p.Prime] (hl : 0 < l)
    (bmax : ℕ → ℕ) (R I : Finset ℕ) (Jc : ℕ → ℕ → ℕ → K) (z : Fin l → K)
    (hz : ∀ y ∈ fullTopSet p m bmax R I Jc,
      MvPolynomial.aeval z (collisionDenom p m l hl K y) ≠ 0) :
    MvPolynomial.aeval z
        (fullNormalizedCollisionPolynomial (K := K) p m l hl bmax R I Jc) =
      (∏ y ∈ fullTopSet p m bmax R I Jc,
          MvPolynomial.aeval z (collisionDenom p m l hl K y)) *
        ∑ x ∈ fullTopSet p m bmax R I Jc,
          fullCollisionCoeff p m Jc x /
            MvPolynomial.aeval z (collisionDenom p m l hl K x) := by
  classical
  let T := fullTopSet p m bmax R I Jc
  let D : ℕ × ℕ × ℕ → K := fun y => MvPolynomial.aeval z (collisionDenom p m l hl K y)
  have hG : MvPolynomial.aeval z
        (fullNormalizedCollisionPolynomial (K := K) p m l hl bmax R I Jc) =
      ∑ x ∈ T, fullCollisionCoeff p m Jc x * ∏ y ∈ T.erase x, D y := by
    dsimp only [fullNormalizedCollisionPolynomial, T]
    rw [map_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [map_mul, MvPolynomial.aeval_C, map_prod]
    rfl
  rw [hG, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hsplit : (∏ y ∈ T, D y) = D x * ∏ y ∈ T.erase x, D y :=
    (Finset.mul_prod_erase T D hx).symm
  rw [hsplit, mul_assoc]
  have hDx : MvPolynomial.aeval z (collisionDenom p m l hl K x) ≠ 0 := hz x hx
  rw [div_eq_mul_inv]
  field_simp [hDx]
  rfl

/-- Injectivity of the denominator monomial on the full top set. -/
lemma fullCollisionDenom_injective_on_top (p m l : ℕ) [Fact p.Prime] (hl : 0 < l)
    (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (hRpos : ∀ r ∈ R, 0 < r) (hrlR : ∀ r ∈ R, r ∣ l)
    (Jc : ℕ → ℕ → ℕ → K) {x y : ℕ × ℕ × ℕ}
    (hx : x ∈ fullTopSet p m bmax R I Jc)
    (hy : y ∈ fullTopSet p m bmax R I Jc)
    (hden : collisionDenom p m l hl K x = collisionDenom p m l hl K y) : x = y := by
  classical
  have hexp : denomExp p m l hl x = denomExp p m l hl y := by
    apply monomial_one_eq_of_eq (K := K)
    rw [← collisionDenom_eq_monomial p m l hl K x,
      ← collisionDenom_eq_monomial p m l hl K y]
    exact hden
  obtain ⟨hxS, _⟩ := (mem_fullTopSet p m bmax R I Jc).mp hx
  obtain ⟨hyS, _⟩ := (mem_fullTopSet p m bmax R I Jc).mp hy
  obtain ⟨hxR, -, -, _⟩ := (mem_fullOrderSet p m bmax R I Jc).mp hxS
  obtain ⟨hyR, -, -, _⟩ := (mem_fullOrderSet p m bmax R I Jc).mp hyS
  have hval0 := congrArg (fun f : Fin l →₀ ℕ => f ⟨0, hl⟩) hexp
  simp only [denomExp, Finsupp.smul_apply, Finsupp.indicator_apply, denomSupport,
    Finset.mem_insert, true_or, dif_pos, smul_eq_mul, mul_one] at hval0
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
  exact fullTopSet_pair_injective p m bmax R I Jc hx hy hri

/-- The full collision polynomial is nonzero when the full top set is nonempty. -/
theorem fullNormalizedCollisionPolynomial_ne_zero (p m l : ℕ) [Fact p.Prime] (hl : 0 < l)
    (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (hRpos : ∀ r ∈ R, 0 < r) (hrlR : ∀ r ∈ R, r ∣ l)
    (Jc : ℕ → ℕ → ℕ → K)
    (hJne : (fullTopSet p m bmax R I Jc).Nonempty) :
    fullNormalizedCollisionPolynomial (K := K) p m l hl bmax R I Jc ≠ 0 := by
  classical
  let T := fullTopSet p m bmax R I Jc
  have hcoeffne : ∀ x ∈ T, fullCollisionCoeff p m Jc x ≠ 0 :=
    fun x hx => fullCollisionCoeff_ne_zero_of_mem_top p m bmax R I Jc hx
  obtain ⟨x0, hx0⟩ := hJne
  let R0 : Fin l →₀ ℕ := ∑ y ∈ T.erase x0, denomExp p m l hl y
  have hdistinct : ∀ x ∈ T, x ≠ x0 →
      (∑ y ∈ T.erase x, denomExp p m l hl y) ≠ R0 := by
    intro x hx hne hex
    have htotx := Finset.add_sum_erase T (fun y => denomExp p m l hl y) hx
    have htot0 := Finset.add_sum_erase T (fun y => denomExp p m l hl y) hx0
    have hsum_eq : denomExp p m l hl x = denomExp p m l hl x0 := by
      have h1 : denomExp p m l hl x + (∑ y ∈ T.erase x, denomExp p m l hl y) =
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
    exact hne (fullCollisionDenom_injective_on_top p m l hl bmax R I hRpos hrlR Jc
      hx hx0 hden)
  have hcoeffR0 :
      (fullNormalizedCollisionPolynomial (K := K) p m l hl bmax R I Jc).coeff R0 =
        fullCollisionCoeff p m Jc x0 := by
    unfold fullNormalizedCollisionPolynomial
    change (∑ x ∈ T, MvPolynomial.C (fullCollisionCoeff p m Jc x) *
      ∏ y ∈ T.erase x, collisionDenom p m l hl K y).coeff R0 = _
    rw [MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single x0]
    · have hprod := prod_collisionDenom_eq_monomial p m l hl K T
        (fun y => collisionDenom p m l hl K y)
        (fun y => collisionDenom_eq_monomial p m l hl K y) (T.erase x0)
      have hprod' : (∏ y ∈ T.erase x0, collisionDenom p m l hl K y) =
          MvPolynomial.monomial R0 (1 : K) := by
        simpa only [T, R0] using hprod
      rw [hprod', MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
      simp
    · intro x hxT hne
      have hprod := prod_collisionDenom_eq_monomial p m l hl K T
        (fun y => collisionDenom p m l hl K y)
        (fun y => collisionDenom_eq_monomial p m l hl K y) (T.erase x)
      have hprod' : (∏ y ∈ T.erase x, collisionDenom p m l hl K y) =
          MvPolynomial.monomial (∑ y ∈ T.erase x, denomExp p m l hl y) (1 : K) := by
        simpa only [T] using hprod
      rw [hprod', MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
      have hne' : (∑ y ∈ T.erase x, denomExp p m l hl y) ≠ R0 := hdistinct x hxT hne
      rw [if_neg hne']
    · intro hnot
      exact absurd hx0 hnot
  intro hzero
  have hc0 : fullCollisionCoeff p m Jc x0 = 0 := by
    rw [← hcoeffR0, hzero]
    simp
  exact hcoeffne x0 hx0 hc0

/-! ### Full-top collision polynomial in `Option (Fin l)` variables and norm descent -/

/-- Full collision polynomial with the `none` variable unused; same encoding as
`collisionPolyOption`. -/
noncomputable def fullCollisionPolyOption (p m l : ℕ) [Fact p.Prime] (hl : 0 < l)
    (bmax : ℕ → ℕ) (R I : Finset ℕ) (Jc : ℕ → ℕ → ℕ → K) :
    MvPolynomial (Option (Fin l)) K :=
  MvPolynomial.rename (Option.some : Fin l → Option (Fin l))
    (fullNormalizedCollisionPolynomial (K := K) p m l hl bmax R I Jc)

lemma fullCollisionPolyOption_ne_zero (p m l : ℕ) [Fact p.Prime] (hl : 0 < l)
    (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (hRpos : ∀ r ∈ R, 0 < r) (hrlR : ∀ r ∈ R, r ∣ l)
    (Jc : ℕ → ℕ → ℕ → K)
    (hJne : (fullTopSet p m bmax R I Jc).Nonempty) :
    fullCollisionPolyOption (K := K) p m l hl bmax R I Jc ≠ 0 := by
  classical
  have hPne := fullNormalizedCollisionPolynomial_ne_zero (K := K) p m l hl bmax R I
    hRpos hrlR Jc hJne
  intro h0
  apply hPne
  have hinj := MvPolynomial.rename_injective (R := K)
    (Option.some : Fin l → Option (Fin l)) (Option.some_injective (Fin l))
  apply hinj
  rw [map_zero]
  exact h0

/-- Norm descent for the full-top collision polynomial: if the full top set is
nonempty, there are `d, G', G` with `G ≠ 0`, `G = clearedNormPolynomial l G'`, the norm identity
and coefficient integrality for the full collision polynomial. -/
theorem exists_cleared_norm_polynomial_full
    {Fql : Type*} [Field Fql]
    [Algebra (RatFunc Fql) K] [Algebra Fql K] [IsScalarTower Fql (RatFunc Fql) K]
    [Algebra (Polynomial Fql) K] [IsScalarTower (Polynomial Fql) (RatFunc Fql) K]
    [FiniteDimensional (RatFunc Fql) K] [IsGalois (RatFunc Fql) K]
    [Fintype (K ≃ₐ[RatFunc Fql] K)]
    (p m l : ℕ) [Fact p.Prime] (hl : 0 < l)
    (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (hRpos : ∀ r ∈ R, 0 < r) (hrlR : ∀ r ∈ R, r ∣ l)
    (Jc : ℕ → ℕ → ℕ → K)
    (hJne : (fullTopSet p m bmax R I Jc).Nonempty) :
    ∃ (d : Polynomial Fql) (G' : MvPolynomial (Option (Fin l)) (Polynomial Fql))
      (G : MvPolynomial (Option (Fin l)) Fql),
      d ≠ 0 ∧ G' ≠ 0 ∧ G ≠ 0 ∧
      G = clearedNormPolynomial (Fql := Fql) l G' ∧
      MvPolynomial.map (algebraMap (Polynomial Fql) K) G' =
        ∏ τ : K ≃ₐ[RatFunc Fql] K,
          MvPolynomial.C (algebraMap (Polynomial Fql) K d) *
            MvPolynomial.map (τ : K →+* K)
              (fullCollisionPolyOption (K := K) p m l hl bmax R I Jc) ∧
      (∀ (τ : K ≃ₐ[RatFunc Fql] K) (μ : Option (Fin l) →₀ ℕ),
        IsIntegral (Polynomial Fql)
          (algebraMap (Polynomial Fql) K d * τ (
            (fullCollisionPolyOption (K := K) p m l hl bmax R I Jc).coeff μ))) := by
  classical
  let P : MvPolynomial (Fin l) K :=
    fullNormalizedCollisionPolynomial (K := K) p m l hl bmax R I Jc
  let Gs : MvPolynomial (Option (Fin l)) K :=
    fullCollisionPolyOption (K := K) p m l hl bmax R I Jc
  have hPne : P ≠ 0 :=
    fullNormalizedCollisionPolynomial_ne_zero (K := K) p m l hl bmax R I hRpos hrlR Jc hJne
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


lemma fullPairTopOrder_eq_zero_imp_all (p m : ℕ) [Fact p.Prime] (bmax : ℕ → ℕ)
    (Jc : ℕ → ℕ → ℕ → K)
    (hzero : ∀ r i ρ, p ^ m * (bmax r + 1) < ρ → Jc r i ρ = 0)
    {r i : ℕ} (h : fullPairTopOrder p m bmax Jc r i = 0) {ρ : ℕ} (hρ : 1 ≤ ρ) :
    Jc r i ρ = 0 := by
  by_cases hr : ρ ≤ p ^ m * (bmax r + 1)
  · exact fullPairTopOrder_eq_zero_imp p m bmax Jc h hρ hr
  · exact hzero r i ρ (Nat.lt_of_not_le hr)

lemma sum_pairSet (R I : Finset ℕ) (f : ℕ × ℕ → K) :
    (∑ r ∈ R, ∑ i ∈ I, f (r, i)) = ∑ p ∈ pairSet R I, f p := by
  classical
  rw [pairSet, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.sum_image]
    intro i _ i' _ h
    exact congrArg Prod.snd h
  · intro r hr r' hr' hne
    refine Finset.disjoint_left.mpr ?_
    intro x hx hx'
    simp only [Finset.mem_image] at hx hx'
    obtain ⟨i, hi, rfl⟩ := hx
    obtain ⟨i', hi', h⟩ := hx'
    exact hne (congrArg Prod.fst h).symm

/-- **Combinatorial specialization.** If the full collision system holds at every positive
total pole order `D`, then at the maximal total weight `D = max p^i rho` only full-top triples
contribute, giving the full-top collision equation with no `hInactive`. -/
theorem inPrime_fullTopSet_collision
    (p m N : ℕ) [Fact p.Prime] (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (Jc : ℕ → ℕ → ℕ → K)
    (hzero : ∀ r i ρ, p ^ m * (bmax r + 1) < ρ → Jc r i ρ = 0)
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (hcoll : ∀ D : ℕ, 1 ≤ D →
      InPrime P (∑ r ∈ R, ∑ i ∈ I,
        if p ^ i ∣ D then
          (((algebraMap Fq[X] K (Urank (Fq := Fq) r N))⁻¹) ^ (p ^ m) *
            Jc r i (D / p ^ i)) ^ (p ^ i)
        else 0)) :
    InPrime P
      (∑ x ∈ fullTopSet p m bmax R I Jc,
        (((algebraMap Fq[X] K (Urank (Fq := Fq) x.1 N))⁻¹) ^ (p ^ m) *
          Jc x.1 x.2.1 x.2.2) ^ (p ^ x.2.1)) := by
  classical
  let S := fullOrderSet p m bmax R I Jc
  let T := fullTopSet p m bmax R I Jc
  let D : ℕ := S.sup (fun y : ℕ × ℕ × ℕ => p ^ y.2.1 * y.2.2)
  have htop_le_D : ∀ r ∈ R, ∀ i ∈ I,
      p ^ i * fullPairTopOrder p m bmax Jc r i ≤ D := by
    intro r hr i hi
    by_cases hpos : 0 < fullPairTopOrder p m bmax Jc r i
    · have hmem : (r, i, fullPairTopOrder p m bmax Jc r i) ∈ S :=
        (mem_fullOrderSet p m bmax R I Jc).mpr ⟨hr, hi, hpos, rfl⟩
      have h := Finset.le_sup (f := fun y : ℕ × ℕ × ℕ => p ^ y.2.1 * y.2.2) hmem
      simpa [D, S] using h
    · have hzero' : fullPairTopOrder p m bmax Jc r i = 0 := by omega
      simp [hzero']
  by_cases hTne : T.Nonempty
  swap
  · have hTempty : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hTne
    show InPrime P (∑ x ∈ T,
      (((algebraMap Fq[X] K (Urank (Fq := Fq) x.1 N))⁻¹) ^ (p ^ m) *
        Jc x.1 x.2.1 x.2.2) ^ (p ^ x.2.1))
    rw [hTempty]
    simpa using inPrime_zero (P := P)
  have hSne : S.Nonempty := by
    obtain ⟨x, hx⟩ := hTne
    exact ⟨x, ((mem_fullTopSet p m bmax R I Jc).mp hx).1⟩
  obtain ⟨x0, hx0S, hD_eq⟩ := Finset.exists_mem_eq_sup S hSne
    (fun y : ℕ × ℕ × ℕ => p ^ y.2.1 * y.2.2)
  have hD_pos : 1 ≤ D := by
    have hx0 := (mem_fullOrderSet p m bmax R I Jc).mp hx0S
    have hρ1 : 1 ≤ fullPairTopOrder p m bmax Jc x0.1 x0.2.1 :=
      (fullPairTopOrder_mem p m bmax Jc hx0.2.2.1).1
    have hi1 : 1 ≤ p ^ x0.2.1 := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    have hprod : 1 ≤ p ^ x0.2.1 * fullPairTopOrder p m bmax Jc x0.1 x0.2.1 := by
      rcases Nat.eq_zero_or_pos x0.2.2 with hzeroρ | hpos
      · rw [← hx0.2.2.2, hzeroρ] at hρ1; omega
      · have htop_eq : x0.2.2 = fullPairTopOrder p m bmax Jc x0.1 x0.2.1 := hx0.2.2.2
        rw [← htop_eq]
        exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hD_eq' : D = p ^ x0.2.1 * x0.2.2 := by
      have := hD_eq
      dsimp only [D]
      rw [this]
    rw [hD_eq']
    have : x0.2.2 = fullPairTopOrder p m bmax Jc x0.1 x0.2.1 := hx0.2.2.2
    rw [this]
    exact hprod
  have hpair_eq : ∀ r ∈ R, ∀ i ∈ I,
      (if p ^ i ∣ D then
          (((algebraMap Fq[X] K (Urank (Fq := Fq) r N))⁻¹) ^ (p ^ m) *
            Jc r i (D / p ^ i)) ^ (p ^ i)
        else 0) =
      (if 0 < fullPairTopOrder p m bmax Jc r i ∧
          p ^ i * fullPairTopOrder p m bmax Jc r i = D then
          (((algebraMap Fq[X] K (Urank (Fq := Fq) r N))⁻¹) ^ (p ^ m) *
            Jc r i (fullPairTopOrder p m bmax Jc r i)) ^ (p ^ i)
        else 0) := by
    intro r hr i hi
    have hle := htop_le_D r hr i hi
    by_cases hpos : 0 < fullPairTopOrder p m bmax Jc r i
    swap
    · have htop0 : fullPairTopOrder p m bmax Jc r i = 0 := by omega
      have hcond : ¬ (0 < fullPairTopOrder p m bmax Jc r i ∧
          p ^ i * fullPairTopOrder p m bmax Jc r i = D) := by simp [htop0]
      rw [if_neg hcond]
      by_cases hdiv : p ^ i ∣ D
      · rw [if_pos hdiv]
        have hmpos : 1 ≤ D / p ^ i := by
          rcases hdiv with ⟨k, hk⟩
          have hpi : 0 < p ^ i := pow_pos (Fact.out : p.Prime).pos i
          have hkpos : 0 < k := by
            by_contra hk0
            have hkzero : k = 0 := by omega
            rw [hkzero, mul_zero] at hk
            omega
          rw [hk, Nat.mul_div_cancel_left _ hpi]
          exact hkpos
        have hJ0 : Jc r i (D / p ^ i) = 0 :=
          fullPairTopOrder_eq_zero_imp_all p m bmax Jc hzero htop0 hmpos
        rw [hJ0, mul_zero, zero_pow (pow_ne_zero i (Fact.out : p.Prime).ne_zero)]
      · rw [if_neg hdiv]
    · by_cases hlt : p ^ i * fullPairTopOrder p m bmax Jc r i < D
      · have hcond : ¬ (0 < fullPairTopOrder p m bmax Jc r i ∧
            p ^ i * fullPairTopOrder p m bmax Jc r i = D) := by omega
        rw [if_neg hcond]
        by_cases hdiv : p ^ i ∣ D
        · rw [if_pos hdiv]
          have hm_gt : fullPairTopOrder p m bmax Jc r i < D / p ^ i := by
            rcases hdiv with ⟨k, hk⟩
            have hpi : 0 < p ^ i := pow_pos (Fact.out : p.Prime).pos i
            rw [hk, Nat.mul_div_cancel_left _ hpi]
            exact (Nat.mul_lt_mul_left hpi).mp (by simpa [hk] using hlt)
          have hJ0 : Jc r i (D / p ^ i) = 0 := by
            by_cases hrange : D / p ^ i ≤ p ^ m * (bmax r + 1)
            · by_contra hne
              have := le_fullPairTopOrder p m bmax Jc (by omega) hrange hne
              omega
            · exact hzero r i _ (Nat.lt_of_not_le hrange)
          rw [hJ0, mul_zero, zero_pow (pow_ne_zero i (Fact.out : p.Prime).ne_zero)]
        · rw [if_neg hdiv]
      · have heq : p ^ i * fullPairTopOrder p m bmax Jc r i = D := by omega
        have hcond : 0 < fullPairTopOrder p m bmax Jc r i ∧
            p ^ i * fullPairTopOrder p m bmax Jc r i = D := ⟨hpos, heq⟩
        rw [if_pos hcond]
        have hdiv : p ^ i ∣ D := ⟨fullPairTopOrder p m bmax Jc r i, heq.symm⟩
        rw [if_pos hdiv]
        have hpi : 0 < p ^ i := pow_pos (Fact.out : p.Prime).pos i
        have hquot : D / p ^ i = fullPairTopOrder p m bmax Jc r i := by
          rw [← heq, Nat.mul_div_cancel_left _ hpi]
        rw [hquot]
  have hsum_hcoll := hcoll D hD_pos
  have hsum_rewrite :
      (∑ r ∈ R, ∑ i ∈ I,
        if p ^ i ∣ D then
          (((algebraMap Fq[X] K (Urank (Fq := Fq) r N))⁻¹) ^ (p ^ m) *
            Jc r i (D / p ^ i)) ^ (p ^ i)
        else 0) =
      (∑ r ∈ R, ∑ i ∈ I,
        if 0 < fullPairTopOrder p m bmax Jc r i ∧
            p ^ i * fullPairTopOrder p m bmax Jc r i = D then
          (((algebraMap Fq[X] K (Urank (Fq := Fq) r N))⁻¹) ^ (p ^ m) *
            Jc r i (fullPairTopOrder p m bmax Jc r i)) ^ (p ^ i)
        else 0) := by
    refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun i hi => ?_
    exact hpair_eq r hr i hi
  rw [hsum_rewrite] at hsum_hcoll
  let φ : ℕ × ℕ → ℕ × ℕ × ℕ := fun x =>
    (x.1, x.2, fullPairTopOrder p m bmax Jc x.1 x.2)
  let U : ℕ → K := fun r => (algebraMap Fq[X] K (Urank (Fq := Fq) r N))⁻¹ ^ (p ^ m)
  have hpair_sum :
      (∑ r ∈ R, ∑ i ∈ I,
        if 0 < fullPairTopOrder p m bmax Jc r i ∧
            p ^ i * fullPairTopOrder p m bmax Jc r i = D then
          (((algebraMap Fq[X] K (Urank (Fq := Fq) r N))⁻¹) ^ (p ^ m) *
            Jc r i (fullPairTopOrder p m bmax Jc r i)) ^ (p ^ i)
        else 0) =
      ∑ x ∈ pairSet R I,
        if 0 < fullPairTopOrder p m bmax Jc x.1 x.2 ∧
            p ^ x.2 * fullPairTopOrder p m bmax Jc x.1 x.2 = D then
          (U x.1 * Jc x.1 x.2 (fullPairTopOrder p m bmax Jc x.1 x.2)) ^ (p ^ x.2)
        else 0 := by
    exact sum_pairSet R I (fun x : ℕ × ℕ =>
      if 0 < fullPairTopOrder p m bmax Jc x.1 x.2 ∧
          p ^ x.2 * fullPairTopOrder p m bmax Jc x.1 x.2 = D then
        (U x.1 * Jc x.1 x.2 (fullPairTopOrder p m bmax Jc x.1 x.2)) ^ (p ^ x.2)
      else 0)
  rw [hpair_sum] at hsum_hcoll
  let Q : ℕ × ℕ → Prop := fun x =>
    0 < fullPairTopOrder p m bmax Jc x.1 x.2 ∧
      p ^ x.2 * fullPairTopOrder p m bmax Jc x.1 x.2 = D
  have hT_image : T = ((pairSet R I).filter Q).image φ := by
    ext y
    constructor
    · intro hy
      have hyT := (mem_fullTopSet p m bmax R I Jc).mp hy
      have hyS := (mem_fullOrderSet p m bmax R I Jc).mp hyT.1
      have hpair : (y.1, y.2.1) ∈ pairSet R I := mem_pairSet.mpr ⟨hyS.1, hyS.2.1⟩
      refine Finset.mem_image.mpr ⟨(y.1, y.2.1), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨hpair, ?_, ?_⟩
        · simpa [Q, hyS.2.2.2] using hyS.2.2.1
        · simpa [Q, D, S, hyS.2.2.2] using hyT.2
      · apply Prod.ext
        · rfl
        · apply Prod.ext
          · rfl
          · exact hyS.2.2.2.symm
    · intro hy
      rw [Finset.mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [Finset.mem_filter] at hx
      obtain ⟨hpair, hpos, hmax⟩ := hx
      rw [mem_pairSet] at hpair
      obtain ⟨hr, hi⟩ := hpair
      rw [mem_fullTopSet]
      refine ⟨(mem_fullOrderSet p m bmax R I Jc).mpr ⟨hr, hi, hpos, rfl⟩, ?_⟩
      simpa [Q, D, S] using hmax
  have hinjOn : Set.InjOn φ ((pairSet R I).filter Q) := by
    intro x hx y hy hxy
    have h1 := congrArg (fun z : ℕ × ℕ × ℕ => (z.1, z.2.1)) hxy
    simpa [φ] using h1
  have hRHS_eq :
      (∑ x ∈ T,
        (((algebraMap Fq[X] K (Urank (Fq := Fq) x.1 N))⁻¹) ^ (p ^ m) *
          Jc x.1 x.2.1 x.2.2) ^ (p ^ x.2.1)) =
      ∑ x ∈ pairSet R I, if Q x then (U x.1 * Jc x.1 x.2 (fullPairTopOrder p m bmax Jc x.1 x.2)) ^ (p ^ x.2) else 0 := by
    rw [hT_image, ← Finset.sum_filter]
    rw [Finset.sum_image hinjOn]
  rw [hRHS_eq]
  exact hsum_hcoll



lemma fullTopSet_nonempty_of_ne (p m : ℕ) [Fact p.Prime] (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (Jc : ℕ → ℕ → ℕ → K) {r i ρ : ℕ} (hr : r ∈ R) (hi : i ∈ I)
    (h1 : 1 ≤ ρ) (h2 : ρ ≤ p ^ m * (bmax r + 1)) (hne : Jc r i ρ ≠ 0) :
    (fullTopSet p m bmax R I Jc).Nonempty := by
  classical
  have hpos := fullPairTopOrder_pos_of_ne p m bmax Jc h1 h2 hne
  exact fullTopSet_nonempty p m bmax R I Jc
    ((fullOrderSet_nonempty_iff p m bmax R I Jc).mpr ⟨r, hr, i, hi, hpos⟩)

/-- Detected-pair lemma: if the top-order coefficient equals `(-1)^(bmax r+1) * H` with
`H ≠ 0`, then the pair-top order exceeds `bmax r`, hence lies strictly beyond the lower
derivative orders. -/
lemma fullPairTopOrder_gt_bmax_of_sign_mul_ne (p m : ℕ) [Fact p.Prime] (bmax : ℕ → ℕ)
    (Jc : ℕ → ℕ → ℕ → K) {r i h : ℕ} {H : K}
    (hJc : Jc r i (p ^ m * (bmax r + 1) - h) = (-1 : K) ^ (bmax r + 1) * H)
    (hh : h < p ^ m) (hne : H ≠ 0) :
    bmax r < fullPairTopOrder p m bmax Jc r i := by
  refine fullPairTopOrder_gt_bmax_of_ne p m bmax Jc hh ?_
  rw [hJc]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hne

end CarlitzAxSchanuel

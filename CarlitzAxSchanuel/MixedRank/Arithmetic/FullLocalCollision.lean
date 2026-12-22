module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.LocalJets
public import CarlitzAxSchanuel.MixedRank.Arithmetic.CollisionPolynomial

@[expose] public section

set_option warningAsError false

set_option maxHeartbeats 1200000

/-!
# Full local-jet top set and nonzero collision polynomial

Using `fullJetCoeff` (`J_{r,i,ρ}`) from `LocalJets.lean` and the denominator-monomial API
from `CollisionPolynomial.lean`, we define:

* `fullJetActive` and `pairTopRho`: for each pair `(r, i)`, select the largest pole order
  `0 < ρ ≤ p^m * (bmax r + 1)` with `fullJetCoeff ... r i ρ ≠ 0`.
* `fullTopWeight` and `jetTopSet`: the triples `(r, i, pairTopRho r i)` attaining the maximal
  total pole weight `p^i * ρ`.
* `pairTopRho_gt_mul_bmax_of_jet_ne_zero`: a nonzero top-`b` Taylor jet forces
  `fullJetActive` with `p^m * bmax r < pairTopRho`.
* `fullCollisionPoly`: the denominator-cleared collision polynomial over `K` in the
  conjugate-factor variables `Z_0, ..., Z_{l-1}`, together with its clearing identity
  `aeval_fullCollisionPoly` and nonvanishing `fullCollisionPoly_ne_zero`.
-/

namespace CarlitzAxSchanuel

open Polynomial CarlitzAxSchanuel.Arithmetic

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {K : Type*} [Field K] [Algebra (RatFunc Fq) K]

section FullTopSet

/-- Whether the pair `(r, i)` has at least one nonzero `fullJetCoeff` at some positive pole
order `ρ ≤ p^m * (bmax r + 1)`. -/
def fullJetActive (B : ℕ) (J : ThetaShiftJets (Fq := Fq) K B)
    (p m : ℕ) {n : ℕ → ℕ} (bmax : ℕ → ℕ)
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) (r i : ℕ) : Prop :=
  ∃ ρ : ℕ, 0 < ρ ∧ ρ ≤ p ^ m * (bmax r + 1) ∧
    fullJetCoeff (Fq := Fq) B J p m bmax a c σ r i ρ ≠ 0

/-- The largest pole order `0 < ρ ≤ p^m * (bmax r + 1)` with nonzero `fullJetCoeff`, or `0`
if all `fullJetCoeff` for the pair `(r, i)` vanish. -/
noncomputable def pairTopRho (B : ℕ) (J : ThetaShiftJets (Fq := Fq) K B)
    (p m : ℕ) {n : ℕ → ℕ} (bmax : ℕ → ℕ)
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) (r i : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 (p ^ m * (bmax r + 1))).filter
    (fun ρ => fullJetCoeff (Fq := Fq) B J p m bmax a c σ r i ρ ≠ 0)).sup id

lemma fullJetCoeff_eq_zero_of_gt (B : ℕ) (J : ThetaShiftJets (Fq := Fq) K B)
    (p m : ℕ) {n : ℕ → ℕ} (bmax : ℕ → ℕ)
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) (r i ρ : ℕ)
    (hgt : p ^ m * (bmax r + 1) < ρ) :
    fullJetCoeff (Fq := Fq) B J p m bmax a c σ r i ρ = 0 := by
  unfold fullJetCoeff
  refine Finset.sum_eq_zero fun b hb => ?_
  have hb_le : b ≤ bmax r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  have hnot : ¬ ρ ≤ p ^ m * (b + 1) := by
    have := Nat.mul_le_mul_left (p ^ m) (Nat.add_le_add_right hb_le 1)
    omega
  simp [hnot]

lemma fullJetCoeff_eq_zero_of_not_active (B : ℕ) (J : ThetaShiftJets (Fq := Fq) K B)
    (p m : ℕ) {n : ℕ → ℕ} (bmax : ℕ → ℕ)
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) {r i : ℕ}
    (hnot : ¬ fullJetActive (Fq := Fq) B J p m bmax a c σ r i)
    {ρ : ℕ} (hρ : 0 < ρ) :
    fullJetCoeff (Fq := Fq) B J p m bmax a c σ r i ρ = 0 := by
  by_cases hle : ρ ≤ p ^ m * (bmax r + 1)
  · by_contra hne
    exact hnot ⟨ρ, hρ, hle, hne⟩
  · exact fullJetCoeff_eq_zero_of_gt B J p m bmax a c σ r i ρ (by omega)

lemma pairTopRho_spec (B : ℕ) (J : ThetaShiftJets (Fq := Fq) K B)
    (p m : ℕ) {n : ℕ → ℕ} (bmax : ℕ → ℕ)
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) {r i : ℕ}
    (hact : fullJetActive (Fq := Fq) B J p m bmax a c σ r i) :
    0 < pairTopRho (Fq := Fq) B J p m bmax a c σ r i ∧
    pairTopRho (Fq := Fq) B J p m bmax a c σ r i ≤ p ^ m * (bmax r + 1) ∧
    fullJetCoeff (Fq := Fq) B J p m bmax a c σ r i
      (pairTopRho (Fq := Fq) B J p m bmax a c σ r i) ≠ 0 ∧
    ∀ ρ : ℕ, pairTopRho (Fq := Fq) B J p m bmax a c σ r i < ρ →
      fullJetCoeff (Fq := Fq) B J p m bmax a c σ r i ρ = 0 := by
  classical
  let s : Finset ℕ := (Finset.Icc 1 (p ^ m * (bmax r + 1))).filter
    (fun ρ => fullJetCoeff (Fq := Fq) B J p m bmax a c σ r i ρ ≠ 0)
  have hne : s.Nonempty := by
    obtain ⟨ρ, hρpos, hρle, hρne⟩ := hact
    exact ⟨ρ, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hρpos, hρle⟩, hρne⟩⟩
  obtain ⟨ρ₀, hρ₀mem, hρ₀eq⟩ := Finset.exists_mem_eq_sup s hne id
  have htop : pairTopRho (Fq := Fq) B J p m bmax a c σ r i = ρ₀ := by
    simpa [pairTopRho, s] using hρ₀eq
  obtain ⟨hρ₀Icc, hρ₀ne⟩ := Finset.mem_filter.mp hρ₀mem
  obtain ⟨hρ₀1, hρ₀le⟩ := Finset.mem_Icc.mp hρ₀Icc
  refine ⟨by omega, by omega, by rwa [htop], fun ρ hlt => ?_⟩
  by_cases hle : ρ ≤ p ^ m * (bmax r + 1)
  · by_contra hρne
    have hmem : ρ ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩, hρne⟩
    have hle_sup : ρ ≤ pairTopRho (Fq := Fq) B J p m bmax a c σ r i := by
      simpa [pairTopRho, s] using Finset.le_sup (f := id) hmem
    omega
  · exact fullJetCoeff_eq_zero_of_gt B J p m bmax a c σ r i ρ (by omega)

lemma le_pairTopRho_of_ne_zero (B : ℕ) (J : ThetaShiftJets (Fq := Fq) K B)
    (p m : ℕ) {n : ℕ → ℕ} (bmax : ℕ → ℕ)
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) {r i ρ : ℕ}
    (hρpos : 0 < ρ) (hρle : ρ ≤ p ^ m * (bmax r + 1))
    (hne : fullJetCoeff (Fq := Fq) B J p m bmax a c σ r i ρ ≠ 0) :
    ρ ≤ pairTopRho (Fq := Fq) B J p m bmax a c σ r i := by
  classical
  have hmem : ρ ∈ (Finset.Icc 1 (p ^ m * (bmax r + 1))).filter
      (fun ρ => fullJetCoeff (Fq := Fq) B J p m bmax a c σ r i ρ ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hρpos, hρle⟩, hne⟩
  simpa [pairTopRho] using Finset.le_sup (f := id) hmem

/-- **Detected-pair bound.** For `ρ = p^m * (bmax r + 1) - h` with `h < p^m`,
lower derivative orders `b < bmax r` cannot contribute, so a nonzero top-`b` Taylor jet
forces `fullJetActive` and `p^m * bmax r < pairTopRho`. -/
theorem pairTopRho_gt_mul_bmax_of_jet_ne_zero
    (B : ℕ) (J : ThetaShiftJets (Fq := Fq) K B)
    (p m : ℕ) [Fact p.Prime] {n : ℕ → ℕ} (bmax : ℕ → ℕ)
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) (r i h : ℕ) (hh : h < p ^ m)
    (hjet : (∑ ν : Fin (n r), J.jet (a r i (bmax r) ν) h * σ (c r i (bmax r) ν)) ≠ 0) :
    fullJetActive (Fq := Fq) B J p m bmax a c σ r i ∧
    p ^ m * bmax r < pairTopRho (Fq := Fq) B J p m bmax a c σ r i := by
  let ρ : ℕ := p ^ m * (bmax r + 1) - h
  have hsplit : p ^ m * (bmax r + 1) = p ^ m * bmax r + p ^ m := by ring
  have hρ_gt : p ^ m * bmax r < ρ := by omega
  have hρ_pos : 0 < ρ := by omega
  have hρ_le : ρ ≤ p ^ m * (bmax r + 1) := by omega
  have hfj : fullJetCoeff (Fq := Fq) B J p m bmax a c σ r i ρ =
      (-1 : K) ^ (bmax r + 1) *
        ∑ ν : Fin (n r), J.jet (a r i (bmax r) ν) h * σ (c r i (bmax r) ν) := by
    unfold fullJetCoeff
    have hmem : bmax r ∈ Finset.range (bmax r + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
    rw [← Finset.add_sum_erase _ _ hmem]
    have hrest : ∑ b ∈ (Finset.range (bmax r + 1)).erase (bmax r),
        (if ρ ≤ p ^ m * (b + 1) then
          (-1 : K) ^ (b + 1) *
            ∑ ν : Fin (n r), J.jet (a r i b ν) (p ^ m * (b + 1) - ρ) * σ (c r i b ν)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun b hb => ?_
      have hne : b ≠ bmax r := (Finset.mem_erase.mp hb).1
      have hlt : b < bmax r :=
        lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hb).2)) hne
      have hnot : ¬ ρ ≤ p ^ m * (b + 1) := by
        have hle' : b + 1 ≤ bmax r := by omega
        have := Nat.mul_le_mul_left (p ^ m) hle'
        omega
      simp [hnot]
    rw [hrest, add_zero, if_pos hρ_le]
    have hsub : p ^ m * (bmax r + 1) - ρ = h := by omega
    rw [hsub]
  have hfj_ne : fullJetCoeff (Fq := Fq) B J p m bmax a c σ r i ρ ≠ 0 := by
    rw [hfj]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hjet
  have hact : fullJetActive (Fq := Fq) B J p m bmax a c σ r i := ⟨ρ, hρ_pos, hρ_le, hfj_ne⟩
  have hle_top := le_pairTopRho_of_ne_zero B J p m bmax a c σ hρ_pos hρ_le hfj_ne
  exact ⟨hact, lt_of_lt_of_le hρ_gt hle_top⟩

/-- The set of pairs `(r, i) ∈ R × I` with at least one nonzero `fullJetCoeff`. -/
noncomputable def activeFullPairSet (B : ℕ) (J : ThetaShiftJets (Fq := Fq) K B)
    (p m : ℕ) {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) : Finset (ℕ × ℕ) := by
  classical
  exact (R ×ˢ I).filter (fun ri => fullJetActive (Fq := Fq) B J p m bmax a c σ ri.1 ri.2)

/-- The maximal total pole weight `p^i * pairTopRho r i` across active pairs `(r, i)`. -/
noncomputable def fullTopWeight (B : ℕ) (J : ThetaShiftJets (Fq := Fq) K B)
    (p m : ℕ) {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) : ℕ :=
  (activeFullPairSet (Fq := Fq) B J p m bmax R I a c σ).sup
    (fun ri => p ^ ri.2 * pairTopRho (Fq := Fq) B J p m bmax a c σ ri.1 ri.2)

/-- The set of top triples `(r, i, pairTopRho r i)` attaining the maximal total pole weight
`fullTopWeight`. -/
noncomputable def jetTopSet (B : ℕ) (J : ThetaShiftJets (Fq := Fq) K B)
    (p m : ℕ) {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) : Finset (ℕ × ℕ × ℕ) := by
  classical
  exact ((activeFullPairSet (Fq := Fq) B J p m bmax R I a c σ).filter (fun ri =>
    p ^ ri.2 * pairTopRho (Fq := Fq) B J p m bmax a c σ ri.1 ri.2 =
      fullTopWeight (Fq := Fq) B J p m bmax R I a c σ)).image
    (fun ri => (ri.1, ri.2, pairTopRho (Fq := Fq) B J p m bmax a c σ ri.1 ri.2))

lemma mem_jetTopSet (B : ℕ) (J : ThetaShiftJets (Fq := Fq) K B)
    (p m : ℕ) {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) {x : ℕ × ℕ × ℕ} :
    x ∈ jetTopSet (Fq := Fq) B J p m bmax R I a c σ ↔
      x.1 ∈ R ∧ x.2.1 ∈ I ∧
      fullJetActive (Fq := Fq) B J p m bmax a c σ x.1 x.2.1 ∧
      x.2.2 = pairTopRho (Fq := Fq) B J p m bmax a c σ x.1 x.2.1 ∧
      p ^ x.2.1 * x.2.2 = fullTopWeight (Fq := Fq) B J p m bmax R I a c σ := by
  classical
  rcases x with ⟨r, i, ρ⟩
  simp only [jetTopSet, activeFullPairSet, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨r', i'⟩, ⟨⟨⟨hr', hi'⟩, hact'⟩, hw'⟩, h1, h2, h3⟩
    subst h1; subst h2; subst h3
    exact ⟨hr', hi', hact', rfl, hw'⟩
  · rintro ⟨hr, hi, hact, hρ, hw⟩
    subst hρ
    exact ⟨(r, i), ⟨⟨⟨hr, hi⟩, hact⟩, hw⟩, rfl, rfl, rfl⟩

lemma jetTopSet_nonempty (B : ℕ) (J : ThetaShiftJets (Fq := Fq) K B)
    (p m : ℕ) {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K)
    (hex : ∃ r ∈ R, ∃ i ∈ I, fullJetActive (Fq := Fq) B J p m bmax a c σ r i) :
    (jetTopSet (Fq := Fq) B J p m bmax R I a c σ).Nonempty := by
  classical
  obtain ⟨r, hr, i, hi, hact⟩ := hex
  have hne : (activeFullPairSet (Fq := Fq) B J p m bmax R I a c σ).Nonempty :=
    ⟨(r, i), by simp [activeFullPairSet, hr, hi, hact]⟩
  obtain ⟨⟨r₀, i₀⟩, hmem, heq⟩ := Finset.exists_mem_eq_sup _ hne
    (fun ri => p ^ ri.2 * pairTopRho (Fq := Fq) B J p m bmax a c σ ri.1 ri.2)
  refine ⟨(r₀, i₀, pairTopRho (Fq := Fq) B J p m bmax a c σ r₀ i₀), ?_⟩
  simp only [activeFullPairSet, Finset.mem_filter, Finset.mem_product] at hmem
  exact (mem_jetTopSet B J p m bmax R I a c σ).mpr
    ⟨hmem.1.1, hmem.1.2, hmem.2, rfl, heq.symm⟩

lemma fullTopWeight_pos (B : ℕ) (J : ThetaShiftJets (Fq := Fq) K B)
    (p m : ℕ) [Fact p.Prime] {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K)
    (hex : ∃ r ∈ R, ∃ i ∈ I, fullJetActive (Fq := Fq) B J p m bmax a c σ r i) :
    0 < fullTopWeight (Fq := Fq) B J p m bmax R I a c σ := by
  obtain ⟨⟨r, i, ρ⟩, hmem⟩ := jetTopSet_nonempty B J p m bmax R I a c σ hex
  obtain ⟨-, -, hact, hρ, hw⟩ := (mem_jetTopSet B J p m bmax R I a c σ).mp hmem
  dsimp only at hact hρ hw
  have hρpos : 0 < ρ := by rw [hρ]; exact (pairTopRho_spec B J p m bmax a c σ hact).1
  rw [← hw]
  exact mul_pos (pow_pos (Fact.out : p.Prime).pos i) hρpos

lemma jetTopSet_pair_injective (B : ℕ) (J : ThetaShiftJets (Fq := Fq) K B)
    (p m : ℕ) {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) {x y : ℕ × ℕ × ℕ}
    (hx : x ∈ jetTopSet (Fq := Fq) B J p m bmax R I a c σ)
    (hy : y ∈ jetTopSet (Fq := Fq) B J p m bmax R I a c σ)
    (hri : x.1 = y.1 ∧ x.2.1 = y.2.1) : x = y := by
  obtain ⟨-, -, -, hxρ, -⟩ := (mem_jetTopSet B J p m bmax R I a c σ).mp hx
  obtain ⟨-, -, -, hyρ, -⟩ := (mem_jetTopSet B J p m bmax R I a c σ).mp hy
  rcases x with ⟨rx, ix, ρx⟩
  rcases y with ⟨ry, iy, ρy⟩
  dsimp only at hri hxρ hyρ
  obtain ⟨rfl, rfl⟩ := hri
  rw [hxρ, hyρ]

/-- On `jetTopSet`, distinct triples have distinct denominator monomials. -/
lemma collisionDenom_injective_on_fullTop (B : ℕ) (J : ThetaShiftJets (Fq := Fq) K B)
    (p m l : ℕ) [Fact p.Prime] (hl : 0 < l)
    {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (hRpos : ∀ r ∈ R, 0 < r) (hrlR : ∀ r ∈ R, r ∣ l)
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) {x y : ℕ × ℕ × ℕ}
    (hx : x ∈ jetTopSet (Fq := Fq) B J p m bmax R I a c σ)
    (hy : y ∈ jetTopSet (Fq := Fq) B J p m bmax R I a c σ)
    (hden : collisionDenom p m l hl K x = collisionDenom p m l hl K y) : x = y := by
  classical
  have hexp : denomExp p m l hl x = denomExp p m l hl y := by
    apply monomial_one_eq_of_eq (K := K)
    rw [← collisionDenom_eq_monomial p m l hl K x,
        ← collisionDenom_eq_monomial p m l hl K y]
    exact hden
  obtain ⟨hxR, -, -, -, -⟩ := (mem_jetTopSet B J p m bmax R I a c σ).mp hx
  obtain ⟨hyR, -, -, -, -⟩ := (mem_jetTopSet B J p m bmax R I a c σ).mp hy
  have hval0 := congrArg (fun f : Fin l →₀ ℕ => f ⟨0, hl⟩) hexp
  simp only [denomExp, Finsupp.smul_apply, Finsupp.indicator_apply, denomSupport,
    Finset.mem_insert, true_or, dif_pos, smul_eq_mul, mul_one] at hval0
  have hpmpos : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have hi_eq : x.2.1 = y.2.1 :=
    Nat.pow_right_injective (Fact.out : p.Prime).two_le (Nat.mul_right_cancel hpmpos hval0)
  have hpat : ∀ k : ℕ, 0 < k → k < l → (x.1 ∣ k ↔ y.1 ∣ k) := by
    have key : ∀ (u v : ℕ × ℕ × ℕ), denomExp p m l hl u = denomExp p m l hl v →
        ∀ k : ℕ, 0 < k → k < l → u.1 ∣ k → v.1 ∣ k := by
      intro u v huv k hk hkl huk
      have ha := congrArg (fun f : Fin l →₀ ℕ => f ⟨k, hkl⟩) huv
      rw [denomExp_apply, denomExp_apply] at ha
      have hku : (⟨k, hkl⟩ : Fin l) = ⟨0, hl⟩ ∨ (u.1 ∣ k ∧ k ≠ 0) := Or.inr ⟨huk, hk.ne'⟩
      rw [if_pos hku] at ha
      by_contra hvk
      have hkv : ¬ ((⟨k, hkl⟩ : Fin l) = ⟨0, hl⟩ ∨ (v.1 ∣ k ∧ k ≠ 0)) := by
        intro h
        rcases h with h0 | ⟨h1, -⟩
        · have := congrArg Fin.val h0; simp at this; omega
        · exact hvk h1
      rw [if_neg hkv] at ha
      exact (ne_of_gt (mul_pos (pow_pos (Fact.out : p.Prime).pos _) hpmpos)) ha
    intro k hk hkl
    exact ⟨key x y hexp k hk hkl, key y x hexp.symm k hk hkl⟩
  have hr_eq : x.1 = y.1 :=
    eq_of_divisor_pattern hl (hRpos x.1 hxR) (hRpos y.1 hyR) (hrlR x.1 hxR) (hrlR y.1 hyR) hpat
  exact jetTopSet_pair_injective B J p m bmax R I a c σ hx hy ⟨hr_eq, hi_eq⟩

/-- Numerator coefficient `(fullJetCoeff ... x.1 x.2.1 x.2.2) ^ (p ^ x.2.1)` of the full
denominator-cleared collision polynomial. -/
noncomputable def jetCollisionCoeff (B : ℕ) (J : ThetaShiftJets (Fq := Fq) K B)
    (p m : ℕ) {n : ℕ → ℕ} (bmax : ℕ → ℕ)
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) (x : ℕ × ℕ × ℕ) : K :=
  (fullJetCoeff (Fq := Fq) B J p m bmax a c σ x.1 x.2.1 x.2.2) ^ (p ^ x.2.1)

/-- The denominator-cleared full collision polynomial over `K` in the conjugate-factor
variables `Z_0, ..., Z_{l-1}`. -/
noncomputable def fullCollisionPoly (B : ℕ) (J : ThetaShiftJets (Fq := Fq) K B)
    (p m l : ℕ) [Fact p.Prime] (hl : 0 < l)
    {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) : MvPolynomial (Fin l) K := by
  classical
  let JT := jetTopSet (Fq := Fq) B J p m bmax R I a c σ
  exact ∑ x ∈ JT,
    MvPolynomial.C (jetCollisionCoeff (Fq := Fq) B J p m bmax a c σ x) *
      ∏ y ∈ JT.erase x, collisionDenom p m l hl K y

/-- Clearing identity for `fullCollisionPoly`. -/
lemma aeval_fullCollisionPoly (B : ℕ) (J : ThetaShiftJets (Fq := Fq) K B)
    (p m l : ℕ) [Fact p.Prime] (hl : 0 < l)
    {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) (z : Fin l → K)
    (hz : ∀ y ∈ jetTopSet (Fq := Fq) B J p m bmax R I a c σ,
      MvPolynomial.aeval z (collisionDenom p m l hl K y) ≠ 0) :
    MvPolynomial.aeval z
        (fullCollisionPoly (Fq := Fq) B J p m l hl bmax R I a c σ) =
      (∏ y ∈ jetTopSet (Fq := Fq) B J p m bmax R I a c σ,
          MvPolynomial.aeval z (collisionDenom p m l hl K y)) *
        ∑ x ∈ jetTopSet (Fq := Fq) B J p m bmax R I a c σ,
          jetCollisionCoeff (Fq := Fq) B J p m bmax a c σ x /
            MvPolynomial.aeval z (collisionDenom p m l hl K x) := by
  classical
  let JT := jetTopSet (Fq := Fq) B J p m bmax R I a c σ
  let D : ℕ × ℕ × ℕ → K := fun y => MvPolynomial.aeval z (collisionDenom p m l hl K y)
  have hG : MvPolynomial.aeval z
        (fullCollisionPoly (Fq := Fq) B J p m l hl bmax R I a c σ) =
      ∑ x ∈ JT, jetCollisionCoeff (Fq := Fq) B J p m bmax a c σ x *
        ∏ y ∈ JT.erase x, D y := by
    dsimp only [fullCollisionPoly, JT]
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, MvPolynomial.aeval_C, map_prod]
    rfl
  rw [hG, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hsplit : (∏ y ∈ JT, D y) = D x * ∏ y ∈ JT.erase x, D y :=
    (Finset.mul_prod_erase JT D hx).symm
  rw [hsplit, mul_assoc]
  have hDx : D x ≠ 0 := hz x hx
  have hD : (MvPolynomial.aeval z) (collisionDenom p m l hl K x) = D x := rfl
  rw [hD, div_eq_mul_inv]
  field_simp [hDx]

/-- **Nonvanishing of `fullCollisionPoly`.** Whenever `jetTopSet` is nonempty,
distinct triples carry distinct denominator monomials, so the cleared polynomial is nonzero. -/
theorem fullCollisionPoly_ne_zero (B : ℕ) (J : ThetaShiftJets (Fq := Fq) K B)
    (p m l : ℕ) [Fact p.Prime] (hl : 0 < l)
    {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (hRpos : ∀ r ∈ R, 0 < r) (hrlR : ∀ r ∈ R, r ∣ l)
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K)
    (hne : (jetTopSet (Fq := Fq) B J p m bmax R I a c σ).Nonempty) :
    fullCollisionPoly (Fq := Fq) B J p m l hl bmax R I a c σ ≠ 0 := by
  classical
  let JT := jetTopSet (Fq := Fq) B J p m bmax R I a c σ
  let E : ℕ × ℕ × ℕ → (Fin l →₀ ℕ) := denomExp p m l hl
  let Etot : Fin l →₀ ℕ := ∑ y ∈ JT, E y
  obtain ⟨x0, hx0⟩ := hne
  have hterm : ∀ x ∈ JT,
      MvPolynomial.C (jetCollisionCoeff (Fq := Fq) B J p m bmax a c σ x) *
          ∏ y ∈ JT.erase x, collisionDenom p m l hl K y =
        MvPolynomial.monomial (Etot - E x)
          (jetCollisionCoeff (Fq := Fq) B J p m bmax a c σ x) := by
    intro x hx
    have hprod : ∏ y ∈ JT.erase x, collisionDenom p m l hl K y =
        MvPolynomial.monomial (∑ y ∈ JT.erase x, E y) (1 : K) := by
      calc ∏ y ∈ JT.erase x, collisionDenom p m l hl K y
          = ∏ y ∈ JT.erase x, MvPolynomial.monomial (E y) (1 : K) :=
            Finset.prod_congr rfl fun y _ => collisionDenom_eq_monomial p m l hl K y
        _ = MvPolynomial.monomial (∑ y ∈ JT.erase x, E y) (1 : K) := by
            induction (JT.erase x) using Finset.induction_on with
            | empty => simp [MvPolynomial.monomial_zero']
            | @insert z s hz ih =>
              rw [Finset.prod_insert hz, Finset.sum_insert hz, ih,
                  MvPolynomial.monomial_mul, mul_one]
    have hsum_eq : ∑ y ∈ JT.erase x, E y = Etot - E x := by
      have h1 : E x + ∑ y ∈ JT.erase x, E y = Etot := Finset.add_sum_erase JT E hx
      exact eq_tsub_of_add_eq (by rw [add_comm]; exact h1)
    rw [hprod, hsum_eq, MvPolynomial.C_mul_monomial, mul_one]
  have hEinj : ∀ x ∈ JT, ∀ y ∈ JT, E x = E y → x = y := fun x hx y hy hxy =>
    collisionDenom_injective_on_fullTop B J p m l hl bmax R I hRpos hrlR a c σ hx hy (by
      rw [collisionDenom_eq_monomial, collisionDenom_eq_monomial]
      change denomExp p m l hl x = denomExp p m l hl y at hxy
      rw [hxy])
  have hsub_inj : ∀ x ∈ JT, Etot - E x = Etot - E x0 → x = x0 := by
    intro x hx heq
    have hEx_le : E x ≤ Etot := Finset.single_le_sum (fun _ _ => zero_le) hx
    have hEx0_le : E x0 ≤ Etot := Finset.single_le_sum (fun _ _ => zero_le) hx0
    have hEx : E x = E x0 := by
      have h1 : Etot - (Etot - E x) = E x := tsub_tsub_cancel_of_le hEx_le
      have h2 : Etot - (Etot - E x0) = E x0 := tsub_tsub_cancel_of_le hEx0_le
      rw [← h1, heq, h2]
    exact hEinj x hx x0 hx0 hEx
  intro hzero
  have hc0 := congrArg (fun P : MvPolynomial (Fin l) K => P.coeff (Etot - E x0)) hzero
  rw [MvPolynomial.coeff_zero] at hc0
  have heval : (fullCollisionPoly (Fq := Fq) B J p m l hl bmax R I a c σ).coeff (Etot - E x0) =
      jetCollisionCoeff (Fq := Fq) B J p m bmax a c σ x0 := by
    dsimp only [fullCollisionPoly]
    rw [MvPolynomial.coeff_sum, ← Finset.add_sum_erase _ _ hx0]
    have hfirst : (MvPolynomial.C (jetCollisionCoeff (Fq := Fq) B J p m bmax a c σ x0) *
        ∏ y ∈ JT.erase x0, collisionDenom p m l hl K y).coeff (Etot - E x0) =
        jetCollisionCoeff (Fq := Fq) B J p m bmax a c σ x0 := by
      rw [hterm x0 hx0, MvPolynomial.coeff_monomial, if_pos rfl]
    have hrest : ∑ x ∈ JT.erase x0,
        (MvPolynomial.C (jetCollisionCoeff (Fq := Fq) B J p m bmax a c σ x) *
          ∏ y ∈ JT.erase x, collisionDenom p m l hl K y).coeff (Etot - E x0) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxne : x ≠ x0 := (Finset.mem_erase.mp hx).1
      have hxmem : x ∈ JT := (Finset.mem_erase.mp hx).2
      rw [hterm x hxmem, MvPolynomial.coeff_monomial,
          if_neg (fun h => hxne (hsub_inj x hxmem h))]
    rw [hfirst, hrest, add_zero]
  rw [heval] at hc0
  obtain ⟨-, -, hact0, hρ0, -⟩ := (mem_jetTopSet B J p m bmax R I a c σ).mp hx0
  have hfj_ne : fullJetCoeff (Fq := Fq) B J p m bmax a c σ x0.1 x0.2.1 x0.2.2 ≠ 0 := by
    rw [hρ0]
    exact (pairTopRho_spec B J p m bmax a c σ hact0).2.2.1
  exact pow_ne_zero _ hfj_ne hc0

section FullTopCollision

variable [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]

/-- **In `L.κ`.** Specializing `full_collision_at_pole` to the maximal total
pole weight `D = fullTopWeight` yields the exact residue-field collision equation over
`jetTopSet` — with NO `hInactive` hypothesis. -/
theorem loc_full_top_collision
    (p m N : ℕ) [Fact p.Prime] [CharP K p]
    (hN : 0 < N)
    {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π) (hd : π.natDegree = N)
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (hPπ : P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π})
    (B : ℕ) (J : ThetaShiftJets (Fq := Fq) K B)
    (L : LocalExpansion (Fq := Fq) p P B J)
    (σ : K ≃ₐ[RatFunc Fq] K)
    (hfrob : ∀ y : K, IntegralAt P y → InPrime P (σ y - y ^ (Fintype.card Fq ^ N)))
    (R I : Finset ℕ) (hRpos : ∀ r ∈ R, 0 < r) (hRdvd : ∀ r ∈ R, r ∣ N)
    {n : ℕ → ℕ} (bmax : ℕ → ℕ)
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (ha : ∀ r ∈ R, ∀ i ∈ I, ∀ b ≤ bmax r, ∀ ν, IntegralAt P (a r i b ν))
    (hc : ∀ r ∈ R, ∀ i ∈ I, ∀ b ≤ bmax r, ∀ ν, IntegralAt P (c r i b ν))
    (hJetInt : ∀ r ∈ R, ∀ i ∈ I, ∀ b ≤ bmax r, ∀ j ≤ B, ∀ ν,
      IntegralAt P (J.jet (a r i b ν) j))
    (hSigInt : ∀ r ∈ R, ∀ i ∈ I, ∀ b ≤ bmax r, ∀ ν, IntegralAt P (σ (c r i b ν)))
    (hB : ∀ r ∈ R, p ^ m * (bmax r + 1) ≤ B)
    (hQ : ∀ r ∈ R, p ^ m * (bmax r + 1) ≤ Fintype.card Fq ^ N)
    (hint : IntegralAt P (∑ r ∈ R.filter (fun r => r ∣ N), ∑ i ∈ I,
      (∑ b ∈ Finset.range (bmax r + 1),
        hasseTerm (Fq := Fq) (K := K) p m N r i b a c) ^ (p ^ i)))
    (hex : ∃ r ∈ R, ∃ i ∈ I, fullJetActive (Fq := Fq) B J p m bmax a c σ r i) :
    ∑ x ∈ jetTopSet (Fq := Fq) B J p m bmax R I a c σ,
      (((L.loc (algebraMap Fq[X] K (Urank (Fq := Fq) x.1 N))).coeff 0)⁻¹ ^ (p ^ m) *
        (L.loc (fullJetCoeff (Fq := Fq) B J p m bmax a c σ x.1 x.2.1 x.2.2)).coeff 0) ^
          (p ^ x.2.1) = 0 := by
  classical
  let D : ℕ := fullTopWeight (Fq := Fq) B J p m bmax R I a c σ
  have hD : 0 < D := fullTopWeight_pos B J p m bmax R I a c σ hex
  have hfilt : R.filter (fun r => r ∣ N) = R := Finset.filter_true_of_mem hRdvd
  have hcol := full_collision_at_pole p m N hN hm hi hd P hPπ B J L σ hfrob R I hRpos bmax a c
    (fun r hr => ha r (Finset.mem_filter.mp hr).1)
    (fun r hr => hc r (Finset.mem_filter.mp hr).1)
    (fun r hr => hJetInt r (Finset.mem_filter.mp hr).1)
    (fun r hr => hSigInt r (Finset.mem_filter.mp hr).1)
    (fun r hr => hB r (Finset.mem_filter.mp hr).1)
    (fun r hr => hQ r (Finset.mem_filter.mp hr).1)
    hint D hD
  rw [hfilt] at hcol
  rw [← hcol]
  let f : ℕ × ℕ → L.κ := fun ri =>
    if p ^ ri.2 ∣ D then
      (((L.loc (algebraMap Fq[X] K (Urank (Fq := Fq) ri.1 N))).coeff 0)⁻¹ ^ (p ^ m) *
        (L.loc (fullJetCoeff (Fq := Fq) B J p m bmax a c σ ri.1 ri.2 (D / p ^ ri.2))).coeff 0) ^
          (p ^ ri.2)
    else 0
  let S : Finset (ℕ × ℕ) := (activeFullPairSet (Fq := Fq) B J p m bmax R I a c σ).filter
    (fun ri => p ^ ri.2 * pairTopRho (Fq := Fq) B J p m bmax a c σ ri.1 ri.2 = D)
  have hsub : S ⊆ R ×ˢ I := by
    intro ri hri
    have h1 := (Finset.mem_filter.mp hri).1
    exact (Finset.mem_filter.mp h1).1
  have hsum_img : ∑ x ∈ jetTopSet (Fq := Fq) B J p m bmax R I a c σ,
      (((L.loc (algebraMap Fq[X] K (Urank (Fq := Fq) x.1 N))).coeff 0)⁻¹ ^ (p ^ m) *
        (L.loc (fullJetCoeff (Fq := Fq) B J p m bmax a c σ x.1 x.2.1 x.2.2)).coeff 0) ^
          (p ^ x.2.1) = ∑ ri ∈ S, f ri := by
    dsimp only [jetTopSet]
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun ri hri => ?_
      have hw : p ^ ri.2 * pairTopRho (Fq := Fq) B J p m bmax a c σ ri.1 ri.2 = D :=
        (Finset.mem_filter.mp hri).2
      have hdiv : p ^ ri.2 ∣ D := ⟨pairTopRho (Fq := Fq) B J p m bmax a c σ ri.1 ri.2, hw.symm⟩
      have hq : D / p ^ ri.2 = pairTopRho (Fq := Fq) B J p m bmax a c σ ri.1 ri.2 := by
        rw [← hw, Nat.mul_div_cancel_left _ (pow_pos (Fact.out : p.Prime).pos ri.2)]
      simp only [f, if_pos hdiv, hq]
    · intro u _ v _ huv
      simp only [Prod.mk.injEq] at huv
      exact Prod.ext huv.1 huv.2.1
  have hsum_prod : ∑ r ∈ R, ∑ i ∈ I, f (r, i) = ∑ ri ∈ S, f ri := by
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_subset hsub fun ri hri hnot => ?_
    simp only [f]
    by_cases hdi : p ^ ri.2 ∣ D
    · rw [if_pos hdi]
      have hpos : 0 < D / p ^ ri.2 :=
        Nat.div_pos (Nat.le_of_dvd hD hdi) (pow_pos (Fact.out : p.Prime).pos ri.2)
      have hfj_zero : fullJetCoeff (Fq := Fq) B J p m bmax a c σ ri.1 ri.2 (D / p ^ ri.2) = 0 := by
        by_cases hact : fullJetActive (Fq := Fq) B J p m bmax a c σ ri.1 ri.2
        · have hmemA : ri ∈ activeFullPairSet (Fq := Fq) B J p m bmax R I a c σ :=
            Finset.mem_filter.mpr ⟨hri, hact⟩
          have hle : p ^ ri.2 * pairTopRho (Fq := Fq) B J p m bmax a c σ ri.1 ri.2 ≤ D :=
            Finset.le_sup (f := fun ri =>
              p ^ ri.2 * pairTopRho (Fq := Fq) B J p m bmax a c σ ri.1 ri.2) hmemA
          have hne : p ^ ri.2 * pairTopRho (Fq := Fq) B J p m bmax a c σ ri.1 ri.2 ≠ D := fun h =>
            hnot (Finset.mem_filter.mpr ⟨hmemA, h⟩)
          have hlt : p ^ ri.2 * pairTopRho (Fq := Fq) B J p m bmax a c σ ri.1 ri.2 < D :=
            lt_of_le_of_ne hle hne
          have hlt_ρ : pairTopRho (Fq := Fq) B J p m bmax a c σ ri.1 ri.2 < D / p ^ ri.2 := by
            obtain ⟨q, hq⟩ := hdi
            rw [hq, Nat.mul_div_cancel_left _ (pow_pos (Fact.out : p.Prime).pos ri.2)]
            have hlt' : p ^ ri.2 * pairTopRho (Fq := Fq) B J p m bmax a c σ ri.1 ri.2 <
                p ^ ri.2 * q := by rwa [← hq]
            exact Nat.lt_of_mul_lt_mul_left hlt'
          exact (pairTopRho_spec B J p m bmax a c σ hact).2.2.2 _ hlt_ρ
        · exact fullJetCoeff_eq_zero_of_not_active B J p m bmax a c σ hact hpos
      simp [hfj_zero, zero_pow (pow_pos (Fact.out : p.Prime).pos ri.2).ne']
    · rw [if_neg hdi]
  exact hsum_img.trans hsum_prod.symm

/-- **`InPrime` form.** The full-top collision equation expressed as `InPrime P`
membership in `K`, with NO `hInactive` hypothesis. -/
theorem inPrime_full_top_collision
    (p m N : ℕ) [Fact p.Prime] [CharP K p]
    (hN : 0 < N)
    {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π) (hd : π.natDegree = N)
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (hPπ : P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π})
    (B : ℕ) (J : ThetaShiftJets (Fq := Fq) K B)
    (L : LocalExpansion (Fq := Fq) p P B J)
    (σ : K ≃ₐ[RatFunc Fq] K)
    (hfrob : ∀ y : K, IntegralAt P y → InPrime P (σ y - y ^ (Fintype.card Fq ^ N)))
    (R I : Finset ℕ) (hRpos : ∀ r ∈ R, 0 < r) (hRdvd : ∀ r ∈ R, r ∣ N)
    {n : ℕ → ℕ} (bmax : ℕ → ℕ)
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (ha : ∀ r ∈ R, ∀ i ∈ I, ∀ b ≤ bmax r, ∀ ν, IntegralAt P (a r i b ν))
    (hc : ∀ r ∈ R, ∀ i ∈ I, ∀ b ≤ bmax r, ∀ ν, IntegralAt P (c r i b ν))
    (hJetInt : ∀ r ∈ R, ∀ i ∈ I, ∀ b ≤ bmax r, ∀ j ≤ B, ∀ ν,
      IntegralAt P (J.jet (a r i b ν) j))
    (hSigInt : ∀ r ∈ R, ∀ i ∈ I, ∀ b ≤ bmax r, ∀ ν, IntegralAt P (σ (c r i b ν)))
    (hB : ∀ r ∈ R, p ^ m * (bmax r + 1) ≤ B)
    (hQ : ∀ r ∈ R, p ^ m * (bmax r + 1) ≤ Fintype.card Fq ^ N)
    (hint : IntegralAt P (∑ r ∈ R.filter (fun r => r ∣ N), ∑ i ∈ I,
      (∑ b ∈ Finset.range (bmax r + 1),
        hasseTerm (Fq := Fq) (K := K) p m N r i b a c) ^ (p ^ i)))
    (hex : ∃ r ∈ R, ∃ i ∈ I, fullJetActive (Fq := Fq) B J p m bmax a c σ r i) :
    InPrime P (∑ x ∈ jetTopSet (Fq := Fq) B J p m bmax R I a c σ,
      ((algebraMap Fq[X] K (Urank (Fq := Fq) x.1 N))⁻¹ ^ (p ^ m) *
        fullJetCoeff (Fq := Fq) B J p m bmax a c σ x.1 x.2.1 x.2.2) ^ (p ^ x.2.1)) := by
  have hU_inv_int : ∀ r ∈ R,
      IsHahnIntegral (L.loc (algebraMap Fq[X] K (Urank (Fq := Fq) r N))⁻¹) ∧
        (L.loc (algebraMap Fq[X] K (Urank (Fq := Fq) r N))⁻¹).coeff 0 =
          ((L.loc (algebraMap Fq[X] K (Urank (Fq := Fq) r N))).coeff 0)⁻¹ := by
    intro r hr
    let u := L.loc (algebraMap Fq[X] K (Urank (Fq := Fq) r N))
    have hu_int : IsHahnIntegral u := fun k hk =>
      (L.loc_integralAt_iff _).mp
        (integralAt_of_mem (algebraMap Fq[X] (integralClosure Fq[X] K) (Urank (Fq := Fq) r N))) k hk
    have hu0_ne : u.coeff 0 ≠ 0 := by
      intro h0
      have hU_inP : InPrime P (algebraMap Fq[X] K (Urank (Fq := Fq) r N)) :=
        (L.loc_inPrime_iff _).mpr ⟨hu_int, h0⟩
      obtain ⟨d, r0, hd_mem, hr0_not, hr_eq⟩ := hU_inP
      have hprod : r0 * algebraMap Fq[X] (integralClosure Fq[X] K) (Urank (Fq := Fq) r N) = d :=
        Subtype.ext hr_eq
      have hmem : r0 * algebraMap Fq[X] (integralClosure Fq[X] K) (Urank (Fq := Fq) r N) ∈ P := by
        rwa [hprod]
      have hU_mem : algebraMap Fq[X] (integralClosure Fq[X] K) (Urank (Fq := Fq) r N) ∈ P :=
        (‹P.IsPrime›.mem_or_mem hmem).resolve_left hr0_not
      have hdiv : π ∣ Urank (Fq := Fq) r N := by
        have : Urank (Fq := Fq) r N ∈ P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) := hU_mem
        rwa [hPπ, Ideal.mem_span_singleton] at this
      exact Urank_not_dvd r N (hRpos r hr) hN (hRdvd r hr) hm hi hd hdiv
    let f : PowerSeries L.κ := toPowerSeries u
    have hf_unit : IsUnit f :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr (by
        simpa [f, toPowerSeries, PowerSeries.coeff_zero_eq_constantCoeff] using hu0_ne))
    obtain ⟨U, hU⟩ := hf_unit
    have hmul : u * HahnSeries.ofPowerSeries ℤ L.κ (↑(U⁻¹) : PowerSeries L.κ) = 1 := by
      rw [← ofPowerSeries_toPowerSeries hu_int, ← map_mul]
      change HahnSeries.ofPowerSeries ℤ L.κ (f * ↑(U⁻¹)) = 1
      rw [← hU, Units.mul_inv, map_one]
    have hune : u ≠ 0 := fun h => hu0_ne (by simp [h])
    have hinv_eq : (L.loc (algebraMap Fq[X] K (Urank (Fq := Fq) r N))⁻¹) =
        HahnSeries.ofPowerSeries ℤ L.κ (↑(U⁻¹) : PowerSeries L.κ) := by
      rw [map_inv₀]
      exact inv_eq_of_mul_eq_one_right hmul
    have hinv_int : IsHahnIntegral (L.loc (algebraMap Fq[X] K (Urank (Fq := Fq) r N))⁻¹) := by
      rw [hinv_eq]; exact isHahnIntegral_ofPowerSeries _
    refine ⟨hinv_int, ?_⟩
    have hprod : (u * L.loc (algebraMap Fq[X] K (Urank (Fq := Fq) r N))⁻¹).coeff 0 = 1 := by
      rw [map_inv₀, mul_inv_cancel₀ hune, HahnSeries.coeff_one, if_pos rfl]
    rw [hahn_coeff_zero_mul_of_integral hu_int hinv_int] at hprod
    exact eq_inv_of_mul_eq_one_right hprod
  have hfj_int : ∀ x ∈ jetTopSet (Fq := Fq) B J p m bmax R I a c σ,
      IsHahnIntegral (L.loc (fullJetCoeff (Fq := Fq) B J p m bmax a c σ x.1 x.2.1 x.2.2)) := by
    intro x hx
    obtain ⟨hxR, hxI, hxact, hxρ, -⟩ := (mem_jetTopSet B J p m bmax R I a c σ).mp hx
    intro k hk
    refine (L.loc_integralAt_iff _).mp ?_ k hk
    unfold fullJetCoeff
    refine integralAt_sum' _ _ fun b hb => ?_
    have hb_le : b ≤ bmax x.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    by_cases hle : x.2.2 ≤ p ^ m * (b + 1)
    · rw [if_pos hle]
      refine integralAt_mul (integralAt_pow (by simpa using integralAt_of_mem (P := P) (-1)) _) ?_
      refine integralAt_sum' _ _ fun ν _ => ?_
      exact integralAt_mul
        (hJetInt x.1 hxR x.2.1 hxI b hb_le _ (le_trans (Nat.sub_le _ _) (le_trans
          (Nat.mul_le_mul_left _ (Nat.add_le_add_right hb_le 1)) (hB x.1 hxR))) ν)
        (hSigInt x.1 hxR x.2.1 hxI b hb_le ν)
    · rw [if_neg hle]; simpa using integralAt_of_mem (P := P) 0
  have hterm_int : ∀ x ∈ jetTopSet (Fq := Fq) B J p m bmax R I a c σ,
      IsHahnIntegral (L.loc (((algebraMap Fq[X] K (Urank (Fq := Fq) x.1 N))⁻¹ ^ (p ^ m) *
        fullJetCoeff (Fq := Fq) B J p m bmax a c σ x.1 x.2.1 x.2.2) ^ (p ^ x.2.1))) := by
    intro x hx
    obtain ⟨hxR, -, -, -, -⟩ := (mem_jetTopSet B J p m bmax R I a c σ).mp hx
    rw [map_pow, map_mul, map_pow]
    exact isHahnIntegral_pow (isHahnIntegral_mul (isHahnIntegral_pow (hU_inv_int x.1 hxR).1 _)
      (hfj_int x hx)) _
  have hpow_zero : ∀ (y : HahnSeries ℤ L.κ), IsHahnIntegral y → ∀ k : ℕ,
      (y ^ k).coeff 0 = (y.coeff 0) ^ k := by
    intro y hy k
    induction k with
    | zero => simp [HahnSeries.coeff_one]
    | succ k ih =>
      rw [pow_succ, hahn_coeff_zero_mul_of_integral (isHahnIntegral_pow hy k) hy, ih, pow_succ]
  rw [L.loc_inPrime_iff]
  refine ⟨?_, ?_⟩
  · rw [map_sum]
    exact isHahnIntegral_sum _ _ hterm_int
  · rw [map_sum, HahnSeries.coeff_sum]
    rw [← loc_full_top_collision p m N hN hm hi hd P hPπ B J L σ hfrob R I hRpos hRdvd
      bmax a c ha hc hJetInt hSigInt hB hQ hint hex]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨hxR, -, -, -, -⟩ := (mem_jetTopSet B J p m bmax R I a c σ).mp hx
    rw [map_pow, map_mul, map_pow]
    rw [hpow_zero _ (isHahnIntegral_mul (isHahnIntegral_pow (hU_inv_int x.1 hxR).1 _)
          (hfj_int x hx)),
        hahn_coeff_zero_mul_of_integral (isHahnIntegral_pow (hU_inv_int x.1 hxR).1 _)
          (hfj_int x hx),
        hpow_zero _ (hU_inv_int x.1 hxR).1, (hU_inv_int x.1 hxR).2]

end FullTopCollision

end FullTopSet

end CarlitzAxSchanuel

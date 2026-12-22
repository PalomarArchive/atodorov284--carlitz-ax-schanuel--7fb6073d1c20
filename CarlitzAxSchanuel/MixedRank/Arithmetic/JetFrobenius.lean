module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.LocalJetInterface

@[expose] public section

set_option warningAsError false

/-!
# Frobenius powers and `θ`-powers under algebraic `θ`-shift jets (helper)

For `J: ThetaShiftJets K B` and `K` of characteristic `p`:

* `jet_pow_prime_pow_of_pos`: `jet (y ^ (p ^ m)) s = 0` for `0 < s < p ^ m`;
* `jet_theta_pow`: `jet (θ ^ ℓ) j = (ℓ choose j) θ^(ℓ - j)` for `j ≤ B`;
* `jet_frobPow_mul`: `jet (y^(p^m) * z) j = y^(p^m) * jet z j` for `j < p^m`;
* `jet_pow_expansion`: the jet of `Σ_{ℓ<p^m} γ_ℓ^{p^m} θ^ℓ` at order `h < p^m`.

The proofs encode the jets as truncated polynomials `Σ_{j ≤ B} jet y j X^j ∈ K[X]` modulo
`X^(B+1)`.
-/

namespace CarlitzAxSchanuel

open Polynomial

variable {Fq : Type*} [Field Fq]
variable {K : Type*} [Field K] [Algebra (RatFunc Fq) K] {B : ℕ}

namespace ThetaShiftJets

/-- The jets of `y` as a polynomial in `K[X]` of degree `≤ B`. -/
noncomputable def jp (J : ThetaShiftJets (Fq := Fq) K B) (y : K) : K[X] :=
  ∑ j ∈ Finset.range (B + 1), C (J.jet y j) * X ^ j

lemma coeff_finset_sum' {ι : Type*} (s : Finset ι) (g : ι → K[X]) (n : ℕ) :
    (∑ i ∈ s, g i).coeff n = ∑ i ∈ s, (g i).coeff n := by
  have := map_sum (Polynomial.lcoeff K n) g s
  simpa using this

lemma coeff_jp (J : ThetaShiftJets (Fq := Fq) K B) (y : K) (s : ℕ) :
    (J.jp y).coeff s = J.jet y s := by
  classical
  unfold jp
  rw [coeff_finset_sum']
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hs : s ≤ B
  · rw [Finset.sum_eq_single s]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [J.jet_eq_zero y s (by omega)]
    refine Finset.sum_eq_zero fun b hb => ?_
    have : b ≤ B := by have := Finset.mem_range.mp hb; omega
    rw [if_neg (by omega)]

/-- Congruence modulo `X^(B+1)`. -/
def Cong (B : ℕ) (f g : K[X]) : Prop := (X : K[X]) ^ (B + 1) ∣ f - g

lemma cong_iff {f g : K[X]} : Cong B f g ↔ ∀ s ≤ B, f.coeff s = g.coeff s := by
  unfold Cong
  rw [Polynomial.X_pow_dvd_iff]
  constructor
  · intro h s hs
    have := h s (by omega)
    rwa [Polynomial.coeff_sub, sub_eq_zero] at this
  · intro h d hd
    rw [Polynomial.coeff_sub, h d (by omega), sub_self]

lemma Cong.refl (f : K[X]) : Cong B f f := by
  unfold Cong; simp

lemma Cong.symm {f g : K[X]} (h : Cong B f g) : Cong B g f := by
  rw [cong_iff] at h ⊢
  exact fun s hs => (h s hs).symm

lemma Cong.trans {f g h : K[X]} (h1 : Cong B f g) (h2 : Cong B g h) : Cong B f h := by
  rw [cong_iff] at *
  exact fun s hs => (h1 s hs).trans (h2 s hs)

lemma Cong.mul {f g f' g' : K[X]} (h1 : Cong B f g) (h2 : Cong B f' g') :
    Cong B (f * f') (g * g') := by
  unfold Cong at *
  have : f * f' - g * g' = (f - g) * f' + g * (f' - g') := by ring
  rw [this]
  exact dvd_add (h1.mul_right _) (h2.mul_left _)

lemma Cong.add {f g f' g' : K[X]} (h1 : Cong B f g) (h2 : Cong B f' g') :
    Cong B (f + f') (g + g') := by
  unfold Cong at *
  have : f + f' - (g + g') = (f - g) + (f' - g') := by ring
  rw [this]
  exact dvd_add h1 h2

lemma jp_mul (J : ThetaShiftJets (Fq := Fq) K B) (x y : K) :
    Cong B (J.jp (x * y)) (J.jp x * J.jp y) := by
  rw [cong_iff]
  intro s hs
  rw [coeff_jp, Polynomial.coeff_mul, J.jet_mul x y s hs,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [coeff_jp]

lemma jp_one (J : ThetaShiftJets (Fq := Fq) K B) : Cong B (J.jp 1) 1 := by
  rw [cong_iff]
  intro s _
  rw [coeff_jp, Polynomial.coeff_one]
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [J.jet_one.1]
  · rw [J.jet_one.2 s hs, if_neg (by omega)]

lemma jp_pow (J : ThetaShiftJets (Fq := Fq) K B) (y : K) (k : ℕ) :
    Cong B (J.jp (y ^ k)) (J.jp y ^ k) := by
  induction k with
  | zero => simpa using jp_one J
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (jp_mul J _ _).trans (ih.mul (Cong.refl _))

lemma jp_add (J : ThetaShiftJets (Fq := Fq) K B) (x y : K) :
    Cong B (J.jp (x + y)) (J.jp x + J.jp y) := by
  rw [cong_iff]
  intro s hs
  rw [coeff_jp, Polynomial.coeff_add, coeff_jp, coeff_jp, J.jet_add x y s hs]

end ThetaShiftJets

open ThetaShiftJets

/-- Jets of a `p^m`-th power vanish in positive orders below `p^m`. -/
lemma jet_pow_prime_pow_of_pos (J : ThetaShiftJets (Fq := Fq) K B) (p m : ℕ) [Fact p.Prime]
    [CharP K p] (y : K) {s : ℕ} (hs0 : 0 < s) (hs : s < p ^ m) :
    J.jet (y ^ (p ^ m)) s = 0 := by
  classical
  by_cases hsB : s ≤ B
  · have hc : Cong B (J.jp (y ^ (p ^ m))) (J.jp y ^ (p ^ m)) := jp_pow J y _
    rw [cong_iff] at hc
    rw [← coeff_jp, hc s hsB]
    have hexp : (J.jp y) ^ (p ^ m) =
        ∑ j ∈ Finset.range (B + 1), C (J.jet y j ^ (p ^ m)) * X ^ (j * p ^ m) := by
      unfold jp
      rw [sum_pow_char_pow p m]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, ← C_pow, ← pow_mul]
    rw [hexp, coeff_finset_sum']
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    intro hj
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · omega
    · have : p ^ m ≤ j * p ^ m := Nat.le_mul_of_pos_left _ hjpos
      omega
  · exact J.jet_eq_zero _ _ (by omega)

/-- Jets of `θ ^ ℓ`. -/
lemma jet_theta_pow (J : ThetaShiftJets (Fq := Fq) K B) (ℓ j : ℕ) (hj : j ≤ B) :
    J.jet ((algebraMap (RatFunc Fq) K RatFunc.X) ^ ℓ) j =
      (algebraMap (RatFunc Fq) K RatFunc.X) ^ (ℓ - j) * (ℓ.choose j : K) := by
  classical
  have h1 : Cong B (J.jp (algebraMap (RatFunc Fq) K RatFunc.X))
      (X + C (algebraMap (RatFunc Fq) K RatFunc.X)) := by
    rw [cong_iff]
    intro s hs
    rw [coeff_jp, Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
    rcases Nat.lt_or_ge s 2 with hs2 | hs2
    · interval_cases s
      · simp [J.jet_theta_zero]
      · simp [J.jet_theta_one hs]
    · rw [J.jet_theta_gt s hs2]
      simp only [if_neg (show ¬ (1 = s) by omega), if_neg (show s ≠ 0 by omega)]
      simp
  have h2 := (jp_pow J (algebraMap (RatFunc Fq) K RatFunc.X) ℓ)
  have h3 : Cong B (J.jp (algebraMap (RatFunc Fq) K RatFunc.X) ^ ℓ)
      ((X + C (algebraMap (RatFunc Fq) K RatFunc.X)) ^ ℓ) := by
    clear h2
    induction ℓ with
    | zero => simpa using Cong.refl _
    | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul h1
  have h4 := h2.trans h3
  rw [cong_iff] at h4
  rw [← coeff_jp, h4 j hj, Polynomial.coeff_X_add_C_pow]

/-- A `p^m`-th power factor passes through jets of orders below `p^m`. -/
lemma jet_frobPow_mul (J : ThetaShiftJets (Fq := Fq) K B) (p m : ℕ) [Fact p.Prime] [CharP K p]
    (y z : K) {j : ℕ} (hj : j < p ^ m) (hjB : j ≤ B) :
    J.jet (y ^ (p ^ m) * z) j = y ^ (p ^ m) * J.jet z j := by
  rw [J.jet_mul _ _ j hjB, Finset.sum_eq_single 0]
  · simp [J.jet_zero_order]
  · intro a ha ha0
    have : a < j + 1 := Finset.mem_range.mp ha
    rw [jet_pow_prime_pow_of_pos J p m y (Nat.pos_of_ne_zero ha0) (by omega), zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

lemma jet_finset_sum (J : ThetaShiftJets (Fq := Fq) K B) {ι : Type*} (s : Finset ι) (f : ι → K)
    (j : ℕ) (hj : j ≤ B) :
    J.jet (∑ i ∈ s, f i) j = ∑ i ∈ s, J.jet (f i) j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [J.jet_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, J.jet_add _ _ j hj, ih]

/-- **Jet of a `θ`-basis expansion.** For `a = Σ_{ℓ<p^m} γ_ℓ^{p^m} θ^ℓ` and `h < p^m`,
`h ≤ B`, the `h`-th jet is `Σ_ℓ (ℓ choose h) θ^(ℓ-h) γ_ℓ^{p^m}`. -/
lemma jet_pow_expansion (J : ThetaShiftJets (Fq := Fq) K B) (p m : ℕ) [Fact p.Prime] [CharP K p]
    (γ : ℕ → K) {h : ℕ} (hh : h < p ^ m) (hhB : h ≤ B) :
    J.jet (∑ ℓ ∈ Finset.range (p ^ m),
        γ ℓ ^ (p ^ m) * (algebraMap (RatFunc Fq) K RatFunc.X) ^ ℓ) h =
      ∑ ℓ ∈ Finset.range (p ^ m), (ℓ.choose h : K) *
        (algebraMap (RatFunc Fq) K RatFunc.X) ^ (ℓ - h) * γ ℓ ^ (p ^ m) := by
  rw [jet_finset_sum J _ _ h hhB]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [jet_frobPow_mul J p m _ _ hh hhB, jet_theta_pow J ℓ h hhB]
  ring

end CarlitzAxSchanuel

module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.Pole
public import CarlitzAxSchanuel.MixedRank.Arithmetic.Truncation

@[expose] public section

set_option warningAsError false

/-!
# Coefficientwise normalized tail congruence
-/

namespace CarlitzAxSchanuel

open Polynomial
open CarlitzAxSchanuel.Arithmetic

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- Coefficient formula for right multiplication by a constant skew series. -/
private lemma coeff_mul_const' {K : Type*} [CommRing K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (Y : SkewSeries K p) (a : K) (n : ℕ) :
    (Y * SkewSeries.const a).coeff n = Y.coeff n * a ^ (p ^ n) := by
  rw [SkewSeries.coeff_mul]
  rw [Finset.sum_eq_single (n, 0)]
  · simp [SkewSeries.const]
  · intro x hx hne
    have hx' : x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have : x.2 ≠ 0 := fun h0 => hne (Prod.ext (by omega) h0)
    simp [SkewSeries.const, this, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)) h


/-- `q_r = |𝔽_q|^r > 1` for `r > 0`. -/
private lemma qRank_gt_one' {r : ℕ} (hr : 0 < r) : 1 < qRank (Fq := Fq) r := by
  have hcard : 1 < Fintype.card Fq := Fintype.one_lt_card
  calc 1 < Fintype.card Fq := hcard
    _ = Fintype.card Fq ^ 1 := (pow_one _).symm
    _ ≤ Fintype.card Fq ^ r := Nat.pow_le_pow_right (by omega) hr
    _ = qRank (Fq := Fq) r := rfl

/-- Tail coefficient of `expRankOp − expRankOpTrunc` at `f*N + v` when `v = f*r*a0`. -/
lemma expRankOp_sub_trunc_coeff_eq {K : Type*} [Field K] [Algebra (RatFunc Fq) K]
    [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    (p f N r j v a0 : ℕ) [Fact p.Prime] [CharP K p]
    (hf : Fintype.card Fq = p ^ f)
    (hr : 0 < r) (hN : 0 < N) (hdvd : r ∣ N)
    (hv : v = f * r * a0) (ha0 : a0 < N / r) :
    (expRankOp (Fq := Fq) K p r j - expRankOpTrunc (Fq := Fq) K p N r j).coeff (f * N + v) =
      algebraMap (RatFunc Fq) K
        (hasseDerivRat (Fq := Fq) j (DrankRat (Fq := Fq) r (N / r + a0))⁻¹) := by
  classical
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hq2 : 1 < Fintype.card Fq := Fintype.one_lt_card
  have hfpos : 0 < f := by
    rcases Nat.eq_zero_or_pos f with h0 | hpos
    · exfalso
      rw [h0, pow_zero] at hf
      exact hq2.ne' (by simpa using hf)
    · exact hpos
  have hqr : qRank (Fq := Fq) r = p ^ (f * r) := by
    calc qRank (Fq := Fq) r = (Fintype.card Fq) ^ r := rfl
      _ = (p ^ f) ^ r := by rw [hf]
      _ = p ^ (f * r) := (pow_mul p f r).symm
  have hrd : r * (N / r) = N := Nat.mul_div_cancel' hdvd
  have ht_eq : f * N + v = f * r * (N / r + a0) := by
    calc f * N + v = f * (r * (N / r)) + f * r * a0 := by rw [hrd, hv]
      _ = f * r * (N / r + a0) := by ring
  have hpow : p ^ (f * N + v) = qRank (Fq := Fq) r ^ (N / r + a0) := by
    calc p ^ (f * N + v) = p ^ (f * r * (N / r + a0)) := by rw [ht_eq]
      _ = (p ^ (f * r)) ^ (N / r + a0) := pow_mul p (f * r) (N / r + a0)
      _ = (qRank (Fq := Fq) r) ^ (N / r + a0) := by rw [← hqr]
  have htrunc : ¬ p ^ (f * N + v) < Fintype.card Fq ^ N := by
    have hqN : Fintype.card Fq ^ N = p ^ (f * N) := by rw [hf, ← pow_mul]
    rw [hqN]
    have hle : f * N ≤ f * N + v := Nat.le_add_right _ _
    exact not_lt.mpr (Nat.pow_le_pow_right (by omega : 0 < p) hle)
  unfold expRankOpTrunc expRankOp
  change algebraMap (RatFunc Fq) K (expRankCoeff (Fq := Fq) r j (p ^ (f * N + v))) -
      (if p ^ (f * N + v) < Fintype.card Fq ^ N then
        algebraMap (RatFunc Fq) K (expRankCoeff (Fq := Fq) r j (p ^ (f * N + v))) else 0) =
    algebraMap (RatFunc Fq) K
      (hasseDerivRat (Fq := Fq) j (DrankRat (Fq := Fq) r (N / r + a0))⁻¹)
  rw [if_neg htrunc, sub_zero]
  rw [hpow]
  rw [expRankCoeff_eq_of_pow (Fq := Fq) r hr j (N / r + a0)]
/-- Coefficient formula for `∑_b VrankOp r j b · const(∂^[b] d_{r,N}) · τ^{f*N}`. -/
lemma VrankOp_sum_coeff_eq {K : Type*} [Field K] [Algebra (RatFunc Fq) K]
    (p f N r j v a0 : ℕ) [Fact p.Prime] [CharP K p]
    (hf : Fintype.card Fq = p ^ f)
    (hr : 0 < r) (hv : v = f * r * a0) :
    (∑ b ∈ Finset.range (j + 1),
      (VrankOp (Fq := Fq) K p r j b *
          SkewSeries.const (p := p)
            (algebraMap (RatFunc Fq) K
              (hasseDerivRat (Fq := Fq) b (DrankRat (Fq := Fq) r (N / r))⁻¹)) *
        SkewSeries.tau ^ (f * N)).coeff (f * N + v)) =
    ∑ b ∈ Finset.range (j + 1),
      if qRank (Fq := Fq) r ^ a0 * b ≤ j then
        algebraMap (RatFunc Fq) K
            (hasseDerivRat (Fq := Fq) (j - qRank (Fq := Fq) r ^ a0 * b)
              (DrankRat (Fq := Fq) r a0)⁻¹) *
          (algebraMap (RatFunc Fq) K
            (hasseDerivRat (Fq := Fq) b (DrankRat (Fq := Fq) r (N / r))⁻¹)) ^
            (qRank (Fq := Fq) r ^ a0)
      else 0 := by
  classical
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hq2 : 1 < qRank (Fq := Fq) r := qRank_gt_one' hr
  have hqr : qRank (Fq := Fq) r = p ^ (f * r) := by
    calc qRank (Fq := Fq) r = (Fintype.card Fq) ^ r := rfl
      _ = (p ^ f) ^ r := by rw [hf]
      _ = p ^ (f * r) := (pow_mul p f r).symm
  have hpv : p ^ v = qRank (Fq := Fq) r ^ a0 := by
    calc p ^ v = p ^ (f * r * a0) := by rw [hv]
      _ = (p ^ (f * r)) ^ a0 := pow_mul p (f * r) a0
      _ = (qRank (Fq := Fq) r) ^ a0 := by rw [← hqr]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [show VrankOp (Fq := Fq) K p r j b *
        SkewSeries.const (p := p)
          (algebraMap (RatFunc Fq) K
            (hasseDerivRat (Fq := Fq) b (DrankRat (Fq := Fq) r (N / r))⁻¹)) *
        SkewSeries.tau ^ (f * N) =
      (VrankOp (Fq := Fq) K p r j b *
        SkewSeries.const (p := p)
          (algebraMap (RatFunc Fq) K
            (hasseDerivRat (Fq := Fq) b (DrankRat (Fq := Fq) r (N / r))⁻¹))) *
        SkewSeries.tau ^ (f * N) from rfl]
  rw [Nat.add_comm (f * N) v, (SkewSeries.coeff_mul_tau_pow _ (f * N) v).1]
  rw [coeff_mul_const']
  have hc_ex : (VrankOp (Fq := Fq) K p r j b).coeff v =
      (if h : ∃ a : ℕ, p ^ v = qRank (Fq := Fq) r ^ a ∧
          qRank (Fq := Fq) r ^ a * b ≤ j then
        let a := Nat.find h
        algebraMap (RatFunc Fq) K
          (hasseDerivRat (Fq := Fq) (j - qRank (Fq := Fq) r ^ a * b)
            (DrankRat (Fq := Fq) r a)⁻¹)
      else 0) := rfl
  rw [hc_ex]
  by_cases hb : qRank (Fq := Fq) r ^ a0 * b ≤ j
  · have hpred : ∃ a : ℕ, p ^ v = qRank (Fq := Fq) r ^ a ∧
        qRank (Fq := Fq) r ^ a * b ≤ j := ⟨a0, hpv, hb⟩
    rw [dif_pos hpred, if_pos hb]
    have hfind : Nat.find hpred = a0 := by
      apply Nat.pow_right_injective hq2
      exact (Nat.find_spec hpred).1.symm.trans hpv
    rw [show (let a := Nat.find hpred; algebraMap (RatFunc Fq) K
        (hasseDerivRat (Fq := Fq) (j - qRank (Fq := Fq) r ^ a * b)
          (DrankRat (Fq := Fq) r a)⁻¹)) =
      algebraMap (RatFunc Fq) K
        (hasseDerivRat (Fq := Fq) (j - qRank (Fq := Fq) r ^ a0 * b)
          (DrankRat (Fq := Fq) r a0)⁻¹) from by dsimp only; rw [hfind]]
    rw [hpv]
  · have hpred : ¬ ∃ a : ℕ, p ^ v = qRank (Fq := Fq) r ^ a ∧
        qRank (Fq := Fq) r ^ a * b ≤ j := by
      rintro ⟨a, ha, hle⟩
      have haeq : a = a0 := by
        apply Nat.pow_right_injective hq2
        exact ha.symm.trans hpv
      exact hb (by rwa [haeq] at hle)
    rw [dif_neg hpred, if_neg hb, zero_mul]
/-- Tail coefficient vanishes when `v` is not a multiple of `f*r`. -/
private lemma expRankOp_sub_trunc_coeff_eq_zero_of_no_multiple {K : Type*} [Field K]
    [Algebra (RatFunc Fq) K] (p f N r j v : ℕ) [Fact p.Prime] [CharP K p]
    (hf : Fintype.card Fq = p ^ f) (hr : 0 < r) (hdvd : r ∣ N)
    (hv : ¬ ∃ a : ℕ, v = f * r * a) :
    (expRankOp (Fq := Fq) K p r j - expRankOpTrunc (Fq := Fq) K p N r j).coeff (f * N + v) = 0 := by
  classical
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hq2 : 1 < Fintype.card Fq := Fintype.one_lt_card
  have hfpos : 0 < f := by
    rcases Nat.eq_zero_or_pos f with h0 | hpos
    · exfalso
      rw [h0, pow_zero] at hf
      exact hq2.ne' (by simpa using hf)
    · exact hpos
  have hqr : qRank (Fq := Fq) r = p ^ (f * r) := by
    calc qRank (Fq := Fq) r = (Fintype.card Fq) ^ r := rfl
      _ = (p ^ f) ^ r := by rw [hf]
      _ = p ^ (f * r) := (pow_mul p f r).symm
  have hrd : r * (N / r) = N := Nat.mul_div_cancel' hdvd
  have htrunc : ¬ p ^ (f * N + v) < Fintype.card Fq ^ N := by
    have hqN : Fintype.card Fq ^ N = p ^ (f * N) := by rw [hf, ← pow_mul]
    rw [hqN]
    exact not_lt.mpr (Nat.pow_le_pow_right (by omega : 0 < p) (Nat.le_add_right _ _))
  have hno : ¬ ∃ b : ℕ, p ^ (f * N + v) = qRank (Fq := Fq) r ^ b := by
    rintro ⟨b, hb⟩
    have h1 : p ^ (f * N + v) = p ^ (f * r * b) := by
      calc p ^ (f * N + v) = qRank (Fq := Fq) r ^ b := hb
        _ = (p ^ (f * r)) ^ b := by rw [← hqr]
        _ = p ^ (f * r * b) := (pow_mul p (f * r) b).symm
    have ht : f * N + v = f * r * b := Nat.pow_right_injective hp1 h1
    have hmulN : f * N = (f * r) * (N / r) := by
      calc f * N = f * (r * (N / r)) := by rw [hrd]
        _ = (f * r) * (N / r) := by ring
    have ht'' : (f * r) * (N / r) + v = (f * r) * b := by
      rw [← hmulN]; exact ht
    have hbge : N / r ≤ b := by
      have h1 : (f * r) * (N / r) ≤ (f * r) * b := by omega
      have h2 : (N / r) ≤ b := Nat.le_of_mul_le_mul_left h1 (Nat.mul_pos hfpos hr)
      exact h2
    have hv_eq : v = f * r * (b - N / r) := by
      have hb_split : b = N / r + (b - N / r) := by omega
      have h1 : (f * r) * b = (f * r) * (N / r) + (f * r) * (b - N / r) := by
        conv_lhs => rw [show b = N / r + (b - N / r) by omega]
        rw [Nat.mul_add]
      omega
    exact hv ⟨b - N / r, hv_eq⟩
  unfold expRankOpTrunc expRankOp
  change algebraMap (RatFunc Fq) K (expRankCoeff (Fq := Fq) r j (p ^ (f * N + v))) -
      (if p ^ (f * N + v) < Fintype.card Fq ^ N then
        algebraMap (RatFunc Fq) K (expRankCoeff (Fq := Fq) r j (p ^ (f * N + v))) else 0) = 0
  rw [if_neg htrunc, sub_zero]
  unfold expRankCoeff
  rw [dif_neg hno, map_zero]

/-- The `VrankOp` sum coefficient vanishes when `v` is not a multiple of `f*r`. -/
private lemma VrankOp_sum_coeff_eq_zero_of_no_multiple {K : Type*} [Field K]
    [Algebra (RatFunc Fq) K] (p f N r j v : ℕ) [Fact p.Prime] [CharP K p]
    (hf : Fintype.card Fq = p ^ f) (hr : 0 < r)
    (hv : ¬ ∃ a : ℕ, v = f * r * a) :
    (∑ b ∈ Finset.range (j + 1),
      (VrankOp (Fq := Fq) K p r j b *
          SkewSeries.const (p := p)
            (algebraMap (RatFunc Fq) K
              (hasseDerivRat (Fq := Fq) b (DrankRat (Fq := Fq) r (N / r))⁻¹)) *
        SkewSeries.tau ^ (f * N)).coeff (f * N + v)) = 0 := by
  classical
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hqr : qRank (Fq := Fq) r = p ^ (f * r) := by
    calc qRank (Fq := Fq) r = (Fintype.card Fq) ^ r := rfl
      _ = (p ^ f) ^ r := by rw [hf]
      _ = p ^ (f * r) := (pow_mul p f r).symm
  refine Finset.sum_eq_zero fun b _ => ?_
  have hVzero : (VrankOp (Fq := Fq) K p r j b).coeff v = 0 := by
    change (if h : ∃ a : ℕ, p ^ v = qRank (Fq := Fq) r ^ a ∧
        qRank (Fq := Fq) r ^ a * b ≤ j then
      let a := Nat.find h
      algebraMap (RatFunc Fq) K
        (hasseDerivRat (Fq := Fq) (j - qRank (Fq := Fq) r ^ a * b)
          (DrankRat (Fq := Fq) r a)⁻¹)
    else 0) = 0
    rw [dif_neg]
    rintro ⟨a, ha, -⟩
    apply hv
    refine ⟨a, ?_⟩
    have h1 : p ^ v = p ^ (f * r * a) := by
      calc p ^ v = qRank (Fq := Fq) r ^ a := ha
        _ = (p ^ (f * r)) ^ a := by rw [← hqr]
        _ = p ^ (f * r * a) := (pow_mul p (f * r) a).symm
    exact Nat.pow_right_injective hp1 h1
  rw [show (VrankOp (Fq := Fq) K p r j b *
        SkewSeries.const (p := p)
          (algebraMap (RatFunc Fq) K
            (hasseDerivRat (Fq := Fq) b (DrankRat (Fq := Fq) r (N / r))⁻¹)) *
        SkewSeries.tau ^ (f * N)) =
      (VrankOp (Fq := Fq) K p r j b *
        SkewSeries.const (p := p)
          (algebraMap (RatFunc Fq) K
            (hasseDerivRat (Fq := Fq) b (DrankRat (Fq := Fq) r (N / r))⁻¹))) *
        SkewSeries.tau ^ (f * N) from rfl]
  rw [Nat.add_comm (f * N) v, (SkewSeries.coeff_mul_tau_pow _ (f * N) v).1]
  rw [coeff_mul_const', hVzero, zero_mul]

/-- Coefficientwise modulo-integral congruence for the tail of one output row:
for `0 < r`, `r ∣ N`, `v < f * N`, the `τ^(f*N + v)` coefficient of
`expRankOp r j − expRankOpTrunc` minus the corresponding coefficient of
`∑_b VrankOp r j b · const(∂^{[b]} d_{r,N}) · τ^(f*N)` is integral at every prime `P` over a
degree-`N` prime `π` (where `d_{r,N} = DrankRat r (N/r)^{-1}`). -/
theorem coeff_expRankOp_sub_trunc_sub_VrankOp_integralAt
    {K : Type*} [Field K] [Algebra (RatFunc Fq) K]
    [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    (p f N r j v : ℕ) [Fact p.Prime] [CharP K p]
    (hf : Fintype.card Fq = p ^ f)
    (hr : 0 < r) (hN : 0 < N) (hdvd : r ∣ N)
    {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π) (hd : π.natDegree = N)
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (hPπ : P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π})
    (hunram : algebraMap Fq[X] (integralClosure Fq[X] K) π ∉ P ^ 2)
    (hvlt : v < f * N) :
    IntegralAt P
      ((expRankOp (Fq := Fq) K p r j - expRankOpTrunc (Fq := Fq) K p N r j).coeff (f * N + v) -
        (∑ b ∈ Finset.range (j + 1),
          (VrankOp (Fq := Fq) K p r j b *
              SkewSeries.const (p := p)
                (algebraMap (RatFunc Fq) K
                  (hasseDerivRat (Fq := Fq) b
                    (DrankRat (Fq := Fq) r (N / r))⁻¹)) *
            SkewSeries.tau ^ (f * N)).coeff (f * N + v))) := by
  classical
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hq2 : 1 < Fintype.card Fq := Fintype.one_lt_card
  have hfpos : 0 < f := by
    rcases Nat.eq_zero_or_pos f with h0 | hpos
    · exfalso
      rw [h0, pow_zero] at hf
      exact hq2.ne' (by simpa using hf)
    · exact hpos
  have hqr : qRank (Fq := Fq) r = p ^ (f * r) := by
    calc qRank (Fq := Fq) r = (Fintype.card Fq) ^ r := rfl
      _ = (p ^ f) ^ r := by rw [hf]
      _ = p ^ (f * r) := (pow_mul p f r).symm
  have hrd : r * (N / r) = N := Nat.mul_div_cancel' hdvd
  by_cases hv : ∃ a : ℕ, v = f * r * a
  · let a0 := Nat.find hv
    have ha0 : v = f * r * a0 := Nat.find_spec hv
    have ha0lt : a0 < N / r := by
      have h1 : f * r * a0 < f * r * (N / r) := by
        calc f * r * a0 = v := ha0.symm
          _ < f * N := hvlt
          _ = f * (r * (N / r)) := by rw [hrd]
          _ = f * r * (N / r) := (mul_assoc f r (N / r)).symm
      exact Nat.lt_of_mul_lt_mul_left h1
    have hleft := expRankOp_sub_trunc_coeff_eq (Fq := Fq) (K := K) p f N r j v a0
      hf hr hN hdvd ha0 ha0lt
    have hright := VrankOp_sum_coeff_eq (Fq := Fq) (K := K) p f N r j v a0
      hf hr ha0
    have hS2e := hasseDerivRat_Drank_add_tail (Fq := Fq) (K := K)
      r N a0 j hr hN hdvd ha0lt hm hi hd P hPπ hunram
    have hEq :
        (algebraMap (RatFunc Fq) K
            (hasseDerivRat (Fq := Fq) j
              (DrankRat (Fq := Fq) r (N / r + a0))⁻¹) -
          ∑ b ∈ Finset.range (j + 1),
            if qRank (Fq := Fq) r ^ a0 * b ≤ j then
              algebraMap (RatFunc Fq) K
                (hasseDerivRat (Fq := Fq)
                    (j - qRank (Fq := Fq) r ^ a0 * b)
                    ((DrankRat (Fq := Fq) r a0)⁻¹) *
                  (hasseDerivRat (Fq := Fq) b
                    ((DrankRat (Fq := Fq) r (N / r))⁻¹)) ^
                    (qRank (Fq := Fq) r ^ a0))
            else 0) =
        ((expRankOp (Fq := Fq) K p r j -
            expRankOpTrunc (Fq := Fq) K p N r j).coeff (f * N + v) -
          ∑ b ∈ Finset.range (j + 1),
            (VrankOp (Fq := Fq) K p r j b *
                SkewSeries.const (p := p)
                  (algebraMap (RatFunc Fq) K
                    (hasseDerivRat (Fq := Fq) b
                      (DrankRat (Fq := Fq) r (N / r))⁻¹)) *
              SkewSeries.tau ^ (f * N)).coeff (f * N + v)) := by
      rw [hleft, hright]
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : qRank (Fq := Fq) r ^ a0 * b ≤ j
      · rw [if_pos hb, if_pos hb, map_mul, map_pow]
      · rw [if_neg hb, if_neg hb]
    exact hEq ▸ hS2e
  · have hleft0 := expRankOp_sub_trunc_coeff_eq_zero_of_no_multiple (Fq := Fq) (K := K)
      p f N r j v hf hr hdvd hv
    have hright0 := VrankOp_sum_coeff_eq_zero_of_no_multiple (Fq := Fq) (K := K)
      p f N r j v hf hr hv
    rw [hleft0, hright0, sub_self]
    exact integralAt_zero' (Fq := Fq) (K := K) (P := P)

/-- **Integral-away form.** The same coefficientwise congruence with the difference
integral away from `π`, without passing through a prime `P`. -/
theorem coeff_expRankOp_sub_trunc_sub_VrankOp_integralAway
    {K : Type*} [Field K] [Algebra (RatFunc Fq) K]
    [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    (p f N r j v : ℕ) [Fact p.Prime] [CharP K p]
    (hf : Fintype.card Fq = p ^ f)
    (hr : 0 < r) (hN : 0 < N) (hdvd : r ∣ N)
    {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π) (hd : π.natDegree = N)
    (hvlt : v < f * N) :
    CarlitzAxSchanuel.IntegralAway (Fq := Fq) π
      ((expRankOp (Fq := Fq) K p r j - expRankOpTrunc (Fq := Fq) K p N r j).coeff (f * N + v) -
        (∑ b ∈ Finset.range (j + 1),
          (VrankOp (Fq := Fq) K p r j b *
              SkewSeries.const (p := p)
                (algebraMap (RatFunc Fq) K
                  (hasseDerivRat (Fq := Fq) b
                    (DrankRat (Fq := Fq) r (N / r))⁻¹)) *
            SkewSeries.tau ^ (f * N)).coeff (f * N + v))) := by
  classical
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hq2 : 1 < Fintype.card Fq := Fintype.one_lt_card
  have hfpos : 0 < f := by
    rcases Nat.eq_zero_or_pos f with h0 | hpos
    · exfalso
      rw [h0, pow_zero] at hf
      exact hq2.ne' (by simpa using hf)
    · exact hpos
  have hqr : qRank (Fq := Fq) r = p ^ (f * r) := by
    calc qRank (Fq := Fq) r = (Fintype.card Fq) ^ r := rfl
      _ = (p ^ f) ^ r := by rw [hf]
      _ = p ^ (f * r) := (pow_mul p f r).symm
  have hrd : r * (N / r) = N := Nat.mul_div_cancel' hdvd
  by_cases hv : ∃ a : ℕ, v = f * r * a
  · let a0 := Nat.find hv
    have ha0 : v = f * r * a0 := Nat.find_spec hv
    have ha0lt : a0 < N / r := by
      have h1 : f * r * a0 < f * r * (N / r) := by
        calc f * r * a0 = v := ha0.symm
          _ < f * N := hvlt
          _ = f * (r * (N / r)) := by rw [hrd]
          _ = f * r * (N / r) := (mul_assoc f r (N / r)).symm
      exact Nat.lt_of_mul_lt_mul_left h1
    have hleft := expRankOp_sub_trunc_coeff_eq (Fq := Fq) (K := K) p f N r j v a0
      hf hr hN hdvd ha0 ha0lt
    have hright := VrankOp_sum_coeff_eq (Fq := Fq) (K := K) p f N r j v a0
      hf hr ha0
    have hS2e := hasseDerivRat_Drank_add_tail_integralAway (Fq := Fq) (K := K)
      r N a0 j hr hN hdvd ha0lt hm hi hd
    have hEq :
        (algebraMap (RatFunc Fq) K
            (hasseDerivRat (Fq := Fq) j
              (DrankRat (Fq := Fq) r (N / r + a0))⁻¹) -
          ∑ b ∈ Finset.range (j + 1),
            if qRank (Fq := Fq) r ^ a0 * b ≤ j then
              algebraMap (RatFunc Fq) K
                (hasseDerivRat (Fq := Fq)
                    (j - qRank (Fq := Fq) r ^ a0 * b)
                    ((DrankRat (Fq := Fq) r a0)⁻¹) *
                  (hasseDerivRat (Fq := Fq) b
                    ((DrankRat (Fq := Fq) r (N / r))⁻¹)) ^
                    (qRank (Fq := Fq) r ^ a0))
            else 0) =
        ((expRankOp (Fq := Fq) K p r j -
            expRankOpTrunc (Fq := Fq) K p N r j).coeff (f * N + v) -
          ∑ b ∈ Finset.range (j + 1),
            (VrankOp (Fq := Fq) K p r j b *
                SkewSeries.const (p := p)
                  (algebraMap (RatFunc Fq) K
                    (hasseDerivRat (Fq := Fq) b
                      (DrankRat (Fq := Fq) r (N / r))⁻¹)) *
              SkewSeries.tau ^ (f * N)).coeff (f * N + v)) := by
      rw [hleft, hright]
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : qRank (Fq := Fq) r ^ a0 * b ≤ j
      · rw [if_pos hb, if_pos hb, map_mul, map_pow]
      · rw [if_neg hb, if_neg hb]
    exact hEq ▸ hS2e
  · have hleft0 := expRankOp_sub_trunc_coeff_eq_zero_of_no_multiple (Fq := Fq) (K := K)
      p f N r j v hf hr hdvd hv
    have hright0 := VrankOp_sum_coeff_eq_zero_of_no_multiple (Fq := Fq) (K := K)
      p f N r j v hf hr hv
    rw [hleft0, hright0, sub_self]
    exact integralAway_zero (Fq := Fq) (K := K) (π := π) hi

end CarlitzAxSchanuel

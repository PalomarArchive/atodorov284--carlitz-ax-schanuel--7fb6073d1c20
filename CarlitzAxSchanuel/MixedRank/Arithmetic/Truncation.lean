module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.Pole

@[expose] public section

set_option warningAsError false

/-!
# Truncated block operator and tail coefficient lemmas

This replaces the discarded pivot-perturbation route: following, the rank-condition
proof uses `trunc_identity` with `M' = P + Q · blockOpTrunc` and truncates the coefficients of
the kernel matrices `L, R`. No inverse-stability lemma for `M`'s pivot block is needed.
-/

namespace CarlitzAxSchanuel



variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- Truncation of the rank-`(r,j)` exponential operator below `p^t < q^N`
(i.e. below `τ`-degree `f N`, where `q = p^f`). -/
noncomputable def expRankOpTrunc (C : Type*) [Field C] [Algebra (RatFunc Fq) C]
    (p N r j : ℕ) : SkewSeries C p :=
  ⟨fun t => if p ^ t < Fintype.card Fq ^ N then
      (expRankOp (Fq := Fq) C p r j).coeff t else 0⟩

/-- The input column matched to an output row `row = (i,j,ν)`. -/
noncomputable def outputColumn (B : Blocks) (row : Fin B.totalOutputs) : Fin B.totalInputs :=
  let o := (B.outputEquiv).symm row
  B.inputEquiv (⟨o.1, o.2.2⟩ : Blocks.InputIdx B)

/-- The block operator with every rank exponential truncated below `p^t < q^N`. -/
noncomputable def blockOpTrunc (B : Blocks) (C : Type*) [Field C] [Algebra (RatFunc Fq) C]
    (p N : ℕ) : Matrix (Fin B.totalOutputs) (Fin B.totalInputs) (SkewSeries C p) :=
  Matrix.of fun row col =>
    let o := (B.outputEquiv).symm row
    if col = outputColumn B row then
      expRankOpTrunc (Fq := Fq) C p N (B.rank o.1) o.2.1
    else 0

/-- Coefficientwise agreement below the truncation degree. -/
theorem blockOpTrunc_coeff_of_lt (B : Blocks) (C : Type*) [Field C] [Algebra (RatFunc Fq) C]
    (p N : ℕ) (row : Fin B.totalOutputs) (col : Fin B.totalInputs) (t : ℕ)
    (ht : p ^ t < Fintype.card Fq ^ N) :
    ((blockOpTrunc (Fq := Fq) B C p N) row col).coeff t =
      ((blockOp (Fq := Fq) B C p) row col).coeff t := by
  unfold blockOpTrunc blockOp outputColumn expRankOpTrunc
  simp only [Matrix.of_apply]
  split_ifs with h
  · simp [h, ht]
  · simp [h]

/-- The difference `blockOp − blockOpTrunc` vanishes below `p^t < q^N` in every
entry. -/
theorem blockOp_sub_blockOpTrunc_coeff_zero (B : Blocks) (C : Type*) [Field C]
    [Algebra (RatFunc Fq) C] (p N : ℕ) (row : Fin B.totalOutputs)
    (col : Fin B.totalInputs) (t : ℕ) (ht : p ^ t < Fintype.card Fq ^ N) :
    ((blockOp (Fq := Fq) B C p - blockOpTrunc (Fq := Fq) B C p N) row col).coeff t = 0 := by
  rw [Matrix.sub_apply, SkewSeries.coeff_sub, blockOpTrunc_coeff_of_lt B C p N row col t ht,
    sub_self]

/-- If `p^t = q_r^a`, the `τ^t` coefficient of `expRankOp r d` is `∂^{[d]} D_{r,a}^{-1}`. -/
private lemma expRankCoeff_of_prime_pow {r d t a p : ℕ}
    (hq2 : 1 < qRank (Fq := Fq) r)
    (h : p ^ t = qRank (Fq := Fq) r ^ a) :
    expRankCoeff (Fq := Fq) r d (p ^ t) =
      hasseDerivRat (Fq := Fq) d (DrankRat (Fq := Fq) r a)⁻¹ := by
  classical
  unfold expRankCoeff
  have hw : ∃ b : ℕ, p ^ t = qRank (Fq := Fq) r ^ b := ⟨a, h⟩
  rw [dif_pos hw]
  have hfind : Nat.find hw = a := by
    apply Nat.pow_right_injective hq2
    exact (Nat.find_spec hw).symm.trans h
  rw [hfind]

/-- Tail coefficient of one block row at a shifted tail index `t = f*r*(N/r + a)`. -/
private lemma expRankOp_sub_trunc_coeff_eq_of_witness (C : Type*) [Field C]
    [Algebra (RatFunc Fq) C] (p f N r d t a : ℕ) [Fact p.Prime]
    (hf : Fintype.card Fq = p ^ f) (hr : 0 < r) (hdvd : r ∣ N)
    (ha : t = f * r * (N / r + a)) :
    ((expRankOp (Fq := Fq) C p r d - expRankOpTrunc (Fq := Fq) C p N r d).coeff t) =
      algebraMap (RatFunc Fq) C
        (hasseDerivRat (Fq := Fq) d
          (DrankRat (Fq := Fq) r (N / r + a))⁻¹) := by
  classical
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hq2 : 1 < Fintype.card Fq := Fintype.one_lt_card
  have hfpos : 0 < f := by
    rcases Nat.eq_zero_or_pos f with h0 | hpos
    · exfalso
      rw [h0, pow_zero] at hf
      exact hq2.ne' (by simpa using hf)
    · exact hpos
  have hqr2 : 1 < qRank (Fq := Fq) r := by
    calc 1 < Fintype.card Fq := hq2
      _ = Fintype.card Fq ^ 1 := (pow_one _).symm
      _ ≤ Fintype.card Fq ^ r := Nat.pow_le_pow_right (by omega) hr
      _ = qRank (Fq := Fq) r := rfl
  have hqr : qRank (Fq := Fq) r = p ^ (f * r) := by
    calc qRank (Fq := Fq) r = (Fintype.card Fq) ^ r := rfl
      _ = (p ^ f) ^ r := by rw [hf]
      _ = p ^ (f * r) := (pow_mul p f r).symm
  have htor : ∀ s : ℕ, p ^ s < Fintype.card Fq ^ N ↔ s < f * N := by
    intro s
    have hqN : Fintype.card Fq ^ N = p ^ (f * N) := by
      rw [hf, ← pow_mul]
    rw [hqN, Nat.pow_lt_pow_iff_right hp1]
  have hpow_eq : p ^ t = qRank (Fq := Fq) r ^ (N / r + a) := by
    calc p ^ t = p ^ (f * r * (N / r + a)) := by rw [ha]
      _ = (p ^ (f * r)) ^ (N / r + a) := pow_mul p (f * r) (N / r + a)
      _ = (qRank (Fq := Fq) r) ^ (N / r + a) := by rw [← hqr]
  have hsub : ((expRankOp (Fq := Fq) C p r d - expRankOpTrunc (Fq := Fq) C p N r d).coeff t) =
      algebraMap (RatFunc Fq) C (expRankCoeff (Fq := Fq) r d (p ^ t)) -
        (if p ^ t < Fintype.card Fq ^ N then
          algebraMap (RatFunc Fq) C (expRankCoeff (Fq := Fq) r d (p ^ t)) else 0) := rfl
  rw [hsub]
  have ht_eq : t = f * N + f * r * a := by
    have hrd : r * (N / r) = N := Nat.mul_div_cancel' hdvd
    calc t = f * r * (N / r + a) := ha
      _ = f * (r * (N / r)) + f * r * a := by ring
      _ = f * N + f * r * a := by rw [hrd]
  have hnotlt : ¬ t < f * N := by omega
  have hnotpowlt : ¬ p ^ t < Fintype.card Fq ^ N := fun hp => hnotlt ((htor t).mp hp)
  rw [if_neg hnotpowlt, sub_zero]
  exact congrArg (algebraMap (RatFunc Fq) C)
    (expRankCoeff_of_prime_pow (Fq := Fq) (r := r) (d := d) (t := t)
      (a := N / r + a) (p := p) hqr2 hpow_eq)

/-- Tail coefficient of one block row at an index not of the shifted form is zero. -/
private lemma expRankOp_sub_trunc_coeff_eq_of_no_witness (C : Type*) [Field C]
    [Algebra (RatFunc Fq) C] (p f N r d t : ℕ) [Fact p.Prime]
    (hf : Fintype.card Fq = p ^ f) (hr : 0 < r) (hdvd : r ∣ N)
    (h : ¬ ∃ a : ℕ, t = f * r * (N / r + a)) :
    ((expRankOp (Fq := Fq) C p r d - expRankOpTrunc (Fq := Fq) C p N r d).coeff t) = 0 := by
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
  have htor : ∀ s : ℕ, p ^ s < Fintype.card Fq ^ N ↔ s < f * N := by
    intro s
    have hqN : Fintype.card Fq ^ N = p ^ (f * N) := by
      rw [hf, ← pow_mul]
    rw [hqN, Nat.pow_lt_pow_iff_right hp1]
  have hsub : ((expRankOp (Fq := Fq) C p r d - expRankOpTrunc (Fq := Fq) C p N r d).coeff t) =
      algebraMap (RatFunc Fq) C (expRankCoeff (Fq := Fq) r d (p ^ t)) -
        (if p ^ t < Fintype.card Fq ^ N then
          algebraMap (RatFunc Fq) C (expRankCoeff (Fq := Fq) r d (p ^ t)) else 0) := rfl
  rw [hsub]
  by_cases hlt : t < f * N
  · have hpLt : p ^ t < Fintype.card Fq ^ N := (htor t).mpr hlt
    rw [if_pos hpLt, sub_self]
  · have hpGe : ¬ p ^ t < Fintype.card Fq ^ N := fun hp => hlt ((htor t).mp hp)
    rw [if_neg hpGe, sub_zero]
    have hno : ¬ ∃ b : ℕ, p ^ t = qRank (Fq := Fq) r ^ b := by
      rintro ⟨b, hb⟩
      have h1 : p ^ t = p ^ (f * r * b) := by
        calc p ^ t = qRank (Fq := Fq) r ^ b := hb
          _ = (p ^ (f * r)) ^ b := by rw [← hqr]
          _ = p ^ (f * r * b) := (pow_mul p (f * r) b).symm
      have ht : t = f * r * b := Nat.pow_right_injective hp1 h1
      have htge : f * N ≤ t := by omega
      have hfb : f * N ≤ f * (r * b) := by
        have : f * r * b = f * (r * b) := by ring
        omega
      have hrb : N ≤ r * b := Nat.le_of_mul_le_mul_left hfb hfpos
      have hbge : N / r ≤ b := by
        have hrd : r * (N / r) = N := Nat.mul_div_cancel' hdvd
        exact Nat.le_of_mul_le_mul_left (by rw [hrd]; exact hrb) hr
      apply h
      refine ⟨b - N / r, ?_⟩
      have hb_eq : b = N / r + (b - N / r) := by omega
      rw [← hb_eq]
      exact ht
    change algebraMap (RatFunc Fq) C (expRankCoeff (Fq := Fq) r d (p ^ t)) = 0
    unfold expRankCoeff
    rw [dif_neg hno, map_zero]

/-- Positivity of `f` from `|𝔽_q| = p^f`. -/
private lemma f_pos_of_card_eq (p f : ℕ) [Fact p.Prime]
    (hf : Fintype.card Fq = p ^ f) : 0 < f := by
  have hq2 : 1 < Fintype.card Fq := Fintype.one_lt_card
  rcases Nat.eq_zero_or_pos f with h0 | hpos
  · exfalso
    rw [h0, pow_zero] at hf
    exact hq2.ne' (by simpa using hf)
  · exact hpos

/-- Exact convolution coefficient at `f*N + v` of one block row tail
`y * (expRankOp r d − expRankOpTrunc N r d) * z`. -/
lemma row_triple_coeff (C : Type*) [Field C] [Algebra (RatFunc Fq) C]
    (p f N v r d : ℕ) [Fact p.Prime] [CharP C p] (hf : Fintype.card Fq = p ^ f)
    (hr : 0 < r) (hdvd : r ∣ N) (yrow zrow : SkewSeries C p) :
    (yrow * (expRankOp (Fq := Fq) C p r d - expRankOpTrunc (Fq := Fq) C p N r d)
        * zrow).coeff (f * N + v) =
      ∑ i ∈ Finset.range (v + 1), ∑ a ∈ Finset.range (v + 1),
        ∑ jj ∈ Finset.range (v + 1),
        if i + f * r * a + jj = v then
          (yrow).coeff i *
            (algebraMap (RatFunc Fq) C
              (hasseDerivRat (Fq := Fq) d
                (DrankRat (Fq := Fq) r (N / r + a))⁻¹)) ^ (p ^ i) *
            (zrow).coeff jj ^ (p ^ (i + f * N + f * r * a))
        else 0 := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hfpos : 0 < f := f_pos_of_card_eq (Fq := Fq) p f hf
  have hfrpos : 0 < f * r := Nat.mul_pos hfpos hr
  have hrd : r * (N / r) = N := Nat.mul_div_cancel' hdvd
  let T := expRankOp (Fq := Fq) C p r d - expRankOpTrunc (Fq := Fq) C p N r d
  let cc : ℕ → C := fun a =>
    algebraMap (RatFunc Fq) C
      (hasseDerivRat (Fq := Fq) d (DrankRat (Fq := Fq) r (N / r + a))⁻¹)
  let m := f * N + v
  have hshift : ∀ a : ℕ, f * r * (N / r + a) = f * N + f * r * a := by
    intro a
    calc f * r * (N / r + a) = f * (r * (N / r)) + f * r * a := by ring
      _ = f * N + f * r * a := by rw [hrd]
  have htail_sum : ∀ t : ℕ, t ≤ m → T.coeff t =
      ∑ a ∈ Finset.range (v + 1), if t = f * r * (N / r + a) then cc a else 0 := by
    intro t ht
    by_cases h : ∃ a : ℕ, t = f * r * (N / r + a)
    · let a0 := Nat.find h
      have ha0 : t = f * r * (N / r + a0) := Nat.find_spec h
      have hT : T.coeff t = cc a0 := by
        dsimp only [T, cc]
        exact expRankOp_sub_trunc_coeff_eq_of_witness (Fq := Fq) C p f N r d t a0
          hf hr hdvd ha0
      rw [hT]
      have ht_eq : t = f * N + (f * r) * a0 := by
        rw [ha0, hshift a0]
      have hle : (f * r) * a0 ≤ v := by omega
      have ha0_le_v : a0 ≤ v := by
        have h1 : a0 ≤ (f * r) * a0 := by
          have : 1 ≤ f * r := Nat.succ_le_of_lt hfrpos
          simpa using Nat.mul_le_mul_right a0 this
        omega
      have huniq : ∀ a ∈ Finset.range (v + 1),
          t = f * r * (N / r + a) → a = a0 := by
        intro a _ ha
        have h_ea : t = f * N + f * r * a := by rw [ha, hshift a]
        have h_ea0 : t = f * N + f * r * a0 := by rw [ha0, hshift a0]
        have hEq : f * r * a = f * r * a0 := by
          have := h_ea.symm.trans h_ea0
          exact Nat.add_left_cancel this
        exact Nat.mul_left_cancel hfrpos (by simpa [mul_assoc] using hEq)
      have hsum : (∑ a ∈ Finset.range (v + 1),
          if t = f * r * (N / r + a) then cc a else 0) = cc a0 := by
        rw [Finset.sum_eq_single a0]
        · rw [if_pos ha0]
        · intro a ha hne
          rw [if_neg (fun h' => hne (huniq a ha h'))]
        · intro hnot
          exact absurd (Finset.mem_range.mpr (by omega : a0 < v + 1)) hnot
      rw [hsum]
    · have hT : T.coeff t = 0 := by
        dsimp only [T]
        exact expRankOp_sub_trunc_coeff_eq_of_no_witness (Fq := Fq) C p f N r d t
          hf hr hdvd h
      rw [hT]
      symm
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [if_neg]
      intro h'; exact h ⟨a, h'⟩
  have hmul_range : ∀ (a b : SkewSeries C p) (n : ℕ),
      (a * b).coeff n = ∑ i ∈ Finset.range (n + 1), a.coeff i * b.coeff (n - i) ^ (p ^ i) := by
    intro a b n
    rw [SkewSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => a.coeff i * b.coeff j ^ (p ^ i))]
  have htriple : (yrow * T * zrow).coeff m =
      ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (k + 1),
        ∑ a ∈ Finset.range (v + 1),
          if k - l = f * r * (N / r + a) then
            (yrow).coeff l * (cc a) ^ (p ^ l) * (zrow).coeff (m - k) ^ (p ^ k) else 0 := by
    rw [hmul_range (yrow * T) zrow m]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hmul_range yrow T k, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hkl : k - l ≤ m := by
      have hk' := Finset.mem_range.mp hk
      omega
    have hpowT : T.coeff (k - l) ^ (p ^ l) =
        ∑ a ∈ Finset.range (v + 1),
          if k - l = f * r * (N / r + a) then (cc a) ^ (p ^ l) else 0 := by
      rw [htail_sum (k - l) hkl]
      have hfrob : ∀ (u : ℕ → C),
          (∑ a ∈ Finset.range (v + 1), u a) ^ (p ^ l) =
            ∑ a ∈ Finset.range (v + 1), u a ^ (p ^ l) := by
        intro u
        simpa only [iterateFrobenius_def] using
          (map_sum (iterateFrobenius C p l) u (Finset.range (v + 1)))
      rw [hfrob]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hc : k - l = f * r * (N / r + a)
      · rw [if_pos hc, if_pos hc]
      · rw [if_neg hc, if_neg hc, zero_pow (pow_ne_zero l (Fact.out : p.Prime).ne_zero)]
    rw [hpowT]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hc : k - l = f * r * (N / r + a)
    · rw [if_pos hc, if_pos hc]
    · simp [hc]
  have hreindex :
      (∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (k + 1),
        ∑ a ∈ Finset.range (v + 1),
          if k - l = f * r * (N / r + a) then
            (yrow).coeff l * (cc a) ^ (p ^ l) * (zrow).coeff (m - k) ^ (p ^ k) else 0)
      = ∑ i ∈ Finset.range (v + 1), ∑ a ∈ Finset.range (v + 1),
          ∑ jj ∈ Finset.range (v + 1),
          if i + f * r * a + jj = v then
            (yrow).coeff i * (cc a) ^ (p ^ i) *
              (zrow).coeff jj ^ (p ^ (i + f * N + f * r * a)) else 0 := by
    let s1 : Finset (Σ k : ℕ, Σ l : ℕ, ℕ) :=
      (Finset.range (m + 1)).sigma (fun k =>
        (Finset.range (k + 1)).sigma (fun l => Finset.range (v + 1)))
    let s2 : Finset (Σ i : ℕ, Σ a : ℕ, ℕ) :=
      (Finset.range (v + 1)).sigma (fun i =>
        (Finset.range (v + 1)).sigma (fun a => Finset.range (v + 1)))
    let f1 : (Σ k : ℕ, Σ l : ℕ, ℕ) → C := fun x =>
      if x.1 - x.2.1 = f * r * (N / r + x.2.2) then
        (yrow).coeff x.2.1 * (cc x.2.2) ^ (p ^ x.2.1) *
          (zrow).coeff (m - x.1) ^ (p ^ x.1)
      else 0
    let g1 : (Σ i : ℕ, Σ a : ℕ, ℕ) → C := fun x =>
      if x.1 + f * r * x.2.1 + x.2.2 = v then
        (yrow).coeff x.1 * (cc x.2.1) ^ (p ^ x.1) *
          (zrow).coeff x.2.2 ^ (p ^ (x.1 + f * N + f * r * x.2.1))
      else 0
    have hL : (∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (k + 1),
        ∑ a ∈ Finset.range (v + 1),
          if k - l = f * r * (N / r + a) then
            (yrow).coeff l * (cc a) ^ (p ^ l) * (zrow).coeff (m - k) ^ (p ^ k) else 0)
        = ∑ x ∈ s1, f1 x := by
      simp only [s1, Finset.sum_sigma]
      rfl
    have hR : (∑ i ∈ Finset.range (v + 1), ∑ a ∈ Finset.range (v + 1),
        ∑ jj ∈ Finset.range (v + 1),
          if i + f * r * a + jj = v then
            (yrow).coeff i * (cc a) ^ (p ^ i) *
              (zrow).coeff jj ^ (p ^ (i + f * N + f * r * a)) else 0)
        = ∑ x ∈ s2, g1 x := by
      simp only [s2, Finset.sum_sigma]
      rfl
    rw [hL, hR]
    refine Finset.sum_bij_ne_zero
      (fun x _ _ => ⟨x.2.1, ⟨x.2.2, m - x.1⟩⟩)
      ?_ ?_ ?_ ?_
    · rintro ⟨k, ⟨l, a⟩⟩ hx _hxf
      simp only [s1, Finset.mem_sigma, Finset.mem_range] at hx
      obtain ⟨hk, hl, ha⟩ := hx
      have hcond : k - l = f * r * (N / r + a) := by
        by_contra hc
        exact _hxf (by simp [f1, hc])
      have hk_eq : k = l + f * N + f * r * a := by
        have := hshift a
        omega
      have hsum_le : l + f * r * a ≤ v := by
        have hm_def : m = f * N + v := rfl
        omega
      have hlv : l < v + 1 := by omega
      have hav : a < v + 1 := by
        have h1 : a ≤ f * r * a := by
          have : 1 ≤ f * r := Nat.succ_le_of_lt hfrpos
          simpa using Nat.mul_le_mul_right a this
        omega
      have hmkv : m - k < v + 1 := by
        have hm_def : m = f * N + v := rfl
        omega
      simp only [s2, Finset.mem_sigma, Finset.mem_range]
      exact ⟨hlv, hav, hmkv⟩
    · rintro ⟨k₁, ⟨l₁, a₁⟩⟩ hx₁ _hxf₁ ⟨k₂, ⟨l₂, a₂⟩⟩ hx₂ _hxf₂ heq
      simp only [Sigma.mk.injEq, heq_eq_eq] at heq
      obtain ⟨hl, ha, hmk⟩ := heq
      subst hl; subst ha
      simp only [s1, Finset.mem_sigma, Finset.mem_range] at hx₁ hx₂
      have hk₁ := hx₁.1
      have hk₂ := hx₂.1
      have hkk : k₁ = k₂ := by omega
      subst hkk
      rfl
    · intro b hb hbg
      rcases b with ⟨i, ⟨a, jj⟩⟩
      simp only [s2, Finset.mem_sigma, Finset.mem_range] at hb
      obtain ⟨hi, ha, hj⟩ := hb
      have hcond : i + f * r * a + jj = v := by
        by_contra hc
        exact hbg (by simp [g1, hc])
      refine ⟨⟨m - jj, ⟨i, a⟩⟩, ?_, ?_, ?_⟩
      · simp only [s1, Finset.mem_sigma, Finset.mem_range]
        have h1 : i ≤ m - jj := by
          have hm_def : m = f * N + v := rfl
          omega
        have h2 : m - jj < m + 1 := by omega
        exact ⟨h2, by omega, ha⟩
      · have hne : f1 ⟨m - jj, ⟨i, a⟩⟩ = g1 ⟨i, ⟨a, jj⟩⟩ := by
          have hkcond : (m - jj) - i = f * r * (N / r + a) := by
            have := hshift a
            have hm_def : m = f * N + v := rfl
            omega
          have hsub : m - (m - jj) = jj := by omega
          have hi_eq : i + f * N + f * r * a = m - jj := by
            have hm_def : m = f * N + v := rfl
            omega
          simp only [f1, g1, if_pos hkcond, hsub]
          rw [if_pos hcond]
          have hzexp : p ^ (i + f * N + f * r * a) = p ^ (m - jj) := by rw [hi_eq]
          rw [hzexp]
        rw [hne]
        exact hbg
      · have hsub : m - (m - jj) = jj := by omega
        simp only [hsub]
    · rintro ⟨k, ⟨l, a⟩⟩ hx hxf
      simp only [s1, Finset.mem_sigma, Finset.mem_range] at hx
      obtain ⟨hk, hl, ha⟩ := hx
      have hcond : k - l = f * r * (N / r + a) := by
        by_contra hc
        exact hxf (by simp [f1, hc])
      have hk_eq : k = l + f * N + f * r * a := by
        have := hshift a
        omega
      have hsumcond : l + f * r * a + (m - k) = v := by
        have hm_def : m = f * N + v := rfl
        omega
      have hexp : l + f * N + f * r * a = k := by omega
      simp only [f1, g1, if_pos hcond, if_pos hsumcond]
      rw [hexp]
  have hsum_coeff : (∑ row : Fin 1, (fun _ : Fin 1 => yrow * T * zrow) row).coeff m =
      ∑ row : Fin 1, ((fun _ : Fin 1 => yrow * T * zrow) row).coeff m := by
    let cH : SkewSeries C p →+ C := ⟨⟨fun a => a.coeff m, rfl⟩, fun a b => rfl⟩
    exact map_sum cH (fun _ : Fin 1 => yrow * T * zrow) Finset.univ
  calc (yrow * T * zrow).coeff (f * N + v)
      = (yrow * T * zrow).coeff m := rfl
    _ = ∑ i ∈ Finset.range (v + 1), ∑ a ∈ Finset.range (v + 1),
          ∑ jj ∈ Finset.range (v + 1),
          if i + f * r * a + jj = v then
            (yrow).coeff i * (cc a) ^ (p ^ i) *
              (zrow).coeff jj ^ (p ^ (i + f * N + f * r * a)) else 0 := by
        rw [htriple, hreindex]

/-- Exact block tail coefficient formula. With `q = p^f`, the coefficient at `f*N + v`
of `∑_row y_row * (blockOp − blockOpTrunc)_{row, outputColumn row} * z_{outputColumn row}` is the
sum over rows and triples `i + f*r*a + j = v` (where `r = rank` of the row's block) of
`y_i * (∂^{[j]} D_{r, N/r+a}^{-1})^{p^i} * z_j^{p^{i + f*N + f*r*a}}`. -/
theorem coeff_blockOp_tail_eq (B : Blocks) (C : Type*) [Field C] [Algebra (RatFunc Fq) C]
    (p f N v : ℕ) [Fact p.Prime] [CharP C p] (hf : Fintype.card Fq = p ^ f)
    (hdvd : ∀ i : Fin B.num, B.rank i ∣ N)
    (y : Fin B.totalOutputs → SkewSeries C p)
    (z : Fin B.totalInputs → SkewSeries C p) :
    (∑ row : Fin B.totalOutputs,
        y row * (blockOp (Fq := Fq) B C p - blockOpTrunc (Fq := Fq) B C p N)
          row (outputColumn B row) * z (outputColumn B row)).coeff (f * N + v) =
      ∑ row : Fin B.totalOutputs,
        let o := (B.outputEquiv).symm row
        let r := B.rank o.1
        ∑ i ∈ Finset.range (v + 1), ∑ a ∈ Finset.range (v + 1),
          ∑ jj ∈ Finset.range (v + 1),
          if i + f * r * a + jj = v then
            (y row).coeff i *
              (algebraMap (RatFunc Fq) C
                (hasseDerivRat (Fq := Fq) o.2.1
                  (DrankRat (Fq := Fq) r (N / r + a))⁻¹)) ^ (p ^ i) *
              (z (outputColumn B row)).coeff jj ^ (p ^ (i + f * N + f * r * a))
          else 0 := by
  classical
  have hentry : ∀ row : Fin B.totalOutputs,
      (blockOp (Fq := Fq) B C p - blockOpTrunc (Fq := Fq) B C p N)
          row (outputColumn B row) =
        expRankOp (Fq := Fq) C p (B.rank ((B.outputEquiv).symm row).1)
            ((B.outputEquiv).symm row).2.1 -
          expRankOpTrunc (Fq := Fq) C p N (B.rank ((B.outputEquiv).symm row).1)
            ((B.outputEquiv).symm row).2.1 := by
    intro row
    simp [blockOp, blockOpTrunc, outputColumn, Matrix.sub_apply]
  have hsum_eq :
      (∑ row : Fin B.totalOutputs,
        y row * (blockOp (Fq := Fq) B C p - blockOpTrunc (Fq := Fq) B C p N)
          row (outputColumn B row) * z (outputColumn B row)) =
      ∑ row : Fin B.totalOutputs,
        y row * (expRankOp (Fq := Fq) C p (B.rank ((B.outputEquiv).symm row).1)
            ((B.outputEquiv).symm row).2.1 -
          expRankOpTrunc (Fq := Fq) C p N (B.rank ((B.outputEquiv).symm row).1)
            ((B.outputEquiv).symm row).2.1) * z (outputColumn B row) := by
    refine Finset.sum_congr rfl fun row _ => ?_
    rw [hentry row]
  have hcoeff_sum :
      (∑ row : Fin B.totalOutputs,
        y row * (expRankOp (Fq := Fq) C p (B.rank ((B.outputEquiv).symm row).1)
            ((B.outputEquiv).symm row).2.1 -
          expRankOpTrunc (Fq := Fq) C p N (B.rank ((B.outputEquiv).symm row).1)
            ((B.outputEquiv).symm row).2.1) * z (outputColumn B row)).coeff (f * N + v) =
      ∑ row : Fin B.totalOutputs,
        (y row * (expRankOp (Fq := Fq) C p (B.rank ((B.outputEquiv).symm row).1)
            ((B.outputEquiv).symm row).2.1 -
          expRankOpTrunc (Fq := Fq) C p N (B.rank ((B.outputEquiv).symm row).1)
            ((B.outputEquiv).symm row).2.1) * z (outputColumn B row)).coeff (f * N + v) := by
    let cH : SkewSeries C p →+ C :=
      ⟨⟨fun a => a.coeff (f * N + v), rfl⟩, fun a b => rfl⟩
    exact map_sum cH _ Finset.univ
  rw [hsum_eq, hcoeff_sum]
  refine Finset.sum_congr rfl fun row _ => ?_
  have hr : 0 < B.rank ((B.outputEquiv).symm row).1 :=
    B.rank_pos ((B.outputEquiv).symm row).1
  have hd : B.rank ((B.outputEquiv).symm row).1 ∣ N :=
    hdvd ((B.outputEquiv).symm row).1
  exact row_triple_coeff (Fq := Fq) C p f N v _ _ hf hr hd
    (y row) (z (outputColumn B row))

end CarlitzAxSchanuel

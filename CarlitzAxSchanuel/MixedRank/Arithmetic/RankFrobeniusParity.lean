module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.LeadingCollision

@[expose] public section

set_option warningAsError false

/-!
# Which ranks divide `N` at a Frobenius prime (helper)

If `σ` acts as the `q^N`-Frobenius modulo `P`, then for a positive rank `r` whose constant
subfield `{y | y^{q^r} = y}` has exactly `q^r` elements, `r ∣ N` iff `σ` fixes that constant
subfield pointwise.  Hence the active rank set `{r ∈ R | r ∣ N}` is the same for every degree
`N` carrying a Frobenius prime of `σ`.
-/

namespace CarlitzAxSchanuel

open Polynomial CarlitzAxSchanuel.Arithmetic

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {K : Type*} [Field K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
  [IsScalarTower Fq[X] (RatFunc Fq) K]

/-- A nonzero element with `z ^ Q = z` (`Q ≥ 2`) is a unit at `P`, hence not in the maximal
ideal. -/
lemma not_inPrime_of_pow_eq_self (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    {Q : ℕ} (hQ : 2 ≤ Q) {z : K} (hz : z ^ Q = z) (hz0 : z ≠ 0) : ¬ InPrime P z := by
  intro hP
  have hzint : IsIntegral Fq[X] z := by
    refine ⟨(X : Fq[X][X]) ^ Q - X, ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub (by rw [Polynomial.degree_X]; exact_mod_cast (by omega : 1 < Q))
    · simp [hz]
  let zO : integralClosure Fq[X] K := ⟨z, hzint⟩
  have h1 : IntegralAt P (z ^ (Q - 2)) := by
    have := integralAt_of_mem (P := P) (zO ^ (Q - 2))
    simpa [zO] using this
  have h2 : InPrime P (z ^ (Q - 2) * z) := inPrime_mul_left h1 hP
  have h3 : z ^ (Q - 2) * z = 1 := by
    have h4 : z * z ^ (Q - 1) = z * 1 := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega), hz, mul_one]
    have h5 : z ^ (Q - 1) = 1 := mul_left_cancel₀ hz0 h4
    rw [← pow_succ, show Q - 2 + 1 = Q - 1 by omega, h5]
  rw [h3] at h2
  obtain ⟨a, b, haP, hbP, hba⟩ := h2
  apply hbP
  have : b = a := Subtype.ext (by simpa using hba)
  rwa [this]

/-- The set of roots of `X ^ n - X` in `K` is finite with at most `n` elements. -/
lemma finite_ncard_pow_eq_self_le (n : ℕ) (hn : 2 ≤ n) :
    ({y : K | y ^ n = y} : Set K).Finite ∧ ({y : K | y ^ n = y} : Set K).ncard ≤ n := by
  classical
  have hne : ((X : K[X]) ^ n - X) ≠ 0 := by
    intro h
    have := congrArg (fun f : K[X] => f.coeff n) h
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X, if_true,
      Polynomial.coeff_zero] at this
    rw [if_neg (by omega)] at this
    simp at this
  have hdeg : ((X : K[X]) ^ n - X).natDegree = n := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simpa using (by omega : 1 < n))]
    simp
  have hsub : ({y : K | y ^ n = y} : Set K) ⊆
      ↑(((X : K[X]) ^ n - X).roots.toFinset) := by
    intro y hy
    simp only [Set.mem_setOf_eq] at hy
    simp [Polynomial.mem_roots hne, hy]
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  calc ({y : K | y ^ n = y} : Set K).ncard
      ≤ (↑(((X : K[X]) ^ n - X).roots.toFinset) : Set K).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (((X : K[X]) ^ n - X).roots.toFinset).card := Set.ncard_coe_finset _
    _ ≤ (((X : K[X]) ^ n - X).roots).card := Multiset.toFinset_card_le _
    _ ≤ ((X : K[X]) ^ n - X).natDegree := Polynomial.card_roots' _
    _ = n := hdeg

/-- **Rank parity at a Frobenius prime.** If `σ` acts as the `q^N`-Frobenius modulo `P` on
integral elements, `r > 0`, `q^r = p^k` for a prime `p = char K`, and the constant subfield
`{y | y^{q^r} = y}` has `q^r` elements, then `r ∣ N` iff `σ` fixes that subfield pointwise. -/
theorem rank_dvd_iff_sigma_fixes
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (σ : K ≃ₐ[RatFunc Fq] K) {N : ℕ}
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (hfrob : ∀ y : K, IntegralAt P y → InPrime P (σ y - y ^ (Fintype.card Fq ^ N)))
    {r : ℕ} (hr : 0 < r) (hp : ∃ f : ℕ, Fintype.card Fq = p ^ f)
    (hconst : ({y : K | y ^ (qRank (Fq := Fq) r) = y} : Set K).ncard = qRank (Fq := Fq) r) :
    r ∣ N ↔ ∀ z : K, z ^ (qRank (Fq := Fq) r) = z → σ z = z := by
  classical
  obtain ⟨f, hf⟩ := hp
  have hq2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  have hQ2 : 2 ≤ qRank (Fq := Fq) r := by
    unfold qRank
    calc 2 ≤ Fintype.card Fq := hq2
      _ = Fintype.card Fq ^ 1 := (pow_one _).symm
      _ ≤ Fintype.card Fq ^ r := Nat.pow_le_pow_right (by omega) hr
  have hQp : qRank (Fq := Fq) r = p ^ (f * r) := by
    unfold qRank; rw [hf, ← pow_mul]
  -- elements `y` with `y^Q = y` are integral
  have hint : ∀ y : K, y ^ (qRank (Fq := Fq) r) = y → IntegralAt P y := by
    intro y hy
    have hyint : IsIntegral Fq[X] y := by
      refine ⟨(X : Fq[X][X]) ^ (qRank (Fq := Fq) r) - X, ?_, ?_⟩
      · exact Polynomial.monic_X_pow_sub (by rw [Polynomial.degree_X]; exact_mod_cast (by omega : 1 < qRank (Fq := Fq) r))
      · simp [hy]
    have := integralAt_of_mem (P := P) (⟨y, hyint⟩ : integralClosure Fq[X] K)
    simpa using this
  -- a closed-form `Q`-th power of a difference
  have hsubpow : ∀ x y : K, (x - y) ^ (qRank (Fq := Fq) r) =
      x ^ (qRank (Fq := Fq) r) - y ^ (qRank (Fq := Fq) r) := by
    intro x y
    rw [hQp]; exact sub_pow_char_pow x y _
  have hσpow : ∀ z : K, (σ z) ^ (qRank (Fq := Fq) r) = σ (z ^ (qRank (Fq := Fq) r)) := by
    intro z; rw [map_pow]
  -- iterating `Q`
  have hiter : ∀ y : K, y ^ (qRank (Fq := Fq) r) = y → ∀ t : ℕ,
      y ^ ((qRank (Fq := Fq) r) ^ t) = y := by
    intro y hy t
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, pow_mul, ih, hy]
  constructor
  · rintro ⟨t, rfl⟩ z hz
    have hzN : z ^ (Fintype.card Fq ^ (r * t)) = z := by
      have : Fintype.card Fq ^ (r * t) = (qRank (Fq := Fq) r) ^ t := by
        unfold qRank; rw [pow_mul]
      rw [this]; exact hiter z hz t
    have h1 := hfrob z (hint z hz)
    rw [hzN] at h1
    by_contra hne
    have hw0 : σ z - z ≠ 0 := sub_ne_zero.mpr hne
    apply not_inPrime_of_pow_eq_self P hQ2 _ hw0 h1
    rw [hsubpow, hσpow, hz]
  · intro hfix
    -- every constant is `q^N`-fixed
    have hall : ∀ y : K, y ^ (qRank (Fq := Fq) r) = y → y ^ (Fintype.card Fq ^ N) = y := by
      intro y hy
      have h1 := hfrob y (hint y hy)
      rw [hfix y hy] at h1
      by_contra hne
      have hw0 : y - y ^ (Fintype.card Fq ^ N) ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      apply not_inPrime_of_pow_eq_self P hQ2 _ hw0 h1
      rw [hsubpow, hy]
      congr 1
      rw [← pow_mul, mul_comm, pow_mul, hy]
    by_contra hnd
    set s := N % r with hs
    have hs0 : 0 < s := Nat.pos_of_ne_zero (fun h => hnd (Nat.dvd_of_mod_eq_zero h))
    have hsr : s < r := Nat.mod_lt _ hr
    have hNeq : N = r * (N / r) + s := by rw [hs]; exact (Nat.div_add_mod N r).symm
    have hsub : ({y : K | y ^ (qRank (Fq := Fq) r) = y} : Set K) ⊆
        {y : K | y ^ (Fintype.card Fq ^ s) = y} := by
      intro y hy
      simp only [Set.mem_setOf_eq] at hy ⊢
      have h1 := hall y hy
      have : Fintype.card Fq ^ N = (qRank (Fq := Fq) r) ^ (N / r) * Fintype.card Fq ^ s := by
        unfold qRank; rw [← pow_mul, ← pow_add, ← hNeq]
      rw [this, pow_mul, hiter y hy] at h1
      exact h1
    have hcs2 : 2 ≤ Fintype.card Fq ^ s := by
      calc 2 ≤ Fintype.card Fq := hq2
        _ = Fintype.card Fq ^ 1 := (pow_one _).symm
        _ ≤ Fintype.card Fq ^ s := Nat.pow_le_pow_right (by omega) hs0
    obtain ⟨hfin, hcard⟩ := finite_ncard_pow_eq_self_le (K := K) (Fintype.card Fq ^ s) hcs2
    have hle := (Set.ncard_le_ncard hsub hfin).trans hcard
    rw [hconst] at hle
    have : Fintype.card Fq ^ s < qRank (Fq := Fq) r := by
      unfold qRank; exact Nat.pow_lt_pow_right hq2 hsr
    omega

end CarlitzAxSchanuel

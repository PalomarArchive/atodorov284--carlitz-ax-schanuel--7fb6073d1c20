module

public import CarlitzAxSchanuel.Arithmetic.Leaves

@[expose] public section

set_option warningAsError false

/-!
# Counting primes

The prime-count estimate used in the arithmetic rank condition.
-/

namespace CarlitzAxSchanuel.Arithmetic

open Filter Topology

open Polynomial

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- L2.C4a. A nonzero `G ∈ 𝔽_q[θ][Z]` has at most `deg_Z G` roots `b ∈ 𝔽_q[θ]`. -/
theorem ncard_roots_le (G : Polynomial (Polynomial Fq)) (hG : G ≠ 0) :
    ({b : Fq[X] | G.eval b = 0} : Set Fq[X]).ncard ≤ G.natDegree := by
  classical
  let r : Finset Fq[X] := G.roots.toFinset
  have hr : ({b : Fq[X] | G.eval b = 0} : Set Fq[X]) = (r : Set Fq[X]) := by
    ext b
    simp [r, Polynomial.mem_roots hG, Polynomial.IsRoot]
  rw [hr, Set.ncard_coe_finset]
  have hcard := Multiset.toFinset_card_le G.roots
  have hdegree := Polynomial.card_roots hG
  have hdegree' : G.roots.card ≤ G.natDegree := by
    exact_mod_cast (show (G.roots.card : WithBot ℕ) ≤ (G.natDegree : WithBot ℕ) by
      simpa [Polynomial.degree_eq_natDegree hG] using hdegree)
  exact hcard.trans hdegree'

/-- L2.C4b. Degree of an evaluation: if `deg b ≤ N`, then
`deg_θ G(θ, b) ≤ D_θ + deg_Z G · N`, with `D_θ = max_i deg_θ (coeff_i G)`. -/
theorem natDegree_eval_le (G : Polynomial (Polynomial Fq)) (b : Fq[X]) (N : ℕ)
    (hb : b.natDegree ≤ N) :
    (G.eval b).natDegree ≤
      (G.support.sup fun i => (G.coeff i).natDegree) + G.natDegree * N := by
  classical
  let D : ℕ := G.support.sup fun i => (G.coeff i).natDegree
  rw [Polynomial.eval_eq_sum_range]
  calc
    (∑ i ∈ Finset.range (G.natDegree + 1), G.coeff i * b ^ i).natDegree
        ≤ (Finset.range (G.natDegree + 1)).fold max 0
            (fun i => (G.coeff i * b ^ i).natDegree) := by
          exact Polynomial.natDegree_sum_le _ _
    _ ≤ D + G.natDegree * N := by
      rw [Finset.fold_max_le]
      constructor
      · omega
      · intro i hi
        have hi' : i ≤ G.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        have hcoeff : (G.coeff i).natDegree ≤ D := by
          by_cases hs : i ∈ G.support
          · change (G.coeff i).natDegree ≤ G.support.sup (fun j => (G.coeff j).natDegree)
            exact Finset.le_sup (α := ℕ) (β := ℕ) (s := G.support)
              (f := fun j => (G.coeff j).natDegree) hs
          · have hz : G.coeff i = 0 := by
              by_contra hn
              exact hs (Polynomial.mem_support_iff.mpr hn)
            simp [hz, D]
        calc
          (G.coeff i * b ^ i).natDegree
              ≤ (G.coeff i).natDegree + (b ^ i).natDegree := Polynomial.natDegree_mul_le
          _ ≤ (G.coeff i).natDegree + i * b.natDegree := by
            exact Nat.add_le_add_left (Polynomial.natDegree_pow_le) _
          _ ≤ D + G.natDegree * N := by
            exact Nat.add_le_add hcoeff (Nat.mul_le_mul hi' hb)

/-- Helper for L2.C4: union bound over a finite index set with a uniform bound. -/
lemma ncard_biUnion_le_mul {ι α : Type*} (t : Set ι) (ht : t.Finite) (s : ι → Set α)
    (M : ℕ) (hM : ∀ i ∈ t, (s i).ncard ≤ M) : (⋃ i ∈ t, s i).ncard ≤ t.ncard * M := by
  classical
  refine (Set.Finite.ncard_biUnion_le ht s).trans ?_
  rw [finsum_mem_eq_finite_toFinset_sum _ ht, Set.ncard_eq_toFinset_card t ht]
  calc ∑ i ∈ ht.toFinset, (s i).ncard ≤ ∑ _i ∈ ht.toFinset, M :=
        Finset.sum_le_sum fun i hi => hM i (ht.mem_toFinset.mp hi)
    _ = ht.toFinset.card * M := by simp

/-- Helper for L2.C4: monic polynomials of a fixed degree over a finite field form a finite set. -/
lemma finite_monic_natDegree (N : ℕ) :
    ({π : Fq[X] | π.Monic ∧ π.natDegree = N} : Set Fq[X]).Finite := by
  haveI : Finite (Polynomial.degreeLT Fq (N + 1)) :=
    Finite.of_equiv _ (Polynomial.degreeLTEquiv Fq (N + 1)).symm.toEquiv
  refine (Set.toFinite ((Polynomial.degreeLT Fq (N + 1) : Submodule Fq Fq[X]) : Set Fq[X])).subset ?_
  rintro π ⟨hm, hd⟩
  rw [SetLike.mem_coe, Polynomial.mem_degreeLT]
  have : π ≠ 0 := hm.ne_zero
  rw [Polynomial.degree_eq_natDegree this, hd]
  exact_mod_cast Nat.lt_succ_self N

/-- L2.C4. For a fixed nonzero `G ∈ 𝔽_q[θ][Z]`, the number of monic irreducible `π` of degree `N`
with `π ∣ G(θ, π′)` is at most `c · (q^{N−⌈N/p⌉} + q^{⌈N/p⌉})`, with `c` independent of `N`.

Proof: there are two kinds of derivative value `b = π′`, each counted by L2.C1–C3.
* If `G(θ, b) ≠ 0`, its degree is `≤ deg_θ G + deg_Z G · N`, so it has `O(1)` prime factors of
  degree `N` (L2.C3). There are `≤ q^{N−⌈N/p⌉}` such values (L2.C2).
* At most `deg_Z G` values have `G(θ, b) = 0`, and each comes from `≤ q^{⌈N/p⌉}` monic `π` (L2.C1). -/
theorem card_bad_primes_le (G : Polynomial (Polynomial Fq)) (hG : G ≠ 0) :
    ∃ c : ℕ, ∀ N ≥ 1,
      ({π : Fq[X] | π.Monic ∧ Irreducible π ∧ π.natDegree = N ∧ π ∣ G.eval (derivative π)} :
          Set Fq[X]).ncard ≤
        c * (Fintype.card Fq ^ (N - (N + ringChar Fq - 1) / ringChar Fq) +
          Fintype.card Fq ^ ((N + ringChar Fq - 1) / ringChar Fq)) := by
  classical
  set d : ℕ := G.natDegree with hd
  set D : ℕ := G.support.sup (fun i => (G.coeff i).natDegree) with hD
  refine ⟨D + 2 * d, fun N hN => ?_⟩
  set A : ℕ := Fintype.card Fq ^ (N - (N + ringChar Fq - 1) / ringChar Fq) with hA
  set B : ℕ := Fintype.card Fq ^ ((N + ringChar Fq - 1) / ringChar Fq) with hB
  set SN : Set Fq[X] := {π : Fq[X] | π.Monic ∧ π.natDegree = N} with hSN
  have hSNfin : SN.Finite := finite_monic_natDegree N
  set R : Set Fq[X] := {b : Fq[X] | G.eval b = 0} with hR
  have hRfin : R.Finite := by
    refine (G.roots.toFinset.finite_toSet).subset ?_
    intro b hb
    simp [Polynomial.mem_roots hG, Polynomial.IsRoot, hR] at hb ⊢
    exact hb
  set B2 : Set Fq[X] := ⋃ b ∈ R, {π : Fq[X] | π.Monic ∧ π.natDegree = N ∧ derivative π = b} with hB2
  set T1 : Set Fq[X] := derivative '' SN \ R with hT1
  have hT1fin : T1.Finite := (hSNfin.image _).diff
  set B1 : Set Fq[X] := ⋃ b ∈ T1,
    {π : Fq[X] | π.Monic ∧ Irreducible π ∧ π.natDegree = N ∧ π ∣ G.eval b} with hB1
  have hsub : ({π : Fq[X] | π.Monic ∧ Irreducible π ∧ π.natDegree = N ∧
      π ∣ G.eval (derivative π)} : Set Fq[X]) ⊆ B1 ∪ B2 := by
    rintro π ⟨hm, hi, hdeg, hdiv⟩
    by_cases h0 : G.eval (derivative π) = 0
    · right
      simp only [hB2, Set.mem_iUnion]
      exact ⟨derivative π, h0, hm, hdeg, rfl⟩
    · left
      simp only [hB1, Set.mem_iUnion]
      exact ⟨derivative π, ⟨⟨π, ⟨hm, hdeg⟩, rfl⟩, h0⟩, hm, hi, hdeg, hdiv⟩
  have hB2le : B2.ncard ≤ d * B := by
    refine (ncard_biUnion_le_mul R hRfin _ B fun b _ => card_monic_with_derivative_le N b).trans ?_
    exact Nat.mul_le_mul_right _ (ncard_roots_le G hG)
  have hB1le : B1.ncard ≤ (D + d) * A := by
    have hfib : ∀ b ∈ T1, ({π : Fq[X] | π.Monic ∧ Irreducible π ∧ π.natDegree = N ∧
        π ∣ G.eval b} : Set Fq[X]).ncard ≤ D + d := by
      intro b hb
      obtain ⟨⟨π0, ⟨hm0, hd0⟩, rfl⟩, hbR⟩ := hb
      have hne : G.eval (derivative π0) ≠ 0 := hbR
      refine (card_irreducible_factors_le hne N hN).trans ?_
      have hdeg : (derivative π0).natDegree ≤ N := by
        refine (Polynomial.natDegree_derivative_le π0).trans ?_
        omega
      have := natDegree_eval_le G (derivative π0) N hdeg
      refine (Nat.div_le_div_right this).trans ?_
      refine Nat.div_le_of_le_mul ?_
      nlinarith [Nat.mul_le_mul_right D hN]
    refine (ncard_biUnion_le_mul T1 hT1fin _ (D + d) hfib).trans ?_
    rw [mul_comm]
    refine Nat.mul_le_mul_left _ ?_
    exact (Set.ncard_le_ncard Set.diff_subset (hSNfin.image _)).trans (card_derivative_image_le N)
  have hB12fin : (B1 ∪ B2).Finite := by
    refine hSNfin.subset ?_
    rintro π (hπ | hπ)
    · simp only [hB1, Set.mem_iUnion] at hπ
      obtain ⟨b, _, hm, _, hdeg, _⟩ := hπ
      exact ⟨hm, hdeg⟩
    · simp only [hB2, Set.mem_iUnion] at hπ
      obtain ⟨b, _, hm, hdeg, _⟩ := hπ
      exact ⟨hm, hdeg⟩
  calc ({π : Fq[X] | π.Monic ∧ Irreducible π ∧ π.natDegree = N ∧
          π ∣ G.eval (derivative π)} : Set Fq[X]).ncard
      ≤ (B1 ∪ B2).ncard := Set.ncard_le_ncard hsub hB12fin
    _ ≤ B1.ncard + B2.ncard := Set.ncard_union_le _ _
    _ ≤ (D + d) * A + d * B := Nat.add_le_add hB1le hB2le
    _ ≤ (D + 2 * d) * (A + B) := by nlinarith [Nat.zero_le (A * d), Nat.zero_le (B * D), Nat.zero_le (B * d)]

/-- E13d. **Counting contradiction** (pure analysis). For `q ≥ 2`, `p ≥ 2` and constants `c ≥ 0`,
`c' > 0`, eventually `c·(q^{N−⌈N/p⌉} + q^{⌈N/p⌉}) < c'·q^N/N`. (Both terms are `≤ q^{N − N/p + 1}`, and
`q^{N/p − 1} / N → ∞`.) -/
theorem eventually_count_lt (q p c : ℕ) (hq : 2 ≤ q) (hp : 2 ≤ p) (c' : ℝ) (hc' : 0 < c') :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (c : ℝ) * ((q : ℝ) ^ (N - (N + p - 1) / p) + (q : ℝ) ^ ((N + p - 1) / p)) <
        c' * (q : ℝ) ^ N / N := by

  set K : ℝ := (c : ℝ) * q * p * 2 with hK
  have hKnn : 0 ≤ K := by positivity
  -- s / 2^s → 0
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_two : (1 : ℝ) < 2)
  have hev : ∀ᶠ s : ℕ in atTop, (s : ℝ) ^ 1 / 2 ^ s < c' / (K + 1) :=
    hlim.eventually (gt_mem_nhds (by positivity))
  obtain ⟨s0, hs0⟩ := eventually_atTop.mp hev
  refine ⟨p * s0 + 1, fun N hN => ?_⟩
  have hp0 : 0 < p := by omega
  set s : ℕ := (N + p - 1) / p with hs
  have hdm := Nat.div_add_mod (N + p - 1) p
  have hmod := Nat.mod_lt (N + p - 1) hp0
  have hps : N ≤ p * s := by
    rw [← hs] at hdm
    generalize (N + p - 1) % p = r at hdm hmod
    generalize p * s = ps at hdm ⊢
    omega
  have hs_ge : s0 ≤ s := by
    by_contra h
    push Not at h
    have : p * s ≤ p * s0 := Nat.mul_le_mul_left p h.le
    have : p * s < p * s0 + 1 := by omega
    omega
  have h2s : 2 * s ≤ N + 1 := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · omega
    · have h1 : p * s ≤ N + p - 1 := by rw [← hs] at hdm; omega
      have h3 : p * (s - 1) ≤ N - 1 := by
        have : p * s = p * (s - 1) + p := by
          conv_lhs => rw [show s = (s - 1) + 1 by omega]
          ring
        omega
      have : 2 * (s - 1) ≤ p * (s - 1) := Nat.mul_le_mul_right _ hp
      omega
  have hsN : s ≤ N := by omega
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hq0 : (0 : ℝ) < q := by linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by nlinarith : 0 < N)
  -- both terms are bounded by q^(N-s+1)
  have hterm : (q : ℝ) ^ s ≤ (q : ℝ) ^ (N - s + 1) :=
    pow_le_pow_right₀ hq1 (by omega)
  have hterm2 : (q : ℝ) ^ (N - s) ≤ (q : ℝ) ^ (N - s + 1) :=
    pow_le_pow_right₀ hq1 (by omega)
  have hLHS : (c : ℝ) * ((q : ℝ) ^ (N - s) + (q : ℝ) ^ s) ≤ (c : ℝ) * (2 * q) * (q : ℝ) ^ (N - s) := by
    have : (q : ℝ) ^ (N - s) + (q : ℝ) ^ s ≤ 2 * q * (q : ℝ) ^ (N - s) := by
      have h1 : (q : ℝ) ^ s ≤ q * (q : ℝ) ^ (N - s) := by
        calc (q : ℝ) ^ s ≤ (q : ℝ) ^ (N - s + 1) := hterm
          _ = q * (q : ℝ) ^ (N - s) := by ring
      nlinarith [pow_pos hq0 (N - s)]
    calc (c : ℝ) * ((q : ℝ) ^ (N - s) + (q : ℝ) ^ s) ≤ (c : ℝ) * (2 * q * (q : ℝ) ^ (N - s)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hpow : (q : ℝ) ^ N = (q : ℝ) ^ (N - s) * (q : ℝ) ^ s := by
    rw [← pow_add]; congr 1; omega
  have h2s_le : (2 : ℝ) ^ s ≤ (q : ℝ) ^ s := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (by omega : 2 ≤ q)) s
  have hk := hs0 s hs_ge
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hk
  have hNle : (N : ℝ) ≤ p * s := by exact_mod_cast hps
  -- need: K * s < c' * 2^s  hence 2 c q N < c' q^s
  have hmain : (c : ℝ) * (2 * q) * N < c' * (q : ℝ) ^ s := by
    have h1 : (c : ℝ) * (2 * q) * N ≤ (c : ℝ) * (2 * q) * (p * s) :=
      mul_le_mul_of_nonneg_left hNle (by positivity)
    have h2 : (c : ℝ) * (2 * q) * (p * s) = K * s := by rw [hK]; ring
    have h3 : K * s < c' * 2 ^ s := by
      simp only [pow_one] at hk
      nlinarith [Nat.cast_nonneg (α := ℝ) s]
    nlinarith
  rw [lt_div_iff₀ hNpos]
  calc (c : ℝ) * ((q : ℝ) ^ (N - s) + (q : ℝ) ^ s) * N
      ≤ (c : ℝ) * (2 * q) * (q : ℝ) ^ (N - s) * N := mul_le_mul_of_nonneg_right hLHS hNpos.le
    _ = ((c : ℝ) * (2 * q) * N) * (q : ℝ) ^ (N - s) := by ring
    _ < (c' * (q : ℝ) ^ s) * (q : ℝ) ^ (N - s) := mul_lt_mul_of_pos_right hmain (pow_pos hq0 _)
    _ = c' * (q : ℝ) ^ N := by rw [hpow]; ring


end CarlitzAxSchanuel.Arithmetic

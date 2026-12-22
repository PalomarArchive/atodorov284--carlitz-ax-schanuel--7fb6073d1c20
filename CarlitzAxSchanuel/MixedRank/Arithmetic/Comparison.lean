module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.Count

@[expose] public section

set_option warningAsError false

/-!
# Exponential comparison for the conjugate-factor count

: the two error contributions in `ncard_conjugate_bad_le` are eventually smaller than
`c q^N / N` for any fixed `c > 0`. Generalizes `eventually_count_lt`.
-/

namespace CarlitzAxSchanuel

/-- For fixed `q ≥ 2`, `p ≥ 2`, `l > 0`, any fixed `c₂: ℝ` and `c > 0`, eventually
`c₂ (q^{N - ⌈v/p⌉} + q^{N - v + ⌈v/p⌉}) < c q^N / N`, where `v = N / l` and
`⌈v/p⌉ = (v + p - 1) / p`. -/
theorem eventually_conjugate_count_lt (q p l : ℕ) (hq : 2 ≤ q) (hp : 2 ≤ p) (hl : 0 < l)
    (c₂ : ℝ) (c : ℝ) (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c₂ * ((q : ℝ) ^ (N - (N / l + p - 1) / p) +
          (q : ℝ) ^ (N - N / l + (N / l + p - 1) / p)) <
        c * (q : ℝ) ^ N / N := by
  classical
  have hp_pos : 0 < p := by omega
  have hq_pos : 0 < q := by omega
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hq2R : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  let A : ℕ := l * (4 * p + 1)
  let K : ℝ := 2 * |c₂| * (A : ℝ) * 2
  have hKnonneg : 0 ≤ K := by
    dsimp only [K]
    positivity
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_two : (1 : ℝ) < 2)
  have hev : ∀ᶠ s : ℕ in Filter.atTop, (s : ℝ) ^ 1 / 2 ^ s < c / (K + 1) :=
    hlim.eventually (gt_mem_nhds (by positivity))
  obtain ⟨s0, hs0⟩ := Filter.eventually_atTop.mp hev
  refine ⟨l * (4 * p * (s0 + 2)), fun N hN => ?_⟩
  have hNpos : 0 < N := by
    have hN0 : 0 < l * (4 * p * (s0 + 2)) := by positivity
    omega
  set v : ℕ := N / l with hvdef
  set a : ℕ := (v + p - 1) / p with hadef
  set d : ℕ := v / (4 * p) with hddef
  have hv_ge : 4 * p * (s0 + 2) ≤ v := by
    rw [hvdef, Nat.le_div_iff_mul_le hl]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hN
  have hd_ge2 : s0 + 2 ≤ d := by
    rw [hddef, Nat.le_div_iff_mul_le (by positivity : 0 < 4 * p)]
    simpa [mul_comm] using hv_ge
  have hd_ge : s0 ≤ d := by omega
  have hv_ge4p : 4 * p ≤ v := by
    have : 4 * p ≤ 4 * p * (s0 + 2) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hd_le_a : d ≤ a := by
    have h1 : d ≤ v / p := by
      rw [hddef]
      exact Nat.div_le_div_left (by omega : p ≤ 4 * p) hp_pos
    have h2 : v / p ≤ a := by
      rw [hadef]
      exact Nat.div_le_div_right (by omega : v ≤ v + p - 1)
    exact h1.trans h2
  have hda_le_v : d + a ≤ v := by
    rw [hddef, hadef]
    have h1 : v / (4 * p) ≤ v / 4 :=
      Nat.div_le_div_left (by omega : 4 ≤ 4 * p) (by norm_num)
    have h2 : (v + p - 1) / p ≤ (v + p - 1) / 2 :=
      Nat.div_le_div_left hp (by norm_num : 0 < 2)
    have h3 : p - 1 ≤ v / 2 := by
      have hpv : p ≤ v / 2 := by
        rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
        omega
      omega
    have h4 : (v + p - 1) / 2 ≤ (v + v / 2) / 2 :=
      Nat.div_le_div_right (by omega)
    omega
  have ha_le_v : a ≤ v := by omega
  have hd_le_v : d ≤ v := by omega
  have hv_le_N : v ≤ N := by
    rw [hvdef]
    exact Nat.div_le_self N l
  have hdexp1 : N - a ≤ N - d := by omega
  have hdexp2 : N - v + a ≤ N - d := by
    have hdeq : N - v + a = N - (v - a) := by omega
    rw [hdeq]
    have hle : d ≤ v - a := by omega
    omega
  have hpow1 : (q : ℝ) ^ (N - a) ≤ (q : ℝ) ^ (N - d) :=
    pow_le_pow_right₀ hq1 hdexp1
  have hpow2 : (q : ℝ) ^ (N - v + a) ≤ (q : ℝ) ^ (N - d) :=
    pow_le_pow_right₀ hq1 hdexp2
  have hsum_nonneg : 0 ≤ (q : ℝ) ^ (N - a) + (q : ℝ) ^ (N - v + a) := by positivity
  have hL_le : c₂ * ((q : ℝ) ^ (N - a) + (q : ℝ) ^ (N - v + a)) ≤
      2 * |c₂| * (q : ℝ) ^ (N - d) := by
    calc c₂ * ((q : ℝ) ^ (N - a) + (q : ℝ) ^ (N - v + a))
        ≤ |c₂| * ((q : ℝ) ^ (N - a) + (q : ℝ) ^ (N - v + a)) :=
          mul_le_mul_of_nonneg_right (le_abs_self c₂) hsum_nonneg
      _ ≤ |c₂| * (2 * (q : ℝ) ^ (N - d)) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg c₂)
          linarith
      _ = 2 * |c₂| * (q : ℝ) ^ (N - d) := by ring
  have hN_bound_nat : N ≤ A * (d + 1) := by
    have hv_lt : v < 4 * p * (d + 1) := by
      have hdm := Nat.div_add_mod v (4 * p)
      have hmod := Nat.mod_lt v (by positivity : 0 < 4 * p)
      have hv_eq : 4 * p * d + v % (4 * p) = v := by
        simpa [hddef, mul_comm] using hdm
      calc v = 4 * p * d + v % (4 * p) := hv_eq.symm
        _ < 4 * p * d + 4 * p := Nat.add_lt_add_left hmod _
        _ = 4 * p * (d + 1) := by ring
    have hN_lt : N < l * (v + 1) := by
      have hdm := Nat.div_add_mod N l
      have hmod := Nat.mod_lt N hl
      have hNeq : l * v + N % l = N := by
        simpa [hvdef] using hdm
      calc N = l * v + N % l := hNeq.symm
        _ < l * v + l := Nat.add_lt_add_left hmod _
        _ = l * (v + 1) := by ring
    have hv1 : v + 1 ≤ 4 * p * (d + 1) := by omega
    have h1 : N < l * (4 * p * (d + 1)) := lt_of_lt_of_le hN_lt (Nat.mul_le_mul_left l hv1)
    have h2 : l * (4 * p * (d + 1)) ≤ l * (4 * p + 1) * (d + 1) := by
      have : 4 * p * (d + 1) ≤ (4 * p + 1) * (d + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      calc l * (4 * p * (d + 1)) ≤ l * ((4 * p + 1) * (d + 1)) :=
            Nat.mul_le_mul_left l this
        _ = l * (4 * p + 1) * (d + 1) := by ring
    have h3 : N ≤ l * (4 * p + 1) * (d + 1) := le_of_lt (lt_of_lt_of_le h1 h2)
    simpa [A, mul_assoc] using h3
  have hN_bound_real : (N : ℝ) ≤ (A : ℝ) * ((d : ℝ) + 1) := by
    exact_mod_cast hN_bound_nat
  have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := by
    have : 1 ≤ d := by omega
    exact_mod_cast this
  have hKd : 2 * |c₂| * (N : ℝ) ≤ K * (d : ℝ) := by
    have hAcoef : 0 ≤ 2 * |c₂| := by positivity
    have h1 : 2 * |c₂| * (N : ℝ) ≤ 2 * |c₂| * ((A : ℝ) * ((d : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hN_bound_real hAcoef
    have h2 : ((d : ℝ) + 1) ≤ 2 * (d : ℝ) := by linarith
    have h3 : 2 * |c₂| * ((A : ℝ) * ((d : ℝ) + 1)) ≤
        2 * |c₂| * ((A : ℝ) * (2 * (d : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ hAcoef
      apply mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : 2 * |c₂| * ((A : ℝ) * (2 * (d : ℝ))) = K * (d : ℝ) := by
      dsimp only [K]
      ring
    linarith
  have hhd := hs0 d hd_ge
  have hlimit : K * ((d : ℝ) / 2 ^ d) < c := by
    have hK1pos : (0 : ℝ) < K + 1 := by linarith
    have hmul := mul_lt_mul_of_pos_left hhd hK1pos
    have hright : (K + 1) * (c / (K + 1)) = c := by
      field_simp
    rw [hright] at hmul
    have hnonneg : 0 ≤ (d : ℝ) / 2 ^ d := by positivity
    have hKle : K * ((d : ℝ) / 2 ^ d) ≤ (K + 1) * ((d : ℝ) / 2 ^ d) :=
      mul_le_mul_of_nonneg_right (by linarith : K ≤ K + 1) hnonneg
    simp only [Nat.cast_pow, Nat.cast_ofNat, pow_one] at hmul
    exact lt_of_le_of_lt hKle hmul
  have h2dpos : (0 : ℝ) < 2 ^ d := by positivity
  have hK2 : K * (d : ℝ) = K * ((d : ℝ) / 2 ^ d) * 2 ^ d := by
    field_simp [ne_of_gt h2dpos]
  have hpow2d_le : (2 : ℝ) ^ d ≤ (q : ℝ) ^ d :=
    pow_le_pow_left₀ (by norm_num) hq2R d
  have hstrict : 2 * |c₂| * (N : ℝ) < c * (q : ℝ) ^ d := by
    have h1 : K * (d : ℝ) < c * 2 ^ d := by
      rw [hK2]
      exact mul_lt_mul_of_pos_right hlimit h2dpos
    have h2 : c * 2 ^ d ≤ c * (q : ℝ) ^ d :=
      mul_le_mul_of_nonneg_left hpow2d_le (le_of_lt hc)
    exact lt_of_le_of_lt (hKd.trans (le_of_eq rfl)) (h1.trans_le h2)
  have hqNd_pos : (0 : ℝ) < (q : ℝ) ^ (N - d) := by positivity
  have hNreal_pos : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hfinal : 2 * |c₂| * (q : ℝ) ^ (N - d) < c * (q : ℝ) ^ N / N := by
    have hqeq : (q : ℝ) ^ d * (q : ℝ) ^ (N - d) = (q : ℝ) ^ N := by
      rw [← pow_add]
      congr 1
      omega
    have hstep : 2 * |c₂| * (N : ℝ) * (q : ℝ) ^ (N - d) <
        c * (q : ℝ) ^ d * (q : ℝ) ^ (N - d) :=
      mul_lt_mul_of_pos_right hstrict hqNd_pos
    have hstep2 : 2 * |c₂| * (N : ℝ) * (q : ℝ) ^ (N - d) < c * (q : ℝ) ^ N := by
      calc 2 * |c₂| * (N : ℝ) * (q : ℝ) ^ (N - d)
          < c * (q : ℝ) ^ d * (q : ℝ) ^ (N - d) := hstep
        _ = c * ((q : ℝ) ^ d * (q : ℝ) ^ (N - d)) := by ring
        _ = c * (q : ℝ) ^ N := by rw [hqeq]
    have hdiv := div_lt_div_of_pos_right hstep2 hNreal_pos
    have hleft : 2 * |c₂| * (N : ℝ) * (q : ℝ) ^ (N - d) / N =
        2 * |c₂| * (q : ℝ) ^ (N - d) := by
      field_simp [ne_of_gt hNreal_pos]
    rwa [hleft] at hdiv
  exact lt_of_le_of_lt hL_le hfinal

end CarlitzAxSchanuel

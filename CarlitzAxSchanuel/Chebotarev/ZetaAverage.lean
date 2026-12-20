module

public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.Complex.Basic

/-! # Averaging the normalized point count along a progression -/

@[expose] public section

namespace CarlitzAxSchanuel.Chebotarev

open Filter Topology

/-- The Cesàro means of a geometric sequence with ratio in the closed complex unit disc
converge to zero as long as the ratio differs from one. -/
theorem tendsto_cesaro_geometric_smul (c z : ℂ) (hz : ‖z‖ ≤ 1) (hne : z ≠ 1) :
    Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n, c * z ^ j) atTop (𝓝 0) := by
  let C := ‖c‖ * (2 / ‖z - 1‖)
  have hsum (n : ℕ) : ‖∑ j ∈ Finset.range n, c * z ^ j‖ ≤ C := by
    rw [← Finset.mul_sum, geom_sum_eq hne, norm_mul, norm_div]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg c)
    apply div_le_div_of_nonneg_right _ (norm_nonneg (z - 1))
    have hp : ‖z ^ n‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg z) hz
    calc
      ‖z ^ n - 1‖ ≤ ‖z ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith
  have hlim : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const C
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left (hsum n) (by positivity)

/-- Real parts of powers of `z` have vanishing average on a progression of step `d`
when `z` lies in the closed unit disc and `z^d ≠ 1`. -/
theorem tendsto_cesaro_re_pow_progression (z : ℂ) (a d : ℕ) (hz : ‖z‖ ≤ 1)
    (hne : z ^ d ≠ 1) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (z ^ (a + d * j)).re)
      atTop (𝓝 0) := by
  have hz' : ‖z ^ d‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg z) hz
  have h := (Complex.continuous_re.tendsto 0).comp (tendsto_cesaro_geometric_smul (z ^ a) (z ^ d) hz' hne)
  simpa only [Function.comp_def, Complex.zero_re, Complex.smul_re, Complex.reCLM_apply,
    Complex.re_sum, smul_eq_mul, ← pow_add, ← pow_mul] using h

/-- The normalized zeta point-count expression has Cesàro mean tending to one along
any progression whose step `d` is incompatible with a reciprocal root of unit order
 dividing `d`. The finite index set permits roots to be listed with multiplicity. -/
theorem tendsto_zeta_cesaro_progression {ι : Type*} (s : Finset ι) (z : ι → ℂ)
    {q : ℝ} (hq : 1 < q) (a d : ℕ) (hd : 0 < d)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1) (hne : ∀ i ∈ s, z i ^ d ≠ 1)
    {u : ℕ → ℝ} (hu : ∀ n, u n = 1 + q⁻¹ ^ n - ∑ i ∈ s, (z i ^ n).re) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, u (a + d * j)) atTop (𝓝 1) := by
  have harg : Tendsto (fun j : ℕ => a + d * j) atTop atTop := by
    refine tendsto_atTop_mono (fun j => ?_) tendsto_id
    exact (by omega : j ≤ 1 * j).trans ((Nat.mul_le_mul_right _ (by omega : 1 ≤ d)).trans (by omega))
  have hqpos : 0 < q := by linarith
  have hpow : Tendsto (fun j : ℕ => q⁻¹ ^ (a + d * j)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hqpos.le)
      ((inv_lt_one₀ hqpos).mpr hq)).comp harg
  have hbase : Tendsto (fun j : ℕ => 1 + q⁻¹ ^ (a + d * j)) atTop (𝓝 1) := by
    simpa only [add_zero] using hpow.const_add 1
  have hroots : Tendsto (fun n : ℕ =>
      ∑ i ∈ s, (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (z i ^ (a + d * j)).re) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum s fun i hi => tendsto_cesaro_re_pow_progression (z i) a d (hz i hi) (hne i hi))
  convert (hbase.cesaro.sub hroots) using 1
  · ext n
    simp only [hu, Finset.sum_sub_distrib, mul_sub]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
  · simp

/-- For cofinally many terms on the progression `1 + d*j`, the normalized point count
is at least one half. Apply the Cesàro limit to each shifted tail of the progression. -/
theorem exists_half_le_zeta_progression {ι : Type*} (s : Finset ι) (z : ι → ℂ)
    {q : ℝ} (hq : 1 < q) (d : ℕ) (hd : 0 < d)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1) (hne : ∀ i ∈ s, z i ^ d ≠ 1)
    {u : ℕ → ℝ} (hu : ∀ n, u n = 1 + q⁻¹ ^ n - ∑ i ∈ s, (z i ^ n).re)
    (j₀ : ℕ) : ∃ j ≥ j₀, (1 / 2 : ℝ) ≤ u (1 + d * j) := by
  by_contra! hsmall
  let a := 1 + d * j₀
  have hlim := tendsto_zeta_cesaro_progression s z hq a d hd hz hne hu
  have hb (j : ℕ) : u (a + d * j) ≤ 1 / 2 := by
    have he : a + d * j = 1 + d * (j₀ + j) := by dsimp [a]; ring
    rw [he]
    exact (hsmall (j₀ + j) (by omega)).le
  have havg : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) < (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, u (a + d * j) :=
    hlim.eventually (lt_mem_nhds (by norm_num))
  obtain ⟨n, hn⟩ := (havg.and (eventually_ge_atTop (1 : ℕ))).exists
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn.2
  have hsum : ∑ j ∈ Finset.range n, u (a + d * j) ≤ (n : ℝ) * (1 / 2) := by
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.range n) fun j _ => hb j)
  apply hn.1.not_ge
  calc
    (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, u (a + d * j) ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (1 / 2)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 / 2 := by rw [← mul_assoc, inv_mul_cancel₀ hnpos.ne', one_mul]

end CarlitzAxSchanuel.Chebotarev

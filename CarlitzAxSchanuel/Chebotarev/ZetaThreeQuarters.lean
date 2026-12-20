module

public import CarlitzAxSchanuel.Chebotarev.ZetaShift
public import CarlitzAxSchanuel.Chebotarev.ZetaBoundaryExclusion

@[expose] public section

/-! # Three-quarters density on arbitrary residue progressions

Strengthens the Z03b/Z04a spectral lower bound from `1/2` to `3/4` so that subtracting a
bounded off-chart contribution still leaves `>= 1/2` of the field size. The phase hypothesis
is discharged unconditionally by `phase_ne_one_of_root`. -/

namespace CarlitzAxSchanuel.Chebotarev

open Polynomial PowerSeries Filter Topology

theorem exists_three_quarters_le_zeta_progression_of_shift {ι : Type*} (s : Finset ι) (z : ι → ℂ)
    {q : ℝ} (hq : 1 < q) (a d : ℕ) (ha : 0 < a) (hd : 0 < d)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1) (hne : ∀ i ∈ s, z i ^ d ≠ 1)
    {u : ℕ → ℝ} (hu : ∀ n, u n = 1 + q⁻¹ ^ n - ∑ i ∈ s, (z i ^ n).re)
    (j₀ : ℕ) : ∃ j ≥ j₀, (3 / 4 : ℝ) ≤ u (a + d * j) := by
  by_contra! hsmall
  let a' := a + d * j₀
  have ha' : 0 < a' := by dsimp [a']; omega
  have hlim := tendsto_zeta_cesaro_progression s z hq a' d hd hz hne hu
  have hb (j : ℕ) : u (a' + d * j) ≤ 3 / 4 := by
    have he : a' + d * j = a + d * (j₀ + j) := by dsimp [a']; ring
    rw [he]
    exact (hsmall (j₀ + j) (by omega)).le
  have havg : ∀ᶠ n : ℕ in atTop,
      (7 / 8 : ℝ) < (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, u (a' + d * j) :=
    hlim.eventually (lt_mem_nhds (by norm_num : (7 / 8 : ℝ) < 1))
  obtain ⟨n, hn⟩ := (havg.and (eventually_ge_atTop (1 : ℕ))).exists
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn.2
  have hsum : ∑ j ∈ Finset.range n, u (a' + d * j) ≤ (n : ℝ) * (3 / 4) := by
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.range n) fun j _ => hb j)
  apply hn.1.not_ge
  calc
    (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, u (a' + d * j) ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (3 / 4)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 3 / 4 := by rw [← mul_assoc, inv_mul_cancel₀ hnpos.ne', one_mul]
    _ ≤ 7 / 8 := by norm_num

theorem exists_cofinal_logDerivCoeff_ge_three_quarters_shift_unconditional
    {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Finite k] (hdeg : degreeIndex hF = 1)
    (P : Polynomial ℚ)
    (hP : curveZetaSeries k F *
      (zetaDenominator (Nat.card k : ℚ) (degreeIndex hF) : PowerSeries ℚ) =
        (P : PowerSeries ℚ))
    (a₀ : ℕ) (ha₀ : 0 < a₀) (r : ℕ) (hr : 0 < r)
    (j₀ : ℕ) :
    ∃ j ≥ j₀, (3 / 4 : ℝ) * (Nat.card k : ℝ) ^ (a₀ + r * j) ≤
      (logDerivCoeffNat (k := k) (F := F) (a₀ + r * j) : ℝ) := by
  classical
  let Qc : ℂ := Nat.card k
  let Qr : ℝ := Nat.card k
  have hcard1 : 1 < Nat.card k := Finite.one_lt_card (α := k)
  have hQr1 : 1 < Qr := by dsimp [Qr]; exact_mod_cast hcard1
  have hQr0 : 0 < Qr := by linarith
  have hQc_ne : Qc ≠ 0 := by
    dsimp [Qc]
    exact_mod_cast (Nat.ne_of_gt (lt_trans Nat.zero_lt_one hcard1))
  let Pc : Polynomial ℂ := P.map (algebraMap ℚ ℂ)
  have hP0 : P.eval 0 = 1 := eval_zero_eq_one_of_curveZeta_rational hF hdeg P hP
  have hPc0 : Pc.eval 0 ≠ 0 := by
    dsimp [Pc]
    rw [Polynomial.eval_map, Polynomial.eval₂_at_zero,
      Polynomial.coeff_zero_eq_eval_zero, hP0]
    norm_num
  have hPc_ne : Pc ≠ 0 := by
    intro h
    rw [h] at hPc0
    simp at hPc0
  let ι := Fin Pc.roots.toList.length
  let z : ι → ℂ := fun i => (Qc * Pc.roots.toList.get i)⁻¹
  have hroot_mem : ∀ i : ι, Pc.roots.toList.get i ∈ Pc.roots := by
    intro i
    have hlist : Pc.roots.toList.get i ∈ Pc.roots.toList := List.get_mem Pc.roots.toList i
    exact Multiset.mem_toList.mp hlist
  have hroot_norm : ∀ i : ι, Qr⁻¹ ≤ ‖Pc.roots.toList.get i‖ := by
    intro i
    have hmem := hroot_mem i
    have heval : Pc.eval (Pc.roots.toList.get i) = 0 :=
      (Polynomial.mem_roots hPc_ne).mp hmem
    have h := curveZetaSeries_root_norm_ge hF hex P hP heval
    simpa [Qr] using h
  have hz : ∀ i : ι, ‖z i‖ ≤ 1 := by
    intro i
    dsimp [z]
    exact norm_z_le_one_of_root_norm Qr hQr0 (Pc.roots.toList.get i) (hroot_norm i)
  have hne : ∀ i : ι, z i ^ r ≠ 1 := by
    intro i
    dsimp [z, Qc]
    exact phase_ne_one_of_root hF hex hdeg P hP r hr (hroot_mem i)
  let u : ℕ → ℝ := fun n =>
    if n = 0 then 1 + Qr⁻¹ ^ 0 - ∑ i : ι, (z i ^ 0).re
    else (logDerivCoeffNat (k := k) (F := F) n : ℝ) / Qr ^ n
  have hu : ∀ n : ℕ, u n = 1 + Qr⁻¹ ^ n - ∑ i : ι, (z i ^ n).re := by
    intro n
    cases n with
    | zero => simp [u]
    | succ m =>
      dsimp [u]
      have hcoeff := zeta_logDerivCoeff_eq_roots hF hex hdeg P hP m
      have hsum_div : ((Pc.roots.map (fun ρ => (ρ⁻¹) ^ (m + 1))).sum) / Qc ^ (m + 1) =
          ∑ i : ι, z i ^ (m + 1) := by
        rw [multiset_sum_map_eq_fin_sum Pc.roots (fun ρ => (ρ⁻¹) ^ (m + 1))]
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [z]
        exact (zeta_phase_relation Qc (m + 1) (Pc.roots.toList.get i)).symm
      have hcoeff' : (logDerivCoeffNat (k := k) (F := F) (m + 1) : ℂ) =
          (1 : ℂ) + Qc ^ (m + 1) -
            ((Pc.roots.map (fun ρ => (ρ⁻¹) ^ (m + 1))).sum) := by
        simpa [Pc, Qc] using hcoeff
      have hcomplex : (logDerivCoeffNat (k := k) (F := F) (m + 1) : ℂ) / Qc ^ (m + 1) =
          (1 : ℂ) + (Qc ^ (m + 1))⁻¹ - ∑ i : ι, z i ^ (m + 1) := by
        rw [hcoeff']
        have hQpow : Qc ^ (m + 1) ≠ 0 := pow_ne_zero _ hQc_ne
        rw [← hsum_div]
        field_simp [hQpow]
        ring
      -- convert to real parts
      have hQcast : Qc = (Qr : ℂ) := by simp [Qc, Qr]
      have hcast_div : (logDerivCoeffNat (k := k) (F := F) (m + 1) : ℂ) / Qc ^ (m + 1) =
          (((logDerivCoeffNat (k := k) (F := F) (m + 1) : ℝ) / Qr ^ (m + 1) : ℝ) : ℂ) := by
        rw [hQcast]
        simp [Complex.ofReal_div, Complex.ofReal_pow]
      have hreal := congrArg Complex.re hcomplex
      rw [hcast_div, Complex.ofReal_re] at hreal
      simp only [Complex.add_re, Complex.one_re, Complex.sub_re,
        Complex.re_sum] at hreal
      -- inverse real part
      have hinv_re : ((Qc ^ (m + 1))⁻¹).re = (Qr⁻¹) ^ (m + 1) := by
        rw [hQcast]
        have : ((Qr : ℂ) ^ (m + 1))⁻¹ = (((Qr⁻¹) ^ (m + 1) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_pow, ← Complex.ofReal_inv]
          congr 1
          rw [inv_pow]
        rw [this, Complex.ofReal_re]
      rw [hinv_re] at hreal
      exact hreal
  obtain ⟨j, hj, hjhalf⟩ := exists_three_quarters_le_zeta_progression_of_shift (s := (Finset.univ : Finset ι))
    (z := z) (q := Qr) (hq := hQr1) (a := a₀) (d := r) (ha := ha₀) (hd := hr)
    (hz := by intro i _; exact hz i)
    (hne := by intro i _; exact hne i)
    (hu := by
      intro n
      simpa using hu n)
    (j₀ := j₀)
  refine ⟨j, hj, ?_⟩
  have hnpos : a₀ + r * j ≠ 0 := by omega
  have huval : u (a₀ + r * j) =
      (logDerivCoeffNat (k := k) (F := F) (a₀ + r * j) : ℝ) / Qr ^ (a₀ + r * j) := by
    dsimp [u]
    rw [ite_eq_right hnpos]
  rw [huval] at hjhalf
  have hQpowpos : 0 < Qr ^ (a₀ + r * j) := pow_pos hQr0 _
  calc
    (3 / 4 : ℝ) * (Nat.card k : ℝ) ^ (a₀ + r * j) =
        Qr ^ (a₀ + r * j) * (3 / 4 : ℝ) := by dsimp [Qr]; ring
    _ ≤ Qr ^ (a₀ + r * j) *
          ((logDerivCoeffNat (k := k) (F := F) (a₀ + r * j) : ℝ) / Qr ^ (a₀ + r * j)) :=
        mul_le_mul_of_nonneg_left hjhalf (le_of_lt hQpowpos)
    _ = (logDerivCoeffNat (k := k) (F := F) (a₀ + r * j) : ℝ) := by
        field_simp [hQpowpos.ne']


theorem exists_cofinal_rationalPlaces_ge_three_quarters_shift_unconditional
    {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Finite k] (hdeg : degreeIndex hF = 1)
    (P : Polynomial ℚ)
    (hP : curveZetaSeries k F *
      (zetaDenominator (Nat.card k : ℚ) (degreeIndex hF) : PowerSeries ℚ) =
        (P : PowerSeries ℚ))
    (a₀ : ℕ) (ha₀ : 0 < a₀) (r : ℕ) (hr : 0 < r) (j₀ : ℕ) :
    ∃ j ≥ j₀, ∀ (k' F' : Type*) [Field k'] [Finite k'] [Algebra k k']
      [Field F'] [Algebra k' F'] [Algebra F F'] [Algebra k F']
      [IsScalarTower k k' F'] [IsScalarTower k F F'] [Normal k k']
      (_hcomp : TauCeti.constantCompositum F k' F' = ⊤),
      Module.finrank k k' = a₀ + r * j →
      (3 / 4 : ℝ) * (Nat.card k : ℝ) ^ (a₀ + r * j) ≤
        (Nat.card {P' : TauCeti.Place k' F' // P'.degree = 1} : ℝ) := by
  obtain ⟨j, hj, hbound⟩ :=
    exists_cofinal_logDerivCoeff_ge_three_quarters_shift_unconditional hF hex hdeg P hP
      a₀ ha₀ r hr j₀
  refine ⟨j, hj, ?_⟩
  intro k' F' _ _ _ _ _ _ _ _ _ _ hcomp hfin
  have hcard := ncard_rationalPlaces_eq_logDerivCoeffNat hF hex hcomp (a₀ + r * j) hfin
  rw [hcard]
  exact hbound


end CarlitzAxSchanuel.Chebotarev

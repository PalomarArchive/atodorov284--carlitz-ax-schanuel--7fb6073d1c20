module

public import CarlitzAxSchanuel.MixedRank.Operator

@[expose] public section

set_option warningAsError false

/-!
# Tail power lemma and field data for the block graph

: the tail of `expXRank` beyond `τ`-degree `b` is a `p^b`-th power in a complete
power series ring over a perfect field of characteristic `p`, generalizing
`CarlitzAxSchanuel.Bridge.expX_sub_trunc_eq_pow` to mixed ranks and coefficient
hyperderivatives.
-/

namespace CarlitzAxSchanuel

open Polynomial
open scoped PowerSeries

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- Coefficient of a `p^b`-th power at an exponent not divisible by `p^b` in some coordinate
vanishes. -/
private lemma coeff_pow_pow_eq_zero_of_not_dvd {C : Type*} [Field C] (p : ℕ) [Fact p.Prime]
    [CharP C p] [PerfectRing C p] {n b : ℕ} {g : MvPowerSeries (Fin n) C}
    {M : Fin n →₀ ℕ} {j : Fin n} (h : ¬ p ^ b ∣ M j) :
    MvPowerSeries.coeff M (g ^ (p ^ b)) = 0 := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  rw [← MvPowerSeries.map_iterateFrobenius_expand p hp g b, MvPowerSeries.coeff_map,
    MvPowerSeries.coeff_expand_of_not_dvd (p ^ b) (pow_ne_zero b hp) g h, map_zero]

/-- Coefficient of a `p^b`-th power at an exponent `(p^b) • q` is the `p^b`-th power of the
coefficient at `q`. -/
private lemma coeff_pow_pow_eq_of_smul {C : Type*} [Field C] (p : ℕ) [Fact p.Prime]
    [CharP C p] [PerfectRing C p] {n b : ℕ} {g : MvPowerSeries (Fin n) C}
    {q M : Fin n →₀ ℕ} (hM : (p ^ b) • q = M) :
    MvPowerSeries.coeff M (g ^ (p ^ b)) = (MvPowerSeries.coeff q g) ^ (p ^ b) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  rw [← hM, ← MvPowerSeries.map_iterateFrobenius_expand p hp g b, MvPowerSeries.coeff_map,
    MvPowerSeries.coeff_expand_smul]
  simp [iterateFrobenius_def]

/-- Coefficient of a constant times a power of one variable. -/
private lemma coeff_const_mul_X_pow {C : Type*} [Field C] {n : ℕ} (c : C) (i : Fin n) (r : ℕ)
    (M : Fin n →₀ ℕ) :
    MvPowerSeries.coeff M
      (algebraMap C (MvPowerSeries (Fin n) C) c * MvPowerSeries.X i ^ r) =
      if M = Finsupp.single i r then c else 0 := by
  rw [MvPowerSeries.algebraMap_apply]
  simp only [Algebra.algebraMap_self_apply]
  rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X_pow]
  by_cases h : M = Finsupp.single i r <;> simp [h]

/-- **Tail power lemma.** The tail of `expXRank v r j` beyond `τ`-degree `b`, i.e. minus
its truncation to exponents `p^t` with `t < b`, is a `p^b`-th power of a multivariate power
series over a perfect field `C` of characteristic `p` containing `k`. -/
theorem expXRank_sub_trunc_eq_pow {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (p : ℕ) [Fact p.Prime] [CharP Fq p] [CharP C p] [PerfectRing C p]
    {N : ℕ} (v : Fin N) (r j b : ℕ) :
    ∃ g : MvPowerSeries (Fin N) C,
      expXRank (Fq := Fq) C v r j -
        ∑ t ∈ Finset.range b,
          algebraMap C (MvPowerSeries (Fin N) C)
              (algebraMap (RatFunc Fq) C (expRankCoeff (Fq := Fq) r j (p ^ t))) *
            MvPowerSeries.X v ^ (p ^ t) =
        g ^ (p ^ b) := by
  classical
  obtain ⟨f, hf_prime, hcard⟩ := FiniteField.card Fq p
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  let T : MvPowerSeries (Fin N) C :=
    ∑ t ∈ Finset.range b,
      algebraMap C (MvPowerSeries (Fin N) C)
        (algebraMap (RatFunc Fq) C (expRankCoeff (Fq := Fq) r j (p ^ t))) *
        MvPowerSeries.X v ^ (p ^ t)
  let h : MvPowerSeries (Fin N) C := expXRank (Fq := Fq) C v r j - T
  let rootb : C → C := fun c => (iterateFrobeniusEquiv C p b).symm c
  have hrootb : ∀ c : C, (rootb c) ^ (p ^ b) = c := by
    intro c
    have hh := (iterateFrobeniusEquiv C p b).apply_symm_apply c
    have hh' : (iterateFrobeniusEquiv C p b) (rootb c) = c := hh
    rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def] at hh'
    exact hh'
  let g : MvPowerSeries (Fin N) C := fun m => rootb (h ((p ^ b) • m))
  refine ⟨g, ?_⟩
  change h = g ^ (p ^ b)
  ext M
  change h M = MvPowerSeries.coeff M (g ^ (p ^ b))
  by_cases hdiv : ∀ j : Fin N, p ^ b ∣ M j
  · let qM : Fin N →₀ ℕ := M.mapRange (· / p ^ b) (Nat.zero_div (p ^ b))
    have hM : (p ^ b) • qM = M := by
      ext j
      rw [Finsupp.nsmul_apply, Finsupp.mapRange_apply]
      exact Nat.mul_div_cancel' (hdiv j)
    rw [coeff_pow_pow_eq_of_smul p hM]
    have hcoeff : MvPowerSeries.coeff qM g = rootb (h M) := by
      change rootb (h ((p ^ b) • qM)) = rootb (h M)
      rw [hM]
    rw [hcoeff, hrootb]
  · obtain ⟨j₀, hj₀⟩ := not_forall.mp hdiv
    rw [coeff_pow_pow_eq_zero_of_not_dvd p (b := b) (g := g) hj₀]
    have hzero : h M = 0 := by
      by_cases htr : ∃ t ∈ Finset.range b, M = Finsupp.single v (p ^ t)
      · obtain ⟨t, ht, hMt⟩ := htr
        have hTcoeff : MvPowerSeries.coeff M T =
            algebraMap (RatFunc Fq) C (expRankCoeff (Fq := Fq) r j (p ^ t)) := by
          change MvPowerSeries.coeff M
            (∑ t' ∈ Finset.range b,
              algebraMap C (MvPowerSeries (Fin N) C)
                (algebraMap (RatFunc Fq) C (expRankCoeff (Fq := Fq) r j (p ^ t'))) *
                MvPowerSeries.X v ^ (p ^ t')) = _
          rw [map_sum]
          rw [Finset.sum_eq_single t]
          · rw [coeff_const_mul_X_pow]
            simp [hMt]
          · intro t' _ hne
            rw [coeff_const_mul_X_pow]
            have hne' : M ≠ Finsupp.single v (p ^ t') := by
              intro hEq
              have hpow : p ^ t = p ^ t' := by
                have := congrArg (fun s : Fin N →₀ ℕ => s v) (hMt.symm.trans hEq)
                simpa using this
              exact hne (Nat.pow_right_injective hp1 hpow).symm
            simp [hne']
          · intro hnot
            exact absurd ht hnot
        have hexpX : expXRank (Fq := Fq) C v r j M =
            algebraMap (RatFunc Fq) C (expRankCoeff (Fq := Fq) r j (p ^ t)) := by
          have hMv : M v = p ^ t := by
            rw [hMt]
            simp
          have hsingle : M = Finsupp.single v (M v) := by
            rw [hMv]
            exact hMt
          change (if M = Finsupp.single v (M v) then
            algebraMap (RatFunc Fq) C (expRankCoeff (Fq := Fq) r j (M v)) else 0) = _
          rw [if_pos hsingle, hMv]
        change expXRank (Fq := Fq) C v r j M - MvPowerSeries.coeff M T = 0
        rw [hexpX, hTcoeff, sub_self]
      · have hTzero : MvPowerSeries.coeff M T = 0 := by
          change MvPowerSeries.coeff M
            (∑ t' ∈ Finset.range b,
              algebraMap C (MvPowerSeries (Fin N) C)
                (algebraMap (RatFunc Fq) C (expRankCoeff (Fq := Fq) r j (p ^ t'))) *
                MvPowerSeries.X v ^ (p ^ t')) = 0
          rw [map_sum]
          apply Finset.sum_eq_zero
          intro t' ht'
          rw [coeff_const_mul_X_pow]
          have hne : M ≠ Finsupp.single v (p ^ t') := fun hEq => htr ⟨t', ht', hEq⟩
          simp [hne]
        have hexp0 : expXRank (Fq := Fq) C v r j M = 0 := by
          change (if M = Finsupp.single v (M v) then
            algebraMap (RatFunc Fq) C (expRankCoeff (Fq := Fq) r j (M v)) else 0) = 0
          split_ifs with hsingle
          · have hnotpow : ¬ ∃ a : ℕ, M v = qRank (Fq := Fq) r ^ a := by
              rintro ⟨a, ha⟩
              have hq : qRank (Fq := Fq) r ^ a = p ^ (((f : ℕ) * r) * a) := by
                calc qRank (Fq := Fq) r ^ a = (Fintype.card Fq ^ r) ^ a := rfl
                  _ = ((p ^ (f : ℕ)) ^ r) ^ a := by rw [hcard]
                  _ = (p ^ ((f : ℕ) * r)) ^ a := by
                    congr 1
                    exact (pow_mul p (f : ℕ) r).symm
                  _ = p ^ (((f : ℕ) * r) * a) :=
                    (pow_mul p ((f : ℕ) * r) a).symm
              have hMv : M v = p ^ (((f : ℕ) * r) * a) := by
                rw [ha, hq]
              have hMeq : M = Finsupp.single v (p ^ (((f : ℕ) * r) * a)) := by
                rw [← hMv]
                exact hsingle
              by_cases hlt : ((f : ℕ) * r) * a < b
              · exact htr ⟨((f : ℕ) * r) * a, Finset.mem_range.mpr hlt, hMeq⟩
              · apply hdiv
                intro j'
                by_cases hjv : j' = v
                · subst hjv
                  rw [hMeq]
                  simp only [Finsupp.single_eq_same]
                  exact pow_dvd_pow p (Nat.le_of_not_gt hlt)
                · rw [hMeq]
                  simp [Finsupp.single_apply, hjv]
            have hzeroCoeff : expRankCoeff (Fq := Fq) r j (M v) = 0 := by
              unfold expRankCoeff
              rw [dif_neg hnotpow]
            simp [hzeroCoeff]
          · simp
        change expXRank (Fq := Fq) C v r j M - MvPowerSeries.coeff M T = 0
        rw [hexp0, hTzero, sub_self]
    exact hzero

/-- **Mapped form.** In particular, after passing to `S = C⟦X⟧/𝔭` or its fraction field
via any ring hom `φ`, the tail of `expXRank` is still a `p^b`-th power. -/
theorem expXRank_sub_trunc_eq_pow_map {C R : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (p : ℕ) [Fact p.Prime] [CharP Fq p] [CharP C p] [PerfectRing C p]
    {N : ℕ} (v : Fin N) (r j b : ℕ) [CommRing R]
    (φ : MvPowerSeries (Fin N) C →+* R) :
    ∃ z : R,
      φ (expXRank (Fq := Fq) C v r j) -
        ∑ t ∈ Finset.range b,
          φ (algebraMap C (MvPowerSeries (Fin N) C)
              (algebraMap (RatFunc Fq) C (expRankCoeff (Fq := Fq) r j (p ^ t))) *
            MvPowerSeries.X v ^ (p ^ t)) =
        z ^ (p ^ b) := by
  obtain ⟨g, hg⟩ := expXRank_sub_trunc_eq_pow (Fq := Fq) (C := C) p v r j b
  refine ⟨φ g, ?_⟩
  rw [← map_pow, ← hg, map_sub, map_sum]

end CarlitzAxSchanuel

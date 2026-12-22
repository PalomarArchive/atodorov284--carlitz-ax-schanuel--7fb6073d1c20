module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.LocalJetInterface
public import CarlitzAxSchanuel.MixedRank.Arithmetic.LeadingCollision
public import Mathlib.RingTheory.HahnSeries.PowerSeries

@[expose] public section

set_option warningAsError false

set_option maxHeartbeats 1200000

/-!
# Full local-jet coefficients and negative-pole expansion

Using the local-expansion interface `LocalExpansion` from `LocalJetInterface.lean`,
we define the full collision coefficients `fullJetCoeff` (the `J_{r,i,ρ}`
for all pole orders `ρ > 0`) and prove the exact negative-pole expansion identity modulo `P`:

* `loc_dRankHasse_neg_coeff`: for `r ∣ N`, `N > 0`, and `n < 0`, the `s^n`-coefficient of
  `L.loc (dRankHasse r N b)` is `(-1)^{b+1} * (U_{r,N}(λ))⁻¹` when `n = -(b + 1)` and `0`
  otherwise.
* `loc_hasseTerm_neg_coeff`: single-`b` negative-pole coefficient of `hasseTerm`.
* `loc_hasseTerm_sum_neg_coeff`: summed over `b ≤ bmax r`, the `s^{-ρ}`-coefficient of
  `L.loc (∑ b ≤ bmax r, hasseTerm p m N r i b a c)` equals
  `(U_{r,N}(λ))^{-p^m} * (L.loc (fullJetCoeff ... r i ρ)).coeff 0` for every `ρ > 0`.
-/

namespace CarlitzAxSchanuel

open Polynomial CarlitzAxSchanuel.Arithmetic

variable {Fq : Type*} [Field Fq] [Fintype Fq]

section CharPFrobenius

/-- In any ring of prime characteristic `p`, `(-1) ^ (p ^ m) = -1`. -/
lemma neg_one_pow_prime_pow {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (m : ℕ) : (-1 : R) ^ (p ^ m) = -1 := by
  have hp : p.Prime := Fact.out
  rcases hp.eq_two_or_odd with rfl | hodd
  · have hneg : (-1 : R) = 1 := CharTwo.neg_eq 1
    rw [hneg, one_pow]
  · have hpm_odd : Odd (p ^ m) := Odd.pow (Nat.odd_iff.mpr hodd)
    exact hpm_odd.neg_one_pow

/-- `CharP κ p` implies `ExpChar κ p`, hence `ExpChar (HahnSeries ℤ κ) p` and
`ExpChar (PowerSeries κ) p`. -/
lemma add_pow_prime_pow {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (f : ℕ) (x y : R) : (x + y) ^ (p ^ f) = x ^ (p ^ f) + y ^ (p ^ f) := by
  induction f with
  | zero => simp
  | succ f ih =>
    rw [pow_succ, pow_mul, ih, add_pow_char, ← pow_mul, ← pow_mul]

/-- `CharP (HahnSeries ℤ κ) p` from `CharP κ p`. -/
lemma charP_hahnSeries {κ : Type*} [Field κ] (p : ℕ) [CharP κ p] :
    CharP (HahnSeries ℤ κ) p :=
  charP_of_injective_ringHom (HahnSeries.C (Γ := ℤ) (R := κ)).injective p

/-- `CharP (PowerSeries κ) p` from `CharP κ p`. -/
lemma charP_powerSeries {κ : Type*} [Field κ] (p : ℕ) [CharP κ p] :
    CharP (PowerSeries κ) p :=
  charP_of_injective_ringHom (PowerSeries.C (R := κ)).injective p

/-- `CharP Fq p` from `CharP K p` and `Algebra (RatFunc Fq) K`. -/
lemma charP_fq_of_K {K : Type*} [Field K] [Algebra (RatFunc Fq) K] (p : ℕ) [CharP K p] :
    CharP Fq p := by
  let f : Fq →+* K := (algebraMap (RatFunc Fq) K).comp (algebraMap Fq (RatFunc Fq))
  constructor; intro n
  rw [← CharP.cast_eq_zero_iff K p n]
  have hcast : f (n : Fq) = (n : K) := map_natCast f n
  rw [← hcast]
  exact (map_eq_zero_iff f f.injective).symm

end CharPFrobenius

section HahnIntegral

variable {κ : Type*} [Field κ]

/-- A Hahn series is integral if all strictly negative coefficients vanish. -/
def IsHahnIntegral (x : HahnSeries ℤ κ) : Prop :=
  ∀ n : ℤ, n < 0 → x.coeff n = 0

lemma ofPowerSeries_coeff_of_neg (f : PowerSeries κ) {n : ℤ} (hn : n < 0) :
    (HahnSeries.ofPowerSeries ℤ κ f).coeff n = 0 := by
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨k, hk⟩
  have h1 : (k : ℤ) = n := hk
  omega

lemma isHahnIntegral_zero : IsHahnIntegral (0 : HahnSeries ℤ κ) := fun _ _ => rfl

lemma isHahnIntegral_one : IsHahnIntegral (1 : HahnSeries ℤ κ) := by
  intro n hn
  have hne : n ≠ 0 := ne_of_lt hn
  simp [HahnSeries.coeff_one, hne]

lemma isHahnIntegral_single {n : ℤ} (hn : 0 ≤ n) (c : κ) :
    IsHahnIntegral (HahnSeries.single n c) := by
  intro k hk
  have hne : k ≠ n := by omega
  simp [HahnSeries.coeff_single_of_ne hne]

lemma isHahnIntegral_add {x y : HahnSeries ℤ κ} (hx : IsHahnIntegral x)
    (hy : IsHahnIntegral y) : IsHahnIntegral (x + y) := by
  intro n hn
  rw [HahnSeries.coeff_add, hx n hn, hy n hn, add_zero]

lemma isHahnIntegral_neg {x : HahnSeries ℤ κ} (hx : IsHahnIntegral x) :
    IsHahnIntegral (-x) := by
  intro n hn
  rw [HahnSeries.coeff_neg, hx n hn, neg_zero]

lemma isHahnIntegral_sub {x y : HahnSeries ℤ κ} (hx : IsHahnIntegral x)
    (hy : IsHahnIntegral y) : IsHahnIntegral (x - y) := by
  rw [sub_eq_add_neg]
  exact isHahnIntegral_add hx (isHahnIntegral_neg hy)

/-- Convert an integral Hahn series to a `PowerSeries κ`. -/
def toPowerSeries (x : HahnSeries ℤ κ) : PowerSeries κ :=
  PowerSeries.mk fun n => x.coeff (n : ℤ)

/-- `HahnSeries.ofPowerSeries ℤ κ (toPowerSeries x) = x` when `x` is integral. -/
lemma ofPowerSeries_toPowerSeries {x : HahnSeries ℤ κ} (hx : IsHahnIntegral x) :
    HahnSeries.ofPowerSeries ℤ κ (toPowerSeries x) = x := by
  ext n
  by_cases hn : n < 0
  · rw [hx n hn, ofPowerSeries_coeff_of_neg _ hn]
  · have hnn : 0 ≤ n := not_lt.mp hn
    have hnat : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hnn
    rw [← hnat, HahnSeries.ofPowerSeries_apply_coeff]
    simp [toPowerSeries]

lemma isHahnIntegral_ofPowerSeries (f : PowerSeries κ) :
    IsHahnIntegral (HahnSeries.ofPowerSeries ℤ κ f) :=
  fun _ hn => ofPowerSeries_coeff_of_neg f hn

lemma isHahnIntegral_mul {x y : HahnSeries ℤ κ} (hx : IsHahnIntegral x)
    (hy : IsHahnIntegral y) : IsHahnIntegral (x * y) := by
  rw [← ofPowerSeries_toPowerSeries hx, ← ofPowerSeries_toPowerSeries hy, ← map_mul]
  exact isHahnIntegral_ofPowerSeries _

lemma isHahnIntegral_pow {x : HahnSeries ℤ κ} (hx : IsHahnIntegral x) (k : ℕ) :
    IsHahnIntegral (x ^ k) := by
  induction k with
  | zero => simpa using isHahnIntegral_one
  | succ k ih => rw [pow_succ]; exact isHahnIntegral_mul ih hx

lemma isHahnIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → HahnSeries ℤ κ)
    (hf : ∀ i ∈ s, IsHahnIntegral (f i)) : IsHahnIntegral (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHahnIntegral_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isHahnIntegral_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Product of `single k c` and a Hahn series shifts coefficients. -/
lemma hahn_coeff_single_mul (k : ℤ) (c : κ) (x : HahnSeries ℤ κ) (n : ℤ) :
    (HahnSeries.single k c * x).coeff n = c * x.coeff (n - k) :=
  HahnSeries.coeff_single_mul

/-- Constant coefficient of a product of integral Hahn series. -/
lemma hahn_coeff_zero_mul_of_integral {x y : HahnSeries ℤ κ}
    (hx : IsHahnIntegral x) (hy : IsHahnIntegral y) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  conv_lhs => rw [← ofPowerSeries_toPowerSeries hx, ← ofPowerSeries_toPowerSeries hy, ← map_mul]
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, HahnSeries.ofPowerSeries_apply_coeff]
  simp [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, toPowerSeries]

/-- Nonnegative coefficient `m` of a product of integral Hahn series. -/
lemma hahn_coeff_nat_mul_of_integral {x y : HahnSeries ℤ κ}
    (hx : IsHahnIntegral x) (hy : IsHahnIntegral y) (m : ℕ) :
    (x * y).coeff (m : ℤ) =
      ∑ k ∈ Finset.range (m + 1), x.coeff (k : ℤ) * y.coeff ((m - k : ℕ) : ℤ) := by
  rw [← ofPowerSeries_toPowerSeries hx, ← ofPowerSeries_toPowerSeries hy, ← map_mul]
  rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (toPowerSeries x) * PowerSeries.coeff j (toPowerSeries y)) m]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [toPowerSeries]

/-- If `x` has `x.coeff m = 0` for all `m < d` (`d ≥ 0`), then `x ^ t` has `(x ^ t).coeff m = 0`
for all `m < t * d`. -/
lemma hahn_coeff_pow_eq_zero_of_lt {x : HahnSeries ℤ κ} {d : ℕ}
    (hx : ∀ m : ℤ, m < (d : ℤ) → x.coeff m = 0) (t : ℕ) :
    ∀ m : ℤ, m < ((t * d : ℕ) : ℤ) → (x ^ t).coeff m = 0 := by
  have hx_int : IsHahnIntegral x := fun m hm => hx m (by omega)
  let f : PowerSeries κ := toPowerSeries x
  have hf_eq : HahnSeries.ofPowerSeries ℤ κ f = x := ofPowerSeries_toPowerSeries hx_int
  have hpow_eq : x ^ t = HahnSeries.ofPowerSeries ℤ κ (f ^ t) := by
    rw [← hf_eq, map_pow]
  intro m hm
  rw [hpow_eq]
  by_cases hneg : m < 0
  · exact ofPowerSeries_coeff_of_neg _ hneg
  · have hnat : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (not_lt.mp hneg)
    rw [← hnat, HahnSeries.ofPowerSeries_apply_coeff]
    have hlt : m.toNat < t * d := by omega
    -- Prove on `PowerSeries κ` by induction on `t`.
    have hps : ∀ (s : ℕ) (k : ℕ), k < s * d → PowerSeries.coeff k (f ^ s) = 0 := by
      intro s
      induction s with
      | zero => intro k hk; omega
      | succ s ih =>
        intro k hk
        rw [pow_succ, PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun ab hab => ?_
        have hsum : ab.1 + ab.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        by_cases h1 : ab.1 < s * d
        · rw [ih ab.1 h1, zero_mul]
        · have h2 : ab.2 < d := by
            have : (s + 1) * d = s * d + d := by ring
            omega
          have : PowerSeries.coeff ab.2 f = 0 := by
            simp only [f, toPowerSeries, PowerSeries.coeff_mk]
            exact hx (ab.2 : ℤ) (by exact_mod_cast h2)
          rw [this, mul_zero]
    exact hps t m.toNat hlt

end HahnIntegral

section PowerSeriesShift

variable {κ : Type*} [Field κ]

/-- The `b`-th Hasse derivative of a formal power series over `κ`. -/
noncomputable def hasseDerivPS (b : ℕ) (f : PowerSeries κ) : PowerSeries κ :=
  PowerSeries.mk fun n => (Nat.choose (n + b) b : κ) * f.coeff (n + b)

/-- The formal shift map `f(s) ↦ f(s + Z)` from `κ⟦s⟧` to `κ((s))⟦Z⟧`. -/
noncomputable def shiftPSFun (f : PowerSeries κ) : PowerSeries (HahnSeries ℤ κ) :=
  PowerSeries.mk fun b => HahnSeries.ofPowerSeries ℤ κ (hasseDerivPS b f)

lemma coeff_shiftPSFun (b : ℕ) (f : PowerSeries κ) :
    PowerSeries.coeff b (shiftPSFun f) = HahnSeries.ofPowerSeries ℤ κ (hasseDerivPS b f) := by
  simp [shiftPSFun]

lemma shiftPSFun_zero : shiftPSFun (0 : PowerSeries κ) = 0 := by
  apply PowerSeries.ext; intro b
  rw [coeff_shiftPSFun]
  have hz : hasseDerivPS b (0 : PowerSeries κ) = 0 := by
    apply PowerSeries.ext; intro n; simp [hasseDerivPS]
  rw [hz, map_zero, map_zero]

lemma shiftPSFun_one : shiftPSFun (1 : PowerSeries κ) = 1 := by
  apply PowerSeries.ext; intro b
  rw [coeff_shiftPSFun]
  by_cases hb : b = 0
  · subst hb
    apply HahnSeries.ext; funext n
    rw [PowerSeries.coeff_one, if_pos rfl, HahnSeries.coeff_one]
    by_cases hn : n < 0
    · rw [ofPowerSeries_coeff_of_neg _ hn, if_neg (ne_of_lt hn)]
    · have hnat : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (not_lt.mp hn)
      rw [← hnat, HahnSeries.ofPowerSeries_apply_coeff]
      simp [hasseDerivPS, PowerSeries.coeff_one]
  · apply HahnSeries.ext; funext n
    rw [PowerSeries.coeff_one, if_neg hb, HahnSeries.coeff_zero]
    by_cases hn : n < 0
    · rw [ofPowerSeries_coeff_of_neg _ hn]
    · have hnat : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (not_lt.mp hn)
      rw [← hnat, HahnSeries.ofPowerSeries_apply_coeff]
      have hne : n.toNat + b ≠ 0 := by omega
      simp [hasseDerivPS, PowerSeries.coeff_one, hne, hb]

lemma shiftPSFun_add (f g : PowerSeries κ) :
    shiftPSFun (f + g) = shiftPSFun f + shiftPSFun g := by
  apply PowerSeries.ext; intro b
  rw [map_add, coeff_shiftPSFun, coeff_shiftPSFun, coeff_shiftPSFun, ← map_add]
  congr 1
  apply PowerSeries.ext; intro n
  simp [hasseDerivPS, mul_add]

lemma hasseDerivPS_trunc (b n : ℕ) (f : PowerSeries κ) (M : ℕ) (hM : n + b < M) :
    (hasseDerivPS b (f.trunc M : PowerSeries κ)).coeff n = (hasseDerivPS b f).coeff n := by
  simp only [hasseDerivPS, PowerSeries.coeff_mk, Polynomial.coeff_coe,
    PowerSeries.coeff_trunc, if_pos hM]

lemma hasseDerivPS_poly (b : ℕ) (P : Polynomial κ) :
    hasseDerivPS b (P : PowerSeries κ) =
      ((Polynomial.hasseDeriv b P : Polynomial κ) : PowerSeries κ) := by
  ext n
  simp [hasseDerivPS, Polynomial.hasseDeriv_coeff, add_comm n b]

lemma hasseDerivPS_mul (b : ℕ) (f g : PowerSeries κ) :
    hasseDerivPS b (f * g) =
      ∑ a ∈ Finset.range (b + 1), hasseDerivPS a f * hasseDerivPS (b - a) g := by
  ext n
  let M : ℕ := n + b + 1
  let P : Polynomial κ := f.trunc M
  let Q : Polynomial κ := g.trunc M
  have hfg_trunc : (P * Q : Polynomial κ).coeff (n + b) = (f * g).coeff (n + b) := by
    rw [Polynomial.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    have hsum : ij.1 + ij.2 = n + b := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    have h1 : ij.1 < M := by omega
    have h2 : ij.2 < M := by omega
    simp [P, Q, PowerSeries.coeff_trunc, h1, h2]
  have hlhs : (hasseDerivPS b (f * g)).coeff n =
      (hasseDerivPS b ((P * Q : Polynomial κ) : PowerSeries κ)).coeff n := by
    simp only [hasseDerivPS, PowerSeries.coeff_mk, ← Polynomial.coe_mul, Polynomial.coeff_coe,
      hfg_trunc]
  have hrhs : (∑ a ∈ Finset.range (b + 1), hasseDerivPS a f * hasseDerivPS (b - a) g).coeff n =
      (∑ a ∈ Finset.range (b + 1),
        hasseDerivPS a (P : PowerSeries κ) * hasseDerivPS (b - a) (Q : PowerSeries κ)).coeff n := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha_le : a ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    have hsum : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    have h1 : ij.1 + a < M := by omega
    have h2 : ij.2 + (b - a) < M := by omega
    rw [hasseDerivPS_trunc a ij.1 f M h1, hasseDerivPS_trunc (b - a) ij.2 g M h2]
  rw [hlhs, hrhs, hasseDerivPS_poly, Polynomial.coeff_coe, Polynomial.hasseDeriv_mul]
  rw [← Polynomial.lcoeff_apply, map_sum, map_sum]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => ((Polynomial.lcoeff κ n)
      (Polynomial.hasseDeriv i P * Polynomial.hasseDeriv j Q))) b]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hasseDerivPS_poly, hasseDerivPS_poly, ← Polynomial.coe_mul, Polynomial.coeff_coe,
      Polynomial.lcoeff_apply]

/-- The formal shift ring homomorphism `f(s) ↦ f(s + Z)` from `κ⟦s⟧` to `κ((s))⟦Z⟧`. -/
noncomputable def shiftPS : PowerSeries κ →+* PowerSeries (HahnSeries ℤ κ) where
  toFun := shiftPSFun
  map_one' := shiftPSFun_one
  map_mul' f g := by
    apply PowerSeries.ext; intro b
    rw [coeff_shiftPSFun, PowerSeries.coeff_mul, hasseDerivPS_mul, map_sum]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (shiftPSFun f) * PowerSeries.coeff j (shiftPSFun g)) b]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, coeff_shiftPSFun, coeff_shiftPSFun]
  map_zero' := shiftPSFun_zero
  map_add' := shiftPSFun_add

lemma shiftPS_C (c : κ) : shiftPS (PowerSeries.C c) = PowerSeries.C (HahnSeries.single 0 c) := by
  apply PowerSeries.ext; intro b
  change PowerSeries.coeff b (shiftPSFun (PowerSeries.C c)) = _
  rw [coeff_shiftPSFun]
  by_cases hb : b = 0
  · subst hb
    apply HahnSeries.ext; funext n
    rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_C]
    by_cases hn : n < 0
    · rw [ofPowerSeries_coeff_of_neg _ hn, HahnSeries.coeff_single_of_ne (ne_of_lt hn)]
    · have hnat : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (not_lt.mp hn)
      rw [← hnat, HahnSeries.ofPowerSeries_apply_coeff]
      by_cases hn0 : n.toNat = 0
      · simp [hasseDerivPS, PowerSeries.coeff_C, hn0]
      · rw [HahnSeries.coeff_single_of_ne (show (n.toNat : ℤ) ≠ 0 by exact_mod_cast hn0)]
        simp [hasseDerivPS, PowerSeries.coeff_C, hn0]
  · apply HahnSeries.ext; funext n
    rw [PowerSeries.coeff_C, if_neg hb, HahnSeries.coeff_zero]
    by_cases hn : n < 0
    · rw [ofPowerSeries_coeff_of_neg _ hn]
    · have hnat : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (not_lt.mp hn)
      rw [← hnat, HahnSeries.ofPowerSeries_apply_coeff]
      have hne : n.toNat + b ≠ 0 := by omega
      simp [hasseDerivPS, PowerSeries.coeff_C, hne, hb]

lemma shiftPS_X : shiftPS (PowerSeries.X : PowerSeries κ) =
    PowerSeries.C (HahnSeries.single (1 : ℤ) 1) + PowerSeries.X := by
  apply PowerSeries.ext; intro b
  change PowerSeries.coeff b (shiftPSFun (PowerSeries.X : PowerSeries κ)) = _
  rw [coeff_shiftPSFun, map_add]
  by_cases hb0 : b = 0
  · subst hb0
    apply HahnSeries.ext; funext n
    simp only [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_X, add_zero]
    by_cases hn : n < 0
    · rw [ofPowerSeries_coeff_of_neg _ hn,
          HahnSeries.coeff_single_of_ne (by omega : n ≠ 1)]
    · have hnat : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (not_lt.mp hn)
      rw [← hnat, HahnSeries.ofPowerSeries_apply_coeff]
      by_cases hn1 : n.toNat = 1
      · simp [hasseDerivPS, PowerSeries.coeff_X, hn1]
      · rw [HahnSeries.coeff_single_of_ne (show (n.toNat : ℤ) ≠ 1 by exact_mod_cast hn1)]
        simp [hasseDerivPS, PowerSeries.coeff_X, hn1]
  · by_cases hb1 : b = 1
    · subst hb1
      apply HahnSeries.ext; funext n
      rw [PowerSeries.coeff_C, if_neg one_ne_zero, zero_add, PowerSeries.coeff_one_X,
          HahnSeries.coeff_one]
      by_cases hn : n < 0
      · rw [ofPowerSeries_coeff_of_neg _ hn, if_neg (ne_of_lt hn)]
      · have hnat : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (not_lt.mp hn)
        rw [← hnat, HahnSeries.ofPowerSeries_apply_coeff]
        by_cases hn0 : n.toNat = 0
        · simp [hasseDerivPS, PowerSeries.coeff_X, hn0]
        · rw [if_neg (show (n.toNat : ℤ) ≠ 0 by exact_mod_cast hn0)]
          simp [hasseDerivPS, PowerSeries.coeff_X, hn0, show n.toNat + 1 ≠ 1 by omega]
    · apply HahnSeries.ext; funext n
      rw [PowerSeries.coeff_C, if_neg hb0, zero_add, PowerSeries.coeff_X, if_neg hb1,
          HahnSeries.coeff_zero]
      by_cases hn : n < 0
      · rw [ofPowerSeries_coeff_of_neg _ hn]
      · have hnat : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (not_lt.mp hn)
        rw [← hnat, HahnSeries.ofPowerSeries_apply_coeff]
        have hne : n.toNat + b ≠ 1 := by omega
        simp [hasseDerivPS, PowerSeries.coeff_X, hne]

/-- The explicit inverse series of `s + Z` in `κ((s))⟦Z⟧`. -/
noncomputable def invSAddZ (κ : Type*) [Field κ] : PowerSeries (HahnSeries ℤ κ) :=
  PowerSeries.mk fun k => HahnSeries.single (-((k + 1 : ℕ) : ℤ)) ((-1 : κ) ^ k)

/-- `(s + Z) * invSAddZ κ = 1` in `κ((s))⟦Z⟧`. -/
lemma mul_invSAddZ :
    (PowerSeries.C (HahnSeries.single (1 : ℤ) (1 : κ)) + PowerSeries.X) * invSAddZ κ = 1 := by
  let S : PowerSeries (HahnSeries ℤ κ) :=
    PowerSeries.C (HahnSeries.single (1 : ℤ) (1 : κ)) + PowerSeries.X
  apply PowerSeries.ext; intro k
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i S * PowerSeries.coeff j (invSAddZ κ)) k]
  have hcoeffS : ∀ j, PowerSeries.coeff j S =
      if j = 0 then HahnSeries.single (1 : ℤ) (1 : κ)
      else if j = 1 then 1
      else 0 := by
    intro j
    simp only [S, map_add]
    by_cases hj0 : j = 0
    · subst hj0; simp [PowerSeries.coeff_C, PowerSeries.coeff_X]
    · by_cases hj1 : j = 1
      · subst hj1; simp [PowerSeries.coeff_C, PowerSeries.coeff_X]
      · simp [PowerSeries.coeff_C, PowerSeries.coeff_X, hj0, hj1]
  by_cases hk0 : k = 0
  · subst hk0
    simp [hcoeffS, invSAddZ, PowerSeries.coeff_one, HahnSeries.single_mul_single]
  · have h0mem : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    have h1mem : 1 ∈ (Finset.range (k + 1)).erase 0 := by
      rw [Finset.mem_erase, Finset.mem_range]; omega
    rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h1mem]
    have hrest : ∑ x ∈ ((Finset.range (k + 1)).erase 0).erase 1,
        PowerSeries.coeff x S * PowerSeries.coeff (k - x) (invSAddZ κ) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have h1 : x ≠ 1 := (Finset.mem_erase.mp hx).1
      have h0 : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      rw [hcoeffS x, if_neg h0, if_neg h1, zero_mul]
    rw [hrest, add_zero, hcoeffS 0, hcoeffS 1]
    simp only [if_true, one_ne_zero, if_false, invSAddZ, PowerSeries.coeff_mk,
      one_mul, PowerSeries.coeff_one, if_neg hk0, Nat.sub_zero]
    rw [HahnSeries.single_mul_single, one_mul]
    have hexp : (1 : ℤ) + -((k + 1 : ℕ) : ℤ) = -((k - 1 + 1 : ℕ) : ℤ) := by omega
    rw [hexp, ← HahnSeries.single_add]
    have hsign : (-1 : κ) ^ k + (-1 : κ) ^ (k - 1) = 0 := by
      have hk : k = (k - 1) + 1 := by omega
      rw [hk, pow_succ, Nat.add_sub_cancel]
      ring
    rw [hsign]
    simp

/-- The `Z^b`-coefficient of `invSAddZ κ` is `(-1)^b * s^{-(b+1)}`. -/
lemma coeff_invSAddZ (b : ℕ) :
    PowerSeries.coeff b (invSAddZ κ) =
      HahnSeries.single (-((b + 1 : ℕ) : ℤ)) ((-1 : κ) ^ b) := by
  simp [invSAddZ]

end PowerSeriesShift

section FullLocalJets

/-- The full local-jet collision coefficient `J_{r,i,ρ}` for arbitrary
pole order `ρ > 0`, using the algebraic Taylor jets `J` (precision `B ≥ p^m * (bmax r + 1)`).
When `ρ > p^m * (bmax r + 1)`, the sum is empty and equals `0`. -/
noncomputable def fullJetCoeff {K : Type*} [Field K] [Algebra (RatFunc Fq) K]
    (B : ℕ) (J : ThetaShiftJets (Fq := Fq) K B)
    (p m : ℕ) {n : ℕ → ℕ} (bmax : ℕ → ℕ)
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) (r i ρ : ℕ) : K :=
  ∑ b ∈ Finset.range (bmax r + 1),
    if ρ ≤ p ^ m * (b + 1) then
      (-1) ^ (b + 1) *
        ∑ ν : Fin (n r),
          J.jet (a r i b ν) (p ^ m * (b + 1) - ρ) * σ (c r i b ν)
    else 0

variable {K : Type*} [Field K] [Algebra (RatFunc Fq) K]
  [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]

/-- The induced ring homomorphism `Fq →+* L.κ` sending `c` to the residue of `RatFunc.C c`. -/
noncomputable def locFqHom
    {p : ℕ} [Fact p.Prime] [CharP K p]
    {P : Ideal (integralClosure Fq[X] K)} [P.IsPrime]
    {B : ℕ} {J : ThetaShiftJets (Fq := Fq) K B}
    (L : LocalExpansion (Fq := Fq) p P B J) : Fq →+* L.κ where
  toFun c := (L.loc (algebraMap (RatFunc Fq) K (RatFunc.C c))).coeff 0
  map_one' := by simp [map_one, HahnSeries.coeff_one]
  map_mul' a b := by
    rw [map_mul, map_mul, map_mul]
    have ha : IsHahnIntegral (L.loc (algebraMap (RatFunc Fq) K (RatFunc.C a))) := by
      intro n hn
      refine (L.loc_integralAt_iff _).mp ?_ n hn
      have : algebraMap (RatFunc Fq) K (RatFunc.C a) =
          ((algebraMap Fq[X] (integralClosure Fq[X] K) (Polynomial.C a) :
            integralClosure Fq[X] K) : K) := by
        show _ = algebraMap Fq[X] K (Polynomial.C a)
        rw [IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K, RatFunc.algebraMap_C]
      rw [this]; exact integralAt_of_mem _
    have hb : IsHahnIntegral (L.loc (algebraMap (RatFunc Fq) K (RatFunc.C b))) := by
      intro n hn
      refine (L.loc_integralAt_iff _).mp ?_ n hn
      have : algebraMap (RatFunc Fq) K (RatFunc.C b) =
          ((algebraMap Fq[X] (integralClosure Fq[X] K) (Polynomial.C b) :
            integralClosure Fq[X] K) : K) := by
        show _ = algebraMap Fq[X] K (Polynomial.C b)
        rw [IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K, RatFunc.algebraMap_C]
      rw [this]; exact integralAt_of_mem _
    exact hahn_coeff_zero_mul_of_integral ha hb
  map_zero' := by simp [map_zero]
  map_add' a b := by simp [map_add]

/-- Compatibility of `L.loc` with the polynomial-level shift: for every `Q: Fq[X]`,
`L.loc (algebraMap Fq[X] K Q)` is the image of `Q` under `θ ↦ λ + s`. -/
lemma loc_algebraMap_poly
    {p : ℕ} [Fact p.Prime] [CharP K p]
    {P : Ideal (integralClosure Fq[X] K)} [P.IsPrime]
    {B : ℕ} {J : ThetaShiftJets (Fq := Fq) K B}
    (L : LocalExpansion (Fq := Fq) p P B J) (Q : Fq[X]) :
    L.loc (algebraMap Fq[X] K Q) =
      HahnSeries.ofPowerSeries ℤ L.κ
        (Q.eval₂ (PowerSeries.C.comp (locFqHom L))
          (PowerSeries.C L.thetaResidue + PowerSeries.X)) := by
  haveI : CharP Fq p := charP_fq_of_K (Fq := Fq) (K := K) p
  let rhs : Fq[X] →+* HahnSeries ℤ L.κ :=
    (HahnSeries.ofPowerSeries ℤ L.κ).comp
      (Polynomial.eval₂RingHom (PowerSeries.C.comp (locFqHom L))
        (PowerSeries.C L.thetaResidue + PowerSeries.X))
  let lhs : Fq[X] →+* HahnSeries ℤ L.κ := L.loc.comp (algebraMap Fq[X] K)
  have heq : lhs = rhs := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [lhs, rhs, RingHom.comp_apply]
      change L.loc (algebraMap Fq[X] K (Polynomial.C a)) =
        HahnSeries.ofPowerSeries ℤ L.κ (Polynomial.eval₂ (PowerSeries.C.comp (locFqHom L))
          (PowerSeries.C L.thetaResidue + PowerSeries.X) (Polynomial.C a))
      rw [Polynomial.eval₂_C]
      change L.loc (algebraMap Fq[X] K (Polynomial.C a)) =
        HahnSeries.ofPowerSeries ℤ L.κ (PowerSeries.C (locFqHom L a))
      have hC : algebraMap Fq[X] K (Polynomial.C a) =
          algebraMap (RatFunc Fq) K (RatFunc.C a) := by
        rw [IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K, RatFunc.algebraMap_C]
      rw [hC]
      apply HahnSeries.ext; funext n
      have hI : IsHahnIntegral (L.loc (algebraMap (RatFunc Fq) K (RatFunc.C a))) := by
        intro k hk
        refine (L.loc_integralAt_iff _).mp ?_ k hk
        rw [← hC]
        exact integralAt_of_mem (algebraMap Fq[X] (integralClosure Fq[X] K) (Polynomial.C a))
      by_cases hn : n < 0
      · rw [hI n hn, ofPowerSeries_coeff_of_neg _ hn]
      · have hnat : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (not_lt.mp hn)
        rw [← hnat, HahnSeries.ofPowerSeries_apply_coeff]
        by_cases hn0 : n.toNat = 0
        · simp [hn0, locFqHom, PowerSeries.coeff_C]
        · have hne0 : (n.toNat : ℤ) ≠ 0 := by exact_mod_cast hn0
          rw [PowerSeries.coeff_C, if_neg hn0]
          change (L.loc (algebraMap (RatFunc Fq) K (RatFunc.C a))).coeff (n.toNat : ℤ) = 0
          have hpos : 0 < n.toNat := Nat.pos_of_ne_zero hn0
          have hgt : L.loc (algebraMap (RatFunc Fq) K (RatFunc.C a)) ^ (Fintype.card Fq) =
              L.loc (algebraMap (RatFunc Fq) K (RatFunc.C a)) := by
            rw [← map_pow, ← map_pow, ← map_pow, FiniteField.pow_card]
          by_contra hne
          classical
          let hEx : ∃ k0 : ℕ, 0 < k0 ∧
              (L.loc (algebraMap (RatFunc Fq) K (RatFunc.C a))).coeff (k0 : ℤ) ≠ 0 :=
            ⟨n.toNat, hpos, hne⟩
          let k0 : ℕ := Nat.find hEx
          have hk0_pos : 0 < k0 := (Nat.find_spec hEx).1
          have hk0_ne : (L.loc (algebraMap (RatFunc Fq) K (RatFunc.C a))).coeff (k0 : ℤ) ≠ 0 :=
            (Nat.find_spec hEx).2
          have hmin : ∀ j : ℕ, 0 < j → j < k0 →
              (L.loc (algebraMap (RatFunc Fq) K (RatFunc.C a))).coeff (j : ℤ) = 0 := by
            intro j hj hlt
            by_contra hjn
            exact Nat.find_min hEx hlt ⟨hj, hjn⟩
          let x := L.loc (algebraMap (RatFunc Fq) K (RatFunc.C a))
          let y : HahnSeries ℤ L.κ := x - HahnSeries.single 0 (x.coeff 0)
          have hy_eq : x = HahnSeries.single 0 (x.coeff 0) + y := by ring
          have hcard_gt : 1 < Fintype.card Fq := Fintype.one_lt_card
          haveI : CharP (HahnSeries ℤ L.κ) p := charP_hahnSeries p
          have hy_pow : y ^ Fintype.card Fq = y := by
            obtain ⟨f, hcard⟩ := FiniteField.card Fq p
            have hadd : (HahnSeries.single 0 (x.coeff 0) + y) ^ Fintype.card Fq =
                (HahnSeries.single 0 (x.coeff 0)) ^ Fintype.card Fq + y ^ Fintype.card Fq := by
              rw [hcard.2]
              exact add_pow_prime_pow p (f : ℕ) _ _
            rw [show L.loc (algebraMap (RatFunc Fq) K (RatFunc.C a)) = x from rfl, hy_eq] at hgt
            rw [hadd] at hgt
            have hc_pow : (HahnSeries.single (0 : ℤ) (x.coeff 0)) ^ Fintype.card Fq =
                HahnSeries.single (0 : ℤ) (x.coeff 0) := by
              rw [HahnSeries.single_pow, smul_zero]
              congr 1
              change (locFqHom L a) ^ Fintype.card Fq = locFqHom L a
              rw [← map_pow, FiniteField.pow_card]
            rw [hc_pow] at hgt
            exact add_left_cancel hgt
          have hy_lt : ∀ m : ℤ, m < (k0 : ℤ) → y.coeff m = 0 := by
            intro m hm
            simp only [y, HahnSeries.coeff_sub]
            by_cases hm0 : m < 0
            · rw [hI m hm0, HahnSeries.coeff_single_of_ne (ne_of_lt hm0), sub_zero]
            · by_cases heq0 : m = 0
              · subst heq0; simp [HahnSeries.coeff_single_same]
              · have hpos' : 0 < m.toNat := by omega
                have hlt' : m.toNat < k0 := by omega
                have hnat' : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (not_lt.mp hm0)
                rw [← hnat', hmin m.toNat hpos' hlt',
                    HahnSeries.coeff_single_of_ne (by omega : (m.toNat : ℤ) ≠ 0), sub_zero]
          have hcontra : y.coeff (k0 : ℤ) = 0 := by
            rw [← hy_pow]
            exact hahn_coeff_pow_eq_zero_of_lt hy_lt (Fintype.card Fq) (k0 : ℤ) (by
              have h1 : 1 * k0 < Fintype.card Fq * k0 :=
                Nat.mul_lt_mul_of_pos_right hcard_gt hk0_pos
              rw [one_mul] at h1
              exact_mod_cast h1)
          have hy_k0 : y.coeff (k0 : ℤ) = x.coeff (k0 : ℤ) := by
            simp [y, HahnSeries.coeff_single_of_ne (by omega : (k0 : ℤ) ≠ 0)]
          rw [hy_k0] at hcontra
          exact hk0_ne hcontra
    · simp only [lhs, rhs, RingHom.comp_apply]
      change L.loc (algebraMap Fq[X] K Polynomial.X) =
        HahnSeries.ofPowerSeries ℤ L.κ (Polynomial.eval₂ (PowerSeries.C.comp (locFqHom L))
          (PowerSeries.C L.thetaResidue + PowerSeries.X) Polynomial.X)
      rw [Polynomial.eval₂_X]
      have hX : algebraMap Fq[X] K Polynomial.X = algebraMap (RatFunc Fq) K RatFunc.X := by
        rw [IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K, RatFunc.algebraMap_X]
      rw [hX, L.loc_theta]
      rw [show HahnSeries.ofPowerSeries ℤ L.κ (PowerSeries.C L.thetaResidue + PowerSeries.X) =
          HahnSeries.ofPowerSeries ℤ L.κ (PowerSeries.C L.thetaResidue) +
            HahnSeries.ofPowerSeries ℤ L.κ PowerSeries.X from map_add _ _ _]
      congr 1
      · apply HahnSeries.ext; funext n
        by_cases hn : n < 0
        · rw [HahnSeries.coeff_single_of_ne (ne_of_lt hn), ofPowerSeries_coeff_of_neg _ hn]
        · have hnat : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (not_lt.mp hn)
          rw [← hnat, HahnSeries.ofPowerSeries_apply_coeff]
          by_cases hn0 : n.toNat = 0
          · simp [hn0, PowerSeries.coeff_C]
          · rw [HahnSeries.coeff_single_of_ne (show (n.toNat : ℤ) ≠ 0 by exact_mod_cast hn0)]
            simp [hn0, PowerSeries.coeff_C]
      · apply HahnSeries.ext; funext n
        by_cases hn : n < 0
        · rw [HahnSeries.coeff_single_of_ne (by omega : n ≠ 1), ofPowerSeries_coeff_of_neg _ hn]
        · have hnat : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (not_lt.mp hn)
          rw [← hnat, HahnSeries.ofPowerSeries_apply_coeff]
          by_cases hn1 : n.toNat = 1
          · simp [hn1, PowerSeries.coeff_X]
          · rw [HahnSeries.coeff_single_of_ne (show (n.toNat : ℤ) ≠ 1 by exact_mod_cast hn1)]
            simp [hn1, PowerSeries.coeff_X]
  exact RingHom.congr_fun heq Q

/-- At a prime `P` above a monic irreducible `π` of degree `N`,
`thetaResidue ^ (q^N) = thetaResidue`. -/
lemma thetaResidue_pow_card_pow_eq
    {p N : ℕ} [Fact p.Prime] [CharP K p] (hN : 0 < N)
    {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π) (hd : π.natDegree = N)
    {P : Ideal (integralClosure Fq[X] K)} [P.IsPrime]
    (hPπ : P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π})
    {B : ℕ} {J : ThetaShiftJets (Fq := Fq) K B}
    (L : LocalExpansion (Fq := Fq) p P B J) :
    L.thetaResidue ^ (Fintype.card Fq ^ N) = L.thetaResidue := by
  haveI : CharP Fq p := charP_fq_of_K (Fq := Fq) (K := K) p
  haveI : CharP (HahnSeries ℤ L.κ) p := charP_hahnSeries p
  have hπbr : π ∣ Carlitz.bracket Fq N :=
    (irreducible_dvd_bracket_iff N hN hm hi).2 (by simpa [hd])
  have hbr_mem : Carlitz.bracket Fq N ∈ Ideal.span {π} := Ideal.mem_span_singleton.mpr hπbr
  rw [← hPπ] at hbr_mem
  have hP_br : InPrime P (algebraMap Fq[X] K (Carlitz.bracket Fq N)) := inPrime_of_mem _ hbr_mem
  have hcoeff0 : (L.loc (algebraMap Fq[X] K (Carlitz.bracket Fq N))).coeff 0 = 0 :=
    ((L.loc_inPrime_iff _).mp hP_br).2
  have hbr_eq : algebraMap Fq[X] K (Carlitz.bracket Fq N) =
      (algebraMap (RatFunc Fq) K RatFunc.X) ^ (Fintype.card Fq ^ N) -
        algebraMap (RatFunc Fq) K RatFunc.X := by
    have hX : algebraMap Fq[X] K Polynomial.X = algebraMap (RatFunc Fq) K RatFunc.X := by
      rw [IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K, RatFunc.algebraMap_X]
    simp [Carlitz.bracket, Carlitz.q, map_sub, map_pow, hX]
  rw [hbr_eq, map_sub, map_pow, L.loc_theta] at hcoeff0
  obtain ⟨f0, hf0⟩ := FiniteField.card Fq p
  have hf : Fintype.card Fq ^ N = p ^ ((f0 : ℕ) * N) := by rw [hf0.2, ← pow_mul]
  have hfresh : (HahnSeries.single (0 : ℤ) L.thetaResidue + HahnSeries.single (1 : ℤ) 1) ^
      (Fintype.card Fq ^ N) =
      HahnSeries.single (0 : ℤ) (L.thetaResidue ^ (Fintype.card Fq ^ N)) +
        HahnSeries.single (Fintype.card Fq ^ N : ℤ) 1 := by
    rw [hf, add_pow_prime_pow p ((f0 : ℕ) * N), HahnSeries.single_pow, HahnSeries.single_pow,
        smul_zero, one_pow, nsmul_eq_mul, mul_one, ← hf]
    norm_cast
  rw [hfresh] at hcoeff0
  have hne : (0 : ℤ) ≠ (Fintype.card Fq ^ N : ℤ) := by
    have hq1 : 1 < Fintype.card Fq := Fintype.one_lt_card
    have hpos : 0 < Fintype.card Fq ^ N := pow_pos (by omega) N
    exact_mod_cast hpos.ne
  simp only [HahnSeries.coeff_sub, HahnSeries.coeff_add,
    HahnSeries.coeff_single_same, HahnSeries.coeff_single_of_ne hne,
    HahnSeries.coeff_single_of_ne (by omega : (0 : ℤ) ≠ 1), add_zero] at hcoeff0
  exact sub_eq_zero.mp hcoeff0

/-- **Principal parts of the collision coefficients.** For `r ∣ N`, `N > 0`, and any `b: ℕ`, the negative-order coefficients of
`L.loc (algebraMap (RatFunc Fq) K (dRankHasse r N b))` are exactly
`(-1)^(b+1) * (U_{r,N}(λ))⁻¹` at `s^{-(b+1)}` and `0` at all other negative exponents. -/
theorem loc_dRankHasse_neg_coeff
    {p : ℕ} [Fact p.Prime] [CharP K p]
    (r N b : ℕ) (hr : 0 < r) (hN : 0 < N) (hdvd : r ∣ N)
    {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π) (hd : π.natDegree = N)
    {P : Ideal (integralClosure Fq[X] K)} [P.IsPrime]
    (hPπ : P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π})
    {B : ℕ} {J : ThetaShiftJets (Fq := Fq) K B}
    (L : LocalExpansion (Fq := Fq) p P B J)
    (n : ℤ) (hn : n < 0) :
    (L.loc (algebraMap (RatFunc Fq) K (dRankHasse (Fq := Fq) r N b))).coeff n =
      if n = -((b + 1 : ℕ) : ℤ) then
        (-1 : L.κ) ^ (b + 1) *
          ((L.loc (algebraMap Fq[X] K (Urank (Fq := Fq) r N))).coeff 0)⁻¹
      else 0 := by
  haveI : CharP Fq p := charP_fq_of_K (Fq := Fq) (K := K) p
  haveI : CharP (PowerSeries L.κ) p := charP_powerSeries p
  let Dpoly : Fq[X] := Drank (Fq := Fq) r (N / r)
  let Tpoly : Fq[X] := Carlitz.bracket Fq N
  let Upoly : Fq[X] := Urank (Fq := Fq) r N
  let evPS : Fq[X] →+* PowerSeries L.κ :=
    Polynomial.eval₂RingHom (PowerSeries.C.comp (locFqHom L))
      (PowerSeries.C L.thetaResidue + PowerSeries.X)
  have hloc_evPS : ∀ Q : Fq[X],
      L.loc (algebraMap Fq[X] K Q) = HahnSeries.ofPowerSeries ℤ L.κ (evPS Q) :=
    fun Q => loc_algebraMap_poly L Q
  let evShift : Fq[X] →+* PowerSeries (HahnSeries ℤ L.κ) :=
    (shiftPS (κ := L.κ)).comp evPS
  let mapK : PowerSeries (RatFunc Fq) →+* PowerSeries (HahnSeries ℤ L.κ) :=
    PowerSeries.map (L.loc.comp (algebraMap (RatFunc Fq) K))
  have hmap_taylor_poly : ∀ Q : Fq[X],
      mapK (taylorHom (Fq := Fq) (algebraMap Fq[X] (RatFunc Fq) Q)) = evShift Q := by
    have hcomp : (mapK.comp (taylorPoly (Fq := Fq))) = evShift := by
      apply Polynomial.ringHom_ext
      · intro a
        change mapK (taylorPoly (Fq := Fq) (Polynomial.C a)) = shiftPS (evPS (Polynomial.C a))
        have htp : taylorPoly (Fq := Fq) (Polynomial.C a) =
            PowerSeries.C (RatFunc.C a) := by
          simp [taylorPoly, Polynomial.eval₂RingHom, Polynomial.coe_eval₂RingHom,
            Polynomial.eval₂_C]
        have hevp : evPS (Polynomial.C a) = PowerSeries.C (locFqHom L a) := by
          simp [evPS, Polynomial.eval₂RingHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        rw [htp, hevp, shiftPS_C]
        simp only [mapK, PowerSeries.map_C, RingHom.comp_apply]
        congr 1
        have hC : algebraMap (RatFunc Fq) K (RatFunc.C a) =
            algebraMap Fq[X] K (Polynomial.C a) := by
          rw [IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K, RatFunc.algebraMap_C]
        rw [hC, hloc_evPS (Polynomial.C a)]
        simp only [evPS, Polynomial.eval₂RingHom, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_C, RingHom.comp_apply]
        apply HahnSeries.ext; funext m
        by_cases hm : m < 0
        · rw [ofPowerSeries_coeff_of_neg _ hm, HahnSeries.coeff_single_of_ne (ne_of_lt hm)]
        · have hnat : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (not_lt.mp hm)
          rw [← hnat, HahnSeries.ofPowerSeries_apply_coeff]
          by_cases hm0 : m.toNat = 0
          · simp [hm0, PowerSeries.coeff_C]
          · rw [HahnSeries.coeff_single_of_ne (show (m.toNat : ℤ) ≠ 0 by exact_mod_cast hm0)]
            simp [hm0, PowerSeries.coeff_C]
      · change mapK (taylorPoly (Fq := Fq) Polynomial.X) = shiftPS (evPS Polynomial.X)
        have htpX : taylorPoly (Fq := Fq) Polynomial.X =
            PowerSeries.C RatFunc.X + PowerSeries.X := by
          simp [taylorPoly, Polynomial.eval₂RingHom, Polynomial.coe_eval₂RingHom,
            Polynomial.eval₂_X]
        have hevpX : evPS Polynomial.X = PowerSeries.C L.thetaResidue + PowerSeries.X := by
          simp [evPS, Polynomial.eval₂RingHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        rw [htpX, hevpX, map_add, map_add, shiftPS_C, shiftPS_X]
        simp only [mapK, PowerSeries.map_C, PowerSeries.map_X, RingHom.comp_apply]
        rw [L.loc_theta, map_add]
        ring
    intro Q
    rw [show taylorHom (Fq := Fq) (algebraMap Fq[X] (RatFunc Fq) Q) =
        taylorPoly (Fq := Fq) Q from taylorHom_algebraMap Q]
    exact RingHom.congr_fun hcomp Q
  -- Factor `evPS Dpoly = X * uPS`.
  have hfac : Dpoly = Tpoly * Upoly := Drank_div_eq_bracket_mul_Urank r N hr hN hdvd
  have hlam : L.thetaResidue ^ (Fintype.card Fq ^ N) = L.thetaResidue :=
    thetaResidue_pow_card_pow_eq hN hm hi hd hPπ L
  have hevT : evPS Tpoly = PowerSeries.X * (PowerSeries.X ^ (Fintype.card Fq ^ N - 1) - 1) := by
    obtain ⟨f0, hf0⟩ := FiniteField.card Fq p
    have hf : Fintype.card Fq ^ N = p ^ ((f0 : ℕ) * N) := by rw [hf0.2, ← pow_mul]
    have hT_eq : Tpoly = Polynomial.X ^ (Fintype.card Fq ^ N) - Polynomial.X := by
      simp [Tpoly, Carlitz.bracket, Carlitz.q]
    have hQpos : 1 ≤ Fintype.card Fq ^ N := by
      have : 1 < Fintype.card Fq := Fintype.one_lt_card
      exact Nat.one_le_pow N _ (by omega)
    rw [hT_eq, map_sub, map_pow]
    simp only [evPS, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    have hfresh : (PowerSeries.C L.thetaResidue + PowerSeries.X) ^ (Fintype.card Fq ^ N) =
        PowerSeries.C (L.thetaResidue ^ (Fintype.card Fq ^ N)) +
          PowerSeries.X ^ (Fintype.card Fq ^ N) := by
      rw [hf, add_pow_prime_pow p ((f0 : ℕ) * N), ← map_pow, ← hf]
    rw [hfresh, hlam]
    have hpow_split : (PowerSeries.X : PowerSeries L.κ) ^ (Fintype.card Fq ^ N) =
        PowerSeries.X * PowerSeries.X ^ (Fintype.card Fq ^ N - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hQpos]
    rw [hpow_split]; ring
  let uPS : PowerSeries L.κ := (PowerSeries.X ^ (Fintype.card Fq ^ N - 1) - 1) * evPS Upoly
  have hevD : evPS Dpoly = PowerSeries.X * uPS := by
    rw [hfac, map_mul, hevT, mul_assoc]
  have hU_ne : (L.loc (algebraMap Fq[X] K Upoly)).coeff 0 ≠ 0 := by
    intro h0
    have hU_int : IntegralAt P (algebraMap Fq[X] K Upoly) :=
      integralAt_of_mem (algebraMap Fq[X] (integralClosure Fq[X] K) Upoly)
    have hU_inP : InPrime P (algebraMap Fq[X] K Upoly) :=
      (L.loc_inPrime_iff _).mpr ⟨(L.loc_integralAt_iff _).mp hU_int, h0⟩
    have hU_mem : algebraMap Fq[X] (integralClosure Fq[X] K) Upoly ∈ P := by
      obtain ⟨d, r, hd_mem, hr_not, hr_eq⟩ := hU_inP
      have hprod : r * algebraMap Fq[X] (integralClosure Fq[X] K) Upoly = d := by
        apply Subtype.ext
        exact hr_eq
      have hmem : r * algebraMap Fq[X] (integralClosure Fq[X] K) Upoly ∈ P := by
        rwa [hprod]
      exact (‹P.IsPrime›.mem_or_mem hmem).resolve_left hr_not
    have hdiv : π ∣ Upoly := by
      have : Upoly ∈ P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) := hU_mem
      rw [hPπ, Ideal.mem_span_singleton] at this
      exact this
    exact Urank_not_dvd r N hr hN hdvd hm hi hd hdiv
  have hQgt : 1 < Fintype.card Fq ^ N := by
    have : 1 < Fintype.card Fq := Fintype.one_lt_card
    calc 1 < Fintype.card Fq := this
      _ = Fintype.card Fq ^ 1 := (pow_one _).symm
      _ ≤ Fintype.card Fq ^ N := Nat.pow_le_pow_right (by omega) hN
  have hu0 : PowerSeries.constantCoeff uPS = -(L.loc (algebraMap Fq[X] K Upoly)).coeff 0 := by
    rw [map_mul, map_sub, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega),
        map_one, zero_sub, neg_one_mul]
    congr 1
    rw [hloc_evPS Upoly, show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl,
        HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff]
  have hu0_ne : PowerSeries.constantCoeff uPS ≠ 0 := by
    rw [hu0]; exact neg_ne_zero.mpr hU_ne
  let S : PowerSeries (HahnSeries ℤ L.κ) :=
    PowerSeries.C (HahnSeries.single (1 : ℤ) (1 : L.κ)) + PowerSeries.X
  obtain ⟨uUnit, huUnit⟩ :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hu0_ne)
  have hshiftD : evShift Dpoly = S * shiftPS uPS := by
    change shiftPS (evPS Dpoly) = S * shiftPS uPS
    rw [hevD, map_mul, shiftPS_X]
  let uinv : PowerSeries L.κ := (↑(uUnit⁻¹) : PowerSeries L.κ)
  have huinv_c : PowerSeries.constantCoeff uinv = (PowerSeries.constantCoeff uPS)⁻¹ := by
    have hmul : uPS * uinv = 1 := by
      change uPS * (↑(uUnit⁻¹) : PowerSeries L.κ) = 1
      rw [← huUnit, Units.mul_inv]
    have hc := congrArg PowerSeries.constantCoeff hmul
    rw [map_mul, map_one] at hc
    exact eq_inv_of_mul_eq_one_right hc
  let w : PowerSeries L.κ := PowerSeries.mk fun k => uinv.coeff (k + 1)
  have huinv_eq : uinv = PowerSeries.C (PowerSeries.constantCoeff uPS)⁻¹ + PowerSeries.X * w := by
    rw [← huinv_c, add_comm]
    exact PowerSeries.eq_X_mul_shift_add_const uinv
  have hD_inv_PS : (evShift Dpoly) *
      (PowerSeries.C (HahnSeries.single (0 : ℤ) (PowerSeries.constantCoeff uPS)⁻¹) * invSAddZ L.κ +
        shiftPS w) = 1 := by
    rw [hshiftD]
    have hshift_uinv : shiftPS uPS * shiftPS uinv = 1 := by
      rw [← map_mul, show uPS * uinv = 1 by rw [← huUnit, Units.mul_inv], map_one]
    have hshift_eq : shiftPS uinv =
        PowerSeries.C (HahnSeries.single (0 : ℤ) (PowerSeries.constantCoeff uPS)⁻¹) +
          S * shiftPS w := by
      have h1 : shiftPS (PowerSeries.C (PowerSeries.constantCoeff uPS)⁻¹ + PowerSeries.X * w) =
          shiftPS (PowerSeries.C (PowerSeries.constantCoeff uPS)⁻¹) +
            shiftPS PowerSeries.X * shiftPS w :=
        (map_add _ _ _).trans (congrArg _ (map_mul _ _ _))
      rw [huinv_eq, h1, shiftPS_C, shiftPS_X]
    calc (S * shiftPS uPS) *
          (PowerSeries.C (HahnSeries.single (0 : ℤ) (PowerSeries.constantCoeff uPS)⁻¹) * invSAddZ L.κ +
            shiftPS w)
        = shiftPS uPS * (PowerSeries.C (HahnSeries.single (0 : ℤ) (PowerSeries.constantCoeff uPS)⁻¹) *
            (S * invSAddZ L.κ) + S * shiftPS w) := by ring
      _ = shiftPS uPS * shiftPS uinv := by rw [mul_invSAddZ, mul_one, hshift_eq]
      _ = 1 := hshift_uinv
  have hDne : Dpoly ≠ 0 := Drank_ne_zero (Fq := Fq) r hr (N / r)
  have htaylor_inv_eq : mapK (taylorHom (Fq := Fq) (algebraMap Fq[X] (RatFunc Fq) Dpoly)⁻¹) =
      PowerSeries.C (HahnSeries.single (0 : ℤ) (PowerSeries.constantCoeff uPS)⁻¹) * invSAddZ L.κ +
        shiftPS w := by
    have hprod1 : evShift Dpoly *
        mapK (taylorHom (Fq := Fq) (algebraMap Fq[X] (RatFunc Fq) Dpoly)⁻¹) = 1 := by
      rw [← hmap_taylor_poly Dpoly, ← map_mul, ← map_mul]
      have hDRne : algebraMap Fq[X] (RatFunc Fq) Dpoly ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective Fq[X] (RatFunc Fq))).mpr hDne
      rw [mul_inv_cancel₀ hDRne, map_one, map_one]
    have hunitD : IsUnit (evShift Dpoly) :=
      ⟨⟨evShift Dpoly,
        PowerSeries.C (HahnSeries.single (0 : ℤ) (PowerSeries.constantCoeff uPS)⁻¹) * invSAddZ L.κ +
          shiftPS w,
        hD_inv_PS, by rw [mul_comm, hD_inv_PS]⟩, rfl⟩
    exact hunitD.mul_left_cancel (by rw [hprod1, hD_inv_PS])
  have hcoeff_b := congrArg (fun x => (PowerSeries.coeff b x).coeff n) htaylor_inv_eq
  simp only [mapK, PowerSeries.coeff_map, RingHom.comp_apply, map_add,
    PowerSeries.coeff_C_mul, coeff_invSAddZ] at hcoeff_b
  change (L.loc (algebraMap (RatFunc Fq) K (dRankHasse (Fq := Fq) r N b))).coeff n =
      (HahnSeries.single (0 : ℤ) (PowerSeries.constantCoeff uPS)⁻¹ *
          HahnSeries.single (-((b + 1 : ℕ) : ℤ)) ((-1 : L.κ) ^ b) +
        PowerSeries.coeff b (shiftPSFun w)).coeff n at hcoeff_b
  rw [coeff_shiftPSFun, HahnSeries.coeff_add, ofPowerSeries_coeff_of_neg _ hn, add_zero] at hcoeff_b
  rw [hcoeff_b, hahn_coeff_single_mul, sub_zero]
  by_cases hn_eq : n = -((b + 1 : ℕ) : ℤ)
  · rw [if_pos hn_eq, hn_eq, HahnSeries.coeff_single_same, hu0, inv_neg, pow_succ]
    ring
  · rw [if_neg hn_eq, HahnSeries.coeff_single_of_ne hn_eq, mul_zero]

/-- Single-`b` negative-pole coefficient identity for `hasseTerm` under a local expansion `L`. -/
theorem loc_hasseTerm_neg_coeff
    (p m N r i b : ℕ) [Fact p.Prime] [CharP K p]
    (hr : 0 < r) (hN : 0 < N) (hdvd : r ∣ N)
    {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π) (hd : π.natDegree = N)
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (hPπ : P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π})
    (B : ℕ) (J : ThetaShiftJets (Fq := Fq) K B)
    (L : LocalExpansion (Fq := Fq) p P B J)
    (σ : K ≃ₐ[RatFunc Fq] K)
    (hfrob : ∀ y : K, IntegralAt P y → InPrime P (σ y - y ^ (Fintype.card Fq ^ N)))
    {n : ℕ → ℕ} (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (ha : ∀ ν, IntegralAt P (a r i b ν))
    (hc : ∀ ν, IntegralAt P (c r i b ν))
    (hB : p ^ m * (b + 1) ≤ B)
    (hQ : p ^ m * (b + 1) ≤ Fintype.card Fq ^ N)
    (ρ : ℕ) (hρ : 0 < ρ) :
    (L.loc (hasseTerm (Fq := Fq) (K := K) p m N r i b a c)).coeff (-(ρ : ℤ)) =
      if ρ ≤ p ^ m * (b + 1) then
        ((L.loc (algebraMap Fq[X] K (Urank (Fq := Fq) r N))).coeff 0)⁻¹ ^ (p ^ m) *
          ((-1 : L.κ) ^ (b + 1) *
            ∑ ν : Fin (n r),
              (L.loc (J.jet (a r i b ν) (p ^ m * (b + 1) - ρ))).coeff 0 *
                (L.loc (σ (c r i b ν))).coeff 0)
      else 0 := by
  haveI : CharP Fq p := charP_fq_of_K (Fq := Fq) (K := K) p
  haveI : CharP (HahnSeries ℤ L.κ) p := charP_hahnSeries p
  let e : ℕ := p ^ m
  let dH : HahnSeries ℤ L.κ := L.loc (algebraMap (RatFunc Fq) K (dRankHasse (Fq := Fq) r N b))
  let U0 : L.κ := (L.loc (algebraMap Fq[X] K (Urank (Fq := Fq) r N))).coeff 0
  let Ssum : HahnSeries ℤ L.κ :=
    L.loc (∑ ν : Fin (n r), a r i b ν * c r i b ν ^ (Fintype.card Fq ^ N))
  let leadD : HahnSeries ℤ L.κ :=
    HahnSeries.single (-((b + 1 : ℕ) : ℤ)) ((-1 : L.κ) ^ (b + 1) * U0⁻¹)
  let g : HahnSeries ℤ L.κ := dH - leadD
  have hg_int : IsHahnIntegral g := by
    intro k hk
    rw [HahnSeries.coeff_sub, loc_dRankHasse_neg_coeff r N b hr hN hdvd hm hi hd hPπ L k hk]
    by_cases heq : k = -((b + 1 : ℕ) : ℤ)
    · rw [if_pos heq, heq, HahnSeries.coeff_single_same, sub_self]
    · rw [if_neg heq, HahnSeries.coeff_single_of_ne heq, sub_zero]
  have hdH_pow : dH ^ e =
      HahnSeries.single (-((e * (b + 1) : ℕ) : ℤ)) ((-1 : L.κ) ^ (b + 1) * U0⁻¹ ^ e) + g ^ e := by
    have hsplit : dH = leadD + g := by ring
    rw [hsplit]
    have hadd : (leadD + g) ^ e = leadD ^ e + g ^ e := add_pow_prime_pow p m leadD g
    rw [hadd]
    congr 1
    rw [HahnSeries.single_pow, mul_pow]
    have hsign : ((-1 : L.κ) ^ (b + 1)) ^ e = (-1 : L.κ) ^ (b + 1) := by
      rw [← pow_mul, mul_comm (b + 1) e, pow_mul, neg_one_pow_prime_pow p m]
    rw [hsign]
    have hexp_eq : e • (-((b + 1 : ℕ) : ℤ)) = -((e * (b + 1) : ℕ) : ℤ) := by
      simp only [nsmul_eq_mul, mul_neg, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    exact congrArg (fun k : ℤ => HahnSeries.single k ((-1 : L.κ) ^ (b + 1) * U0⁻¹ ^ e)) hexp_eq
  have hSsum_int : IsHahnIntegral Ssum := fun k hk =>
    (L.loc_integralAt_iff _).mp
      (integralAt_sum' _ _ fun ν _ => integralAt_mul (ha ν) (integralAt_pow (hc ν) _)) k hk
  have hlhs_eq : L.loc (hasseTerm (Fq := Fq) (K := K) p m N r i b a c) = dH ^ e * Ssum := by
    simp only [hasseTerm, map_mul, map_pow, dH, Ssum, e]
  rw [hlhs_eq, hdH_pow, add_mul, HahnSeries.coeff_add]
  have hge_zero : (g ^ e * Ssum).coeff (-(ρ : ℤ)) = 0 :=
    isHahnIntegral_mul (isHahnIntegral_pow hg_int e) hSsum_int (-(ρ : ℤ)) (by omega)
  rw [hge_zero, add_zero, hahn_coeff_single_mul]
  have hexp : -(ρ : ℤ) - -((e * (b + 1) : ℕ) : ℤ) = ((e * (b + 1) : ℕ) : ℤ) - (ρ : ℤ) := by omega
  rw [hexp]
  by_cases hρ_le : ρ ≤ e * (b + 1)
  · rw [if_pos hρ_le]
    let j : ℕ := e * (b + 1) - ρ
    have hj_cast : ((e * (b + 1) : ℕ) : ℤ) - (ρ : ℤ) = (j : ℤ) := by omega
    rw [hj_cast]
    have hj_lt : j < e * (b + 1) := by omega
    have hj_le_B : j ≤ B := le_trans (le_of_lt hj_lt) hB
    have hj_lt_Q : j < Fintype.card Fq ^ N := lt_of_lt_of_le hj_lt hQ
    have hScoeff : Ssum.coeff (j : ℤ) =
        ∑ ν : Fin (n r), (L.loc (J.jet (a r i b ν) j)).coeff 0 *
          (L.loc (σ (c r i b ν))).coeff 0 := by
      simp only [Ssum, map_sum, HahnSeries.coeff_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      have ha_int : IsHahnIntegral (L.loc (a r i b ν)) := (L.loc_integralAt_iff _).mp (ha ν)
      have hc_int : IsHahnIntegral (L.loc (c r i b ν)) := (L.loc_integralAt_iff _).mp (hc ν)
      have hcQ_int : IsHahnIntegral (L.loc (c r i b ν) ^ (Fintype.card Fq ^ N)) :=
        isHahnIntegral_pow hc_int _
      rw [map_mul, map_pow, hahn_coeff_nat_mul_of_integral ha_int hcQ_int j]
      have hcQ_pos : ∀ k : ℕ, 0 < k → k < Fintype.card Fq ^ N →
          (L.loc (c r i b ν) ^ (Fintype.card Fq ^ N)).coeff (k : ℤ) = 0 := by
        intro k hkpos hklt
        let x := L.loc (c r i b ν)
        let y : HahnSeries ℤ L.κ := x - HahnSeries.single 0 (x.coeff 0)
        obtain ⟨f0, hf0⟩ := FiniteField.card Fq p
        have hf : Fintype.card Fq ^ N = p ^ ((f0 : ℕ) * N) := by rw [hf0.2, ← pow_mul]
        have hx_split : x = HahnSeries.single 0 (x.coeff 0) + y := by ring
        rw [show L.loc (c r i b ν) = x from rfl, hx_split, hf,
            add_pow_prime_pow p ((f0 : ℕ) * N),
            HahnSeries.coeff_add, HahnSeries.single_pow, smul_zero,
            HahnSeries.coeff_single_of_ne (by omega : (k : ℤ) ≠ 0), zero_add]
        have hy_lt : ∀ m : ℤ, m < ((1 : ℕ) : ℤ) → y.coeff m = 0 := by
          intro m hm
          simp only [y, HahnSeries.coeff_sub]
          by_cases hm0 : m < 0
          · rw [hc_int m hm0, HahnSeries.coeff_single_of_ne (ne_of_lt hm0), sub_zero]
          · have : m = 0 := by omega
            subst this; simp [HahnSeries.coeff_single_same]
        exact hahn_coeff_pow_eq_zero_of_lt hy_lt (p ^ ((f0 : ℕ) * N)) (k : ℤ) (by
          rw [mul_one, ← hf]; exact_mod_cast hklt)
      have hjmem : j ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.lt_succ_self j)
      rw [← Finset.add_sum_erase _ _ hjmem]
      have hrest : ∑ k ∈ (Finset.range (j + 1)).erase j,
          (L.loc (a r i b ν)).coeff (k : ℤ) *
            (L.loc (c r i b ν) ^ (Fintype.card Fq ^ N)).coeff ((j - k : ℕ) : ℤ) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkne : k ≠ j := (Finset.mem_erase.mp hk).1
        have hklt : k < j := lt_of_le_of_ne
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)) hkne
        rw [hcQ_pos (j - k) (by omega) (by omega), mul_zero]
      rw [hrest, add_zero, Nat.sub_self, show ((0 : ℕ) : ℤ) = 0 by rfl]
      have hfrob0 : (L.loc (c r i b ν) ^ (Fintype.card Fq ^ N)).coeff 0 =
          (L.loc (σ (c r i b ν))).coeff 0 := by
        have hP := ((L.loc_inPrime_iff _).mp (hfrob (c r i b ν) (hc ν))).2
        rw [map_sub, map_pow, HahnSeries.coeff_sub] at hP
        exact (sub_eq_zero.mp hP).symm
      rw [hfrob0, L.loc_taylor (a r i b ν) j hj_le_B]
    rw [hScoeff]; ring
  · rw [if_neg hρ_le]
    have hneg : ((e * (b + 1) : ℕ) : ℤ) - (ρ : ℤ) < 0 := by omega
    rw [hSsum_int _ hneg, mul_zero]

/-- **Main negative-pole expansion theorem.**
Summed over `b ≤ bmax r`, the `s^{-ρ}`-coefficient of
`L.loc (∑ b ≤ bmax r, hasseTerm p m N r i b a c)` equals
`(U_{r,N}(λ))^{-p^m} * (L.loc (fullJetCoeff B J p m bmax a c σ r i ρ)).coeff 0`
for every `ρ > 0` (and vanishes for `ρ > p^m * (bmax r + 1)`). -/
theorem loc_hasseTerm_sum_neg_coeff
    (p m N r i : ℕ) [Fact p.Prime] [CharP K p]
    (hr : 0 < r) (hN : 0 < N) (hdvd : r ∣ N)
    {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π) (hd : π.natDegree = N)
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (hPπ : P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π})
    (B : ℕ) (J : ThetaShiftJets (Fq := Fq) K B)
    (L : LocalExpansion (Fq := Fq) p P B J)
    (σ : K ≃ₐ[RatFunc Fq] K)
    (hfrob : ∀ y : K, IntegralAt P y → InPrime P (σ y - y ^ (Fintype.card Fq ^ N)))
    {n : ℕ → ℕ} (bmax : ℕ → ℕ)
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (ha : ∀ b ≤ bmax r, ∀ ν, IntegralAt P (a r i b ν))
    (hc : ∀ b ≤ bmax r, ∀ ν, IntegralAt P (c r i b ν))
    (hJetInt : ∀ b ≤ bmax r, ∀ j ≤ B, ∀ ν, IntegralAt P (J.jet (a r i b ν) j))
    (hSigInt : ∀ b ≤ bmax r, ∀ ν, IntegralAt P (σ (c r i b ν)))
    (hB : p ^ m * (bmax r + 1) ≤ B)
    (hQ : p ^ m * (bmax r + 1) ≤ Fintype.card Fq ^ N)
    (ρ : ℕ) (hρ : 0 < ρ) :
    (L.loc (∑ b ∈ Finset.range (bmax r + 1),
        hasseTerm (Fq := Fq) (K := K) p m N r i b a c)).coeff (-(ρ : ℤ)) =
      ((L.loc (algebraMap Fq[X] K (Urank (Fq := Fq) r N))).coeff 0)⁻¹ ^ (p ^ m) *
        (L.loc (fullJetCoeff (Fq := Fq) B J p m bmax a c σ r i ρ)).coeff 0 := by
  rw [map_sum, HahnSeries.coeff_sum]
  simp only [fullJetCoeff, map_sum, HahnSeries.coeff_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb_le : b ≤ bmax r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  have hBb : p ^ m * (b + 1) ≤ B :=
    le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hb_le 1)) hB
  have hQb : p ^ m * (b + 1) ≤ Fintype.card Fq ^ N :=
    le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hb_le 1)) hQ
  rw [loc_hasseTerm_neg_coeff p m N r i b hr hN hdvd hm hi hd P hPπ B J L σ hfrob a c
      (ha b hb_le) (hc b hb_le) hBb hQb ρ hρ]
  by_cases hρ_le : ρ ≤ p ^ m * (b + 1)
  · simp only [if_pos hρ_le, map_mul, map_pow, map_neg, map_one, map_sum]
    have hcoeff0_neg : ((-1 : HahnSeries ℤ L.κ) ^ (b + 1)).coeff 0 = (-1 : L.κ) ^ (b + 1) := by
      have : (-1 : HahnSeries ℤ L.κ) ^ (b + 1) = HahnSeries.single 0 ((-1 : L.κ) ^ (b + 1)) := by
        calc (-1 : HahnSeries ℤ L.κ) ^ (b + 1)
            = (HahnSeries.single (0 : ℤ) (-1 : L.κ)) ^ (b + 1) := by
              congr 1; simp [HahnSeries.single_zero_one]
          _ = HahnSeries.single 0 ((-1 : L.κ) ^ (b + 1)) := by
              rw [HahnSeries.single_pow, smul_zero]
      rw [this, HahnSeries.coeff_single_same]
    have hInt_neg : IsHahnIntegral ((-1 : HahnSeries ℤ L.κ) ^ (b + 1)) :=
      isHahnIntegral_pow (isHahnIntegral_neg isHahnIntegral_one) _
    have hInt_sum : IsHahnIntegral (∑ ν : Fin (n r),
        L.loc (J.jet (a r i b ν) (p ^ m * (b + 1) - ρ)) * L.loc (σ (c r i b ν))) := by
      refine isHahnIntegral_sum _ _ fun ν _ => isHahnIntegral_mul ?_ ?_
      · exact (L.loc_integralAt_iff _).mp (hJetInt b hb_le _ (by omega) ν)
      · exact (L.loc_integralAt_iff _).mp (hSigInt b hb_le ν)
    congr 1
    symm
    rw [← Finset.mul_sum]
    rw [show ((-1 : HahnSeries ℤ L.κ) ^ (b + 1) * ∑ ν : Fin (n r),
          L.loc (J.jet (a r i b ν) (p ^ m * (b + 1) - ρ)) * L.loc (σ (c r i b ν))).coeff 0 =
        ((-1 : HahnSeries ℤ L.κ) ^ (b + 1)).coeff 0 *
          (∑ ν : Fin (n r),
            L.loc (J.jet (a r i b ν) (p ^ m * (b + 1) - ρ)) * L.loc (σ (c r i b ν))).coeff 0 from
      hahn_coeff_zero_mul_of_integral hInt_neg hInt_sum]
    rw [hcoeff0_neg, HahnSeries.coeff_sum]
    congr 1
    refine Finset.sum_congr rfl fun ν _ => ?_
    exact hahn_coeff_zero_mul_of_integral
      ((L.loc_integralAt_iff _).mp (hJetInt b hb_le _ (by omega) ν))
      ((L.loc_integralAt_iff _).mp (hSigInt b hb_le ν))
  · simp [if_neg hρ_le]

section FrobeniusPowerCoeff

variable {κ : Type*} [Field κ]

/-- In characteristic `p`, the `k`-th coefficient of `f ^ p` in `PowerSeries κ` is
`(f.coeff (k / p)) ^ p` when `p ∣ k` and `0` otherwise. -/
lemma powerSeries_coeff_pow_prime (p : ℕ) [Fact p.Prime] [CharP κ p]
    (f : PowerSeries κ) (k : ℕ) :
    PowerSeries.coeff k (f ^ p) =
      if p ∣ k then (PowerSeries.coeff (k / p) f) ^ p else 0 := by
  have hp : p.Prime := Fact.out
  haveI : CharP (PowerSeries κ) p := charP_powerSeries p
  induction k using Nat.strongRecOn generalizing f with
  | ind k ih =>
    let c0 : κ := PowerSeries.coeff 0 f
    let g : PowerSeries κ := PowerSeries.mk fun n => PowerSeries.coeff (n + 1) f
    have hfg : f = PowerSeries.C c0 + PowerSeries.X * g := by
      rw [add_comm]
      exact (PowerSeries.eq_X_mul_shift_add_const f).symm.symm ▸ by
        simpa [c0, g, PowerSeries.coeff_zero_eq_constantCoeff] using
          PowerSeries.eq_X_mul_shift_add_const f
    have hfp : f ^ p = PowerSeries.C (c0 ^ p) + PowerSeries.X ^ p * g ^ p := by
      conv_lhs => rw [hfg]
      rw [add_pow_char, ← map_pow, mul_pow]
    rw [hfp, map_add]
    by_cases hk0 : k = 0
    · subst hk0
      simp [c0, PowerSeries.coeff_C, PowerSeries.coeff_X_pow_mul', hp.ne_zero]
    · have hc0 : PowerSeries.coeff k (PowerSeries.C (c0 ^ p)) = 0 := by
        rw [PowerSeries.coeff_C, if_neg hk0]
      rw [hc0, zero_add, PowerSeries.coeff_X_pow_mul']
      by_cases hle : p ≤ k
      · rw [if_pos hle, ih (k - p) (Nat.sub_lt (Nat.pos_of_ne_zero hk0) hp.pos) g]
        have hdvd_iff : p ∣ k - p ↔ p ∣ k := by
          constructor
          · rintro ⟨q, hq⟩; exact ⟨q + 1, by rw [mul_add, mul_one, ← hq, Nat.sub_add_cancel hle]⟩
          · rintro ⟨q, hq⟩; exact ⟨q - 1, by
              have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun h => hk0 (by rw [hq, h, mul_zero])
              rw [Nat.mul_sub_left_distrib, mul_one, ← hq]⟩
        by_cases hdk : p ∣ k
        · rw [if_pos (hdvd_iff.mpr hdk), if_pos hdk]
          have hdiv : (k - p) / p + 1 = k / p := by
            obtain ⟨q, hq⟩ := hdk
            have hqpos : 1 ≤ q := Nat.pos_of_ne_zero fun h => hk0 (by rw [hq, h, mul_zero])
            have hsub : k - p = p * (q - 1) := by
              rw [Nat.mul_sub_left_distrib, mul_one, hq]
            rw [hsub, hq, Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel_left _ hp.pos]
            omega
          simp [g, hdiv]
        · rw [if_neg (fun h => hdk (hdvd_iff.mp h)), if_neg hdk]
      · rw [if_neg hle]
        have hndvd : ¬ p ∣ k := fun h => hle (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) h)
        rw [if_neg hndvd]

/-- In characteristic `p`, the `k`-th coefficient of `f ^ (p ^ i)` in `PowerSeries κ` is
`(f.coeff (k / p ^ i)) ^ (p ^ i)` when `p ^ i ∣ k` and `0` otherwise. -/
lemma powerSeries_coeff_pow_prime_pow (p : ℕ) [Fact p.Prime] [CharP κ p]
    (i : ℕ) (f : PowerSeries κ) (k : ℕ) :
    PowerSeries.coeff k (f ^ (p ^ i)) =
      if p ^ i ∣ k then (PowerSeries.coeff (k / p ^ i) f) ^ (p ^ i) else 0 := by
  have hp : p.Prime := Fact.out
  induction i generalizing k with
  | zero => simp
  | succ i ih =>
    rw [show p ^ (i + 1) = p ^ i * p from pow_succ p i, pow_mul,
        powerSeries_coeff_pow_prime p (f ^ (p ^ i)) k]
    by_cases hdk : p ∣ k
    · rw [if_pos hdk, ih (k / p)]
      have hiff : p ^ i ∣ k / p ↔ p ^ i * p ∣ k := by
        obtain ⟨q, rfl⟩ := hdk
        rw [Nat.mul_div_cancel_left q hp.pos]
        constructor
        · rintro ⟨t, rfl⟩; exact ⟨t, by ring⟩
        · rintro ⟨t, ht⟩; exact ⟨t, Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)⟩
      by_cases hdi : p ^ i ∣ k / p
      · rw [if_pos hdi, if_pos (hiff.mp hdi), ← pow_mul, Nat.div_div_eq_div_mul,
            mul_comm p (p ^ i)]
      · rw [if_neg hdi, if_neg (fun h => hdi (hiff.mpr h)), zero_pow hp.ne_zero]
    · rw [if_neg hdk]
      have hnd : ¬ p ^ i * p ∣ k := fun h => hdk (dvd_trans (dvd_mul_left p (p ^ i)) h)
      rw [if_neg hnd]

/-- For a Hahn series `x` with no terms below `-M`, the `-D`-th coefficient of `x ^ (p ^ i)`
(for `D > 0`) is `(x.coeff (-(D / p ^ i))) ^ (p ^ i)` when `p ^ i ∣ D` and `0` otherwise. -/
lemma hahn_coeff_neg_pow_prime_pow (p : ℕ) [Fact p.Prime] [CharP κ p]
    (i M : ℕ) (x : HahnSeries ℤ κ)
    (hx : ∀ n : ℤ, n < -(M : ℤ) → x.coeff n = 0)
    (D : ℕ) :
    (x ^ (p ^ i)).coeff (-(D : ℤ)) =
      if p ^ i ∣ D then (x.coeff (-((D / p ^ i : ℕ) : ℤ))) ^ (p ^ i) else 0 := by
  have hp : p.Prime := Fact.out
  let e : ℕ := p ^ i
  have hepos : 0 < e := pow_pos hp.pos i
  let y : HahnSeries ℤ κ := HahnSeries.single (M : ℤ) (1 : κ) * x
  have hy_int : IsHahnIntegral y := by
    intro n hn
    rw [hahn_coeff_single_mul, one_mul]
    exact hx (n - (M : ℤ)) (by omega)
  let f : PowerSeries κ := toPowerSeries y
  have hy_eq : HahnSeries.ofPowerSeries ℤ κ f = y := ofPowerSeries_toPowerSeries hy_int
  have hx_eq : x = HahnSeries.single (-(M : ℤ)) (1 : κ) * y := by
    change x = HahnSeries.single (-(M : ℤ)) (1 : κ) * (HahnSeries.single (M : ℤ) (1 : κ) * x)
    rw [← mul_assoc, HahnSeries.single_mul_single, one_mul, neg_add_cancel,
        HahnSeries.single_zero_one, one_mul]
  have hpow_eq : x ^ e =
      HahnSeries.single (-((e * M : ℕ) : ℤ)) (1 : κ) * HahnSeries.ofPowerSeries ℤ κ (f ^ e) := by
    rw [hx_eq, mul_pow, HahnSeries.single_pow, one_pow, ← hy_eq, map_pow]
    congr 1
    simp only [nsmul_eq_mul, mul_neg, Nat.cast_mul]
  rw [hpow_eq, hahn_coeff_single_mul, one_mul]
  by_cases hle : D ≤ e * M
  · let k : ℕ := e * M - D
    have hk : -(D : ℤ) - -((e * M : ℕ) : ℤ) = (k : ℤ) := by omega
    rw [hk, HahnSeries.ofPowerSeries_apply_coeff, powerSeries_coeff_pow_prime_pow p i f k]
    have hdvd_iff : e ∣ k ↔ e ∣ D := by
      constructor
      · rintro ⟨q, hq⟩
        exact ⟨M - q, by
          have : q ≤ M := by
            by_contra hgt; push_neg at hgt
            have : e * M < e * q := Nat.mul_lt_mul_of_pos_left hgt hepos
            omega
          rw [Nat.mul_sub_left_distrib]; omega⟩
      · rintro ⟨q, hq⟩
        exact ⟨M - q, by
          have : q ≤ M := by
            by_contra hgt; push_neg at hgt
            have : e * M < e * q := Nat.mul_lt_mul_of_pos_left hgt hepos
            omega
          rw [Nat.mul_sub_left_distrib]; omega⟩
    by_cases hde : e ∣ D
    · rw [if_pos (hdvd_iff.mpr hde), if_pos hde]
      have hdiv_eq : ((k / e : ℕ) : ℤ) - (M : ℤ) = -((D / e : ℕ) : ℤ) := by
        obtain ⟨q, hq⟩ := hde
        have hqM : q ≤ M := by
          have h1 : e * q ≤ e * M := by omega
          exact Nat.le_of_mul_le_mul_left h1 hepos
        have hk_eq : k = e * (M - q) := by
          rw [Nat.mul_sub_left_distrib]; omega
        rw [hk_eq, hq, Nat.mul_div_cancel_left _ hepos, Nat.mul_div_cancel_left _ hepos]
        omega
      congr 1
      change PowerSeries.coeff (k / e) f = x.coeff (-((D / e : ℕ) : ℤ))
      simp only [f, toPowerSeries, PowerSeries.coeff_mk]
      rw [show y.coeff ((k / e : ℕ) : ℤ) = x.coeff (((k / e : ℕ) : ℤ) - (M : ℤ)) by
        rw [hahn_coeff_single_mul, one_mul], hdiv_eq]
    · rw [if_neg (fun h => hde (hdvd_iff.mp h)), if_neg hde]
  · have hneg : -(D : ℤ) - -((e * M : ℕ) : ℤ) < 0 := by omega
    rw [ofPowerSeries_coeff_of_neg _ hneg]
    by_cases hde : e ∣ D
    · rw [if_pos hde]
      have hlt : M < D / e := by
        obtain ⟨q, hq⟩ := hde
        rw [hq, Nat.mul_div_cancel_left _ hepos]
        by_contra hle'
        push_neg at hle'
        have : e * q ≤ e * M := Nat.mul_le_mul_left e hle'
        omega
      have hlt_int : -((D / e : ℕ) : ℤ) < -(M : ℤ) := by
        have h1 : (M : ℤ) < ((D / e : ℕ) : ℤ) := by exact_mod_cast hlt
        omega
      rw [hx _ hlt_int, zero_pow hepos.ne']
    · rw [if_neg hde]

end FrobeniusPowerCoeff

/-- Full collision equation at EVERY negative pole order `D > 0`, derived
directly from the integrality hint `hint` and `loc_hasseTerm_sum_neg_coeff` — with NO
`hInactive` hypothesis. -/
theorem full_collision_at_pole
    (p m N : ℕ) [Fact p.Prime] [CharP K p]
    (hN : 0 < N)
    {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π) (hd : π.natDegree = N)
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (hPπ : P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π})
    (B : ℕ) (J : ThetaShiftJets (Fq := Fq) K B)
    (L : LocalExpansion (Fq := Fq) p P B J)
    (σ : K ≃ₐ[RatFunc Fq] K)
    (hfrob : ∀ y : K, IntegralAt P y → InPrime P (σ y - y ^ (Fintype.card Fq ^ N)))
    (R I : Finset ℕ) (hRpos : ∀ r ∈ R, 0 < r)
    {n : ℕ → ℕ} (bmax : ℕ → ℕ)
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (ha : ∀ r ∈ R.filter (fun r => r ∣ N), ∀ i ∈ I, ∀ b ≤ bmax r, ∀ ν,
      IntegralAt P (a r i b ν))
    (hc : ∀ r ∈ R.filter (fun r => r ∣ N), ∀ i ∈ I, ∀ b ≤ bmax r, ∀ ν,
      IntegralAt P (c r i b ν))
    (hJetInt : ∀ r ∈ R.filter (fun r => r ∣ N), ∀ i ∈ I, ∀ b ≤ bmax r, ∀ j ≤ B, ∀ ν,
      IntegralAt P (J.jet (a r i b ν) j))
    (hSigInt : ∀ r ∈ R.filter (fun r => r ∣ N), ∀ i ∈ I, ∀ b ≤ bmax r, ∀ ν,
      IntegralAt P (σ (c r i b ν)))
    (hB : ∀ r ∈ R.filter (fun r => r ∣ N), p ^ m * (bmax r + 1) ≤ B)
    (hQ : ∀ r ∈ R.filter (fun r => r ∣ N), p ^ m * (bmax r + 1) ≤ Fintype.card Fq ^ N)
    (hint : IntegralAt P (∑ r ∈ R.filter (fun r => r ∣ N), ∑ i ∈ I,
      (∑ b ∈ Finset.range (bmax r + 1),
        hasseTerm (Fq := Fq) (K := K) p m N r i b a c) ^ (p ^ i)))
    (D : ℕ) (hD : 0 < D) :
    ∑ r ∈ R.filter (fun r => r ∣ N), ∑ i ∈ I,
      (if p ^ i ∣ D then
        (((L.loc (algebraMap Fq[X] K (Urank (Fq := Fq) r N))).coeff 0)⁻¹ ^ (p ^ m) *
          (L.loc (fullJetCoeff (Fq := Fq) B J p m bmax a c σ r i (D / p ^ i))).coeff 0) ^
            (p ^ i)
      else 0) = 0 := by
  have hzero : (L.loc (∑ r ∈ R.filter (fun r => r ∣ N), ∑ i ∈ I,
      (∑ b ∈ Finset.range (bmax r + 1),
        hasseTerm (Fq := Fq) (K := K) p m N r i b a c) ^ (p ^ i))).coeff (-(D : ℤ)) = 0 :=
    (L.loc_integralAt_iff _).mp hint (-(D : ℤ)) (by omega)
  rw [map_sum, HahnSeries.coeff_sum] at hzero
  trans (∑ r ∈ R.filter (fun r => r ∣ N),
      (L.loc (∑ i ∈ I,
        (∑ b ∈ Finset.range (bmax r + 1),
          hasseTerm (Fq := Fq) (K := K) p m N r i b a c) ^ (p ^ i))).coeff (-(D : ℤ)))
  · refine Finset.sum_congr rfl fun r hr => ?_
    have hrR : r ∈ R := (Finset.mem_filter.mp hr).1
    have hr_dvd : r ∣ N := (Finset.mem_filter.mp hr).2
    have hr_pos : 0 < r := hRpos r hrR
    rw [map_sum, HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun i hiI => ?_
    rw [map_pow]
    let M : ℕ := p ^ m * (bmax r + 1)
    have hbound : ∀ k : ℤ, k < -(M : ℤ) →
        (L.loc (∑ b ∈ Finset.range (bmax r + 1),
          hasseTerm (Fq := Fq) (K := K) p m N r i b a c)).coeff k = 0 := by
      intro k hk
      let ρ : ℕ := (-k).toNat
      have hρ_eq : -(ρ : ℤ) = k := by omega
      have hρ_pos : 0 < ρ := by omega
      have hρ_gt : p ^ m * (bmax r + 1) < ρ := by omega
      rw [← hρ_eq, loc_hasseTerm_sum_neg_coeff p m N r i hr_pos hN hr_dvd hm hi hd P hPπ B J L
        σ hfrob bmax a c (ha r hr i hiI) (hc r hr i hiI) (hJetInt r hr i hiI) (hSigInt r hr i hiI)
        (hB r hr) (hQ r hr) ρ hρ_pos]
      have hfj_zero : fullJetCoeff (Fq := Fq) B J p m bmax a c σ r i ρ = 0 := by
        unfold fullJetCoeff
        refine Finset.sum_eq_zero fun b hb => ?_
        have hb_le : b ≤ bmax r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
        have hnot : ¬ ρ ≤ p ^ m * (b + 1) := by
          have := Nat.mul_le_mul_left (p ^ m) (Nat.add_le_add_right hb_le 1)
          omega
        simp [hnot]
      simp [hfj_zero]
    rw [hahn_coeff_neg_pow_prime_pow p i M _ hbound D]
    by_cases hdi : p ^ i ∣ D
    · rw [if_pos hdi, if_pos hdi]
      have hρ_pos : 0 < D / p ^ i :=
        Nat.div_pos (Nat.le_of_dvd hD hdi) (pow_pos (Fact.out : p.Prime).pos i)
      rw [loc_hasseTerm_sum_neg_coeff p m N r i hr_pos hN hr_dvd hm hi hd P hPπ B J L
        σ hfrob bmax a c (ha r hr i hiI) (hc r hr i hiI) (hJetInt r hr i hiI) (hSigInt r hr i hiI)
        (hB r hr) (hQ r hr) (D / p ^ i) hρ_pos]
    · rw [if_neg hdi, if_neg hdi]
  · exact hzero

end FullLocalJets

end CarlitzAxSchanuel

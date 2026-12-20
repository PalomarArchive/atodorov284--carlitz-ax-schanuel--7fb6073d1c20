module

public import CarlitzAxSchanuel.Arithmetic.Separation
public import CarlitzAxSchanuel.Arithmetic.Leaves

@[expose] public section

set_option warningAsError false

/-!
# Leaves of the separation lemma

Auxiliary results for the Frobenius-normalized separation lemma.
-/

namespace CarlitzAxSchanuel.Arithmetic

open Polynomial TensorProduct

/-- Helper for L2.S4b: integer casts are fixed by the `p^m`-th power map in characteristic `p`. -/
lemma natCast_pow_prime_pow {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (m n : ℕ) : ((n : R) ^ (p ^ m)) = (n : R) := by
  let f : ZMod p →+* R := ZMod.castHom dvd_rfl R
  have h1 : (n : R) = f (n : ZMod p) := by simp [f]
  rw [h1, ← map_pow, ZMod.pow_card_pow]

/-- Helper for L2.S4b: the `p^m`-th power map is additive in characteristic `p`. -/
lemma sum_pow_prime_pow {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    {ι : Type*} (m : ℕ) (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ (p ^ m) = ∑ i ∈ s, (f i) ^ (p ^ m) := by
  rw [← iterateFrobenius_def p m, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [iterateFrobenius_def]

/-- L2.S4b. **Exact binomial identity in characteristic `p`.** With `e = p^m` and
`x = y^e − T`:
`Σ_{ℓ<e} x^ℓ W_ℓ^e = Σ_{h<e} (−T)^h (Σ_{ℓ<e} (ℓ choose h) y^{ℓ−h} W_ℓ)^e`. -/
theorem sum_pow_mul_pow_eq {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (m : ℕ)
    (y T : R) (W : ℕ → R) :
    ∑ ℓ ∈ Finset.range (p ^ m), (y ^ (p ^ m) - T) ^ ℓ * W ℓ ^ (p ^ m) =
      ∑ h ∈ Finset.range (p ^ m), (-T) ^ h *
        (∑ ℓ ∈ Finset.range (p ^ m), (ℓ.choose h : R) * y ^ (ℓ - h) * W ℓ) ^ (p ^ m) := by
  classical
  let e := p ^ m
  let F : ℕ → ℕ → R := fun ℓ h =>
    (-T) ^ h * (((ℓ.choose h : R) * y ^ (ℓ - h) * W ℓ) ^ (p ^ m))
  have h1 : ∑ ℓ ∈ Finset.range e, (y ^ e - T) ^ ℓ * W ℓ ^ e =
      ∑ ℓ ∈ Finset.range e, ∑ h ∈ Finset.range (ℓ + 1), F ℓ h := by
    apply Finset.sum_congr rfl
    intro ℓ hℓ
    rw [sub_eq_add_neg, add_comm (y ^ e) (-T), add_pow, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro h hh
    show (-T) ^ h * (y ^ e) ^ (ℓ - h) * (ℓ.choose h : R) * W ℓ ^ e =
      (-T) ^ h * ((ℓ.choose h : R) * y ^ (ℓ - h) * W ℓ) ^ e
    have hterm : ((ℓ.choose h : R) * y ^ (ℓ - h) * W ℓ) ^ e =
        (ℓ.choose h : R) * (y ^ e) ^ (ℓ - h) * W ℓ ^ e := by
      rw [mul_pow, mul_pow, natCast_pow_prime_pow]
      have hy : (y ^ (ℓ - h)) ^ e = (y ^ e) ^ (ℓ - h) := by
        show (y ^ (ℓ - h)) ^ (p ^ m) = (y ^ (p ^ m)) ^ (ℓ - h)
        rw [← pow_mul, ← pow_mul, mul_comm]
      rw [hy]
    rw [hterm]
    ring
  have h2 : ∑ ℓ ∈ Finset.range e, ∑ h ∈ Finset.range (ℓ + 1), F ℓ h =
      ∑ ℓ ∈ Finset.range e, ∑ h ∈ Finset.range e, F ℓ h := by
    apply Finset.sum_congr rfl
    intro ℓ hℓ
    have hℓe : ℓ < e := Finset.mem_range.mp hℓ
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hℓe))
    intro h hh hnot
    have hlt : ℓ < h := by
      by_contra hcon
      push Not at hcon
      exact hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hcon))
    have hp0 : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    have hc : (ℓ.choose h : R) = 0 := by
      rw [Nat.choose_eq_zero_of_lt hlt]; simp
    change (-T) ^ h * (((ℓ.choose h : R) * y ^ (ℓ - h) * W ℓ) ^ (p ^ m)) = 0
    simp only [hc, zero_mul, zero_pow hp0, mul_zero]
  have h3 : ∑ ℓ ∈ Finset.range e, ∑ h ∈ Finset.range e, F ℓ h =
      ∑ h ∈ Finset.range e, ∑ ℓ ∈ Finset.range e, F ℓ h := Finset.sum_comm
  have h4 : ∑ h ∈ Finset.range e, ∑ ℓ ∈ Finset.range e, F ℓ h =
      ∑ h ∈ Finset.range e, (-T) ^ h *
        (∑ ℓ ∈ Finset.range e, (ℓ.choose h : R) * y ^ (ℓ - h) * W ℓ) ^ e := by
    apply Finset.sum_congr rfl
    intro h hh
    have hF : ∑ ℓ ∈ Finset.range e, F ℓ h =
        (-T) ^ h * ∑ ℓ ∈ Finset.range e,
          (((ℓ.choose h : R) * y ^ (ℓ - h) * W ℓ) ^ (p ^ m)) := by
      simp only [F, Finset.mul_sum]
    rw [hF]
    congr 1
    rw [← sum_pow_prime_pow p m]
  calc
    ∑ ℓ ∈ Finset.range (p ^ m), (y ^ (p ^ m) - T) ^ ℓ * W ℓ ^ (p ^ m)
        = ∑ ℓ ∈ Finset.range e, (y ^ e - T) ^ ℓ * W ℓ ^ e := rfl
    _ = ∑ ℓ ∈ Finset.range e, ∑ h ∈ Finset.range (ℓ + 1), F ℓ h := h1
    _ = ∑ ℓ ∈ Finset.range e, ∑ h ∈ Finset.range e, F ℓ h := h2
    _ = ∑ h ∈ Finset.range e, ∑ ℓ ∈ Finset.range e, F ℓ h := h3
    _ = ∑ h ∈ Finset.range e, (-T) ^ h *
        (∑ ℓ ∈ Finset.range e, (ℓ.choose h : R) * y ^ (ℓ - h) * W ℓ) ^ e := h4

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- L2.S4e-1. `D_N = Π_{j<N} (T_N − T_j)`. Route: this is `K_N(T_N)` (F6, `K_eval_Tpow`, already
proved), with `Carlitz.K` unfolded as a product and `Polynomial.eval_prod`. -/
theorem D_eq_prod_range (N : ℕ) :
    Carlitz.D (Fq := Fq) N = ∏ j ∈ Finset.range N, (Carlitz.Tpow Fq N - Carlitz.Tpow Fq j) := by
  rw [← K_eval_Tpow N]
  simp [Carlitz.K, Polynomial.eval_prod, Carlitz.Tpow, Carlitz.q]

/-- L2.S4e-2a. Over `AdjoinRoot π` (a finite field), `π` splits as the Frobenius orbit of its root:
`π = Π_{j<N} (Y − λ^{q^j})`. Route: the `λ^{q^j}` are roots (apply `x ↦ x^q`, which fixes the
coefficients); they are distinct for `j < N`, since `λ` generates a field of degree `N`; compare
degrees and leading coefficients. -/
theorem map_eq_prod_orbit (N : ℕ) (hN : 1 ≤ N) {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π)
    (hd : π.natDegree = N) :
    π.map (algebraMap Fq (AdjoinRoot π)) =
      ∏ j ∈ Finset.range N, (X - C (AdjoinRoot.root π ^ (Fintype.card Fq ^ j))) := by
  classical
  haveI : Fact (Irreducible π) := ⟨hi⟩
  set q := Fintype.card Fq with hq
  set r : AdjoinRoot π := AdjoinRoot.root π with hr
  have hq0 : q ≠ 0 := Fintype.card_ne_zero
  -- (1) Frobenius: aeval (x^q) π = (aeval x π)^q, so every r^{q^j} is a root.
  have key : ∀ x : AdjoinRoot π, aeval (x ^ q) π = (aeval x π) ^ q := fun x => by
    simpa [FiniteField.coe_frobeniusAlgHom] using
      Polynomial.aeval_algHom_apply (FiniteField.frobeniusAlgHom Fq (AdjoinRoot π)) x π
  have hroot : ∀ j, aeval (r ^ q ^ j) π = 0 := by
    intro j
    induction j with
    | zero => simp [hr, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    | succ j ih => rw [pow_succ, pow_mul, key, ih, zero_pow hq0]
  -- r^{q^N} = r (F1), and r^{q^d} ≠ r for 0 < d < N (F1 again).
  have hmk : ∀ d, AdjoinRoot.mk π (Carlitz.bracket Fq d) = r ^ q ^ d - r := by
    intro d; simp [Carlitz.bracket, Carlitz.q, hr, hq]
  have hfix : r ^ q ^ N = r := by
    have h0 := AdjoinRoot.mk_eq_zero.mpr ((irreducible_dvd_bracket_iff N hN hm hi).mpr (by rw [hd]))
    rw [hmk] at h0; exact sub_eq_zero.mp h0
  have hperiod : ∀ d, 0 < d → d < N → r ^ q ^ d ≠ r := by
    intro d hd0 hdN h
    have hdvd : π ∣ Carlitz.bracket Fq d := by
      rw [← AdjoinRoot.mk_eq_zero, hmk, h, sub_self]
    have := (irreducible_dvd_bracket_iff d hd0 hm hi).mp hdvd
    rw [hd] at this
    exact absurd (Nat.le_of_dvd hd0 this) (by omega)
  -- (2) The orbit elements r^{q^j}, j < N, are distinct.
  have shift : ∀ i j, i < j → j < N → r ^ q ^ i = r ^ q ^ j → False := by
    intro i j hij hjN h
    apply hperiod (N - (j - i)) (by omega) (by omega)
    calc r ^ q ^ (N - (j - i)) = (r ^ q ^ i) ^ q ^ (N - j) := by
          rw [← pow_mul, ← pow_add]; congr 2; omega
      _ = (r ^ q ^ j) ^ q ^ (N - j) := by rw [h]
      _ = r := by rw [← pow_mul, ← pow_add, show j + (N - j) = N by omega, hfix]
  have hinj : Set.InjOn (fun j => r ^ q ^ j) (Finset.range N : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact shift i j h hj hij
    · exact shift j i h hi hij.symm
  -- (3) N distinct roots of a monic polynomial of degree N.
  set f := π.map (algebraMap Fq (AdjoinRoot π)) with hf
  have hf0 : f ≠ 0 := (hm.map _).ne_zero
  have hfdeg : f.natDegree = N := by rw [hf, hm.natDegree_map, hd]
  set S := (Finset.range N).image (fun j => r ^ q ^ j) with hS
  have hScard : S.card = N := by rw [hS, Finset.card_image_of_injOn hinj, Finset.card_range]
  have hSle : S.val ≤ f.roots := by
    rw [Multiset.le_iff_subset S.nodup]
    intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hx)
    rw [mem_roots hf0, IsRoot, hf, eval_map, ← aeval_def]
    exact hroot j
  have hcard : Multiset.card f.roots = f.natDegree := by
    apply le_antisymm (card_roots' f)
    rw [hfdeg, ← hScard]
    exact Multiset.card_le_card hSle
  have hroots : f.roots = S.val :=
    (Multiset.eq_of_le_of_card_le hSle (by rw [hcard, hfdeg, ← hScard]; rfl)).symm
  have hprod : (f.roots.map fun a => X - C a).prod = f :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hm.map _) hcard
  rw [← hprod, hroots, hS, Finset.image_val_of_injOn hinj, Multiset.map_map]
  rfl

/-- L2.S4e-2b. Derivative of a product of linear factors at its first root:
`(Π_{j<N} (Y − rⱼ))′(r₀) = Π_{j=1}^{N−1} (r₀ − rⱼ)` (any commutative ring;
`Polynomial.derivative_prod`). -/
theorem eval_derivative_prod_X_sub_C {R : Type*} [CommRing R] (N : ℕ) (hN : 1 ≤ N) (r : ℕ → R) :
    (derivative (∏ j ∈ Finset.range N, (X - C (r j)))).eval (r 0) =
      ∏ j ∈ Finset.Ico 1 N, (r 0 - r j) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Finset.prod_range_succ', derivative_mul, Finset.prod_Ico_eq_prod_range]
  simp [Polynomial.eval_prod, add_comm]

/-- L2.S4e-2. In the residue field `𝔽_q[θ]/π` (`AdjoinRoot π`, root `λ`) for `π` monic irreducible
of degree `N`: `π′(λ) = Π_{j=1}^{N−1} (λ − λ^{q^j})`. Route: over the finite field `AdjoinRoot π`,
`π = Π_{j<N} (Y − λ^{q^j})` (S4e-2a); differentiate at `Y = λ` (S4e-2b), using
`derivative (π.map f) = (derivative π).map f` and `AdjoinRoot.mk`'s evaluation at `root`. -/
theorem derivative_eval_root (N : ℕ) (hN : 1 ≤ N) {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π)
    (hd : π.natDegree = N) :
    AdjoinRoot.mk π (derivative π) =
      ∏ j ∈ Finset.Ico 1 N, (AdjoinRoot.root π - AdjoinRoot.root π ^ (Fintype.card Fq ^ j)) := by
  have h := eval_derivative_prod_X_sub_C N hN (fun j => AdjoinRoot.root π ^ (Fintype.card Fq ^ j))
  simp only [pow_zero, pow_one] at h
  rw [← map_eq_prod_orbit N hN hm hi hd, Polynomial.derivative_map, Polynomial.eval_map,
    ← Polynomial.aeval_def, AdjoinRoot.aeval_eq] at h
  exact h

/-- L2.S4e(i). `D_N = [N] · U_N` with `U_N = Π_{j=1}^{N−1} (θ^{q^N} − θ^{q^j})`.
Route: S4e-1, then split off `j = 0` (`Tpow 0 = X`) with `Finset.prod_range_succ'`/`Finset.range_eq_Ico`. -/
theorem D_eq_bracket_mul (N : ℕ) (hN : 1 ≤ N) :
    Carlitz.D (Fq := Fq) N = Carlitz.bracket Fq N *
      ∏ j ∈ Finset.Ico 1 N, (Carlitz.Tpow Fq N - Carlitz.Tpow Fq j) := by
  rw [D_eq_prod_range N, Finset.range_eq_Ico, Finset.prod_eq_prod_Ico_succ_bot (by omega)]
  simp [Carlitz.bracket, Carlitz.Tpow, Carlitz.q]

/-- L2.S4e(ii). `U_N ≡ π′ (mod π)` for monic irreducible `π` of degree `N`.
Route: map to `AdjoinRoot π`. There `θ^{q^N} ↦ λ^{q^N} = λ` (F1: `π ∣ [N]`), so `U_N ↦ Π(λ − λ^{q^j})`; conclude by S4e-2 and `AdjoinRoot.mk_eq_mk`. -/
theorem prod_Tpow_sub_modEq_derivative (N : ℕ) (hN : 1 ≤ N) {π : Fq[X]} (hm : π.Monic)
    (hi : Irreducible π) (hd : π.natDegree = N) :
    π ∣ (∏ j ∈ Finset.Ico 1 N, (Carlitz.Tpow Fq N - Carlitz.Tpow Fq j)) - derivative π := by
  have h1 : π ∣ Carlitz.bracket Fq N := (irreducible_dvd_bracket_iff N hN hm hi).mpr (by rw [hd])
  have hT : ∀ j, AdjoinRoot.mk π (Carlitz.Tpow Fq j) =
      AdjoinRoot.root π ^ (Fintype.card Fq ^ j) := by
    intro j; simp [Carlitz.Tpow, Carlitz.q]
  have hN' : AdjoinRoot.root π ^ (Fintype.card Fq ^ N) = AdjoinRoot.root π := by
    have h0 := AdjoinRoot.mk_eq_zero.mpr h1
    simpa [Carlitz.bracket, Carlitz.q, sub_eq_zero] using h0
  rw [← AdjoinRoot.mk_eq_zero, map_sub, map_prod, derivative_eval_root N hN hm hi hd, sub_eq_zero]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_sub, hT, hT, hN']

variable {K : Type*} [Field K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
  [IsScalarTower Fq[X] (RatFunc Fq) K]

/-- Helper for L2.S4a: `a^{p^m} = expand_{p^m} (Frob^m a)` over a field of characteristic `p`. -/
theorem pow_eq_expand (p m : ℕ) [Fact p.Prime] [CharP Fq p] (a : Fq[X]) :
    a ^ (p ^ m) = expand Fq (p ^ m) (a.map (iterateFrobenius Fq p m)) := by
  induction a using Polynomial.induction_on' with
  | add f g hf hg => rw [add_pow_char_pow, hf, hg, Polynomial.map_add, map_add]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    simp [mul_pow, ← pow_mul, iterateFrobenius_def, mul_comm n]

/-- Helper for L2.S4a: `Σ_ℓ a_ℓ^e X^ℓ = 0` (`ℓ < e = p^m`) forces all `a_ℓ = 0`. -/
theorem poly_indep (p m : ℕ) [Fact p.Prime] [CharP Fq p] (a : Fin (p ^ m) → Fq[X])
    (h : ∑ ℓ : Fin (p ^ m), a ℓ ^ (p ^ m) * X ^ (ℓ : ℕ) = 0) : ∀ ℓ, a ℓ = 0 := by
  classical
  intro ℓ0
  have he : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  simp_rw [pow_eq_expand p m] at h
  set A : Fin (p ^ m) → Fq[X] := fun ℓ => (a ℓ).map (iterateFrobenius Fq p m) with hA
  have hcoef : ∀ j, (A ℓ0).coeff j = 0 := by
    intro j
    have h1 := congrArg (fun f => f.coeff (p ^ m * j + ℓ0)) h
    simp only [Polynomial.finsetSum_coeff, coeff_mul_X_pow', coeff_zero] at h1
    rw [Finset.sum_eq_single ℓ0] at h1
    · rw [if_pos (show (ℓ0 : ℕ) ≤ p ^ m * j + ℓ0 by omega), coeff_expand he, if_pos (by rw [show p ^ m * j + ℓ0 - ℓ0 = p ^ m * j by omega]; exact dvd_mul_right _ _)] at h1
      rw [show p ^ m * j + ℓ0 - ℓ0 = p ^ m * j by omega, Nat.mul_div_cancel_left _ he] at h1
      exact h1
    · intro ℓ _ hne
      by_cases h1 : (ℓ : ℕ) ≤ p ^ m * j + ℓ0
      · rw [if_pos h1, coeff_expand he]
        by_cases h2 : p ^ m ∣ p ^ m * j + ℓ0 - ℓ
        · exfalso
          have hmod : (ℓ : ℕ) ≡ p ^ m * j + ℓ0 [MOD p ^ m] := (Nat.modEq_iff_dvd' h1).mpr h2
          have : (ℓ : ℕ) % p ^ m = (ℓ0 : ℕ) % p ^ m := by
            unfold Nat.ModEq at hmod
            rw [hmod, Nat.mul_add_mod]
          rw [Nat.mod_eq_of_lt ℓ.2, Nat.mod_eq_of_lt ℓ0.2] at this
          exact hne (Fin.ext this)
        · rw [if_neg h2]
      · rw [if_neg h1]
    · intro hnot; exact absurd (Finset.mem_univ ℓ0) hnot
  have : A ℓ0 = 0 := Polynomial.ext fun j => by simpa using hcoef j
  exact (Polynomial.map_injective _ (iterateFrobenius Fq p m).injective) (by simpa [hA] using this)

/-- Helper for L2.S4a: the same over `𝔽_q(θ)`. -/
theorem ratfunc_indep (p m : ℕ) [Fact p.Prime] [CharP Fq p] (β : Fin (p ^ m) → RatFunc Fq)
    (h : ∑ ℓ : Fin (p ^ m), β ℓ ^ (p ^ m) * (RatFunc.X : RatFunc Fq) ^ (ℓ : ℕ) = 0) :
    ∀ ℓ, β ℓ = 0 := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors Fq[X])
    (Finset.univ : Finset (Fin (p ^ m))) β
  choose a ha using fun ℓ => hb ℓ (Finset.mem_univ ℓ)
  have hb0 : algebraMap Fq[X] (RatFunc Fq) (b : Fq[X]) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (nonZeroDivisors.ne_zero b.2)
  have hsum : ∑ ℓ : Fin (p ^ m), a ℓ ^ (p ^ m) * X ^ (ℓ : ℕ) = 0 := by
    apply IsFractionRing.injective Fq[X] (RatFunc Fq)
    rw [map_sum, map_zero]
    have : ∀ ℓ : Fin (p ^ m), algebraMap Fq[X] (RatFunc Fq) (a ℓ ^ (p ^ m) * X ^ (ℓ : ℕ)) =
        algebraMap Fq[X] (RatFunc Fq) (b : Fq[X]) ^ (p ^ m) *
          (β ℓ ^ (p ^ m) * (RatFunc.X : RatFunc Fq) ^ (ℓ : ℕ)) := by
      intro ℓ
      rw [map_mul, map_pow, map_pow, ha ℓ, Algebra.smul_def, mul_pow, RatFunc.algebraMap_X]
      ring
    simp_rw [this]
    rw [← Finset.mul_sum, h, mul_zero]
  intro ℓ
  have haℓ := poly_indep p m a hsum ℓ
  have := ha ℓ
  rw [haℓ, map_zero, Algebra.smul_def] at this
  exact (mul_eq_zero.mp this.symm).resolve_left hb0

/-- Helper for L2.S4a: every polynomial is `Σ_ℓ b_ℓ^e X^ℓ` (`𝔽_q` perfect). -/
theorem poly_span (p m : ℕ) [Fact p.Prime] [CharP Fq p] (a : Fq[X]) :
    ∃ b : Fin (p ^ m) → Fq[X], a = ∑ ℓ : Fin (p ^ m), b ℓ ^ (p ^ m) * X ^ (ℓ : ℕ) := by
  classical
  have he : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have hsurj : Function.Surjective (iterateFrobenius Fq p m) :=
    Finite.injective_iff_surjective.mp (iterateFrobenius Fq p m).injective
  induction a using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨b1, h1⟩ := hf
    obtain ⟨b2, h2⟩ := hg
    refine ⟨b1 + b2, ?_⟩
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Pi.add_apply, add_pow_char_pow]; ring
  | monomial n c =>
    obtain ⟨c', hc'⟩ := hsurj c
    refine ⟨Pi.single ⟨n % p ^ m, Nat.mod_lt _ he⟩ (monomial (n / p ^ m) c'), ?_⟩
    rw [Finset.sum_eq_single ⟨n % p ^ m, Nat.mod_lt _ he⟩]
    · have hc : c' ^ (p ^ m) = c := by simpa [iterateFrobenius_def] using hc'
      rw [Pi.single_eq_same, monomial_pow, hc, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial,
        mul_assoc, ← pow_add]
      congr 2
      rw [mul_comm]
      exact (Nat.div_add_mod n (p ^ m)).symm
    · intro ℓ _ hne
      rw [Pi.single_eq_of_ne hne]
      simp [(Fact.out : p.Prime).ne_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Helper for L2.S4a: every rational function is `Σ_ℓ β_ℓ^e X^ℓ`. -/
theorem ratfunc_span (p m : ℕ) [Fact p.Prime] [CharP Fq p] (x : RatFunc Fq) :
    ∃ β : Fin (p ^ m) → RatFunc Fq,
      x = ∑ ℓ : Fin (p ^ m), β ℓ ^ (p ^ m) * (RatFunc.X : RatFunc Fq) ^ (ℓ : ℕ) := by
  classical
  have he : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Fq[X]) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hb0' : algebraMap Fq[X] (RatFunc Fq) b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb0
  obtain ⟨c, hc⟩ := poly_span (Fq := Fq) p m (a * b ^ (p ^ m - 1))
  refine ⟨fun ℓ => algebraMap Fq[X] (RatFunc Fq) (c ℓ) / algebraMap Fq[X] (RatFunc Fq) b, ?_⟩
  have h1 : algebraMap Fq[X] (RatFunc Fq) (a * b ^ (p ^ m - 1)) =
      ∑ ℓ : Fin (p ^ m), algebraMap Fq[X] (RatFunc Fq) (c ℓ) ^ (p ^ m) *
        (RatFunc.X : RatFunc Fq) ^ (ℓ : ℕ) := by
    rw [hc, map_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [map_mul, map_pow, map_pow, RatFunc.algebraMap_X]
  have h2 : (∑ ℓ : Fin (p ^ m), (algebraMap Fq[X] (RatFunc Fq) (c ℓ) /
      algebraMap Fq[X] (RatFunc Fq) b) ^ (p ^ m) * (RatFunc.X : RatFunc Fq) ^ (ℓ : ℕ)) =
      (∑ ℓ : Fin (p ^ m), algebraMap Fq[X] (RatFunc Fq) (c ℓ) ^ (p ^ m) *
        (RatFunc.X : RatFunc Fq) ^ (ℓ : ℕ)) / algebraMap Fq[X] (RatFunc Fq) b ^ (p ^ m) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [div_pow]; ring
  rw [h2, ← h1, map_mul, map_pow]
  have : algebraMap Fq[X] (RatFunc Fq) b ^ (p ^ m) =
      algebraMap Fq[X] (RatFunc Fq) b * algebraMap Fq[X] (RatFunc Fq) b ^ (p ^ m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel he]
  rw [this]
  have h3 : algebraMap Fq[X] (RatFunc Fq) b ^ (p ^ m - 1) ≠ 0 := pow_ne_zero _ hb0'
  field_simp

/-- L2.S4a. For `K/k` finite separable of characteristic `p`, the powers `1, θ, …, θ^{e−1}`
(`e = p^m`) form a basis of `K` over its subfield `K^e` of `e`-th powers. -/
theorem theta_pow_basis_over_pow [FiniteDimensional (RatFunc Fq) K]
    [Algebra.IsSeparable (RatFunc Fq) K] (p m : ℕ) [Fact p.Prime] [CharP K p] :
    LinearIndependent (iterateFrobenius K p m).fieldRange
        (fun ℓ : Fin (p ^ m) => (algebraMap (RatFunc Fq) K RatFunc.X) ^ (ℓ : ℕ)) ∧
      Submodule.span (iterateFrobenius K p m).fieldRange
        (Set.range (fun ℓ : Fin (p ^ m) => (algebraMap (RatFunc Fq) K RatFunc.X) ^ (ℓ : ℕ))) = ⊤ := by
  classical
  haveI : CharP K p := inferInstance
  haveI hCk : CharP (RatFunc Fq) p :=
    (RingHom.charP_iff (algebraMap (RatFunc Fq) K) (algebraMap (RatFunc Fq) K).injective p).mpr ‹_›
  haveI hCFq : CharP Fq p :=
    (RingHom.charP_iff (algebraMap Fq (RatFunc Fq)) (algebraMap Fq (RatFunc Fq)).injective p).mpr hCk
  haveI : ExpChar (RatFunc Fq) p := ExpChar.prime (Fact.out)
  set k := RatFunc Fq with hk
  set θ : K := algebraMap k K RatFunc.X with hθ
  set Fr := (iterateFrobenius K p m).fieldRange with hFr
  set b := Module.finBasis k K with hb
  -- k-span and k-independence of the `e`-th powers of a basis
  have hspan : Submodule.span k (Set.range (fun i => b i ^ p ^ m)) = ⊤ :=
    Field.span_map_pow_expChar_pow_eq_top_of_isSeparable p m b.span_eq
  have hli : LinearIndependent k (fun i => b i ^ p ^ m) :=
    b.linearIndependent.map_pow_expChar_pow_of_isSeparable p m
  have hfrob : ∀ x : K, iterateFrobenius K p m x = x ^ p ^ m := fun x => iterateFrobenius_def p m x ▸ rfl
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro g hg ℓ0
    have hy : ∀ ℓ, ∃ y : K, y ^ p ^ m = (g ℓ : K) := fun ℓ => by
      obtain ⟨y, hy⟩ := (g ℓ).2
      exact ⟨y, by rw [← hfrob]; exact hy⟩
    choose y hy using hy
    set a : Fin (p ^ m) → Fin (Module.finrank k K) → k := fun ℓ i => b.repr (y ℓ) i with ha
    have hyexp : ∀ ℓ, (g ℓ : K) = ∑ i, algebraMap k K (a ℓ i) ^ p ^ m * b i ^ p ^ m := by
      intro ℓ
      rw [← hy ℓ]
      conv_lhs => rw [← b.sum_repr (y ℓ)]
      rw [sum_pow_prime_pow p m]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, mul_pow]
    set γ : Fin (Module.finrank k K) → k := fun i => ∑ ℓ, a ℓ i ^ p ^ m * RatFunc.X ^ (ℓ : ℕ) with hγ
    have hsum0 : ∑ i, γ i • b i ^ p ^ m = 0 := by
      have h1 : ∑ ℓ, (g ℓ : K) * θ ^ (ℓ : ℕ) = 0 := by simpa [Subfield.smul_def] using hg
      rw [← h1]
      have hL : ∀ i, γ i • b i ^ p ^ m =
          ∑ ℓ, algebraMap k K (a ℓ i) ^ p ^ m * b i ^ p ^ m * θ ^ (ℓ : ℕ) := by
        intro i
        simp only [hγ, Algebra.smul_def, map_sum, map_mul, map_pow, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        ring
      rw [Finset.sum_congr rfl fun i _ => hL i]
      simp_rw [hyexp, Finset.sum_mul]
      rw [Finset.sum_comm]
    have hγ0 := Fintype.linearIndependent_iff.mp hli γ hsum0
    have ha0 : ∀ i ℓ, a ℓ i = 0 := fun i ℓ => by
      have := ratfunc_indep p m (fun ℓ => a ℓ i) (hγ0 i)
      exact this ℓ
    have hy0 : y ℓ0 = 0 := by
      have hrepr : b.repr (y ℓ0) = 0 := by
        ext i
        simpa [ha] using ha0 i ℓ0
      exact (LinearEquiv.map_eq_zero_iff _).mp hrepr
    apply Subtype.ext
    rw [← hy ℓ0, hy0]
    simp [(Fact.out : p.Prime).ne_zero]
  · rw [eq_top_iff]
    intro z _
    have hz : z ∈ Submodule.span k (Set.range (fun i => b i ^ p ^ m)) := by rw [hspan]; trivial
    obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hz
    have hβ : ∀ i, ∃ β : Fin (p ^ m) → k,
        α i = ∑ ℓ : Fin (p ^ m), β ℓ ^ p ^ m * RatFunc.X ^ (ℓ : ℕ) := fun i => ratfunc_span p m (α i)
    choose β hβ using hβ
    rw [← hα]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [hβ i, Finset.sum_smul]
    refine Submodule.sum_mem _ fun ℓ _ => ?_
    have hmem : (algebraMap k K (β i ℓ) * b i) ^ p ^ m ∈ Fr := ⟨algebraMap k K (β i ℓ) * b i, hfrob _⟩
    have : (β i ℓ ^ p ^ m * RatFunc.X ^ (ℓ : ℕ)) • b i ^ p ^ m =
        (⟨_, hmem⟩ : Fr) • θ ^ (ℓ : ℕ) := by
      rw [Algebra.smul_def, map_mul, map_pow, map_pow]
      show _ = (algebraMap k K (β i ℓ) * b i) ^ p ^ m * θ ^ (ℓ : ℕ)
      rw [mul_pow]; ring
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨ℓ, rfl⟩)

/-- `x ∈ K` lies in the maximal ideal of the localization of `O_K` at `P`. -/
def InPrime (P : Ideal (integralClosure Fq[X] K)) (x : K) : Prop :=
  ∃ a b : integralClosure Fq[X] K, a ∈ P ∧ b ∉ P ∧ (b : K) * x = a

/-- L2.S4c. **Valuations of `e`-th powers jump by `e`.** In the Dedekind domain `O_K`, let
`T ∈ P ∖ P²`. If `x^e` lies in the maximal ideal at `P`, then `x^e / T^e` is integral at `P`. -/
theorem integralAt_pow_div_of_inPrime [IsDedekindDomain (integralClosure Fq[X] K)]
    [IsFractionRing (integralClosure Fq[X] K) K]
    (p m : ℕ) [Fact p.Prime] (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime] (hP : P ≠ ⊥)
    (T : integralClosure Fq[X] K) (hT : T ∈ P) (hT2 : T ∉ P ^ 2) (x : K)
    (hx : InPrime P (x ^ (p ^ m))) :
    IntegralAt P (x ^ (p ^ m) / (T : K) ^ (p ^ m)) := by
  classical
  obtain ⟨a, b, haP, hbP, hbx⟩ := hx
  set e := p ^ m with he
  have he0 : 0 < e := pow_pos (Fact.out : p.Prime).pos m
  -- `y = b x` is integral over `𝔽_q[θ]`
  have hyint : IsIntegral Fq[X] (↑b * x : K) := by
    refine IsIntegral.of_pow he0 ?_
    have : (↑b * x : K) ^ e = (↑b : K) ^ (e - 1) * (a : K) := by
      rw [← hbx, mul_pow]
      obtain ⟨e', he'⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      rw [he', Nat.add_sub_cancel, pow_succ]; ring
    rw [this]
    exact (b.2.pow _).mul a.2
  set y : integralClosure Fq[X] K := ⟨↑b * x, hyint⟩ with hy
  have hyK : (y : K) = ↑b * x := rfl
  have hye : y ^ e = b ^ (e - 1) * a := by
    apply Subtype.ext
    push_cast
    rw [hyK, ← hbx, mul_pow]
    obtain ⟨e', he'⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    rw [he', Nat.add_sub_cancel, pow_succ]; ring
  have hyP : y ∈ P := ‹P.IsPrime›.mem_of_pow_mem e (by rw [hye]; exact P.mul_mem_left _ haP)
  let v : IsDedekindDomain.HeightOneSpectrum (integralClosure Fq[X] K) := ⟨P, ‹_›, hP⟩
  -- valuations
  have hvy : v.intValuation y ≤ WithZero.exp (M := ℤ) (-(1 : ℕ)) := by
    rw [v.intValuation_le_pow_iff_dvd y 1, pow_one]
    exact (Ideal.dvd_span_singleton).mpr hyP
  have hvb : v.intValuation b = 1 := v.intValuation_eq_one_iff.mpr hbP
  have hvT1 : v.intValuation T ≤ WithZero.exp (M := ℤ) (-(1 : ℕ)) := by
    rw [v.intValuation_le_pow_iff_dvd T 1, pow_one]
    exact (Ideal.dvd_span_singleton).mpr hT
  have hvT2 : ¬ v.intValuation T ≤ WithZero.exp (M := ℤ) (-(2 : ℕ)) := by
    rw [v.intValuation_le_pow_iff_dvd T 2, Ideal.dvd_span_singleton]
    exact hT2
  have hvT : v.intValuation T = WithZero.exp (M := ℤ) (-(1 : ℕ)) := by
    have hne : v.intValuation T ≠ 0 := fun h => hvT2 (by rw [h]; exact zero_le')
    have hk := WithZero.exp_log hne
    rw [← hk] at hvT1 hvT2 ⊢
    have h1 := WithZero.exp_le_exp.mp hvT1
    have h2 : ¬ WithZero.log (v.intValuation T) ≤ -(2 : ℕ) := fun h => hvT2 (WithZero.exp_le_exp.mpr h)
    have : WithZero.log (v.intValuation T) = -(1 : ℕ) := by push_cast at h1 h2 ⊢; omega
    rw [this]
  -- the element `z = y / (b T)` of the fraction field
  let F := FractionRing (integralClosure Fq[X] K)
  have hb0 : b ≠ 0 := fun h => hbP (h ▸ P.zero_mem)
  have hT0 : T ≠ 0 := fun h => hT2 (h ▸ (P ^ 2).zero_mem)
  have hbTne : (algebraMap (integralClosure Fq[X] K) F (b * T)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (integralClosure Fq[X] K) F)).mpr (mul_ne_zero hb0 hT0)
  let z : F := algebraMap (integralClosure Fq[X] K) F y /
    algebraMap (integralClosure Fq[X] K) F (b * T)
  have hexp_pos : (0 : WithZero (Multiplicative ℤ)) < WithZero.exp (M := ℤ) (-(1 : ℕ)) :=
    zero_lt_iff.mpr WithZero.exp_ne_zero
  have hvz : v.valuation F z ≤ 1 := by
    simp only [z, Valuation.map_div, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      map_mul, hvb, one_mul, hvT]
    exact (div_le_one₀ hexp_pos).mpr hvy
  have hvze : v.valuation F (z ^ e) ≤ 1 := by
    rw [map_pow]; exact pow_le_one₀ zero_le' hvz
  obtain ⟨n, d, hnd⟩ := v.exists_primeCompl_mul_eq_of_integer (K := F) (z ^ e) hvze
  let ι : F →+* K := IsFractionRing.lift (A := integralClosure Fq[X] K) (K := F)
    (g := algebraMap (integralClosure Fq[X] K) K) (fun a b h => Subtype.ext h)
  have hι : ∀ r : integralClosure Fq[X] K,
      ι (algebraMap (integralClosure Fq[X] K) F r) = (r : K) := fun r =>
    IsFractionRing.lift_algebraMap (A := integralClosure Fq[X] K) (K := F)
      (g := algebraMap (integralClosure Fq[X] K) K) (fun a b h => Subtype.ext h) r
  have hbK : (b : K) ≠ 0 := fun h => hb0 (Subtype.ext h)
  have hTK : (T : K) ≠ 0 := fun h => hT0 (Subtype.ext h)
  have hιz : ι z = x / (T : K) := by
    simp only [z, map_div₀, hι]
    push_cast
    rw [hyK]
    field_simp
  refine ⟨n, d, d.2, ?_⟩
  have h1 := congrArg ι hnd
  rw [map_mul, map_pow, hιz, hι, hι] at h1
  calc (d : K) * (x ^ e / (T : K) ^ e) = (x / (T : K)) ^ e * (d : K) := by rw [div_pow]; ring
    _ = n := h1

/-- L2.S4d-0. Closure: integrality at `P` is closed under `+`, `*` and negation, and the
maximal-ideal predicate absorbs integral multiples. -/
theorem integralAt_add {P : Ideal (integralClosure Fq[X] K)} [P.IsPrime] {x y : K}
    (hx : IntegralAt P x) (hy : IntegralAt P y) : IntegralAt P (x + y) := by
  obtain ⟨a, b, hb, hbx⟩ := hx
  obtain ⟨c, d, hd, hdy⟩ := hy
  refine ⟨d * a + b * c, b * d, fun h => ?_, ?_⟩
  · rcases ‹P.IsPrime›.mem_or_mem h with h | h <;> contradiction
  · push_cast
    linear_combination (d : K) * hbx + (b : K) * hdy

theorem integralAt_mul {P : Ideal (integralClosure Fq[X] K)} [P.IsPrime] {x y : K}
    (hx : IntegralAt P x) (hy : IntegralAt P y) : IntegralAt P (x * y) := by
  obtain ⟨a, b, hb, hbx⟩ := hx
  obtain ⟨c, d, hd, hdy⟩ := hy
  refine ⟨a * c, b * d, fun h => ?_, ?_⟩
  · rcases ‹P.IsPrime›.mem_or_mem h with h | h <;> contradiction
  · push_cast
    rw [← hbx, ← hdy]; ring

theorem inPrime_add {P : Ideal (integralClosure Fq[X] K)} [P.IsPrime] {x y : K}
    (hx : InPrime P x) (hy : InPrime P y) : InPrime P (x + y) := by
  obtain ⟨a, b, ha, hb, hbx⟩ := hx
  obtain ⟨c, d, hc, hd, hdy⟩ := hy
  refine ⟨d * a + b * c, b * d, P.add_mem (P.mul_mem_left _ ha) (P.mul_mem_left _ hc), fun h => ?_, ?_⟩
  · rcases ‹P.IsPrime›.mem_or_mem h with h | h <;> contradiction
  · push_cast
    linear_combination (d : K) * hbx + (b : K) * hdy

theorem inPrime_mul_left {P : Ideal (integralClosure Fq[X] K)} [P.IsPrime] {x y : K}
    (hx : IntegralAt P x) (hy : InPrime P y) : InPrime P (x * y) := by
  obtain ⟨a, b, hb, hbx⟩ := hx
  obtain ⟨c, d, hc, hd, hdy⟩ := hy
  refine ⟨a * c, b * d, P.mul_mem_left _ hc, fun h => ?_, ?_⟩
  · rcases ‹P.IsPrime›.mem_or_mem h with h | h <;> contradiction
  · push_cast
    rw [← hbx, ← hdy]; ring

/-- Helper for L2.S4d: `0` lies in the maximal ideal at `P`. -/
theorem inPrime_zero {P : Ideal (integralClosure Fq[X] K)} [P.IsPrime] : InPrime P (0 : K) :=
  ⟨0, 1, P.zero_mem, (Ideal.IsPrime.ne_top ‹_›) ∘ (Ideal.eq_top_iff_one P).mpr ∘ id, by simp⟩

/-- Helper for L2.S4d: the maximal-ideal predicate is closed under negation. -/
theorem inPrime_neg {P : Ideal (integralClosure Fq[X] K)} [P.IsPrime] {x : K}
    (hx : InPrime P x) : InPrime P (-x) := by
  obtain ⟨a, b, ha, hb, h⟩ := hx
  exact ⟨-a, b, P.neg_mem ha, hb, by push_cast; rw [mul_neg, h]⟩

/-- Helper for L2.S4d: `1` is integral at `P`. -/
theorem integralAt_one {P : Ideal (integralClosure Fq[X] K)} [P.IsPrime] : IntegralAt P (1 : K) :=
  ⟨1, 1, fun h => (Ideal.IsPrime.ne_top ‹P.IsPrime›) ((Ideal.eq_top_iff_one P).mpr h), by simp⟩

/-- Helper for L2.S4d: integrality at `P` is closed under powers. -/
theorem integralAt_pow {P : Ideal (integralClosure Fq[X] K)} [P.IsPrime] {x : K}
    (hx : IntegralAt P x) (n : ℕ) : IntegralAt P (x ^ n) := by
  induction n with
  | zero => simpa using integralAt_one (P := P)
  | succ n ih => rw [pow_succ]; exact integralAt_mul ih hx

/-- L2.S4d. **Frobenius congruence.** Let `σ` be a Frobenius at `P`, extended to elements integral
at `P`. Then for integral `γ_ν, b_ν`,
`Σ_ν γ_ν^e b_ν^{q^N} ≡ Σ_ν γ_ν^e σ(b_ν)` modulo the maximal ideal at `P`. -/
theorem frobenius_congr {P : Ideal (integralClosure Fq[X] K)} [P.IsPrime]
    (σ : K ≃ₐ[RatFunc Fq] K) (N e : ℕ)
    (hfrob : ∀ y : K, IntegralAt P y → InPrime P (σ y - y ^ (Fintype.card Fq ^ N)))
    {r : ℕ} (γ b : Fin r → K) (hγ : ∀ ν, IntegralAt P (γ ν)) (hb : ∀ ν, IntegralAt P (b ν)) :
    InPrime P (∑ ν, γ ν ^ e * b ν ^ (Fintype.card Fq ^ N) - ∑ ν, γ ν ^ e * σ (b ν)) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_induction _ (InPrime P) (fun x y hx hy => inPrime_add hx hy)
    inPrime_zero ?_
  intro ν _
  rw [← mul_sub, ← neg_sub, mul_neg]
  exact inPrime_neg (inPrime_mul_left (integralAt_pow (hγ ν) e) (hfrob _ (hb ν)))

/-- E12a. **Galois splitting of a tensor product.** For a finite Galois extension `E/F` and a field
`M ⊇ E`: if `Σ_ν σ(x_ν) y_ν = 0` for every `σ ∈ Gal(E/F)`, then `Σ_ν x_ν ⊗ y_ν = 0` in `E ⊗_F M`.
(The map `x ⊗ y ↦ (σ(x)·y)_σ` is an isomorphism `E ⊗_F M ≅ ∏_σ M`, because `E/F` is separable and
every `F`-embedding `E → M` factors through some `σ`, by normality.)
Concrete route:
1. `b := Module.finBasis F E`. Then `x ⊗ y = Σ_i b_i ⊗ (b.repr x i • y)`, so
   `Σ_ν x_ν ⊗ y_ν = Σ_i b_i ⊗ m_i` with `m_i = Σ_ν b.repr x_ν i • y_ν`.
2. The hypothesis is `A *ᵥ m = 0` for the square matrix `A σ i = algebraMap E M (σ (b i))`
   (`IsGalois.card_aut_eq_finrank`; reindex with `Fintype.equivFinOfCardEq`).
3. The rows of `A` are independent: `Σ_σ c_σ A σ i = 0 ∀ i` gives `Σ_σ c_σ (σ as an F-algebra map E → M) = 0`,
   so `c = 0` by `linearIndependent_toLinearMap F E M`. Hence `A` is invertible, `m = 0`, and the
   tensor is `0`. -/
theorem tensor_eq_zero_of_forall_galois {F E M : Type*} [Field F] [Field E] [Field M]
    [Algebra F E] [Algebra F M] [Algebra E M] [IsScalarTower F E M] [FiniteDimensional F E]
    [IsGalois F E] {r : ℕ} (x : Fin r → E) (y : Fin r → M)
    (h : ∀ σ : E ≃ₐ[F] E, ∑ ν, algebraMap E M (σ (x ν)) * y ν = 0) :
    (∑ ν, x ν ⊗ₜ[F] y ν : TensorProduct F E M) = 0 := by
  classical
  let n := Module.finrank F E
  let b := Module.finBasis F E
  let e : (E ≃ₐ[F] E) ≃ Fin n := by
    haveI : Fintype (E ≃ₐ[F] E) := Fintype.ofFinite _
    exact Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card]; exact IsGalois.card_aut_eq_finrank F E)
  let m : Fin n → M := fun i => ∑ ν, b.repr (x ν) i • y ν
  -- Step 1: rewrite the tensor in the basis `b`.
  have hsum : (∑ ν, x ν ⊗ₜ[F] y ν : TensorProduct F E M) = ∑ i, b i ⊗ₜ[F] m i := by
    simp only [m, TensorProduct.tmul_sum, TensorProduct.tmul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => ?_
    conv_lhs => rw [← b.sum_repr (x ν)]
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.smul_tmul']
  -- Step 2: the hypothesis says `A *ᵥ m = 0`.
  let A : Matrix (Fin n) (Fin n) M := fun a i => algebraMap E M ((e.symm a) (b i))
  have hσ : ∀ (σ : E ≃ₐ[F] E) (z : E),
      algebraMap E M (σ z) = ∑ i, b.repr z i • algebraMap E M (σ (b i)) := by
    intro σ z
    conv_lhs => rw [← b.sum_repr z]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    exact map_smul (IsScalarTower.toAlgHom F E M) (b.repr z i) (σ (b i))
  have hA : A.mulVec m = 0 := by
    funext a
    have h0 := h (e.symm a)
    simp only [Matrix.mulVec, dotProduct, A, m, Finset.mul_sum, Pi.zero_apply]
    rw [Finset.sum_comm]
    rw [← h0]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [hσ (e.symm a) (x ν), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, mul_smul_comm]
  -- Step 3: the rows of `A` are independent (Dedekind), so `A` is a unit.
  have hrows : LinearIndependent M A.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    let φ : (E ≃ₐ[F] E) → (E →ₐ[F] M) := fun σ => (IsScalarTower.toAlgHom F E M).comp σ.toAlgHom
    have hφ : Function.Injective φ := by
      intro σ τ hστ
      ext z
      have := congrArg (fun f : E →ₐ[F] M => f z) hστ
      exact (algebraMap E M).injective this
    have hind := (linearIndependent_toLinearMap F E M).comp φ hφ
    rw [Fintype.linearIndependent_iff] at hind
    have key : ∑ σ, c (e σ) • (AlgHom.toLinearMap (φ σ)) = 0 := by
      apply LinearMap.ext
      intro z
      have hcol : ∀ i, ∑ a', c a' * A a' i = 0 := fun i => by
        have := congrFun hc i
        simpa [Matrix.row, Finset.sum_apply] using this
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
        LinearMap.zero_apply, φ, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
        AlgEquiv.coe_algHom, smul_eq_mul]
      rw [← e.symm.sum_comp]
      simp only [Equiv.apply_symm_apply]
      calc ∑ a', c a' * algebraMap E M ((e.symm a') z)
          = ∑ a', c a' * ∑ i, b.repr z i • algebraMap E M ((e.symm a') (b i)) := by
            simp only [← hσ]
        _ = ∑ i, b.repr z i • ∑ a', c a' * A a' i := by
            simp only [Finset.mul_sum, Finset.smul_sum, A]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a' _ => ?_
            rw [mul_smul_comm]
        _ = 0 := by simp [hcol]
    have := hind (fun σ => c (e σ)) key (e.symm a)
    simpa using this
  have hunit : IsUnit A := Matrix.linearIndependent_row_iff_isUnit.mp hrows
  have hm : m = 0 := Matrix.mulVec_injective_iff_isUnit.mpr hunit (by rw [hA, Matrix.mulVec_zero])
  rw [hsum]
  simp [hm]

/-- Helper for L2.S2: `kₑ ⊆ K^e`. -/
theorem kPow_le_fieldRange (p m : ℕ) [Fact p.Prime] [CharP K p] :
    kPow Fq K p m ≤ (iterateFrobenius K p m).fieldRange := by
  rintro _ ⟨a, rfl⟩
  exact ⟨algebraMap (RatFunc Fq) K a, rfl⟩

/-- L2.S2. **Galois splitting, normalized.** Let `K/k` be finite Galois and `e = p^m`. Write
`a_ν = Σ_{ℓ<e} c_{νℓ} θ^ℓ` with `c_{νℓ} ∈ K^e` (S4a). If `Σ_ν c_{νℓ} σ(b_ν) = 0` for every `ℓ` and
every `σ ∈ Gal(K/k)`, then `Σ_ν a_ν ⊗ b_ν = 0` in `K ⊗_{kₑ} K`.
(Transport of `K ⊗_k L ≅ ∏_σ L` for separable `K/k`, applied with `L = K^{1/e}` and then the
`e`-th power isomorphism.)
Split: `Σ a ⊗ b = Σ_ℓ (θ^ℓ ⊗ 1)·Σ_ν (c_{νℓ} ⊗ b_ν)`, with `K^e ⊗_{kₑ} K ↪ K ⊗_{kₑ} K`
(flat over a field). `K^e/kₑ` is Galois, being Frobenius-isomorphic to `K/k`; its automorphisms are the
restrictions of `σ ∈ Gal(K/k)`. Apply E12a with `E = K^e`, `F = kₑ`, `M = K`, using `σ⁻¹` to match the
hypothesis. -/
theorem tensor_eq_zero_of_galois [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (p m : ℕ) [Fact p.Prime] [CharP K p] {r : ℕ} (a b : Fin r → K)
    (c : Fin r → Fin (p ^ m) → K) (hc : ∀ ν ℓ, c ν ℓ ∈ (iterateFrobenius K p m).fieldRange)
    (ha : ∀ ν, a ν = ∑ ℓ, c ν ℓ * (algebraMap (RatFunc Fq) K RatFunc.X) ^ (ℓ : ℕ))
    (hσ : ∀ (ℓ : Fin (p ^ m)) (σ : K ≃ₐ[RatFunc Fq] K), ∑ ν, c ν ℓ * σ (b ν) = 0) :
    (∑ ν, a ν ⊗ₜ[kPow Fq K p m] b ν : TensorProduct (kPow Fq K p m) K K) = 0 := by
  classical
  set E : Subfield K := (iterateFrobenius K p m).fieldRange with hE
  set F : Subfield K := kPow Fq K p m with hF
  have hle : F ≤ E := kPow_le_fieldRange p m
  letI algFE : Algebra F E := (Subfield.inclusion hle).toAlgebra
  haveI : IsScalarTower F E K := ⟨fun x y z => by
    show ((Subfield.inclusion hle x * y : E) : K) * z = (x : K) * ((y : K) * z)
    have : ((Subfield.inclusion hle x * y : E) : K) = (x : K) * (y : K) := rfl
    rw [this, mul_assoc]⟩
  have hinj : Function.Injective (iterateFrobenius K p m) := (iterateFrobenius K p m).injective
  let φ : K ≃+* E := RingEquiv.ofBijective (iterateFrobenius K p m).rangeRestrict
    ⟨fun x y h => hinj (congrArg Subtype.val h), (iterateFrobenius K p m).rangeRestrict_surjective⟩
  have hφ : ∀ x, ((φ x : E) : K) = x ^ p ^ m := fun x => by
    show iterateFrobenius K p m x = _
    exact iterateFrobenius_def p m x
  let k := RatFunc Fq
  let ψ : k ≃+* F := RingEquiv.ofBijective
    (((iterateFrobenius K p m).comp (algebraMap k K)).rangeRestrict)
    ⟨fun x y h => (algebraMap k K).injective (hinj (congrArg Subtype.val h)),
     ((iterateFrobenius K p m).comp (algebraMap k K)).rangeRestrict_surjective⟩
  have hcomp : (algebraMap F E).comp (ψ : k →+* F) = (φ : K →+* E).comp (algebraMap k K) := by
    ext x
    rfl
  haveI hGal : IsGalois F E := IsGalois.of_equiv_equiv (F := k) (E := K) hcomp
  haveI hfin : FiniteDimensional F E := by
    let bk := Module.finBasis k K
    refine ⟨⟨Finset.univ.image (fun i => φ (bk i)), ?_⟩⟩
    rw [eq_top_iff]
    rintro y -
    obtain ⟨x, rfl⟩ := φ.surjective y
    rw [← bk.sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    have : φ (bk.repr x i • bk i) = (ψ (bk.repr x i)) • φ (bk i) := by
      rw [Algebra.smul_def, map_mul]
      apply Subtype.ext
      rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  -- the hypothesis of the Galois splitting
  have hE12 : ∀ ℓ : Fin (p ^ m),
      (∑ ν, (⟨c ν ℓ, hc ν ℓ⟩ : E) ⊗ₜ[F] b ν : TensorProduct F E K) = 0 := by
    intro ℓ
    apply tensor_eq_zero_of_forall_galois
    intro σ'
    let τr : K ≃+* K := (φ.trans σ'.toRingEquiv).trans φ.symm
    have hτ : ∀ y, φ (τr y) = σ' (φ y) := fun y => by simp [τr]
    let τ : K ≃ₐ[k] K := AlgEquiv.ofRingEquiv (f := τr) (fun x => by
      apply φ.injective
      rw [hτ]
      have h1 : φ (algebraMap k K x) = algebraMap F E (ψ x) := by
        have := congrArg (fun f => f x) hcomp
        exact this.symm
      rw [h1, AlgEquiv.commutes])
    have hτy : ∀ y : K, ((σ' (φ y) : E) : K) = (τ y) ^ p ^ m := fun y => by
      rw [← hτ, hφ]; rfl
    have hroot : ∀ ν, ∃ y : K, y ^ p ^ m = c ν ℓ := fun ν => by
      obtain ⟨y, hy⟩ := hc ν ℓ
      exact ⟨y, by rw [← hy]; exact (iterateFrobenius_def p m y).symm⟩
    choose y hy using hroot
    have h0 := hσ ℓ τ.symm
    have h1 : ∀ ν, (algebraMap E K) (σ' (⟨c ν ℓ, hc ν ℓ⟩ : E)) = τ (c ν ℓ) := fun ν => by
      have : (⟨c ν ℓ, hc ν ℓ⟩ : E) = φ (y ν) := by
        apply Subtype.ext
        rw [hφ]; exact (hy ν).symm
      rw [this]
      show ((σ' (φ (y ν)) : E) : K) = _
      rw [hτy, ← hy ν, map_pow]
    simp only [h1]
    have := congrArg τ h0
    rw [map_zero, map_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [map_mul, AlgEquiv.apply_symm_apply]
  -- assemble
  set θ : K := algebraMap k K RatFunc.X with hθ
  have hmap : ∀ ℓ : Fin (p ^ m),
      (∑ ν, (θ ^ (ℓ : ℕ) * c ν ℓ) ⊗ₜ[F] b ν : TensorProduct F K K) = 0 := by
    intro ℓ
    let g : TensorProduct F E K →ₗ[F] TensorProduct F K K :=
      TensorProduct.map ((LinearMap.mulLeft F (θ ^ (ℓ : ℕ))).comp
        (IsScalarTower.toAlgHom F E K).toLinearMap) LinearMap.id
    have := congrArg g (hE12 ℓ)
    rw [map_zero, map_sum] at this
    refine (Finset.sum_congr rfl fun ν _ => ?_).symm.trans this
    rfl
  have : (∑ ν, a ν ⊗ₜ[F] b ν : TensorProduct F K K) =
      ∑ ℓ : Fin (p ^ m), ∑ ν, (θ ^ (ℓ : ℕ) * c ν ℓ) ⊗ₜ[F] b ν := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [ha ν, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [mul_comm]
  rw [this]
  exact Finset.sum_eq_zero fun ℓ _ => hmap ℓ

/-- **E13a, Galois witness.** A nonzero normalized tensor has a nonzero coordinate after
expanding its first factors in the `K^e`-basis and applying some Galois conjugate. -/
theorem exists_galois_witness_of_tensor_ne_zero [FiniteDimensional (RatFunc Fq) K]
    [IsGalois (RatFunc Fq) K] (p m : ℕ) [Fact p.Prime] [CharP K p]
    {r : ℕ} (a b : Fin r → K) (c : Fin r → Fin (p ^ m) → K)
    (hc : ∀ ν ℓ, c ν ℓ ∈ (iterateFrobenius K p m).fieldRange)
    (ha : ∀ ν, a ν = ∑ ℓ, c ν ℓ * (algebraMap (RatFunc Fq) K RatFunc.X) ^ (ℓ : ℕ))
    (hneq : (∑ ν, a ν ⊗ₜ[kPow Fq K p m] b ν : TensorProduct (kPow Fq K p m) K K) ≠ 0) :
    ∃ ℓ : Fin (p ^ m), ∃ σ : K ≃ₐ[RatFunc Fq] K, ∑ ν, c ν ℓ * σ (b ν) ≠ 0 := by
  by_contra h
  push_neg at h
  exact hneq (tensor_eq_zero_of_galois p m a b c hc ha h)

/-- The upper-triangular binomial jet transform cannot kill a nonzero vector: take its last
nonzero coordinate, where the diagonal coefficient is one. -/
theorem exists_nonzero_binomial_jet {e : ℕ} (θ : K) (S : Fin e → K)
    (hS : ∃ ℓ, S ℓ ≠ 0) :
    ∃ h : Fin e, (∑ ℓ : Fin e,
      if h ≤ ℓ then
        (Nat.choose ℓ.val h.val : K) * θ ^ (ℓ.val - h.val) * S ℓ
      else 0) ≠ 0 := by
  classical
  let T : Finset (Fin e) := Finset.univ.filter fun ℓ => S ℓ ≠ 0
  have hT : T.Nonempty := by
    rcases hS with ⟨ℓ, hℓ⟩
    exact ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓ⟩⟩
  let h := T.max' hT
  have hhT : h ∈ T := Finset.max'_mem T hT
  have hSmax : S h ≠ 0 := (Finset.mem_filter.mp hhT).2
  refine ⟨h, ?_⟩
  let f : Fin e → K := fun ℓ =>
    if h ≤ ℓ then
      (Nat.choose ℓ.val h.val : K) * θ ^ (ℓ.val - h.val) * S ℓ
    else 0
  have hterm : ∀ ℓ, ℓ ≠ h → f ℓ = 0 := by
    intro ℓ hℓh
    by_cases hle : h ≤ ℓ
    · have hSzero : S ℓ = 0 := by
        by_contra hnonzero
        have hmem : ℓ ∈ T :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnonzero⟩
        have hmax : ℓ ≤ h := Finset.le_max' T ℓ hmem
        exact (not_le_of_gt (lt_of_le_of_ne hle (Ne.symm hℓh))) hmax
      simp [f, hle, hSzero]
    · simp [f, hle]
  have hsum : ∑ ℓ : Fin e, f ℓ = f h := by
    exact Finset.sum_eq_single_of_mem h (Finset.mem_univ h) (by
      intro ℓ hℓ hℓh
      exact hterm ℓ hℓh)
  have hsumS :
      (∑ ℓ : Fin e,
        if h ≤ ℓ then
          (Nat.choose ℓ.val h.val : K) * θ ^ (ℓ.val - h.val) * S ℓ
        else 0) = S h := by
    calc
      _ = f h := by simpa [f] using hsum
      _ = S h := by simp [f]
  rw [hsumS]
  exact hSmax

/-- **E13a. Nonzero tensor yields a nonzero jet.** Combining normalized Galois splitting with
the invertible triangular binomial transform produces a conjugate and a jet index with
`H_h(σ) ≠ 0`. -/
theorem exists_nonzero_H_of_tensor_ne_zero [FiniteDimensional (RatFunc Fq) K]
    [IsGalois (RatFunc Fq) K] (p m : ℕ) [Fact p.Prime] [CharP K p]
    {r : ℕ} (a b : Fin r → K) (c : Fin r → Fin (p ^ m) → K)
    (hc : ∀ ν ℓ, c ν ℓ ∈ (iterateFrobenius K p m).fieldRange)
    (ha : ∀ ν, a ν = ∑ ℓ, c ν ℓ * (algebraMap (RatFunc Fq) K RatFunc.X) ^ (ℓ : ℕ))
    (hneq : (∑ ν, a ν ⊗ₜ[kPow Fq K p m] b ν : TensorProduct (kPow Fq K p m) K K) ≠ 0) :
    ∃ (σ : K ≃ₐ[RatFunc Fq] K) (h : Fin (p ^ m)),
      (∑ ℓ : Fin (p ^ m),
        if h ≤ ℓ then
          (Nat.choose ℓ.val h.val : K) *
            (algebraMap (RatFunc Fq) K RatFunc.X) ^ (ℓ.val - h.val) *
            (∑ ν, c ν ℓ * σ (b ν))
        else 0) ≠ 0 := by
  obtain ⟨ℓ, σ, hℓ⟩ :=
    exists_galois_witness_of_tensor_ne_zero p m a b c hc ha hneq
  let S : Fin (p ^ m) → K := fun j => ∑ ν, c ν j * σ (b ν)
  obtain ⟨h, hh⟩ := exists_nonzero_binomial_jet (algebraMap (RatFunc Fq) K RatFunc.X) S
    ⟨ℓ, hℓ⟩
  exact ⟨σ, h, by simpa [S] using hh⟩

/-- A finite sum of monomials with pairwise distinct exponents is nonzero if one coefficient is
nonzero. -/
theorem polynomial_sum_monomials_ne_zero {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (e : ι → ℕ) (a : ι → K) (he : Set.InjOn e ↑s)
    (ha : ∃ i ∈ s, a i ≠ 0) :
    (∑ i ∈ s, Polynomial.C (a i) * Polynomial.X ^ e i) ≠ 0 := by
  classical
  obtain ⟨i, his, hai⟩ := ha
  have hcoeff :
      (∑ i ∈ s, Polynomial.C (a i) * Polynomial.X ^ e i).coeff (e i) = a i := by
    change (Polynomial.lcoeff K (e i))
      (∑ j ∈ s, Polynomial.C (a j) * Polynomial.X ^ e j) = a i
    rw [map_sum]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hjs hji
      have hne : e j ≠ e i := fun hEq => hji (he hjs his hEq)
      simp
      intro hEq
      exact (hne hEq.symm).elim
    · intro hnot
      exact False.elim (hnot his)
  intro hzero
  have := congrArg (fun f : K[X] => f.coeff (e i)) hzero
  rw [hcoeff, Polynomial.coeff_zero] at this
  exact hai this

/-- E13b's polynomial numerator is nonzero: the exponents `M - p^i` are distinct, and each
selected coefficient is a nonzero signed Frobenius power of its first nonzero jet. -/
theorem collision_polynomial_ne_zero {K : Type*} [Field K] (p M : ℕ) [Fact p.Prime]
    {e : ℕ} (J : Finset ℕ) (H : Fin e → K) (h : ℕ → Fin e) (sign : ℕ → K)
    (hJ : J.Nonempty)
    (hH : ∀ i ∈ J, H (h i) ≠ 0) (hsign : ∀ i ∈ J, sign i ≠ 0)
    (hbound : ∀ i ∈ J, p ^ i ≤ M) :
    (∑ i ∈ J, Polynomial.C (sign i * H (h i) ^ (p ^ i)) *
      Polynomial.X ^ (M - p ^ i) : K[X]) ≠ 0 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hinj : Set.InjOn (fun i => M - p ^ i) ↑J := by
    intro i hi j hj hij
    let x := p ^ i
    let y := p ^ j
    have hbi : x ≤ M := hbound i hi
    have hbj : y ≤ M := hbound j hj
    have hsub : M - x = M - y := hij
    have hxy : x = y := by omega
    have hpow : p ^ i = p ^ j := by simpa [x, y] using hxy
    exact Nat.pow_right_injective hp2 hpow
  apply polynomial_sum_monomials_ne_zero J (fun i => M - p ^ i)
    (fun i => sign i * H (h i) ^ (p ^ i)) hinj
  obtain ⟨i, hi⟩ := hJ
  refine ⟨i, hi, ?_⟩
  exact mul_ne_zero (hsign i hi) (pow_ne_zero _ (hH i hi))

/-- E13b's collision-norm conclusion, abstracting the rational-function extension `K(Z)/k(Z)`.
The hypotheses record the nonzero leading jets, distinct Frobenius exponents, injective
evaluation at `z`, and a nonzero denominator. -/
theorem collision_norm_nonzero {F E K : Type*} [Field F] [Field E] [Field K]
    [DecidableEq ℕ] [Algebra F E] [FiniteDimensional F E] [Algebra K E]
    (z d : E) (hz : Function.Injective (Polynomial.aeval z : K[X] →ₐ[K] E))
    (p M : ℕ) [Fact p.Prime] {e : ℕ} (J : Finset ℕ) (H : Fin e → K)
    (h : ℕ → Fin e) (sign : ℕ → K) (hJ : J.Nonempty)
    (hH : ∀ i ∈ J, H (h i) ≠ 0) (hsign : ∀ i ∈ J, sign i ≠ 0)
    (hbound : ∀ i ∈ J, p ^ i ≤ M) (hd : d ≠ 0) :
    Algebra.norm F (d * Polynomial.aeval z
      (∑ i ∈ J, Polynomial.C (sign i * H (h i) ^ (p ^ i)) *
        Polynomial.X ^ (M - p ^ i))) ≠ 0 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hexp : Set.InjOn (fun i => M - p ^ i) ↑J := by
    intro i hi j hj hij
    let x := p ^ i
    let y := p ^ j
    have hbi : x ≤ M := hbound i hi
    have hbj : y ≤ M := hbound j hj
    have hsub : M - x = M - y := hij
    have hxy : x = y := by omega
    have hpow : p ^ i = p ^ j := by simpa [x, y] using hxy
    exact Nat.pow_right_injective hp2 hpow
  have hcoeff : ∃ i ∈ J, sign i * H (h i) ^ (p ^ i) ≠ 0 := by
    obtain ⟨i, hi⟩ := hJ
    exact ⟨i, hi, mul_ne_zero (hsign i hi) (pow_ne_zero _ (hH i hi))⟩
  have hpoly : (∑ i ∈ J,
      Polynomial.C (sign i * H (h i) ^ (p ^ i)) *
        Polynomial.X ^ (M - p ^ i) : K[X]) ≠ 0 :=
    polynomial_sum_monomials_ne_zero J (fun i => M - p ^ i)
      (fun i => sign i * H (h i) ^ (p ^ i)) hexp hcoeff
  have heval : Polynomial.aeval z
      (∑ i ∈ J,
        Polynomial.C (sign i * H (h i) ^ (p ^ i)) *
          Polynomial.X ^ (M - p ^ i) : K[X]) ≠ 0 := by
    intro hzero
    exact hpoly (hz (by rw [hzero, map_zero]))
  exact Algebra.norm_ne_zero_iff.mpr (mul_ne_zero hd heval)

/-- In a finite field extension, the field norm of a nonzero element is nonzero. -/
theorem algebra_norm_ne_zero_of_ne_zero {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {x : E} (hx : x ≠ 0) : Algebra.norm F x ≠ 0 :=
  Algebra.norm_ne_zero_iff.mpr hx

/-- E13b's norm step in a parameterized form: a finite sum of distinct monomials remains nonzero
after evaluation at a transcendental element, and its norm in any finite field extension remains
nonzero, even after multiplication by a nonzero denominator. -/
theorem norm_eval_distinct_monomials_mul_ne_zero
    {F E K ι : Type*} [Field F] [Field E] [Field K] [DecidableEq ι]
    [Algebra F E] [FiniteDimensional F E] [Algebra K E]
    (z d : E) (hz : Function.Injective (Polynomial.aeval z : K[X] →ₐ[K] E))
    (s : Finset ι) (exponent : ι → ℕ) (coefficient : ι → K)
    (hexponent : Set.InjOn exponent ↑s)
    (hcoeff : ∃ i ∈ s, coefficient i ≠ 0) (hd : d ≠ 0) :
    Algebra.norm F
      (d * Polynomial.aeval z (∑ i ∈ s,
        Polynomial.C (coefficient i) * Polynomial.X ^ exponent i)) ≠ 0 := by
  have hpoly : (∑ i ∈ s,
      Polynomial.C (coefficient i) * Polynomial.X ^ exponent i : K[X]) ≠ 0 :=
    polynomial_sum_monomials_ne_zero s exponent coefficient hexponent hcoeff
  have heval :
      Polynomial.aeval z (∑ i ∈ s,
        Polynomial.C (coefficient i) * Polynomial.X ^ exponent i) ≠ 0 := by
    intro hzero
    exact hpoly (hz (by rw [hzero, map_zero]))
  exact algebra_norm_ne_zero_of_ne_zero
    (mul_ne_zero hd heval)

end CarlitzAxSchanuel.Arithmetic

module

public import CarlitzAxSchanuel.MixedRank.Hasse
public import CarlitzAxSchanuel.MixedRank.RankFactorial
public import CarlitzAxSchanuel.Arithmetic.SeparationProof
public import CarlitzAxSchanuel.Arithmetic.RankCondition

@[expose] public section

set_option warningAsError false

/-!
# Rank-`r` local pole algebra for Hasse derivatives

Local pole lemmas for the rank-`r` factorials.
`Urank` is the unit part of `D_{r,N/r}` after removing `T = [N] = θ^{q^N} − θ`;
`hasseNumerator` is defined in `Hasse.lean`.
-/

namespace CarlitzAxSchanuel

open Polynomial CarlitzAxSchanuel.Arithmetic

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- `U_{r,N} = ∏_{1 ≤ i < N/r} (θ^{q^N} − θ^{q^{r i}})`, so that for `r ∣ N`,
`D_{r,N/r} = [N] · U_{r,N}`. -/
noncomputable def Urank (r N : ℕ) : Polynomial Fq :=
  ∏ i ∈ Finset.Ico 1 (N / r),
    (Carlitz.Tpow Fq N - Carlitz.Tpow Fq (r * i))

/-- Factorization `D_{r,N/r} = [N] · U_{r,N}` for `r ∣ N`, `N > 0`. -/
theorem Drank_div_eq_bracket_mul_Urank (r N : ℕ) (hr : 0 < r) (hN : 0 < N) (hdvd : r ∣ N) :
    Drank (Fq := Fq) r (N / r) =
      Carlitz.bracket Fq N * Urank (Fq := Fq) r N := by
  have hNr_pos : 0 < N / r := Nat.div_pos (Nat.le_of_dvd hN hdvd) hr
  have hpowN : qRank (Fq := Fq) r ^ (N / r) = Fintype.card Fq ^ N := by
    change (Fintype.card Fq ^ r) ^ (N / r) = Fintype.card Fq ^ N
    rw [← pow_mul, Nat.mul_div_cancel' hdvd]
  rw [Drank_eq_prod]
  have hring : Finset.range (N / r) = insert 0 (Finset.Ico 1 (N / r)) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    constructor
    · intro hi
      by_cases h0 : i = 0
      · exact Or.inl h0
      · exact Or.inr ⟨by omega, hi⟩
    · rintro (rfl | ⟨h1, hi⟩) <;> omega
  rw [hring, Finset.prod_insert (by simp), Urank]
  congr 1
  · simp only [pow_zero]
    rw [hpowN]
    simp [Carlitz.bracket, Carlitz.q]
  · refine Finset.prod_congr rfl fun i hi => ?_
    obtain ⟨h1, hi_lt⟩ := Finset.mem_Ico.mp hi
    have hpowi : qRank (Fq := Fq) r ^ i = Fintype.card Fq ^ (r * i) := by
      change (Fintype.card Fq ^ r) ^ i = Fintype.card Fq ^ (r * i)
      exact (pow_mul (Fintype.card Fq) r i).symm
    rw [hpowN, hpowi]
    rfl

/-- A prime square cannot divide a product if it occurs only once in the first factor and does
not divide the second factor. -/
private theorem not_sq_dvd_mul_of_not_dvd {R : Type*} [CommRing R] [IsDomain R] {p a b : R}
    (hp : Prime p) (hpa : ¬ p ^ 2 ∣ a) (hpb : ¬ p ∣ b) : ¬ p ^ 2 ∣ a * b := by
  intro hab
  have hpab : p ∣ a * b := dvd_trans (dvd_pow_self p (by norm_num : 2 ≠ 0)) hab
  rcases hp.dvd_mul.mp hpab with hpa' | hpb'
  · rcases hpa' with ⟨c, rfl⟩
    rcases hab with ⟨d, hd⟩
    have hcancel : c * b = p * d := by
      apply mul_left_cancel₀ hp.ne_zero
      calc
        p * (c * b) = (p * c) * b := by ring
        _ = p ^ 2 * d := hd
        _ = p * (p * d) := by ring
    have hpc : p ∣ c := hp.dvd_mul.mp ⟨d, hcancel⟩ |>.resolve_right hpb
    rcases hpc with ⟨e, rfl⟩
    apply hpa
    exact ⟨e, by ring⟩
  · exact hpb hpb'

/-- No degree-`N` prime divides `U_{r,N}`. -/
theorem Urank_not_dvd (r N : ℕ) (hr : 0 < r) (hN : 0 < N) (hdvd : r ∣ N)
    {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π) (hd : π.natDegree = N) :
    ¬ π ∣ Urank (Fq := Fq) r N := by
  intro hπU
  have hex := (hi.prime.dvd_finsetProd_iff
    (fun i : ℕ => Carlitz.Tpow Fq N - Carlitz.Tpow Fq (r * i))).1 (by
      simpa [Urank] using hπU)
  rcases hex with ⟨i, hiMem, hπi⟩
  have hi' := Finset.mem_Ico.mp hiMem
  have hri_lt : r * i < N := by
    calc
      r * i < r * (N / r) := Nat.mul_lt_mul_of_pos_left hi'.2 hr
      _ ≤ N := Nat.mul_div_le N r
  have hdpos : 0 < N - r * i := Nat.sub_pos_of_lt hri_lt
  have hdlt : N - r * i < N := by
    have hri_pos : 0 < r * i := Nat.mul_pos hr (by omega)
    omega
  have hsum : N - r * i + r * i = N := Nat.sub_add_cancel (Nat.le_of_lt hri_lt)
  have hfactor : Carlitz.Tpow Fq N - Carlitz.Tpow Fq (r * i) =
      Carlitz.bracket Fq (N - r * i) ^ (Fintype.card Fq ^ (r * i)) := by
    simpa only [hsum] using
      (CarlitzAxSchanuel.Arithmetic.Tpow_add_sub (Fq := Fq) (N - r * i) (r * i))
  rw [hfactor] at hπi
  have hπbr : π ∣ Carlitz.bracket Fq (N - r * i) := hi.prime.dvd_of_dvd_pow hπi
  have hdegdiv := (CarlitzAxSchanuel.Arithmetic.irreducible_dvd_bracket_iff
    (N - r * i) (by omega) hm hi).mp hπbr
  have hdegdiv' : N ∣ N - r * i := by simpa [hd] using hdegdiv
  have hle := Nat.le_of_dvd hdpos hdegdiv'
  omega

/-- A degree-`N` prime `π` divides `D_{r,N/r}` exactly once when `r ∣ N`. -/
theorem irreducible_dvd_Drank (r N : ℕ) (hr : 0 < r) (hN : 0 < N) (hdvd : r ∣ N)
    {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π) (hd : π.natDegree = N) :
    π ∣ Drank (Fq := Fq) r (N / r) ∧ ¬ π ^ 2 ∣ Drank (Fq := Fq) r (N / r) := by
  have hπbr : π ∣ Carlitz.bracket Fq N := by
    apply (CarlitzAxSchanuel.Arithmetic.irreducible_dvd_bracket_iff N (by omega) hm hi).2
    simpa [hd]
  have hπbr2 : ¬ π ^ 2 ∣ Carlitz.bracket Fq N := by
    intro hsq
    have hunit := CarlitzAxSchanuel.Arithmetic.bracket_squarefree (Fq := Fq) N (by omega) π
      (by simpa [pow_two] using hsq)
    exact hi.not_isUnit hunit
  have hπU : ¬ π ∣ Urank (Fq := Fq) r N := Urank_not_dvd r N hr hN hdvd hm hi hd
  rw [Drank_div_eq_bracket_mul_Urank r N hr hN hdvd]
  exact ⟨dvd_mul_of_dvd_left hπbr _,
    not_sq_dvd_mul_of_not_dvd hi.prime hπbr2 hπU⟩

variable {K : Type*} [Field K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
  [IsScalarTower Fq[X] (RatFunc Fq) K]

private lemma hasseDeriv_bracket_poly (N j : ℕ) (hN : 0 < N) :
    Polynomial.hasseDeriv j (Carlitz.bracket (Fq := Fq) N) =
      if j = 0 then Carlitz.bracket (Fq := Fq) N
      else if j = 1 then -1
      else if j = Fintype.card Fq ^ N then 1
      else 0 := by
  classical
  let p := ringChar Fq
  have hp_prime : Nat.Prime p := by
    rcases CharP.char_is_prime_or_zero Fq p with h | h
    · exact h
    · exact absurd h (CharP.char_ne_zero_of_finite Fq p)
  haveI : Fact p.Prime := ⟨hp_prime⟩
  haveI hchar : CharP Fq p := ringChar.charP Fq
  obtain ⟨f, hfprime, hcard⟩ := FiniteField.card Fq p
  have hQpow : Fintype.card Fq ^ N = p ^ ((f : ℕ) * N) := by
    calc Fintype.card Fq ^ N = (p ^ (f : ℕ)) ^ N := by rw [hcard]
      _ = p ^ ((f : ℕ) * N) := by rw [pow_mul]
  haveI : ExpChar Fq p := inferInstance
  have hQ2 : 1 < Fintype.card Fq ^ N := by
    have hq2 : 1 < Fintype.card Fq := Fintype.one_lt_card
    calc 1 < Fintype.card Fq := hq2
      _ = Fintype.card Fq ^ 1 := (pow_one _).symm
      _ ≤ Fintype.card Fq ^ N := Nat.pow_le_pow_right (by omega) hN
  have hfresh : (1 + X : Fq[X]) ^ (Fintype.card Fq ^ N) = 1 + X ^ (Fintype.card Fq ^ N) := by
    rw [hQpow, ← iterateFrobenius_def (R := Fq[X]) p ((f : ℕ) * N)]
    rw [map_add, iterateFrobenius_def, iterateFrobenius_def]
    simp
  have hchoose_cast : ∀ k, 0 < k → k < Fintype.card Fq ^ N →
      (((Fintype.card Fq ^ N).choose k : ℕ) : Fq) = 0 := by
    intro k hk0 hkQ
    have hcoeff := congrArg (fun P : Fq[X] => P.coeff k) hfresh
    rw [add_comm 1 (X : Fq[X]), Polynomial.coeff_X_add_one_pow] at hcoeff
    have hR : (1 + X ^ (Fintype.card Fq ^ N) : Fq[X]).coeff k = 0 := by
      rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow]
      have hne0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk0
      have hneQ : k ≠ Fintype.card Fq ^ N := Nat.ne_of_lt hkQ
      simp [hne0, hneQ]
    rw [hR] at hcoeff
    exact hcoeff
  have hXQ : Polynomial.hasseDeriv j (X ^ (Fintype.card Fq ^ N) : Fq[X]) =
      if j = 0 then (X ^ (Fintype.card Fq ^ N) : Fq[X])
      else if j = Fintype.card Fq ^ N then 1 else 0 := by
    rw [Polynomial.X_pow_eq_monomial, Polynomial.hasseDeriv_monomial]
    by_cases h0 : j = 0
    · subst h0
      simp [Polynomial.X_pow_eq_monomial]
    · by_cases hQ : j = Fintype.card Fq ^ N
      · subst hQ
        simp [Nat.choose_self]
      · have hcz : (((Fintype.card Fq ^ N).choose j : ℕ) : Fq) = 0 := by
          by_cases hlt : j < Fintype.card Fq ^ N
          · exact hchoose_cast j (Nat.pos_of_ne_zero h0) hlt
          · have hjQ : Fintype.card Fq ^ N < j :=
              lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hQ)
            rw [Nat.choose_eq_zero_of_lt hjQ]
            simp
        simp [h0, hQ, hcz]
  have hX : Polynomial.hasseDeriv j (X : Fq[X]) = if j = 0 then X else if j = 1 then 1 else 0 := by
    by_cases h0 : j = 0
    · subst h0; simp
    · by_cases h1 : j = 1
      · subst h1; simp
      · have hgt : 1 < j := by omega
        rw [Polynomial.hasseDeriv_X j hgt]
        simp [h0, h1]
  have hbracket : Carlitz.bracket (Fq := Fq) N =
      (X ^ (Fintype.card Fq ^ N) - X : Fq[X]) := by
    simp [Carlitz.bracket, Carlitz.q]
  rw [hbracket, map_sub, hXQ, hX]
  by_cases h0 : j = 0
  · subst h0
    simp [hbracket]
  · by_cases h1 : j = 1
    · subst h1
      have hQne1 : (1 : ℕ) ≠ Fintype.card Fq ^ N := by omega
      simp [h0, hQne1]
    · by_cases hQ : j = Fintype.card Fq ^ N
      · subst hQ
        have hQ0 : Fintype.card Fq ^ N ≠ 0 := by omega
        have hQ1 : Fintype.card Fq ^ N ≠ 1 := by omega
        simp only [hQ0, hQ1, if_false, if_true, sub_zero]
      · simp [h0, h1, hQ]

private lemma hasseDerivRat_bracket (N j : ℕ) (hN : 0 < N) :
    hasseDerivRat (Fq := Fq) j
        (algebraMap (Polynomial Fq) (RatFunc Fq) (Carlitz.bracket (Fq := Fq) N)) =
      if j = 0 then algebraMap (Polynomial Fq) (RatFunc Fq) (Carlitz.bracket (Fq := Fq) N)
      else if j = 1 then -1
      else if j = Fintype.card Fq ^ N then 1
      else 0 := by
  rw [hasseDerivRat_algebraMap_poly (Fq := Fq) j (Carlitz.bracket (Fq := Fq) N)]
  rw [hasseDeriv_bracket_poly N j hN]
  by_cases h0 : j = 0
  · subst h0; simp
  · by_cases h1 : j = 1
    · subst h1
      have hQne : Fintype.card Fq ^ N ≠ 0 := by
        have hq2 : 1 < Fintype.card Fq := Fintype.one_lt_card
        have : 1 < Fintype.card Fq ^ N := by
          calc 1 < Fintype.card Fq := hq2
            _ = Fintype.card Fq ^ 1 := (pow_one _).symm
            _ ≤ Fintype.card Fq ^ N := Nat.pow_le_pow_right (by omega) hN
        omega
      have hQne1 : Fintype.card Fq ^ N ≠ 1 := by
        have hq2 : 1 < Fintype.card Fq := Fintype.one_lt_card
        have : 1 < Fintype.card Fq ^ N := by
          calc 1 < Fintype.card Fq := hq2
            _ = Fintype.card Fq ^ 1 := (pow_one _).symm
            _ ≤ Fintype.card Fq ^ N := Nat.pow_le_pow_right (by omega) hN
        omega
      simp [h0, hQne, hQne1]
    · by_cases hQ : j = Fintype.card Fq ^ N
      · subst hQ
        have hQne0 : Fintype.card Fq ^ N ≠ 0 := by
          have hq2 : 1 < Fintype.card Fq := Fintype.one_lt_card
          have : 1 < Fintype.card Fq ^ N := by
            calc 1 < Fintype.card Fq := hq2
              _ = Fintype.card Fq ^ 1 := (pow_one _).symm
              _ ≤ Fintype.card Fq ^ N := Nat.pow_le_pow_right (by omega) hN
          omega
        have hQne1 : Fintype.card Fq ^ N ≠ 1 := by
          have hq2 : 1 < Fintype.card Fq := Fintype.one_lt_card
          have : 1 < Fintype.card Fq ^ N := by
            calc 1 < Fintype.card Fq := hq2
              _ = Fintype.card Fq ^ 1 := (pow_one _).symm
              _ ≤ Fintype.card Fq ^ N := Nat.pow_le_pow_right (by omega) hN
          omega
        simp only [hQne0, hQne1, if_false, if_true, map_one]
      · simp [h0, h1, hQ]

private lemma bracket_ne_zero' (N : ℕ) (hN : 0 < N) :
    Carlitz.bracket (Fq := Fq) N ≠ 0 := by
  apply Carlitz.bracket_ne_zero
  have hq2 : 1 < Carlitz.q Fq := by
    simpa [Carlitz.q] using Fintype.one_lt_card (α := Fq)
  calc 1 < Carlitz.q Fq := hq2
    _ = Carlitz.q Fq ^ 1 := (pow_one _).symm
    _ ≤ Carlitz.q Fq ^ N := Nat.pow_le_pow_right (by omega) hN

private lemma hasseNumerator_zero_eq_one (D : RatFunc Fq) (hD : D ≠ 0) :
    hasseNumerator (Fq := Fq) 0 D = 1 := by
  unfold hasseNumerator
  rw [zero_add, pow_one, hasseDerivRat_zero, mul_inv_cancel₀ hD]

private lemma hasseNumerator_bracket_recurrence (N k : ℕ) (hN : 0 < N) (hk : 0 < k) :
    hasseNumerator (Fq := Fq) k
        (algebraMap (Polynomial Fq) (RatFunc Fq) (Carlitz.bracket (Fq := Fq) N)) =
      if Fintype.card Fq ^ N ≤ k then
        hasseNumerator (Fq := Fq) (k - 1)
            (algebraMap (Polynomial Fq) (RatFunc Fq) (Carlitz.bracket (Fq := Fq) N)) -
          (algebraMap (Polynomial Fq) (RatFunc Fq) (Carlitz.bracket (Fq := Fq) N)) ^
              (Fintype.card Fq ^ N - 1) *
            hasseNumerator (Fq := Fq) (k - Fintype.card Fq ^ N)
              (algebraMap (Polynomial Fq) (RatFunc Fq) (Carlitz.bracket (Fq := Fq) N))
      else
        hasseNumerator (Fq := Fq) (k - 1)
          (algebraMap (Polynomial Fq) (RatFunc Fq) (Carlitz.bracket (Fq := Fq) N)) := by
  classical
  let T : Polynomial Fq := Carlitz.bracket (Fq := Fq) N
  let TR : RatFunc Fq := algebraMap (Polynomial Fq) (RatFunc Fq) T
  let Q := Fintype.card Fq ^ N
  have hTne : T ≠ 0 := bracket_ne_zero' N hN
  have hTRne : TR ≠ 0 := by
    rw [show TR = algebraMap (Polynomial Fq) (RatFunc Fq) T from rfl]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).mpr hTne
  have hQ2 : 1 < Q := by
    have hq2 : 1 < Fintype.card Fq := Fintype.one_lt_card
    calc 1 < Fintype.card Fq := hq2
      _ = Fintype.card Fq ^ 1 := (pow_one _).symm
      _ ≤ Fintype.card Fq ^ N := Nat.pow_le_pow_right (by omega) hN
  have hrec := hasseDerivRat_inv_poly_recurrence (Fq := Fq) T hTne (j := k) hk
  change hasseDerivRat (Fq := Fq) k TR⁻¹ =
    -TR⁻¹ * ∑ i ∈ Finset.range k,
      hasseDerivRat (Fq := Fq) (k - i) TR * hasseDerivRat (Fq := Fq) i TR⁻¹ at hrec
  have hderiv : ∀ i, hasseDerivRat (Fq := Fq) (k - i) TR =
      if k - i = 0 then TR else if k - i = 1 then -1 else if k - i = Q then 1 else 0 := by
    intro i
    exact hasseDerivRat_bracket N (k - i) hN
  -- reduce sum to the two (or one) potentially nonzero terms
  have hsum_formula :
      (∑ i ∈ Finset.range k,
        hasseDerivRat (Fq := Fq) (k - i) TR * hasseDerivRat (Fq := Fq) i TR⁻¹) =
      (if Q ≤ k then
        (-1 : RatFunc Fq) * hasseDerivRat (Fq := Fq) (k - 1) TR⁻¹ +
          (1 : RatFunc Fq) * hasseDerivRat (Fq := Fq) (k - Q) TR⁻¹
      else
        (-1 : RatFunc Fq) * hasseDerivRat (Fq := Fq) (k - 1) TR⁻¹) := by
    let f : ℕ → RatFunc Fq := fun i =>
      hasseDerivRat (Fq := Fq) (k - i) TR * hasseDerivRat (Fq := Fq) i TR⁻¹
    have hf_zero : ∀ i ∈ Finset.range k, i ≠ k - 1 → i ≠ k - Q → f i = 0 := by
      intro i hi hne1 hneQ
      simp only [f]
      have hilt : i < k := Finset.mem_range.mp hi
      have hne0 : k - i ≠ 0 := by omega
      have hne1' : k - i ≠ 1 := by omega
      have hneQ' : k - i ≠ Q := by omega
      rw [hderiv i]
      simp only [hne0, hne1', hneQ', if_false, zero_mul]
    have hmem1 : k - 1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    have hf1 : f (k - 1) = (-1 : RatFunc Fq) * hasseDerivRat (Fq := Fq) (k - 1) TR⁻¹ := by
      simp only [f]
      rw [hderiv (k - 1)]
      have hk1 : k - (k - 1) = 1 := by omega
      simp [hk1]
    have hsplit := Finset.add_sum_erase (Finset.range k) f hmem1
    -- hsplit: f (k-1) + sum over erase = sum
    rw [← hsplit, hf1]
    by_cases hle : Q ≤ k
    · rw [if_pos hle]
      have hmemQ : k - Q ∈ (Finset.range k).erase (k - 1) := by
        rw [Finset.mem_erase, Finset.mem_range]
        constructor
        · intro h; omega
        · omega
      have hsplit2 := Finset.add_sum_erase ((Finset.range k).erase (k - 1)) f hmemQ
      rw [← hsplit2]
      have hfQ : f (k - Q) = (1 : RatFunc Fq) * hasseDerivRat (Fq := Fq) (k - Q) TR⁻¹ := by
        simp only [f]
        rw [hderiv (k - Q)]
        have hkQ : k - (k - Q) = Q := by omega
        have hQ0 : Q ≠ 0 := by omega
        have hQ1 : Q ≠ 1 := by omega
        simp only [hkQ, hQ0, hQ1, if_false, if_true, one_mul]
      rw [hfQ]
      have hrest : ∑ x ∈ ((Finset.range k).erase (k - 1)).erase (k - Q), f x = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_range] at hx
        obtain ⟨hxQ, hx1, hxlt⟩ := hx
        exact hf_zero x (Finset.mem_range.mpr hxlt) hx1 hxQ
      rw [hrest, add_zero]
    · rw [if_neg hle]
      have hrest : ∑ x ∈ (Finset.range k).erase (k - 1), f x = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        rw [Finset.mem_erase, Finset.mem_range] at hx
        obtain ⟨hx1, hxlt⟩ := hx
        have hne0 : k - x ≠ 0 := by omega
        have hne1 : k - x ≠ 1 := by omega
        have hneQ : k - x ≠ Q := by omega
        simp only [f]
        rw [hderiv x]
        simp only [hne0, hne1, hneQ, if_false, zero_mul]
      rw [hrest, add_zero]
  -- rewrite ∂^i TR⁻¹ in terms of hasseNumerator
  have hinv : ∀ i : ℕ, hasseDerivRat (Fq := Fq) i TR⁻¹ =
      hasseNumerator (Fq := Fq) i TR / TR ^ (i + 1) := by
    intro i
    exact hasseDerivRat_inv_eq_numerator_div (Fq := Fq) i TR hTRne
  -- finish algebra
  rw [show hasseNumerator (Fq := Fq) k TR =
      TR ^ (k + 1) * hasseDerivRat (Fq := Fq) k TR⁻¹ from rfl]
  rw [hrec, hsum_formula]
  by_cases hle : Q ≤ k
  · rw [if_pos hle, if_pos hle]
    have hQ1 : 1 ≤ Q := by omega
    rw [hinv (k - 1), hinv (k - Q)]
    have hk1 : k - 1 + 1 = k := by omega
    rw [hk1]
    have hx1 : TR ^ (k + 1) * TR⁻¹ = TR ^ k := by
      rw [pow_succ, mul_assoc, mul_inv_cancel₀ hTRne, mul_one]
    have hA1 : TR ^ k * (hasseNumerator (Fq := Fq) (k - 1) TR / TR ^ k) =
        hasseNumerator (Fq := Fq) (k - 1) TR := by
      field_simp
    have hA2 : TR ^ k * (hasseNumerator (Fq := Fq) (k - Q) TR / TR ^ (k - Q + 1)) =
        TR ^ (Q - 1) * hasseNumerator (Fq := Fq) (k - Q) TR := by
      rw [div_eq_mul_inv]
      have hpow := pow_sub₀ TR hTRne (show k - Q + 1 ≤ k by omega)
      rw [show k - (k - Q + 1) = Q - 1 by omega] at hpow
      calc TR ^ k * (hasseNumerator (Fq := Fq) (k - Q) TR * (TR ^ (k - Q + 1))⁻¹)
          = (TR ^ k * (TR ^ (k - Q + 1))⁻¹) * hasseNumerator (Fq := Fq) (k - Q) TR := by ring
        _ = TR ^ (Q - 1) * hasseNumerator (Fq := Fq) (k - Q) TR := by rw [← hpow]
    calc TR ^ (k + 1) * (-TR⁻¹ * ((-1) * (hasseNumerator (Fq := Fq) (k - 1) TR / TR ^ k) +
          1 * (hasseNumerator (Fq := Fq) (k - Q) TR / TR ^ (k - Q + 1))))
        = -(TR ^ (k + 1) * TR⁻¹) * ((-1) * (hasseNumerator (Fq := Fq) (k - 1) TR / TR ^ k) +
            1 * (hasseNumerator (Fq := Fq) (k - Q) TR / TR ^ (k - Q + 1))) := by ring
      _ = -(TR ^ k) * ((-1) * (hasseNumerator (Fq := Fq) (k - 1) TR / TR ^ k) +
            1 * (hasseNumerator (Fq := Fq) (k - Q) TR / TR ^ (k - Q + 1))) := by rw [hx1]
      _ = TR ^ k * (hasseNumerator (Fq := Fq) (k - 1) TR / TR ^ k) -
            TR ^ k * (hasseNumerator (Fq := Fq) (k - Q) TR / TR ^ (k - Q + 1)) := by ring
      _ = hasseNumerator (Fq := Fq) (k - 1) TR -
            TR ^ (Q - 1) * hasseNumerator (Fq := Fq) (k - Q) TR := by rw [hA1, hA2]
  · rw [if_neg hle, if_neg hle]
    rw [hinv (k - 1)]
    have hk1 : k - 1 + 1 = k := by omega
    rw [hk1]
    have hx1 : TR ^ (k + 1) * TR⁻¹ = TR ^ k := by
      rw [pow_succ, mul_assoc, mul_inv_cancel₀ hTRne, mul_one]
    have hA1 : TR ^ k * (hasseNumerator (Fq := Fq) (k - 1) TR / TR ^ k) =
        hasseNumerator (Fq := Fq) (k - 1) TR := by
      field_simp
    calc TR ^ (k + 1) * (-TR⁻¹ * ((-1) * (hasseNumerator (Fq := Fq) (k - 1) TR / TR ^ k)))
        = -(TR ^ (k + 1) * TR⁻¹) * ((-1) * (hasseNumerator (Fq := Fq) (k - 1) TR / TR ^ k)) := by ring
      _ = -(TR ^ k) * ((-1) * (hasseNumerator (Fq := Fq) (k - 1) TR / TR ^ k)) := by rw [hx1]
      _ = TR ^ k * (hasseNumerator (Fq := Fq) (k - 1) TR / TR ^ k) := by ring
      _ = hasseNumerator (Fq := Fq) (k - 1) TR := hA1

private lemma pow_mul_div_identity {C : Type*} [Field C] (t u a bb : C) (ht : t ≠ 0) (hu : u ≠ 0)
    (b i : ℕ) (hi : i ≤ b) :
    (t * u) ^ (b + 1) * ((a / t ^ (i + 1)) * (bb / u ^ (b - i + 1))) =
      t ^ (b - i) * a * u ^ i * bb := by
  have hmul : (t * u) ^ (b + 1) = t ^ (b + 1) * u ^ (b + 1) := mul_pow t u (b + 1)
  rw [hmul, div_eq_mul_inv, div_eq_mul_inv]
  have htpow := pow_sub₀ t ht (show i + 1 ≤ b + 1 by omega)
  rw [show b + 1 - (i + 1) = b - i by omega] at htpow
  have hupow := pow_sub₀ u hu (show b - i + 1 ≤ b + 1 by omega)
  rw [show b + 1 - (b - i + 1) = i by omega] at hupow
  calc t ^ (b + 1) * u ^ (b + 1) * (a * (t ^ (i + 1))⁻¹ * (bb * (u ^ (b - i + 1))⁻¹))
      = (t ^ (b + 1) * (t ^ (i + 1))⁻¹) * a * (u ^ (b + 1) * (u ^ (b - i + 1))⁻¹) * bb := by ring
    _ = t ^ (b - i) * a * u ^ i * bb := by rw [← htpow, ← hupow]

private lemma exists_bracket_hasseNumerator (N : ℕ) (hN : 0 < N) :
    ∀ k : ℕ, ∃ A : Polynomial Fq,
      hasseNumerator (Fq := Fq) k
          (algebraMap (Polynomial Fq) (RatFunc Fq) (Carlitz.bracket (Fq := Fq) N)) =
        algebraMap (Polynomial Fq) (RatFunc Fq) A ∧
      Carlitz.bracket (Fq := Fq) N ∣ (A - 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    let T := Carlitz.bracket (Fq := Fq) N
    let TR : RatFunc Fq := algebraMap (Polynomial Fq) (RatFunc Fq) T
    have hTne : T ≠ 0 := bracket_ne_zero' N hN
    have hTRne : TR ≠ 0 := by
      change algebraMap (Polynomial Fq) (RatFunc Fq) T ≠ 0
      exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).mpr hTne
    have hQ2 : 1 < Fintype.card Fq ^ N := by
      have hq2 : 1 < Fintype.card Fq := Fintype.one_lt_card
      calc 1 < Fintype.card Fq := hq2
        _ = Fintype.card Fq ^ 1 := (pow_one _).symm
        _ ≤ Fintype.card Fq ^ N := Nat.pow_le_pow_right (by omega) hN
    rcases k with _ | k
    · refine ⟨1, ?_, ?_⟩
      · change hasseNumerator (Fq := Fq) 0 TR = algebraMap (Polynomial Fq) (RatFunc Fq) (1 : Polynomial Fq)
        rw [hasseNumerator_zero_eq_one TR hTRne, map_one]
      · simp
    · obtain ⟨Aprev, hAprev, hAprevdiv⟩ := ih k (Nat.lt_succ_self k)
      by_cases hle : Fintype.card Fq ^ N ≤ k + 1
      · obtain ⟨AQ, hAQ, hAQdiv⟩ := ih (k + 1 - Fintype.card Fq ^ N) (by omega)
        refine ⟨Aprev - T ^ (Fintype.card Fq ^ N - 1) * AQ, ?_, ?_⟩
        · change hasseNumerator (Fq := Fq) (k + 1) TR =
            algebraMap (Polynomial Fq) (RatFunc Fq) (Aprev - T ^ (Fintype.card Fq ^ N - 1) * AQ)
          rw [hasseNumerator_bracket_recurrence N (k + 1) hN (Nat.succ_pos k)]
          rw [if_pos hle]
          have hk1 : k + 1 - 1 = k := by omega
          rw [hk1]
          rw [hAprev, hAQ]
          rw [map_sub, map_mul, map_pow]
        · have hsub : Aprev - T ^ (Fintype.card Fq ^ N - 1) * AQ - 1 =
              (Aprev - 1) - T ^ (Fintype.card Fq ^ N - 1) * AQ := by ring
          rw [hsub]
          refine dvd_sub hAprevdiv ?_
          exact dvd_mul_of_dvd_left (dvd_pow_self T (by omega)) AQ
      · refine ⟨Aprev, ?_, ?_⟩
        · change hasseNumerator (Fq := Fq) (k + 1) TR =
            algebraMap (Polynomial Fq) (RatFunc Fq) Aprev
          rw [hasseNumerator_bracket_recurrence N (k + 1) hN (Nat.succ_pos k)]
          rw [if_neg hle]
          have hk1 : k + 1 - 1 = k := by omega
          rw [hk1, hAprev]
        · exact hAprevdiv

private lemma hasseNumerator_Drank_eq_and_mod_bracket
    (r N b : ℕ) (hr : 0 < r) (hN : 0 < N) (hdvd : r ∣ N)
    {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π) (hd : π.natDegree = N) :
    ∃ W : Polynomial Fq,
      hasseNumerator (Fq := Fq) b (DrankRat (Fq := Fq) r (N / r)) =
        algebraMap (Polynomial Fq) (RatFunc Fq) W ∧
      Carlitz.bracket (Fq := Fq) N ∣ (W - Urank (Fq := Fq) r N ^ b) := by
  classical
  let T : Polynomial Fq := Carlitz.bracket (Fq := Fq) N
  let U : Polynomial Fq := Urank (Fq := Fq) r N
  let TR : RatFunc Fq := algebraMap (Polynomial Fq) (RatFunc Fq) T
  let UR : RatFunc Fq := algebraMap (Polynomial Fq) (RatFunc Fq) U
  have hTne : T ≠ 0 := bracket_ne_zero' N hN
  have hUne : U ≠ 0 := by
    intro h0
    exact Urank_not_dvd r N hr hN hdvd hm hi hd (by
      rw [show Urank (Fq := Fq) r N = 0 from h0]
      exact dvd_zero π)
  have hTRne : TR ≠ 0 := by
    change algebraMap (Polynomial Fq) (RatFunc Fq) T ≠ 0
    exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).mpr hTne
  have hURne : UR ≠ 0 := by
    change algebraMap (Polynomial Fq) (RatFunc Fq) U ≠ 0
    exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).mpr hUne
  have hA_exists := exists_bracket_hasseNumerator (Fq := Fq) N hN
  let A : ℕ → Polynomial Fq := fun k => Classical.choose (hA_exists k)
  have hA : ∀ k, hasseNumerator (Fq := Fq) k TR =
      algebraMap (Polynomial Fq) (RatFunc Fq) (A k) := by
    intro k
    change hasseNumerator (Fq := Fq) k TR = algebraMap (Polynomial Fq) (RatFunc Fq) (A k)
    exact (Classical.choose_spec (hA_exists k)).1
  have hAdiv : ∀ k, T ∣ (A k - 1) := by
    intro k
    exact (Classical.choose_spec (hA_exists k)).2
  let B : ℕ → Polynomial Fq := fun k => Classical.choose
    (exists_poly_hasseNumerator (Fq := Fq) k (Urank (Fq := Fq) r N))
  have hB : ∀ k, hasseNumerator (Fq := Fq) k UR =
      algebraMap (Polynomial Fq) (RatFunc Fq) (B k) := by
    intro k
    change hasseNumerator (Fq := Fq) k UR = algebraMap (Polynomial Fq) (RatFunc Fq) (B k)
    exact (Classical.choose_spec
      (exists_poly_hasseNumerator (Fq := Fq) k (Urank (Fq := Fq) r N))).1
  have hB0 : B 0 = 1 := by
    apply IsFractionRing.injective (Polynomial Fq) (RatFunc Fq)
    rw [← hB 0, map_one]
    exact hasseNumerator_zero_eq_one UR hURne
  let W : Polynomial Fq := ∑ i ∈ Finset.range (b + 1),
    T ^ (b - i) * A i * U ^ i * B (b - i)
  have hDrat : DrankRat (Fq := Fq) r (N / r) = TR * UR := by
    rw [DrankRat, Drank_div_eq_bracket_mul_Urank r N hr hN hdvd, map_mul]
  have hW_eq : hasseNumerator (Fq := Fq) b (DrankRat (Fq := Fq) r (N / r)) =
      algebraMap (Polynomial Fq) (RatFunc Fq) W := by
    have hinvTR : ∀ i : ℕ, hasseDerivRat (Fq := Fq) i TR⁻¹ =
        hasseNumerator (Fq := Fq) i TR / TR ^ (i + 1) :=
      fun i => hasseDerivRat_inv_eq_numerator_div (Fq := Fq) i TR hTRne
    have hinvUR : ∀ i : ℕ, hasseDerivRat (Fq := Fq) i UR⁻¹ =
        hasseNumerator (Fq := Fq) i UR / UR ^ (i + 1) :=
      fun i => hasseDerivRat_inv_eq_numerator_div (Fq := Fq) i UR hURne
    rw [hasseNumerator, hDrat,
      show (TR * UR)⁻¹ = TR⁻¹ * UR⁻¹ by rw [mul_inv_rev, mul_comm],
      hasseDerivRat_mul, Finset.mul_sum]
    have hmapW : algebraMap (Polynomial Fq) (RatFunc Fq) W =
        ∑ i ∈ Finset.range (b + 1),
          algebraMap (Polynomial Fq) (RatFunc Fq)
            (T ^ (b - i) * A i * U ^ i * B (b - i)) := by
      dsimp only [W]
      rw [map_sum]
    rw [hmapW]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hile : i ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hTA : algebraMap (Polynomial Fq) (RatFunc Fq) T = TR := rfl
    have hUU : algebraMap (Polynomial Fq) (RatFunc Fq) U = UR := rfl
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, hTA, hUU]
    rw [← hA i, ← hB (b - i)]
    rw [hinvTR i, hinvUR (b - i)]
    exact pow_mul_div_identity TR UR (hasseNumerator (Fq := Fq) i TR)
      (hasseNumerator (Fq := Fq) (b - i) UR) hTRne hURne b i hile
  refine ⟨W, hW_eq, ?_⟩
  have hsum_split : W = (∑ i ∈ Finset.range b,
      T ^ (b - i) * A i * U ^ i * B (b - i)) + A b * U ^ b := by
    dsimp only [W]
    rw [Finset.sum_range_succ]
    have hb : T ^ (b - b) * A b * U ^ b * B (b - b) = A b * U ^ b := by
      simp [hB0]
    rw [hb]
  have hWdiff : W - U ^ b = (∑ i ∈ Finset.range b,
      T ^ (b - i) * A i * U ^ i * B (b - i)) + (A b - 1) * U ^ b := by
    rw [hsum_split]; ring
  rw [hWdiff]
  refine dvd_add ?_ ?_
  · refine Finset.dvd_sum fun i hi => ?_
    have hib : i < b := Finset.mem_range.mp hi
    have hpos : b - i ≠ 0 := by omega
    rw [show T ^ (b - i) * A i * U ^ i * B (b - i) =
      T ^ (b - i) * (A i * U ^ i * B (b - i)) by ring]
    exact dvd_mul_of_dvd_left (dvd_pow_self T hpos) _
  · exact dvd_mul_of_dvd_left (hAdiv b) (U ^ b)

/-- Modulo a prime `P` above a degree-`N` prime, the Hasse numerator of
`D_{r,N/r}⁻¹` is congruent to `U_{r,N}^b`. -/
theorem hasseNumerator_Drank_mod_prime (r N b : ℕ) (hr : 0 < r) (hN : 0 < N)
    (hdvd : r ∣ N) {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π) (hd : π.natDegree = N)
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (hPπ : P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π})
    (hunram : algebraMap Fq[X] (integralClosure Fq[X] K) π ∉ P ^ 2) :
    InPrime P
      (algebraMap (RatFunc Fq) K
          (hasseNumerator (Fq := Fq) b (DrankRat (Fq := Fq) r (N / r))) -
        (algebraMap Fq[X] K (Urank (Fq := Fq) r N)) ^ b) := by
  obtain ⟨W, hW, hWdiv⟩ := hasseNumerator_Drank_eq_and_mod_bracket (Fq := Fq)
    r N b hr hN hdvd hm hi hd
  have hπT : π ∣ Carlitz.bracket (Fq := Fq) N :=
    (irreducible_dvd_bracket_iff N (by omega) hm hi).mpr (by rw [hd])
  have hπW : π ∣ (W - Urank (Fq := Fq) r N ^ b) := dvd_trans hπT hWdiv
  have heq : algebraMap (RatFunc Fq) K
        (hasseNumerator (Fq := Fq) b (DrankRat (Fq := Fq) r (N / r))) -
        (algebraMap Fq[X] K (Urank (Fq := Fq) r N)) ^ b =
      algebraMap Fq[X] K (W - Urank (Fq := Fq) r N ^ b) := by
    rw [hW, ← IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K W]
    rw [map_sub, map_pow]
  rw [heq]
  have hmem : algebraMap Fq[X] (integralClosure Fq[X] K)
      (W - Urank (Fq := Fq) r N ^ b) ∈ P := by
    have hcomp : W - Urank (Fq := Fq) r N ^ b ∈
        P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) := by
      rw [hPπ, Ideal.mem_span_singleton]
      exact hπW
    exact hcomp
  have heq2 : algebraMap Fq[X] K (W - Urank (Fq := Fq) r N ^ b) =
      ((algebraMap Fq[X] (integralClosure Fq[X] K)
        (W - Urank (Fq := Fq) r N ^ b) : integralClosure Fq[X] K) : K) := by
    rw [IsScalarTower.algebraMap_apply Fq[X] (integralClosure Fq[X] K) K]
    rfl
  rw [heq2]
  exact inPrime_of_mem _ hmem


/-- `X^(qRank r ^ m) = Tpow (r*m)`. -/
private lemma X_pow_qRank_eq_Tpow (r m : ℕ) :
    (Polynomial.X : Fq[X]) ^ (qRank (Fq := Fq) r ^ m) = Carlitz.Tpow Fq (r * m) := by
  unfold Carlitz.Tpow Carlitz.q qRank
  congr 1
  rw [pow_mul]

/-- Product formula for `Drank` in `Tpow` form. -/
private lemma Drank_eq_prod_Tpow (r a : ℕ) :
    Drank (Fq := Fq) r a =
      ∏ i ∈ Finset.range a,
        (Carlitz.Tpow Fq (r * a) - Carlitz.Tpow Fq (r * i)) := by
  rw [Drank_eq_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [X_pow_qRank_eq_Tpow, X_pow_qRank_eq_Tpow]

/-- A degree-`N` prime does not divide `Drank r a'` when `r a' < N`. -/
private lemma not_dvd_Drank_of_mul_lt (r N a' : ℕ) (hr : 0 < r) (hN : 0 < N)
    {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π) (hd : π.natDegree = N)
    (ha : r * a' < N) :
    ¬ π ∣ Drank (Fq := Fq) r a' := by
  intro h
  rw [Drank_eq_prod_Tpow] at h
  have hprod_aux : ∀ s : Finset ℕ,
      π ∣ ∏ i ∈ s, (Carlitz.Tpow Fq (r * a') - Carlitz.Tpow Fq (r * i)) →
      ∃ i ∈ s, π ∣ (Carlitz.Tpow Fq (r * a') - Carlitz.Tpow Fq (r * i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro h0
      exfalso
      exact hi.not_isUnit (isUnit_of_dvd_one h0)
    | insert a s ha ih =>
      intro h0
      rw [Finset.prod_insert ha] at h0
      rcases hi.prime.dvd_or_dvd h0 with h0 | h0
      · exact ⟨a, Finset.mem_insert_self _ _, h0⟩
      · obtain ⟨i, hi_mem, hd⟩ := ih h0
        exact ⟨i, Finset.mem_insert_of_mem hi_mem, hd⟩
  obtain ⟨i, hi_mem, hdiv⟩ := hprod_aux _ h
  have hi_lt : i < a' := Finset.mem_range.mp hi_mem
  have hmpos : 0 < r * (a' - i) := by
    apply Nat.mul_pos hr
    omega
  have hTpow : Carlitz.Tpow Fq (r * a') - Carlitz.Tpow Fq (r * i) =
      Carlitz.bracket Fq (r * (a' - i)) ^ (Fintype.card Fq ^ (r * i)) := by
    have hidx : r * a' = r * (a' - i) + r * i := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hi_lt)]
    rw [hidx]
    exact Tpow_add_sub (r * (a' - i)) (r * i)
  rw [hTpow] at hdiv
  have hprime := hi.prime
  have hbr : π ∣ Carlitz.bracket Fq (r * (a' - i)) :=
    hprime.dvd_of_dvd_pow hdiv
  have hm1 : 1 ≤ r * (a' - i) := hmpos
  have hdvdN : π.natDegree ∣ (r * (a' - i)) :=
    (irreducible_dvd_bracket_iff (r * (a' - i)) hm1 hm hi).mp hbr
  rw [hd] at hdvdN
  have hle : N ≤ r * (a' - i) := Nat.le_of_dvd hmpos hdvdN
  have hle' : r * (a' - i) ≤ r * a' := Nat.mul_le_mul_left r (Nat.sub_le _ _)
  omega

/-- If `d` divides every factor difference, it divides the product difference. -/
private lemma dvd_prod_sub_prod {ι : Type*} (s : Finset ι) (P Q : ι → Fq[X]) (d : Fq[X])
    (h : ∀ i ∈ s, d ∣ P i - Q i) :
    d ∣ (∏ i ∈ s, P i) - ∏ i ∈ s, Q i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h1 : d ∣ P a - Q a := h a (Finset.mem_insert_self _ _)
    have h2 : d ∣ (∏ i ∈ s, P i) - (∏ i ∈ s, Q i) :=
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hsplit : P a * (∏ i ∈ s, P i) - Q a * (∏ i ∈ s, Q i) =
        (P a - Q a) * (∏ i ∈ s, P i) + Q a * ((∏ i ∈ s, P i) - (∏ i ∈ s, Q i)) := by ring
    rw [hsplit]
    exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)


/-- Algebraic core of the rank pole identity. -/
private lemma rank_pole_algebra {F : Type*} [Field F] (p u A B c : F) (Q : ℕ)
    (hp : p ≠ 0) (hu : u ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0)
    (hAB : A = B + p ^ Q * c) :
    (u ^ Q * A * B) * (((p * u) ^ Q * A)⁻¹ - B⁻¹ * ((p * u)⁻¹) ^ Q) = -c := by
  have hpQ : p ^ Q ≠ 0 := pow_ne_zero Q hp
  have huQ : u ^ Q ≠ 0 := pow_ne_zero Q hu
  have hpu : (p * u)⁻¹ = p⁻¹ * u⁻¹ := by rw [mul_inv_rev, mul_comm]
  rw [hpu]
  have h1 : ((p * u) ^ Q * A)⁻¹ = (p ^ Q * u ^ Q)⁻¹ * A⁻¹ := by
    rw [mul_pow, mul_inv_rev, mul_comm]
  rw [h1, mul_pow, inv_pow, inv_pow]
  have h2 : (p ^ Q * u ^ Q)⁻¹ = (p ^ Q)⁻¹ * (u ^ Q)⁻¹ := by
    rw [mul_inv_rev, mul_comm]
  rw [h2]
  have hA' : B + p ^ Q * c ≠ 0 := by rwa [← hAB]
  rw [hAB]
  field_simp [hpQ, huQ, hB, hA']
  ring

/-- Rational-function form of the rank pole identity: the pole difference has numerator and
denominator polynomials with the denominator prime to `π`. -/
private lemma rank_pole_ratfunc_rep (r N a' : ℕ) (hr : 0 < r) (hN : 0 < N)
    (hdvd : r ∣ N) (ha' : a' < N / r)
    {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π) (hd : π.natDegree = N) :
    ∃ c b : Fq[X], ¬ π ∣ b ∧
      algebraMap (Polynomial Fq) (RatFunc Fq) b *
        ((DrankRat (Fq := Fq) r (N / r + a'))⁻¹ -
          (DrankRat (Fq := Fq) r a')⁻¹ *
            ((DrankRat (Fq := Fq) r (N / r))⁻¹) ^ (qRank (Fq := Fq) r ^ a')) =
        algebraMap (Polynomial Fq) (RatFunc Fq) (-c) := by
  classical
  let Q := qRank (Fq := Fq) r ^ a'
  let T : Fq[X] := Carlitz.bracket Fq N
  let D1 : Fq[X] := Drank (Fq := Fq) r (N / r)
  let D2 : Fq[X] := Drank (Fq := Fq) r (N / r + a')
  let B : Fq[X] := Drank (Fq := Fq) r a'
  let Af : ℕ → Fq[X] := fun j =>
    (Polynomial.X : Fq[X]) ^ (qRank (Fq := Fq) r ^ (N / r + a')) -
      (Polynomial.X : Fq[X]) ^ (qRank (Fq := Fq) r ^ j)
  let Bf : ℕ → Fq[X] := fun j =>
    (Polynomial.X : Fq[X]) ^ (qRank (Fq := Fq) r ^ a') -
      (Polynomial.X : Fq[X]) ^ (qRank (Fq := Fq) r ^ j)
  let A : Fq[X] := ∏ j ∈ Finset.range a', Af j
  have hDadd : D2 = D1 ^ Q * A := by
    simpa [D2, D1, A, Af, Q] using Drank_add_factor (Fq := Fq) r (N / r) a'
  have hBprod : B = ∏ j ∈ Finset.range a', Bf j := by
    rw [show B = Drank (Fq := Fq) r a' from rfl, Drank_eq_prod]
  have hQpos : 0 < Q := by
    dsimp only [Q, qRank]
    positivity
  have hNmul : r * (N / r) = N := Nat.mul_div_cancel' hdvd
  have hra_lt : r * a' < N := by
    have := Nat.mul_lt_mul_of_pos_left ha' hr
    rwa [hNmul] at this
  have hfac : ∀ j : ℕ, Af j - Bf j = T ^ Q := by
    intro j
    have h1 : Af j - Bf j =
        (Polynomial.X : Fq[X]) ^ (qRank (Fq := Fq) r ^ (N / r + a')) -
          (Polynomial.X : Fq[X]) ^ (qRank (Fq := Fq) r ^ a') := by
      dsimp only [Af, Bf]; ring
    rw [h1, X_pow_qRank_eq_Tpow, X_pow_qRank_eq_Tpow]
    have hidx : r * (N / r + a') = N + r * a' := by
      rw [Nat.mul_add, hNmul]
    rw [hidx]
    have hQeq : Fintype.card Fq ^ (r * a') = Q := by
      dsimp only [Q, qRank]
      rw [pow_mul]
    rw [Tpow_add_sub N (r * a'), hQeq]
  have hdiv0 : T ^ Q ∣ A - B := by
    have h := dvd_prod_sub_prod (Finset.range a') Af Bf (T ^ Q)
      (fun j _ => by rw [hfac j])
    have hBprod' : B = ∏ j ∈ Finset.range a', Bf j := hBprod
    simpa [A, hBprod'] using h
  have hπT : π ∣ T := by
    dsimp only [T]
    exact (irreducible_dvd_bracket_iff N (by omega) hm hi).mpr (by rw [hd])
  have hπTQ : π ^ Q ∣ T ^ Q := pow_dvd_pow_of_dvd hπT Q
  obtain ⟨c, hc⟩ := hπTQ.trans hdiv0
  have hc' : A - B = π ^ Q * c := hc
  have hπB : ¬ π ∣ B := not_dvd_Drank_of_mul_lt r N a' hr hN hm hi hd hra_lt
  have hπA : ¬ π ∣ A := by
    intro hA
    apply hπB
    have hπc : π ∣ π ^ Q * c :=
      dvd_mul_of_dvd_left (dvd_pow_self π hQpos.ne') c
    have : A - π ^ Q * c = B := by rw [← hc']; ring
    rw [← this]
    exact dvd_sub hA hπc
  obtain ⟨hπD1, hπ2D1⟩ := irreducible_dvd_Drank r N hr hN hdvd hm hi hd
  obtain ⟨u, hu⟩ := hπD1
  have hπu : ¬ π ∣ u := by
    intro hdu
    apply hπ2D1
    obtain ⟨w, hw⟩ := hdu
    refine ⟨w, ?_⟩
    rw [hu, hw]; ring
  have hu_ne : u ≠ 0 := fun h0 => hπu (h0 ▸ dvd_zero π)
  have hA_ne : A ≠ 0 := fun h0 => hπA (h0 ▸ dvd_zero π)
  have hB_ne : B ≠ 0 := fun h0 => hπB (h0 ▸ dvd_zero π)
  let b : Fq[X] := u ^ Q * A * B
  have hπb : ¬ π ∣ b := by
    intro h
    dsimp only [b] at h
    rcases hi.prime.dvd_or_dvd h with h | h
    · rcases hi.prime.dvd_or_dvd h with h | h
      · exact hπu (hi.prime.dvd_of_dvd_pow h)
      · exact hπA h
    · exact hπB h
  refine ⟨c, b, hπb, ?_⟩
  let φ : Fq[X] →+* RatFunc Fq := algebraMap (Polynomial Fq) (RatFunc Fq)
  have hφ0 : ∀ q : Fq[X], q ≠ 0 → φ q ≠ 0 := fun q hq =>
    (map_ne_zero_iff φ (IsFractionRing.injective Fq[X] (RatFunc Fq))).mpr hq
  have hπ0 : φ π ≠ 0 := hφ0 π hi.ne_zero
  have hu0 : φ u ≠ 0 := hφ0 u hu_ne
  have hA0 : φ A ≠ 0 := hφ0 A hA_ne
  have hB0 : φ B ≠ 0 := hφ0 B hB_ne
  have hD1R : DrankRat (Fq := Fq) r (N / r) = φ π * φ u := by
    change φ D1 = φ π * φ u
    dsimp only [D1]
    rw [hu, map_mul]
  have hD2R : DrankRat (Fq := Fq) r (N / r + a') = (φ π * φ u) ^ Q * φ A := by
    change φ D2 = (φ π * φ u) ^ Q * φ A
    rw [hDadd, map_mul, map_pow]
    have h1 : φ D1 = φ π * φ u := by
      dsimp only [D1]
      rw [hu, map_mul]
    rw [h1]
  have hBa : DrankRat (Fq := Fq) r a' = φ B := rfl
  have hABR : φ A = φ B + (φ π) ^ Q * φ c := by
    have hAc : A = B + π ^ Q * c := by rw [← hc']; ring
    rw [hAc, map_add, map_mul, map_pow]
  dsimp only [b]
  rw [map_mul, map_mul, map_pow, hD2R, hD1R, hBa]
  simpa only [φ, Q, map_mul, map_pow, map_neg] using
    (rank_pole_algebra (algebraMap Fq[X] (RatFunc Fq) π)
      (algebraMap Fq[X] (RatFunc Fq) u)
      (algebraMap Fq[X] (RatFunc Fq) A)
      (algebraMap Fq[X] (RatFunc Fq) B)
      (algebraMap Fq[X] (RatFunc Fq) c)
      (qRank (Fq := Fq) r ^ a') hπ0 hu0 hA0 hB0 hABR)

/-- Rank pole identity for derivatives: for `a' < N/r`,
`D_{r,N/r+a'}⁻¹ − D_{r,a'}⁻¹ · (D_{r,N/r}⁻¹)^{q_r^{a'}}` is integral at `P`. -/
theorem Drank_add_inv_integralAt (r N a' : ℕ) (hr : 0 < r) (hN : 0 < N)
    (hdvd : r ∣ N) (ha' : a' < N / r) {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π)
    (hd : π.natDegree = N) (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (hPπ : P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π})
    (hunram : algebraMap Fq[X] (integralClosure Fq[X] K) π ∉ P ^ 2) :
    IntegralAt P
      (algebraMap (RatFunc Fq) K
        ((DrankRat (Fq := Fq) r (N / r + a'))⁻¹ -
          (DrankRat (Fq := Fq) r a')⁻¹ *
            ((DrankRat (Fq := Fq) r (N / r))⁻¹) ^ (qRank (Fq := Fq) r ^ a'))) := by
  classical
  obtain ⟨c, b, hπb, hrep⟩ :=
    rank_pole_ratfunc_rep (Fq := Fq) r N a' hr hN hdvd ha' hm hi hd
  have hmem : algebraMap Fq[X] (integralClosure Fq[X] K) b ∉ P := by
    intro hmem
    have hcomp : b ∈ P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) := hmem
    rw [hPπ, Ideal.mem_span_singleton] at hcomp
    exact hπb hcomp
  refine ⟨algebraMap Fq[X] (integralClosure Fq[X] K) (-c),
    algebraMap Fq[X] (integralClosure Fq[X] K) b, hmem, ?_⟩
  have hcoe : ∀ q : Fq[X],
      ((algebraMap Fq[X] (integralClosure Fq[X] K) q : integralClosure Fq[X] K) : K) =
        algebraMap Fq[X] K q := by
    intro q
    rw [IsScalarTower.algebraMap_apply Fq[X] (integralClosure Fq[X] K) K q]
    rfl
  have hscalar : ∀ q : Fq[X],
      algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) q) = algebraMap Fq[X] K q := by
    intro q
    rw [← IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K]
  rw [hcoe b, hcoe (-c)]
  have hmapped := congrArg (algebraMap (RatFunc Fq) K) hrep
  rw [map_mul] at hmapped
  rw [hscalar b] at hmapped
  rw [show algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) (-c)) =
      algebraMap Fq[X] K (-c) from hscalar (-c)] at hmapped
  exact hmapped

/-- Hasse derivative of `F * G^(qRank r ^ a')` using the Frobenius power rule and a
reindexing of the Leibniz sum. -/
private lemma hasseDerivRat_mul_frobPow (r a' j : ℕ) (F G : RatFunc Fq) :
    hasseDerivRat (Fq := Fq) j (F * G ^ (qRank (Fq := Fq) r ^ a')) =
      ∑ b ∈ Finset.range (j + 1),
        if qRank (Fq := Fq) r ^ a' * b ≤ j then
          hasseDerivRat (Fq := Fq) (j - qRank (Fq := Fq) r ^ a' * b) F *
            (hasseDerivRat (Fq := Fq) b G) ^ (qRank (Fq := Fq) r ^ a')
        else 0 := by
  classical
  let Q := qRank (Fq := Fq) r ^ a'
  let p := ringChar Fq
  have hp_prime : Nat.Prime p := by
    rcases CharP.char_is_prime_or_zero Fq p with h | h
    · exact h
    · exact absurd h (CharP.char_ne_zero_of_finite Fq p)
  haveI : Fact p.Prime := ⟨hp_prime⟩
  haveI hchar : CharP Fq p := ringChar.charP Fq
  obtain ⟨f, hfprime, hcard⟩ := FiniteField.card Fq p
  let m := (f : ℕ) * r * a'
  have hQm : Q = p ^ m := by
    calc Q = ((Fintype.card Fq) ^ r) ^ a' := rfl
      _ = ((p ^ (f : ℕ)) ^ r) ^ a' := by rw [hcard]
      _ = (p ^ ((f : ℕ) * r)) ^ a' := by
        congr 1
        exact (pow_mul p (f : ℕ) r).symm
      _ = p ^ (((f : ℕ) * r) * a') := (pow_mul p ((f : ℕ) * r) a').symm
      _ = p ^ m := rfl
  have hQpos : 0 < Q := by
    dsimp only [Q, qRank]
    positivity
  have hstep : (∑ i ∈ Finset.range (j + 1),
      hasseDerivRat (Fq := Fq) i F * hasseDerivRat (Fq := Fq) (j - i) (G ^ Q)) =
      ∑ i ∈ Finset.range (j + 1),
        if Q ∣ (j - i) then
          hasseDerivRat (Fq := Fq) i F *
            (hasseDerivRat (Fq := Fq) ((j - i) / Q) G) ^ Q
        else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show G ^ Q = G ^ (p ^ m) from by rw [hQm]]
    rw [hasseDerivRat_frobenius_pow p m (j - i) G]
    rw [hQm]
    split_ifs <;> simp
  rw [hasseDerivRat_mul, hstep]
  -- reindex filtered sum
  let S : Finset ℕ := (Finset.range (j + 1)).filter (fun i => Q ∣ (j - i))
  let T : Finset ℕ := (Finset.range (j + 1)).filter (fun b => Q * b ≤ j)
  have hL : (∑ i ∈ Finset.range (j + 1),
        if Q ∣ (j - i) then
          hasseDerivRat (Fq := Fq) i F *
            (hasseDerivRat (Fq := Fq) ((j - i) / Q) G) ^ Q
        else 0) =
      ∑ i ∈ S,
        hasseDerivRat (Fq := Fq) i F *
          (hasseDerivRat (Fq := Fq) ((j - i) / Q) G) ^ Q := by
    rw [Finset.sum_filter]
  have hR : (∑ b ∈ Finset.range (j + 1),
        if Q * b ≤ j then
          hasseDerivRat (Fq := Fq) (j - Q * b) F *
            (hasseDerivRat (Fq := Fq) b G) ^ Q
        else 0) =
      ∑ b ∈ T,
        hasseDerivRat (Fq := Fq) (j - Q * b) F *
          (hasseDerivRat (Fq := Fq) b G) ^ Q := by
    rw [Finset.sum_filter]
  rw [hL, hR]
  refine Finset.sum_bij' (fun i _ => (j - i) / Q) (fun b _ => j - Q * b) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi ⊢
    obtain ⟨hilt, hdvd⟩ := hi
    have hk : Q * ((j - i) / Q) ≤ j - i := Nat.mul_div_le (j - i) Q
    have hk2 : (j - i) / Q ≤ j - i := Nat.div_le_self (j - i) Q
    have hk3 : (j - i) / Q ≤ j := by omega
    refine ⟨by omega, by omega⟩
  · intro b hb
    rw [Finset.mem_filter, Finset.mem_range] at hb ⊢
    obtain ⟨hblt, hble⟩ := hb
    refine ⟨by omega, ?_⟩
    rw [show j - (j - Q * b) = Q * b by omega]
    exact dvd_mul_right Q b
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨hilt, hdvd⟩ := hi
    have hmul := Nat.mul_div_cancel' hdvd
    omega
  · intro b hb
    rw [Finset.mem_filter] at hb
    obtain ⟨_, hble⟩ := hb
    have h1 : j - (j - Q * b) = Q * b := by omega
    rw [h1, Nat.mul_div_cancel_left b hQpos]
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨hilt, hdvd⟩ := hi
    have hmul := Nat.mul_div_cancel' hdvd
    have h1 : j - Q * ((j - i) / Q) = i := by omega
    rw [h1]

/-- Hasse derivatives of a rational function regular at every prime not dividing its denominator
polynomial remain of the form polynomial / denominator-power. -/
private lemma hasseDerivRat_regular (b p : Polynomial Fq) (hb : b ≠ 0) {y : RatFunc Fq}
    (hy : algebraMap (Polynomial Fq) (RatFunc Fq) b * y =
      algebraMap (Polynomial Fq) (RatFunc Fq) p) (j : ℕ) :
    ∃ q : Polynomial Fq,
      algebraMap (Polynomial Fq) (RatFunc Fq) (b ^ (j + 1)) *
          hasseDerivRat (Fq := Fq) j y =
        algebraMap (Polynomial Fq) (RatFunc Fq) q := by
  classical
  let φ : Polynomial Fq →+* RatFunc Fq := algebraMap (Polynomial Fq) (RatFunc Fq)
  have hbR : φ b ≠ 0 := by
    exact (map_ne_zero_iff φ (IsFractionRing.injective Fq[X] (RatFunc Fq))).mpr hb
  have hy_eq : y = φ p * (φ b)⁻¹ := by
    calc y = (φ b)⁻¹ * (φ b * y) := by
          rw [← mul_assoc, inv_mul_cancel₀ hbR, one_mul]
      _ = (φ b)⁻¹ * φ p := by rw [hy]
      _ = φ p * (φ b)⁻¹ := by ring
  let N : ℕ → Polynomial Fq := fun k =>
    Classical.choose (exists_poly_hasseNumerator (Fq := Fq) k b)
  have hN : ∀ k, hasseNumerator (Fq := Fq) k (φ b) =
      algebraMap (Polynomial Fq) (RatFunc Fq) (N k) := by
    intro k
    exact (Classical.choose_spec (exists_poly_hasseNumerator (Fq := Fq) k b)).1
  refine ⟨∑ i ∈ Finset.range (j + 1),
      Polynomial.hasseDeriv (R := Fq) i p * N (j - i) * b ^ i, ?_⟩
  rw [hy_eq, hasseDerivRat_mul]
  rw [map_sum]
  rw [show algebraMap (Polynomial Fq) (RatFunc Fq) (b ^ (j + 1)) = (φ b) ^ (j + 1) by
    rw [map_pow]]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hile : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [hasseDerivRat_algebraMap_poly (Fq := Fq) i p]
  rw [hasseDerivRat_inv_eq_numerator_div (Fq := Fq) (j - i) (φ b) hbR]
  rw [hN (j - i)]
  rw [map_mul, map_mul, map_pow]
  have hpow : (φ b) ^ (j + 1) * ((φ b) ^ (j - i + 1))⁻¹ = (φ b) ^ i := by
    have hle : j - i + 1 ≤ j + 1 := by omega
    have h := pow_sub₀ (φ b) hbR hle
    rw [show j + 1 - (j - i + 1) = i by omega] at h
    exact h.symm
  rw [div_eq_mul_inv]
  calc (φ b) ^ (j + 1) *
        (algebraMap (Polynomial Fq) (RatFunc Fq) (Polynomial.hasseDeriv (R := Fq) i p) *
          (algebraMap (Polynomial Fq) (RatFunc Fq) (N (j - i)) *
            ((φ b) ^ (j - i + 1))⁻¹))
      = algebraMap (Polynomial Fq) (RatFunc Fq) (Polynomial.hasseDeriv (R := Fq) i p) *
          algebraMap (Polynomial Fq) (RatFunc Fq) (N (j - i)) *
          ((φ b) ^ (j + 1) * ((φ b) ^ (j - i + 1))⁻¹) := by ring
    _ = algebraMap (Polynomial Fq) (RatFunc Fq) (Polynomial.hasseDeriv (R := Fq) i p) *
          algebraMap (Polynomial Fq) (RatFunc Fq) (N (j - i)) * (φ b) ^ i := by rw [hpow]
    _ = algebraMap (Polynomial Fq) (RatFunc Fq) (Polynomial.hasseDeriv (R := Fq) i p) *
          algebraMap (Polynomial Fq) (RatFunc Fq) (N (j - i)) *
          (algebraMap (Polynomial Fq) (RatFunc Fq) b) ^ i := rfl

/-- An element of `K` satisfying a polynomial relation with denominator prime to `π` is
integral at a prime `P` above `π`. -/
private lemma integralAt_of_poly_mul_eq {K : Type*} [Field K] [Algebra (RatFunc Fq) K]
    [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π)
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (hPπ : P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π})
    (b q : Fq[X]) (hπb : ¬ π ∣ b) {y : K}
    (hy : algebraMap Fq[X] K b * y = algebraMap Fq[X] K q) :
    IntegralAt P y := by
  have hmem : algebraMap Fq[X] (integralClosure Fq[X] K) b ∉ P := by
    intro hmem
    have hcomp : b ∈ P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) := hmem
    rw [hPπ, Ideal.mem_span_singleton] at hcomp
    exact hπb hcomp
  refine ⟨algebraMap Fq[X] (integralClosure Fq[X] K) q,
    algebraMap Fq[X] (integralClosure Fq[X] K) b, hmem, ?_⟩
  have hcoe : ∀ r : Fq[X],
      ((algebraMap Fq[X] (integralClosure Fq[X] K) r : integralClosure Fq[X] K) : K) =
        algebraMap Fq[X] K r := by
    intro r
    rw [IsScalarTower.algebraMap_apply Fq[X] (integralClosure Fq[X] K) K r]
    rfl
  rw [hcoe b, hcoe q]
  exact hy

/-- Hasse tail identity: `∂^{[j]} D_{r,N/r+a'}⁻¹` agrees modulo integral elements at
`P` with the convolution of `∂^{[j−Qb]} D_{r,a'}⁻¹` and `(∂^{[b]} D_{r,N/r}⁻¹)^Q`,
`Q = q_r^{a'}`. -/
theorem hasseDerivRat_Drank_add_tail (r N a' j : ℕ) (hr : 0 < r) (hN : 0 < N)
    (hdvd : r ∣ N) (ha' : a' < N / r) {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π)
    (hd : π.natDegree = N) (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (hPπ : P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π})
    (hunram : algebraMap Fq[X] (integralClosure Fq[X] K) π ∉ P ^ 2) :
    IntegralAt P
      (algebraMap (RatFunc Fq) K
          (hasseDerivRat (Fq := Fq) j (DrankRat (Fq := Fq) r (N / r + a'))⁻¹) -
        ∑ b ∈ Finset.range (j + 1),
          if qRank (Fq := Fq) r ^ a' * b ≤ j then
            algebraMap (RatFunc Fq) K
              (hasseDerivRat (Fq := Fq) (j - qRank (Fq := Fq) r ^ a' * b)
                  ((DrankRat (Fq := Fq) r a')⁻¹) *
                (hasseDerivRat (Fq := Fq) b
                  ((DrankRat (Fq := Fq) r (N / r))⁻¹)) ^ (qRank (Fq := Fq) r ^ a'))
          else 0) := by
  classical
  let Q := qRank (Fq := Fq) r ^ a'
  let D1 : RatFunc Fq := DrankRat (Fq := Fq) r (N / r)
  let Da : RatFunc Fq := DrankRat (Fq := Fq) r a'
  let D2 : RatFunc Fq := DrankRat (Fq := Fq) r (N / r + a')
  let y : RatFunc Fq := D2⁻¹ - Da⁻¹ * (D1⁻¹) ^ Q
  obtain ⟨c, b, hπb, hrep⟩ :=
    rank_pole_ratfunc_rep (Fq := Fq) r N a' hr hN hdvd ha' hm hi hd
  have hrep' : algebraMap (Polynomial Fq) (RatFunc Fq) b * y =
      algebraMap (Polynomial Fq) (RatFunc Fq) (-c) := by
    exact hrep
  have hb_ne : b ≠ 0 := fun h0 => hπb (h0 ▸ dvd_zero π)
  obtain ⟨qpoly, hq⟩ := hasseDerivRat_regular (Fq := Fq) b (-c) hb_ne hrep' j
  have hprod : hasseDerivRat (Fq := Fq) j (Da⁻¹ * (D1⁻¹) ^ Q) =
      ∑ b' ∈ Finset.range (j + 1),
        if Q * b' ≤ j then
          hasseDerivRat (Fq := Fq) (j - Q * b') (Da⁻¹) *
            (hasseDerivRat (Fq := Fq) b' (D1⁻¹)) ^ Q
        else 0 := by
    dsimp only [Da, D1, Q]
    exact hasseDerivRat_mul_frobPow r a' j (DrankRat (Fq := Fq) r a')⁻¹
      (DrankRat (Fq := Fq) r (N / r))⁻¹
  have hy_deriv : hasseDerivRat (Fq := Fq) j y =
      hasseDerivRat (Fq := Fq) j D2⁻¹ -
        ∑ b' ∈ Finset.range (j + 1),
          if Q * b' ≤ j then
            hasseDerivRat (Fq := Fq) (j - Q * b') (Da⁻¹) *
              (hasseDerivRat (Fq := Fq) b' (D1⁻¹)) ^ Q
          else 0 := by
    dsimp only [y]
    rw [hasseDerivRat_sub, hprod]
  have htarget : algebraMap (RatFunc Fq) K
        (hasseDerivRat (Fq := Fq) j (DrankRat (Fq := Fq) r (N / r + a'))⁻¹) -
      (∑ b ∈ Finset.range (j + 1),
        if qRank (Fq := Fq) r ^ a' * b ≤ j then
          algebraMap (RatFunc Fq) K
            (hasseDerivRat (Fq := Fq) (j - qRank (Fq := Fq) r ^ a' * b)
                ((DrankRat (Fq := Fq) r a')⁻¹) *
              (hasseDerivRat (Fq := Fq) b
                ((DrankRat (Fq := Fq) r (N / r))⁻¹)) ^ (qRank (Fq := Fq) r ^ a'))
        else 0) =
      algebraMap (RatFunc Fq) K (hasseDerivRat (Fq := Fq) j y) := by
    rw [hy_deriv]
    dsimp only [D2, Da, D1, Q]
    rw [map_sub, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun b' _ => ?_
    split_ifs <;> simp
  have hscalar : ∀ q : Fq[X],
      algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) q) = algebraMap Fq[X] K q := by
    intro q
    rw [← IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K]
  have hqK : algebraMap Fq[X] K (b ^ (j + 1)) *
        algebraMap (RatFunc Fq) K (hasseDerivRat (Fq := Fq) j y) =
      algebraMap Fq[X] K qpoly := by
    have hm := congrArg (algebraMap (RatFunc Fq) K) hq
    rw [map_mul] at hm
    have h1 : algebraMap (RatFunc Fq) K
        (algebraMap (Polynomial Fq) (RatFunc Fq) (b ^ (j + 1))) =
        algebraMap Fq[X] K (b ^ (j + 1)) := hscalar (b ^ (j + 1))
    have h2 : algebraMap (RatFunc Fq) K
        (algebraMap (Polynomial Fq) (RatFunc Fq) qpoly) =
        algebraMap Fq[X] K qpoly := hscalar qpoly
    rw [h1, h2] at hm
    exact hm
  have hπbpow : ¬ π ∣ b ^ (j + 1) := fun h => hπb (hi.prime.dvd_of_dvd_pow h)
  rw [htarget]
  exact integralAt_of_poly_mul_eq (Fq := Fq) hm hi P hPπ (b ^ (j + 1)) qpoly hπbpow hqK

/-- **Integral-away form.** The same Hasse tail congruence with the difference integral
away from `π` (without passing through a prime `P`). -/
theorem hasseDerivRat_Drank_add_tail_integralAway (r N a' j : ℕ) (hr : 0 < r) (hN : 0 < N)
    (hdvd : r ∣ N) (ha' : a' < N / r) {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π)
    (hd : π.natDegree = N) :
    IntegralAway (Fq := Fq) π
      (algebraMap (RatFunc Fq) K
          (hasseDerivRat (Fq := Fq) j (DrankRat (Fq := Fq) r (N / r + a'))⁻¹) -
        ∑ b ∈ Finset.range (j + 1),
          if qRank (Fq := Fq) r ^ a' * b ≤ j then
            algebraMap (RatFunc Fq) K
              (hasseDerivRat (Fq := Fq) (j - qRank (Fq := Fq) r ^ a' * b)
                  ((DrankRat (Fq := Fq) r a')⁻¹) *
                (hasseDerivRat (Fq := Fq) b
                  ((DrankRat (Fq := Fq) r (N / r))⁻¹)) ^ (qRank (Fq := Fq) r ^ a'))
          else 0) := by
  classical
  let Q := qRank (Fq := Fq) r ^ a'
  let D1 : RatFunc Fq := DrankRat (Fq := Fq) r (N / r)
  let Da : RatFunc Fq := DrankRat (Fq := Fq) r a'
  let D2 : RatFunc Fq := DrankRat (Fq := Fq) r (N / r + a')
  let y : RatFunc Fq := D2⁻¹ - Da⁻¹ * (D1⁻¹) ^ Q
  obtain ⟨c, b, hπb, hrep⟩ :=
    rank_pole_ratfunc_rep (Fq := Fq) r N a' hr hN hdvd ha' hm hi hd
  have hrep' : algebraMap (Polynomial Fq) (RatFunc Fq) b * y =
      algebraMap (Polynomial Fq) (RatFunc Fq) (-c) := by
    exact hrep
  have hb_ne : b ≠ 0 := fun h0 => hπb (h0 ▸ dvd_zero π)
  obtain ⟨qpoly, hq⟩ := hasseDerivRat_regular (Fq := Fq) b (-c) hb_ne hrep' j
  have hprod : hasseDerivRat (Fq := Fq) j (Da⁻¹ * (D1⁻¹) ^ Q) =
      ∑ b' ∈ Finset.range (j + 1),
        if Q * b' ≤ j then
          hasseDerivRat (Fq := Fq) (j - Q * b') (Da⁻¹) *
            (hasseDerivRat (Fq := Fq) b' (D1⁻¹)) ^ Q
        else 0 := by
    dsimp only [Da, D1, Q]
    exact hasseDerivRat_mul_frobPow r a' j (DrankRat (Fq := Fq) r a')⁻¹
      (DrankRat (Fq := Fq) r (N / r))⁻¹
  have hy_deriv : hasseDerivRat (Fq := Fq) j y =
      hasseDerivRat (Fq := Fq) j D2⁻¹ -
        ∑ b' ∈ Finset.range (j + 1),
          if Q * b' ≤ j then
            hasseDerivRat (Fq := Fq) (j - Q * b') (Da⁻¹) *
              (hasseDerivRat (Fq := Fq) b' (D1⁻¹)) ^ Q
          else 0 := by
    dsimp only [y]
    rw [hasseDerivRat_sub, hprod]
  have htarget : algebraMap (RatFunc Fq) K
        (hasseDerivRat (Fq := Fq) j (DrankRat (Fq := Fq) r (N / r + a'))⁻¹) -
      (∑ b ∈ Finset.range (j + 1),
        if qRank (Fq := Fq) r ^ a' * b ≤ j then
          algebraMap (RatFunc Fq) K
            (hasseDerivRat (Fq := Fq) (j - qRank (Fq := Fq) r ^ a' * b)
                ((DrankRat (Fq := Fq) r a')⁻¹) *
              (hasseDerivRat (Fq := Fq) b
                ((DrankRat (Fq := Fq) r (N / r))⁻¹)) ^ (qRank (Fq := Fq) r ^ a'))
        else 0) =
      algebraMap (RatFunc Fq) K (hasseDerivRat (Fq := Fq) j y) := by
    rw [hy_deriv]
    dsimp only [D2, Da, D1, Q]
    rw [map_sub, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun b' _ => ?_
    split_ifs <;> simp
  have hscalar : ∀ q : Fq[X],
      algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) q) = algebraMap Fq[X] K q := by
    intro q
    rw [← IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K]
  have hqK : algebraMap Fq[X] K (b ^ (j + 1)) *
        algebraMap (RatFunc Fq) K (hasseDerivRat (Fq := Fq) j y) =
      algebraMap Fq[X] K qpoly := by
    have hm := congrArg (algebraMap (RatFunc Fq) K) hq
    rw [map_mul] at hm
    have h1 : algebraMap (RatFunc Fq) K
        (algebraMap (Polynomial Fq) (RatFunc Fq) (b ^ (j + 1))) =
        algebraMap Fq[X] K (b ^ (j + 1)) := hscalar (b ^ (j + 1))
    have h2 : algebraMap (RatFunc Fq) K
        (algebraMap (Polynomial Fq) (RatFunc Fq) qpoly) =
        algebraMap Fq[X] K qpoly := hscalar qpoly
    rw [h1, h2] at hm
    exact hm
  have hπbpow : ¬ π ∣ b ^ (j + 1) := fun h => hπb (hi.prime.dvd_of_dvd_pow h)
  rw [htarget]
  have hxeq : (algebraMap (RatFunc Fq) K) (algebraMap Fq[X] (RatFunc Fq) (b ^ (j + 1))) *
        algebraMap (RatFunc Fq) K (hasseDerivRat j y) =
      (algebraMap (RatFunc Fq) K) (algebraMap Fq[X] (RatFunc Fq) qpoly) := by
    rw [hscalar (b ^ (j + 1)), hscalar qpoly]
    exact hqK
  refine ⟨b ^ (j + 1), hπbpow, ?_⟩
  refine ⟨Polynomial.X - Polynomial.C qpoly, Polynomial.monic_X_sub_C qpoly, ?_⟩
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
  exact sub_eq_zero.mpr hxeq

/-- The operators `V_{r,j,b}`: coefficient at `τ^t` is
`∂^{[j−Qb]} D_{r,a'}⁻¹` when `p^t = q_r^{a'} = Q` and `Q b ≤ j`, else `0`. -/
noncomputable def VrankOp (C : Type*) [Field C] [Algebra (RatFunc Fq) C]
    (p r j b : ℕ) : SkewSeries C p :=
  ⟨fun t => by
    classical
    exact if h : ∃ a : ℕ, p ^ t = qRank (Fq := Fq) r ^ a ∧
        qRank (Fq := Fq) r ^ a * b ≤ j then
      let a := Nat.find h
      algebraMap (RatFunc Fq) C
        (hasseDerivRat (Fq := Fq) (j - qRank (Fq := Fq) r ^ a * b)
          (DrankRat (Fq := Fq) r a)⁻¹)
    else 0⟩

variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

/-- `V_{r,j,0} = E_{r,j}`. -/
theorem VrankOp_zero_eq_expRankOp (p r j : ℕ) (hr : 0 < r) :
    VrankOp (Fq := Fq) C p r j 0 = expRankOp (Fq := Fq) C p r j := by
  ext t
  by_cases h : ∃ a, p ^ t = qRank (Fq := Fq) r ^ a
  · have hv : ∃ a, p ^ t = qRank (Fq := Fq) r ^ a ∧
        qRank (Fq := Fq) r ^ a * 0 ≤ j := by
      obtain ⟨a, ha⟩ := h
      exact ⟨a, ha, by omega⟩
    simp only [VrankOp, expRankOp, expRankCoeff]
    rw [dif_pos hv, dif_pos h]
    have hfind : Nat.find hv = Nat.find h := by
      apply Nat.find_congr'
      intro a
      simp
    rw [hfind]
    simp
  · have hv : ¬ ∃ a, p ^ t = qRank (Fq := Fq) r ^ a ∧
        qRank (Fq := Fq) r ^ a * 0 ≤ j := by
      rintro ⟨a, ha, _⟩
      exact h ⟨a, ha⟩
    simp only [VrankOp, expRankOp, expRankCoeff]
    rw [dif_neg hv, dif_neg h]
    simp

/-- `V_{r,j,j} = 1` for `j > 0`. -/
theorem VrankOp_self_eq_one (p r j : ℕ) [Fact p.Prime] (hr : 0 < r) (hj : 0 < j) :
    VrankOp (Fq := Fq) C p r j j = 1 := by
  have hq : 1 < qRank (Fq := Fq) r := by
    dsimp [qRank]
    exact Nat.one_lt_pow (by omega) Fintype.one_lt_card
  ext t
  by_cases ht : t = 0
  · subst t
    have hs : ∃ a, p ^ 0 = qRank (Fq := Fq) r ^ a ∧
        qRank (Fq := Fq) r ^ a * j ≤ j := by
      exact ⟨0, by simp, by simp⟩
    have hfind : Nat.find hs = 0 := by
      have hmin := Nat.find_min' hs (m := 0) (by simp)
      omega
    have hfind0 : ∀ h : ∃ a, p ^ 0 = qRank (Fq := Fq) r ^ a ∧
        qRank (Fq := Fq) r ^ a * j ≤ j, Nat.find h = 0 := by
      intro h
      have hmin := Nat.find_min' h (m := 0) (by simp)
      omega
    simp only [VrankOp]
    rw [dif_pos hs]
    change algebraMap (RatFunc Fq) C
      (hasseDerivRat (Fq := Fq) (j - qRank (Fq := Fq) r ^ Nat.find hs * j)
        (DrankRat (Fq := Fq) r (Nat.find hs))⁻¹) =
      (1 : SkewSeries C p).coeff 0
    rw [hfind]
    simp [DrankRat, Drank, hasseDerivRat_zero, SkewSeries.coeff_one]
  · have hnone : ¬ ∃ a, p ^ t = qRank (Fq := Fq) r ^ a ∧
        qRank (Fq := Fq) r ^ a * j ≤ j := by
      rintro ⟨a, hpow, hle⟩
      have hle' : qRank (Fq := Fq) r ^ a * j ≤ 1 * j := by simpa using hle
      have hqa_le : qRank (Fq := Fq) r ^ a ≤ 1 :=
        Nat.le_of_mul_le_mul_right hle' hj
      have hqa : qRank (Fq := Fq) r ^ a = 1 := by
        have hqpos : 0 < qRank (Fq := Fq) r := by omega
        have hpos : 0 < qRank (Fq := Fq) r ^ a := Nat.pow_pos hqpos
        omega
      have ha : a = 0 := (Nat.pow_right_inj hq).mp (by simpa using hqa)
      subst a
      have hpt : p ^ t = 1 := by simpa using hpow
      have ht0 : t = 0 :=
        (Nat.pow_right_inj (Fact.out : Nat.Prime p).one_lt).mp (by simpa using hpt)
      exact ht ht0
    simp [VrankOp, hnone, SkewSeries.coeff_one, ht]

/-- Every supported coefficient of `V_{r,j,b}` is integral away from a degree-`N`
prime once the corresponding factorial index `r*a` is below `N`. -/
theorem VrankOp_coeff_integralAway (p r j b t : ℕ) [Fact p.Prime] (hr : 0 < r)
    {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π)
    (hbound : ∀ a, p ^ t = qRank (Fq := Fq) r ^ a →
      qRank (Fq := Fq) r ^ a * b ≤ j → r * a < π.natDegree) :
    IntegralAway π ((VrankOp (Fq := Fq) K p r j b).coeff t) := by
  classical
  by_cases hs : ∃ a, p ^ t = qRank (Fq := Fq) r ^ a ∧
      qRank (Fq := Fq) r ^ a * b ≤ j
  · let a := Nat.find hs
    have haSpec := Nat.find_spec hs
    have hra : r * a < π.natDegree := hbound a haSpec.1 haSpec.2
    have hN : 0 < π.natDegree := by
      simpa [Polynomial.degree_eq_natDegree hi.ne_zero] using
        Polynomial.degree_pos_of_irreducible hi
    have hπD : ¬ π ∣ Drank (Fq := Fq) r a :=
      not_dvd_Drank_of_mul_lt r π.natDegree a hr hN hm hi rfl hra
    have hDne : Drank (Fq := Fq) r a ≠ 0 := Drank_ne_zero r hr a
    have hDmap :
        algebraMap (Polynomial Fq) (RatFunc Fq) (Drank (Fq := Fq) r a) ≠ 0 := by
      exact (map_ne_zero_iff (algebraMap (Polynomial Fq) (RatFunc Fq))
        (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).mpr hDne
    have hrep : algebraMap (Polynomial Fq) (RatFunc Fq)
        (Drank (Fq := Fq) r a) *
          (DrankRat (Fq := Fq) r a)⁻¹ =
        algebraMap (Polynomial Fq) (RatFunc Fq) (1 : Polynomial Fq) := by
      change algebraMap (Polynomial Fq) (RatFunc Fq) (Drank (Fq := Fq) r a) *
          (algebraMap (Polynomial Fq) (RatFunc Fq) (Drank (Fq := Fq) r a))⁻¹ = _
      rw [mul_inv_cancel₀ hDmap, map_one]
    let k := j - qRank (Fq := Fq) r ^ a * b
    obtain ⟨qpoly, hregular⟩ := hasseDerivRat_regular (Fq := Fq)
      (Drank (Fq := Fq) r a) 1 hDne hrep k
    have hden : ¬ π ∣ (Drank (Fq := Fq) r a) ^ (k + 1) := by
      intro hdiv
      exact hπD (hi.prime.dvd_of_dvd_pow hdiv)
    have hregular' :
        algebraMap (Polynomial Fq) (RatFunc Fq)
            ((Drank (Fq := Fq) r a) ^ (k + 1)) *
          hasseDerivRat (Fq := Fq) k (DrankRat (Fq := Fq) r a)⁻¹ =
        algebraMap (Polynomial Fq) (RatFunc Fq) qpoly := by
      simpa only [map_one, mul_one] using hregular
    have hAtPoly : CarlitzAxSchanuel.Arithmetic.IntegralAtPoly π
        (hasseDerivRat (Fq := Fq) k (DrankRat (Fq := Fq) r a)⁻¹) :=
      ⟨qpoly, (Drank (Fq := Fq) r a) ^ (k + 1), hden, hregular'⟩
    have haway := CarlitzAxSchanuel.integralAway_of_integralAtPoly
      (Fq := Fq) (K := K) (π := π)
      (hasseDerivRat (Fq := Fq) k (DrankRat (Fq := Fq) r a)⁻¹) hAtPoly
    have hcoeff : (VrankOp (Fq := Fq) K p r j b).coeff t =
        algebraMap (RatFunc Fq) K
          (hasseDerivRat (Fq := Fq) k (DrankRat (Fq := Fq) r a)⁻¹) := by
      simp [VrankOp, hs, a, k]
    rw [hcoeff]
    exact haway
  · have hzero : CarlitzAxSchanuel.IntegralAway (Fq := Fq) (K := K) π (0 : K) := by
      refine ⟨1, ?_, ?_⟩
      · intro hdiv
        exact hi.not_isUnit (isUnit_of_dvd_one hdiv)
      · dsimp [RingHom.IsIntegralElem]
        exact ⟨Polynomial.X, Polynomial.monic_X, by simp⟩
    have hcoeff : (VrankOp (Fq := Fq) K p r j b).coeff t = 0 := by
      simp [VrankOp, hs]
    simpa [hcoeff] using hzero

/-- Exact normalized Hasse expansion identity. With `D = D_{r,N/r} = T · U`,
`e = p^m`, `Q = q^N`, `a_ν = Σ_{ℓ<e} γ_{νℓ}^e θ^ℓ`,
`(∂^{[b]} D⁻¹)^e · Σ_ν a_ν c_ν^Q = Σ_{h<e} (−1)^h N_b^e U^{-e(b+1)} V_h^e / T^{e(b+1)−h}`. -/
theorem hasse_expansion_identity (p m : ℕ) [Fact p.Prime] [CharP K p]
    (r N b : ℕ) (hr : 0 < r) (hN : 0 < N) (hdvd : r ∣ N)
    (hdiv : p ^ m ∣ Fintype.card Fq ^ N)
    {n : ℕ} (γ : Fin n → ℕ → K) (c : Fin n → K) :
    (algebraMap (RatFunc Fq) K
        (hasseDerivRat (Fq := Fq) b ((DrankRat (Fq := Fq) r (N / r))⁻¹))) ^ (p ^ m) *
        ∑ ν : Fin n,
          (∑ ℓ ∈ Finset.range (p ^ m),
            γ ν ℓ ^ (p ^ m) *
              (algebraMap (RatFunc Fq) K RatFunc.X) ^ ℓ) *
            c ν ^ (Fintype.card Fq ^ N) =
      ∑ h ∈ Finset.range (p ^ m), (-1) ^ h *
        ((algebraMap (RatFunc Fq) K
            (hasseNumerator (Fq := Fq) b (DrankRat (Fq := Fq) r (N / r)))) ^ (p ^ m) /
          (algebraMap Fq[X] K (Urank (Fq := Fq) r N)) ^ (p ^ m * (b + 1))) *
        (∑ ℓ ∈ Finset.range (p ^ m),
            (Nat.choose ℓ h : K) *
              ((algebraMap (RatFunc Fq) K RatFunc.X) ^
                (Fintype.card Fq ^ N / p ^ m)) ^ (ℓ - h) *
              ∑ ν : Fin n, γ ν ℓ * c ν ^ (Fintype.card Fq ^ N / p ^ m)) ^ (p ^ m) /
          (algebraMap Fq[X] K (Carlitz.bracket Fq N)) ^
          (p ^ m * (b + 1) - h) := by
  classical
  set Q := Fintype.card Fq ^ N with hQ
  set e := p ^ m with he
  set θ : K := algebraMap (RatFunc Fq) K RatFunc.X with hθ
  set T : K := algebraMap Fq[X] K (Carlitz.bracket Fq N) with hTdef
  set U : K := algebraMap Fq[X] K (Urank (Fq := Fq) r N) with hUdef
  have hQe : Q / e * e = Q := Nat.div_mul_cancel hdiv
  have hfrob_sum : ∀ {ι : Type} (s : Finset ι) (u : ι → K),
      (∑ i ∈ s, u i) ^ e = ∑ i ∈ s, u i ^ e := by
    intro ι s u
    simpa only [iterateFrobenius_def] using map_sum (iterateFrobenius K p m) u s
  have hT : T = θ ^ Q - θ := by
    rw [hTdef, IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K]
    simp [Carlitz.bracket, Carlitz.q, hθ, RatFunc.algebraMap_X, hQ]
  have hD : algebraMap (RatFunc Fq) K (DrankRat (Fq := Fq) r (N / r)) = T * U := by
    change algebraMap (RatFunc Fq) K
      (algebraMap Fq[X] (RatFunc Fq) (Drank (Fq := Fq) r (N / r))) = T * U
    rw [← IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K,
      Drank_div_eq_bracket_mul_Urank r N hr hN hdvd, map_mul, hTdef, hUdef]
  have hDrankRatne : DrankRat (Fq := Fq) r (N / r) ≠ 0 := by
    rw [DrankRat]
    exact (map_ne_zero_iff _ (IsFractionRing.injective Fq[X] (RatFunc Fq))).2
      (Drank_ne_zero r hr (N / r))
  have hDne : algebraMap (RatFunc Fq) K (DrankRat (Fq := Fq) r (N / r)) ≠ 0 := by
    exact (map_ne_zero_iff _ (algebraMap (RatFunc Fq) K).injective).2 hDrankRatne
  have hTU : T ≠ 0 ∧ U ≠ 0 := by
    rw [hD] at hDne
    exact mul_ne_zero_iff.mp hDne
  obtain ⟨hT0, hU0⟩ := hTU
  have hinner :
      ∑ ν : Fin n, (∑ ℓ ∈ Finset.range e, γ ν ℓ ^ e * θ ^ ℓ) * c ν ^ Q =
        ∑ ℓ ∈ Finset.range e, (θ ^ Q - T) ^ ℓ *
          (∑ ν : Fin n, γ ν ℓ * c ν ^ (Q / e)) ^ e := by
    have hθT : θ ^ Q - T = θ := by rw [hT]; ring
    simp only [hθT, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [hfrob_sum]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [mul_pow, ← pow_mul, hQe]
    ring
  have hS4b := CarlitzAxSchanuel.Arithmetic.sum_pow_mul_pow_eq (R := K) p m
    (θ ^ (Q / e)) T (fun ℓ => ∑ ν : Fin n, γ ν ℓ * c ν ^ (Q / e))
  have hy : (θ ^ (Q / e)) ^ e = θ ^ Q := by rw [← pow_mul, hQe]
  rw [hy] at hS4b
  rw [← he] at hS4b
  rw [hasseDerivRat_inv_eq_numerator_div (Fq := Fq) b
    (DrankRat (Fq := Fq) r (N / r)) hDrankRatne]
  rw [map_div₀, map_pow]
  rw [hinner, hS4b, hD, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h hh => ?_
  have hh' : h < e := Finset.mem_range.mp hh
  have hA : h ≤ e * (b + 1) := by
    exact hh'.le.trans (Nat.le_mul_of_pos_right e (Nat.succ_pos b))
  have hTe : T ^ (e * (b + 1)) = T ^ (e * (b + 1) - h) * T ^ h := by
    rw [← pow_add, Nat.sub_add_cancel hA]
  rw [Nat.mul_succ, Nat.mul_comm e b] at hTe ⊢
  rw [div_eq_mul_inv, div_eq_mul_inv, neg_pow]
  have hsum :
      (∑ ℓ ∈ Finset.range e, (Nat.choose ℓ h : K) *
        (θ ^ (Q / e)) ^ (ℓ - h) * ∑ ν : Fin n, γ ν ℓ * c ν ^ (Q / e)) =
      ∑ ℓ ∈ Finset.range e, (θ ^ (Q / e)) ^ (ℓ - h) *
        (Nat.choose ℓ h : K) * ∑ ν : Fin n, γ ν ℓ * c ν ^ (Q / e) := by
    apply Finset.sum_congr rfl
    intro ℓ _
    ring
  field_simp [hT0, hU0, hTe]
  rw [hsum]
  have hbe : b * e + e = e * (b + 1) := by
    rw [Nat.mul_succ, Nat.mul_comm e b]
  have hA' : h ≤ b * e + e := by rw [hbe]; exact hA
  have hTpos : T ^ h * T ^ (b * e + e - h) = T ^ (b * e + e) := by
    rw [← pow_add, Nat.add_sub_of_le hA']
  have hTinv : T⁻¹ ^ (b * e) * T⁻¹ ^ e = (T ^ (b * e + e))⁻¹ := by
    rw [← pow_add, inv_pow]
  have hUcan : U ^ (b * e) * U ^ e * U⁻¹ ^ (b * e) * U⁻¹ ^ e = 1 := by
    calc
      _ = (U ^ (b * e) * U ^ e) * (U⁻¹ ^ (b * e) * U⁻¹ ^ e) := by ring
      _ = U ^ (b * e + e) * (U ^ (b * e + e))⁻¹ := by
        rw [← pow_add, ← pow_add, inv_pow]
      _ = 1 := by rw [hbe]; exact mul_inv_cancel₀ (pow_ne_zero _ hU0)
  have hTcan : T ^ h * T ^ (b * e + e - h) * T⁻¹ ^ (b * e) * T⁻¹ ^ e = 1 := by
    calc
      _ = (T ^ h * T ^ (b * e + e - h)) * (T⁻¹ ^ (b * e) * T⁻¹ ^ e) := by ring
      _ = T ^ (b * e + e) * (T ^ (b * e + e))⁻¹ := by rw [hTpos, hTinv]
      _ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hT0)
  have hcancel :
      T ^ h * T ^ (b * e + e - h) * U ^ (b * e) * U ^ e *
        T⁻¹ ^ (b * e) * T⁻¹ ^ e * U⁻¹ ^ (b * e) * U⁻¹ ^ e = 1 := by
    calc
      _ = (T ^ h * T ^ (b * e + e - h) * T⁻¹ ^ (b * e) * T⁻¹ ^ e) *
          (U ^ (b * e) * U ^ e * U⁻¹ ^ (b * e) * U⁻¹ ^ e) := by ring
      _ = 1 := by rw [hTcan, hUcan]; norm_num
  calc
    _ = (algebraMap (RatFunc Fq) K
          (hasseNumerator b (DrankRat (Fq := Fq) r (N / r))) ^ e) *
        (T ^ h * T ^ (b * e + e - h) * U ^ (b * e) * U ^ e *
          T⁻¹ ^ (b * e) * T⁻¹ ^ e * U⁻¹ ^ (b * e) * U⁻¹ ^ e) *
        (∑ x ∈ Finset.range e, θ ^ (Q / e * (x - h)) * (x.choose h : K) *
          ∑ ν : Fin n, γ ν x * c ν ^ (Q / e)) ^ e := by ring
    _ = _ := by rw [hcancel]; ring

/-- Shifted leading-term extraction for one indexed normalized pole expansion. For
`e = p^m`, if the lower jets `H_{i,h}` vanish at `P` for `h < h₀`, then after multiplying by
`T^(e-h₀)` the expansion is congruent modulo `P` to its `h₀`-term
`(-1)^h₀ U^(-e) H_{i,h₀}`. The outer `p^i`-power is applied later in the collision lemma. -/
theorem inPrime_rankShifted_expansion [IsDedekindDomain (integralClosure Fq[X] K)]
    [IsFractionRing (integralClosure Fq[X] K) K] (p m i : ℕ) [Fact p.Prime] [CharP K p]
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime] (hP : P ≠ ⊥)
    (T : integralClosure Fq[X] K) (hT : T ∈ P) (hT2 : T ∉ P ^ 2) (U : K)
    (hU : IntegralAt P U) (hU' : IntegralAt P U⁻¹) (V H : ℕ → ℕ → K)
    (hV : ∀ h < p ^ m, IntegralAt P (V i h))
    (hVH : ∀ h < p ^ m, InPrime P (V i h ^ (p ^ m) - H i h))
    (h₀ : ℕ) (hh₀ : h₀ < p ^ m)
    (hlow : ∀ h < h₀, InPrime P (H i h)) :
    InPrime P ((T : K) ^ (p ^ m - h₀) *
      (∑ h ∈ Finset.range (p ^ m),
        (-1) ^ h * U⁻¹ ^ (p ^ m) * V i h ^ (p ^ m) /
          (T : K) ^ (p ^ m - h)) -
      (-1) ^ h₀ * U⁻¹ ^ (p ^ m) * H i h₀) := by
  exact CarlitzAxSchanuel.Arithmetic.inPrime_shifted_expansion
    (Fq := Fq) (K := K) p m P hP T hT hT2 U hU hU'
    (fun h => V i h) (fun h => H i h)
    (fun h hh => hV h hh) (fun h hh => hVH h hh) h₀ hh₀ (fun h hh => hlow h hh)

/-- The rank-`r`, derivative-`b`, Frobenius-`i` local jet. Its coefficient data are the
`(r,b,i)` component of the Hasse expansion, and the jet order is measured at exponent `p^m`;
`i` records the outer Frobenius power in the collision sum. This specializes the `jetH`
to the derivative-indexed family. -/
noncomputable def rankJetH (p m r b i : ℕ) {n : ℕ}
    (γ : ℕ → ℕ → ℕ → Fin n → ℕ → K) (c : ℕ → ℕ → ℕ → Fin n → K)
    (σ : K ≃ₐ[RatFunc Fq] K) (h : ℕ) : K :=
  CarlitzAxSchanuel.Arithmetic.jetH p m (γ r b i) (c r b i) σ h

/-- The normalized coefficient polynomial whose `p^m`-th power reduces to
`rankJetH p m r b i ... σ h` at a degree-`N` Frobenius prime. -/
noncomputable def rankJetV (p m r b i N : ℕ) {n : ℕ}
    (γ : ℕ → ℕ → ℕ → Fin n → ℕ → K) (c : ℕ → ℕ → ℕ → Fin n → K) (h : ℕ) : K :=
  ∑ ℓ ∈ Finset.range (p ^ m), (Nat.choose ℓ h : K) *
    ((algebraMap (RatFunc Fq) K RatFunc.X) ^
      (Fintype.card Fq ^ N / p ^ m)) ^ (ℓ - h) *
    ∑ ν, γ r b i ν ℓ * c r b i ν ^ (Fintype.card Fq ^ N / p ^ m)

/-- At a degree-`N` prime with Frobenius `σ`, the normalized rank-`r`,
derivative-`b`, Frobenius-`i` coefficient `rankJetV` reduces after taking its `p^m`-th
power to the corresponding derivative jet `rankJetH`. This is the `jetH` congruence
with the rank and derivative indices carried by the coefficient family. -/
theorem inPrime_rankJetV_pow_sub_rankJetH (p m r b i N : ℕ) [Fact p.Prime] [CharP K p]
    (hN : 1 ≤ N) (hdiv : p ^ m ∣ Fintype.card Fq ^ N) {π : Fq[X]}
    (hm : π.Monic) (hi : Irreducible π) (hd : π.natDegree = N)
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (hPπ : P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π})
    (σ : K ≃ₐ[RatFunc Fq] K)
    (hfrob : ∀ y : K, IntegralAt P y →
      InPrime P (σ y - y ^ (Fintype.card Fq ^ N)))
    {n : ℕ} (γ : ℕ → ℕ → ℕ → Fin n → ℕ → K)
    (c : ℕ → ℕ → ℕ → Fin n → K)
    (hγ : ∀ ν ℓ, IntegralAt P (γ r b i ν ℓ))
    (hc : ∀ ν, IntegralAt P (c r b i ν)) (h : ℕ) :
    InPrime P (rankJetV (Fq := Fq) (K := K) p m r b i N γ c h ^ (p ^ m) -
      rankJetH (Fq := Fq) (K := K) p m r b i γ c σ h) := by
  simpa [rankJetV, rankJetH] using
    (CarlitzAxSchanuel.Arithmetic.inPrime_pow_sub_jetH (Fq := Fq) (K := K)
      p m N hN hdiv hm hi hd P hPπ σ hfrob
      (γ r b i) (c r b i) hγ hc h)

/-- Multi-rank collision of maximal pole terms. Indices are triples `(r,b,i)`;
the pole weight is `p^i (e - h_{r,b,i})`. If the terms outside the active jet set are integral,
and the active leading terms have denominator `U_r^e`, integrality of the full Frobenius sum
forces the maximal-weight leading terms to cancel. Their `p^i`-powers have denominator
`U_r^(e p^i)`, as required for the collision polynomial. -/
theorem inPrime_multiRank_collision (p e : ℕ) [Fact p.Prime] [CharP K p]
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (T : integralClosure Fq[X] K) (hT : T ∈ P)
    (I J₀ : Finset (ℕ × ℕ × ℕ)) (hJ₀ : J₀ ⊆ I) (hne : J₀.Nonempty)
    (X H : ℕ × ℕ × ℕ → K) (U : ℕ → K) (hf : ℕ × ℕ × ℕ → ℕ)
    (hhf : ∀ x ∈ J₀, hf x < e)
    (hlead : ∀ x ∈ J₀, InPrime P ((T : K) ^ (e - hf x) * X x -
      (-1) ^ hf x * (U x.1)⁻¹ ^ e * H x))
    (hLeadInt : ∀ x ∈ J₀, IntegralAt P ((-1) ^ hf x * (U x.1)⁻¹ ^ e * H x))
    (hint : ∀ x ∈ I, x ∉ J₀ → IntegralAt P (X x))
    (hsum : IntegralAt P (∑ x ∈ I, X x ^ (p ^ x.2.2))) :
    InPrime P (∑ x ∈ J₀.filter (fun x =>
      p ^ x.2.2 * (e - hf x) = J₀.sup (fun x => p ^ x.2.2 * (e - hf x))),
      ((-1) ^ hf x * (U x.1)⁻¹ ^ e * H x) ^ (p ^ x.2.2)) := by
  classical
  let weight : ℕ × ℕ × ℕ → ℕ := fun x => p ^ x.2.2
  let lead : ℕ × ℕ × ℕ → K := fun x => (-1) ^ hf x * (U x.1)⁻¹ ^ e * H x
  let M : ℕ := J₀.sup (fun x => weight x * (e - hf x))
  have hMdef : M = J₀.sup (fun x => p ^ x.2.2 * (e - hf x)) := by
    simp only [M, weight]
  obtain ⟨x₀, hx₀, hMx₀⟩ :=
    Finset.exists_mem_eq_sup J₀ hne (fun x => weight x * (e - hf x))
  have hweight : ∀ x, 1 ≤ weight x := by
    intro x
    exact Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hMpos : 1 ≤ M := by
    rw [hMdef, hMx₀]
    exact Nat.mul_pos (hweight x₀) (by have := hhf x₀ hx₀; omega)
  have hTk : InPrime P (T : K) := inPrime_of_mem T hT
  have hTM : InPrime P ((T : K) ^ M) := inPrime_pow' hTk hMpos
  let Y : ℕ × ℕ × ℕ → K := fun x => (T : K) ^ M * X x ^ weight x
  let c : ℕ × ℕ × ℕ → K := fun x =>
    if weight x * (e - hf x) = M then lead x ^ weight x else 0
  have hJ : ∑ x ∈ J₀.filter (fun x => weight x * (e - hf x) = M), lead x ^ weight x =
      ∑ x ∈ J₀, c x := by
    rw [Finset.sum_filter]
  have hout : ∀ x ∈ I \ J₀, InPrime P (Y x) := by
    intro x hx
    have hxI : x ∈ I ∧ x ∉ J₀ := Finset.mem_sdiff.mp hx
    have h := inPrime_mul_left (integralAt_pow (hint x hxI.1 hxI.2) (weight x)) hTM
    simpa only [Y, mul_comm] using h
  have hin : ∀ x ∈ J₀, InPrime P (Y x - c x) := by
    intro x hx
    have hle : weight x * (e - hf x) ≤ M :=
      Finset.le_sup (f := fun y => weight y * (e - hf y)) hx
    have hdiff : InPrime P (((T : K) ^ (e - hf x) * X x) ^ (weight x) - lead x ^ (weight x)) := by
      dsimp [weight]
      rw [← sub_pow_char_pow]
      exact inPrime_pow' (hlead x hx) (hweight x)
    have hYeq : Y x = (T : K) ^ (M - weight x * (e - hf x)) *
        ((T : K) ^ (e - hf x) * X x) ^ (weight x) := by
      show (T : K) ^ M * X x ^ (weight x) = _
      rw [mul_pow, ← pow_mul, mul_comm (e - hf x) (weight x), ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel hle]
    by_cases heq : weight x * (e - hf x) = M
    · have hc : c x = lead x ^ (weight x) := by simp [c, heq]
      rw [hc, hYeq, heq, Nat.sub_self, pow_zero, one_mul]
      exact hdiff
    · have hc : c x = 0 := by simp [c, heq]
      rw [hc, sub_zero, hYeq]
      have hd : 1 ≤ M - weight x * (e - hf x) := by omega
      have hpowInt : IntegralAt P (((T : K) ^ (e - hf x) * X x) ^ (weight x)) := by
        have hadd := integralAt_add (integralAt_of_inPrime hdiff)
          (integralAt_pow (hLeadInt x hx) (weight x))
        simpa [lead] using hadd
      have hmul := inPrime_mul_left hpowInt (inPrime_pow' hTk hd)
      simpa only [mul_comm] using hmul
  have hS : InPrime P ((T : K) ^ M * ∑ x ∈ I, X x ^ (weight x)) := by
    have h := inPrime_mul_left hsum hTM
    rw [mul_comm] at h
    exact h
  have hsplit : ∑ x ∈ J₀, Y x =
      (T : K) ^ M * ∑ x ∈ I, X x ^ (weight x) - ∑ x ∈ I \ J₀, Y x := by
    have h1 := Finset.sum_sdiff hJ₀ (f := Y)
    have h2 : ∑ x ∈ I, Y x = (T : K) ^ M * ∑ x ∈ I, X x ^ (weight x) := by
      rw [Finset.mul_sum]
    rw [← h2, ← h1]
    ring
  have hfinal : ∑ x ∈ J₀, c x =
      (T : K) ^ M * ∑ x ∈ I, X x ^ (weight x) - ∑ x ∈ I \ J₀, Y x -
        ∑ x ∈ J₀, (Y x - c x) := by
    rw [Finset.sum_sub_distrib, hsplit]
    ring
  have hsumc : InPrime P (∑ x ∈ J₀, c x) := by
    rw [hfinal]
    exact inPrime_sub' (inPrime_sub' hS (inPrime_sum' _ _ hout)) (inPrime_sum' _ _ hin)
  rw [← hJ] at hsumc
  simpa [M, weight, lead, inv_pow] using hsumc

end CarlitzAxSchanuel

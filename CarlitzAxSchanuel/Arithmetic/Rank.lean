module

public import CarlitzAxSchanuel.Arithmetic.SeparationLeaves
public import CarlitzAxSchanuel.Skew.Basic

@[expose] public section

set_option warningAsError false

/-!
# Steps of the rank proposition

The algebraic steps of the rank condition: Schur identity, pole identity, coefficient
expansion, and the generalized inverse of the operator matrix.
-/

namespace CarlitzAxSchanuel.Arithmetic

open Polynomial SkewSeries

/-- L2.R2. **Schur identity.** If `LM = 0` and `MR = 0`, then
`L₀ M R₀ = (L₀ − L) M (R₀ − R)` (any ring, rectangular matrices). -/
theorem schur_identity {D : Type*} [Ring D] {a b c d : ℕ}
    (L L₀ : Matrix (Fin a) (Fin b) D) (M : Matrix (Fin b) (Fin c) D)
    (R R₀ : Matrix (Fin c) (Fin d) D) (hL : L * M = 0) (hR : M * R = 0) :
    L₀ * M * R₀ = (L₀ - L) * M * (R₀ - R) := by
  have h1 : L * M * R₀ = 0 := by rw [hL, Matrix.zero_mul]
  have h2 : L₀ * M * R = 0 := by rw [Matrix.mul_assoc, hR, Matrix.mul_zero]
  have h3 : L * M * R = 0 := by rw [hL, Matrix.zero_mul]
  simp only [Matrix.sub_mul, Matrix.mul_sub, h1, h2, h3, sub_zero]

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- `x ∈ k` is integral at the monic irreducible `π`: `x = a/b` with `π ∤ b`. -/
def IntegralAtPoly (π : Fq[X]) (x : RatFunc Fq) : Prop :=
  ∃ a b : Fq[X], ¬ π ∣ b ∧ algebraMap Fq[X] (RatFunc Fq) b * x = algebraMap Fq[X] (RatFunc Fq) a

/-- L2.R3. **Pole identity** (pole identity). For `π` monic irreducible of degree `N` and `j < N`,
`D_{N+j}⁻¹ − D_j⁻¹ d_N^{q^j}` is integral at `π`. Uses F4–F6:
`D_{N+j} = D_N^{q^j} K_j(T_{N+j})` and `K_j(T_{N+j}) ≡ K_j(T_j) = D_j (mod π^{q^j})`. -/
theorem pole_identity (N j : ℕ) (hN : 1 ≤ N) (hj : j < N) {π : Fq[X]} (hm : π.Monic)
    (hi : Irreducible π) (hd : π.natDegree = N) :
    IntegralAtPoly π ((Dk Fq (N + j))⁻¹ -
      (Dk Fq j)⁻¹ * ((Dk Fq N)⁻¹) ^ (Fintype.card Fq ^ j)) := by
  set Q := Fintype.card Fq ^ j with hQ
  have hQpos : 0 < Q := pow_pos Fintype.card_pos _
  obtain ⟨hπD, hπ2D⟩ := irreducible_dvd_D N hN hm hi hd
  obtain ⟨u, hu⟩ := hπD
  have hπu : ¬ π ∣ u := by
    rintro ⟨w, hw⟩
    exact hπ2D ⟨w, by rw [hu, hw]; ring⟩
  set A : Fq[X] := (Carlitz.K Fq j).eval (Carlitz.Tpow Fq (N + j)) with hA
  set B : Fq[X] := Carlitz.D (Fq := Fq) j with hB
  have hDadd : Carlitz.D (Fq := Fq) (N + j) = Carlitz.D (Fq := Fq) N ^ Q * A := D_add N j
  have hBK : (Carlitz.K Fq j).eval (Carlitz.Tpow Fq j) = B := K_eval_Tpow j
  have hπB : ¬ π ∣ B := not_dvd_D_of_lt hj hm hi hd
  -- A - B is divisible by π^Q
  have hbr : π ∣ Carlitz.bracket Fq N :=
    (irreducible_dvd_bracket_iff N hN hm hi).2 (by rw [hd])
  have hdiv : π ^ Q ∣ A - B := by
    have h1 : Carlitz.Tpow Fq (N + j) - Carlitz.Tpow Fq j ∣ A - B := by
      rw [← hBK]; exact Polynomial.sub_dvd_eval_sub _ _ _
    rw [Tpow_add_sub] at h1
    exact (pow_dvd_pow_of_dvd hbr Q).trans h1
  obtain ⟨c, hc⟩ := hdiv
  have hπA : ¬ π ∣ A := by
    intro h
    apply hπB
    have h2 : π ∣ π ^ Q * c := Dvd.dvd.mul_right (dvd_pow_self π hQpos.ne') c
    have : B = A - π ^ Q * c := by rw [← hc]; ring
    rw [this]; exact dvd_sub h h2
  have hπ0 : π ≠ 0 := hi.ne_zero
  have hA0 : A ≠ 0 := fun h => hπA (h ▸ dvd_zero π)
  have hB0 : B ≠ 0 := fun h => hπB (h ▸ dvd_zero π)
  have hu0 : u ≠ 0 := fun h => hπu (h ▸ dvd_zero π)
  refine ⟨-c, u ^ Q * A * B, ?_, ?_⟩
  · intro h
    rcases hi.prime.dvd_or_dvd h with h | h
    · rcases hi.prime.dvd_or_dvd h with h | h
      · exact hπu (hi.prime.dvd_of_dvd_pow h)
      · exact hπA h
    · exact hπB h
  · set φ := algebraMap Fq[X] (RatFunc Fq) with hφ
    have hφ0 : ∀ x : Fq[X], x ≠ 0 → φ x ≠ 0 := fun x hx =>
      (map_ne_zero_iff φ (IsFractionRing.injective Fq[X] (RatFunc Fq))).mpr hx
    have hDN : Dk Fq N = φ π * φ u := by
      show φ (Carlitz.D (Fq := Fq) N) = _
      rw [hu, map_mul]
    have hDNj : Dk Fq (N + j) = (φ π * φ u) ^ Q * φ A := by
      show φ (Carlitz.D (Fq := Fq) (N + j)) = _
      rw [hDadd, map_mul, map_pow, ← hDN]; rfl
    have hDj : Dk Fq j = φ B := rfl
    have hAB : φ A = φ B + φ π ^ Q * φ c := by
      have : A = B + π ^ Q * c := by rw [← hc]; ring
      rw [this, map_add, map_mul, map_pow]
    rw [hDNj, hDj, hDN]
    have h1 := hφ0 π hπ0
    have h2 := hφ0 u hu0
    have h3 := hφ0 A hA0
    have h4 := hφ0 B hB0
    simp only [map_mul, map_pow, map_neg, inv_pow, mul_pow]
    have h1' := pow_ne_zero Q h1
    have h2' := pow_ne_zero Q h2
    rw [hAB] at h3 ⊢
    field_simp
    ring

/-- Helper for L2.R4: the coefficient of `U · const d` is `Uₙ d^{p^n}`. -/
lemma coeff_mul_const_aux {C : Type*} [CommRing C] {p : ℕ} [Fact p.Prime] [CharP C p]
    (U : SkewSeries C p) (d : C) (n : ℕ) :
    (U * const d).coeff n = U.coeff n * d ^ (p ^ n) := by
  rw [SkewSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
      (fun ij : ℕ × ℕ => U.coeff ij.1 * (const d).coeff ij.2 ^ (p ^ ij.1))]
  rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (Nat.lt_succ_self n))]
  · simp [SkewSeries.const]
  · intro i hi hin
    have hi' : i < n + 1 := Finset.mem_range.mp hi
    have hne : n - i ≠ 0 := by omega
    simp [SkewSeries.const, hne, zero_pow (pow_ne_zero i (Fact.out : p.Prime).ne_zero)]

/-- L2.R4. **Coefficient expansion** . In `C⟦τ⟧`, the coefficient of `τ^{h+s}` in
`U · d · τ^h · R` is `Σ_{i+j=s} Uᵢ d^{p^i} Rⱼ^{p^{i+h}}`. -/
theorem coeff_mul_const_tau_pow_mul {C : Type*} [CommRing C] {p : ℕ} [Fact p.Prime] [CharP C p]
    (U R : SkewSeries C p) (d : C) (h s : ℕ) :
    (U * const d * tau ^ h * R).coeff (h + s) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal s,
        U.coeff x.1 * d ^ (p ^ x.1) * R.coeff x.2 ^ (p ^ (x.1 + h)) := by
  rw [SkewSeries.coeff_mul]
  refine Eq.trans (Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk _ _) ?_
  symm
  refine Eq.trans (Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk _ _) ?_
  symm
  simp only
  rw [show (h + s).succ = h + (s + 1) by omega, Finset.sum_range_add]
  rw [Finset.sum_eq_zero, zero_add]
  · apply Finset.sum_congr rfl
    intro k hk
    have hk' : k < s + 1 := Finset.mem_range.mp hk
    rw [show h + s - (h + k) = s - k by omega, add_comm h k,
      (SkewSeries.coeff_mul_tau_pow (U * const d) h k).1, coeff_mul_const_aux, pow_add, pow_mul]
  · intro k hk
    have hk' : k < h := Finset.mem_range.mp hk
    rw [(SkewSeries.coeff_mul_tau_pow (U * const d) h 0).2 k hk']
    simp

variable {K : Type*} [Field K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
  [IsScalarTower Fq[X] (RatFunc Fq) K]

/-- Helper for L2.R1: `0` is integral at `P`. -/
lemma integralAt_zero' (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime] :
    IntegralAt P (0 : K) :=
  ⟨0, 1, P.ne_top_iff_one.mp (Ideal.IsPrime.ne_top ‹_›), by simp⟩

/-- Helper for L2.R1: `1` is integral at `P`. -/
lemma integralAt_one' (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime] :
    IntegralAt P (1 : K) :=
  ⟨1, 1, P.ne_top_iff_one.mp (Ideal.IsPrime.ne_top ‹_›), by simp⟩

/-- Helper for L2.R1: integrality at `P` is closed under negation. -/
lemma integralAt_neg' {P : Ideal (integralClosure Fq[X] K)} [P.IsPrime] {x : K}
    (hx : IntegralAt P x) : IntegralAt P (-x) := by
  obtain ⟨a, b, hb, h⟩ := hx
  exact ⟨-a, b, hb, by push_cast; rw [mul_neg, h]⟩

/-- Helper for L2.R1: integrality at `P` is closed under powers. -/
lemma integralAt_pow' {P : Ideal (integralClosure Fq[X] K)} [P.IsPrime] {x : K}
    (hx : IntegralAt P x) (n : ℕ) : IntegralAt P (x ^ n) := by
  induction n with
  | zero => simpa using integralAt_one' P
  | succ n ih => rw [pow_succ]; exact integralAt_mul ih hx

/-- L2.R1. **Integrality of skew inverses.** If all coefficients of `a ∈ K⟦τ⟧` are integral at `P`
and the constant coefficient is a unit at `P`, then `a` has a two-sided inverse whose coefficients
are all integral at `P`. (The recursions for the coefficients of the inverse use only `p`-th
powers and the inverse of `a₀`.) -/
theorem exists_inverse_integralAt {p : ℕ} [Fact p.Prime] [CharP K p]
    {P : Ideal (integralClosure Fq[X] K)} [P.IsPrime] (a : SkewSeries K p)
    (ha : ∀ n, IntegralAt P (a.coeff n)) (h0 : a.coeff 0 ≠ 0)
    (h0inv : IntegralAt P (a.coeff 0)⁻¹) :
    ∃ b : SkewSeries K p, a * b = 1 ∧ b * a = 1 ∧ ∀ n, IntegralAt P (b.coeff n) := by
  obtain ⟨u, hu⟩ := (isUnit_of_coeff_zero_ne_zero a h0 : IsUnit a)
  have hab : a * (↑u⁻¹ : SkewSeries K p) = 1 := by rw [← hu]; simp
  have hba : (↑u⁻¹ : SkewSeries K p) * a = 1 := by rw [← hu]; simp
  refine ⟨↑u⁻¹, hab, hba, ?_⟩
  set b : SkewSeries K p := ↑u⁻¹ with hbdef
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      have h := congrArg (fun z => z.coeff 0) hab
      simp only [SkewSeries.coeff_mul, SkewSeries.coeff_one] at h
      simp at h
      have : b.coeff 0 = (a.coeff 0)⁻¹ := by
        field_simp; linear_combination h
      rw [this]; exact h0inv
    | succ n =>
      have h := congrArg (fun z => z.coeff (n + 1)) hab
      simp only [SkewSeries.coeff_mul, SkewSeries.coeff_one] at h
      rw [Finset.Nat.sum_antidiagonal_succ] at h
      simp only [pow_zero, pow_one, Nat.succ_ne_zero, ite_false] at h
      have hb : b.coeff (n + 1) = -(a.coeff 0)⁻¹ *
          ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
            a.coeff (x.1 + 1) * b.coeff x.2 ^ (p ^ (x.1 + 1)) := by
        field_simp
        linear_combination h
      rw [hb]
      refine integralAt_mul (integralAt_neg' h0inv) ?_
      refine Finset.sum_induction _ (IntegralAt P) (fun x y hx hy => integralAt_add hx hy)
        (integralAt_zero' P) ?_
      intro x hx
      have hx2 : x.2 < n + 1 := by
        have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx; omega
      exact integralAt_mul (ha _) (integralAt_pow' (ih _ hx2) _)

end CarlitzAxSchanuel.Arithmetic

module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.Pole
public import CarlitzAxSchanuel.MixedRank.Arithmetic.SeparationDefs

@[expose] public section

set_option warningAsError false

set_option maxHeartbeats 2000000

/-!
# Normalized leading collision coefficients for mixed ranks

We define the normalized leading collision coefficients `leadCoeff p m bmax γ c σ r i ρ`
(the `J_{r i ρ}`) from the rank jets `rankJetH`, and prove the
residue-field leading-pole equation.

The main theorem `inPrime_leading_collision` extracts from the integrality hypothesis at a
single prime `P` (above a degree-`N` prime `π` with Frobenius `σ`) the vanishing modulo `P`
of the top-weight leading terms.  The proof combines the exact expansion `hasse_expansion_identity`, the Hasse numerator congruence `hasseNumerator_Drank_mod_prime`, the rank jet
congruence, and the local leading-term extraction `inPrime_rankShifted_expansion`,
with a weighted version of the multi-rank collision lemma.
-/

namespace CarlitzAxSchanuel

open Polynomial CarlitzAxSchanuel.Arithmetic

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- Weighted version.  Indices `x ∈ I` carry a pole exponent `w x > 0`, an outer
Frobenius power `qpow x = p^{i_x}` and a leading term `lead x`.  If `T^(w x) * X x ≡ lead x`
at `P` for `x ∈ J₀`, the remaining terms `X x` are integral at `P`, and
`Σ_{x∈I} X x^(qpow x)` is integral at `P`, then the leading terms of maximal pole weight
`w x * qpow x` cancel modulo `P`. -/
theorem inPrime_weighted_collision {K : Type*} [Field K] [Algebra (RatFunc Fq) K]
    [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    {ι : Type*} (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (T : integralClosure Fq[X] K) (hT : T ∈ P)
    (I J₀ : Finset ι) (hJ₀ : J₀ ⊆ I) (hne : J₀.Nonempty)
    (X lead : ι → K) (w qpow : ι → ℕ)
    (hw : ∀ x ∈ J₀, 0 < w x)
    (hq : ∀ x ∈ J₀, 0 < qpow x)
    (hlead : ∀ x ∈ J₀, InPrime P ((T : K) ^ (w x) * X x - lead x))
    (hLeadInt : ∀ x ∈ J₀, IntegralAt P (lead x))
    (hint : ∀ x ∈ I, x ∉ J₀ → IntegralAt P (X x))
    (hsum : IntegralAt P (∑ x ∈ I, X x ^ (qpow x))) :
    InPrime P (∑ x ∈ J₀.filter (fun x =>
      w x * qpow x = J₀.sup (fun x => w x * qpow x)),
      lead x ^ (qpow x)) := by
  classical
  let weight : ι → ℕ := fun x => qpow x
  let M : ℕ := J₀.sup (fun x => weight x * w x)
  have hMdef : M = J₀.sup (fun x => w x * qpow x) := by
    simp only [M, weight, mul_comm]
  obtain ⟨x₀, hx₀, hMx₀⟩ :=
    Finset.exists_mem_eq_sup J₀ hne (fun x => weight x * w x)
  have hMpos : 1 ≤ M := by
    change 1 ≤ J₀.sup (fun x => weight x * w x)
    rw [hMx₀]
    exact Nat.mul_pos (hq x₀ hx₀) (hw x₀ hx₀)
  have hTk : InPrime P (T : K) := inPrime_of_mem T hT
  have hTM : InPrime P ((T : K) ^ M) := inPrime_pow' hTk hMpos
  let Y : ι → K := fun x => (T : K) ^ M * X x ^ weight x
  let c : ι → K := fun x =>
    if weight x * w x = M then lead x ^ weight x else 0
  have hJ : ∑ x ∈ J₀.filter (fun x => weight x * w x = M), lead x ^ weight x =
      ∑ x ∈ J₀, c x := by
    rw [Finset.sum_filter]
  have hout : ∀ x ∈ I \ J₀, InPrime P (Y x) := by
    intro x hx
    have hxI : x ∈ I ∧ x ∉ J₀ := Finset.mem_sdiff.mp hx
    have h := inPrime_mul_left (integralAt_pow (hint x hxI.1 hxI.2) (weight x)) hTM
    simpa only [Y, mul_comm] using h
  have hin : ∀ x ∈ J₀, InPrime P (Y x - c x) := by
    intro x hx
    have hle : weight x * w x ≤ M :=
      Finset.le_sup (f := fun y => weight y * w y) hx
    have hTint : IntegralAt P ((T : K) ^ (w x)) := integralAt_pow (integralAt_of_mem T) (w x)
    have hTX_int : IntegralAt P ((T : K) ^ (w x) * X x) := by
      have h := integralAt_add (integralAt_of_inPrime (hlead x hx)) (hLeadInt x hx)
      rwa [sub_add_cancel] at h
    have hdiff : InPrime P (((T : K) ^ (w x) * X x) ^ (weight x) -
        lead x ^ (weight x)) := by
      have hgeom : IntegralAt P (∑ k ∈ Finset.range (weight x),
          ((T : K) ^ (w x) * X x) ^ k * lead x ^ (weight x - 1 - k)) :=
        integralAt_sum' _ _ fun k _ =>
          integralAt_mul (integralAt_pow hTX_int k)
            (integralAt_pow (hLeadInt x hx) (weight x - 1 - k))
      have hmul := inPrime_mul_left hgeom (hlead x hx)
      have hpow : ((T : K) ^ (w x) * X x) ^ (weight x) - lead x ^ (weight x) =
          ((T : K) ^ (w x) * X x - lead x) *
            ∑ k ∈ Finset.range (weight x),
              ((T : K) ^ (w x) * X x) ^ k * lead x ^ (weight x - 1 - k) := by
        have hqpos : 0 < weight x := hq x hx
        obtain ⟨q', hq'⟩ : ∃ q', weight x = q' + 1 := ⟨weight x - 1, by omega⟩
        conv_lhs => rw [show weight x = q' + 1 from hq']
        conv_rhs => rw [show weight x = q' + 1 from hq']
        rw [← geom_sum₂_mul]
        exact mul_comm _ _
      rw [hpow]
      simpa only [mul_comm] using hmul
    have hYeq : Y x = (T : K) ^ (M - weight x * w x) *
        ((T : K) ^ (w x) * X x) ^ (weight x) := by
      show (T : K) ^ M * X x ^ (weight x) = _
      rw [mul_pow, ← pow_mul, mul_comm (w x) (weight x), ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel hle]
    by_cases heq : weight x * w x = M
    · have hc : c x = lead x ^ weight x := by simp [c, heq]
      rw [hc, hYeq, heq, Nat.sub_self, pow_zero, one_mul]
      exact hdiff
    · have hc : c x = 0 := by simp [c, heq]
      rw [hc, sub_zero, hYeq]
      have hd : 1 ≤ M - weight x * w x := by omega
      have hpowInt : IntegralAt P (((T : K) ^ (w x) * X x) ^ (weight x)) := by
        have h := integralAt_add (integralAt_of_inPrime hdiff)
          (integralAt_pow (hLeadInt x hx) (weight x))
        rwa [sub_add_cancel] at h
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
  simpa [M, weight, mul_comm] using hsumc



section Definitions

variable {K : Type*} [Field K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
  [IsScalarTower Fq[X] (RatFunc Fq) K]

/-- `x ∈ Fq[X]` maps to `0` in `K` iff it is `0`. -/
lemma algebraMap_FqX_K_eq_zero_iff (x : Fq[X]) :
    algebraMap Fq[X] K x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K] at h
    have h1 : algebraMap Fq[X] (RatFunc Fq) x = 0 :=
      (algebraMap (RatFunc Fq) K).injective (by simpa using h)
    exact (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq)) (by simpa using h1)
  · intro h; simp [h]

/-- Rank-dependent-family form of `rankJetH`: the `h`-th binomial jet of the
rank-`r`, outer-index `i`, derivative-order `b` coefficient family. -/
noncomputable def rankJetHf (p m : ℕ) {n : ℕ → ℕ} (r i b : ℕ)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) (h : ℕ) : K :=
  CarlitzAxSchanuel.Arithmetic.jetH p m (γ r i b) (c r i b) σ h

/-- Rank-dependent-family form of `rankJetV`: the normalized coefficient polynomial whose
`p^m`-th power reduces to `rankJetHf` at a degree-`N` Frobenius prime. -/
noncomputable def rankJetVf (p m N : ℕ) {n : ℕ → ℕ} (r i b : ℕ)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K) (h : ℕ) : K :=
  ∑ ℓ ∈ Finset.range (p ^ m), (Nat.choose ℓ h : K) *
    ((algebraMap (RatFunc Fq) K RatFunc.X) ^
      (Fintype.card Fq ^ N / p ^ m)) ^ (ℓ - h) *
    ∑ ν : Fin (n r), γ r i b ν ℓ * c r i b ν ^ (Fintype.card Fq ^ N / p ^ m)

/-- The normalized leading collision coefficient `J_{r i ρ}`: sum over the
derivative orders `b ≤ bmax r` and jet indices `h < p^m` with `p^m * (b + 1) - h = ρ` of
`(-1)^h` times the rank jet `rankJetHf`.  (The sign `(-1)^{h p^i}` retained in the collision
equation arises as the `p^i`-th power of `(-1)^h`.) -/
noncomputable def leadCoeff (p m : ℕ) {n : ℕ → ℕ} (bmax : ℕ → ℕ)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) (r i ρ : ℕ) : K :=
  ∑ b ∈ Finset.range (bmax r + 1),
    ∑ h ∈ Finset.range (p ^ m),
      if p ^ m * (b + 1) - h = ρ then
        (-1) ^ h * rankJetHf (Fq := Fq) (K := K) p m r i b γ c σ h
      else 0

/-- The unnormalized Hasse term `W_{r i b} = (∂^{[b]}d_{r,N})^{p^m} Σ_ν a c^{q^N}` at degree
`N`. -/
noncomputable def hasseTerm (p m N : ℕ) {n : ℕ → ℕ} (r i b : ℕ)
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K) : K :=
  (algebraMap (RatFunc Fq) K (dRankHasse (Fq := Fq) r N b)) ^ (p ^ m) *
    ∑ ν : Fin (n r), a r i b ν * c r i b ν ^ (Fintype.card Fq ^ N)

/-- The expansion `X_{r i b} = T^{p^m b} W_{r i b}`, including the unit factor
`C = N_b U^{-b}` (where `N_b` is the Hasse numerator and `U = Urank r N`).  Its `p^m`-th power
factor `C^{p^m}` cancels the `U`-power in the Hasse expansion, leaving the residue `U^{-p^m}`
independent of `b`. -/
noncomputable def hasseNormExpansion (p m N : ℕ) {n : ℕ → ℕ} (r i b : ℕ)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K) : K :=
  let U : K := algebraMap Fq[X] K (Urank (Fq := Fq) r N)
  let T : K := algebraMap Fq[X] K (Carlitz.bracket (Fq := Fq) N)
  let C : K := algebraMap (RatFunc Fq) K
      (hasseNumerator (Fq := Fq) b (DrankRat (Fq := Fq) r (N / r))) * U⁻¹ ^ b
  ∑ h ∈ Finset.range (p ^ m),
    (-1) ^ h * U⁻¹ ^ (p ^ m) * (C * rankJetVf (Fq := Fq) (K := K) p m N r i b γ c h) ^ (p ^ m) /
      T ^ (p ^ m - h)

/-- Whether the triple `(r, i, b)` has a nonzero rank jet for `σ`. -/
def activeF (p m : ℕ) {n : ℕ → ℕ}
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) (r i b : ℕ) : Prop :=
  ∃ h, h < p ^ m ∧ rankJetHf (Fq := Fq) (K := K) p m r i b γ c σ h ≠ 0

/-- The first jet index `h < p^m` with a nonzero rank jet (or `0` when inactive). -/
noncomputable def firstJetF (p m : ℕ) {n : ℕ → ℕ}
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) (r i b : ℕ) : ℕ := by
  classical
  exact if h : activeF (Fq := Fq) (K := K) p m γ c σ r i b then Nat.find h else 0

/-- Total pole weight bound of the triple `(r, i, b)`: `p^i (p^m(b+1) - h₀)` for active
triples with first jet `h₀`, and the bound `p^i p^m b` for inactive triples. -/
noncomputable def poleWeightF (p m : ℕ) {n : ℕ → ℕ}
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) (r i b : ℕ) : ℕ := by
  classical
  exact if activeF (Fq := Fq) (K := K) p m γ c σ r i b then
    p ^ i * (p ^ m * (b + 1) - firstJetF (Fq := Fq) (K := K) p m γ c σ r i b)
  else p ^ i * (p ^ m * b)

/-- The leading term of the triple `(r, i, b)`: `(-1)^h₀ U^{-p^m} H_{h₀}` if active, and the
normalized expansion `hasseNormExpansion` if inactive. -/
noncomputable def leadingTermF (p m N : ℕ) {n : ℕ → ℕ}
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) (r i b : ℕ) : K := by
  classical
  exact if h : activeF (Fq := Fq) (K := K) p m γ c σ r i b then
    (-1) ^ (Nat.find h) *
      (algebraMap Fq[X] K (Urank (Fq := Fq) r N))⁻¹ ^ (p ^ m) *
      rankJetHf (Fq := Fq) (K := K) p m r i b γ c σ (Nat.find h)
  else hasseNormExpansion (Fq := Fq) (K := K) p m N r i b γ c

/-- The set of active index triples `(r, i, b)` at degree `N`. -/
def tripleSet (bmax : ℕ → ℕ) (R I : Finset ℕ) (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (R.filter (fun r => r ∣ N)).biUnion (fun r =>
    I.biUnion (fun i => (Finset.range (bmax r + 1)).image (fun b => (r, i, b))))

lemma mem_tripleSet {bmax : ℕ → ℕ} {R I : Finset ℕ} {N : ℕ} {x : ℕ × ℕ × ℕ} :
    x ∈ tripleSet bmax R I N ↔
      x.1 ∈ R ∧ x.1 ∣ N ∧ x.2.1 ∈ I ∧ x.2.2 ∈ Finset.range (bmax x.1 + 1) := by
  rcases x with ⟨r, i, b⟩
  simp only [tripleSet, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image,
    Finset.mem_range]
  constructor
  · rintro ⟨r', hr', i', hi', b', hb', h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨hr'.1, hr'.2, hi', hb'⟩
  · rintro ⟨hr, hdvd, hi, hb⟩
    exact ⟨r, ⟨hr, hdvd⟩, i, hi, b, hb, rfl⟩

/-- Reindex a sum over `tripleSet` as nested sums. -/
lemma sum_tripleSet {M : Type*} [AddCommMonoid M] (bmax : ℕ → ℕ) (R I : Finset ℕ) (N : ℕ)
    (f : ℕ → ℕ → ℕ → M) :
    ∑ x ∈ tripleSet bmax R I N, f x.1 x.2.1 x.2.2 =
      ∑ r ∈ R.filter (fun r => r ∣ N), ∑ i ∈ I,
        ∑ b ∈ Finset.range (bmax r + 1), f r i b := by
  classical
  unfold tripleSet
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_image]
      intro b₁ _ b₂ _ h
      have h2 := (Prod.mk.injEq r (i, b₁) r (i, b₂)).mp h
      exact ((Prod.mk.injEq i b₁ i b₂).mp h2.2).2
    · intro i hi i' hi' hne
      refine Finset.disjoint_left.mpr ?_
      intro x hx hx'
      simp only [Finset.mem_image] at hx hx'
      obtain ⟨b, _, rfl⟩ := hx
      obtain ⟨b', _, hb⟩ := hx'
      have h2 := (Prod.mk.injEq r (i', b') r (i, b)).mp hb
      have hi2 : i' = i := ((Prod.mk.injEq i' b' i b).mp h2.2).1
      exact hne hi2.symm
  · intro r hr r' hr' hne
    refine Finset.disjoint_left.mpr ?_
    intro x hx hx'
    simp only [Finset.mem_biUnion, Finset.mem_image] at hx hx'
    obtain ⟨i, _, b, _, rfl⟩ := hx
    obtain ⟨i', _, b', _, hb⟩ := hx'
    have h1 := (Prod.mk.injEq r' (i', b') r (i, b)).mp hb
    exact hne h1.1.symm


/-- Unfold `hasseNormExpansion` in terms of the local `U`, `T` and `N_b`:
`X_{r i b} = Σ_{h<p^m} (-1)^h U^{-e} (N_b U^{-b} V_h)^e / T^{e-h}`. -/
lemma hasseNormExpansion_eq (p m N r i b : ℕ) {n : ℕ → ℕ}
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K) :
    hasseNormExpansion (Fq := Fq) (K := K) p m N r i b γ c =
      ∑ h ∈ Finset.range (p ^ m),
        (-1) ^ h *
          (algebraMap Fq[X] K (Urank (Fq := Fq) r N))⁻¹ ^ (p ^ m) *
          ((algebraMap (RatFunc Fq) K
              (hasseNumerator (Fq := Fq) b (DrankRat (Fq := Fq) r (N / r))) *
            (algebraMap Fq[X] K (Urank (Fq := Fq) r N))⁻¹ ^ b) *
            rankJetVf (Fq := Fq) (K := K) p m N r i b γ c h) ^ (p ^ m) /
        (algebraMap Fq[X] K (Carlitz.bracket (Fq := Fq) N)) ^ (p ^ m - h) := rfl

/-- The exact Hasse expansion says `W_{r i b} = T^{-p^m b} X_{r i b}`. -/
theorem hasseTerm_eq_normExpansion
    (p m N r i b : ℕ) [Fact p.Prime] [CharP K p]
    (hr : 0 < r) (hN : 0 < N) (hdvd : r ∣ N) (hdiv : p ^ m ∣ Fintype.card Fq ^ N)
    {n : ℕ → ℕ} (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (ha : ∀ ν : Fin (n r), a r i b ν =
      ∑ ℓ ∈ Finset.range (p ^ m),
        γ r i b ν ℓ ^ (p ^ m) * (algebraMap (RatFunc Fq) K RatFunc.X) ^ ℓ)
    (hU0 : algebraMap Fq[X] K (Urank (Fq := Fq) r N) ≠ 0) :
    hasseTerm (Fq := Fq) (K := K) p m N r i b a c =
      (algebraMap Fq[X] K (Carlitz.bracket (Fq := Fq) N))⁻¹ ^ (p ^ m * b) *
        hasseNormExpansion (Fq := Fq) (K := K) p m N r i b γ c := by
  classical
  have hT0 : algebraMap Fq[X] K (Carlitz.bracket (Fq := Fq) N) ≠ 0 := by
    intro h
    have hbr : Carlitz.bracket (Fq := Fq) N ≠ 0 := by
      apply Carlitz.bracket_ne_zero
      have hq2 : 1 < Carlitz.q Fq := by
        simpa [Carlitz.q] using Fintype.one_lt_card (α := Fq)
      calc 1 < Carlitz.q Fq := hq2
        _ = Carlitz.q Fq ^ 1 := (pow_one _).symm
        _ ≤ Carlitz.q Fq ^ N := Nat.pow_le_pow_right (by omega) hN
    exact hbr ((algebraMap_FqX_K_eq_zero_iff (Fq := Fq) (K := K) _).mp h)
  set e := p ^ m with he
  set T : K := algebraMap Fq[X] K (Carlitz.bracket (Fq := Fq) N) with hTdef
  set U : K := algebraMap Fq[X] K (Urank (Fq := Fq) r N) with hUdef
  set Nb : K := algebraMap (RatFunc Fq) K
    (hasseNumerator (Fq := Fq) b (DrankRat (Fq := Fq) r (N / r))) with hNbdef
  set V : ℕ → K := fun h => rankJetVf (Fq := Fq) (K := K) p m N r i b γ c h with hVdef
  have hterm : hasseTerm (Fq := Fq) (K := K) p m N r i b a c =
      (algebraMap (RatFunc Fq) K (hasseDerivRat (Fq := Fq) b
        ((DrankRat (Fq := Fq) r (N / r))⁻¹))) ^ e *
        ∑ ν : Fin (n r), (∑ ℓ ∈ Finset.range e,
          γ r i b ν ℓ ^ e * (algebraMap (RatFunc Fq) K RatFunc.X) ^ ℓ) *
          c r i b ν ^ (Fintype.card Fq ^ N) := by
    dsimp only [hasseTerm, dRankHasse]
    rw [← he]
    congr 1
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [ha ν]
  rw [hterm]
  have hExp := hasse_expansion_identity (Fq := Fq) (K := K) p m r N b hr hN hdvd hdiv
    (γ r i b) (c r i b)
  have hExp' : (algebraMap (RatFunc Fq) K (hasseDerivRat (Fq := Fq) b
        ((DrankRat (Fq := Fq) r (N / r))⁻¹))) ^ e *
        ∑ ν : Fin (n r), (∑ ℓ ∈ Finset.range e,
          γ r i b ν ℓ ^ e * (algebraMap (RatFunc Fq) K RatFunc.X) ^ ℓ) *
          c r i b ν ^ (Fintype.card Fq ^ N) =
      ∑ h ∈ Finset.range e,
        (-1) ^ h * (Nb ^ e / U ^ (e * (b + 1))) * V h ^ e / T ^ (e * (b + 1) - h) := by
    simpa only [V, rankJetVf, T, U, Nb] using hExp
  have hNE :
      hasseNormExpansion (Fq := Fq) (K := K) p m N r i b γ c =
        ∑ h ∈ Finset.range e,
          (-1) ^ h * U⁻¹ ^ e * ((Nb * U⁻¹ ^ b) * V h) ^ e / T ^ (e - h) := by
    dsimp only [hasseNormExpansion, T, U, Nb, V]
  rw [hExp', hNE, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h hh => ?_
  have hh' : h < e := Finset.mem_range.mp hh
  have hEb : e * (b + 1) = e * b + e := by ring
  have hE1 : e * (b + 1) - h = e * b + (e - h) := by
    have : e * (b + 1) = e * b + e := hEb
    omega
  rw [hE1, hEb]
  have hUinv : U * U⁻¹ = 1 := mul_inv_cancel₀ hU0
  have hTinv : T * T⁻¹ = 1 := mul_inv_cancel₀ hT0
  rw [inv_pow, inv_pow, inv_pow]
  field_simp
  rw [← hEb, ← hE1, div_pow, div_eq_mul_inv, ← pow_mul]
  have hUfull : U ^ (e * (b + 1)) * (U ^ (b * e))⁻¹ = U ^ e := by
    have h1 : e * (b + 1) = e + b * e := by ring
    rw [h1, pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hU0), mul_one]
  rw [show U ^ (e * (b + 1)) * T ^ (e * (b + 1) - h) *
        ((Nb * V h) ^ e * (U ^ (b * e))⁻¹) =
      (U ^ (e * (b + 1)) * (U ^ (b * e))⁻¹) * T ^ (e * (b + 1) - h) *
        (Nb * V h) ^ e by ring]
  rw [hUfull, hE1, pow_add]
  ring


/-- `θ = algebraMap RatFunc K X` is integral at every prime `P` of `O_K`. -/
lemma integralAt_theta (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime] :
    IntegralAt P (algebraMap (RatFunc Fq) K RatFunc.X) := by
  have h1 : IntegralAt P ((algebraMap Fq[X] (integralClosure Fq[X] K)
      Polynomial.X : integralClosure Fq[X] K) : K) := integralAt_of_mem _
  have h2 : ((algebraMap Fq[X] (integralClosure Fq[X] K)
      Polynomial.X : integralClosure Fq[X] K) : K) =
      algebraMap (RatFunc Fq) K RatFunc.X := by
    show algebraMap Fq[X] K Polynomial.X = algebraMap (RatFunc Fq) K RatFunc.X
    rw [IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K, RatFunc.algebraMap_X]
  rwa [h2] at h1

/-- `rankJetVf` is integral at `P` when all its coefficient data are integral at `P`. -/
lemma integralAt_rankJetVf (p m N : ℕ) [Fact p.Prime] [CharP K p]
    (hdiv : p ^ m ∣ Fintype.card Fq ^ N)
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    {n : ℕ → ℕ} (r i b : ℕ)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (hγ : ∀ ν ℓ, IntegralAt P (γ r i b ν ℓ))
    (hc : ∀ ν, IntegralAt P (c r i b ν)) (h : ℕ) :
    IntegralAt P (rankJetVf (Fq := Fq) (K := K) p m N r i b γ c h) := by
  classical
  have hθint : IntegralAt P (algebraMap (RatFunc Fq) K RatFunc.X) := integralAt_theta P
  rw [rankJetVf]
  refine integralAt_sum' _ _ fun ℓ hℓ => ?_
  have hℓlt : ℓ < p ^ m := Finset.mem_range.mp hℓ
  have hchoose : IntegralAt P (Nat.choose ℓ h : K) := by
    have h := integralAt_of_mem (P := P)
      ((Nat.choose ℓ h : integralClosure Fq[X] K))
    simpa using h
  have htheta : IntegralAt P
      (((algebraMap (RatFunc Fq) K RatFunc.X) ^
        (Fintype.card Fq ^ N / p ^ m)) ^ (ℓ - h)) :=
    integralAt_pow (integralAt_pow hθint _) _
  have hinner : IntegralAt P
      (∑ ν : Fin (n r), γ r i b ν ℓ * c r i b ν ^ (Fintype.card Fq ^ N / p ^ m)) :=
    integralAt_sum' _ _ fun ν _ =>
      integralAt_mul (hγ ν ℓ) (integralAt_pow (hc ν) _)
  exact integralAt_mul (integralAt_mul hchoose htheta) hinner

/-- The unit factor `C = N_b U^{-b}` is integral when `N_b` and `U^{-1}` are. -/
lemma integralAt_C_mul (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (Nb Uinv : K) (hNb : IntegralAt P Nb) (hUinv : IntegralAt P Uinv) (b : ℕ) :
    IntegralAt P (Nb * Uinv ^ b) :=
  integralAt_mul hNb (integralAt_pow hUinv b)


/-- **Congruence of the normalized unit times the rank jet.** With `C = N_b U^{-b}`
(`N_b` the Hasse numerator and `U = Urank r N`), if `U` is a unit at `P` then
`(C V_h)^{p^m} ≡ H_h (mod P)` for every `h < p^m`, where `V_h = rankJetVf`,
`H_h = rankJetHf` and `σ` is Frobenius at `P`. -/
theorem inPrime_C_rankJetVf_congruence
    (p m N r i b : ℕ) [Fact p.Prime] [CharP K p]
    (hN : 1 ≤ N) (hdiv : p ^ m ∣ Fintype.card Fq ^ N)
    {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π) (hd : π.natDegree = N)
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (hPπ : P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π})
    (hunram : algebraMap Fq[X] (integralClosure Fq[X] K) π ∉ P ^ 2)
    (σ : K ≃ₐ[RatFunc Fq] K)
    (hfrob : ∀ y : K, IntegralAt P y → InPrime P (σ y - y ^ (Fintype.card Fq ^ N)))
    (hr : 0 < r) (hdvd : r ∣ N)
    {n : ℕ → ℕ}
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (hγ : ∀ ν ℓ, IntegralAt P (γ r i b ν ℓ))
    (hc : ∀ ν, IntegralAt P (c r i b ν))
    (hUnotP : algebraMap Fq[X] (integralClosure Fq[X] K) (Urank (Fq := Fq) r N) ∉ P) :
    ∀ h < p ^ m,
      InPrime P
        (((algebraMap (RatFunc Fq) K
            (hasseNumerator (Fq := Fq) b (DrankRat (Fq := Fq) r (N / r))) *
            (algebraMap Fq[X] K (Urank (Fq := Fq) r N))⁻¹ ^ b) *
          rankJetVf (Fq := Fq) (K := K) p m N r i b γ c h) ^ (p ^ m) -
        rankJetHf (Fq := Fq) (K := K) p m r i b γ c σ h) := by
  classical
  set e := p ^ m with he
  have hNpos : 0 < N := by omega
  set U : K := algebraMap Fq[X] K (Urank (Fq := Fq) r N) with hUdef
  set Nb : K := algebraMap (RatFunc Fq) K
    (hasseNumerator (Fq := Fq) b (DrankRat (Fq := Fq) r (N / r))) with hNbdef
  set C : K := Nb * U⁻¹ ^ b with hCdef
  have hUne : U ≠ 0 := by
    intro h0
    apply hUnotP
    have h0' : algebraMap Fq[X] K (Urank (Fq := Fq) r N) = 0 := h0
    have hpoly0 : Urank (Fq := Fq) r N = 0 :=
      (algebraMap_FqX_K_eq_zero_iff (Fq := Fq) (K := K) _).mp h0'
    rw [hpoly0]
    simpa using P.zero_mem
  have hUint : IntegralAt P U := by
    have h := integralAt_of_mem (P := P)
      (algebraMap Fq[X] (integralClosure Fq[X] K) (Urank (Fq := Fq) r N))
    simpa only [hUdef, show ((algebraMap Fq[X] (integralClosure Fq[X] K)
        (Urank (Fq := Fq) r N) : integralClosure Fq[X] K) : K) =
        algebraMap Fq[X] K (Urank (Fq := Fq) r N) from rfl] using h
  have hUinvint : IntegralAt P U⁻¹ := by
    refine ⟨1, algebraMap Fq[X] (integralClosure Fq[X] K) (Urank (Fq := Fq) r N),
      hUnotP, ?_⟩
    have hcoee : ((algebraMap Fq[X] (integralClosure Fq[X] K)
        (Urank (Fq := Fq) r N) : integralClosure Fq[X] K) : K) = U := by
      rw [hUdef]; rfl
    rw [hcoee]
    simp [hUne]
  have hmod := hasseNumerator_Drank_mod_prime (Fq := Fq) (K := K) r N b hr hNpos hdvd
    hm hi hd P hPπ hunram
  have hNb_int : IntegralAt P Nb := by
    have h1 : IntegralAt P (Nb - U ^ b) := integralAt_of_inPrime hmod
    have h2 : IntegralAt P (U ^ b) := integralAt_pow hUint b
    have h3 := integralAt_add h1 h2
    rwa [sub_add_cancel] at h3
  have hCint : IntegralAt P C := integralAt_mul hNb_int (integralAt_pow hUinvint b)
  have hC1 : InPrime P (C - 1) := by
    have hCeq : C - 1 = (Nb - U ^ b) * U⁻¹ ^ b := by
      dsimp only [C, Nb]
      rw [sub_mul, ← mul_pow, mul_inv_cancel₀ hUne, one_pow]
    rw [hCeq]
    have h := inPrime_mul_left (integralAt_pow hUinvint b) hmod
    simpa only [mul_comm] using h
  have hCpe1 : InPrime P (C ^ e - 1) := by
    have hgeom : IntegralAt P (∑ k ∈ Finset.range e, C ^ k) :=
      integralAt_sum' _ _ fun k _ => integralAt_pow hCint k
    have hmul : InPrime P ((∑ k ∈ Finset.range e, C ^ k) * (C - 1)) :=
      inPrime_mul_left hgeom hC1
    have heq : (∑ k ∈ Finset.range e, C ^ k) * (C - 1) = C ^ e - 1 :=
      geom_sum_mul C e
    rwa [heq] at hmul
  intro h hh
  have hh' : h < e := by rwa [he]
  have hVH0 : InPrime P
      (rankJetVf (Fq := Fq) (K := K) p m N r i b γ c h ^ e -
        rankJetHf (Fq := Fq) (K := K) p m r i b γ c σ h) := by
    have hres := inPrime_pow_sub_jetH (Fq := Fq) (K := K) p m N hN hdiv hm hi hd
      P hPπ σ hfrob (γ r i b) (c r i b) hγ hc h
    simpa only [rankJetVf, rankJetHf, jetH, ← he] using hres
  have hVint : IntegralAt P (rankJetVf (Fq := Fq) (K := K) p m N r i b γ c h) :=
    integralAt_rankJetVf (Fq := Fq) (K := K) p m N hdiv P r i b γ c hγ hc h
  change InPrime P ((C * rankJetVf (Fq := Fq) (K := K) p m N r i b γ c h) ^ e -
    rankJetHf (Fq := Fq) (K := K) p m r i b γ c σ h)
  have heq : (C * rankJetVf (Fq := Fq) (K := K) p m N r i b γ c h) ^ e -
      rankJetHf (Fq := Fq) (K := K) p m r i b γ c σ h =
      (rankJetVf (Fq := Fq) (K := K) p m N r i b γ c h) ^ e * (C ^ e - 1) +
        ((rankJetVf (Fq := Fq) (K := K) p m N r i b γ c h) ^ e -
          rankJetHf (Fq := Fq) (K := K) p m r i b γ c σ h) := by
    rw [mul_pow]; ring
  rw [heq]
  exact inPrime_add (inPrime_mul_left (integralAt_pow hVint e) hCpe1) hVH0


/-- **Local leading-term extraction (active case).** If the jets below `h₀` lie in `P`
and `h₀ < p^m`, then the normalized expansion `X_{r i b}` satisfies
`T^{p^m - h₀} X_{r i b} ≡ (-1)^{h₀} U^{-p^m} H_{h₀} (mod P)`. -/
theorem inPrime_hasseNormExpansion_lead
    [IsDedekindDomain (integralClosure Fq[X] K)]
    [IsFractionRing (integralClosure Fq[X] K) K]
    (p m N r i b : ℕ) [Fact p.Prime] [CharP K p]
    (hN : 1 ≤ N) (hdiv : p ^ m ∣ Fintype.card Fq ^ N)
    {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π) (hd : π.natDegree = N)
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime] (hPne : P ≠ ⊥)
    (hPπ : P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π})
    (hunram : algebraMap Fq[X] (integralClosure Fq[X] K) π ∉ P ^ 2)
    (σ : K ≃ₐ[RatFunc Fq] K)
    (hfrob : ∀ y : K, IntegralAt P y → InPrime P (σ y - y ^ (Fintype.card Fq ^ N)))
    (hr : 0 < r) (hdvd : r ∣ N)
    {n : ℕ → ℕ}
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (hγ : ∀ ν ℓ, IntegralAt P (γ r i b ν ℓ))
    (hc : ∀ ν, IntegralAt P (c r i b ν))
    (hUnotP : algebraMap Fq[X] (integralClosure Fq[X] K) (Urank (Fq := Fq) r N) ∉ P)
    (h0 : ℕ) (hh0 : h0 < p ^ m)
    (hlow : ∀ h < h0, InPrime P (rankJetHf (Fq := Fq) (K := K) p m r i b γ c σ h)) :
    InPrime P
      ((algebraMap Fq[X] K (Carlitz.bracket (Fq := Fq) N)) ^ (p ^ m - h0) *
          hasseNormExpansion (Fq := Fq) (K := K) p m N r i b γ c -
        (-1) ^ h0 * (algebraMap Fq[X] K (Urank (Fq := Fq) r N))⁻¹ ^ (p ^ m) *
          rankJetHf (Fq := Fq) (K := K) p m r i b γ c σ h0) := by
  classical
  set e := p ^ m with he
  have hNpos : 0 < N := by omega
  set Tic : integralClosure Fq[X] K :=
    algebraMap Fq[X] (integralClosure Fq[X] K) (Carlitz.bracket (Fq := Fq) N) with hTicdef
  obtain ⟨hTmem, hT2⟩ :=
    bracket_mem_not_mem_sq (Fq := Fq) (K := K) N hN hm hi hd P hPπ hunram
  set U : K := algebraMap Fq[X] K (Urank (Fq := Fq) r N) with hUdef
  have hUne : U ≠ 0 := by
    intro h0'
    apply hUnotP
    have h0'' : algebraMap Fq[X] K (Urank (Fq := Fq) r N) = 0 := h0'
    have hpoly0 : Urank (Fq := Fq) r N = 0 :=
      (algebraMap_FqX_K_eq_zero_iff (Fq := Fq) (K := K) _).mp h0''
    rw [hpoly0]
    simpa using P.zero_mem
  have hUint : IntegralAt P U := by
    have h := integralAt_of_mem (P := P)
      (algebraMap Fq[X] (integralClosure Fq[X] K) (Urank (Fq := Fq) r N))
    simpa only [hUdef, show ((algebraMap Fq[X] (integralClosure Fq[X] K)
        (Urank (Fq := Fq) r N) : integralClosure Fq[X] K) : K) =
        algebraMap Fq[X] K (Urank (Fq := Fq) r N) from rfl] using h
  have hUinvint : IntegralAt P U⁻¹ := by
    refine ⟨1, algebraMap Fq[X] (integralClosure Fq[X] K) (Urank (Fq := Fq) r N),
      hUnotP, ?_⟩
    have hcoee : ((algebraMap Fq[X] (integralClosure Fq[X] K)
        (Urank (Fq := Fq) r N) : integralClosure Fq[X] K) : K) = U := by
      rw [hUdef]; rfl
    rw [hcoee]
    simp [hUne]
  set Nb : K := algebraMap (RatFunc Fq) K
    (hasseNumerator (Fq := Fq) b (DrankRat (Fq := Fq) r (N / r))) with hNbdef
  set C : K := Nb * U⁻¹ ^ b with hCdef
  have hmod := hasseNumerator_Drank_mod_prime (Fq := Fq) (K := K) r N b hr hNpos hdvd
    hm hi hd P hPπ hunram
  have hNb_int : IntegralAt P Nb := by
    have h1 : IntegralAt P (Nb - U ^ b) := integralAt_of_inPrime hmod
    have h2 : IntegralAt P (U ^ b) := integralAt_pow hUint b
    have h3 := integralAt_add h1 h2
    rwa [sub_add_cancel] at h3
  have hCint : IntegralAt P C := integralAt_mul hNb_int (integralAt_pow hUinvint b)
  let Vf : ℕ → K := fun h => C * rankJetVf (Fq := Fq) (K := K) p m N r i b γ c h
  let Hf : ℕ → K := fun h => rankJetHf (Fq := Fq) (K := K) p m r i b γ c σ h
  have hV : ∀ h < p ^ m, IntegralAt P (Vf h) := fun h _ =>
    integralAt_mul hCint
      (integralAt_rankJetVf (Fq := Fq) (K := K) p m N hdiv P r i b γ c hγ hc h)
  have hVH : ∀ h < p ^ m, InPrime P (Vf h ^ (p ^ m) - Hf h) := fun h hh =>
    inPrime_C_rankJetVf_congruence (Fq := Fq) (K := K) p m N r i b hN hdiv hm hi hd
      P hPπ hunram σ hfrob hr hdvd γ c hγ hc hUnotP h hh
  have hsh := inPrime_rankShifted_expansion (Fq := Fq) (K := K) p m 0 P hPne Tic hTmem hT2
    U hUint hUinvint (fun _ h => Vf h) (fun _ h => Hf h)
    (fun h hh => hV h hh) (fun h hh => hVH h hh) h0 hh0 (fun h hh => hlow h hh)
  rw [hasseNormExpansion_eq (Fq := Fq) (K := K) p m N r i b γ c]
  have hTval : ((Tic : integralClosure Fq[X] K) : K) =
      algebraMap Fq[X] K (Carlitz.bracket (Fq := Fq) N) := by
    rw [hTicdef, IsScalarTower.algebraMap_apply Fq[X] (integralClosure Fq[X] K) K]
    simp
  simpa only [Vf, Hf, C, Nb, U, hTval, he] using hsh

/-- **Local integrality (inactive case).** If all jets lie in `P`, the normalized
expansion `X_{r i b}` is integral at `P`. -/
theorem integralAt_hasseNormExpansion
    [IsDedekindDomain (integralClosure Fq[X] K)]
    [IsFractionRing (integralClosure Fq[X] K) K]
    (p m N r i b : ℕ) [Fact p.Prime] [CharP K p]
    (hN : 1 ≤ N) (hdiv : p ^ m ∣ Fintype.card Fq ^ N)
    {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π) (hd : π.natDegree = N)
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime] (hPne : P ≠ ⊥)
    (hPπ : P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π})
    (hunram : algebraMap Fq[X] (integralClosure Fq[X] K) π ∉ P ^ 2)
    (σ : K ≃ₐ[RatFunc Fq] K)
    (hfrob : ∀ y : K, IntegralAt P y → InPrime P (σ y - y ^ (Fintype.card Fq ^ N)))
    (hr : 0 < r) (hdvd : r ∣ N)
    {n : ℕ → ℕ}
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (hγ : ∀ ν ℓ, IntegralAt P (γ r i b ν ℓ))
    (hc : ∀ ν, IntegralAt P (c r i b ν))
    (hUnotP : algebraMap Fq[X] (integralClosure Fq[X] K) (Urank (Fq := Fq) r N) ∉ P)
    (hall : ∀ h < p ^ m, InPrime P (rankJetHf (Fq := Fq) (K := K) p m r i b γ c σ h)) :
    IntegralAt P (hasseNormExpansion (Fq := Fq) (K := K) p m N r i b γ c) := by
  classical
  have hNpos : 0 < N := by omega
  set Tic : integralClosure Fq[X] K :=
    algebraMap Fq[X] (integralClosure Fq[X] K) (Carlitz.bracket (Fq := Fq) N) with hTicdef
  obtain ⟨hTmem, hT2⟩ :=
    bracket_mem_not_mem_sq (Fq := Fq) (K := K) N hN hm hi hd P hPπ hunram
  set U : K := algebraMap Fq[X] K (Urank (Fq := Fq) r N) with hUdef
  have hUne : U ≠ 0 := by
    intro h0'
    apply hUnotP
    have h0'' : algebraMap Fq[X] K (Urank (Fq := Fq) r N) = 0 := h0'
    have hpoly0 : Urank (Fq := Fq) r N = 0 :=
      (algebraMap_FqX_K_eq_zero_iff (Fq := Fq) (K := K) _).mp h0''
    rw [hpoly0]
    simpa using P.zero_mem
  have hUint : IntegralAt P U := by
    have h := integralAt_of_mem (P := P)
      (algebraMap Fq[X] (integralClosure Fq[X] K) (Urank (Fq := Fq) r N))
    simpa only [hUdef, show ((algebraMap Fq[X] (integralClosure Fq[X] K)
        (Urank (Fq := Fq) r N) : integralClosure Fq[X] K) : K) =
        algebraMap Fq[X] K (Urank (Fq := Fq) r N) from rfl] using h
  have hUinvint : IntegralAt P U⁻¹ := by
    refine ⟨1, algebraMap Fq[X] (integralClosure Fq[X] K) (Urank (Fq := Fq) r N),
      hUnotP, ?_⟩
    have hcoee : ((algebraMap Fq[X] (integralClosure Fq[X] K)
        (Urank (Fq := Fq) r N) : integralClosure Fq[X] K) : K) = U := by
      rw [hUdef]; rfl
    rw [hcoee]
    simp [hUne]
  set Nb : K := algebraMap (RatFunc Fq) K
    (hasseNumerator (Fq := Fq) b (DrankRat (Fq := Fq) r (N / r))) with hNbdef
  set C : K := Nb * U⁻¹ ^ b with hCdef
  have hmod := hasseNumerator_Drank_mod_prime (Fq := Fq) (K := K) r N b hr hNpos hdvd
    hm hi hd P hPπ hunram
  have hNb_int : IntegralAt P Nb := by
    have h1 : IntegralAt P (Nb - U ^ b) := integralAt_of_inPrime hmod
    have h2 : IntegralAt P (U ^ b) := integralAt_pow hUint b
    have h3 := integralAt_add h1 h2
    rwa [sub_add_cancel] at h3
  have hCint : IntegralAt P C := integralAt_mul hNb_int (integralAt_pow hUinvint b)
  let Vf : ℕ → K := fun h => C * rankJetVf (Fq := Fq) (K := K) p m N r i b γ c h
  let Hf : ℕ → K := fun h => rankJetHf (Fq := Fq) (K := K) p m r i b γ c σ h
  have hV : ∀ h < p ^ m, IntegralAt P (Vf h) := fun h _ =>
    integralAt_mul hCint
      (integralAt_rankJetVf (Fq := Fq) (K := K) p m N hdiv P r i b γ c hγ hc h)
  have hVH : ∀ h < p ^ m, InPrime P (Vf h ^ (p ^ m) - Hf h) := fun h hh =>
    inPrime_C_rankJetVf_congruence (Fq := Fq) (K := K) p m N r i b hN hdiv hm hi hd
      P hPπ hunram σ hfrob hr hdvd γ c hγ hc hUnotP h hh
  have hall' : ∀ h < p ^ m, InPrime P (Hf h) := fun h hh => hall h hh
  have hsh := integralAt_expansion (Fq := Fq) (K := K) p m P hPne Tic hTmem hT2
    U hUint hUinvint Vf Hf hV hVH hall'
  rw [hasseNormExpansion_eq (Fq := Fq) (K := K) p m N r i b γ c]
  have hTval : ((Tic : integralClosure Fq[X] K) : K) =
      algebraMap Fq[X] K (Carlitz.bracket (Fq := Fq) N) := by
    rw [hTicdef, IsScalarTower.algebraMap_apply Fq[X] (integralClosure Fq[X] K) K]
    simp
  simpa only [Vf, Hf, C, Nb, U, hTval] using hsh


/-- Frobenius at `P` preserves integrality at `P`. -/
lemma integralAt_sigma_of_integralAt (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (σ : K ≃ₐ[RatFunc Fq] K) (N : ℕ)
    (hfrob : ∀ y : K, IntegralAt P y → InPrime P (σ y - y ^ (Fintype.card Fq ^ N)))
    {y : K} (hy : IntegralAt P y) : IntegralAt P (σ y) := by
  have h := hfrob y hy
  have hpow : IntegralAt P (y ^ (Fintype.card Fq ^ N)) := integralAt_pow hy _
  have h1 := integralAt_add hpow (integralAt_of_inPrime h)
  have heq : y ^ (Fintype.card Fq ^ N) + (σ y - y ^ (Fintype.card Fq ^ N)) = σ y := by ring
  rwa [heq] at h1

/-- The rank jet `rankJetHf` is integral at `P` when `γ`, `c` are integral at `P` and `σ` is
Frobenius at `P`. -/
lemma integralAt_rankJetHf (p m N : ℕ) [Fact p.Prime] [CharP K p]
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime] (r i b : ℕ)
    (σ : K ≃ₐ[RatFunc Fq] K)
    (hfrob : ∀ y : K, IntegralAt P y → InPrime P (σ y - y ^ (Fintype.card Fq ^ N)))
    {n : ℕ → ℕ}
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (hγ : ∀ ν ℓ, IntegralAt P (γ r i b ν ℓ))
    (hc : ∀ ν, IntegralAt P (c r i b ν)) (h : ℕ) :
    IntegralAt P (rankJetHf (Fq := Fq) (K := K) p m r i b γ c σ h) := by
  classical
  have hθint : IntegralAt P (algebraMap (RatFunc Fq) K RatFunc.X) := integralAt_theta P
  have hσc : ∀ ν, IntegralAt P (σ (c r i b ν)) := fun ν =>
    integralAt_sigma_of_integralAt P σ N hfrob (hc ν)
  dsimp only [rankJetHf, CarlitzAxSchanuel.Arithmetic.jetH]
  refine integralAt_sum' _ _ fun ℓ hℓ => ?_
  have hℓlt : ℓ < p ^ m := Finset.mem_range.mp hℓ
  have hchoose : IntegralAt P (Nat.choose ℓ h : K) := by
    have h := integralAt_of_mem (P := P) ((Nat.choose ℓ h : integralClosure Fq[X] K))
    simpa using h
  have htheta : IntegralAt P
      ((algebraMap (RatFunc Fq) K RatFunc.X) ^ (ℓ - h)) :=
    integralAt_pow hθint _
  have hinner : IntegralAt P
      (∑ ν : Fin (n r), γ r i b ν ℓ ^ (p ^ m) * σ (c r i b ν)) :=
    integralAt_sum' _ _ fun ν _ =>
      integralAt_mul (integralAt_pow (hγ ν ℓ) _) (hσc ν)
  exact integralAt_mul (integralAt_mul hchoose htheta) hinner

/-- If `a ≡ b (mod P)` and both are integral, then `a^q ≡ b^q (mod P)`. -/
lemma inPrime_pow_sub_of_inPrime (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    {a b : K} (hab : InPrime P (a - b)) (ha : IntegralAt P a) (hb : IntegralAt P b) (q : ℕ) :
    InPrime P (a ^ q - b ^ q) := by
  classical
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq; simpa using inPrime_zero (P := P)
  · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    have hgeom : IntegralAt P
        (∑ k ∈ Finset.range (q' + 1), a ^ k * b ^ (q' + 1 - 1 - k)) :=
      integralAt_sum' _ _ fun k _ =>
        integralAt_mul (integralAt_pow ha k) (integralAt_pow hb (q' + 1 - 1 - k))
    have hmul := inPrime_mul_left hgeom hab
    have hpow : a ^ (q' + 1) - b ^ (q' + 1) =
        (∑ k ∈ Finset.range (q' + 1), a ^ k * b ^ (q' + 1 - 1 - k)) * (a - b) :=
      (geom_sum₂_mul a b (q' + 1)).symm
    rw [hpow]
    exact hmul

/-- Weight-step identity in the active case: `T^{B} (T^{-eb} X)^q = T^{B - Bx} (T^{e-h₀} X)^q`
with `Bx = q (e (b+1) - h₀)`. -/
lemma weight_step_active (T X : K) (hT : T ≠ 0) (e b h0 q Bmax Bx : ℕ)
    (hh0 : h0 < e) (hBx : Bx = q * (e * (b + 1) - h0)) (hBmax : Bx ≤ Bmax) :
    T ^ Bmax * (T⁻¹ ^ (e * b) * X) ^ q =
      T ^ (Bmax - Bx) * (T ^ (e - h0) * X) ^ q := by
  set w := e - h0 with hwdef
  have hw : e * (b + 1) - h0 = e * b + w := by
    have h1 : e * (b + 1) = e * b + e := by ring
    omega
  have hBx' : Bx = e * b * q + w * q := by
    rw [hBx, hw]; ring
  have hTinvq : (T⁻¹ ^ (e * b)) ^ q = (T ^ (e * b * q))⁻¹ := by
    rw [inv_pow, inv_pow, ← pow_mul]
  have hle : e * b * q ≤ Bmax := by omega
  have hsplit : T ^ Bmax * (T ^ (e * b * q))⁻¹ = T ^ (Bmax - e * b * q) :=
    (pow_sub₀ T hT hle).symm
  rw [mul_pow, hTinvq, ← mul_assoc, hsplit]
  have hexp : Bmax - e * b * q = (Bmax - Bx) + w * q := by omega
  rw [hexp, pow_add, mul_pow, ← pow_mul]
  ring

/-- Weight-step identity in the inactive case: `T^{B} (T^{-eb} X)^q = T^{B - Bx} X^q`
with `Bx = q e b`. -/
lemma weight_step_inactive (T X : K) (hT : T ≠ 0) (e b q Bmax Bx : ℕ)
    (hBx : Bx = q * (e * b)) (hBmax : Bx ≤ Bmax) :
    T ^ Bmax * (T⁻¹ ^ (e * b) * X) ^ q = T ^ (Bmax - Bx) * X ^ q := by
  have hBx' : Bx = e * b * q := by rw [hBx]; ring
  have hTinvq : (T⁻¹ ^ (e * b)) ^ q = (T ^ (e * b * q))⁻¹ := by
    rw [inv_pow, inv_pow, ← pow_mul]
  have hle : e * b * q ≤ Bmax := by omega
  rw [mul_pow, hTinvq, ← mul_assoc, ← pow_sub₀ T hT hle, hBx']


lemma firstJetF_lt (p m : ℕ) {n : ℕ → ℕ}
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) (r i b : ℕ)
    (h : activeF (Fq := Fq) (K := K) p m γ c σ r i b) :
    firstJetF (Fq := Fq) (K := K) p m γ c σ r i b < p ^ m := by
  classical
  unfold firstJetF
  rw [dif_pos h]
  exact (Nat.find_spec h).1

lemma firstJetF_spec (p m : ℕ) {n : ℕ → ℕ}
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) (r i b : ℕ)
    (h : activeF (Fq := Fq) (K := K) p m γ c σ r i b) :
    rankJetHf (Fq := Fq) (K := K) p m r i b γ c σ
      (firstJetF (Fq := Fq) (K := K) p m γ c σ r i b) ≠ 0 := by
  classical
  unfold firstJetF
  rw [dif_pos h]
  exact (Nat.find_spec h).2

lemma firstJetF_le_of (p m : ℕ) {n : ℕ → ℕ}
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) (r i b : ℕ)
    (h : activeF (Fq := Fq) (K := K) p m γ c σ r i b)
    {h' : ℕ} (hh' : h' < p ^ m)
    (hne : rankJetHf (Fq := Fq) (K := K) p m r i b γ c σ h' ≠ 0) :
    firstJetF (Fq := Fq) (K := K) p m γ c σ r i b ≤ h' := by
  classical
  unfold firstJetF
  rw [dif_pos h]
  exact Nat.find_min' h ⟨hh', hne⟩

lemma rankJetHf_eq_zero_of_not_active (p m : ℕ) {n : ℕ → ℕ}
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) (r i b : ℕ)
    (h : ¬ activeF (Fq := Fq) (K := K) p m γ c σ r i b)
    {h' : ℕ} (hh' : h' < p ^ m) :
    rankJetHf (Fq := Fq) (K := K) p m r i b γ c σ h' = 0 := by
  by_contra hne
  exact h ⟨h', hh', hne⟩

lemma poleWeightF_of_active (p m : ℕ) {n : ℕ → ℕ}
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) (r i b : ℕ)
    (h : activeF (Fq := Fq) (K := K) p m γ c σ r i b) :
    poleWeightF (Fq := Fq) (K := K) p m γ c σ r i b =
      p ^ i * (p ^ m * (b + 1) - firstJetF (Fq := Fq) (K := K) p m γ c σ r i b) := by
  classical
  unfold poleWeightF
  rw [if_pos h]

lemma poleWeightF_of_inactive (p m : ℕ) {n : ℕ → ℕ}
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) (r i b : ℕ)
    (h : ¬ activeF (Fq := Fq) (K := K) p m γ c σ r i b) :
    poleWeightF (Fq := Fq) (K := K) p m γ c σ r i b = p ^ i * (p ^ m * b) := by
  classical
  unfold poleWeightF
  rw [if_neg h]

lemma leadingTermF_eq_of_active (p m N : ℕ) {n : ℕ → ℕ}
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) (r i b : ℕ)
    (h : activeF (Fq := Fq) (K := K) p m γ c σ r i b) :
    leadingTermF (Fq := Fq) (K := K) p m N γ c σ r i b =
      (-1) ^ (firstJetF (Fq := Fq) (K := K) p m γ c σ r i b) *
        (algebraMap Fq[X] K (Urank (Fq := Fq) r N))⁻¹ ^ (p ^ m) *
        rankJetHf (Fq := Fq) (K := K) p m r i b γ c σ
          (firstJetF (Fq := Fq) (K := K) p m γ c σ r i b) := by
  classical
  unfold leadingTermF
  rw [dif_pos h]
  unfold firstJetF
  rw [dif_pos h]

lemma leadingTermF_eq_of_inactive (p m N : ℕ) {n : ℕ → ℕ}
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) (r i b : ℕ)
    (h : ¬ activeF (Fq := Fq) (K := K) p m γ c σ r i b) :
    leadingTermF (Fq := Fq) (K := K) p m N γ c σ r i b =
      hasseNormExpansion (Fq := Fq) (K := K) p m N r i b γ c := by
  classical
  unfold leadingTermF
  rw [dif_neg h]


/-- Normalized leading collision equation at one prime `P`.  Under the integrality
hypothesis at `P` (for degree `N`, prime `π`, Frobenius `σ`), the top-weight leading terms
cancel modulo `P`.  For active triples `(r,i,b)`, the leading term is
`(-1)^{h₀} U_r^{-p^m} H_{h₀}` with `h₀` the first nonzero rank jet; for inactive triples
(whose normalized expansion is integral at `P`), the normalized expansion `X_{r i b}` replaces
it.  The hypothesis `hact` ensures the maximum weight is positive (so `T^{Bmax} ∈ P`). -/
theorem inPrime_leading_collision
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (p m N : ℕ) [Fact p.Prime] [CharP K p]
    (hN : 1 ≤ N) (hdiv : p ^ m ∣ Fintype.card Fq ^ N)
    {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π) (hd : π.natDegree = N)
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (hPπ : P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π})
    (hunram : algebraMap Fq[X] (integralClosure Fq[X] K) π ∉ P ^ 2)
    (σ : K ≃ₐ[RatFunc Fq] K)
    (hfrob : ∀ y : K, IntegralAt P y → InPrime P (σ y - y ^ (Fintype.card Fq ^ N)))
    (R : Finset ℕ) (hRpos : ∀ r ∈ R, 0 < r) (hRdvd : ∀ r ∈ R, r ∣ N)
    (n : ℕ → ℕ) (bmax : ℕ → ℕ) (I : Finset ℕ)
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (ha : ∀ r ∈ R, ∀ i ∈ I, ∀ b ∈ Finset.range (bmax r + 1), ∀ ν,
      a r i b ν = ∑ ℓ ∈ Finset.range (p ^ m),
        γ r i b ν ℓ ^ (p ^ m) * (algebraMap (RatFunc Fq) K RatFunc.X) ^ ℓ)
    (hγ : ∀ r ∈ R, ∀ i ∈ I, ∀ b ∈ Finset.range (bmax r + 1), ∀ ν, ∀ ℓ,
      IntegralAt P (γ r i b ν ℓ))
    (hc : ∀ r ∈ R, ∀ i ∈ I, ∀ b ∈ Finset.range (bmax r + 1), ∀ ν,
      IntegralAt P (c r i b ν))
    (hint : IntegralAt P (∑ r ∈ R.filter (fun r => r ∣ N), ∑ i ∈ I,
      (∑ b ∈ Finset.range (bmax r + 1),
        (algebraMap (RatFunc Fq) K (dRankHasse (Fq := Fq) r N b)) ^ (p ^ m) *
        ∑ ν : Fin (n r), a r i b ν * c r i b ν ^ (Fintype.card Fq ^ N)) ^ (p ^ i)))
    (hact : ∃ x ∈ tripleSet bmax R I N,
      activeF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2) :
    InPrime P (∑ x ∈ (tripleSet bmax R I N).filter (fun x =>
      poleWeightF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 =
        (tripleSet bmax R I N).sup
          (fun x => poleWeightF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2)),
      (leadingTermF (Fq := Fq) (K := K) p m N γ c σ x.1 x.2.1 x.2.2) ^ (p ^ x.2.1)) := by
  classical
  haveI : IsDedekindDomain (integralClosure Fq[X] K) := isDedekindDomain_OK (Fq := Fq) (K := K)
  haveI : IsFractionRing (integralClosure Fq[X] K) K := isFractionRing_OK (Fq := Fq) (K := K)
  set e := p ^ m with he
  have hNpos : 0 < N := by omega
  have hinjOK : Function.Injective (algebraMap Fq[X] (integralClosure Fq[X] K)) := by
    intro u v huv
    have h1 : algebraMap Fq[X] K u = algebraMap Fq[X] K v := congrArg Subtype.val huv
    rw [IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K u,
      IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K v] at h1
    exact IsFractionRing.injective Fq[X] (RatFunc Fq) ((algebraMap (RatFunc Fq) K).injective h1)
  have hπP : algebraMap Fq[X] (integralClosure Fq[X] K) π ∈ P := by
    have : π ∈ P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) := by
      rw [hPπ]; exact Ideal.mem_span_singleton_self π
    exact this
  have hPne : P ≠ ⊥ := by
    intro hP0
    apply hi.ne_zero
    apply hinjOK
    rw [map_zero]
    have hmem : algebraMap Fq[X] (integralClosure Fq[X] K) π ∈
        (⊥ : Ideal (integralClosure Fq[X] K)) := by
      rw [← hP0]; exact hπP
    exact Ideal.mem_bot.mp hmem
  obtain ⟨hTmem, hT2⟩ :=
    bracket_mem_not_mem_sq (Fq := Fq) (K := K) N hN hm hi hd P hPπ hunram
  set T : K := algebraMap Fq[X] K (Carlitz.bracket (Fq := Fq) N) with hTdef
  have hTval : ((algebraMap Fq[X] (integralClosure Fq[X] K) (Carlitz.bracket (Fq := Fq) N) :
      integralClosure Fq[X] K) : K) = T := by
    rw [hTdef]; rfl
  have hT0 : T ≠ 0 := by
    have h := coe_ne_zero_of_not_mem_sq (P := P) _ hT2
    rwa [hTval] at h
  have hTint : IntegralAt P T := by
    have h := integralAt_of_mem (P := P)
      (algebraMap Fq[X] (integralClosure Fq[X] K) (Carlitz.bracket (Fq := Fq) N))
    rwa [hTval] at h
  have hTk : InPrime P T := by
    have h := inPrime_of_mem (P := P)
      (algebraMap Fq[X] (integralClosure Fq[X] K) (Carlitz.bracket (Fq := Fq) N)) hTmem
    rwa [hTval] at h
  have hUrank_not_mem : ∀ r : ℕ, 0 < r → r ∣ N →
      algebraMap Fq[X] (integralClosure Fq[X] K) (Urank (Fq := Fq) r N) ∉ P := by
    intro r hr hrd hmem
    have hcomp : Urank (Fq := Fq) r N ∈
        P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) := hmem
    rw [hPπ, Ideal.mem_span_singleton] at hcomp
    exact Urank_not_dvd r N hr hNpos hrd hm hi hd hcomp
  have hU0_of : ∀ r : ℕ, 0 < r → r ∣ N →
      algebraMap Fq[X] K (Urank (Fq := Fq) r N) ≠ 0 := by
    intro r hr hrd h0
    apply hUrank_not_mem r hr hrd
    have hzero : ((algebraMap Fq[X] (integralClosure Fq[X] K) (Urank (Fq := Fq) r N) :
        integralClosure Fq[X] K) : K) = 0 := h0
    have hO0 : algebraMap Fq[X] (integralClosure Fq[X] K) (Urank (Fq := Fq) r N) = 0 :=
      IsFractionRing.injective (integralClosure Fq[X] K) K (by simpa using hzero)
    rw [hO0]; exact P.zero_mem
  let S : Finset (ℕ × ℕ × ℕ) := tripleSet bmax R I N
  let W : ℕ → ℕ → ℕ → K := fun r i b => hasseTerm (Fq := Fq) (K := K) p m N r i b a c
  let X : ℕ → ℕ → ℕ → K := fun r i b => hasseNormExpansion (Fq := Fq) (K := K) p m N r i b γ c
  let Hf : ℕ → ℕ → ℕ → ℕ → K := fun r i b h =>
    rankJetHf (Fq := Fq) (K := K) p m r i b γ c σ h
  let Uinv : ℕ → K := fun r => (algebraMap Fq[X] K (Urank (Fq := Fq) r N))⁻¹
  let B : ℕ × ℕ × ℕ → ℕ := fun x =>
    poleWeightF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2
  let Bmax : ℕ := S.sup B
  have hpow_sum : ∀ {ι : Type} (s : Finset ι) (u : ι → K) (j : ℕ),
      (∑ ℓ ∈ s, u ℓ) ^ (p ^ j) = ∑ ℓ ∈ s, u ℓ ^ (p ^ j) := by
    intro ι s u j
    simpa only [iterateFrobenius_def] using map_sum (iterateFrobenius K p j) u s
  have hS_int : IntegralAt P (∑ x ∈ S, W x.1 x.2.1 x.2.2 ^ (p ^ x.2.1)) := by
    have h := hint
    have h' : IntegralAt P (∑ r ∈ R.filter (fun r => r ∣ N), ∑ i ∈ I,
        ∑ b ∈ Finset.range (bmax r + 1),
          W r i b ^ (p ^ i)) := by
      convert h using 1
      refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun i hi => ?_
      exact (hpow_sum (Finset.range (bmax r + 1)) (fun b => W r i b) i).symm
    rwa [← sum_tripleSet bmax R I N (fun r i b => W r i b ^ (p ^ i))] at h'
  have hWX : ∀ x ∈ S,
      W x.1 x.2.1 x.2.2 = T⁻¹ ^ (p ^ m * x.2.2) * X x.1 x.2.1 x.2.2 := by
    intro x hx
    obtain ⟨hrR, hrd, hiI, hbR⟩ := mem_tripleSet.mp hx
    have hrpos : 0 < x.1 := hRpos x.1 hrR
    exact hasseTerm_eq_normExpansion (Fq := Fq) (K := K) p m N x.1 x.2.1 x.2.2
      hrpos hNpos hrd hdiv a c γ (fun ν => ha x.1 hrR x.2.1 hiI x.2.2 hbR ν)
      (hU0_of x.1 hrpos hrd)
  have hUinv_int : ∀ r : ℕ, 0 < r → r ∣ N → IntegralAt P (Uinv r) := by
    intro r hr hrd
    refine ⟨1, algebraMap Fq[X] (integralClosure Fq[X] K) (Urank (Fq := Fq) r N),
      hUrank_not_mem r hr hrd, ?_⟩
    have hU0 := hU0_of r hr hrd
    have hcoee : ((algebraMap Fq[X] (integralClosure Fq[X] K) (Urank (Fq := Fq) r N) :
        integralClosure Fq[X] K) : K) = algebraMap Fq[X] K (Urank (Fq := Fq) r N) := rfl
    dsimp only [Uinv]
    rw [hcoee]
    exact mul_inv_cancel₀ hU0
  have hAct_X : ∀ x ∈ S,
      (activeF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 →
        InPrime P (T ^ (p ^ m - firstJetF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2) *
            X x.1 x.2.1 x.2.2 -
          (-1) ^ (firstJetF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2) *
            Uinv x.1 ^ (p ^ m) *
            Hf x.1 x.2.1 x.2.2
              (firstJetF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2)))
      ∧ (¬ activeF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 →
          IntegralAt P (X x.1 x.2.1 x.2.2)) := by
    intro x hx
    obtain ⟨hrR, hrd, hiI, hbR⟩ := mem_tripleSet.mp hx
    have hrpos : 0 < x.1 := hRpos x.1 hrR
    constructor
    · intro hactx
      set h0 := firstJetF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 with hh0def
      have hh0 : h0 < p ^ m := firstJetF_lt (Fq := Fq) (K := K) p m γ c σ
        x.1 x.2.1 x.2.2 hactx
      have hlow : ∀ h < h0, InPrime P (Hf x.1 x.2.1 x.2.2 h) := by
        intro h hh
        have hhlt : h < p ^ m := lt_trans hh hh0
        by_cases hzero : Hf x.1 x.2.1 x.2.2 h = 0
        · rw [hzero]; exact inPrime_zero
        · have hle := firstJetF_le_of (Fq := Fq) (K := K) p m γ c σ
            x.1 x.2.1 x.2.2 hactx hhlt hzero
          omega
      have h := inPrime_hasseNormExpansion_lead (Fq := Fq) (K := K) p m N
        x.1 x.2.1 x.2.2 hN hdiv hm hi hd P hPne hPπ hunram σ hfrob hrpos hrd γ c
        (fun ν ℓ => hγ x.1 hrR x.2.1 hiI x.2.2 hbR ν ℓ)
        (fun ν => hc x.1 hrR x.2.1 hiI x.2.2 hbR ν)
        (hUrank_not_mem x.1 hrpos hrd) h0 hh0 hlow
      simpa only [T, X, Uinv, Hf, ← hh0def] using h
    · intro hni
      have hall : ∀ h < p ^ m, InPrime P (Hf x.1 x.2.1 x.2.2 h) := by
        intro h hh
        have hzero := rankJetHf_eq_zero_of_not_active (Fq := Fq) (K := K) p m γ c σ
          x.1 x.2.1 x.2.2 hni hh
        change InPrime P (Hf x.1 x.2.1 x.2.2 h)
        rw [show Hf x.1 x.2.1 x.2.2 h = 0 from hzero]
        exact inPrime_zero
      have h := integralAt_hasseNormExpansion (Fq := Fq) (K := K) p m N
        x.1 x.2.1 x.2.2 hN hdiv hm hi hd P hPne hPπ hunram σ hfrob hrpos hrd γ c
        (fun ν ℓ => hγ x.1 hrR x.2.1 hiI x.2.2 hbR ν ℓ)
        (fun ν => hc x.1 hrR x.2.1 hiI x.2.2 hbR ν)
        (hUrank_not_mem x.1 hrpos hrd) hall
      simpa only [X] using h
  have hTerm : ∀ x ∈ S,
      (B x = Bmax → InPrime P (T ^ Bmax * W x.1 x.2.1 x.2.2 ^ (p ^ x.2.1) -
        leadingTermF (Fq := Fq) (K := K) p m N γ c σ x.1 x.2.1 x.2.2 ^ (p ^ x.2.1))) ∧
      (B x ≠ Bmax → InPrime P (T ^ Bmax * W x.1 x.2.1 x.2.2 ^ (p ^ x.2.1))) := by
    intro x hx
    obtain ⟨hrR, hrd, hiI, hbR⟩ := mem_tripleSet.mp hx
    have hrpos : 0 < x.1 := hRpos x.1 hrR
    have hBle : B x ≤ Bmax := Finset.le_sup (f := B) hx
    have hWXx := hWX x hx
    by_cases hactx : activeF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2
    · set h0 := firstJetF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 with hh0def
      have hh0lt : h0 < p ^ m := firstJetF_lt (Fq := Fq) (K := K) p m γ c σ
        x.1 x.2.1 x.2.2 hactx
      let lead0 : K := (-1) ^ h0 * Uinv x.1 ^ (p ^ m) * Hf x.1 x.2.1 x.2.2 h0
      have hlead0 : InPrime P (T ^ (p ^ m - h0) * X x.1 x.2.1 x.2.2 - lead0) := by
        have h := (hAct_X x hx).1 hactx
        simpa only [lead0, ← hh0def] using h
      have hLT : leadingTermF (Fq := Fq) (K := K) p m N γ c σ x.1 x.2.1 x.2.2 = lead0 := by
        rw [leadingTermF_eq_of_active (Fq := Fq) (K := K) p m N γ c σ x.1 x.2.1 x.2.2 hactx]
      have hH_int : IntegralAt P (Hf x.1 x.2.1 x.2.2 h0) :=
        integralAt_rankJetHf (Fq := Fq) (K := K) p m N P x.1 x.2.1 x.2.2 σ hfrob
          γ c (fun ν ℓ => hγ x.1 hrR x.2.1 hiI x.2.2 hbR ν ℓ)
          (fun ν => hc x.1 hrR x.2.1 hiI x.2.2 hbR ν) h0
      have hleadint : IntegralAt P lead0 := by
        dsimp only [lead0]
        exact integralAt_mul (integralAt_mul (integralAt_pow integralAt_neg_one' h0)
          (integralAt_pow (hUinv_int x.1 hrpos hrd) (p ^ m))) hH_int
      have hYint : IntegralAt P (T ^ (p ^ m - h0) * X x.1 x.2.1 x.2.2) := by
        have h := integralAt_add (integralAt_of_inPrime hlead0) hleadint
        rwa [sub_add_cancel] at h
      have hBx : B x = p ^ x.2.1 * (e * (x.2.2 + 1) - h0) := by
        dsimp only [B]
        rw [poleWeightF_of_active (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 hactx]
      have hstep := weight_step_active T (X x.1 x.2.1 x.2.2) hT0 e x.2.2 h0
        (p ^ x.2.1) Bmax (B x) (by rw [he]; exact hh0lt) hBx hBle
      have hstep' : T ^ Bmax * W x.1 x.2.1 x.2.2 ^ (p ^ x.2.1) =
          T ^ (Bmax - B x) * (T ^ (p ^ m - h0) * X x.1 x.2.1 x.2.2) ^ (p ^ x.2.1) := by
        rw [hWXx]
        simpa only [he] using hstep
      constructor
      · intro hBeq
        have hBz : Bmax - B x = 0 := by rw [hBeq]; exact Nat.sub_self _
        have hdiff := inPrime_pow_sub_of_inPrime P hlead0 hYint hleadint (p ^ x.2.1)
        rw [hstep', hBz, pow_zero, one_mul, hLT]
        exact hdiff
      · intro hBne
        have hBlt : B x < Bmax := lt_of_le_of_ne hBle hBne
        have hdpos : 1 ≤ Bmax - B x := by omega
        have hYpow_int : IntegralAt P
            ((T ^ (p ^ m - h0) * X x.1 x.2.1 x.2.2) ^ (p ^ x.2.1)) :=
          integralAt_pow hYint _
        rw [hstep']
        have hmul := inPrime_mul_left hYpow_int (inPrime_pow' hTk hdpos)
        simpa only [mul_comm] using hmul
    · have hXint : IntegralAt P (X x.1 x.2.1 x.2.2) := (hAct_X x hx).2 hactx
      have hLT : leadingTermF (Fq := Fq) (K := K) p m N γ c σ x.1 x.2.1 x.2.2 =
          X x.1 x.2.1 x.2.2 :=
        leadingTermF_eq_of_inactive (Fq := Fq) (K := K) p m N γ c σ x.1 x.2.1 x.2.2 hactx
      have hBx : B x = p ^ x.2.1 * (e * x.2.2) := by
        dsimp only [B]
        rw [poleWeightF_of_inactive (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 hactx, he]
      have hstep := weight_step_inactive T (X x.1 x.2.1 x.2.2) hT0 e x.2.2
        (p ^ x.2.1) Bmax (B x) hBx hBle
      have hstep' : T ^ Bmax * W x.1 x.2.1 x.2.2 ^ (p ^ x.2.1) =
          T ^ (Bmax - B x) * X x.1 x.2.1 x.2.2 ^ (p ^ x.2.1) := by
        rw [hWXx]
        simpa only [he] using hstep
      constructor
      · intro hBeq
        have hBz : Bmax - B x = 0 := by rw [hBeq]; exact Nat.sub_self _
        rw [hstep', hBz, pow_zero, one_mul, hLT]
        simpa using inPrime_zero (P := P)
      · intro hBne
        have hBlt : B x < Bmax := lt_of_le_of_ne hBle hBne
        have hdpos : 1 ≤ Bmax - B x := by omega
        have hXpow_int : IntegralAt P (X x.1 x.2.1 x.2.2 ^ (p ^ x.2.1)) :=
          integralAt_pow hXint _
        rw [hstep']
        have hmul := inPrime_mul_left hXpow_int (inPrime_pow' hTk hdpos)
        simpa only [mul_comm] using hmul
  have hbmax_pos : 1 ≤ Bmax := by
    obtain ⟨x, hxS, hactx⟩ := hact
    have hxpos : 0 < B x := by
      dsimp only [B]
      rw [poleWeightF_of_active (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 hactx]
      refine Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) ?_
      have hlt := firstJetF_lt (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 hactx
      have hle : p ^ m ≤ p ^ m * (x.2.2 + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      omega
    exact le_trans (Nat.succ_le_of_lt hxpos) (Finset.le_sup (f := B) hxS)
  have hScaled : InPrime P (T ^ Bmax * ∑ x ∈ S, W x.1 x.2.1 x.2.2 ^ (p ^ x.2.1)) := by
    have h := inPrime_mul_left hS_int (inPrime_pow' hTk hbmax_pos)
    simpa only [mul_comm] using h
  let top : Finset (ℕ × ℕ × ℕ) := S.filter (fun x => B x = Bmax)
  have hdiff : InPrime P (T ^ Bmax * ∑ x ∈ S, W x.1 x.2.1 x.2.2 ^ (p ^ x.2.1) -
      ∑ x ∈ top, leadingTermF (Fq := Fq) (K := K) p m N γ c σ x.1 x.2.1 x.2.2 ^
        (p ^ x.2.1)) := by
    have hEq : T ^ Bmax * ∑ x ∈ S, W x.1 x.2.1 x.2.2 ^ (p ^ x.2.1) -
        ∑ x ∈ top, leadingTermF (Fq := Fq) (K := K) p m N γ c σ x.1 x.2.1 x.2.2 ^
          (p ^ x.2.1) =
        ∑ x ∈ S, (T ^ Bmax * W x.1 x.2.1 x.2.2 ^ (p ^ x.2.1) -
          if B x = Bmax then
            leadingTermF (Fq := Fq) (K := K) p m N γ c σ x.1 x.2.1 x.2.2 ^ (p ^ x.2.1)
          else 0) := by
      dsimp only [top]
      rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_sub_distrib]
    rw [hEq]
    refine inPrime_sum' _ _ fun x hx => ?_
    by_cases hb : B x = Bmax
    · simp only [if_pos hb]; exact (hTerm x hx).1 hb
    · simp only [if_neg hb, sub_zero]; exact (hTerm x hx).2 hb
  have htop_sum : InPrime P (∑ x ∈ top,
      leadingTermF (Fq := Fq) (K := K) p m N γ c σ x.1 x.2.1 x.2.2 ^ (p ^ x.2.1)) := by
    have hsub := inPrime_sub' hScaled hdiff
    have heq : T ^ Bmax * ∑ x ∈ S, W x.1 x.2.1 x.2.2 ^ (p ^ x.2.1) -
        (T ^ Bmax * ∑ x ∈ S, W x.1 x.2.1 x.2.2 ^ (p ^ x.2.1) -
          ∑ x ∈ top, leadingTermF (Fq := Fq) (K := K) p m N γ c σ x.1 x.2.1 x.2.2 ^
            (p ^ x.2.1)) =
        ∑ x ∈ top, leadingTermF (Fq := Fq) (K := K) p m N γ c σ x.1 x.2.1 x.2.2 ^
          (p ^ x.2.1) := by ring
    rwa [heq] at hsub
  simpa only [S, B, Bmax, top] using htop_sum


/-- Arithmetic helper: for `h, h0 < e`, `e (b' + 1) - h = e (b + 1) - h0` forces `b' = b`. -/
lemma eq_of_mul_succ_sub_eq (e b b' h h0 : ℕ) (he : 0 < e) (hh : h < e) (hh0 : h0 < e)
    (hEq : e * (b' + 1) - h = e * (b + 1) - h0) : b' = b := by
  rcases lt_trichotomy b' b with hlt | heq | hgt
  · exfalso
    have h1 : e * (b' + 1) ≤ e * b :=
      Nat.mul_le_mul_left e (Nat.succ_le_of_lt hlt)
    have h4 : e * (b' + 1) - h ≤ e * b := le_trans (Nat.sub_le _ _) h1
    have h3 : e * (b + 1) = e * b + e := by ring
    have h2 : e * b + 1 ≤ e * (b + 1) - h0 := by omega
    omega
  · exact heq
  · exfalso
    set t := e * (b + 1) with ht
    have hb' : b + 1 ≤ b' := hgt
    have h1 : e * (b + 2) ≤ e * (b' + 1) :=
      Nat.mul_le_mul_left e (by omega)
    have h2 : e * (b + 2) - h ≤ e * (b' + 1) - h := Nat.sub_le_sub_right h1 h
    have h3 : e * (b + 2) = t + e := by rw [ht]; ring
    have h4 : t + 1 ≤ e * (b + 2) - h := by omega
    have h5 : e * (b + 1) - h0 ≤ t := Nat.sub_le _ _
    omega

/-- The leading collision coefficient `J_{r i ρ}` at the pole order of the first nonzero jet
reduces to that single jet term: only `(b, h₀)` contributes. -/
lemma leadCoeff_eq_of_firstJet (p m : ℕ) [Fact p.Prime] {n : ℕ → ℕ} (bmax : ℕ → ℕ)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) (r i b : ℕ)
    (hb : b ∈ Finset.range (bmax r + 1))
    (hact : activeF (Fq := Fq) (K := K) p m γ c σ r i b) :
    leadCoeff (Fq := Fq) (K := K) p m bmax γ c σ r i
        (p ^ m * (b + 1) - firstJetF (Fq := Fq) (K := K) p m γ c σ r i b) =
      (-1) ^ (firstJetF (Fq := Fq) (K := K) p m γ c σ r i b) *
        rankJetHf (Fq := Fq) (K := K) p m r i b γ c σ
          (firstJetF (Fq := Fq) (K := K) p m γ c σ r i b) := by
  classical
  set h0 := firstJetF (Fq := Fq) (K := K) p m γ c σ r i b with hh0def
  have hh0 : h0 < p ^ m := firstJetF_lt (Fq := Fq) (K := K) p m γ c σ r i b hact
  have he : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  unfold leadCoeff
  rw [Finset.sum_eq_single b]
  · have hsum : ∑ h ∈ Finset.range (p ^ m),
        (if p ^ m * (b + 1) - h = p ^ m * (b + 1) - h0 then
          (-1) ^ h * rankJetHf (Fq := Fq) (K := K) p m r i b γ c σ h else 0) =
        (-1) ^ h0 * rankJetHf (Fq := Fq) (K := K) p m r i b γ c σ h0 := by
      rw [Finset.sum_eq_single h0]
      · simp
      · intro h hh hne
        have hne' : p ^ m * (b + 1) - h ≠ p ^ m * (b + 1) - h0 := by
          intro hEq
          have hhlt : h < p ^ m := Finset.mem_range.mp hh
          have hle : p ^ m ≤ p ^ m * (b + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos b)
          apply hne
          omega
        simp [hne']
      · intro hnot
        exfalso
        exact hnot (Finset.mem_range.mpr hh0)
    rw [hsum]
  · intro b' hb' hne
    refine Finset.sum_eq_zero fun h hh => ?_
    have hne' : p ^ m * (b' + 1) - h ≠ p ^ m * (b + 1) - h0 := by
      intro hEq
      have := eq_of_mul_succ_sub_eq (p^m) b b' h h0 he (Finset.mem_range.mp hh) hh0 hEq
      exact hne this
    simp [hne']
  · intro hnot
    exfalso
    exact hnot hb


/-- Pure residue-field leading-pole equation: when no
inactive triple attains the maximal pole weight, the active leading collision coefficients
`J_{r i ρ}` (`leadCoeff`) satisfy
`Σ_{(r,i,b) top} (U_r^{-p^m} J_{r i ρ})^{p^i} ∈ P` with `ρ = p^m (b + 1) - h₀`. -/
theorem inPrime_leading_pole_equation
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (p m N : ℕ) [Fact p.Prime] [CharP K p]
    (hN : 1 ≤ N) (hdiv : p ^ m ∣ Fintype.card Fq ^ N)
    {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π) (hd : π.natDegree = N)
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (hPπ : P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π})
    (hunram : algebraMap Fq[X] (integralClosure Fq[X] K) π ∉ P ^ 2)
    (σ : K ≃ₐ[RatFunc Fq] K)
    (hfrob : ∀ y : K, IntegralAt P y → InPrime P (σ y - y ^ (Fintype.card Fq ^ N)))
    (R : Finset ℕ) (hRpos : ∀ r ∈ R, 0 < r) (hRdvd : ∀ r ∈ R, r ∣ N)
    (n : ℕ → ℕ) (bmax : ℕ → ℕ) (I : Finset ℕ)
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (ha : ∀ r ∈ R, ∀ i ∈ I, ∀ b ∈ Finset.range (bmax r + 1), ∀ ν,
      a r i b ν = ∑ ℓ ∈ Finset.range (p ^ m),
        γ r i b ν ℓ ^ (p ^ m) * (algebraMap (RatFunc Fq) K RatFunc.X) ^ ℓ)
    (hγ : ∀ r ∈ R, ∀ i ∈ I, ∀ b ∈ Finset.range (bmax r + 1), ∀ ν, ∀ ℓ,
      IntegralAt P (γ r i b ν ℓ))
    (hc : ∀ r ∈ R, ∀ i ∈ I, ∀ b ∈ Finset.range (bmax r + 1), ∀ ν,
      IntegralAt P (c r i b ν))
    (hint : IntegralAt P (∑ r ∈ R.filter (fun r => r ∣ N), ∑ i ∈ I,
      (∑ b ∈ Finset.range (bmax r + 1),
        (algebraMap (RatFunc Fq) K (dRankHasse (Fq := Fq) r N b)) ^ (p ^ m) *
        ∑ ν : Fin (n r), a r i b ν * c r i b ν ^ (Fintype.card Fq ^ N)) ^ (p ^ i)))
    (hact : ∃ x ∈ tripleSet bmax R I N,
      activeF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2)
    (hTopActive : ∀ x ∈ tripleSet bmax R I N,
      ¬ activeF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 →
      poleWeightF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 <
        (tripleSet bmax R I N).sup
          (fun y => poleWeightF (Fq := Fq) (K := K) p m γ c σ y.1 y.2.1 y.2.2)) :
    InPrime P (∑ x ∈ (tripleSet bmax R I N).filter (fun x =>
      poleWeightF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 =
        (tripleSet bmax R I N).sup
          (fun y => poleWeightF (Fq := Fq) (K := K) p m γ c σ y.1 y.2.1 y.2.2)),
      ((algebraMap Fq[X] K (Urank (Fq := Fq) x.1 N))⁻¹ ^ (p ^ m) *
        leadCoeff (Fq := Fq) (K := K) p m bmax γ c σ x.1 x.2.1
          (p ^ m * (x.2.2 + 1) -
            firstJetF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2)) ^
        (p ^ x.2.1)) := by
  classical
  let S : Finset (ℕ × ℕ × ℕ) := tripleSet bmax R I N
  let B : ℕ × ℕ × ℕ → ℕ := fun x =>
    poleWeightF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2
  let Bmax : ℕ := S.sup B
  have hmain := inPrime_leading_collision (Fq := Fq) (K := K) p m N hN hdiv hm hi hd
    P hPπ hunram σ hfrob R hRpos hRdvd n bmax I a c γ ha hγ hc hint hact
  have hactive_of_top : ∀ x ∈ S, B x = Bmax →
      activeF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 := by
    intro x hxS hx
    by_contra hni
    have hlt := hTopActive x hxS hni
    change B x < Bmax at hlt
    omega
  have hterm : ∀ x ∈ S, B x = Bmax →
      leadingTermF (Fq := Fq) (K := K) p m N γ c σ x.1 x.2.1 x.2.2 =
        (algebraMap Fq[X] K (Urank (Fq := Fq) x.1 N))⁻¹ ^ (p ^ m) *
          leadCoeff (Fq := Fq) (K := K) p m bmax γ c σ x.1 x.2.1
            (p ^ m * (x.2.2 + 1) -
              firstJetF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2) := by
    intro x hxS hxB
    have hactx := hactive_of_top x hxS hxB
    obtain ⟨hrR, hrd, hiI, hbR⟩ := mem_tripleSet.mp hxS
    rw [leadingTermF_eq_of_active (Fq := Fq) (K := K) p m N γ c σ x.1 x.2.1 x.2.2 hactx]
    rw [leadCoeff_eq_of_firstJet (Fq := Fq) (K := K) p m bmax γ c σ
      x.1 x.2.1 x.2.2 hbR hactx]
    ring
  have hsum_eq : ∑ x ∈ S.filter (fun x => B x = Bmax),
        leadingTermF (Fq := Fq) (K := K) p m N γ c σ x.1 x.2.1 x.2.2 ^ (p ^ x.2.1) =
      ∑ x ∈ S.filter (fun x => B x = Bmax),
        ((algebraMap Fq[X] K (Urank (Fq := Fq) x.1 N))⁻¹ ^ (p ^ m) *
          leadCoeff (Fq := Fq) (K := K) p m bmax γ c σ x.1 x.2.1
            (p ^ m * (x.2.2 + 1) -
              firstJetF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2)) ^
          (p ^ x.2.1) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨hxS, hxB⟩ := Finset.mem_filter.mp hx
    rw [hterm x hxS hxB]
  rw [hsum_eq] at hmain
  simpa only [S, B, Bmax] using hmain


/-- All index triples `(r, i, b)` over the rank set `R` (without the degree-divisibility
filter). -/
def allTripleSet (bmax : ℕ → ℕ) (R I : Finset ℕ) : Finset (ℕ × ℕ × ℕ) :=
  R.biUnion (fun r =>
    I.biUnion (fun i => (Finset.range (bmax r + 1)).image (fun b => (r, i, b))))

lemma tripleSet_eq_allTripleSet (bmax : ℕ → ℕ) (R I : Finset ℕ) (N : ℕ)
    (hdvd : ∀ r ∈ R, r ∣ N) :
    tripleSet bmax R I N = allTripleSet bmax R I := by
  classical
  unfold tripleSet allTripleSet
  have hR : R.filter (fun r => r ∣ N) = R :=
    Finset.filter_eq_self.mpr fun r hr => hdvd r hr
  rw [hR]

lemma mem_allTripleSet {bmax : ℕ → ℕ} {R I : Finset ℕ} {x : ℕ × ℕ × ℕ} :
    x ∈ allTripleSet bmax R I ↔
      x.1 ∈ R ∧ x.2.1 ∈ I ∧ x.2.2 ∈ Finset.range (bmax x.1 + 1) := by
  rcases x with ⟨r, i, b⟩
  simp only [allTripleSet, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨r', hr', i', hi', b', hb', h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨hr', hi', hb'⟩
  · rintro ⟨hr, hi, hb⟩
    exact ⟨r, hr, i, hi, b, hb, rfl⟩

/-- The fixed set `J` of top-weight active triples for the rank set `R`, the coefficient
families `γ, c` and the Frobenius `σ`: triples with a nonzero rank jet attaining the maximal
pole weight `sup_x poleWeightF x`.  This set does not depend on the degree `N` or the prime. -/
noncomputable def topCollisionSet (p m : ℕ) {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) : Finset (ℕ × ℕ × ℕ) := by
  classical
  exact (allTripleSet bmax R I).filter (fun x =>
    activeF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 ∧
    poleWeightF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 =
      (allTripleSet bmax R I).sup
        (fun y => poleWeightF (Fq := Fq) (K := K) p m γ c σ y.1 y.2.1 y.2.2))

lemma mem_topCollisionSet (p m : ℕ) {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) {x : ℕ × ℕ × ℕ} :
    x ∈ topCollisionSet (Fq := Fq) (K := K) p m bmax R I γ c σ ↔
      x ∈ allTripleSet bmax R I ∧
        activeF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 ∧
        poleWeightF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 =
          (allTripleSet bmax R I).sup
            (fun y => poleWeightF (Fq := Fq) (K := K) p m γ c σ y.1 y.2.1 y.2.2) := by
  classical
  unfold topCollisionSet
  rw [Finset.mem_filter]

/-- A top collision coefficient is nonzero when its triple has an active jet. -/
lemma leadCoeff_ne_zero_of_active (p m : ℕ) [Fact p.Prime] {n : ℕ → ℕ}
    (bmax : ℕ → ℕ) (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) (r i b : ℕ)
    (hb : b ∈ Finset.range (bmax r + 1))
    (hact : activeF (Fq := Fq) (K := K) p m γ c σ r i b) :
    leadCoeff (Fq := Fq) (K := K) p m bmax γ c σ r i
      (p ^ m * (b + 1) - firstJetF (Fq := Fq) (K := K) p m γ c σ r i b) ≠ 0 := by
  rw [leadCoeff_eq_of_firstJet (Fq := Fq) (K := K) p m bmax γ c σ r i b hb hact]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (firstJetF_spec (Fq := Fq) (K := K) p m γ c σ r i b hact)

/-- Fixed top set and cancellation equation.  Suppose all ranks in `R` divide the
degree `N`, some triple over `R` is active for `σ`, and no inactive triple attains the maximal
pole weight (so the top-weight set `J = topCollisionSet ...` consists of active triples).  Then
the fixed set `J` is nonempty, every coefficient `J_{r i ρ}` in it is nonzero, and for all
primes `P` above `π` satisfying the integrality hypothesis and the Frobenius condition, the
top-weight cancellation equation `Σ_{x ∈ J} (U_{r,N}^{-p^m} J_{r i ρ})^{p^i} ∈ P` holds with
`ρ = p^m (b + 1) - h₀(r,i,b)`. -/
theorem leading_collision_fixed
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (p m N : ℕ) [Fact p.Prime] [CharP K p]
    (hN : 1 ≤ N) (hdiv : p ^ m ∣ Fintype.card Fq ^ N)
    {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π) (hd : π.natDegree = N)
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (hPπ : P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π})
    (hunram : algebraMap Fq[X] (integralClosure Fq[X] K) π ∉ P ^ 2)
    (σ : K ≃ₐ[RatFunc Fq] K)
    (hfrob : ∀ y : K, IntegralAt P y → InPrime P (σ y - y ^ (Fintype.card Fq ^ N)))
    (R : Finset ℕ) (hRpos : ∀ r ∈ R, 0 < r) (hRdvd : ∀ r ∈ R, r ∣ N)
    (n : ℕ → ℕ) (bmax : ℕ → ℕ) (I : Finset ℕ)
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (ha : ∀ r ∈ R, ∀ i ∈ I, ∀ b ∈ Finset.range (bmax r + 1), ∀ ν,
      a r i b ν = ∑ ℓ ∈ Finset.range (p ^ m),
        γ r i b ν ℓ ^ (p ^ m) * (algebraMap (RatFunc Fq) K RatFunc.X) ^ ℓ)
    (hγ : ∀ r ∈ R, ∀ i ∈ I, ∀ b ∈ Finset.range (bmax r + 1), ∀ ν, ∀ ℓ,
      IntegralAt P (γ r i b ν ℓ))
    (hc : ∀ r ∈ R, ∀ i ∈ I, ∀ b ∈ Finset.range (bmax r + 1), ∀ ν,
      IntegralAt P (c r i b ν))
    (hint : IntegralAt P (∑ r ∈ R.filter (fun r => r ∣ N), ∑ i ∈ I,
      (∑ b ∈ Finset.range (bmax r + 1),
        (algebraMap (RatFunc Fq) K (dRankHasse (Fq := Fq) r N b)) ^ (p ^ m) *
        ∑ ν : Fin (n r), a r i b ν * c r i b ν ^ (Fintype.card Fq ^ N)) ^ (p ^ i)))
    (hact : ∃ x ∈ allTripleSet bmax R I,
      activeF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2)
    (hTopActive : ∀ x ∈ allTripleSet bmax R I,
      ¬ activeF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 →
      poleWeightF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 <
        (allTripleSet bmax R I).sup
          (fun y => poleWeightF (Fq := Fq) (K := K) p m γ c σ y.1 y.2.1 y.2.2)) :
    (topCollisionSet (Fq := Fq) (K := K) p m bmax R I γ c σ).Nonempty ∧
      (∀ x ∈ topCollisionSet (Fq := Fq) (K := K) p m bmax R I γ c σ,
        activeF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 ∧
        leadCoeff (Fq := Fq) (K := K) p m bmax γ c σ x.1 x.2.1
          (p ^ m * (x.2.2 + 1) -
            firstJetF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2) ≠ 0) ∧
      InPrime P (∑ x ∈ topCollisionSet (Fq := Fq) (K := K) p m bmax R I γ c σ,
        ((algebraMap Fq[X] K (Urank (Fq := Fq) x.1 N))⁻¹ ^ (p ^ m) *
          leadCoeff (Fq := Fq) (K := K) p m bmax γ c σ x.1 x.2.1
            (p ^ m * (x.2.2 + 1) -
              firstJetF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2)) ^
          (p ^ x.2.1)) := by
  classical
  have hts : tripleSet bmax R I N = allTripleSet bmax R I :=
    tripleSet_eq_allTripleSet bmax R I N hRdvd
  have hact_ts : ∃ x ∈ tripleSet bmax R I N,
      activeF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 := by
    obtain ⟨x, hx, hactx'⟩ := hact
    exact ⟨x, by rw [hts]; exact hx, hactx'⟩
  have hTop_ts : ∀ x ∈ tripleSet bmax R I N,
      ¬ activeF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 →
      poleWeightF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 <
        (tripleSet bmax R I N).sup
          (fun y => poleWeightF (Fq := Fq) (K := K) p m γ c σ y.1 y.2.1 y.2.2) := by
    intro x hx hni
    have hxall : x ∈ allTripleSet bmax R I := by rwa [hts] at hx
    have hlt := hTopActive x hxall hni
    simpa only [hts] using hlt
  have hmain := inPrime_leading_pole_equation (Fq := Fq) (K := K) p m N hN hdiv hm hi hd
    P hPπ hunram σ hfrob R hRpos hRdvd n bmax I a c γ ha hγ hc hint hact_ts hTop_ts
  have hset : (tripleSet bmax R I N).filter (fun x =>
      poleWeightF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 =
        (tripleSet bmax R I N).sup
          (fun y => poleWeightF (Fq := Fq) (K := K) p m γ c σ y.1 y.2.1 y.2.2)) =
      topCollisionSet (Fq := Fq) (K := K) p m bmax R I γ c σ := by
    rw [hts]
    ext x
    rw [Finset.mem_filter, mem_topCollisionSet]
    constructor
    · rintro ⟨hx, hxeq⟩
      have hact' : activeF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 := by
        by_contra hni
        have hlt := hTopActive x hx hni
        omega
      exact ⟨hx, hact', hxeq⟩
    · rintro ⟨hx, _, hxeq⟩
      exact ⟨hx, hxeq⟩
  have hnonempty : (topCollisionSet (Fq := Fq) (K := K) p m bmax R I γ c σ).Nonempty := by
    have hne : (allTripleSet bmax R I).Nonempty := by
      obtain ⟨x, hx, _⟩ := hact
      exact ⟨x, hx⟩
    obtain ⟨y, hy, hysup⟩ := Finset.exists_mem_eq_sup (allTripleSet bmax R I) hne
      (fun y => poleWeightF (Fq := Fq) (K := K) p m γ c σ y.1 y.2.1 y.2.2)
    have hacty : activeF (Fq := Fq) (K := K) p m γ c σ y.1 y.2.1 y.2.2 := by
      by_contra hni
      have hlt := hTopActive y hy hni
      omega
    refine ⟨y, ?_⟩
    rw [mem_topCollisionSet]
    exact ⟨hy, hacty, hysup.symm⟩
  refine ⟨hnonempty, ?_, ?_⟩
  · intro x hx
    rw [mem_topCollisionSet] at hx
    obtain ⟨hxall, hactx, _⟩ := hx
    obtain ⟨_, _, hbR⟩ := mem_allTripleSet.mp hxall
    exact ⟨hactx, leadCoeff_ne_zero_of_active (Fq := Fq) (K := K) p m bmax γ c σ
      x.1 x.2.1 x.2.2 hbR hactx⟩
  · rw [← hset]
    exact hmain

/-! ### Pair-grouped weight analysis

The pole weights `poleWeightF` are indexed by triples `(r, i, b)`.  We regroup them by the
pair `(r, i)` and give structural lemmas for the maximal weight, the pair-wise decomposition
of `topCollisionSet`, and an exact characterization of inactive triples attaining the global
top weight.
-/

/-- The set of pairs `(r, i)` with `r ∈ R` and `i ∈ I`. -/
def pairSet (R I : Finset ℕ) : Finset (ℕ × ℕ) :=
  R.biUnion (fun r => I.image (fun i => (r, i)))

lemma mem_pairSet {R I : Finset ℕ} {x : ℕ × ℕ} :
    x ∈ pairSet R I ↔ x.1 ∈ R ∧ x.2 ∈ I := by
  rcases x with ⟨r, i⟩
  simp [pairSet]

/-- Maximal pole weight inside the pair `(r, i)` over `0 ≤ b ≤ bmax r`. -/
noncomputable def pairWeightSup (p m : ℕ) {n : ℕ → ℕ} (bmax : ℕ → ℕ)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) (x : ℕ × ℕ) : ℕ :=
  (Finset.range (bmax x.1 + 1)).sup
    (fun b => poleWeightF (Fq := Fq) (K := K) p m γ c σ x.1 x.2 b)

lemma le_pairWeightSup (p m : ℕ) {n : ℕ → ℕ} (bmax : ℕ → ℕ)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) (x : ℕ × ℕ) {b : ℕ} (hb : b ≤ bmax x.1) :
    poleWeightF (Fq := Fq) (K := K) p m γ c σ x.1 x.2 b ≤
      pairWeightSup (Fq := Fq) (K := K) p m bmax γ c σ x := by
  classical
  unfold pairWeightSup
  exact Finset.le_sup (f := fun b =>
    poleWeightF (Fq := Fq) (K := K) p m γ c σ x.1 x.2 b)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hb))

lemma pairWeightSup_le_iff (p m : ℕ) {n : ℕ → ℕ} (bmax : ℕ → ℕ)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) (x : ℕ × ℕ) (W : ℕ) :
    pairWeightSup (Fq := Fq) (K := K) p m bmax γ c σ x ≤ W ↔
      ∀ b ≤ bmax x.1,
        poleWeightF (Fq := Fq) (K := K) p m γ c σ x.1 x.2 b ≤ W := by
  classical
  unfold pairWeightSup
  rw [Finset.sup_le_iff]
  constructor
  · intro h b hb
    exact h b (Finset.mem_range.mpr (Nat.lt_succ_of_le hb))
  · intro h b hb
    exact h b (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))

lemma exists_mem_pairWeightSup (p m : ℕ) {n : ℕ → ℕ} (bmax : ℕ → ℕ)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) (x : ℕ × ℕ) :
    ∃ b ≤ bmax x.1,
      poleWeightF (Fq := Fq) (K := K) p m γ c σ x.1 x.2 b =
        pairWeightSup (Fq := Fq) (K := K) p m bmax γ c σ x := by
  classical
  have hne : (Finset.range (bmax x.1 + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨b, hb, hbsup⟩ := Finset.exists_mem_eq_sup
    (Finset.range (bmax x.1 + 1)) hne
    (fun b => poleWeightF (Fq := Fq) (K := K) p m γ c σ x.1 x.2 b)
  exact ⟨b, Nat.lt_succ_iff.mp (Finset.mem_range.mp hb), hbsup.symm⟩

/-- The global top weight over all triples equals the supremum of the pair-wise suprema. -/
lemma sup_allTripleSet_eq_pairSet_sup (p m : ℕ) {n : ℕ → ℕ} (bmax : ℕ → ℕ)
    (R I : Finset ℕ)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) :
    (allTripleSet bmax R I).sup
        (fun y => poleWeightF (Fq := Fq) (K := K) p m γ c σ y.1 y.2.1 y.2.2) =
      (pairSet R I).sup
        (fun x => pairWeightSup (Fq := Fq) (K := K) p m bmax γ c σ x) := by
  classical
  apply le_antisymm
  · rw [Finset.sup_le_iff]
    intro y hy
    rcases y with ⟨r, i, b⟩
    obtain ⟨hr, hi, hb⟩ := mem_allTripleSet.mp hy
    have hbr : b ≤ bmax r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hpair : (r, i) ∈ pairSet R I := mem_pairSet.mpr ⟨hr, hi⟩
    exact le_trans (le_pairWeightSup p m bmax γ c σ (r, i) hbr)
      (Finset.le_sup (f := fun x =>
        pairWeightSup (Fq := Fq) (K := K) p m bmax γ c σ x) hpair)
  · rw [Finset.sup_le_iff]
    intro x hx
    obtain ⟨hr, hi⟩ := mem_pairSet.mp hx
    obtain ⟨b, hb, hbeq⟩ := exists_mem_pairWeightSup p m bmax γ c σ x
    have hmem : (x.1, x.2, b) ∈ allTripleSet bmax R I := by
      rw [mem_allTripleSet]
      exact ⟨hr, hi, Finset.mem_range.mpr (Nat.lt_succ_of_le hb)⟩
    have hle : poleWeightF (Fq := Fq) (K := K) p m γ c σ x.1 x.2 b ≤
        (allTripleSet bmax R I).sup
          (fun y => poleWeightF (Fq := Fq) (K := K) p m γ c σ y.1 y.2.1 y.2.2) :=
      Finset.le_sup (f := fun y =>
        poleWeightF (Fq := Fq) (K := K) p m γ c σ y.1 y.2.1 y.2.2) hmem
    rw [← hbeq]
    exact hle

lemma mem_topCollisionSet_iff_pairWeightSup (p m : ℕ) {n : ℕ → ℕ} (bmax : ℕ → ℕ)
    (R I : Finset ℕ)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) {x : ℕ × ℕ × ℕ} :
    x ∈ topCollisionSet (Fq := Fq) (K := K) p m bmax R I γ c σ ↔
      x.1 ∈ R ∧ x.2.1 ∈ I ∧ x.2.2 ≤ bmax x.1 ∧
      activeF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 ∧
      poleWeightF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 =
        (pairSet R I).sup
          (fun y => pairWeightSup (Fq := Fq) (K := K) p m bmax γ c σ y) := by
  rw [mem_topCollisionSet, mem_allTripleSet, sup_allTripleSet_eq_pairSet_sup,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨hr, hi, hb⟩, hact, hw⟩
    exact ⟨hr, hi, Nat.lt_succ_iff.mp hb, hact, hw⟩
  · rintro ⟨hr, hi, hb, hact, hw⟩
    exact ⟨⟨hr, hi, Nat.lt_succ_of_le hb⟩, hact, hw⟩

/-- The contribution of a single pair `(r, i)` to the fixed top collision set. -/
noncomputable def pairTopSet (p m : ℕ) {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) (x : ℕ × ℕ) : Finset (ℕ × ℕ × ℕ) := by
  classical
  exact ((Finset.range (bmax x.1 + 1)).filter (fun b =>
    activeF (Fq := Fq) (K := K) p m γ c σ x.1 x.2 b ∧
    poleWeightF (Fq := Fq) (K := K) p m γ c σ x.1 x.2 b =
      (pairSet R I).sup
        (fun y => pairWeightSup (Fq := Fq) (K := K) p m bmax γ c σ y))).image
    (fun b => (x.1, x.2, b))

/-- `topCollisionSet` decomposes as the disjoint union over pairs `(r, i)` of `pairTopSet`. -/
lemma topCollisionSet_eq_biUnion_pairTopSet (p m : ℕ) {n : ℕ → ℕ} (bmax : ℕ → ℕ)
    (R I : Finset ℕ)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) :
    topCollisionSet (Fq := Fq) (K := K) p m bmax R I γ c σ =
      (pairSet R I).biUnion (fun x => pairTopSet p m bmax R I γ c σ x) := by
  classical
  ext y
  rcases y with ⟨r, i, b⟩
  rw [Finset.mem_biUnion]
  constructor
  · intro hy
    rw [mem_topCollisionSet_iff_pairWeightSup] at hy
    obtain ⟨hr, hi, hb, hact, hw⟩ := hy
    refine ⟨(r, i), mem_pairSet.mpr ⟨hr, hi⟩, ?_⟩
    unfold pairTopSet
    refine Finset.mem_image.mpr ⟨b, ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hb), hact, hw⟩
  · intro hy
    obtain ⟨x, hx, hmem⟩ := hy
    rcases x with ⟨r', i'⟩
    unfold pairTopSet at hmem
    obtain ⟨b', hb', heq⟩ := Finset.mem_image.mp hmem
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    rw [Finset.mem_filter] at hb'
    obtain ⟨hbr, hact, hw⟩ := hb'
    obtain ⟨hr, hi⟩ := mem_pairSet.mp hx
    rw [mem_topCollisionSet_iff_pairWeightSup]
    exact ⟨hr, hi, Nat.lt_succ_iff.mp (Finset.mem_range.mp hbr), hact, hw⟩

/-- Triples attaining the global top weight without an active jet (the obstruction to the
hypothesis `hTopActive` of `leading_collision_fixed`). -/
noncomputable def inactiveTopSet (p m : ℕ) {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) : Finset (ℕ × ℕ × ℕ) := by
  classical
  exact (allTripleSet bmax R I).filter (fun x =>
    ¬ activeF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 ∧
    poleWeightF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 =
      (allTripleSet bmax R I).sup
        (fun y => poleWeightF (Fq := Fq) (K := K) p m γ c σ y.1 y.2.1 y.2.2))

lemma mem_inactiveTopSet (p m : ℕ) {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) {x : ℕ × ℕ × ℕ} :
    x ∈ inactiveTopSet (Fq := Fq) (K := K) p m bmax R I γ c σ ↔
      x ∈ allTripleSet bmax R I ∧
      ¬ activeF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 ∧
      poleWeightF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 =
        (allTripleSet bmax R I).sup
          (fun y => poleWeightF (Fq := Fq) (K := K) p m γ c σ y.1 y.2.1 y.2.2) := by
  classical
  simp [inactiveTopSet, Finset.mem_filter]

/-- **Exact condition for `hTopActive`.** There is no inactive top triple iff every
inactive triple has strictly smaller pole weight than the global supremum. -/
lemma inactiveTopSet_eq_empty_iff (p m : ℕ) {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) :
    inactiveTopSet (Fq := Fq) (K := K) p m bmax R I γ c σ = ∅ ↔
      ∀ x ∈ allTripleSet bmax R I,
        ¬ activeF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 →
        poleWeightF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 <
          (allTripleSet bmax R I).sup
            (fun y => poleWeightF (Fq := Fq) (K := K) p m γ c σ y.1 y.2.1 y.2.2) := by
  classical
  constructor
  · intro h x hx hni
    by_contra hnot
    push_neg at hnot
    have hmem : x ∈ inactiveTopSet (Fq := Fq) (K := K) p m bmax R I γ c σ := by
      rw [mem_inactiveTopSet]
      refine ⟨hx, hni, le_antisymm ?_ hnot⟩
      exact Finset.le_sup (f := fun y =>
        poleWeightF (Fq := Fq) (K := K) p m γ c σ y.1 y.2.1 y.2.2) hx
    rw [h] at hmem
    simp at hmem
  · intro h
    ext x
    simp only [Finset.notMem_empty, iff_false]
    intro hx
    rw [mem_inactiveTopSet] at hx
    obtain ⟨hxall, hni, hw⟩ := hx
    have := h x hxall hni
    omega

/-- The set of all triples attaining the global top weight (active or inactive). -/
noncomputable def topWeightSet (p m : ℕ) {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) : Finset (ℕ × ℕ × ℕ) := by
  classical
  exact (allTripleSet bmax R I).filter (fun x =>
    poleWeightF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 =
      (allTripleSet bmax R I).sup
        (fun y => poleWeightF (Fq := Fq) (K := K) p m γ c σ y.1 y.2.1 y.2.2))

lemma mem_topWeightSet (p m : ℕ) {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) {x : ℕ × ℕ × ℕ} :
    x ∈ topWeightSet (Fq := Fq) (K := K) p m bmax R I γ c σ ↔
      x ∈ allTripleSet bmax R I ∧
      poleWeightF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 =
        (allTripleSet bmax R I).sup
          (fun y => poleWeightF (Fq := Fq) (K := K) p m γ c σ y.1 y.2.1 y.2.2) := by
  classical
  simp [topWeightSet, Finset.mem_filter]

/-- **Exact top-set condition.** `topCollisionSet` coincides with the set of all top-weight
triples iff no inactive triple attains the top weight. -/
lemma topCollisionSet_eq_topWeightSet_iff (p m : ℕ) {n : ℕ → ℕ} (bmax : ℕ → ℕ)
    (R I : Finset ℕ)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) :
    topCollisionSet (Fq := Fq) (K := K) p m bmax R I γ c σ =
        topWeightSet (Fq := Fq) (K := K) p m bmax R I γ c σ ↔
      ∀ x ∈ allTripleSet bmax R I,
        ¬ activeF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 →
        poleWeightF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 <
          (allTripleSet bmax R I).sup
            (fun y => poleWeightF (Fq := Fq) (K := K) p m γ c σ y.1 y.2.1 y.2.2) := by
  classical
  constructor
  · intro heq x hx hni
    by_contra hnot
    push_neg at hnot
    have hxw : x ∈ topWeightSet (Fq := Fq) (K := K) p m bmax R I γ c σ := by
      rw [mem_topWeightSet]
      refine ⟨hx, le_antisymm ?_ hnot⟩
      exact Finset.le_sup (f := fun y =>
        poleWeightF (Fq := Fq) (K := K) p m γ c σ y.1 y.2.1 y.2.2) hx
    rw [← heq, mem_topCollisionSet] at hxw
    exact hni hxw.2.1
  · intro htop
    ext x
    rw [mem_topCollisionSet, mem_topWeightSet]
    constructor
    · rintro ⟨hx, hact, hw⟩
      exact ⟨hx, hw⟩
    · rintro ⟨hx, hw⟩
      have hact : activeF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 := by
        by_contra hni
        have := htop x hx hni
        omega
      exact ⟨hx, hact, hw⟩

/-- **Characterization of inactive top triples.** An inactive triple attains the global top
weight iff it belongs to `allTripleSet` and its own weight bounds all weights. -/
lemma mem_inactiveTopSet_iff_max (p m : ℕ) {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) {x : ℕ × ℕ × ℕ} :
    x ∈ inactiveTopSet (Fq := Fq) (K := K) p m bmax R I γ c σ ↔
      x ∈ allTripleSet bmax R I ∧
      ¬ activeF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 ∧
      ∀ y ∈ allTripleSet bmax R I,
        poleWeightF (Fq := Fq) (K := K) p m γ c σ y.1 y.2.1 y.2.2 ≤
          poleWeightF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 := by
  classical
  constructor
  · intro hx
    rw [mem_inactiveTopSet] at hx
    obtain ⟨hxa, hni, hw⟩ := hx
    refine ⟨hxa, hni, fun y hy => ?_⟩
    rw [hw]
    exact Finset.le_sup (f := fun y =>
      poleWeightF (Fq := Fq) (K := K) p m γ c σ y.1 y.2.1 y.2.2) hy
  · rintro ⟨hxa, hni, hmax⟩
    rw [mem_inactiveTopSet]
    refine ⟨hxa, hni, le_antisymm ?_ ?_⟩
    · exact Finset.le_sup (f := fun y =>
        poleWeightF (Fq := Fq) (K := K) p m γ c σ y.1 y.2.1 y.2.2) hxa
    · rw [Finset.sup_le_iff]
      intro y hy
      exact hmax y hy

/-- **Monotonicity in `b` within a pair.** An active weight at `b` is strictly larger than
the inactive bound at `b`, and larger than every active weight at `b' < b`. -/
lemma poleWeightF_lt_of_active_of_inactive_ge (p m : ℕ) {n : ℕ → ℕ}
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) (r i b b' : ℕ) [Fact p.Prime]
    (hb' : b ≤ b') (hact : activeF (Fq := Fq) (K := K) p m γ c σ r i b')
    (hni : ¬ activeF (Fq := Fq) (K := K) p m γ c σ r i b) :
    poleWeightF (Fq := Fq) (K := K) p m γ c σ r i b <
      poleWeightF (Fq := Fq) (K := K) p m γ c σ r i b' := by
  classical
  rw [poleWeightF_of_inactive (Fq := Fq) (K := K) p m γ c σ r i b hni,
    poleWeightF_of_active (Fq := Fq) (K := K) p m γ c σ r i b' hact]
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hP : 0 < p ^ m := Nat.pow_pos hp_pos
  have h0lt := firstJetF_lt (Fq := Fq) (K := K) p m γ c σ r i b' hact
  have hle : p ^ m * b ≤ p ^ m * b' := Nat.mul_le_mul_left _ hb'
  have heq : p ^ m * (b' + 1) = p ^ m * b' + p ^ m := by ring
  have hPle : p ^ m ≤ p ^ m * (b' + 1) := by
    calc p ^ m = p ^ m * 1 := (mul_one _).symm
      _ ≤ p ^ m * (b' + 1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le b'))
  have hgt : p ^ m * b < p ^ m * (b' + 1) - firstJetF (Fq := Fq) (K := K) p m γ c σ r i b' := by
    omega
  exact Nat.mul_lt_mul_of_pos_left hgt (Nat.pow_pos hp_pos)

/-- An inactive top triple excludes any active triple in the same pair at order `b ≥ b₀`. -/
lemma inactiveTop_no_active_ge (p m : ℕ) {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) [Fact p.Prime] {x : ℕ × ℕ × ℕ}
    (hx : x ∈ inactiveTopSet (Fq := Fq) (K := K) p m bmax R I γ c σ) :
    ∀ b, x.2.2 ≤ b → b ≤ bmax x.1 →
      ¬ activeF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 b := by
  classical
  intro b hge hb hact
  obtain ⟨hxa, hni, hmax⟩ := (mem_inactiveTopSet_iff_max (Fq := Fq) (K := K)
    p m bmax R I γ c σ).mp hx
  obtain ⟨hr, hi, _⟩ := mem_allTripleSet.mp hxa
  have hbA : (x.1, x.2.1, b) ∈ allTripleSet bmax R I :=
    mem_allTripleSet.mpr ⟨hr, hi, Finset.mem_range.mpr (Nat.lt_succ_of_le hb)⟩
  have hle := hmax _ hbA
  have hlt := poleWeightF_lt_of_active_of_inactive_ge (Fq := Fq) (K := K)
    p m γ c σ x.1 x.2.1 x.2.2 b hge hact hni
  exact (not_lt_of_ge hle) hlt


/-- Active triples attaining the global top weight at degree `N` (degree-filtered version of
`topCollisionSet`).  Defined with classical decidability because `activeF` is a predicate on `K`. -/
noncomputable def activeTopWeightSet (p m N : ℕ) {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) : Finset (ℕ × ℕ × ℕ) := by
  classical
  exact (tripleSet bmax R I N).filter (fun x =>
    activeF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 ∧
    poleWeightF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 =
      (tripleSet bmax R I N).sup
        (fun y => poleWeightF (Fq := Fq) (K := K) p m γ c σ y.1 y.2.1 y.2.2))

/-- Inactive triples attaining the global top weight at degree `N`. -/
noncomputable def inactiveTopWeightSet (p m N : ℕ) {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) : Finset (ℕ × ℕ × ℕ) := by
  classical
  exact (tripleSet bmax R I N).filter (fun x =>
    ¬ activeF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 ∧
    poleWeightF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 =
      (tripleSet bmax R I N).sup
        (fun y => poleWeightF (Fq := Fq) (K := K) p m γ c σ y.1 y.2.1 y.2.2))

lemma mem_activeTopWeightSet (p m N : ℕ) {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) {x : ℕ × ℕ × ℕ} :
    x ∈ activeTopWeightSet (Fq := Fq) (K := K) p m N bmax R I γ c σ ↔
      x ∈ tripleSet bmax R I N ∧
      activeF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 ∧
      poleWeightF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 =
        (tripleSet bmax R I N).sup
          (fun y => poleWeightF (Fq := Fq) (K := K) p m γ c σ y.1 y.2.1 y.2.2) := by
  classical
  simp [activeTopWeightSet, Finset.mem_filter]

lemma mem_inactiveTopWeightSet (p m N : ℕ) {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) {x : ℕ × ℕ × ℕ} :
    x ∈ inactiveTopWeightSet (Fq := Fq) (K := K) p m N bmax R I γ c σ ↔
      x ∈ tripleSet bmax R I N ∧
      ¬ activeF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 ∧
      poleWeightF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 =
        (tripleSet bmax R I N).sup
          (fun y => poleWeightF (Fq := Fq) (K := K) p m γ c σ y.1 y.2.1 y.2.2) := by
  classical
  simp [inactiveTopWeightSet, Finset.mem_filter]

/-- Under the divisibility hypothesis, the degree-filtered active top set is `topCollisionSet`. -/
lemma activeTopWeightSet_eq_topCollisionSet (p m N : ℕ) {n : ℕ → ℕ} (bmax : ℕ → ℕ)
    (R I : Finset ℕ)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) (hRdvd : ∀ r ∈ R, r ∣ N) :
    activeTopWeightSet (Fq := Fq) (K := K) p m N bmax R I γ c σ =
      topCollisionSet (Fq := Fq) (K := K) p m bmax R I γ c σ := by
  classical
  ext x
  rw [mem_activeTopWeightSet, mem_topCollisionSet,
    tripleSet_eq_allTripleSet bmax R I N hRdvd]

/-- The degree-filtered inactive top set is `inactiveTopSet`. -/
lemma inactiveTopWeightSet_eq_inactiveTopSet (p m N : ℕ) {n : ℕ → ℕ} (bmax : ℕ → ℕ)
    (R I : Finset ℕ)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) (hRdvd : ∀ r ∈ R, r ∣ N) :
    inactiveTopWeightSet (Fq := Fq) (K := K) p m N bmax R I γ c σ =
      inactiveTopSet (Fq := Fq) (K := K) p m bmax R I γ c σ := by
  classical
  ext x
  rw [mem_inactiveTopWeightSet, mem_inactiveTopSet,
    tripleSet_eq_allTripleSet bmax R I N hRdvd]

/-- **Refined leading collision equation.** Same setting as
`inPrime_leading_pole_equation`, but `hTopActive` is replaced by the strictly weaker
condition `hInactive`: the sum of the normalized expansions `hasseNormExpansion` of the
inactive triples attaining the global top weight is divisible by `P`.  When there is no
inactive top triple (`inactiveTopSet = ∅`, equivalently `hTopActive`) the condition is
trivial; in general it precisely licenses dropping the inactive-top contributions from the
collision equation. -/
theorem inPrime_leading_pole_equation_refined
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (p m N : ℕ) [Fact p.Prime] [CharP K p]
    (hN : 1 ≤ N) (hdiv : p ^ m ∣ Fintype.card Fq ^ N)
    {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π) (hd : π.natDegree = N)
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (hPπ : P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π})
    (hunram : algebraMap Fq[X] (integralClosure Fq[X] K) π ∉ P ^ 2)
    (σ : K ≃ₐ[RatFunc Fq] K)
    (hfrob : ∀ y : K, IntegralAt P y → InPrime P (σ y - y ^ (Fintype.card Fq ^ N)))
    (R : Finset ℕ) (hRpos : ∀ r ∈ R, 0 < r) (hRdvd : ∀ r ∈ R, r ∣ N)
    (n : ℕ → ℕ) (bmax : ℕ → ℕ) (I : Finset ℕ)
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (ha : ∀ r ∈ R, ∀ i ∈ I, ∀ b ∈ Finset.range (bmax r + 1), ∀ ν,
      a r i b ν = ∑ ℓ ∈ Finset.range (p ^ m),
        γ r i b ν ℓ ^ (p ^ m) * (algebraMap (RatFunc Fq) K RatFunc.X) ^ ℓ)
    (hγ : ∀ r ∈ R, ∀ i ∈ I, ∀ b ∈ Finset.range (bmax r + 1), ∀ ν, ∀ ℓ,
      IntegralAt P (γ r i b ν ℓ))
    (hc : ∀ r ∈ R, ∀ i ∈ I, ∀ b ∈ Finset.range (bmax r + 1), ∀ ν,
      IntegralAt P (c r i b ν))
    (hint : IntegralAt P (∑ r ∈ R.filter (fun r => r ∣ N), ∑ i ∈ I,
      (∑ b ∈ Finset.range (bmax r + 1),
        (algebraMap (RatFunc Fq) K (dRankHasse (Fq := Fq) r N b)) ^ (p ^ m) *
        ∑ ν : Fin (n r), a r i b ν * c r i b ν ^ (Fintype.card Fq ^ N)) ^ (p ^ i)))
    (hact : ∃ x ∈ tripleSet bmax R I N,
      activeF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2)
    (hInactive : InPrime P (∑ x ∈ inactiveTopWeightSet (Fq := Fq) (K := K)
        p m N bmax R I γ c σ,
        hasseNormExpansion (Fq := Fq) (K := K) p m N x.1 x.2.1 x.2.2 γ c ^
          (p ^ x.2.1))) :
    InPrime P (∑ x ∈ activeTopWeightSet (Fq := Fq) (K := K) p m N bmax R I γ c σ,
      ((algebraMap Fq[X] K (Urank (Fq := Fq) x.1 N))⁻¹ ^ (p ^ m) *
        leadCoeff (Fq := Fq) (K := K) p m bmax γ c σ x.1 x.2.1
          (p ^ m * (x.2.2 + 1) -
            firstJetF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2)) ^
        (p ^ x.2.1)) := by
  classical
  let S : Finset (ℕ × ℕ × ℕ) := tripleSet bmax R I N
  let B : ℕ × ℕ × ℕ → ℕ := fun x =>
    poleWeightF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2
  let Bmax : ℕ := S.sup B
  let pA : ℕ × ℕ × ℕ → Prop := fun x =>
    activeF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2
  have hmain := inPrime_leading_collision (Fq := Fq) (K := K) p m N hN hdiv hm hi hd
    P hPπ hunram σ hfrob R hRpos hRdvd n bmax I a c γ ha hγ hc hint hact
  have hmain' : InPrime P (∑ x ∈ S.filter (fun x => B x = Bmax),
      leadingTermF (Fq := Fq) (K := K) p m N γ c σ x.1 x.2.1 x.2.2 ^ (p ^ x.2.1)) := by
    simpa [S, B, Bmax] using hmain
  let Top : Finset (ℕ × ℕ × ℕ) := S.filter (fun x => B x = Bmax)
  have hsplit := Finset.sum_filter_add_sum_filter_not Top pA
    (fun x => leadingTermF (Fq := Fq) (K := K) p m N γ c σ x.1 x.2.1 x.2.2 ^
      (p ^ x.2.1))
  have hactive_filt : Top.filter pA =
      activeTopWeightSet (Fq := Fq) (K := K) p m N bmax R I γ c σ := by
    ext x
    simp [Top, S, B, Bmax, pA, activeTopWeightSet, Finset.mem_filter,
      and_comm, and_left_comm, and_assoc]
  have hinactive_filt : Top.filter (fun x => ¬ pA x) =
      inactiveTopWeightSet (Fq := Fq) (K := K) p m N bmax R I γ c σ := by
    ext x
    simp [Top, S, B, Bmax, pA, inactiveTopWeightSet, Finset.mem_filter,
      and_comm, and_left_comm, and_assoc]
  have hterm_base : ∀ x ∈ activeTopWeightSet (Fq := Fq) (K := K) p m N bmax R I γ c σ,
      leadingTermF (Fq := Fq) (K := K) p m N γ c σ x.1 x.2.1 x.2.2 =
        (algebraMap Fq[X] K (Urank (Fq := Fq) x.1 N))⁻¹ ^ (p ^ m) *
          leadCoeff (Fq := Fq) (K := K) p m bmax γ c σ x.1 x.2.1
            (p ^ m * (x.2.2 + 1) -
              firstJetF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2) := by
    intro x hx
    rw [mem_activeTopWeightSet] at hx
    obtain ⟨hxS, hactx, _⟩ := hx
    obtain ⟨_hrR, _hrd, _hiI, hbR⟩ := mem_tripleSet.mp hxS
    rw [leadingTermF_eq_of_active (Fq := Fq) (K := K) p m N γ c σ x.1 x.2.1 x.2.2 hactx]
    rw [leadCoeff_eq_of_firstJet (Fq := Fq) (K := K) p m bmax γ c σ
      x.1 x.2.1 x.2.2 hbR hactx]
    ring
  have hsum_act : (∑ x ∈ Top.filter pA,
        leadingTermF (Fq := Fq) (K := K) p m N γ c σ x.1 x.2.1 x.2.2 ^ (p ^ x.2.1)) =
      ∑ x ∈ activeTopWeightSet (Fq := Fq) (K := K) p m N bmax R I γ c σ,
        ((algebraMap Fq[X] K (Urank (Fq := Fq) x.1 N))⁻¹ ^ (p ^ m) *
          leadCoeff (Fq := Fq) (K := K) p m bmax γ c σ x.1 x.2.1
            (p ^ m * (x.2.2 + 1) -
              firstJetF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2)) ^
          (p ^ x.2.1) := by
    rw [hactive_filt]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hterm_base x hx]
  have hsum_inact : (∑ x ∈ Top.filter (fun x => ¬ pA x),
        leadingTermF (Fq := Fq) (K := K) p m N γ c σ x.1 x.2.1 x.2.2 ^ (p ^ x.2.1)) =
      ∑ x ∈ inactiveTopWeightSet (Fq := Fq) (K := K) p m N bmax R I γ c σ,
        hasseNormExpansion (Fq := Fq) (K := K) p m N x.1 x.2.1 x.2.2 γ c ^
          (p ^ x.2.1) := by
    rw [hinactive_filt]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [mem_inactiveTopWeightSet] at hx
    obtain ⟨_, hni, _⟩ := hx
    rw [leadingTermF_eq_of_inactive (Fq := Fq) (K := K) p m N γ c σ
      x.1 x.2.1 x.2.2 hni]
  have hmain_split : InPrime P
      ((∑ x ∈ Top.filter pA,
          leadingTermF (Fq := Fq) (K := K) p m N γ c σ x.1 x.2.1 x.2.2 ^ (p ^ x.2.1)) +
        ∑ x ∈ Top.filter (fun x => ¬ pA x),
          leadingTermF (Fq := Fq) (K := K) p m N γ c σ x.1 x.2.1 x.2.2 ^ (p ^ x.2.1)) := by
    rw [hsplit]
    exact hmain'
  have hinact_conv : InPrime P (∑ x ∈ Top.filter (fun x => ¬ pA x),
        leadingTermF (Fq := Fq) (K := K) p m N γ c σ x.1 x.2.1 x.2.2 ^ (p ^ x.2.1)) := by
    rw [hsum_inact]
    exact hInactive
  have hact_only : InPrime P (∑ x ∈ Top.filter pA,
      leadingTermF (Fq := Fq) (K := K) p m N γ c σ x.1 x.2.1 x.2.2 ^ (p ^ x.2.1)) := by
    have hsub := inPrime_sub' hmain_split hinact_conv
    have heq : (∑ x ∈ Top.filter pA,
          leadingTermF (Fq := Fq) (K := K) p m N γ c σ x.1 x.2.1 x.2.2 ^ (p ^ x.2.1)) +
        (∑ x ∈ Top.filter (fun x => ¬ pA x),
          leadingTermF (Fq := Fq) (K := K) p m N γ c σ x.1 x.2.1 x.2.2 ^ (p ^ x.2.1)) -
        (∑ x ∈ Top.filter (fun x => ¬ pA x),
          leadingTermF (Fq := Fq) (K := K) p m N γ c σ x.1 x.2.1 x.2.2 ^ (p ^ x.2.1)) =
        ∑ x ∈ Top.filter pA,
          leadingTermF (Fq := Fq) (K := K) p m N γ c σ x.1 x.2.1 x.2.2 ^ (p ^ x.2.1) :=
      add_sub_cancel_right _ _
    rwa [heq] at hsub
  rw [hsum_act] at hact_only
  exact hact_only

/-- **Pair-level condition.** Pair-form of the `hTopActive` hypothesis using the
pair decomposition: for every pair `(r, i)` and every inactive triple in it, the
pole weight is strictly below the global pair supremal weight.  This implies `hTopActive`, and
hence the `leadCoeff` collision equation of `inPrime_leading_pole_equation`. -/
theorem inPrime_leading_pole_equation_of_pairTop
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (p m N : ℕ) [Fact p.Prime] [CharP K p]
    (hN : 1 ≤ N) (hdiv : p ^ m ∣ Fintype.card Fq ^ N)
    {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π) (hd : π.natDegree = N)
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (hPπ : P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π})
    (hunram : algebraMap Fq[X] (integralClosure Fq[X] K) π ∉ P ^ 2)
    (σ : K ≃ₐ[RatFunc Fq] K)
    (hfrob : ∀ y : K, IntegralAt P y → InPrime P (σ y - y ^ (Fintype.card Fq ^ N)))
    (R : Finset ℕ) (hRpos : ∀ r ∈ R, 0 < r) (hRdvd : ∀ r ∈ R, r ∣ N)
    (n : ℕ → ℕ) (bmax : ℕ → ℕ) (I : Finset ℕ)
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (ha : ∀ r ∈ R, ∀ i ∈ I, ∀ b ∈ Finset.range (bmax r + 1), ∀ ν,
      a r i b ν = ∑ ℓ ∈ Finset.range (p ^ m),
        γ r i b ν ℓ ^ (p ^ m) * (algebraMap (RatFunc Fq) K RatFunc.X) ^ ℓ)
    (hγ : ∀ r ∈ R, ∀ i ∈ I, ∀ b ∈ Finset.range (bmax r + 1), ∀ ν, ∀ ℓ,
      IntegralAt P (γ r i b ν ℓ))
    (hc : ∀ r ∈ R, ∀ i ∈ I, ∀ b ∈ Finset.range (bmax r + 1), ∀ ν,
      IntegralAt P (c r i b ν))
    (hint : IntegralAt P (∑ r ∈ R.filter (fun r => r ∣ N), ∑ i ∈ I,
      (∑ b ∈ Finset.range (bmax r + 1),
        (algebraMap (RatFunc Fq) K (dRankHasse (Fq := Fq) r N b)) ^ (p ^ m) *
        ∑ ν : Fin (n r), a r i b ν * c r i b ν ^ (Fintype.card Fq ^ N)) ^ (p ^ i)))
    (hact : ∃ x ∈ tripleSet bmax R I N,
      activeF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2)
    (hPairTop : ∀ x ∈ pairSet R I, ∀ b ≤ bmax x.1,
      ¬ activeF (Fq := Fq) (K := K) p m γ c σ x.1 x.2 b →
      poleWeightF (Fq := Fq) (K := K) p m γ c σ x.1 x.2 b <
        (pairSet R I).sup
          (fun y => pairWeightSup (Fq := Fq) (K := K) p m bmax γ c σ y)) :
    InPrime P (∑ x ∈ (tripleSet bmax R I N).filter (fun x =>
      poleWeightF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 =
        (tripleSet bmax R I N).sup
          (fun y => poleWeightF (Fq := Fq) (K := K) p m γ c σ y.1 y.2.1 y.2.2)),
      ((algebraMap Fq[X] K (Urank (Fq := Fq) x.1 N))⁻¹ ^ (p ^ m) *
        leadCoeff (Fq := Fq) (K := K) p m bmax γ c σ x.1 x.2.1
          (p ^ m * (x.2.2 + 1) -
            firstJetF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2)) ^
        (p ^ x.2.1)) := by
  classical
  have hsup : (tripleSet bmax R I N).sup
        (fun y => poleWeightF (Fq := Fq) (K := K) p m γ c σ y.1 y.2.1 y.2.2) =
      (pairSet R I).sup
        (fun y => pairWeightSup (Fq := Fq) (K := K) p m bmax γ c σ y) := by
    rw [tripleSet_eq_allTripleSet bmax R I N hRdvd]
    exact sup_allTripleSet_eq_pairSet_sup (Fq := Fq) (K := K) p m bmax R I γ c σ
  refine inPrime_leading_pole_equation (Fq := Fq) (K := K) p m N hN hdiv hm hi hd
    P hPπ hunram σ hfrob R hRpos hRdvd n bmax I a c γ ha hγ hc hint hact ?_
  intro x hx hni
  have hxall : x ∈ allTripleSet bmax R I := by
    rw [tripleSet_eq_allTripleSet bmax R I N hRdvd] at hx
    exact hx
  obtain ⟨hr, hiI, hb⟩ := mem_allTripleSet.mp hxall
  have hb_le : x.2.2 ≤ bmax x.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  have hxpair : (x.1, x.2.1) ∈ pairSet R I := mem_pairSet.mpr ⟨hr, hiI⟩
  have hlt := hPairTop (x.1, x.2.1) hxpair x.2.2 hb_le hni
  rw [hsup]
  exact hlt

end Definitions

end CarlitzAxSchanuel

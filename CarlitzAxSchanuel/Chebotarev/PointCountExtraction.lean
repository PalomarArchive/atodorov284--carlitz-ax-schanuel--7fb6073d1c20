module

public import CarlitzAxSchanuel.Chebotarev.PointCount

@[expose] public section

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

/-! # Feeding a point-count lower bound into the P04 extraction interface (Z04b)

`PointCount.lean` supplies two layers: a finite-set fiber bound
`ncard_le_excluded_add_mul_ncard_of_fiber_le`, and a numerical inequality
`prime_count_lower_of_point_count`. This file composes them into a single extraction theorem:
a set of affine points over a finite field with at least half the field size and controlled
exclusions and fibers yields at least `q^N / (4 D N)` distinct degree-`N` primes. It is
generic in the evaluation set so the cofinal point-count lower bound from Z04a (or any other
route) can be fed in directly. -/

namespace CarlitzAxSchanuel.Chebotarev

/-- **Z04b (extraction wrapper).** If a finite set `S` of affine evaluations has at least
half the ambient field size, fibers of the first evaluation map have size at most `D`, fibers
over the excluded coordinates have size at most `N`, and the excluded coordinates contribute
at most `B` points with `D * B ≤ q^N / 4`, then the good values of `g` number at least
`q^N / (4 * D * N)`. -/
theorem prime_count_lower_of_evalSet
    {α β γ : Type*} {S : Set α} (hS : S.Finite)
    (f : α → β) (g : β → γ) {bad : Set β} (hbad : bad.Finite) {T : Set γ} (hT : T.Finite)
    {D N B : ℕ} {q : ℝ} (hD : 0 < D) (hN : 0 < N)
    (hB : bad.ncard ≤ B)
    (hf : ∀ b ∈ f '' S, {a ∈ S | f a = b}.ncard ≤ D)
    (hg : ∀ c ∈ g '' ((f '' S) \ bad), {b ∈ (f '' S) \ bad | g b = c}.ncard ≤ N)
    (himage : g '' ((f '' S) \ bad) ⊆ T)
    (hpoints : q ^ N / 2 ≤ (S.ncard : ℝ))
    (hexcluded : (D : ℝ) * B ≤ q ^ N / 4) :
    q ^ N / (4 * D * N) ≤ (T.ncard : ℝ) := by
  have hcount : S.ncard ≤ D * B + (D * N) * T.ncard :=
    ncard_le_excluded_add_mul_ncard_of_fiber_le hS f g hbad hT hB hf hg himage
  exact prime_count_lower_of_point_count (points := S.ncard) (excluded := B)
    (primes := T.ncard) (q := q) hD hN hcount hpoints hexcluded

/-- The same extraction wrapper with the exclusion bound stated in terms of the bad set's own
cardinality instead of an auxiliary `B`. -/
theorem prime_count_lower_of_evalSet'
    {α β γ : Type*} {S : Set α} (hS : S.Finite)
    (f : α → β) (g : β → γ) {bad : Set β} (hbad : bad.Finite) {T : Set γ} (hT : T.Finite)
    {D N : ℕ} {q : ℝ} (hD : 0 < D) (hN : 0 < N)
    (hf : ∀ b ∈ f '' S, {a ∈ S | f a = b}.ncard ≤ D)
    (hg : ∀ c ∈ g '' ((f '' S) \ bad), {b ∈ (f '' S) \ bad | g b = c}.ncard ≤ N)
    (himage : g '' ((f '' S) \ bad) ⊆ T)
    (hpoints : q ^ N / 2 ≤ (S.ncard : ℝ))
    (hexcluded : (D : ℝ) * (bad.ncard : ℕ) ≤ q ^ N / 4) :
    q ^ N / (4 * D * N) ≤ (T.ncard : ℝ) :=
  prime_count_lower_of_evalSet hS f g hbad hT hD hN le_rfl hf hg himage hpoints hexcluded


/-- **Z04b (cofinal form).** A cofinal lower bound `points N ≥ q^N/2` and an eventually small
exclusion contribution `D * excluded N ≤ q^N/4` produce cofinally many degrees with at least
`q^N / (4 D N)` good distinct primes. -/
theorem exists_cofinal_prime_count_lower_of_eventually_half
    {points primes excluded : ℕ → ℕ} {D : ℕ} {q : ℝ} (hD : 0 < D)
    (hcount : ∀ N, 0 < N → points N ≤ D * excluded N + (D * N) * primes N)
    (hpoints : ∀ N₀, ∃ N ≥ N₀, 0 < N ∧ q ^ N / 2 ≤ (points N : ℝ))
    (hexcluded : ∃ N₀, ∀ N ≥ N₀, (D : ℝ) * excluded N ≤ q ^ N / 4)
    (N₀ : ℕ) :
    ∃ N ≥ N₀, 0 < N ∧ q ^ N / (4 * D * N) ≤ (primes N : ℝ) := by
  obtain ⟨N₁, hN₁⟩ := hexcluded
  obtain ⟨N, hNN₀, hNpos, hhalf⟩ := hpoints (max N₀ N₁)
  have hN1 : N₁ ≤ N := le_trans (le_max_right _ _) hNN₀
  refine ⟨N, le_trans (le_max_left _ _) hNN₀, hNpos, ?_⟩
  exact prime_count_lower_of_point_count (points := points N) (excluded := excluded N)
    (primes := primes N) (q := q) hD hNpos (hcount N hNpos) hhalf (hN₁ N hN1)

end CarlitzAxSchanuel.Chebotarev

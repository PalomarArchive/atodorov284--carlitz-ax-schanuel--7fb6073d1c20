module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.FieldTheory.Minpoly.Basic

/-! # Counting primes from affine evaluations -/

@[expose] public section

namespace CarlitzAxSchanuel.Chebotarev

open Filter Polynomial Topology

/-- A map with fibers of size at most `D` sends a finite set to at least `1/D` as
many distinct values, in the multiplication form that also applies to an empty set. -/
theorem ncard_le_mul_ncard_image_of_fiber_le {α β : Type*} {s : Set α} (hs : s.Finite)
    (f : α → β) (D : ℕ) (hf : ∀ b ∈ f '' s, {a ∈ s | f a = b}.ncard ≤ D) :
    s.ncard ≤ D * (f '' s).ncard := by
  classical
  let fiber (b : β) : Set α := {a ∈ s | f a = b}
  let values := (hs.image f).toFinset
  have hcover : (⋃ b ∈ values, fiber b) = s := by
    ext a
    simp only [Set.mem_iUnion, Set.mem_ofPred, fiber, values, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨b, hb, ha, hab⟩
      exact ha
    · intro ha
      exact ⟨f a, Set.mem_image_of_mem f ha, ha, rfl⟩
  calc
    s.ncard = (⋃ b ∈ values, fiber b).ncard := congrArg Set.ncard hcover.symm
    _ ≤ ∑ b ∈ values, (fiber b).ncard := Finset.set_ncard_biUnion_le _ _
    _ ≤ ∑ _b ∈ values, D := Finset.sum_le_sum fun b hb => hf b (by simpa only [values, Set.Finite.mem_toFinset] using hb)
    _ = D * (f '' s).ncard := by rw [Set.ncard_eq_toFinset_card _ (hs.image f)]; simp [values, mul_comm]

/-- From evaluation points, discard the excluded coordinates and group the remaining
coordinates by their image. The fiber bounds `D` and `N` apply at the two respective stages. -/
theorem ncard_le_excluded_add_mul_ncard_of_fiber_le {α β γ : Type*} {S : Set α} (hS : S.Finite)
    (f : α → β) (g : β → γ) {bad : Set β} (hbad : bad.Finite) {T : Set γ} (hT : T.Finite)
    {D N B : ℕ} (hB : bad.ncard ≤ B)
    (hf : ∀ b ∈ f '' S, {a ∈ S | f a = b}.ncard ≤ D)
    (hg : ∀ c ∈ g '' ((f '' S) \ bad), {b ∈ (f '' S) \ bad | g b = c}.ncard ≤ N)
    (himage : g '' ((f '' S) \ bad) ⊆ T) :
    S.ncard ≤ D * B + (D * N) * T.ncard := by
  have hgood : ((f '' S) \ bad).ncard ≤ N * T.ncard :=
    (ncard_le_mul_ncard_image_of_fiber_le ((hS.image f).sdiff) g N hg).trans
      (Nat.mul_le_mul_left N (Set.ncard_le_ncard himage hT))
  calc
    S.ncard ≤ D * (f '' S).ncard := ncard_le_mul_ncard_image_of_fiber_le hS f D hf
    _ ≤ D * (((f '' S) \ bad).ncard + bad.ncard) :=
      Nat.mul_le_mul_left D (Set.ncard_le_ncard_sdiff_add_ncard _ _ hbad)
    _ ≤ D * (N * T.ncard + B) := Nat.mul_le_mul_left D (Nat.add_le_add hgood hB)
    _ = _ := by ring

/-- The fiber of the minimal polynomial map over a nonzero polynomial is bounded by the
number of roots, even when the allowed coordinates are restricted to a subset. -/
theorem ncard_minpoly_fiber_le_natDegree {k E : Type*} [Field k] [Field E] [Algebra k E]
    (S : Set E) {π : k[X]} (hπ : π ≠ 0) :
    {x ∈ S | minpoly k x = π}.ncard ≤ π.natDegree := by
  refine (Set.ncard_le_ncard ?_ (π.rootSet_finite E)).trans (π.ncard_rootSet_le E)
  rintro x ⟨_, hx⟩
  rw [Polynomial.mem_rootSet_of_ne hπ, ← hx]
  exact minpoly.aeval _ _

/-- The half-degree exclusion bound is eventually below any fixed positive fraction of `q^N`. -/
theorem eventually_mul_half_degree_pow_le (q D ε : ℝ) (hq : 1 < q) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, D * ((N / 2 : ℕ) : ℝ) * q ^ (N / 2) ≤ ε * q ^ N := by
  have hlim : Tendsto (fun m : ℕ => D * (m : ℝ) / q ^ m) atTop (𝓝 0) := by
    simpa only [pow_one, mul_zero, mul_div_assoc] using
      tendsto_const_nhds (x := D) |>.mul (tendsto_pow_const_div_const_pow_of_one_lt 1 hq)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  refine ⟨2 * m₀, fun N hN => ?_⟩
  let m := N / 2
  have hm : m₀ ≤ m := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)
  have hqpos : 0 < q := by linarith
  have hexcl : D * (m : ℝ) < ε * q ^ m := (div_lt_iff₀ (pow_pos hqpos _)).mp (hm₀ m hm)
  have hdeg : m + m ≤ N := by dsimp [m]; omega
  calc
    D * (m : ℝ) * q ^ m ≤ (ε * q ^ m) * q ^ m :=
      mul_le_mul_of_nonneg_right hexcl.le (pow_nonneg hqpos.le _)
    _ = ε * q ^ (m + m) := by rw [pow_add, mul_assoc]
    _ ≤ ε * q ^ N := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq.le hdeg) hε.le

/-- A point count of at least `q^N / 2`, with exclusions contributing at most
`q^N / 4`, leaves a prime count of at least `q^N / (4DN)`. -/
theorem prime_count_lower_of_point_count {points excluded primes D N : ℕ} {q : ℝ}
    (hD : 0 < D) (hN : 0 < N)
    (hcount : points ≤ D * excluded + (D * N) * primes)
    (hpoints : q ^ N / 2 ≤ points) (hexcluded : (D : ℝ) * excluded ≤ q ^ N / 4) :
    q ^ N / (4 * D * N) ≤ primes := by
  have hcount' : (points : ℝ) ≤ D * excluded + (D * N) * primes := by exact_mod_cast hcount
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

end CarlitzAxSchanuel.Chebotarev

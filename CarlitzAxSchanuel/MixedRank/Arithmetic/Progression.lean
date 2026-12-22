module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.SeparationDefs

@[expose] public section

set_option warningAsError false

/-!
# Cofinal Frobenius degrees in a fixed rank progression

Extract an unbounded degree progression from the cofinal Chebotarev count while keeping the
divisibility pattern for a finite set of ranks fixed. Membership in `frobPrimes` already imposes
the compatibility of the degree with the action on the finite constants.
-/

namespace CarlitzAxSchanuel

open CarlitzAxSchanuel.Arithmetic
open Polynomial

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- A common period divisible by each positive rank in `R`. -/
def rankPeriod (R : Finset ℕ) : ℕ := ∏ r ∈ R, r

/-- If a residue fixes which ranks in `R` divide the degree, the lcm of the active ranks divides
that degree. -/
theorem activeRankLcm_dvd_of_pattern (R : Finset ℕ) (a N : ℕ)
    (hpattern : ∀ r ∈ R, (r ∣ N ↔ r ∣ a)) :
    Finset.lcm (R.filter (fun r => r ∣ a)) id ∣ N := by
  apply Finset.lcm_dvd
  intro r hr
  have hrR : r ∈ R := (Finset.mem_filter.mp hr).1
  exact hpattern r hrR |>.mpr (Finset.mem_filter.mp hr).2

/-- From a cofinal Frobenius count and a finite set of ranks, extract arbitrarily large
degrees in one residue class modulo a common multiple of those ranks. Along this progression the
active set `{r ∈ R | r ∣ N}` is fixed; every counted degree retains the Frobenius compatibility
condition built into `frobPrimes`. -/
theorem exists_frobenius_progression_fixed_active_ranks
    {K : Type*} [Field K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    (σ : K ≃ₐ[RatFunc Fq] K)
    (hcount : FrobeniusCountCofinal (Fq := Fq) (K := K) σ)
    (R : Finset ℕ) (hRpos : ∀ r ∈ R, 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∃ a : Fin (rankPeriod R),
      ∀ N₀ : ℕ, ∃ N ≥ N₀,
        c * (Fintype.card Fq : ℝ) ^ N / N ≤ (frobPrimes (Fq := Fq) K σ N).ncard ∧
          ∀ r ∈ R, (r ∣ N ↔ r ∣ a.val) := by
  classical
  rcases hcount with ⟨c, hc, hbound⟩
  let D : ℕ := rankPeriod R
  have hDpos : 0 < D := by
    exact Finset.prod_pos fun r hr => hRpos r hr
  let good : ℕ → Prop := fun N =>
    c * (Fintype.card Fq : ℝ) ^ N / N ≤ (frobPrimes (Fq := Fq) K σ N).ncard
  have hres : ∃ a : Fin D, ∀ N₀ : ℕ, ∃ N ≥ N₀, good N ∧ N % D = a.val := by
    by_contra h
    push_neg at h
    choose B hB using h
    let M : ℕ := Finset.univ.sup B
    obtain ⟨N, hN, hgood⟩ := hbound M
    let a : Fin D := ⟨N % D, Nat.mod_lt N hDpos⟩
    have hBM : B a ≤ M := Finset.le_sup (f := B) (Finset.mem_univ a)
    have hbad := hB a N (by dsimp [M] at hN ⊢; omega)
    have hgood' : good N := by simpa [good] using hgood
    exact hbad hgood' rfl
  obtain ⟨a, ha⟩ := hres
  refine ⟨c, hc, a, fun N₀ => ?_⟩
  obtain ⟨N, hN, hgood, hNa⟩ := ha N₀
  refine ⟨N, hN, hgood, fun r hr => ?_⟩
  have hrD : r ∣ D := by
    dsimp [D, rankPeriod]
    exact Finset.dvd_prod_of_mem (fun x => x) hr
  have hmod0 : N % D % r = N % r := Nat.mod_mod_of_dvd _ hrD
  have hmod : a.val % r = N % r := by
    simpa [hNa] using hmod0
  constructor
  · intro hNdiv
    rw [Nat.dvd_iff_mod_eq_zero] at hNdiv ⊢
    rw [hmod]
    exact hNdiv
  · intro hadiv
    rw [Nat.dvd_iff_mod_eq_zero] at hadiv ⊢
    rw [← hmod]
    exact hadiv

end CarlitzAxSchanuel

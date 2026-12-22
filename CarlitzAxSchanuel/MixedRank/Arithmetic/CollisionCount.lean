module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.CountAssembly
public import CarlitzAxSchanuel.MixedRank.Arithmetic.Comparison
public import CarlitzAxSchanuel.MixedRank.Arithmetic.Progression

@[expose] public section

set_option warningAsError false

set_option maxHeartbeats 1000000

/-!
# Contradiction step for the separation assembly

This module combines:

* the per-prime conclusion `g ∣ evalConj l G g` (supplied below as `hdiv`), which
  places every prime in `frobPrimes K σ N` into `conjugateBadPrimes l G N`;
* the uniform bad-prime bound `ncard_conjugate_bad_le`;
* the exponential comparison `eventually_conjugate_count_lt`;
* the fixed-active-rank progression.

The main result `contradiction_of_cofinal_progression` turns a cofinal lower bound `c q^N / N`
for `frobPrimes` along a progression with `l ∣ N`, together with the divisibility input,
into `False`.
-/

namespace CarlitzAxSchanuel

open Polynomial CarlitzAxSchanuel.Arithmetic

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- Finiteness of the set of monic polynomials of fixed degree over a finite field. -/
lemma finite_monic_natDegree {L : Type*} [Field L] [Fintype L] (N : ℕ) :
    ({g : L[X] | g.Monic ∧ g.natDegree = N} : Set L[X]).Finite := by
  classical
  let B := Polynomial.degreeLT L (N + 1)
  letI : Finite B := Finite.of_equiv _ (Polynomial.degreeLTEquiv L (N + 1)).symm.toEquiv
  refine (Set.toFinite (B : Set L[X])).subset ?_
  intro g hg
  change g ∈ (Polynomial.degreeLT L (N + 1) : Submodule L L[X])
  rw [Polynomial.mem_degreeLT]
  have hg0 : g ≠ 0 := hg.1.ne_zero
  rw [Polynomial.degree_eq_natDegree hg0, hg.2]
  exact_mod_cast Nat.lt_succ_self N

/-- **Per-prime bridge.** If every prime in `frobPrimes K σ N` has a monic
degree-`N/l` factor `g` over `Fql` dividing `evalConj l G g` (the output), then every
such prime is a conjugate bad prime. -/
lemma frobPrimes_subset_conjugateBadPrimes_of_factor_dvd
    {Fql K : Type*} [Field Fql] [Algebra Fq Fql]
    [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    [Field K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    (l N : ℕ) (G : MvPolynomial (Option (Fin l)) Fql)
    (σ : K ≃ₐ[RatFunc Fq] K)
    (hdiv : ∀ π ∈ frobPrimes (Fq := Fq) K σ N,
      ∃ g : Fql[X], g.Monic ∧ g.natDegree = N / l ∧
        g ∣ Polynomial.map (algebraMap Fq Fql) π ∧
        g ∣ evalConj (Fq := Fq) l G g) :
    frobPrimes (Fq := Fq) K σ N ⊆ conjugateBadPrimes (Fq := Fq) l G N := by
  intro π hπ
  obtain ⟨g, hgmonic, hgdeg, hgdvd, hgeval⟩ := hdiv π hπ
  obtain ⟨hmonic, hirr, hdeg, -⟩ := hπ
  exact ⟨hmonic, hirr, hdeg, g, hgmonic, hgdeg, hgdvd, hgeval⟩

/-- **Contradiction.** Along a progression of degrees `l ∣ N` with cofinal Chebotarev
lower bound `c q^N / N`, the divisibility input forces `frobPrimes K σ N` into
`conjugateBadPrimes l G N`; then contradict the lower bound. -/
theorem contradiction_of_cofinal_progression
    {Fql K : Type*} [Field Fql] [Algebra Fq Fql]
    [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    [Field K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq[X] (RatFunc Fq) K]
    (p l : ℕ) [Fact p.Prime] (hp : p = ringChar Fq) (hl : 0 < l)
    (hdeg : Module.finrank Fq Fql = l)
    (G : MvPolynomial (Option (Fin l)) Fql) (hG : G ≠ 0)
    (σ : K ≃ₐ[RatFunc Fq] K)
    (c : ℝ) (hc : 0 < c)
    (hcount : ∀ N₀ : ℕ, ∃ N ≥ N₀, 0 < N ∧ l ∣ N ∧
      c * (Fintype.card Fq : ℝ) ^ N / N ≤
        (frobPrimes (Fq := Fq) K σ N).ncard)
    (hdiv : ∃ N₀ : ℕ, ∀ N ≥ N₀, 0 < N → l ∣ N →
      ∀ π ∈ frobPrimes (Fq := Fq) K σ N,
        ∃ g : Fql[X], g.Monic ∧ g.natDegree = N / l ∧
          g ∣ Polynomial.map (algebraMap Fq Fql) π ∧
          g ∣ evalConj (Fq := Fq) l G g) :
    False := by
  classical
  letI : Finite Fql := Module.finite_of_finite Fq
  haveI : Fintype Fql := Fintype.ofFinite Fql
  obtain ⟨C, hC⟩ :=
    ncard_conjugate_bad_le (Fq := Fq) (Fql := Fql) p l hp hl hdeg G hG
  have hq : 2 ≤ Fintype.card Fq := by
    have h := Fintype.one_lt_card (α := Fq)
    omega
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨Nsg, hsg⟩ :=
    eventually_conjugate_count_lt (Fintype.card Fq) p l hq hp2 hl (C : ℝ) c hc
  obtain ⟨Ndiv, hdivN⟩ := hdiv
  obtain ⟨N, hNmax, hNpos, hldvd, hlower⟩ := hcount (max (max Ndiv Nsg) 1)
  have hNdiv : Ndiv ≤ N := by omega
  have hNsg : Nsg ≤ N := by omega
  have hfactor := hdivN N hNdiv hNpos hldvd
  have hsubset := frobPrimes_subset_conjugateBadPrimes_of_factor_dvd (Fq := Fq)
    (Fql := Fql) (K := K) l N G σ hfactor
  have hBfin : (conjugateBadPrimes (Fq := Fq) l G N).Finite :=
    (finite_monic_natDegree (L := Fq) N).subset fun π hπ => ⟨hπ.1, hπ.2.2.1⟩
  have hNcard : (frobPrimes (Fq := Fq) K σ N).ncard ≤
      (conjugateBadPrimes (Fq := Fq) l G N).ncard :=
    Set.ncard_le_ncard hsubset hBfin
  have hNcardR : ((frobPrimes (Fq := Fq) K σ N).ncard : ℝ) ≤
      ((conjugateBadPrimes (Fq := Fq) l G N).ncard : ℝ) := by
    exact_mod_cast hNcard
  have hCNTreal : ((conjugateBadPrimes (Fq := Fq) l G N).ncard : ℝ) ≤
      (C : ℝ) * ((Fintype.card Fq : ℝ) ^ (N - (N / l + p - 1) / p) +
        (Fintype.card Fq : ℝ) ^ (N - N / l + (N / l + p - 1) / p)) := by
    have h := hC N hNpos hldvd
    exact_mod_cast h
  have hle : c * (Fintype.card Fq : ℝ) ^ N / N ≤
      (C : ℝ) * ((Fintype.card Fq : ℝ) ^ (N - (N / l + p - 1) / p) +
        (Fintype.card Fq : ℝ) ^ (N - N / l + (N / l + p - 1) / p)) :=
    hlower.trans (hNcardR.trans hCNTreal)
  have hlt := hsg N hNsg
  exact (not_lt_of_ge hle) hlt

/-- The lcm of a filtered positive rank set is positive (the empty lcm is `1`). -/
lemma active_lcm_pos (R : Finset ℕ) (a : ℕ) (hRpos : ∀ r ∈ R, 0 < r) :
    0 < Finset.lcm (R.filter (fun r => r ∣ a)) id := by
  classical
  apply Nat.pos_of_ne_zero
  rw [Finset.lcm_ne_zero_iff]
  intro r hr
  exact (hRpos r (Finset.mem_filter.mp hr).1).ne'

/-- **Progression extraction.** From a cofinal Frobenius count and a finite rank
set, obtain a residue class `a` and the active-rank lcm `l` such that arbitrarily large
degrees `N` with `l ∣ N` satisfy the Chebotarev lower bound. -/
theorem progression_lower_bound_of_cofinal
    {K : Type*} [Field K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    (σ : K ≃ₐ[RatFunc Fq] K)
    (hcount : CarlitzAxSchanuel.Arithmetic.FrobeniusCountCofinal (Fq := Fq) (K := K) σ)
    (R : Finset ℕ) (hRpos : ∀ r ∈ R, 0 < r) :
    ∃ a : Fin (rankPeriod R),
      let l := Finset.lcm (R.filter (fun r => r ∣ a.val)) id
      0 < l ∧ ∃ c : ℝ, 0 < c ∧ ∀ N₀ : ℕ, ∃ N ≥ N₀, 0 < N ∧ l ∣ N ∧
        c * (Fintype.card Fq : ℝ) ^ N / N ≤
          (frobPrimes (Fq := Fq) K σ N).ncard := by
  obtain ⟨c, hc, a, ha⟩ :=
    exists_frobenius_progression_fixed_active_ranks (Fq := Fq) (K := K) σ hcount R hRpos
  refine ⟨a, ?_⟩
  let l := Finset.lcm (R.filter (fun r => r ∣ a.val)) id
  have hl : 0 < l := active_lcm_pos R a.val hRpos
  refine ⟨hl, c, hc, fun N₀ => ?_⟩
  obtain ⟨N, hN, hbound, hpat⟩ := ha (max N₀ 1)
  have hNpos : 0 < N := by omega
  have hdvd : l ∣ N := activeRankLcm_dvd_of_pattern R a.val N hpat
  exact ⟨N, by omega, hNpos, hdvd, hbound⟩

end CarlitzAxSchanuel

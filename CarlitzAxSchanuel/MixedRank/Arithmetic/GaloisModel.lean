module

public import CarlitzAxSchanuel.MixedRank.Operator
public import CarlitzAxSchanuel.Arithmetic.RankCondition

@[expose] public section

set_option warningAsError false

/-!
# Finite Galois models with rank constants

Extend the finite Galois model for finitely many algebraic coefficients so it also contains the
roots of `X^(q^r) - X` for each active rank `r`.
-/

namespace CarlitzAxSchanuel

open Polynomial

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {K : Type*} [Field K] [Algebra (RatFunc Fq) K] [IsAlgClosed K]
variable {p : ℕ} [Fact p.Prime] [CharP K p]

/-- A finite Galois model contains all sufficiently high Frobenius powers of a finite
algebraic set and all rank constants for a finite set of positive ranks. -/
theorem exists_galois_model_with_rank_constants (ranks : Finset ℕ)
    (hranks : ∀ r ∈ ranks, 0 < r) (S : Finset K)
    (hS : ∀ x ∈ S, IsAlgebraic (RatFunc Fq) x) :
    ∃ (m₀ : ℕ) (E : IntermediateField (RatFunc Fq) K),
      FiniteDimensional (RatFunc Fq) E ∧ IsGalois (RatFunc Fq) E ∧
        (∀ x ∈ S, ∀ m ≥ m₀, x ^ (p ^ m) ∈ E) ∧
        (∀ r ∈ ranks, ∀ x : K, x ^ qRank (Fq := Fq) r = x → x ∈ E) := by
  classical
  have hqbase : 1 < Fintype.card Fq :=
    Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have hrootFinite (r : ℕ) (hr : 0 < r) :
      {x : K | x ^ qRank (Fq := Fq) r = x}.Finite := by
    have hq : 1 < qRank (Fq := Fq) r := by
      dsimp [qRank]
      exact Nat.one_lt_pow (by omega) hqbase
    have hpoly : (Polynomial.X ^ qRank (Fq := Fq) r - Polynomial.X : Polynomial K) ≠ 0 :=
      Polynomial.X_pow_sub_X_ne_zero hq
    have hfinite : {x : K | (Polynomial.X ^ qRank (Fq := Fq) r - Polynomial.X :
        Polynomial K).eval x = 0}.Finite :=
      Polynomial.finite_setOfPred_isRoot hpoly
    refine hfinite.subset ?_
    intro x hx
    change (Polynomial.X ^ qRank (Fq := Fq) r - Polynomial.X : Polynomial K).eval x = 0
    simpa [Polynomial.eval_sub, Polynomial.eval_X_pow, Polynomial.eval_X, sub_eq_zero] using hx
  let rootFinset : Finset K := ranks.attach.biUnion fun r =>
    (hrootFinite r.1 (hranks r.1 r.2)).toFinset
  have hrootMem (r : ℕ) (hr : r ∈ ranks) (x : K)
      (hx : x ^ qRank (Fq := Fq) r = x) : x ∈ rootFinset := by
    apply Finset.mem_biUnion.mpr
    refine ⟨⟨r, hr⟩, Finset.mem_attach _ _, ?_⟩
    exact (hrootFinite r (hranks r hr)).mem_toFinset.mpr hx
  have hrootOfMem {x : K} (hx : x ∈ rootFinset) :
      ∃ r ∈ ranks, x ^ qRank (Fq := Fq) r = x := by
    rcases Finset.mem_biUnion.mp hx with ⟨⟨r, hr⟩, _, hxfin⟩
    exact ⟨r, hr, (hrootFinite r (hranks r hr)).mem_toFinset.mp hxfin⟩
  have hrootAlg (r : ℕ) (hr : 0 < r) (x : K)
      (hx : x ^ qRank (Fq := Fq) r = x) : IsAlgebraic (RatFunc Fq) x := by
    have hq : 1 < qRank (Fq := Fq) r := by
      dsimp [qRank]
      exact Nat.one_lt_pow (by omega) hqbase
    let f : Polynomial (RatFunc Fq) := Polynomial.X ^ qRank (Fq := Fq) r - Polynomial.X
    have hf : f ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hq
    refine ⟨f, hf, ?_⟩
    simp [f, hx]
  let S' := S ∪ rootFinset
  have hS' : ∀ x ∈ S', IsAlgebraic (RatFunc Fq) x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxS | hxroot
    · exact hS x hxS
    · obtain ⟨r, hr, hxr⟩ := hrootOfMem hxroot
      exact hrootAlg r (hranks r hr) x hxr
  obtain ⟨m₀, E, hEfin, hEgal, hEpow⟩ :=
    CarlitzAxSchanuel.exists_galois_model (Fq := Fq) (K := K) S' hS'
  refine ⟨m₀, E, hEfin, hEgal, ?_, ?_⟩
  · intro x hx m hm
    exact hEpow x (Finset.mem_union.mpr (Or.inl hx)) m hm
  · intro r hr x hx
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x
      (Nat.pow_pos (Fact.out : Nat.Prime p).pos)
    letI : PerfectRing K p := IsAlgClosed.perfectRing K p
    have hF : ∀ z : K, (iterateFrobeniusEquiv K p m₀) z = z ^ (p ^ m₀) := by
      intro z
      simp [iterateFrobeniusEquiv_apply, iterateFrobenius_def]
    have hcomp : (y ^ qRank (Fq := Fq) r) ^ (p ^ m₀) =
        (y ^ (p ^ m₀)) ^ qRank (Fq := Fq) r := by
      calc
        (y ^ qRank (Fq := Fq) r) ^ (p ^ m₀) = y ^ (qRank (Fq := Fq) r * p ^ m₀) := by
          rw [pow_mul]
        _ = y ^ (p ^ m₀ * qRank (Fq := Fq) r) := by rw [Nat.mul_comm]
        _ = (y ^ (p ^ m₀)) ^ qRank (Fq := Fq) r := by rw [pow_mul]
    have hyroot : y ^ qRank (Fq := Fq) r = y := by
      apply (iterateFrobeniusEquiv K p m₀).injective
      rw [hF (y ^ qRank (Fq := Fq) r), hF y, hcomp, hy, hx]
    have hyS : y ∈ S' := Finset.mem_union_right _ (hrootMem r hr y hyroot)
    have hyE := hEpow y hyS m₀ le_rfl
    rwa [hy] at hyE

end CarlitzAxSchanuel

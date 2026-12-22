module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.TruncIntegral
public import CarlitzAxSchanuel.MixedRank.Arithmetic.TruncationIntegrality
public import CarlitzAxSchanuel.MixedRank.Arithmetic.Specialization

@[expose] public section

set_option warningAsError false

/-!
# Truncated integrality for controlled matrices over `blockOp`

Applies the generic controlled-truncation lemma to the block operator `blockOp`, using
that its coefficients below `τ`-degree `f*N` agree with `blockOpTrunc` and are integral
away from degree-`N` primes.
-/

namespace CarlitzAxSchanuel

open Polynomial
open CarlitzAxSchanuel.Arithmetic

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- Any series matrix `X` coefficient-controlled by `blockOp B C p` is
`TruncIntegral f` (where `|𝔽_q| = p^f`) in characteristic `p`. -/
theorem truncIntegral_of_controlled_blockOp
    (B : Blocks) (C : Type*) [Field C] [Algebra (RatFunc Fq) C]
    (p f : ℕ) [Fact p.Prime] [CharP C p] (hp : p = ringChar Fq)
    (hf : Fintype.card Fq = p ^ f)
    {a b : ℕ} (X : Matrix (Fin a) (Fin b) (SkewSeries C p))
    (hX : CoeffControlled (Fq := Fq) (blockOp (Fq := Fq) B C p) X) :
    TruncIntegral (Fq := Fq) f X := by
  classical
  have hFa : ∀ i j t, IsAlgebraic (RatFunc Fq) ((blockOp (Fq := Fq) B C p i j).coeff t) :=
    fun i j t => isAlgebraic_coeff_blockOp (Fq := Fq) B C p i j t
  have hFint : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ π : Fq[X], π.Monic → Irreducible π → π.natDegree = N →
      ∀ i j t, t < f * N → IntegralAway (Fq := Fq) π ((blockOp (Fq := Fq) B C p i j).coeff t) := by
    refine ⟨0, fun N _ π hm hi hd i j t ht => ?_⟩
    have hltpow : p ^ t < Fintype.card Fq ^ N := by
      have hqN : Fintype.card Fq ^ N = p ^ (f * N) := by
        rw [hf, ← pow_mul]
      rw [hqN]
      exact Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt ht
    rw [← blockOpTrunc_coeff_of_lt (Fq := Fq) B C p N i j t hltpow]
    exact integralAway_coeff_blockOpTrunc (Fq := Fq) B C p f N hf hm hi hd i j t ht
  exact truncIntegral_of_controlled_matrix (Fq := Fq) (K := C) (p := p) hp f hf
    (blockOp (Fq := Fq) B C p) hFa hFint X hX

end CarlitzAxSchanuel

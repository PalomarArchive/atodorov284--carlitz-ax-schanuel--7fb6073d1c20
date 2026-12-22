module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.Truncation
public import CarlitzAxSchanuel.MixedRank.Arithmetic.TailIntegrality

@[expose] public section

set_option warningAsError false

/-!
# Integrality of truncated block operator coefficients
-/

namespace CarlitzAxSchanuel

open Polynomial
open CarlitzAxSchanuel.Arithmetic

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- Coefficients of `blockOpTrunc` below `τ`-degree `f*N` (where
`|𝔽_q| = p^f`) are integral away from every degree-`N` prime `π`. -/
theorem integralAway_coeff_blockOpTrunc (B : Blocks) (C : Type*) [Field C]
    [Algebra (RatFunc Fq) C] (p f N : ℕ) [Fact p.Prime]
    (hf : Fintype.card Fq = p ^ f)
    {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π) (hd : π.natDegree = N)
    (row : Fin B.totalOutputs) (col : Fin B.totalInputs) (t : ℕ) (ht : t < f * N) :
    IntegralAway (Fq := Fq) π
      (((blockOpTrunc (Fq := Fq) B C p N) row col).coeff t) := by
  classical
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hfpos : 0 < f := by
    have hq2 : 1 < Fintype.card Fq := Fintype.one_lt_card
    rcases Nat.eq_zero_or_pos f with h0 | hpos
    · exfalso
      rw [h0, pow_zero] at hf
      exact hq2.ne' (by simpa using hf)
    · exact hpos
  let o := (B.outputEquiv).symm row
  let r := B.rank o.1
  let j := o.2.1
  have hr : 0 < r := B.rank_pos o.1
  have hq2 : 1 < qRank (Fq := Fq) r := by
    have hcard : 1 < Fintype.card Fq := Fintype.one_lt_card
    calc 1 < Fintype.card Fq := hcard
      _ = Fintype.card Fq ^ 1 := (pow_one _).symm
      _ ≤ Fintype.card Fq ^ r := Nat.pow_le_pow_right (by omega) hr
      _ = qRank (Fq := Fq) r := rfl
  have hltpow : p ^ t < Fintype.card Fq ^ N := by
    have hqN : Fintype.card Fq ^ N = p ^ (f * N) := by
      rw [hf, ← pow_mul]
    rw [hqN]
    exact Nat.pow_lt_pow_right hp1 ht
  by_cases hcol : col = outputColumn B row
  · have hcoeff : ((blockOpTrunc (Fq := Fq) B C p N) row col).coeff t =
        algebraMap (RatFunc Fq) C (expRankCoeff (Fq := Fq) r j (p ^ t)) := by
      unfold blockOpTrunc expRankOpTrunc
      simp only [Matrix.of_apply]
      rw [if_pos hcol]
      change (if p ^ t < Fintype.card Fq ^ N then
        (expRankOp (Fq := Fq) C p r j).coeff t else 0) =
        algebraMap (RatFunc Fq) C (expRankCoeff (Fq := Fq) r j (p ^ t))
      rw [if_pos hltpow]
      rfl
    rw [hcoeff]
    by_cases h : ∃ a : ℕ, p ^ t = qRank (Fq := Fq) r ^ a
    · unfold expRankCoeff
      rw [dif_pos h]
      let a := Nat.find h
      have ha : p ^ t = qRank (Fq := Fq) r ^ a := Nat.find_spec h
      have hqr : qRank (Fq := Fq) r = p ^ (f * r) := by
        calc qRank (Fq := Fq) r = (Fintype.card Fq) ^ r := rfl
          _ = (p ^ f) ^ r := by rw [hf]
          _ = p ^ (f * r) := (pow_mul p f r).symm
      have hqrpow : qRank (Fq := Fq) r ^ a = p ^ (f * r * a) := by
        rw [hqr]
        exact (pow_mul p (f * r) a).symm
      rw [hqrpow] at ha
      have ht_eq : t = f * r * a := Nat.pow_right_injective hp1 ha
      have hra : r * a < N := by
        have h1 : f * (r * a) < f * N := by
          calc f * (r * a) = f * r * a := by ring
            _ = t := ht_eq.symm
            _ < f * N := ht
        exact Nat.lt_of_mul_lt_mul_left h1
      exact integralAway_hasseDerivRat_DrankRat_inv_of_mul_lt r a N j hr hra hm hi hd
    · unfold expRankCoeff
      rw [dif_neg h, map_zero]
      exact integralAway_zero (Fq := Fq) (K := C) hi
  · have hzero : ((blockOpTrunc (Fq := Fq) B C p N) row col).coeff t = 0 := by
      unfold blockOpTrunc
      simp only [Matrix.of_apply]
      rw [if_neg hcol]
      simp [SkewSeries.coeff_zero]
    rw [hzero]
    exact integralAway_zero (Fq := Fq) (K := C) hi

end CarlitzAxSchanuel

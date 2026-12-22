module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.Truncation
public import CarlitzAxSchanuel.MixedRank.Arithmetic.TailIntegralityBlock

@[expose] public section

set_option warningAsError false

/-!
# Active-row tail integrality for `blockOp`

Restriction of the single-row and block-summed tail integrality theorems to
a `Finset` of output rows whose block ranks divide `N`, so that the remaining rows may belong
to inactive ranks.
-/

namespace CarlitzAxSchanuel

open Polynomial CarlitzAxSchanuel.Arithmetic

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- **Finset coefficient identity.** Exact coefficient at `f*N + v` of a sum of
block row tails indexed by a `Finset` of output rows, requiring divisibility only for the
ranks of the rows in the set. -/
theorem coeff_blockOp_tail_eq_finset (B : Blocks) (C : Type*) [Field C]
    [Algebra (RatFunc Fq) C]
    (p f N v : ℕ) [Fact p.Prime] [CharP C p] (hf : Fintype.card Fq = p ^ f)
    (S : Finset (Fin B.totalOutputs))
    (hdvd : ∀ row ∈ S, B.rank ((B.outputEquiv).symm row).1 ∣ N)
    (y : Fin B.totalOutputs → SkewSeries C p)
    (z : Fin B.totalInputs → SkewSeries C p) :
    (∑ row ∈ S,
        y row * (blockOp (Fq := Fq) B C p - blockOpTrunc (Fq := Fq) B C p N)
          row (outputColumn B row) * z (outputColumn B row)).coeff (f * N + v) =
      ∑ row ∈ S,
        let o := (B.outputEquiv).symm row
        let r := B.rank o.1
        ∑ i ∈ Finset.range (v + 1), ∑ a ∈ Finset.range (v + 1),
          ∑ jj ∈ Finset.range (v + 1),
          if i + f * r * a + jj = v then
            (y row).coeff i *
              (algebraMap (RatFunc Fq) C
                (hasseDerivRat (Fq := Fq) o.2.1
                  (DrankRat (Fq := Fq) r (N / r + a))⁻¹)) ^ (p ^ i) *
              (z (outputColumn B row)).coeff jj ^ (p ^ (i + f * N + f * r * a))
          else 0 := by
  classical
  have hentry : ∀ row : Fin B.totalOutputs,
      (blockOp (Fq := Fq) B C p - blockOpTrunc (Fq := Fq) B C p N)
          row (outputColumn B row) =
        expRankOp (Fq := Fq) C p (B.rank ((B.outputEquiv).symm row).1)
            ((B.outputEquiv).symm row).2.1 -
          expRankOpTrunc (Fq := Fq) C p N (B.rank ((B.outputEquiv).symm row).1)
            ((B.outputEquiv).symm row).2.1 := by
    intro row
    simp [blockOp, blockOpTrunc, outputColumn, Matrix.sub_apply]
  have hsum_eq :
      (∑ row ∈ S,
        y row * (blockOp (Fq := Fq) B C p - blockOpTrunc (Fq := Fq) B C p N)
          row (outputColumn B row) * z (outputColumn B row)) =
      ∑ row ∈ S,
        y row * (expRankOp (Fq := Fq) C p (B.rank ((B.outputEquiv).symm row).1)
            ((B.outputEquiv).symm row).2.1 -
          expRankOpTrunc (Fq := Fq) C p N (B.rank ((B.outputEquiv).symm row).1)
            ((B.outputEquiv).symm row).2.1) * z (outputColumn B row) := by
    refine Finset.sum_congr rfl fun row _ => ?_
    rw [hentry row]
  have hcoeff_sum :
      (∑ row ∈ S,
        y row * (expRankOp (Fq := Fq) C p (B.rank ((B.outputEquiv).symm row).1)
            ((B.outputEquiv).symm row).2.1 -
          expRankOpTrunc (Fq := Fq) C p N (B.rank ((B.outputEquiv).symm row).1)
            ((B.outputEquiv).symm row).2.1) * z (outputColumn B row)).coeff (f * N + v) =
      ∑ row ∈ S,
        (y row * (expRankOp (Fq := Fq) C p (B.rank ((B.outputEquiv).symm row).1)
            ((B.outputEquiv).symm row).2.1 -
          expRankOpTrunc (Fq := Fq) C p N (B.rank ((B.outputEquiv).symm row).1)
            ((B.outputEquiv).symm row).2.1) * z (outputColumn B row)).coeff (f * N + v) := by
    let cH : SkewSeries C p →+ C :=
      ⟨⟨fun a => a.coeff (f * N + v), rfl⟩, fun a b => rfl⟩
    exact map_sum cH _ S
  rw [hsum_eq, hcoeff_sum]
  refine Finset.sum_congr rfl fun row hrow => ?_
  have hr : 0 < B.rank ((B.outputEquiv).symm row).1 :=
    B.rank_pos ((B.outputEquiv).symm row).1
  have hd : B.rank ((B.outputEquiv).symm row).1 ∣ N := hdvd row hrow
  exact row_triple_coeff (Fq := Fq) C p f N v _ _ hf hr hd
    (y row) (z (outputColumn B row))

theorem coeff_singleRow_tail_sub_pole_integralAway_active
    (B : Blocks) (C : Type*) [Field C] [Algebra (RatFunc Fq) C]
    [Algebra Fq[X] C] [IsScalarTower Fq[X] (RatFunc Fq) C]
    (p f : ℕ) [Fact p.Prime] [CharP C p] (hf : Fintype.card Fq = p ^ f)
    (row : Fin B.totalOutputs) (v : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ π : Fq[X], π.Monic → Irreducible π → π.natDegree = N →
      B.rank ((B.outputEquiv).symm row).1 ∣ N →
      ∀ y z : SkewSeries C p,
        (∀ t ≤ v, IntegralAway (Fq := Fq) π (y.coeff t) ∧
          IntegralAway (Fq := Fq) π (z.coeff t)) →
        IntegralAway (Fq := Fq) π
          ((y * (blockOp (Fq := Fq) B C p -
              blockOpTrunc (Fq := Fq) B C p N) row (outputColumn B row) * z).coeff
              (f * N + v) -
            poleSumRow (Fq := Fq) B C p f N row v y z) := by
  classical
  refine ⟨v + 1, fun N hN π hm hi hd hdvd_row y z hyz => ?_⟩
  have hfpos : 0 < f := by
    rcases Nat.eq_zero_or_pos f with h0 | hpos
    · exfalso
      rw [h0, pow_zero] at hf
      exact (Fintype.one_lt_card (α := Fq)).ne' (by simpa using hf)
    · exact hpos
  have hNpos : 0 < N := by omega
  have hvN : v < N := by omega
  let o := (B.outputEquiv).symm row
  let r := B.rank o.1
  let d0 := o.2.1
  have hr : 0 < r := B.rank_pos o.1
  have hdvd_r : r ∣ N := by
    have h := hdvd_row
    change B.rank ((B.outputEquiv).symm row).1 ∣ N at h
    simpa [r, o] using h
  obtain ⟨I, hI⟩ := exists_integralAwaySubring (Fq := Fq) (K := C) π hi
  -- Rewrite the single-row coefficient.
  let yvec : Fin B.totalOutputs → SkewSeries C p := fun row' =>
    if row' = row then y else 0
  let zvec : Fin B.totalInputs → SkewSeries C p := fun _ => z
  have hcoeff := coeff_blockOp_tail_eq_finset (Fq := Fq) B C p f N v hf {row}
    (fun row' hrow' => by
      rw [Finset.mem_singleton] at hrow'
      subst hrow'
      exact hdvd_r) yvec zvec
  have hsingle_eq : (y * (blockOp (Fq := Fq) B C p -
        blockOpTrunc (Fq := Fq) B C p N) row (outputColumn B row) * z).coeff (f * N + v) =
      ∑ i ∈ Finset.range (v + 1), ∑ a ∈ Finset.range (v + 1),
        ∑ jj ∈ Finset.range (v + 1),
          if i + f * r * a + jj = v then
            y.coeff i *
              (algebraMap (RatFunc Fq) C
                (hasseDerivRat (Fq := Fq) d0
                  (DrankRat (Fq := Fq) r (N / r + a))⁻¹)) ^ (p ^ i) *
              (z.coeff jj) ^ (p ^ (i + f * N + f * r * a))
          else 0 := by
    have hL := hcoeff
    rw [Finset.sum_singleton, Finset.sum_singleton] at hL
    have h1 : yvec row = y := by simp [yvec]
    have h2 : zvec (outputColumn B row) = z := rfl
    simpa [o, r, d0, h1, h2] using hL
  -- Termwise integrality via (integral-away form).
  have hterm : ∀ i a jj : ℕ, i ∈ Finset.range (v + 1) → a ∈ Finset.range (v + 1) →
      jj ∈ Finset.range (v + 1) →
      i + f * r * a + jj = v →
      IntegralAway (Fq := Fq) π
        ((y.coeff i *
            (algebraMap (RatFunc Fq) C
              (hasseDerivRat (Fq := Fq) d0
                (DrankRat (Fq := Fq) r (N / r + a))⁻¹)) ^ (p ^ i) *
              (z.coeff jj) ^ (p ^ (i + f * N + f * r * a))) -
          (y.coeff i *
            (∑ b ∈ Finset.range (d0 + 1),
              if qRank (Fq := Fq) r ^ a * b ≤ d0 then
                algebraMap (RatFunc Fq) C
                    (hasseDerivRat (Fq := Fq) (d0 - qRank (Fq := Fq) r ^ a * b)
                      (DrankRat (Fq := Fq) r a)⁻¹) *
                  (algebraMap (RatFunc Fq) C
                    (hasseDerivRat (Fq := Fq) b
                      (DrankRat (Fq := Fq) r (N / r))⁻¹)) ^
                    (qRank (Fq := Fq) r ^ a)
              else 0) ^ (p ^ i) *
            (z.coeff jj) ^ (p ^ (i + f * N + f * r * a)))) := by
    intro i a jj hi_mem ha_mem hj_mem hc
    have hi_le : i ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem)
    have ha_le : a ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha_mem)
    have hj_le : jj ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
    have hfra_le : f * r * a ≤ v := by omega
    have hra_lt : r * a < N := by
      have h1 : r * a ≤ f * r * a := by
        calc r * a = 1 * (r * a) := (one_mul _).symm
          _ ≤ f * (r * a) := Nat.mul_le_mul_right _ hfpos
          _ = f * r * a := by ring
      omega
    have ha_lt : a < N / r := by
      have h1 : r * a < r * (N / r) := by
        rwa [Nat.mul_div_cancel' hdvd_r]
      exact Nat.lt_of_mul_lt_mul_left h1
    have hvlt : f * r * a < f * N := by
      have h1 : f * r * a ≤ v := hfra_le
      have h2 : N ≤ f * N := by
        calc N = 1 * N := (one_mul N).symm
          _ ≤ f * N := Nat.mul_le_mul_right N hfpos
      omega
    let tailD : C := algebraMap (RatFunc Fq) C
      (hasseDerivRat (Fq := Fq) d0 (DrankRat (Fq := Fq) r (N / r + a))⁻¹)
    let bracket : C := ∑ b ∈ Finset.range (d0 + 1),
      if qRank (Fq := Fq) r ^ a * b ≤ d0 then
        algebraMap (RatFunc Fq) C
            (hasseDerivRat (Fq := Fq) (d0 - qRank (Fq := Fq) r ^ a * b)
              (DrankRat (Fq := Fq) r a)⁻¹) *
          (algebraMap (RatFunc Fq) C
            (hasseDerivRat (Fq := Fq) b
              (DrankRat (Fq := Fq) r (N / r))⁻¹)) ^
            (qRank (Fq := Fq) r ^ a)
      else 0
    have hS2g := coeff_expRankOp_sub_trunc_sub_VrankOp_integralAway (Fq := Fq) (K := C)
      p f N r d0 (f * r * a) hf hr hNpos hdvd_r hm hi hd hvlt
    have hleft := expRankOp_sub_trunc_coeff_eq (Fq := Fq) (K := C)
      p f N r d0 (f * r * a) a hf hr hNpos hdvd_r rfl ha_lt
    have hright := VrankOp_sum_coeff_eq (Fq := Fq) (K := C)
      p f N r d0 (f * r * a) a hf hr rfl
    have hcore : IntegralAway (Fq := Fq) π (tailD - bracket) := by
      have hS := hS2g
      rw [hleft, hright] at hS
      exact hS
    have hcoreI : tailD - bracket ∈ I := (hI _).mpr hcore
    have hyi : y.coeff i ∈ I := (hI _).mpr (hyz i hi_le).1
    have hzj : z.coeff jj ∈ I := (hI _).mpr (hyz jj hj_le).2
    have hpowdiff : tailD ^ (p ^ i) - bracket ^ (p ^ i) ∈ I := by
      have hEq : tailD ^ (p ^ i) - bracket ^ (p ^ i) = (tailD - bracket) ^ (p ^ i) := by
        have h := map_sub (iterateFrobenius C p i) tailD bracket
        simpa [iterateFrobenius_def] using h.symm
      rw [hEq]
      exact I.pow_mem hcoreI _
    have hzpow : (z.coeff jj) ^ (p ^ (i + f * N + f * r * a)) ∈ I :=
      I.pow_mem hzj _
    have hprod := I.mul_mem (I.mul_mem hyi hpowdiff) hzpow
    change IntegralAway (Fq := Fq) π
      ((y.coeff i * tailD ^ (p ^ i) * (z.coeff jj) ^ (p ^ (i + f * N + f * r * a))) -
        (y.coeff i * bracket ^ (p ^ i) * (z.coeff jj) ^ (p ^ (i + f * N + f * r * a))))
    have hgoal_eq :
        (y.coeff i * tailD ^ (p ^ i) * (z.coeff jj) ^ (p ^ (i + f * N + f * r * a))) -
          (y.coeff i * bracket ^ (p ^ i) * (z.coeff jj) ^ (p ^ (i + f * N + f * r * a))) =
        y.coeff i * (tailD ^ (p ^ i) - bracket ^ (p ^ i)) *
          (z.coeff jj) ^ (p ^ (i + f * N + f * r * a)) := by ring
    rw [hgoal_eq]
    exact (hI _).mp hprod
  -- Sum of termwise differences.
  have hsum : (∑ i ∈ Finset.range (v + 1), ∑ a ∈ Finset.range (v + 1),
      ∑ jj ∈ Finset.range (v + 1),
        if i + f * r * a + jj = v then
          ((y.coeff i *
              (algebraMap (RatFunc Fq) C
                (hasseDerivRat (Fq := Fq) d0
                  (DrankRat (Fq := Fq) r (N / r + a))⁻¹)) ^ (p ^ i) *
              (z.coeff jj) ^ (p ^ (i + f * N + f * r * a))) -
            (y.coeff i *
              (∑ b ∈ Finset.range (d0 + 1),
                if qRank (Fq := Fq) r ^ a * b ≤ d0 then
                  algebraMap (RatFunc Fq) C
                      (hasseDerivRat (Fq := Fq) (d0 - qRank (Fq := Fq) r ^ a * b)
                        (DrankRat (Fq := Fq) r a)⁻¹) *
                    (algebraMap (RatFunc Fq) C
                      (hasseDerivRat (Fq := Fq) b
                        (DrankRat (Fq := Fq) r (N / r))⁻¹)) ^
                      (qRank (Fq := Fq) r ^ a)
                else 0) ^ (p ^ i) *
              (z.coeff jj) ^ (p ^ (i + f * N + f * r * a))))
        else 0) ∈ I := by
    refine Subring.sum_mem I fun i hi_mem => ?_
    refine Subring.sum_mem I fun a ha_mem => ?_
    refine Subring.sum_mem I fun jj hj_mem => ?_
    by_cases hc : i + f * r * a + jj = v
    · rw [if_pos hc]
      exact (hI _).mpr (hterm i a jj hi_mem ha_mem hj_mem hc)
    · rw [if_neg hc]
      exact I.zero_mem
  rw [hsingle_eq]
  have hdiff_eq : (∑ i ∈ Finset.range (v + 1), ∑ a ∈ Finset.range (v + 1),
      ∑ jj ∈ Finset.range (v + 1),
        if i + f * r * a + jj = v then
          y.coeff i *
            (algebraMap (RatFunc Fq) C
              (hasseDerivRat (Fq := Fq) d0
                (DrankRat (Fq := Fq) r (N / r + a))⁻¹)) ^ (p ^ i) *
            (z.coeff jj) ^ (p ^ (i + f * N + f * r * a))
        else 0) -
      poleSumRow (Fq := Fq) B C p f N row v y z =
      ∑ i ∈ Finset.range (v + 1), ∑ a ∈ Finset.range (v + 1),
        ∑ jj ∈ Finset.range (v + 1),
          if i + f * r * a + jj = v then
            ((y.coeff i *
                (algebraMap (RatFunc Fq) C
                  (hasseDerivRat (Fq := Fq) d0
                    (DrankRat (Fq := Fq) r (N / r + a))⁻¹)) ^ (p ^ i) *
                (z.coeff jj) ^ (p ^ (i + f * N + f * r * a))) -
              (y.coeff i *
                (∑ b ∈ Finset.range (d0 + 1),
                  if qRank (Fq := Fq) r ^ a * b ≤ d0 then
                    algebraMap (RatFunc Fq) C
                        (hasseDerivRat (Fq := Fq)
                          (d0 - qRank (Fq := Fq) r ^ a * b)
                          (DrankRat (Fq := Fq) r a)⁻¹) *
                      (algebraMap (RatFunc Fq) C
                        (hasseDerivRat (Fq := Fq) b
                          (DrankRat (Fq := Fq) r (N / r))⁻¹)) ^
                        (qRank (Fq := Fq) r ^ a)
                  else 0) ^ (p ^ i) *
                (z.coeff jj) ^ (p ^ (i + f * N + f * r * a))))
          else 0 := by
    dsimp only [poleSumRow, o, r, d0]
    -- rewrite the double sum difference using sum_sub_distrib
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun jj _ => ?_
    by_cases hc : i + f * r * a + jj = v
    · rw [if_pos hc, if_pos hc, if_pos hc]
    · rw [if_neg hc, if_neg hc, if_neg hc, sub_zero]
  rw [hdiff_eq]
  exact (hI _).mp hsum

/-- **Block sums over active rows.** Tail expansion integrality summed over a
`Finset` `S` of output rows whose block ranks divide `N`: the coefficient at `τ^(f*N + v)`
of the sum over `row ∈ S` of `y row * (blockOp − blockOpTrunc)_{row, outputColumn row} * z`
minus the sum of the corresponding `poleSumRow` terms is integral away from every degree-`N`
prime `π` for all sufficiently large `N`. -/
theorem integralAway_tail_expansion_block_active
    (B : Blocks) (C : Type*) [Field C] [Algebra (RatFunc Fq) C]
    [Algebra Fq[X] C] [IsScalarTower Fq[X] (RatFunc Fq) C]
    (p f : ℕ) [Fact p.Prime] [CharP C p] (hf : Fintype.card Fq = p ^ f)
    (S : Finset (Fin B.totalOutputs))
    (y : Fin B.totalOutputs → SkewSeries C p)
    (z : Fin B.totalInputs → SkewSeries C p) (v : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ π : Fq[X], π.Monic → Irreducible π → π.natDegree = N →
      (∀ row ∈ S, B.rank ((B.outputEquiv).symm row).1 ∣ N) →
      (∀ row ∈ S, ∀ t, t ≤ v → IntegralAway (Fq := Fq) π ((y row).coeff t)) →
      (∀ col t, t ≤ v → IntegralAway (Fq := Fq) π ((z col).coeff t)) →
      IntegralAway (Fq := Fq) π
        ((∑ row ∈ S,
            y row * (blockOp (Fq := Fq) B C p -
              blockOpTrunc (Fq := Fq) B C p N) row (outputColumn B row) *
                z (outputColumn B row)).coeff (f * N + v) -
          ∑ row ∈ S,
            poleSumRow (Fq := Fq) B C p f N row v (y row)
              (z (outputColumn B row))) := by
  classical
  choose N0r hN0r using fun row : Fin B.totalOutputs =>
    coeff_singleRow_tail_sub_pole_integralAway_active (Fq := Fq) B C p f hf row v
  let N0 := S.sup N0r
  refine ⟨N0, fun N hN π hm hi hd hdvd hy hz => ?_⟩
  obtain ⟨I, hI⟩ := exists_integralAwaySubring (Fq := Fq) (K := C) π hi
  have hrow : ∀ row ∈ S,
      IntegralAway (Fq := Fq) π
        (((y row * (blockOp (Fq := Fq) B C p -
            blockOpTrunc (Fq := Fq) B C p N) row (outputColumn B row) *
              z (outputColumn B row)).coeff (f * N + v)) -
          poleSumRow (Fq := Fq) B C p f N row v (y row)
            (z (outputColumn B row))) := by
    intro row hrowS
    have hNle : N0r row ≤ N := le_trans (Finset.le_sup (f := N0r) hrowS) hN
    exact hN0r row N hNle π hm hi hd (hdvd row hrowS) (y row) (z (outputColumn B row))
      (fun t ht => ⟨hy row hrowS t ht, hz (outputColumn B row) t ht⟩)
  have hsumI : (∑ row ∈ S,
      (((y row * (blockOp (Fq := Fq) B C p -
          blockOpTrunc (Fq := Fq) B C p N) row (outputColumn B row) *
            z (outputColumn B row)).coeff (f * N + v)) -
        poleSumRow (Fq := Fq) B C p f N row v (y row)
          (z (outputColumn B row)))) ∈ I :=
    Subring.sum_mem I fun row hrowS => (hI _).mpr (hrow row hrowS)
  let cH : SkewSeries C p →+ C :=
    ⟨⟨fun a => a.coeff (f * N + v), rfl⟩, fun a b => rfl⟩
  have hsum_coeff : (∑ row ∈ S,
      y row * (blockOp (Fq := Fq) B C p -
        blockOpTrunc (Fq := Fq) B C p N) row (outputColumn B row) *
          z (outputColumn B row)).coeff (f * N + v) =
      ∑ row ∈ S,
        (y row * (blockOp (Fq := Fq) B C p -
          blockOpTrunc (Fq := Fq) B C p N) row (outputColumn B row) *
            z (outputColumn B row)).coeff (f * N + v) := by
    exact map_sum cH (fun row : Fin B.totalOutputs =>
      y row * (blockOp (Fq := Fq) B C p -
        blockOpTrunc (Fq := Fq) B C p N) row (outputColumn B row) *
          z (outputColumn B row)) S
  rw [hsum_coeff, ← Finset.sum_sub_distrib]
  exact (hI _).mp hsumI



/-- The output rows active at degree `N`: those whose block rank divides `N`. -/
noncomputable def activeRows (B : Blocks) (N : ℕ) : Finset (Fin B.totalOutputs) :=
  Finset.univ.filter (fun row => B.rank ((B.outputEquiv).symm row).1 ∣ N)

lemma mem_activeRows_iff (B : Blocks) (N : ℕ) (row : Fin B.totalOutputs) :
    row ∈ activeRows B N ↔ B.rank ((B.outputEquiv).symm row).1 ∣ N := by
  simp [activeRows]

/-- **Uniform active-row form.** Tail expansion integrality summed over the rows
active at degree `N`, with a single threshold `N₀` uniform in `N`. -/
theorem integralAway_tail_expansion_block_activeRows
    (B : Blocks) (C : Type*) [Field C] [Algebra (RatFunc Fq) C]
    [Algebra Fq[X] C] [IsScalarTower Fq[X] (RatFunc Fq) C]
    (p f : ℕ) [Fact p.Prime] [CharP C p] (hf : Fintype.card Fq = p ^ f)
    (y : Fin B.totalOutputs → SkewSeries C p)
    (z : Fin B.totalInputs → SkewSeries C p) (v : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ π : Fq[X], π.Monic → Irreducible π → π.natDegree = N →
      (∀ row t, t ≤ v → IntegralAway (Fq := Fq) π ((y row).coeff t)) →
      (∀ col t, t ≤ v → IntegralAway (Fq := Fq) π ((z col).coeff t)) →
      IntegralAway (Fq := Fq) π
        ((∑ row ∈ activeRows B N,
            y row * (blockOp (Fq := Fq) B C p -
              blockOpTrunc (Fq := Fq) B C p N) row (outputColumn B row) *
                z (outputColumn B row)).coeff (f * N + v) -
          ∑ row ∈ activeRows B N,
            poleSumRow (Fq := Fq) B C p f N row v (y row)
              (z (outputColumn B row))) := by
  classical
  choose N0r hN0r using fun row : Fin B.totalOutputs =>
    coeff_singleRow_tail_sub_pole_integralAway_active (Fq := Fq) B C p f hf row v
  let N0 := (Finset.univ : Finset (Fin B.totalOutputs)).sup N0r
  refine ⟨N0, fun N hN π hm hi hd hy hz => ?_⟩
  obtain ⟨I, hI⟩ := exists_integralAwaySubring (Fq := Fq) (K := C) π hi
  have hrow : ∀ row ∈ activeRows B N,
      IntegralAway (Fq := Fq) π
        (((y row * (blockOp (Fq := Fq) B C p -
            blockOpTrunc (Fq := Fq) B C p N) row (outputColumn B row) *
              z (outputColumn B row)).coeff (f * N + v)) -
          poleSumRow (Fq := Fq) B C p f N row v (y row)
            (z (outputColumn B row))) := by
    intro row hrowS
    have hdvdrow : B.rank ((B.outputEquiv).symm row).1 ∣ N :=
      (mem_activeRows_iff B N row).mp hrowS
    have hNle : N0r row ≤ N := le_trans (Finset.le_sup (f := N0r)
      (Finset.mem_univ row)) hN
    exact hN0r row N hNle π hm hi hd hdvdrow (y row) (z (outputColumn B row))
      (fun t ht => ⟨hy row t ht, hz (outputColumn B row) t ht⟩)
  have hsumI : (∑ row ∈ activeRows B N,
      (((y row * (blockOp (Fq := Fq) B C p -
          blockOpTrunc (Fq := Fq) B C p N) row (outputColumn B row) *
            z (outputColumn B row)).coeff (f * N + v)) -
        poleSumRow (Fq := Fq) B C p f N row v (y row)
          (z (outputColumn B row)))) ∈ I :=
    Subring.sum_mem I fun row hrowS => (hI _).mpr (hrow row hrowS)
  let cH : SkewSeries C p →+ C :=
    ⟨⟨fun a => a.coeff (f * N + v), rfl⟩, fun a b => rfl⟩
  have hsum_coeff : (∑ row ∈ activeRows B N,
      y row * (blockOp (Fq := Fq) B C p -
        blockOpTrunc (Fq := Fq) B C p N) row (outputColumn B row) *
          z (outputColumn B row)).coeff (f * N + v) =
      ∑ row ∈ activeRows B N,
        (y row * (blockOp (Fq := Fq) B C p -
          blockOpTrunc (Fq := Fq) B C p N) row (outputColumn B row) *
            z (outputColumn B row)).coeff (f * N + v) := by
    exact map_sum cH (fun row : Fin B.totalOutputs =>
      y row * (blockOp (Fq := Fq) B C p -
        blockOpTrunc (Fq := Fq) B C p N) row (outputColumn B row) *
          z (outputColumn B row)) (activeRows B N)
  rw [hsum_coeff, ← Finset.sum_sub_distrib]
  exact (hI _).mp hsumI

end CarlitzAxSchanuel

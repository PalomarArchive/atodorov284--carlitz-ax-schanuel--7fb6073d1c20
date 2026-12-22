module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.PairSumIntegrality
public import CarlitzAxSchanuel.MixedRank.Arithmetic.SeparationDefs
public import CarlitzAxSchanuel.MixedRank.Arithmetic.ActiveTailIntegrality

@[expose] public section

set_option warningAsError false

set_option maxHeartbeats 2000000

/-!
# Separation data extracted from the block tail expansion

We package the pole-expanded block tail sum from as the normalized integrality
hypothesis of `separation_multi_normalized`: the rank set is the set of block
ranks, the row family `sepA` collects the `y`-coefficients and Hasse derivatives, and
`sepC` collects the `R`-matrix coefficients.
-/

namespace CarlitzAxSchanuel

open Polynomial CarlitzAxSchanuel.Arithmetic

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- The block index having a given rank (defaults to block `0` outside the rank set). -/
noncomputable def blockOfRank (B : Blocks) (r : ℕ) : Fin B.num :=
  if h : ∃ i, B.rank i = r then Classical.choose h else ⟨0, B.num_pos⟩

lemma blockOfRank_spec (B : Blocks) {r : ℕ} (hr : ∃ i : Fin B.num, B.rank i = r) :
    B.rank (blockOfRank B r) = r := by
  have h : ∃ i, B.rank i = r := hr
  dsimp [blockOfRank]
  rw [dif_pos h]
  exact Classical.choose_spec h

lemma blockOfRank_rank (B : Blocks) (i : Fin B.num) :
    blockOfRank B (B.rank i) = i := by
  apply B.rank_injective
  exact blockOfRank_spec B ⟨i, rfl⟩

/-- The set of block ranks of `B`. -/
noncomputable def sepRanks (B : Blocks) : Finset ℕ :=
  Finset.univ.image B.rank

lemma sepRanks_pos (B : Blocks) : ∀ r ∈ sepRanks B, 0 < r := by
  intro r hr
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
  exact B.rank_pos i

lemma mem_sepRanks_iff (B : Blocks) (r : ℕ) :
    r ∈ sepRanks B ↔ ∃ i : Fin B.num, B.rank i = r := by
  simp [sepRanks]

/-- Row-family width used in the separation data (all output rows indexed uniformly). -/
abbrev sepWidth (B : Blocks) (r : ℕ) : ℕ := B.totalOutputs

/-- Derivative-order bound for rank `r`. -/
noncomputable def sepBmax (B : Blocks) (r : ℕ) : ℕ := B.order (blockOfRank B r)

/-- Index set of τ-degrees up to `v`. -/
def sepIdxSet (v : ℕ) : Finset ℕ := Finset.range (v + 1)

/-- `sepA` collects the `y`-coefficients and Hasse derivative factors for each rank, τ-degree,
derivative order `b`, and output row. -/
noncomputable def sepA (B : Blocks) (C : Type*) [Field C] [Algebra (RatFunc Fq) C]
    (p f : ℕ) {s : ℕ}
    (L : Matrix (Fin s) (Fin s) (SkewSeries C p))
    (Q : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p))
    (α : Fin s) (v : ℕ) :
    (r : ℕ) → ℕ → ℕ → Fin (sepWidth B r) → C :=
  fun r ℓ b row =>
    let o := (B.outputEquiv).symm row
    if B.rank o.1 = r then
      ∑ i ∈ Finset.range (v + 1), ∑ a ∈ Finset.range (v + 1),
        if i + f * r * a = ℓ then
          ((L * Q) α row).coeff i *
            (if qRank (Fq := Fq) r ^ a * b ≤ o.2.1 then
              (algebraMap (RatFunc Fq) C
                (hasseDerivRat (Fq := Fq) (o.2.1 - qRank (Fq := Fq) r ^ a * b)
                  (DrankRat (Fq := Fq) r a)⁻¹)) ^ (p ^ i)
            else 0)
        else 0
    else 0

/-- `sepC` collects the `R`-matrix coefficients: for τ-degree `ℓ`, coefficient `v - ℓ` in
column `β` at the row's input column. -/
noncomputable def sepC (B : Blocks) (C : Type*) [Field C] [Algebra (RatFunc Fq) C]
    {p : ℕ}
    (Rmat : Matrix (Fin B.totalInputs) (Fin B.totalInputs) (SkewSeries C p))
    (β : Fin B.totalInputs) (v : ℕ) :
    (r : ℕ) → ℕ → ℕ → Fin (sepWidth B r) → C :=
  fun _r ℓ _b row => (Rmat (outputColumn B row) β).coeff (v - ℓ)

lemma sepA_isAlgebraic (B : Blocks) (C : Type*) [Field C] [Algebra (RatFunc Fq) C]
    (p f : ℕ) [Fact p.Prime] [CharP C p] {s : ℕ}
    (L : Matrix (Fin s) (Fin s) (SkewSeries C p))
    (Q : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p))
    (hLa : ∀ i j t, IsAlgebraic (RatFunc Fq) ((L i j).coeff t))
    (hQa : ∀ i j t, IsAlgebraic (RatFunc Fq) ((Q i j).coeff t))
    (α : Fin s) (v : ℕ) :
    ∀ (r ℓ b : ℕ) (row : Fin (sepWidth B r)),
      IsAlgebraic (RatFunc Fq) (sepA (Fq := Fq) B C p f L Q α v r ℓ b row) := by
  classical
  intro r ℓ b row
  rw [← mem_algebraicClosure_iff]
  change sepA (Fq := Fq) B C p f L Q α v r ℓ b row ∈
    (algebraicClosure (RatFunc Fq) C).toSubfield
  have hLQ : ∀ i, IsAlgebraic (RatFunc Fq) (((L * Q) α row).coeff i) := fun i =>
    isAlgebraic_coeff_matrix_mul L Q hLa hQa α row i
  let AF := algebraicClosure (RatFunc Fq) C
  dsimp only [sepA]
  by_cases hr : B.rank ((B.outputEquiv).symm row).1 = r
  · rw [if_pos hr]
    refine sum_mem fun i _ => sum_mem fun a _ => ?_
    by_cases hcond : i + f * r * a = ℓ
    · rw [if_pos hcond]
      by_cases hb : qRank (Fq := Fq) r ^ a * b ≤
          ((B.outputEquiv).symm row).2.1
      · rw [if_pos hb]
        refine mul_mem ?_ ?_
        · exact (IntermediateField.mem_toSubfield AF _).mpr
            ((mem_algebraicClosure_iff).mpr (hLQ i))
        · exact Subfield.pow_mem AF.toSubfield
            ((IntermediateField.mem_toSubfield AF _).mpr
              ((mem_algebraicClosure_iff).mpr (isAlgebraic_algebraMap _))) _
      · rw [if_neg hb, mul_zero]
        exact Subfield.zero_mem AF.toSubfield
    · rw [if_neg hcond]
      exact Subfield.zero_mem AF.toSubfield
  · rw [if_neg hr]
    exact Subfield.zero_mem AF.toSubfield

lemma sepC_isAlgebraic (B : Blocks) (C : Type*) [Field C] [Algebra (RatFunc Fq) C]
    {p : ℕ}
    (Rmat : Matrix (Fin B.totalInputs) (Fin B.totalInputs) (SkewSeries C p))
    (hRa : ∀ i j t, IsAlgebraic (RatFunc Fq) ((Rmat i j).coeff t))
    (β : Fin B.totalInputs) (v : ℕ) :
    ∀ (r ℓ b : ℕ) (row : Fin (sepWidth B r)),
      IsAlgebraic (RatFunc Fq) (sepC (Fq := Fq) B C Rmat β v r ℓ b row) := by
  intro r ℓ b row
  exact hRa _ _ _

/-- Expanded single-row form of `poleSumRow`, with the `b`-sum pulled outside the `p^i`-th
power. -/
lemma poleSumRow_eq_expanded (B : Blocks) (C : Type*) [Field C] [Algebra (RatFunc Fq) C]
    (p f N : ℕ) [Fact p.Prime] [CharP C p] (row : Fin B.totalOutputs) (v : ℕ)
    (y z : SkewSeries C p) :
    poleSumRow (Fq := Fq) B C p f N row v y z =
      let o := (B.outputEquiv).symm row
      let r := B.rank o.1
      let d0 := o.2.1
      ∑ i ∈ Finset.range (v + 1), ∑ a ∈ Finset.range (v + 1),
        ∑ jj ∈ Finset.range (v + 1),
          if i + f * r * a + jj = v then
            ∑ b ∈ Finset.range (d0 + 1),
              if qRank (Fq := Fq) r ^ a * b ≤ d0 then
                y.coeff i *
                  (algebraMap (RatFunc Fq) C
                    (hasseDerivRat (Fq := Fq) (d0 - qRank (Fq := Fq) r ^ a * b)
                      (DrankRat (Fq := Fq) r a)⁻¹)) ^ (p ^ i) *
                  (algebraMap (RatFunc Fq) C
                    (hasseDerivRat (Fq := Fq) b
                      (DrankRat (Fq := Fq) r (N / r))⁻¹)) ^
                      (qRank (Fq := Fq) r ^ a * p ^ i) *
                  (z.coeff jj) ^ (p ^ (i + f * N + f * r * a))
              else 0
          else 0 := by
  classical
  dsimp only [poleSumRow]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun jj _ => ?_
  by_cases hc : i + f * (B.rank ((B.outputEquiv).symm row).1) * a + jj = v
  · rw [if_pos hc, if_pos hc]
    rw [sum_pow_char_pow p i]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : qRank (Fq := Fq) (B.rank ((B.outputEquiv).symm row).1) ^ a * b ≤
        ((B.outputEquiv).symm row).2.1
    · rw [if_pos hb, if_pos hb, mul_pow, ← pow_mul]
      simp only [mul_assoc]
    · rw [if_neg hb, if_neg hb]
      simp only [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), mul_zero, zero_mul]
  · rw [if_neg hc, if_neg hc]

private lemma sum_four_dep_swap {M : Type*} [AddCommMonoid M]
    {R I : Finset ℕ} (Bb : ℕ → Finset ℕ) {α : Type*} [Fintype α]
    (g : ℕ → ℕ → ℕ → α → M) :
    (∑ r ∈ R, ∑ ℓ ∈ I, ∑ b ∈ Bb r, ∑ row : α, g r ℓ b row) =
    ∑ row : α, ∑ r ∈ R, ∑ ℓ ∈ I, ∑ b ∈ Bb r, g r ℓ b row := by
  classical
  calc (∑ r ∈ R, ∑ ℓ ∈ I, ∑ b ∈ Bb r, ∑ row : α, g r ℓ b row)
      = ∑ r ∈ R, ∑ ℓ ∈ I, ∑ row : α, ∑ b ∈ Bb r, g r ℓ b row := by
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun ℓ _ => ?_
        exact Finset.sum_comm
    _ = ∑ r ∈ R, ∑ row : α, ∑ ℓ ∈ I, ∑ b ∈ Bb r, g r ℓ b row := by
        refine Finset.sum_congr rfl fun r _ => ?_
        exact Finset.sum_comm
    _ = ∑ row : α, ∑ r ∈ R, ∑ ℓ ∈ I, ∑ b ∈ Bb r, g r ℓ b row := by
        exact Finset.sum_comm

private lemma sum_four_indep_swap {M : Type*} [AddCommMonoid M]
    {α β γ δ : Type*} (s1 : Finset α) (s2 : Finset β) (s3 : Finset γ) (s4 : Finset δ)
    (f : α → β → γ → δ → M) :
    (∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ s3, ∑ d ∈ s4, f a b c d) =
    ∑ c ∈ s3, ∑ d ∈ s4, ∑ a ∈ s1, ∑ b ∈ s2, f a b c d := by
  classical
  calc (∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ s3, ∑ d ∈ s4, f a b c d)
      = ∑ a ∈ s1, ∑ b ∈ s2, ∑ d ∈ s4, ∑ c ∈ s3, f a b c d := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        exact Finset.sum_comm
    _ = ∑ a ∈ s1, ∑ d ∈ s4, ∑ b ∈ s2, ∑ c ∈ s3, f a b c d := by
        refine Finset.sum_congr rfl fun a _ => ?_
        exact Finset.sum_comm
    _ = ∑ d ∈ s4, ∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ s3, f a b c d := by
        exact Finset.sum_comm
    _ = ∑ d ∈ s4, ∑ a ∈ s1, ∑ c ∈ s3, ∑ b ∈ s2, f a b c d := by
        refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => ?_
        exact Finset.sum_comm
    _ = ∑ d ∈ s4, ∑ c ∈ s3, ∑ a ∈ s1, ∑ b ∈ s2, f a b c d := by
        refine Finset.sum_congr rfl fun d _ => ?_
        exact Finset.sum_comm
    _ = ∑ c ∈ s3, ∑ d ∈ s4, ∑ a ∈ s1, ∑ b ∈ s2, f a b c d := by
        exact Finset.sum_comm

private lemma row_sep_identity
    (C : Type*) [Field C] [Algebra (RatFunc Fq) C]
    (p f N r0 d0 M v : ℕ) [Fact p.Prime] [CharP C p]
    (hf : Fintype.card Fq = p ^ f) (hr0 : 0 < r0) (hd0M : d0 ≤ M)
    (y z : SkewSeries C p) :
    (∑ i ∈ Finset.range (v + 1), ∑ a ∈ Finset.range (v + 1),
      ∑ jj ∈ Finset.range (v + 1),
        if i + f * r0 * a + jj = v then
          ∑ b ∈ Finset.range (d0 + 1),
            if qRank (Fq := Fq) r0 ^ a * b ≤ d0 then
              y.coeff i *
                (algebraMap (RatFunc Fq) C
                  (hasseDerivRat (Fq := Fq) (d0 - qRank (Fq := Fq) r0 ^ a * b)
                    (DrankRat (Fq := Fq) r0 a)⁻¹)) ^ (p ^ i) *
                (algebraMap (RatFunc Fq) C
                  (hasseDerivRat (Fq := Fq) b
                    (DrankRat (Fq := Fq) r0 (N / r0))⁻¹)) ^
                    (qRank (Fq := Fq) r0 ^ a * p ^ i) *
                (z.coeff jj) ^ (p ^ (i + f * N + f * r0 * a))
            else 0
        else 0) =
    (∑ x ∈ Finset.range (v + 1),
      ∑ b ∈ Finset.range (M + 1),
        (algebraMap (RatFunc Fq) C (dRankHasse (Fq := Fq) r0 N b)) ^ (p ^ x) *
          ((∑ i ∈ Finset.range (v + 1), ∑ a ∈ Finset.range (v + 1),
              if i + f * r0 * a = x then
                y.coeff i *
                  (if qRank (Fq := Fq) r0 ^ a * b ≤ d0 then
                    (algebraMap (RatFunc Fq) C
                      (hasseDerivRat (Fq := Fq) (d0 - qRank (Fq := Fq) r0 ^ a * b)
                        (DrankRat (Fq := Fq) r0 a)⁻¹)) ^ (p ^ i)
                  else 0)
              else 0) *
            (z.coeff (v - x)) ^ (Fintype.card Fq ^ N * p ^ x))) := by
  classical
  have hfpos : 0 < f := by
    rcases Nat.eq_zero_or_pos f with h0 | hpos
    · exfalso
      rw [h0, pow_zero] at hf
      exact (Fintype.one_lt_card (α := Fq)).ne' (by simpa using hf)
    · exact hpos
  have hq : qRank (Fq := Fq) r0 = p ^ (f * r0) := by
    calc qRank (Fq := Fq) r0 = (Fintype.card Fq) ^ r0 := rfl
      _ = (p ^ f) ^ r0 := by rw [hf]
      _ = p ^ (f * r0) := (pow_mul p f r0).symm
  have hqN : Fintype.card Fq ^ N = p ^ (f * N) := by
    rw [hf, ← pow_mul]
  have hQpos : 0 < qRank (Fq := Fq) r0 := by
    rw [hq]
    exact pow_pos (Fact.out : p.Prime).pos _
  -- Rewrite the right-hand side as a four-fold sum and reorder.
  have hR :
      (∑ x ∈ Finset.range (v + 1),
        ∑ b ∈ Finset.range (M + 1),
          (algebraMap (RatFunc Fq) C (dRankHasse (Fq := Fq) r0 N b)) ^ (p ^ x) *
            ((∑ i ∈ Finset.range (v + 1), ∑ a ∈ Finset.range (v + 1),
                if i + f * r0 * a = x then
                  y.coeff i *
                    (if qRank (Fq := Fq) r0 ^ a * b ≤ d0 then
                      (algebraMap (RatFunc Fq) C
                        (hasseDerivRat (Fq := Fq) (d0 - qRank (Fq := Fq) r0 ^ a * b)
                          (DrankRat (Fq := Fq) r0 a)⁻¹)) ^ (p ^ i)
                    else 0)
                else 0) *
              (z.coeff (v - x)) ^ (Fintype.card Fq ^ N * p ^ x))) =
      ∑ x ∈ Finset.range (v + 1),
        ∑ b ∈ Finset.range (M + 1),
          ∑ i ∈ Finset.range (v + 1),
            ∑ a ∈ Finset.range (v + 1),
              (algebraMap (RatFunc Fq) C (dRankHasse (Fq := Fq) r0 N b)) ^ (p ^ x) *
                ((if i + f * r0 * a = x then
                    y.coeff i *
                      (if qRank (Fq := Fq) r0 ^ a * b ≤ d0 then
                        (algebraMap (RatFunc Fq) C
                          (hasseDerivRat (Fq := Fq) (d0 - qRank (Fq := Fq) r0 ^ a * b)
                            (DrankRat (Fq := Fq) r0 a)⁻¹)) ^ (p ^ i)
                      else 0)
                  else 0) *
                  (z.coeff (v - x)) ^ (Fintype.card Fq ^ N * p ^ x)) := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
  rw [hR, sum_four_indep_swap (s1 := Finset.range (v + 1))
    (s2 := Finset.range (M + 1)) (s3 := Finset.range (v + 1))
    (s4 := Finset.range (v + 1))]
  have hQge : ∀ a : ℕ, 1 ≤ qRank (Fq := Fq) r0 ^ a := by
    intro a
    have h : 0 < qRank (Fq := Fq) r0 ^ a := pow_pos hQpos a
    simpa using Nat.succ_le_of_lt h
  have hpow_ell : ∀ i a : ℕ,
      p ^ (i + f * r0 * a) = qRank (Fq := Fq) r0 ^ a * p ^ i := by
    intro i a
    rw [hq, ← pow_mul, ← pow_add]
    congr 1
    ring
  have hpow_qN : ∀ i a : ℕ,
      Fintype.card Fq ^ N * p ^ (i + f * r0 * a) =
        p ^ (i + f * N + f * r0 * a) := by
    intro i a
    rw [hqN, ← pow_add]
    congr 1
    ring
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  let ℓ : ℕ := i + f * r0 * a
  let T : ℕ → C := fun jj =>
    ∑ b ∈ Finset.range (d0 + 1),
      if qRank (Fq := Fq) r0 ^ a * b ≤ d0 then
        y.coeff i *
          (algebraMap (RatFunc Fq) C
            (hasseDerivRat (Fq := Fq) (d0 - qRank (Fq := Fq) r0 ^ a * b)
              (DrankRat (Fq := Fq) r0 a)⁻¹)) ^ (p ^ i) *
          (algebraMap (RatFunc Fq) C
            (hasseDerivRat (Fq := Fq) b
              (DrankRat (Fq := Fq) r0 (N / r0))⁻¹)) ^
              (qRank (Fq := Fq) r0 ^ a * p ^ i) *
          (z.coeff jj) ^ (p ^ (i + f * N + f * r0 * a))
      else 0
  let U : ℕ → ℕ → C := fun x b =>
    (algebraMap (RatFunc Fq) C (dRankHasse (Fq := Fq) r0 N b)) ^ (p ^ x) *
      ((if i + f * r0 * a = x then
          y.coeff i *
            (if qRank (Fq := Fq) r0 ^ a * b ≤ d0 then
              (algebraMap (RatFunc Fq) C
                (hasseDerivRat (Fq := Fq) (d0 - qRank (Fq := Fq) r0 ^ a * b)
                  (DrankRat (Fq := Fq) r0 a)⁻¹)) ^ (p ^ i)
            else 0)
        else 0) *
        (z.coeff (v - x)) ^ (Fintype.card Fq ^ N * p ^ x))
  change (∑ jj ∈ Finset.range (v + 1),
      if i + f * r0 * a + jj = v then T jj else 0) =
    ∑ x ∈ Finset.range (v + 1), ∑ b ∈ Finset.range (M + 1), U x b
  by_cases hℓv : ℓ ≤ v
  · have hmem_vj : v - ℓ ∈ Finset.range (v + 1) := Finset.mem_range.mpr (by omega)
    have hLHS_collapse :
        (∑ jj ∈ Finset.range (v + 1),
          if i + f * r0 * a + jj = v then T jj else 0) = T (v - ℓ) := by
      rw [Finset.sum_eq_single (v - ℓ)]
      · rw [if_pos (by omega : i + f * r0 * a + (v - ℓ) = v)]
      · intro jj _ hne
        have hnot : ¬ (i + f * r0 * a + jj = v) := by
          intro h
          apply hne
          omega
        rw [if_neg hnot]
      · intro hnot
        exact absurd hmem_vj hnot
    have hmem_ℓ : ℓ ∈ Finset.range (v + 1) := Finset.mem_range.mpr (by omega)
    have hRHS_collapse :
        (∑ x ∈ Finset.range (v + 1), ∑ b ∈ Finset.range (M + 1), U x b) =
        ∑ b ∈ Finset.range (M + 1), U ℓ b := by
      rw [Finset.sum_eq_single ℓ]
      · intro x _ hne
        refine Finset.sum_eq_zero fun b _ => ?_
        have hnot : ¬ (i + f * r0 * a = x) := by
          intro h
          apply hne
          omega
        simp [U, hnot]
      · intro hnot
        exact absurd hmem_ℓ hnot
    rw [hLHS_collapse, hRHS_collapse]
    have hsub : Finset.range (d0 + 1) ⊆ Finset.range (M + 1) :=
      Finset.range_mono (Nat.succ_le_succ hd0M)
    have hRshrink :
        (∑ b ∈ Finset.range (M + 1), U ℓ b) =
        ∑ b ∈ Finset.range (d0 + 1), U ℓ b := by
      symm
      refine Finset.sum_subset hsub ?_
      intro b _ hbnot
      have hbgt : d0 < b := by
        have : ¬ b < d0 + 1 := by simpa [Finset.mem_range] using hbnot
        omega
      have hcond : ¬ (qRank (Fq := Fq) r0 ^ a * b ≤ d0) := by
        have hge := hQge a
        have hb_le : b ≤ qRank (Fq := Fq) r0 ^ a * b := by
          calc b = 1 * b := (one_mul b).symm
            _ ≤ qRank (Fq := Fq) r0 ^ a * b := Nat.mul_le_mul_right b hge
        omega
      simp [U, hcond]
    rw [hRshrink]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb_le : b ≤ d0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    by_cases hcond : qRank (Fq := Fq) r0 ^ a * b ≤ d0
    · have hℓeq : i + f * r0 * a = ℓ := rfl
      simp only [U, T, dRankHasse, hℓeq, if_pos rfl, if_pos hcond, if_true]
      have hp1 : p ^ ℓ = qRank (Fq := Fq) r0 ^ a * p ^ i := by
        dsimp only [ℓ]
        exact hpow_ell i a
      have hp2 : Fintype.card Fq ^ N * p ^ ℓ = p ^ (i + f * N + f * r0 * a) := by
        dsimp only [ℓ]
        exact hpow_qN i a
      rw [hp2, hp1]
      ring
    · simp [U, T, hcond]
  · have hLHS_zero :
        (∑ jj ∈ Finset.range (v + 1),
          if i + f * r0 * a + jj = v then T jj else 0) = 0 := by
      refine Finset.sum_eq_zero fun jj _ => ?_
      have hnot : ¬ (i + f * r0 * a + jj = v) := by
        dsimp only [ℓ] at hℓv
        omega
      rw [if_neg hnot]
    have hRHS_zero :
        (∑ x ∈ Finset.range (v + 1), ∑ b ∈ Finset.range (M + 1), U x b) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxle : x ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      refine Finset.sum_eq_zero fun b _ => ?_
      have hnot : ¬ (i + f * r0 * a = x) := by
        dsimp only [ℓ] at hℓv
        omega
      simp [U, hnot]
    rw [hLHS_zero, hRHS_zero]

theorem poleSum_eq_sepSum
    (B : Blocks) (C : Type*) [Field C] [Algebra (RatFunc Fq) C]
    (p f N : ℕ) [Fact p.Prime] [CharP C p]
    (hf : Fintype.card Fq = p ^ f)
    (hdvd : ∀ i : Fin B.num, B.rank i ∣ N)
    {s : ℕ}
    (L : Matrix (Fin s) (Fin s) (SkewSeries C p))
    (Q : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p))
    (Rmat : Matrix (Fin B.totalInputs) (Fin B.totalInputs) (SkewSeries C p))
    (α : Fin s) (β : Fin B.totalInputs) (v : ℕ) :
    (∑ row : Fin B.totalOutputs,
      poleSumRow (Fq := Fq) B C p f N row v ((L * Q) α row)
        (Rmat (outputColumn B row) β)) =
    ∑ r ∈ (sepRanks B).filter (fun r => r ∣ N),
      ∑ ℓ ∈ sepIdxSet v,
        ∑ b ∈ Finset.range (sepBmax B r + 1),
          (algebraMap (RatFunc Fq) C (dRankHasse (Fq := Fq) r N b)) ^ (p ^ ℓ) *
            ∑ row : Fin (sepWidth B r),
              sepA (Fq := Fq) B C p f L Q α v r ℓ b row *
                (sepC (Fq := Fq) B C Rmat β v r ℓ b row) ^
                  (Fintype.card Fq ^ N * p ^ ℓ) := by
  classical
  have hfilter : (sepRanks B).filter (fun r => r ∣ N) = sepRanks B := by
    ext r
    simp only [Finset.mem_filter, sepRanks, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, rfl⟩, _⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨⟨i, rfl⟩, hdvd i⟩
  rw [hfilter]
  have hLHS_expand : (∑ row : Fin B.totalOutputs,
        poleSumRow (Fq := Fq) B C p f N row v ((L * Q) α row)
          (Rmat (outputColumn B row) β)) =
      ∑ row : Fin B.totalOutputs,
        let o := (B.outputEquiv).symm row
        let r := B.rank o.1
        let d0 := o.2.1
        ∑ i ∈ Finset.range (v + 1), ∑ a ∈ Finset.range (v + 1),
          ∑ jj ∈ Finset.range (v + 1),
            if i + f * r * a + jj = v then
              ∑ b ∈ Finset.range (d0 + 1),
                if qRank (Fq := Fq) r ^ a * b ≤ d0 then
                  ((L * Q) α row).coeff i *
                    (algebraMap (RatFunc Fq) C
                      (hasseDerivRat (Fq := Fq) (d0 - qRank (Fq := Fq) r ^ a * b)
                        (DrankRat (Fq := Fq) r a)⁻¹)) ^ (p ^ i) *
                    (algebraMap (RatFunc Fq) C
                      (hasseDerivRat (Fq := Fq) b
                        (DrankRat (Fq := Fq) r (N / r))⁻¹)) ^
                        (qRank (Fq := Fq) r ^ a * p ^ i) *
                    (Rmat (outputColumn B row) β).coeff jj ^
                      (p ^ (i + f * N + f * r * a))
                else 0
            else 0 := by
    refine Finset.sum_congr rfl fun row _ => ?_
    exact poleSumRow_eq_expanded (Fq := Fq) B C p f N row v ((L * Q) α row)
      (Rmat (outputColumn B row) β)
  have hRHS_shape :
      (∑ r ∈ sepRanks B,
        ∑ ℓ ∈ sepIdxSet v,
          ∑ b ∈ Finset.range (sepBmax B r + 1),
            (algebraMap (RatFunc Fq) C (dRankHasse (Fq := Fq) r N b)) ^ (p ^ ℓ) *
              ∑ row : Fin (sepWidth B r),
                sepA (Fq := Fq) B C p f L Q α v r ℓ b row *
                  (sepC (Fq := Fq) B C Rmat β v r ℓ b row) ^
                    (Fintype.card Fq ^ N * p ^ ℓ)) =
      ∑ row : Fin B.totalOutputs,
        ∑ r ∈ sepRanks B,
          ∑ ℓ ∈ sepIdxSet v,
            ∑ b ∈ Finset.range (sepBmax B r + 1),
              (algebraMap (RatFunc Fq) C (dRankHasse (Fq := Fq) r N b)) ^ (p ^ ℓ) *
                (sepA (Fq := Fq) B C p f L Q α v r ℓ b row *
                  (sepC (Fq := Fq) B C Rmat β v r ℓ b row) ^
                    (Fintype.card Fq ^ N * p ^ ℓ)) := by
    have h1 :
        (∑ r ∈ sepRanks B,
          ∑ ℓ ∈ sepIdxSet v,
            ∑ b ∈ Finset.range (sepBmax B r + 1),
              (algebraMap (RatFunc Fq) C (dRankHasse (Fq := Fq) r N b)) ^ (p ^ ℓ) *
                ∑ row : Fin (sepWidth B r),
                  sepA (Fq := Fq) B C p f L Q α v r ℓ b row *
                    (sepC (Fq := Fq) B C Rmat β v r ℓ b row) ^
                      (Fintype.card Fq ^ N * p ^ ℓ)) =
        ∑ r ∈ sepRanks B,
          ∑ ℓ ∈ sepIdxSet v,
            ∑ b ∈ Finset.range (sepBmax B r + 1),
              ∑ row : Fin (sepWidth B r),
                (algebraMap (RatFunc Fq) C (dRankHasse (Fq := Fq) r N b)) ^ (p ^ ℓ) *
                  (sepA (Fq := Fq) B C p f L Q α v r ℓ b row *
                    (sepC (Fq := Fq) B C Rmat β v r ℓ b row) ^
                      (Fintype.card Fq ^ N * p ^ ℓ)) := by
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun ℓ _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
    rw [h1]
    exact sum_four_dep_swap (Bb := fun r => Finset.range (sepBmax B r + 1))
      (g := fun r ℓ b (row : Fin B.totalOutputs) =>
        (algebraMap (RatFunc Fq) C (dRankHasse (Fq := Fq) r N b)) ^ (p ^ ℓ) *
          (sepA (Fq := Fq) B C p f L Q α v r ℓ b row *
            (sepC (Fq := Fq) B C Rmat β v r ℓ b row) ^
              (Fintype.card Fq ^ N * p ^ ℓ)))
  rw [hLHS_expand, hRHS_shape]
  refine Finset.sum_congr rfl fun row _ => ?_
  have hr0_mem : B.rank ((B.outputEquiv).symm row).1 ∈ sepRanks B := by
    exact Finset.mem_image.mpr ⟨((B.outputEquiv).symm row).1, Finset.mem_univ _, rfl⟩
  have hcollapse :
      (∑ r ∈ sepRanks B,
        ∑ ℓ ∈ sepIdxSet v,
          ∑ b ∈ Finset.range (sepBmax B r + 1),
            (algebraMap (RatFunc Fq) C (dRankHasse (Fq := Fq) r N b)) ^ (p ^ ℓ) *
              (sepA (Fq := Fq) B C p f L Q α v r ℓ b row *
                (sepC (Fq := Fq) B C Rmat β v r ℓ b row) ^
                  (Fintype.card Fq ^ N * p ^ ℓ))) =
      (∑ ℓ ∈ sepIdxSet v,
        ∑ b ∈ Finset.range (sepBmax B (B.rank ((B.outputEquiv).symm row).1) + 1),
          (algebraMap (RatFunc Fq) C
            (dRankHasse (Fq := Fq) (B.rank ((B.outputEquiv).symm row).1) N b)) ^ (p ^ ℓ) *
            (sepA (Fq := Fq) B C p f L Q α v
                (B.rank ((B.outputEquiv).symm row).1) ℓ b row *
              (sepC (Fq := Fq) B C Rmat β v
                (B.rank ((B.outputEquiv).symm row).1) ℓ b row) ^
                (Fintype.card Fq ^ N * p ^ ℓ))) := by
    refine Finset.sum_eq_single (B.rank ((B.outputEquiv).symm row).1) ?_ ?_
    · intro r _ hne
      have h : ¬ (B.rank ((B.outputEquiv).symm row).1 = r) := fun heq => hne heq.symm
      simp [sepA, h]
    · intro hnot
      exact absurd hr0_mem hnot
  rw [hcollapse]
  simp only [sepA, sepBmax, blockOfRank_rank, sepC, if_true, sepIdxSet]
  exact row_sep_identity (Fq := Fq) C p f N
    (B.rank ((B.outputEquiv).symm row).1) ((B.outputEquiv).symm row).2.1
    (B.order ((B.outputEquiv).symm row).1) v hf
    (B.rank_pos ((B.outputEquiv).symm row).1)
    (Nat.lt_succ_iff.mp ((B.outputEquiv).symm row).2.1.isLt)
    ((L * Q) α row) (Rmat (outputColumn B row) β)

/-- Given algebraic (polynomial) `P, Q` and kernel matrices `L, R` with truncated
integrality, the pole-expanded block tail sum from is exactly the normalized separation
hypothesis of for the separation data `sepRanks`, `sepWidth`, `sepBmax`, `sepIdxSet`,
`sepA`, `sepC`, with algebraic coefficients. -/
theorem exists_separationData_of_truncIntegral
    (B : Blocks) (C : Type*) [Field C] [Algebra (RatFunc Fq) C]
    [Algebra Fq[X] C] [IsScalarTower Fq[X] (RatFunc Fq) C]
    (p f : ℕ) [Fact p.Prime] [CharP C p] (hf : Fintype.card Fq = p ^ f)
    {s : ℕ}
    (P : Matrix (Fin s) (Fin B.totalInputs) (SkewSeries C p))
    (Q : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p))
    (hP : ∀ i j, (P i j).IsPoly) (hQ : ∀ i j, (Q i j).IsPoly)
    (hPa : ∀ i j t, IsAlgebraic (RatFunc Fq) ((P i j).coeff t))
    (hQa : ∀ i j t, IsAlgebraic (RatFunc Fq) ((Q i j).coeff t))
    (L : Matrix (Fin s) (Fin s) (SkewSeries C p))
    (Rmat : Matrix (Fin B.totalInputs) (Fin B.totalInputs) (SkewSeries C p))
    (hL : L * (P + Q * blockOp (Fq := Fq) B C p) = 0)
    (hR : (P + Q * blockOp (Fq := Fq) B C p) * Rmat = 0)
    (hLI : TruncIntegral (Fq := Fq) f L) (hRI : TruncIntegral (Fq := Fq) f Rmat)
    (α : Fin s) (β : Fin B.totalInputs) (v : ℕ) :
    ∃ (R : Finset ℕ) (n : ℕ → ℕ) (bmax : ℕ → ℕ) (I : Finset ℕ)
      (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → C),
      (∀ r ∈ R, 0 < r) ∧
      (∀ r ∈ R, ∀ i ∈ I, ∀ b ≤ bmax r, ∀ ν, IsAlgebraic (RatFunc Fq) (a r i b ν)) ∧
      (∀ r ∈ R, ∀ i ∈ I, ∀ b ≤ bmax r, ∀ ν, IsAlgebraic (RatFunc Fq) (c r i b ν)) ∧
      (∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ π : Fq[X], π.Monic → Irreducible π → π.natDegree = N →
        (∀ i : Fin B.num, B.rank i ∣ N) →
        IntegralAway (Fq := Fq) π
          (∑ r ∈ R.filter (fun r => r ∣ N), ∑ i ∈ I,
            ∑ b ∈ Finset.range (bmax r + 1),
              (algebraMap (RatFunc Fq) C (dRankHasse (Fq := Fq) r N b)) ^ (p ^ i) *
                ∑ ν : Fin (n r),
                  a r i b ν * (c r i b ν) ^ (Fintype.card Fq ^ N * p ^ i))) := by
  classical
  have hLa : ∀ i j t, IsAlgebraic (RatFunc Fq) ((L i j).coeff t) := by
    intro i j t
    exact isAlgebraic_coeff_of_truncIntegral (Fq := Fq) f hf L hLI i j t
  have hRa : ∀ i j t, IsAlgebraic (RatFunc Fq) ((Rmat i j).coeff t) := by
    intro i j t
    exact isAlgebraic_coeff_of_truncIntegral (Fq := Fq) f hf Rmat hRI i j t
  refine ⟨sepRanks B, sepWidth B, sepBmax B, sepIdxSet v,
    sepA (Fq := Fq) B C p f L Q α v, sepC (Fq := Fq) B C Rmat β v,
    sepRanks_pos B,
    fun r _ i _ b _ ν => sepA_isAlgebraic (Fq := Fq) B C p f L Q hLa hQa α v r i b ν,
    fun r _ i _ b _ ν => sepC_isAlgebraic (Fq := Fq) B C Rmat hRa β v r i b ν, ?_⟩
  obtain ⟨N0, hN0⟩ := integralAway_poleSum_of_truncIntegral (Fq := Fq) B C p f hf
    P Q hP hQ hPa hQa L Rmat hL hR hLI hRI α β v
  refine ⟨N0, fun N hN π hm hi hd hdvd => ?_⟩
  have hpole := hN0 N hN π hm hi hd hdvd
  rw [poleSum_eq_sepSum (Fq := Fq) B C p f N hf hdvd L Q Rmat α β v] at hpole
  exact hpole


/-- **Active pole-sum identity.** Without any global rank-divisibility guard, the
sum of `poleSumRow` over the rows active at degree `N` (block ranks dividing `N`) equals the
filtered separation sum over the active ranks. -/
theorem poleSum_eq_sepSum_active
    (B : Blocks) (C : Type*) [Field C] [Algebra (RatFunc Fq) C]
    (p f N : ℕ) [Fact p.Prime] [CharP C p]
    (hf : Fintype.card Fq = p ^ f)
    {s : ℕ}
    (L : Matrix (Fin s) (Fin s) (SkewSeries C p))
    (Q : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p))
    (Rmat : Matrix (Fin B.totalInputs) (Fin B.totalInputs) (SkewSeries C p))
    (α : Fin s) (β : Fin B.totalInputs) (v : ℕ) :
    (∑ row ∈ activeRows B N,
      poleSumRow (Fq := Fq) B C p f N row v ((L * Q) α row)
        (Rmat (outputColumn B row) β)) =
    ∑ r ∈ (sepRanks B).filter (fun r => r ∣ N),
      ∑ ℓ ∈ sepIdxSet v,
        ∑ b ∈ Finset.range (sepBmax B r + 1),
          (algebraMap (RatFunc Fq) C (dRankHasse (Fq := Fq) r N b)) ^ (p ^ ℓ) *
            ∑ row : Fin (sepWidth B r),
              sepA (Fq := Fq) B C p f L Q α v r ℓ b row *
                (sepC (Fq := Fq) B C Rmat β v r ℓ b row) ^
                  (Fintype.card Fq ^ N * p ^ ℓ) := by
  classical
  have hLHS_expand : (∑ row ∈ activeRows B N,
        poleSumRow (Fq := Fq) B C p f N row v ((L * Q) α row)
          (Rmat (outputColumn B row) β)) =
      ∑ row ∈ activeRows B N,
        let o := (B.outputEquiv).symm row
        let r := B.rank o.1
        let d0 := o.2.1
        ∑ i ∈ Finset.range (v + 1), ∑ a ∈ Finset.range (v + 1),
          ∑ jj ∈ Finset.range (v + 1),
            if i + f * r * a + jj = v then
              ∑ b ∈ Finset.range (d0 + 1),
                if qRank (Fq := Fq) r ^ a * b ≤ d0 then
                  ((L * Q) α row).coeff i *
                    (algebraMap (RatFunc Fq) C
                      (hasseDerivRat (Fq := Fq) (d0 - qRank (Fq := Fq) r ^ a * b)
                        (DrankRat (Fq := Fq) r a)⁻¹)) ^ (p ^ i) *
                    (algebraMap (RatFunc Fq) C
                      (hasseDerivRat (Fq := Fq) b
                        (DrankRat (Fq := Fq) r (N / r))⁻¹)) ^
                        (qRank (Fq := Fq) r ^ a * p ^ i) *
                    (Rmat (outputColumn B row) β).coeff jj ^
                      (p ^ (i + f * N + f * r * a))
                else 0
            else 0 := by
    refine Finset.sum_congr rfl fun row _ => ?_
    exact poleSumRow_eq_expanded (Fq := Fq) B C p f N row v ((L * Q) α row)
      (Rmat (outputColumn B row) β)
  have hGzero : ∀ row : Fin B.totalOutputs, row ∉ activeRows B N →
      (∑ r ∈ (sepRanks B).filter (fun r => r ∣ N),
        ∑ ℓ ∈ sepIdxSet v,
          ∑ b ∈ Finset.range (sepBmax B r + 1),
            (algebraMap (RatFunc Fq) C (dRankHasse (Fq := Fq) r N b)) ^ (p ^ ℓ) *
              (sepA (Fq := Fq) B C p f L Q α v r ℓ b row *
                (sepC (Fq := Fq) B C Rmat β v r ℓ b row) ^
                  (Fintype.card Fq ^ N * p ^ ℓ))) = 0 := by
    intro row hrow
    refine Finset.sum_eq_zero fun r hr => ?_
    have hr1 : r ∈ sepRanks B := (Finset.mem_filter.mp hr).1
    have hr2 : r ∣ N := (Finset.mem_filter.mp hr).2
    have hne : B.rank ((B.outputEquiv).symm row).1 ≠ r := by
      intro heq
      apply hrow
      rw [mem_activeRows_iff]
      rw [heq]
      exact hr2
    refine Finset.sum_eq_zero fun ℓ _ => Finset.sum_eq_zero fun b _ => ?_
    simp [sepA, hne]
  have hRHS_shape :
      (∑ r ∈ (sepRanks B).filter (fun r => r ∣ N),
        ∑ ℓ ∈ sepIdxSet v,
          ∑ b ∈ Finset.range (sepBmax B r + 1),
            (algebraMap (RatFunc Fq) C (dRankHasse (Fq := Fq) r N b)) ^ (p ^ ℓ) *
              ∑ row : Fin (sepWidth B r),
                sepA (Fq := Fq) B C p f L Q α v r ℓ b row *
                  (sepC (Fq := Fq) B C Rmat β v r ℓ b row) ^
                    (Fintype.card Fq ^ N * p ^ ℓ)) =
      ∑ row ∈ activeRows B N,
        ∑ r ∈ (sepRanks B).filter (fun r => r ∣ N),
          ∑ ℓ ∈ sepIdxSet v,
            ∑ b ∈ Finset.range (sepBmax B r + 1),
              (algebraMap (RatFunc Fq) C (dRankHasse (Fq := Fq) r N b)) ^ (p ^ ℓ) *
                (sepA (Fq := Fq) B C p f L Q α v r ℓ b row *
                  (sepC (Fq := Fq) B C Rmat β v r ℓ b row) ^
                    (Fintype.card Fq ^ N * p ^ ℓ)) := by
    have h1 :
        (∑ r ∈ (sepRanks B).filter (fun r => r ∣ N),
          ∑ ℓ ∈ sepIdxSet v,
            ∑ b ∈ Finset.range (sepBmax B r + 1),
              (algebraMap (RatFunc Fq) C (dRankHasse (Fq := Fq) r N b)) ^ (p ^ ℓ) *
                ∑ row : Fin (sepWidth B r),
                  sepA (Fq := Fq) B C p f L Q α v r ℓ b row *
                    (sepC (Fq := Fq) B C Rmat β v r ℓ b row) ^
                      (Fintype.card Fq ^ N * p ^ ℓ)) =
        ∑ r ∈ (sepRanks B).filter (fun r => r ∣ N),
          ∑ ℓ ∈ sepIdxSet v,
            ∑ b ∈ Finset.range (sepBmax B r + 1),
              ∑ row : Fin (sepWidth B r),
                (algebraMap (RatFunc Fq) C (dRankHasse (Fq := Fq) r N b)) ^ (p ^ ℓ) *
                  (sepA (Fq := Fq) B C p f L Q α v r ℓ b row *
                    (sepC (Fq := Fq) B C Rmat β v r ℓ b row) ^
                      (Fintype.card Fq ^ N * p ^ ℓ)) := by
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun ℓ _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
    rw [h1]
    have hswap := sum_four_dep_swap (R := (sepRanks B).filter (fun r => r ∣ N))
      (I := sepIdxSet v)
      (Bb := fun r => Finset.range (sepBmax B r + 1))
      (g := fun r ℓ b (row : Fin B.totalOutputs) =>
        (algebraMap (RatFunc Fq) C (dRankHasse (Fq := Fq) r N b)) ^ (p ^ ℓ) *
          (sepA (Fq := Fq) B C p f L Q α v r ℓ b row *
            (sepC (Fq := Fq) B C Rmat β v r ℓ b row) ^
              (Fintype.card Fq ^ N * p ^ ℓ)))
    rw [hswap]
    symm
    exact Finset.sum_subset (Finset.subset_univ (activeRows B N))
      (fun row _ hrow => hGzero row hrow)
  rw [hLHS_expand, hRHS_shape]
  refine Finset.sum_congr rfl fun row hrow => ?_
  have hr0_mem : B.rank ((B.outputEquiv).symm row).1 ∈
      (sepRanks B).filter (fun r => r ∣ N) := by
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨((B.outputEquiv).symm row).1, Finset.mem_univ _, rfl⟩
    · exact (mem_activeRows_iff B N row).mp hrow
  have hcollapse :
      (∑ r ∈ (sepRanks B).filter (fun r => r ∣ N),
        ∑ ℓ ∈ sepIdxSet v,
          ∑ b ∈ Finset.range (sepBmax B r + 1),
            (algebraMap (RatFunc Fq) C (dRankHasse (Fq := Fq) r N b)) ^ (p ^ ℓ) *
              (sepA (Fq := Fq) B C p f L Q α v r ℓ b row *
                (sepC (Fq := Fq) B C Rmat β v r ℓ b row) ^
                  (Fintype.card Fq ^ N * p ^ ℓ))) =
      (∑ ℓ ∈ sepIdxSet v,
        ∑ b ∈ Finset.range (sepBmax B (B.rank ((B.outputEquiv).symm row).1) + 1),
          (algebraMap (RatFunc Fq) C
            (dRankHasse (Fq := Fq) (B.rank ((B.outputEquiv).symm row).1) N b)) ^ (p ^ ℓ) *
            (sepA (Fq := Fq) B C p f L Q α v
                (B.rank ((B.outputEquiv).symm row).1) ℓ b row *
              (sepC (Fq := Fq) B C Rmat β v
                (B.rank ((B.outputEquiv).symm row).1) ℓ b row) ^
                (Fintype.card Fq ^ N * p ^ ℓ))) := by
    refine Finset.sum_eq_single (B.rank ((B.outputEquiv).symm row).1) ?_ ?_
    · intro r _ hne
      have h : ¬ (B.rank ((B.outputEquiv).symm row).1 = r) := fun heq => hne heq.symm
      simp [sepA, h]
    · intro hnot
      exact absurd hr0_mem hnot
  rw [hcollapse]
  simp only [sepA, sepBmax, blockOfRank_rank, sepC, if_true, sepIdxSet]
  exact row_sep_identity (Fq := Fq) C p f N
    (B.rank ((B.outputEquiv).symm row).1) ((B.outputEquiv).symm row).2.1
    (B.order ((B.outputEquiv).symm row).1) v hf
    (B.rank_pos ((B.outputEquiv).symm row).1)
    (Nat.lt_succ_iff.mp ((B.outputEquiv).symm row).2.1.isLt)
    ((L * Q) α row) (Rmat (outputColumn B row) β)

/-- Active-rank separation sum wrapper.  Given algebraic (polynomial) `P, Q`
and kernel matrices `L, R` with truncated integrality, and given integrality away of the
active-row tail coefficient (the restriction of to active rows), the filtered
active-rank separation sum with data `sepRanks`, `sepA`, `sepC` is integral away from every
degree-`N` prime for all large `N`, with no global rank-divisibility guard. -/
theorem exists_activeSeparationData_of_truncIntegral
    (B : Blocks) (C : Type*) [Field C] [Algebra (RatFunc Fq) C]
    [Algebra Fq[X] C] [IsScalarTower Fq[X] (RatFunc Fq) C]
    (p f : ℕ) [Fact p.Prime] [CharP C p] (hf : Fintype.card Fq = p ^ f)
    {s : ℕ}
    (P : Matrix (Fin s) (Fin B.totalInputs) (SkewSeries C p))
    (Q : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p))
    (hP : ∀ i j, (P i j).IsPoly) (hQ : ∀ i j, (Q i j).IsPoly)
    (hPa : ∀ i j t, IsAlgebraic (RatFunc Fq) ((P i j).coeff t))
    (hQa : ∀ i j t, IsAlgebraic (RatFunc Fq) ((Q i j).coeff t))
    (L : Matrix (Fin s) (Fin s) (SkewSeries C p))
    (Rmat : Matrix (Fin B.totalInputs) (Fin B.totalInputs) (SkewSeries C p))
    (hL : L * (P + Q * blockOp (Fq := Fq) B C p) = 0)
    (hR : (P + Q * blockOp (Fq := Fq) B C p) * Rmat = 0)
    (hLI : TruncIntegral (Fq := Fq) f L) (hRI : TruncIntegral (Fq := Fq) f Rmat)
    (α : Fin s) (β : Fin B.totalInputs) (v : ℕ)
    (hActiveTail : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ π : Fq[X], π.Monic → Irreducible π → π.natDegree = N →
      IntegralAway (Fq := Fq) π
        ((∑ row ∈ activeRows B N,
            (L * Q) α row * (blockOp (Fq := Fq) B C p -
              blockOpTrunc (Fq := Fq) B C p N) row (outputColumn B row) *
                Rmat (outputColumn B row) β).coeff (f * N + v))) :
    ∃ (R : Finset ℕ) (n : ℕ → ℕ) (bmax : ℕ → ℕ) (I : Finset ℕ)
      (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → C),
      (∀ r ∈ R, 0 < r) ∧
      (∀ r ∈ R, ∀ i ∈ I, ∀ b ≤ bmax r, ∀ ν, IsAlgebraic (RatFunc Fq) (a r i b ν)) ∧
      (∀ r ∈ R, ∀ i ∈ I, ∀ b ≤ bmax r, ∀ ν, IsAlgebraic (RatFunc Fq) (c r i b ν)) ∧
      (∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ π : Fq[X], π.Monic → Irreducible π → π.natDegree = N →
        IntegralAway (Fq := Fq) π
          (∑ r ∈ R.filter (fun r => r ∣ N), ∑ i ∈ I,
            ∑ b ∈ Finset.range (bmax r + 1),
              (algebraMap (RatFunc Fq) C (dRankHasse (Fq := Fq) r N b)) ^ (p ^ i) *
                ∑ ν : Fin (n r),
                  a r i b ν * (c r i b ν) ^ (Fintype.card Fq ^ N * p ^ i))) := by
  classical
  have hLa : ∀ i j t, IsAlgebraic (RatFunc Fq) ((L i j).coeff t) := by
    intro i j t
    exact isAlgebraic_coeff_of_truncIntegral (Fq := Fq) f hf L hLI i j t
  have hRa : ∀ i j t, IsAlgebraic (RatFunc Fq) ((Rmat i j).coeff t) := by
    intro i j t
    exact isAlgebraic_coeff_of_truncIntegral (Fq := Fq) f hf Rmat hRI i j t
  refine ⟨sepRanks B, sepWidth B, sepBmax B, sepIdxSet v,
    sepA (Fq := Fq) B C p f L Q α v, sepC (Fq := Fq) B C Rmat β v,
    sepRanks_pos B,
    fun r _ i _ b _ ν => sepA_isAlgebraic (Fq := Fq) B C p f L Q hLa hQa α v r i b ν,
    fun r _ i _ b _ ν => sepC_isAlgebraic (Fq := Fq) B C Rmat hRa β v r i b ν, ?_⟩
  let yv : Fin B.totalOutputs → SkewSeries C p := fun row => (L * Q) α row
  let zv : Fin B.totalInputs → SkewSeries C p := fun col => Rmat col β
  obtain ⟨Nf0, hNf0⟩ := integralAway_tail_expansion_block_activeRows (Fq := Fq)
    B C p f hf yv zv v
  obtain ⟨Nt0, hNt0⟩ := hActiveTail
  obtain ⟨cL, N0L, hLtr⟩ := hLI
  obtain ⟨cR, N0R, hRtr⟩ := hRI
  let T : Finset C :=
    (Finset.univ : Finset (Fin s × Fin B.totalOutputs × Fin (v + 1))).image
      fun ijk => (Q ijk.1 ijk.2.1).coeff ijk.2.2
  have hTalg : ∀ x ∈ T, IsAlgebraic (RatFunc Fq) x := by
    intro x hx
    obtain ⟨ijk, _, rfl⟩ := Finset.mem_image.mp hx
    exact hQa ijk.1 ijk.2.1 ijk.2.2
  obtain ⟨NQ, hNQ⟩ := exists_N₀_finset (Fq := Fq) (K := C) T hTalg
  have hfpos : 0 < f := by
    rcases Nat.eq_zero_or_pos f with h0 | hpos
    · exfalso
      rw [h0, pow_zero] at hf
      exact (Fintype.one_lt_card (α := Fq)).ne' (by simpa using hf)
    · exact hpos
  let N0 := max (max Nf0 Nt0) (max (max N0L N0R) (max (v + max cL cR + 1) NQ))
  refine ⟨N0, fun N hN π hm hi hd => ?_⟩
  have hNf : Nf0 ≤ N := by
    have h1 : max Nf0 Nt0 ≤ N0 := by simp only [N0]; exact le_max_left _ _
    exact le_trans (le_trans (le_max_left _ _) h1) hN
  have hNt : Nt0 ≤ N := by
    have h1 : max Nf0 Nt0 ≤ N0 := by simp only [N0]; exact le_max_left _ _
    exact le_trans (le_trans (le_max_right _ _) h1) hN
  have hNL : N0L ≤ N := by
    have h1 : max (max N0L N0R) (max (v + max cL cR + 1) NQ) ≤ N0 := by
      simp only [N0]; exact le_max_right _ _
    have h2 : max N0L N0R ≤ max (max N0L N0R) (max (v + max cL cR + 1) NQ) :=
      le_max_left _ _
    exact le_trans (le_max_left _ _) (le_trans (le_trans h2 h1) hN)
  have hNR : N0R ≤ N := by
    have h1 : max (max N0L N0R) (max (v + max cL cR + 1) NQ) ≤ N0 := by
      simp only [N0]; exact le_max_right _ _
    have h2 : max N0L N0R ≤ max (max N0L N0R) (max (v + max cL cR + 1) NQ) :=
      le_max_left _ _
    exact le_trans (le_max_right _ _) (le_trans (le_trans h2 h1) hN)
  have hNbig : v + max cL cR + 1 ≤ N := by
    have h1 : max (max N0L N0R) (max (v + max cL cR + 1) NQ) ≤ N0 := by
      simp only [N0]; exact le_max_right _ _
    have h2 : max (v + max cL cR + 1) NQ ≤
        max (max N0L N0R) (max (v + max cL cR + 1) NQ) := le_max_right _ _
    exact le_trans (le_max_left _ _) (le_trans (le_trans h2 h1) hN)
  have hNQle : NQ ≤ N := by
    have h1 : max (max N0L N0R) (max (v + max cL cR + 1) NQ) ≤ N0 := by
      simp only [N0]; exact le_max_right _ _
    have h2 : max (v + max cL cR + 1) NQ ≤
        max (max N0L N0R) (max (v + max cL cR + 1) NQ) := le_max_right _ _
    exact le_trans (le_max_right _ _) (le_trans (le_trans h2 h1) hN)
  have hNpos : 0 < N := by omega
  have hfN : v + max cL cR < f * N := by
    have hle : N ≤ f * N := by
      calc N = 1 * N := (one_mul N).symm
        _ ≤ f * N := Nat.mul_le_mul_right N hfpos
    omega
  obtain ⟨I, hI⟩ := exists_integralAwaySubring (Fq := Fq) (K := C) π hi
  have hQcoeff : ∀ i row u, u ≤ v → IntegralAway (Fq := Fq) π ((Q i row).coeff u) := by
    intro i row u hu
    have hmemT : (Q i row).coeff u ∈ T := by
      refine Finset.mem_image.mpr ?_
      exact ⟨(i, row, (⟨u, Nat.lt_succ_of_le hu⟩ : Fin (v + 1))),
        Finset.mem_univ _, rfl⟩
    exact hNQ π hi (by rw [hd]; exact hNQle) _ hmemT
  have hLcoeff : ∀ i u, u ≤ v → IntegralAway (Fq := Fq) π ((L α i).coeff u) := by
    intro i u hu
    apply hLtr N hNL π hm hi hd α i u
    have hc_le : cL ≤ max cL cR := le_max_left _ _
    omega
  have hy : ∀ row t, t ≤ v → IntegralAway (Fq := Fq) π ((yv row).coeff t) := by
    intro row t ht
    have hcoeff : (yv row).coeff t =
        ∑ i : Fin s, (L α i * Q i row).coeff t := by
      have h := congrArg (fun a : SkewSeries C p => a.coeff t)
        (show yv row = (L * Q) α row from rfl)
      have hmul : ((L * Q) α row) = ∑ i : Fin s, L α i * Q i row := by
        rw [Matrix.mul_apply]
      rw [hmul] at h
      let cH : SkewSeries C p →+ C :=
        ⟨⟨fun a => a.coeff t, rfl⟩, fun a b => rfl⟩
      exact h.trans (map_sum cH _ Finset.univ)
    rw [hcoeff]
    refine (hI _).mp (Subring.sum_mem I fun i _ => ?_)
    rw [SkewSeries.coeff_mul]
    refine Subring.sum_mem I fun x hx => ?_
    have hx' : x.1 + x.2 = t := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    exact I.mul_mem ((hI _).mpr (hLcoeff i x.1 (by omega)))
      (I.pow_mem ((hI _).mpr (hQcoeff i row x.2 (by omega))) _)
  have hz : ∀ col t, t ≤ v → IntegralAway (Fq := Fq) π ((zv col).coeff t) := by
    intro col t ht
    apply hRtr N hNR π hm hi hd col β t
    have hc_le : cR ≤ max cL cR := le_max_right _ _
    omega
  have hdiff := hNf0 N hNf π hm hi hd hy hz
  have htail := hNt0 N hNt π hm hi hd
  have hpole : IntegralAway (Fq := Fq) π
      (∑ row ∈ activeRows B N,
        poleSumRow (Fq := Fq) B C p f N row v ((L * Q) α row)
          (Rmat (outputColumn B row) β)) := by
    have hmem : (∑ row ∈ activeRows B N,
        poleSumRow (Fq := Fq) B C p f N row v ((L * Q) α row)
          (Rmat (outputColumn B row) β)) ∈ I := by
      have h1 : ((∑ row ∈ activeRows B N,
          yv row * (blockOp (Fq := Fq) B C p -
            blockOpTrunc (Fq := Fq) B C p N) row (outputColumn B row) *
              zv (outputColumn B row)).coeff (f * N + v)) ∈ I := (hI _).mpr htail
      have h2 : ((∑ row ∈ activeRows B N,
          yv row * (blockOp (Fq := Fq) B C p -
            blockOpTrunc (Fq := Fq) B C p N) row (outputColumn B row) *
              zv (outputColumn B row)).coeff (f * N + v) -
          ∑ row ∈ activeRows B N,
            poleSumRow (Fq := Fq) B C p f N row v (yv row)
              (zv (outputColumn B row))) ∈ I := (hI _).mpr hdiff
      have h3 := I.sub_mem h1 h2
      convert h3 using 1
      abel
    exact (hI _).mp hmem
  rw [← poleSum_eq_sepSum_active (Fq := Fq) B C p f N hf L Q Rmat α β v]
  exact hpole

end CarlitzAxSchanuel

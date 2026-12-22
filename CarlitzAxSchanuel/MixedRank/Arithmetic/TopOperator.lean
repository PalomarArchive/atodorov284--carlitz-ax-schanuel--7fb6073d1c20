module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.BlockRetention
public import CarlitzAxSchanuel.MixedRank.Arithmetic.Pole

@[expose] public section

set_option warningAsError false

/-!
# Retained-rank top operators

For a retained block `i` of a matrix `A = LQ`, let `bmax` be its leading derivative order
(`bmaxRank B A (B.rank i)`).  The top operator is
`U^{r,bmax} = Σ_{j≥bmax} A_{i,j} · V_{r,j,bmax}`.  Since all components above `bmax` vanish
and `V_{r,j,j} = 1` for `j>0` while `V_{r,0,0} = E_{r,0}`, the sum collapses to
`A_{i,bmax} · (1 or E_{r,0})`, which is nonzero.
-/

namespace CarlitzAxSchanuel



variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- The top operator `U^{r,b}` for block `i` (rank `r = B.rank i`):
`Σ_{j ≥ b} (A_{i,j})_{αν} · V_{r,j,b}`. -/
noncomputable def UrankTop {C : Type*} [Field C] [Algebra (RatFunc Fq) C] (p : ℕ) (B : Blocks)
    {s : ℕ} (A : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p))
    (i : Fin B.num) (b : ℕ) (α : Fin s) (ν : Fin (B.width i)) : SkewSeries C p :=
  ∑ j : Fin (B.order i + 1),
    if b ≤ (j : ℕ) then
      blockSlice B A i j α ν * VrankOp (Fq := Fq) C p (B.rank i) j b
    else 0

lemma blockSlice_eq_zero_of_not_BlockSlice {C : Type*} [Field C] {p : ℕ} (B : Blocks)
    {s : ℕ} (A : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p))
    (i : Fin B.num) {j : ℕ} (hj : j ≤ B.order i) (h : ¬ BlockSlice B A i j) (α : Fin s)
    (ν : Fin (B.width i)) :
    blockSlice B A i ⟨j, Nat.lt_succ_of_le hj⟩ α ν = 0 := by
  by_contra hne
  exact h ⟨hj, α, ν, by simpa [blockSlice] using hne⟩

lemma expRankOp_zero_ne_zero {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (p r : ℕ) :
    expRankOp (Fq := Fq) C p r 0 ≠ 0 := by
  intro hzero
  have h0 := expRankOp_zero_coeff_zero (Fq := Fq) C p r
  rw [hzero] at h0
  have hz : (0 : SkewSeries C p).coeff 0 = 0 := rfl
  rw [hz] at h0
  exact zero_ne_one h0

/-- The leading block slice of a retained block `i`. -/
noncomputable def leadingSlice {C : Type*} [Field C] {p : ℕ} (B : Blocks) {s : ℕ}
    (A : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p)) (i : Fin B.num)
    (α : Fin s) (ν : Fin (B.width i)) : SkewSeries C p :=
  blockSlice B A i ⟨blockLeading B A i, Nat.lt_succ_of_le (blockLeading_le B A i)⟩ α ν

/-- **Factor formula at the leading order.** -/
theorem UrankTop_blockLeading_eq {C : Type*} [Field C] [Algebra (RatFunc Fq) C] (p : ℕ)
    [Fact p.Prime] [CharP C p] (B : Blocks) {s : ℕ}
    (A : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p)) (i : Fin B.num)
    (hi : i ∈ retainedBlocks B A) (α : Fin s) (ν : Fin (B.width i)) :
    UrankTop (Fq := Fq) p B A i (blockLeading B A i) α ν =
      leadingSlice B A i α ν *
        (if blockLeading B A i = 0 then
          expRankOp (Fq := Fq) C p (B.rank i) 0
        else 1) := by
  classical
  set b := blockLeading B A i with hb
  have hble : b ≤ B.order i := blockLeading_le B A i
  have hspec := blockLeading_spec_and_max B A i hi
  let j0 : Fin (B.order i + 1) := ⟨b, Nat.lt_succ_of_le hble⟩
  have hsum : UrankTop (Fq := Fq) p B A i b α ν =
      blockSlice B A i j0 α ν * VrankOp (Fq := Fq) C p (B.rank i) j0 b := by
    unfold UrankTop
    rw [Finset.sum_eq_single j0]
    · simp [j0]
    · intro j _ hne
      by_cases hle : b ≤ (j : ℕ)
      · have hgt : b < (j : ℕ) := by
          have hjne : (j : ℕ) ≠ b := by
            intro hjeq
            apply hne
            exact Fin.ext (by simpa [j0] using hjeq)
          omega
        rw [if_pos hle]
        have hjle : (j : ℕ) ≤ B.order i := by omega
        have hzeroSlice : blockSlice B A i j α ν = 0 := by
          have hnot : ¬ BlockSlice B A i (j : ℕ) := hspec.2 (j : ℕ) hgt hjle
          exact blockSlice_eq_zero_of_not_BlockSlice B A i hjle hnot α ν
        rw [hzeroSlice, zero_mul]
      · rw [if_neg hle]
    · intro hnot
      exact absurd (Finset.mem_univ j0) hnot
  rw [hsum]
  have hV : VrankOp (Fq := Fq) C p (B.rank i) (j0 : ℕ) b =
      if b = 0 then expRankOp (Fq := Fq) C p (B.rank i) 0 else 1 := by
    by_cases hb0 : b = 0
    · have hval : (j0 : ℕ) = 0 := by
        rw [show (j0 : ℕ) = b from rfl, hb0]
      rw [if_pos hb0, hval, hb0]
      exact VrankOp_zero_eq_expRankOp (Fq := Fq) (C := C) p (B.rank i) 0
        (B.rank_pos i)
    · have hval : (j0 : ℕ) = b := rfl
      rw [if_neg hb0, hval]
      exact VrankOp_self_eq_one (Fq := Fq) (C := C) p (B.rank i) b
        (B.rank_pos i) (Nat.pos_of_ne_zero hb0)
  rw [hV]
  rfl

/-- **Factor formula at `bmax`.** -/
theorem UrankTop_bmax_eq {C : Type*} [Field C] [Algebra (RatFunc Fq) C] (p : ℕ)
    [Fact p.Prime] [CharP C p] (B : Blocks) {s : ℕ}
    (A : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p)) (i : Fin B.num)
    (hi : i ∈ retainedBlocks B A) (α : Fin s) (ν : Fin (B.width i)) :
    UrankTop (Fq := Fq) p B A i (bmaxRank B A (B.rank i)) α ν =
      leadingSlice B A i α ν *
        (if bmaxRank B A (B.rank i) = 0 then
          expRankOp (Fq := Fq) C p (B.rank i) 0
        else 1) := by
  rw [bmaxRank_eq_of_rank]
  exact UrankTop_blockLeading_eq (Fq := Fq) p B A i hi α ν

/-- The top operator `U^{r,bmax}` of every retained block is nonzero; its last factor
is `E_{r,0}` when the leading order is `0` and `1` otherwise. -/
theorem exists_UrankTop_bmax_ne_zero {C : Type*} [Field C] [Algebra (RatFunc Fq) C] (p : ℕ)
    [Fact p.Prime] [CharP C p] (B : Blocks) {s : ℕ}
    (A : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p)) (i : Fin B.num)
    (hi : i ∈ retainedBlocks B A) :
    (∃ α : Fin s, ∃ ν : Fin (B.width i),
      UrankTop (Fq := Fq) p B A i (bmaxRank B A (B.rank i)) α ν ≠ 0) ∧
    (∀ j > blockLeading B A i, j ≤ B.order i → ¬ BlockSlice B A i j) := by
  classical
  refine ⟨?_, (blockLeading_spec_and_max B A i hi).2⟩
  obtain ⟨hjle, α, ν, hne⟩ := (blockLeading_spec_and_max B A i hi).1
  have hne' : leadingSlice B A i α ν ≠ 0 := by
    simpa [leadingSlice, blockSlice] using hne
  refine ⟨α, ν, ?_⟩
  rw [UrankTop_bmax_eq (Fq := Fq) p B A i hi α ν]
  rw [bmaxRank_eq_of_rank]
  by_cases hb0 : blockLeading B A i = 0
  · rw [if_pos hb0]
    exact mul_ne_zero hne' (expRankOp_zero_ne_zero (Fq := Fq) p (B.rank i))
  · rw [if_neg hb0, mul_one]
    exact hne'

end CarlitzAxSchanuel

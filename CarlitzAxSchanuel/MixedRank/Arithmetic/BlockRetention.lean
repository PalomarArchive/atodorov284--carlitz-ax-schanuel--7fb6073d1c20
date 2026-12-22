module

public import CarlitzAxSchanuel.MixedRank.Operator

@[expose] public section

set_option warningAsError false

/-!
# Block components and retained ranks of `LQ`

The block operator is `blockOp = Σ_{i,j} E_{r_i,j} B_i`, where `B_i` selects the input
block `i`.  Accordingly, for a matrix `A` with rows indexed by the outputs, its block
components are indexed by `(i,j)`, and in the expansion
`A * blockOp = Σ_i Σ_j (A_{r_i,j} * E_{r_i,j}) B_i` the rank `i` is retained when some
block component is nonzero.  This file records the finite block decomposition, the
retained ranks, and the leading order `bmax` for each retained block.
-/

namespace CarlitzAxSchanuel



variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- The block component `A_{i,j}` of an output-indexed matrix `A`, with entries in block `i`
and derivative order `j`. -/
noncomputable def blockSlice {C : Type*} [Field C] {p : ℕ} (B : Blocks) {s : ℕ}
    (A : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p))
    (i : Fin B.num) (j : Fin (B.order i + 1)) : Fin s → Fin (B.width i) → SkewSeries C p :=
  fun α ν => A α (B.outputEquiv ⟨i, j, ν⟩)

/-- `BlockSlice B A i j` says that the block component `(i,j)` of `A` is nonzero. -/
def BlockSlice {C : Type*} [Field C] {p : ℕ} (B : Blocks) {s : ℕ}
    (A : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p))
    (i : Fin B.num) (j : ℕ) : Prop :=
  ∃ (hj : j ≤ B.order i) (α : Fin s) (ν : Fin (B.width i)),
    A α (B.outputEquiv ⟨i, ⟨j, Nat.lt_succ_of_le hj⟩, ν⟩) ≠ 0

lemma blockSlice_iff_BlockSlice {C : Type*} [Field C] {p : ℕ} (B : Blocks) {s : ℕ}
    (A : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p))
    (i : Fin B.num) (j : Fin (B.order i + 1)) :
    (∃ α ν, blockSlice B A i j α ν ≠ 0) ↔ BlockSlice B A i (j : ℕ) := by
  constructor
  · rintro ⟨α, ν, hne⟩
    exact ⟨Nat.lt_succ_iff.mp j.isLt, α, ν, by simpa [blockSlice] using hne⟩
  · rintro ⟨_, α, ν, hne⟩
    refine ⟨α, ν, ?_⟩
    simpa [blockSlice] using hne

/-- The leading derivative order carried by block `i` of `A` (`0` if the block vanishes). -/
noncomputable def blockLeading {C : Type*} [Field C] {p : ℕ} (B : Blocks) {s : ℕ}
    (A : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p)) (i : Fin B.num) : ℕ := by
  classical
  exact Nat.findGreatest (fun j => BlockSlice B A i j) (B.order i)

lemma blockLeading_le {C : Type*} [Field C] {p : ℕ} (B : Blocks) {s : ℕ}
    (A : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p)) (i : Fin B.num) :
    blockLeading B A i ≤ B.order i := by
  classical
  exact Nat.findGreatest_le (B.order i)

lemma blockLeading_spec {C : Type*} [Field C] {p : ℕ} (B : Blocks) {s : ℕ}
    (A : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p)) (i : Fin B.num)
    {j : ℕ} (hji : j ≤ B.order i) (hj : BlockSlice B A i j) :
    BlockSlice B A i (blockLeading B A i) := by
  classical
  exact Nat.findGreatest_spec hji hj

lemma blockLeading_max {C : Type*} [Field C] {p : ℕ} (B : Blocks) {s : ℕ}
    (A : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p)) (i : Fin B.num)
    {j : ℕ} (hlt : blockLeading B A i < j) (hji : j ≤ B.order i) :
    ¬ BlockSlice B A i j := by
  classical
  exact Nat.findGreatest_is_greatest hlt hji

/-- The blocks of `A` having a nonzero component. -/
noncomputable def retainedBlocks {C : Type*} [Field C] {p : ℕ} (B : Blocks) {s : ℕ}
    (A : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p)) : Finset (Fin B.num) := by
  classical
  exact Finset.univ.filter (fun i => ∃ j, BlockSlice B A i j)

/-- The retained ranks of `A`: ranks of blocks carrying a nonzero component. -/
noncomputable def retainedRanks {C : Type*} [Field C] {p : ℕ} (B : Blocks) {s : ℕ}
    (A : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p)) : Finset ℕ :=
  (retainedBlocks B A).image B.rank

lemma mem_retainedBlocks_iff {C : Type*} [Field C] {p : ℕ} (B : Blocks) {s : ℕ}
    (A : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p)) (i : Fin B.num) :
    i ∈ retainedBlocks B A ↔ ∃ j, BlockSlice B A i j := by
  classical
  simp [retainedBlocks]

lemma mem_retainedRanks_iff {C : Type*} [Field C] {p : ℕ} (B : Blocks) {s : ℕ}
    (A : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p)) (r : ℕ) :
    r ∈ retainedRanks B A ↔ ∃ (i : Fin B.num) (j : ℕ),
      B.rank i = r ∧ BlockSlice B A i j := by
  classical
  rw [retainedRanks, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [mem_retainedBlocks_iff] at hi
    exact ⟨i, hi.choose, rfl, hi.choose_spec⟩
  · rintro ⟨i, j, hij, hj⟩
    refine ⟨i, ?_, hij⟩
    rw [mem_retainedBlocks_iff]
    exact ⟨j, hj⟩

/-- Every nonzero output-indexed matrix has a nonzero block component. -/
theorem exists_blockSlice_nonzero_of_ne_zero {C : Type*} [Field C] {p : ℕ}
    (B : Blocks) {s : ℕ} (A : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p))
    (hA : A ≠ 0) :
    ∃ (i : Fin B.num) (j : Fin (B.order i + 1)) (α : Fin s) (ν : Fin (B.width i)),
      blockSlice B A i j α ν ≠ 0 := by
  classical
  by_contra h
  push_neg at h
  apply hA
  refine Matrix.ext fun α row => ?_
  have hzero : A α row = 0 := by
    rcases ho : B.outputEquiv.symm row with ⟨i, j, ν⟩
    have hrow : B.outputEquiv ⟨i, j, ν⟩ = row := by
      rw [← ho]
      exact B.outputEquiv.apply_symm_apply row
    have hval := h i j α ν
    rw [← hrow]
    exact hval
  simpa using hzero

/-- A nonzero block component yields a retained rank. -/
lemma rank_mem_retainedRanks {C : Type*} [Field C] {p : ℕ} (B : Blocks) {s : ℕ}
    (A : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p))
    {i : Fin B.num} (hi : i ∈ retainedBlocks B A) :
    B.rank i ∈ retainedRanks B A := by
  rw [mem_retainedBlocks_iff] at hi
  rw [mem_retainedRanks_iff]
  exact ⟨i, hi.choose, rfl, hi.choose_spec⟩

/-- For a retained block `i`, the leading component `blockLeading B A i` is nonzero, and all
components of strictly larger derivative order in the same block vanish. -/
theorem blockLeading_spec_and_max {C : Type*} [Field C] {p : ℕ} (B : Blocks) {s : ℕ}
    (A : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p)) (i : Fin B.num)
    (hi : i ∈ retainedBlocks B A) :
    BlockSlice B A i (blockLeading B A i) ∧
      ∀ j : ℕ, blockLeading B A i < j → j ≤ B.order i → ¬ BlockSlice B A i j := by
  classical
  rw [mem_retainedBlocks_iff] at hi
  obtain ⟨j, hj⟩ := hi
  obtain ⟨hjle, α, ν, hne⟩ := hj
  exact ⟨blockLeading_spec B A i hjle ⟨hjle, α, ν, hne⟩,
    fun j' hlt hjle' => blockLeading_max B A i hlt hjle'⟩

/-- The leading order attached to a retained rank `r`. -/
noncomputable def bmaxRank {C : Type*} [Field C] {p : ℕ} (B : Blocks) {s : ℕ}
    (A : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p)) (r : ℕ) : ℕ := by
  classical
  exact if h : ∃ i : Fin B.num, B.rank i = r then blockLeading B A h.choose else 0

lemma bmaxRank_eq_of_rank {C : Type*} [Field C] {p : ℕ} (B : Blocks) {s : ℕ}
    (A : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p)) (i : Fin B.num) :
    bmaxRank B A (B.rank i) = blockLeading B A i := by
  classical
  have hex : ∃ i' : Fin B.num, B.rank i' = B.rank i := ⟨i, rfl⟩
  simp only [bmaxRank, dif_pos hex]
  have hchoose : hex.choose = i := by
    apply B.rank_injective
    exact hex.choose_spec
  rw [hchoose]

lemma exists_retainedBlock_of_mem_retainedRanks {C : Type*} [Field C] {p : ℕ} (B : Blocks)
    {s : ℕ} (A : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p)) {r : ℕ}
    (hr : r ∈ retainedRanks B A) :
    ∃ i : Fin B.num, B.rank i = r ∧ i ∈ retainedBlocks B A := by
  rw [retainedRanks, Finset.mem_image] at hr
  rcases hr with ⟨i, hi, rfl⟩
  exact ⟨i, rfl, hi⟩

lemma BlockSlice_bmaxRank_of_mem_retainedBlocks {C : Type*} [Field C] {p : ℕ} (B : Blocks)
    {s : ℕ} (A : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p)) (i : Fin B.num)
    (hi : i ∈ retainedBlocks B A) :
    BlockSlice B A i (bmaxRank B A (B.rank i)) := by
  rw [bmaxRank_eq_of_rank]
  exact (blockLeading_spec_and_max B A i hi).1

/-- **Block retention.** If `A = LQ` is nonzero, then some block component is nonzero,
there is a retained rank `r = B.rank i`, and the leading component at `bmaxRank B A r` is
nonzero while all higher components of block `i` vanish. -/
theorem lq_block_op_nontrivial {C : Type*} [Field C] {p : ℕ} (B : Blocks) {s : ℕ}
    (A : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p)) (hA : A ≠ 0) :
    ∃ (i : Fin B.num) (j : Fin (B.order i + 1)) (α : Fin s) (ν : Fin (B.width i)),
      blockSlice B A i j α ν ≠ 0 ∧
      i ∈ retainedBlocks B A ∧
      B.rank i ∈ retainedRanks B A ∧
      ∃ (α' : Fin s) (ν' : Fin (B.width i)),
        blockSlice B A i ⟨blockLeading B A i,
          Nat.lt_succ_of_le (blockLeading_le B A i)⟩ α' ν' ≠ 0 := by
  classical
  obtain ⟨i, j, α, ν, hne⟩ := exists_blockSlice_nonzero_of_ne_zero B A hA
  have hblock : i ∈ retainedBlocks B A := by
    rw [mem_retainedBlocks_iff]
    exact ⟨j, (blockSlice_iff_BlockSlice B A i j).mp ⟨α, ν, hne⟩⟩
  have hspec := blockLeading_spec_and_max B A i hblock
  obtain ⟨hjle, α', ν', hne'⟩ := hspec.1
  refine ⟨i, j, α, ν, hne, hblock, rank_mem_retainedRanks B A hblock, ?_⟩
  refine ⟨α', ν', ?_⟩
  simpa [blockSlice] using hne'

end CarlitzAxSchanuel

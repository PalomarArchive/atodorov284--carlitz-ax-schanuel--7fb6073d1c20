module

public import CarlitzAxSchanuel.MixedRank.Operator

@[expose] public section

set_option warningAsError false

/-!
# Block API
-/

namespace CarlitzAxSchanuel

open Polynomial

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- Inverse/apply lemmas for the input coordinate equivalence. -/
theorem inputEquiv_symm_apply (B : Blocks) (a : Blocks.InputIdx B) :
    (B.inputEquiv).symm (B.inputEquiv a) = a :=
  Equiv.symm_apply_apply B.inputEquiv a

theorem inputEquiv_apply_symm (B : Blocks) (col : Fin B.totalInputs) :
    B.inputEquiv ((B.inputEquiv).symm col) = col :=
  Equiv.apply_symm_apply B.inputEquiv col

/-- Inverse/apply lemmas for the output coordinate equivalence. -/
theorem outputEquiv_symm_apply (B : Blocks) (o : Blocks.OutputIdx B) :
    (B.outputEquiv).symm (B.outputEquiv o) = o :=
  Equiv.symm_apply_apply B.outputEquiv o

theorem outputEquiv_apply_symm (B : Blocks) (row : Fin B.totalOutputs) :
    B.outputEquiv ((B.outputEquiv).symm row) = row :=
  Equiv.apply_symm_apply B.outputEquiv row

variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

/-- Row formula for `blockOp`: only the column attached to the row's block input is
nonzero. -/
theorem blockOp_row_eq (B : Blocks) (p : ℕ) (row : Fin B.totalOutputs)
    (col : Fin B.totalInputs) :
    let o := (B.outputEquiv).symm row
    blockOp (Fq := Fq) B C p row col =
      if col = B.inputEquiv (⟨o.1, o.2.2⟩ : Blocks.InputIdx B) then
        expRankOp (Fq := Fq) C p (B.rank o.1) o.2.1
      else 0 := rfl

/-- At the matched column, a `blockOp` row is the rank exponential operator. -/
theorem blockOp_row_matched (B : Blocks) (p : ℕ) (row : Fin B.totalOutputs) :
    blockOp (Fq := Fq) B C p row
        (B.inputEquiv
          (⟨((B.outputEquiv).symm row).1, ((B.outputEquiv).symm row).2.2⟩ :
            Blocks.InputIdx B)) =
      expRankOp (Fq := Fq) C p (B.rank ((B.outputEquiv).symm row).1)
        ((B.outputEquiv).symm row).2.1 := by
  simp [blockOp]

/-- Away from the matched column, a `blockOp` row vanishes. -/
theorem blockOp_row_eq_zero (B : Blocks) (p : ℕ) (row : Fin B.totalOutputs)
    (col : Fin B.totalInputs)
    (hcol : col ≠ B.inputEquiv
      (⟨((B.outputEquiv).symm row).1, ((B.outputEquiv).symm row).2.2⟩ :
        Blocks.InputIdx B)) :
    blockOp (Fq := Fq) B C p row col = 0 := by
  simp [blockOp, hcol]

/-- Membership characterization of `blockRows`. -/
theorem mem_blockRows_iff (B : Blocks) (c : Fin B.totalInputs → C) :
    c ∈ blockRows (Fq := Fq) B C ↔
      c ≠ 0 ∧ ∃ i : Fin B.num, ∀ a : Blocks.InputIdx B,
        (a.1 ≠ i → c (B.inputEquiv a) = 0) ∧
        (a.1 = i → c (B.inputEquiv a) ∈ kBlock (Fq := Fq) C (B.rank i)) :=
  Iff.rfl

/-- A nonzero block row has a witnessing block `i` on which it is supported with
`k_{r_i}` coefficients. -/
theorem blockRows_supported {B : Blocks} {c : Fin B.totalInputs → C}
    (hc : c ∈ blockRows (Fq := Fq) B C) :
    c ≠ 0 ∧ ∃ i : Fin B.num, ∀ a : Blocks.InputIdx B,
      (a.1 ≠ i → c (B.inputEquiv a) = 0) ∧
      (a.1 = i → c (B.inputEquiv a) ∈ kBlock (Fq := Fq) C (B.rank i)) :=
  (mem_blockRows_iff B c).mp hc

/-- Every element of `k = RatFunc Fq` lies in `kBlock C r`. -/
theorem kBlock_algebraMap_mem (B : Blocks) (r : ℕ) (z : RatFunc Fq) :
    algebraMap (RatFunc Fq) C z ∈ kBlock (Fq := Fq) C r :=
  Subfield.subset_closure (Or.inl ⟨z, rfl⟩)

/-- Every `q^r`-fixed element lies in `kBlock C r`. -/
theorem kBlock_fixed_mem (B : Blocks) (r : ℕ) {x : C}
    (hx : x ^ (qRank (Fq := Fq) r) = x) : x ∈ kBlock (Fq := Fq) C r :=
  Subfield.subset_closure (Or.inr hx)

/-- Closure description of `kBlock C r`. -/
theorem kBlock_le_iff (B : Blocks) (r : ℕ) (K : Subfield C) :
    kBlock (Fq := Fq) C r ≤ K ↔
      (∀ z : RatFunc Fq, algebraMap (RatFunc Fq) C z ∈ K) ∧
      (∀ x : C, x ^ (qRank (Fq := Fq) r) = x → x ∈ K) := by
  constructor
  · intro h
    exact ⟨fun z => h (kBlock_algebraMap_mem B r z),
      fun x hx => h (kBlock_fixed_mem B r hx)⟩
  · rintro ⟨hrange, hfix⟩
    refine Subfield.closure_le.mpr ?_
    rintro x (⟨z, rfl⟩ | hx)
    · exact hrange z
    · exact hfix x hx

end CarlitzAxSchanuel

module

public import CarlitzAxSchanuel.MixedRank.BlockImage
public import CarlitzAxSchanuel.MixedRank.BlockApi
public import CarlitzAxSchanuel.MixedRank.BasisSelection
public import CarlitzAxSchanuel.MixedRank.Interfaces
public import CarlitzAxSchanuel.MixedRank.ReducedBlocks

@[expose] public section

set_option warningAsError false

/-!
# Reduced field data
-/

namespace CarlitzAxSchanuel

open Polynomial


variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- If chosen inputs `w` of block `i` span the same `k_{r_i}`-span as all inputs of
block `i`, then every input (in particular every omitted one) is a `k_{r_i}`-linear combination
of the chosen inputs over `C`. -/
theorem omitted_input_eq_kBlock_combination (B : Blocks)
    {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (𝔭 : Ideal (MvPowerSeries (Fin B.totalInputs) C)) [𝔭.IsPrime]
    (i : Fin B.num)
    (w : Fin (blockRank (Fq := Fq) B 𝔭 i) →
      FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭))
    (π : Fin (blockRank (Fq := Fq) B 𝔭 i) → Fin (B.width i))
    (hπ : Function.Injective π)
    (hw : ∀ j, w j = graphBlock (Fq := Fq) B 𝔭 (Sum.inl ⟨i, π j⟩))
    (hspan : Submodule.span (kBlock (Fq := Fq)
          (FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)) (B.rank i))
        (Set.range w) =
      Submodule.span (kBlock (Fq := Fq)
          (FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)) (B.rank i))
        (Set.range (fun ν : Fin (B.width i) =>
          graphBlock (Fq := Fq) B 𝔭 (Sum.inl ⟨i, ν⟩))))
    (ν : Fin (B.width i)) :
    ∃ c : Fin (blockRank (Fq := Fq) B 𝔭 i) → C,
      (∀ j, c j ∈ kBlock (Fq := Fq) C (B.rank i)) ∧
      ∑ j, algebraMap C (FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)) (c j) * w j =
        graphBlock (Fq := Fq) B 𝔭 (Sum.inl ⟨i, ν⟩) := by
  classical
  let L := FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)
  let k := kBlock (Fq := Fq) L (B.rank i)
  let v : Fin (B.width i) → L := fun ν => graphBlock (Fq := Fq) B 𝔭 (Sum.inl ⟨i, ν⟩)
  have hspan' : Submodule.span k (Set.range w) = Submodule.span k (Set.range v) := hspan
  have hv_mem : v ν ∈ Submodule.span k (Set.range w) := by
    rw [hspan']
    exact Submodule.subset_span ⟨ν, rfl⟩
  obtain ⟨a, ha⟩ :=
    (Submodule.mem_span_range_iff_exists_fun (R := k) (v := w) (x := v ν)).mp hv_mem
  have hr : 0 < B.rank i := B.rank_pos i
  have himg : (kBlock (Fq := Fq) C (B.rank i)).map (algebraMap C L) =
      k := kBlock_image_eq (Fq := Fq) (C := C) (L := L) (B.rank i) hr
  have hcoeff : ∀ j, ∃ cj : C, cj ∈ kBlock (Fq := Fq) C (B.rank i) ∧
      algebraMap C L cj = (a j : L) := by
    intro j
    have haj : (a j : L) ∈ (kBlock (Fq := Fq) C (B.rank i)).map (algebraMap C L) := by
      rw [himg]
      exact (a j).2
    rw [Subfield.mem_map] at haj
    obtain ⟨cj, hcj, hcj_eq⟩ := haj
    exact ⟨cj, hcj, hcj_eq⟩
  choose c hc_mem hc_eq using hcoeff
  refine ⟨c, hc_mem, ?_⟩
  have hsum : (∑ j, algebraMap C L (c j) * w j) = ∑ j, a j • w j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    change algebraMap C L (c j) * w j = (a j : L) * w j
    rw [hc_eq j]
  rw [hsum]
  exact ha

/-- In a field extension `L/C` of characteristic `p` with `C` algebraically closed, every image
of an element of `C` is a `p`-th power in `L`. -/
private lemma algebraMap_mem_frobenius_fieldRange {C L : Type*} [Field C] [IsAlgClosed C]
    [Field L] [Algebra C L] (p : ℕ) [Fact p.Prime] [CharP C p] [CharP L p] (c : C) :
    algebraMap C L c ∈ (frobenius L p).fieldRange := by
  haveI : PerfectRing C p := IsAlgClosed.perfectRing C p
  obtain ⟨y, hy⟩ := (PerfectRing.bijective_frobenius (R := C) (p := p)).2 c
  change y ^ p = c at hy
  rw [RingHom.mem_fieldRange]
  refine ⟨algebraMap C L y, ?_⟩
  rw [frobenius_def, ← map_pow, hy]

/-- For `r > 0`, `kBlock L r` is contained in the `p`-th power subfield when `C` is
algebraically closed. -/
private lemma kBlock_le_frobenius_fieldRange {C L : Type*} [Field C] [IsAlgClosed C]
    [Algebra (RatFunc Fq) C] [Field L] [Algebra (RatFunc Fq) L] [Algebra C L]
    [IsScalarTower (RatFunc Fq) C L] (p : ℕ) [Fact p.Prime] [CharP C p] [CharP L p]
    (r : ℕ) (hr : 0 < r) :
    (kBlock (Fq := Fq) L r : Set L) ⊆ (frobenius L p).fieldRange := by
  intro x hx
  have himg := kBlock_image_eq (Fq := Fq) (C := C) (L := L) r hr
  rw [← himg] at hx
  change x ∈ (kBlock (Fq := Fq) C r).map (algebraMap C L) at hx
  rw [Subfield.mem_map] at hx
  obtain ⟨c, -, rfl⟩ := hx
  exact algebraMap_mem_frobenius_fieldRange p c
variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- For chosen input families `w` spanning each block's original inputs over
`k_{r_i}` (as produced), the reduced tuple of chosen inputs and the
corresponding chosen outputs generates `L` over the `p`-th power subfield, by the original
`FieldData.gen`. -/
theorem fieldData_gen_reduced_of_chosen (B : Blocks) {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (p : ℕ) [Fact p.Prime] [CharP C p]
    (𝔭 : Ideal (MvPowerSeries (Fin B.totalInputs) C)) [𝔭.IsPrime]
    [CharP (FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)) p]
    (u : Fin B.totalInputs → FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭))
    (Fu : Fin B.totalOutputs → FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭))
    (h : ℕ)
    (hD : FieldData (blockOp (Fq := Fq) B C p)
      (FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)) u Fu h)
    (hu : ∀ col : Fin B.totalInputs,
      u col = graphBlock (Fq := Fq) B 𝔭 (Sum.inl ((B.inputEquiv).symm col)))
    (w : (i : Fin B.num) → Fin (blockRank (Fq := Fq) B 𝔭 i) →
      FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭))
    (π : (i : Fin B.num) → Fin (blockRank (Fq := Fq) B 𝔭 i) → Fin (B.width i))
    (hπ : ∀ i, Function.Injective (π i))
    (hw : ∀ i j, w i j = graphBlock (Fq := Fq) B 𝔭 (Sum.inl ⟨i, π i j⟩))
    (hspan : ∀ i, Submodule.span (kBlock (Fq := Fq)
          (FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)) (B.rank i))
        (Set.range (w i)) =
      Submodule.span (kBlock (Fq := Fq)
          (FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)) (B.rank i))
        (Set.range (fun ν : Fin (B.width i) =>
          graphBlock (Fq := Fq) B 𝔭 (Sum.inl ⟨i, ν⟩)))) :
    ∀ y : FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭),
      y ∈ Subfield.closure
        (((frobenius (FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)) p).fieldRange :
            Set (FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭))) ∪
          Set.range (fun a : Σ i : Fin B.num, Fin (blockRank (Fq := Fq) B 𝔭 i) =>
            w a.1 a.2) ∪
          Set.range (fun o : Σ i : Fin B.num,
              Fin (B.order i + 1) × Fin (blockRank (Fq := Fq) B 𝔭 i) =>
            graphBlock (Fq := Fq) B 𝔭 (Sum.inr ⟨o.1, o.2.1, π o.1 o.2.2⟩))) := by
  classical
  let L := FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)
  let vChosen : (Σ i : Fin B.num, Fin (blockRank (Fq := Fq) B 𝔭 i)) → L :=
    fun a => w a.1 a.2
  let FuChosen : (Σ i : Fin B.num,
      Fin (B.order i + 1) × Fin (blockRank (Fq := Fq) B 𝔭 i)) → L :=
    fun o => graphBlock (Fq := Fq) B 𝔭 (Sum.inr ⟨o.1, o.2.1, π o.1 o.2.2⟩)
  let S : Subfield L :=
    Subfield.closure (((frobenius L p).fieldRange : Set L) ∪
      Set.range vChosen ∪ Set.range FuChosen)
  change ∀ y : L, y ∈ S
  have hS_frob : ∀ x ∈ (frobenius L p).fieldRange, x ∈ S := by
    intro x hx
    exact Subfield.subset_closure (Or.inl (Or.inl hx))
  have hS_in : ∀ a, vChosen a ∈ S := by
    intro a
    exact Subfield.subset_closure (Or.inl (Or.inr ⟨a, rfl⟩))
  have hu_mem : ∀ col, u col ∈ S := by
    intro col
    let a := (B.inputEquiv).symm col
    have hcol : B.inputEquiv a = col := Equiv.apply_symm_apply B.inputEquiv col
    rcases a with ⟨i, ν⟩
    have hcol' : B.inputEquiv ⟨i, ν⟩ = col := hcol
    rw [← hcol']
    have hu_graph : u (B.inputEquiv ⟨i, ν⟩) =
        graphBlock (Fq := Fq) B 𝔭 (Sum.inl ⟨i, ν⟩) := by
      rw [hu]
      simp only [Equiv.symm_apply_apply]
    rw [hu_graph]
    obtain ⟨c, _, hc_sum⟩ := omitted_input_eq_kBlock_combination (Fq := Fq) B 𝔭 i
      (w i) (π i) (hπ i) (hw i) (hspan i) ν
    rw [← hc_sum]
    refine S.sum_mem fun j _ => ?_
    refine S.mul_mem ?_ ?_
    · exact hS_frob _ (algebraMap_mem_frobenius_fieldRange (C := C) (L := L) p (c j))
    · exact hS_in ⟨i, j⟩
  have hFu_mem : ∀ row, Fu row ∈ S := by
    intro row
    obtain ⟨z, hz⟩ := hD.compat row 1
    have hz' : Fu row - ∑ col, algebraMap C L
        ((blockOp (Fq := Fq) B C p row col).coeff 0) * u col = z ^ p := by
      simpa using hz
    have hsum_mem : (∑ col, algebraMap C L
        ((blockOp (Fq := Fq) B C p row col).coeff 0) * u col) ∈ S := by
      refine S.sum_mem fun col _ => ?_
      refine S.mul_mem ?_ (hu_mem col)
      exact hS_frob _ (algebraMap_mem_frobenius_fieldRange (C := C) (L := L) p
        ((blockOp (Fq := Fq) B C p row col).coeff 0))
    have hzS : z ^ p ∈ S := by
      apply hS_frob
      rw [RingHom.mem_fieldRange]
      refine ⟨z, ?_⟩
      exact frobenius_def p z
    have hEq : Fu row = z ^ p + ∑ col, algebraMap C L
        ((blockOp (Fq := Fq) B C p row col).coeff 0) * u col :=
      (sub_eq_iff_eq_add.mp hz')
    rw [hEq]
    exact S.add_mem hzS hsum_mem
  intro y
  have hsub : Subfield.closure (((frobenius L p).fieldRange : Set L) ∪
      Set.range u ∪ Set.range Fu) ≤ S := by
    refine Subfield.closure_le.mpr ?_
    rintro x ((hx | hxu) | hxFu)
    · exact hS_frob x hx
    · obtain ⟨col, rfl⟩ := hxu
      exact hu_mem col
    · obtain ⟨row, rfl⟩ := hxFu
      exact hFu_mem row
  exact hsub (hD.gen y)


/-- Chosen inputs of the reduced blocks, embedded as original block graph coordinates. -/
noncomputable def reducedInputs (B : Blocks) {C : Type*} [Field C]
    [Algebra (RatFunc Fq) C]
    (𝔭 : Ideal (MvPowerSeries (Fin B.totalInputs) C)) [𝔭.IsPrime]
    (π : (i : Fin B.num) → Fin (blockRank (Fq := Fq) B 𝔭 i) → Fin (B.width i)) :
    Fin (reducedBlocks (Fq := Fq) B 𝔭).totalInputs →
      FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭) :=
  fun col =>
    graphBlock (Fq := Fq) B 𝔭
      (Sum.inl (reducedInputIdxMap (Fq := Fq) B 𝔭 π
        (((reducedBlocks (Fq := Fq) B 𝔭).inputEquiv).symm col)))

noncomputable def reducedOutputs (B : Blocks) {C : Type*} [Field C]
    [Algebra (RatFunc Fq) C]
    (𝔭 : Ideal (MvPowerSeries (Fin B.totalInputs) C)) [𝔭.IsPrime]
    (π : (i : Fin B.num) → Fin (blockRank (Fq := Fq) B 𝔭 i) → Fin (B.width i)) :
    Fin (reducedBlocks (Fq := Fq) B 𝔭).totalOutputs →
      FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭) :=
  fun row =>
    graphBlock (Fq := Fq) B 𝔭
      (Sum.inr (reducedOutputIdxMap (Fq := Fq) B 𝔭 π
        (((reducedBlocks (Fq := Fq) B 𝔭).outputEquiv).symm row)))


/-- Weighted sum over all columns of a `blockOp` row reduces to the matched-column term. -/
private lemma sum_blockOp_coeff_eq {C L : Type*} [Field C] [Algebra (RatFunc Fq) C]
    [Field L] [Algebra C L] (B : Blocks) (p : ℕ) (row : Fin B.totalOutputs) (t : ℕ)
    (w : Fin B.totalInputs → L) :
    (∑ col : Fin B.totalInputs,
        algebraMap C L ((blockOp (Fq := Fq) B C p row col).coeff t) * w col ^ (p ^ t)) =
      algebraMap C L
          ((expRankOp (Fq := Fq) C p (B.rank ((B.outputEquiv).symm row).1)
            ((B.outputEquiv).symm row).2.1).coeff t) *
        w (B.inputEquiv
          ⟨((B.outputEquiv).symm row).1, ((B.outputEquiv).symm row).2.2⟩) ^ (p ^ t) := by
  classical
  let o := (B.outputEquiv).symm row
  let col0 := B.inputEquiv (⟨o.1, o.2.2⟩ : Blocks.InputIdx B)
  rw [Finset.sum_eq_single col0]
  · rw [blockOp_row_matched (Fq := Fq) (C := C) B p row]
  · intro col _ hcol
    have hzero : blockOp (Fq := Fq) B C p row col = 0 := by
      apply blockOp_row_eq_zero (Fq := Fq) (C := C) B p row col
      exact hcol
    rw [hzero, SkewSeries.coeff_zero, map_zero, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_univ col0) hnot

/-- Chosen outputs of the reduced blocks, embedded as original block graph
coordinates. -/
theorem fieldData_reduced (B : Blocks) {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (p : ℕ) [Fact p.Prime] [CharP C p] (hp : p = ringChar Fq)
    (𝔭 : Ideal (MvPowerSeries (Fin B.totalInputs) C)) [𝔭.IsPrime]
    [CharP (FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)) p]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤
      ringKrullDim (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭))
    (w : (i : Fin B.num) → Fin (blockRank (Fq := Fq) B 𝔭 i) →
      FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭))
    (π : (i : Fin B.num) → Fin (blockRank (Fq := Fq) B 𝔭 i) → Fin (B.width i))
    (hπ : ∀ i, Function.Injective (π i))
    (hw : ∀ i j, w i j = graphBlock (Fq := Fq) B 𝔭 (Sum.inl ⟨i, π i j⟩))
    (hspan : ∀ i, Submodule.span (kBlock (Fq := Fq)
          (FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)) (B.rank i))
        (Set.range (w i)) =
      Submodule.span (kBlock (Fq := Fq)
          (FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)) (B.rank i))
        (Set.range (fun ν : Fin (B.width i) =>
          graphBlock (Fq := Fq) B 𝔭 (Sum.inl ⟨i, ν⟩)))) :
    FieldData (blockOp (Fq := Fq) (reducedBlocks (Fq := Fq) B 𝔭) C p)
      (FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭))
      (reducedInputs (Fq := Fq) B 𝔭 π) (reducedOutputs (Fq := Fq) B 𝔭 π) h := by
  classical
  let L := FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)
  let B' := reducedBlocks (Fq := Fq) B 𝔭
  let u : Fin B.totalInputs → L := fun col =>
    graphBlock (Fq := Fq) B 𝔭 (Sum.inl ((B.inputEquiv).symm col))
  let Fu : Fin B.totalOutputs → L := fun row =>
    graphBlock (Fq := Fq) B 𝔭 (Sum.inr ((B.outputEquiv).symm row))
  have hD0 : FieldData (blockOp (Fq := Fq) B C p) L u Fu h := by
    dsimp only [L, u, Fu]
    exact fieldData_block (Fq := Fq) B p hp 𝔭 h hh
  have hrangeIn : Set.range (reducedInputs (Fq := Fq) B 𝔭 π) =
      Set.range (fun a : Σ i : Fin B.num, Fin (blockRank (Fq := Fq) B 𝔭 i) =>
        w a.1 a.2) := by
    ext x
    constructor
    · rintro ⟨col, rfl⟩
      refine ⟨(reducedBlocks (Fq := Fq) B 𝔭).inputEquiv.symm col, ?_⟩
      dsimp only [reducedInputs, reducedInputIdxMap]
      exact hw _ _
    · rintro ⟨a, rfl⟩
      refine ⟨(reducedBlocks (Fq := Fq) B 𝔭).inputEquiv a, ?_⟩
      dsimp only [reducedInputs, reducedInputIdxMap]
      rw [Equiv.symm_apply_apply]
      exact (hw a.1 a.2).symm
  have hrangeOut : Set.range (reducedOutputs (Fq := Fq) B 𝔭 π) =
      Set.range (fun o : Σ i : Fin B.num,
          Fin (B.order i + 1) × Fin (blockRank (Fq := Fq) B 𝔭 i) =>
        graphBlock (Fq := Fq) B 𝔭 (Sum.inr ⟨o.1, o.2.1, π o.1 o.2.2⟩)) := by
    ext x
    constructor
    · rintro ⟨row, rfl⟩
      refine ⟨(reducedBlocks (Fq := Fq) B 𝔭).outputEquiv.symm row, ?_⟩
      dsimp only [reducedOutputs, reducedOutputIdxMap]
    · rintro ⟨a, rfl⟩
      refine ⟨(reducedBlocks (Fq := Fq) B 𝔭).outputEquiv a, ?_⟩
      dsimp only [reducedOutputs, reducedOutputIdxMap]
      rw [Equiv.symm_apply_apply]
  have hgen := fieldData_gen_reduced_of_chosen (Fq := Fq) B p 𝔭 u Fu h hD0
    (fun col => rfl) w π hπ hw hspan
  refine ⟨hD0.pdeg, hD0.pinf, ?_, ?_⟩
  · intro y
    have hy := hgen y
    rw [← hrangeIn, ← hrangeOut] at hy
    exact hy
  · intro row' b
    let o' := (B'.outputEquiv).symm row'
    let row := reducedOutputFinMap (Fq := Fq) B 𝔭 π row'
    obtain ⟨z, hz⟩ := hD0.compat row b
    refine ⟨z, ?_⟩
    have hFu_eq : reducedOutputs (Fq := Fq) B 𝔭 π row' = Fu row := by
      dsimp only [reducedOutputs, Fu, row, reducedOutputFinMap]
      simp only [Equiv.symm_apply_apply]
    have hsum_eq :
        (∑ col' : Fin B'.totalInputs, ∑ t ∈ Finset.range b,
            algebraMap C L ((blockOp (Fq := Fq) B' C p row' col').coeff t) *
              (reducedInputs (Fq := Fq) B 𝔭 π col') ^ (p ^ t)) =
          ∑ col : Fin B.totalInputs, ∑ t ∈ Finset.range b,
            algebraMap C L ((blockOp (Fq := Fq) B C p row col).coeff t) *
              u col ^ (p ^ t) := by
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [sum_blockOp_coeff_eq (Fq := Fq) (C := C) (L := L) B' p row' t
            (reducedInputs (Fq := Fq) B 𝔭 π),
          sum_blockOp_coeff_eq (Fq := Fq) (C := C) (L := L) B p row t u]
      -- need matched term equality
      have hrow_o : (B.outputEquiv).symm row = reducedOutputIdxMap (Fq := Fq) B 𝔭 π o' := by
        dsimp only [row, reducedOutputFinMap, o']
        rw [Equiv.symm_apply_apply]
      have hcol_in : reducedInputFinMap (Fq := Fq) B 𝔭 π
          (B'.inputEquiv (⟨o'.1, o'.2.2⟩ : Blocks.InputIdx B')) =
            B.inputEquiv (⟨((reducedOutputIdxMap (Fq := Fq) B 𝔭 π o')).1,
              ((reducedOutputIdxMap (Fq := Fq) B 𝔭 π o')).2.2⟩ : Blocks.InputIdx B) := by
        have hsig : (reducedBlocks (Fq := Fq) B 𝔭).inputEquiv.symm
            ((reducedBlocks (Fq := Fq) B 𝔭).inputEquiv
              (⟨o'.1, o'.2.2⟩ : Blocks.InputIdx (reducedBlocks (Fq := Fq) B 𝔭))) =
            ⟨o'.1, o'.2.2⟩ := Equiv.symm_apply_apply _ _
        dsimp only [reducedInputFinMap, reducedOutputIdxMap, reducedInputIdxMap]
        rw [hsig]
      have hmatched : reducedInputs (Fq := Fq) B 𝔭 π
          (B'.inputEquiv (⟨o'.1, o'.2.2⟩ : Blocks.InputIdx B')) =
          u (B.inputEquiv (⟨((reducedOutputIdxMap (Fq := Fq) B 𝔭 π o')).1,
            ((reducedOutputIdxMap (Fq := Fq) B 𝔭 π o')).2.2⟩ : Blocks.InputIdx B)) := by
        have hsig : (reducedBlocks (Fq := Fq) B 𝔭).inputEquiv.symm
            ((reducedBlocks (Fq := Fq) B 𝔭).inputEquiv
              (⟨o'.1, o'.2.2⟩ : Blocks.InputIdx (reducedBlocks (Fq := Fq) B 𝔭))) =
            ⟨o'.1, o'.2.2⟩ := Equiv.symm_apply_apply _ _
        dsimp only [reducedInputs, u, reducedOutputIdxMap, reducedInputIdxMap]
        rw [hsig]
        simp only [Equiv.symm_apply_apply]
      rw [hrow_o, hmatched]
      dsimp only [reducedOutputIdxMap, o', B']
    rw [hFu_eq, hsum_eq]
    exact hz

end CarlitzAxSchanuel

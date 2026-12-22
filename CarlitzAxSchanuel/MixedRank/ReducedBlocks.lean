module

public import CarlitzAxSchanuel.MixedRank.Operator

@[expose] public section

set_option warningAsError false

/-!
# Reduced blocks and coordinate maps
-/

namespace CarlitzAxSchanuel

open Polynomial

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- The reduced blocks `B′` have the same ranks and derivative orders as `B`, with
block widths equal to the input block ranks `blockRank (Fq := Fq) B 𝔭 i`. -/
noncomputable abbrev reducedBlocks (B : Blocks) {C : Type*} [Field C]
    [Algebra (RatFunc Fq) C]
    (𝔭 : Ideal (MvPowerSeries (Fin B.totalInputs) C)) [𝔭.IsPrime] : Blocks where
  num := B.num
  num_pos := B.num_pos
  rank := B.rank
  rank_pos := B.rank_pos
  rank_injective := B.rank_injective
  width := fun i => blockRank (Fq := Fq) B 𝔭 i
  order := B.order

@[simp] theorem reducedBlocks_num (B : Blocks) {C : Type*} [Field C]
    [Algebra (RatFunc Fq) C]
    (𝔭 : Ideal (MvPowerSeries (Fin B.totalInputs) C)) [𝔭.IsPrime] :
    (reducedBlocks (Fq := Fq) B 𝔭).num = B.num := rfl

@[simp] theorem reducedBlocks_rank (B : Blocks) {C : Type*} [Field C]
    [Algebra (RatFunc Fq) C]
    (𝔭 : Ideal (MvPowerSeries (Fin B.totalInputs) C)) [𝔭.IsPrime] :
    (reducedBlocks (Fq := Fq) B 𝔭).rank = B.rank := rfl

@[simp] theorem reducedBlocks_width (B : Blocks) {C : Type*} [Field C]
    [Algebra (RatFunc Fq) C]
    (𝔭 : Ideal (MvPowerSeries (Fin B.totalInputs) C)) [𝔭.IsPrime] :
    (reducedBlocks (Fq := Fq) B 𝔭).width =
      fun i => blockRank (Fq := Fq) B 𝔭 i := rfl

@[simp] theorem reducedBlocks_order (B : Blocks) {C : Type*} [Field C]
    [Algebra (RatFunc Fq) C]
    (𝔭 : Ideal (MvPowerSeries (Fin B.totalInputs) C)) [𝔭.IsPrime] :
    (reducedBlocks (Fq := Fq) B 𝔭).order = B.order := rfl

/-- Total input count of the reduced blocks. -/
theorem totalInputs_reduced (B : Blocks) {C : Type*} [Field C]
    [Algebra (RatFunc Fq) C]
    (𝔭 : Ideal (MvPowerSeries (Fin B.totalInputs) C)) [𝔭.IsPrime] :
    (reducedBlocks (Fq := Fq) B 𝔭).totalInputs =
      ∑ i : Fin B.num, blockRank (Fq := Fq) B 𝔭 i :=
  rfl

/-- Total output count of the reduced blocks. -/
theorem totalOutputs_reduced (B : Blocks) {C : Type*} [Field C]
    [Algebra (RatFunc Fq) C]
    (𝔭 : Ideal (MvPowerSeries (Fin B.totalInputs) C)) [𝔭.IsPrime] :
    (reducedBlocks (Fq := Fq) B 𝔭).totalOutputs =
      ∑ i : Fin B.num, (B.order i + 1) * blockRank (Fq := Fq) B 𝔭 i :=
  rfl

/-- Coordinate map on input indices induced by chosen basis maps `π`. -/
def reducedInputIdxMap (B : Blocks)
    {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (𝔭 : Ideal (MvPowerSeries (Fin B.totalInputs) C)) [𝔭.IsPrime]
    (π : (i : Fin B.num) → Fin (blockRank (Fq := Fq) B 𝔭 i) → Fin (B.width i)) :
    Blocks.InputIdx (reducedBlocks (Fq := Fq) B 𝔭) → Blocks.InputIdx B :=
  fun a => ⟨a.1, π a.1 a.2⟩

theorem reducedInputIdxMap_injective (B : Blocks)
    {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (𝔭 : Ideal (MvPowerSeries (Fin B.totalInputs) C)) [𝔭.IsPrime]
    (π : (i : Fin B.num) → Fin (blockRank (Fq := Fq) B 𝔭 i) → Fin (B.width i))
    (hπ : ∀ i, Function.Injective (π i)) :
    Function.Injective (reducedInputIdxMap (Fq := Fq) B 𝔭 π) := by
  rintro ⟨i, ρ⟩ ⟨i', ρ'⟩ h
  change (⟨i, π i ρ⟩ : Blocks.InputIdx B) = ⟨i', π i' ρ'⟩ at h
  have hi : i = i' := congrArg Sigma.fst h
  subst hi
  have hρ : π i ρ = π i ρ' := eq_of_heq ((Sigma.ext_iff.mp h).2)
  have : ρ = ρ' := hπ i hρ
  subst this
  rfl

/-- Coordinate map on output indices induced by chosen basis maps `π`. -/
def reducedOutputIdxMap (B : Blocks)
    {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (𝔭 : Ideal (MvPowerSeries (Fin B.totalInputs) C)) [𝔭.IsPrime]
    (π : (i : Fin B.num) → Fin (blockRank (Fq := Fq) B 𝔭 i) → Fin (B.width i)) :
    Blocks.OutputIdx (reducedBlocks (Fq := Fq) B 𝔭) → Blocks.OutputIdx B :=
  fun o => ⟨o.1, o.2.1, π o.1 o.2.2⟩

theorem reducedOutputIdxMap_injective (B : Blocks)
    {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (𝔭 : Ideal (MvPowerSeries (Fin B.totalInputs) C)) [𝔭.IsPrime]
    (π : (i : Fin B.num) → Fin (blockRank (Fq := Fq) B 𝔭 i) → Fin (B.width i))
    (hπ : ∀ i, Function.Injective (π i)) :
    Function.Injective (reducedOutputIdxMap (Fq := Fq) B 𝔭 π) := by
  rintro ⟨i, j, ρ⟩ ⟨i', j', ρ'⟩ h
  change (⟨i, (j, π i ρ)⟩ : Blocks.OutputIdx B) = ⟨i', (j', π i' ρ')⟩ at h
  have hi : i = i' := congrArg Sigma.fst h
  subst hi
  have hpair : (j, π i ρ) = (j', π i ρ') := eq_of_heq ((Sigma.ext_iff.mp h).2)
  have hj : j = j' := congrArg Prod.fst hpair
  subst hj
  have hρ : π i ρ = π i ρ' := congrArg Prod.snd hpair
  have : ρ = ρ' := hπ i hρ
  subst this
  rfl

/-- Induced injective map on the `Fin`-indexed input coordinates. -/
noncomputable def reducedInputFinMap (B : Blocks)
    {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (𝔭 : Ideal (MvPowerSeries (Fin B.totalInputs) C)) [𝔭.IsPrime]
    (π : (i : Fin B.num) → Fin (blockRank (Fq := Fq) B 𝔭 i) → Fin (B.width i)) :
    Fin (reducedBlocks (Fq := Fq) B 𝔭).totalInputs → Fin B.totalInputs :=
  fun col =>
    B.inputEquiv
      (reducedInputIdxMap (Fq := Fq) B 𝔭 π
        ((reducedBlocks (Fq := Fq) B 𝔭).inputEquiv.symm col))

theorem reducedInputFinMap_injective (B : Blocks)
    {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (𝔭 : Ideal (MvPowerSeries (Fin B.totalInputs) C)) [𝔭.IsPrime]
    (π : (i : Fin B.num) → Fin (blockRank (Fq := Fq) B 𝔭 i) → Fin (B.width i))
    (hπ : ∀ i, Function.Injective (π i)) :
    Function.Injective (reducedInputFinMap (Fq := Fq) B 𝔭 π) := by
  intro a b hab
  let B' := reducedBlocks (Fq := Fq) B 𝔭
  have h1 := B.inputEquiv.injective hab
  have h2 := reducedInputIdxMap_injective (Fq := Fq) B 𝔭 π hπ h1
  have hsymm : B'.inputEquiv.symm a = B'.inputEquiv.symm b := h2
  calc a = B'.inputEquiv (B'.inputEquiv.symm a) := (B'.inputEquiv.apply_symm_apply a).symm
    _ = B'.inputEquiv (B'.inputEquiv.symm b) := by rw [hsymm]
    _ = b := B'.inputEquiv.apply_symm_apply b

/-- Induced injective map on the `Fin`-indexed output coordinates. -/
noncomputable def reducedOutputFinMap (B : Blocks)
    {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (𝔭 : Ideal (MvPowerSeries (Fin B.totalInputs) C)) [𝔭.IsPrime]
    (π : (i : Fin B.num) → Fin (blockRank (Fq := Fq) B 𝔭 i) → Fin (B.width i)) :
    Fin (reducedBlocks (Fq := Fq) B 𝔭).totalOutputs → Fin B.totalOutputs :=
  fun row =>
    B.outputEquiv
      (reducedOutputIdxMap (Fq := Fq) B 𝔭 π
        ((reducedBlocks (Fq := Fq) B 𝔭).outputEquiv.symm row))

theorem reducedOutputFinMap_injective (B : Blocks)
    {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (𝔭 : Ideal (MvPowerSeries (Fin B.totalInputs) C)) [𝔭.IsPrime]
    (π : (i : Fin B.num) → Fin (blockRank (Fq := Fq) B 𝔭 i) → Fin (B.width i))
    (hπ : ∀ i, Function.Injective (π i)) :
    Function.Injective (reducedOutputFinMap (Fq := Fq) B 𝔭 π) := by
  intro a b hab
  let B' := reducedBlocks (Fq := Fq) B 𝔭
  have h1 := B.outputEquiv.injective hab
  have h2 := reducedOutputIdxMap_injective (Fq := Fq) B 𝔭 π hπ h1
  have hsymm : B'.outputEquiv.symm a = B'.outputEquiv.symm b := h2
  calc a = B'.outputEquiv (B'.outputEquiv.symm a) := (B'.outputEquiv.apply_symm_apply a).symm
    _ = B'.outputEquiv (B'.outputEquiv.symm b) := by rw [hsymm]
    _ = b := B'.outputEquiv.apply_symm_apply b

end CarlitzAxSchanuel

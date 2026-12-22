module

public import CarlitzAxSchanuel.MixedRank.ReducedFieldData
public import CarlitzAxSchanuel.MixedRank.ReducedBlocks
public import CarlitzAxSchanuel.MixedRank.BlockApi

@[expose] public section

set_option warningAsError false

/-!
# Reduced theorem B subset
-/

namespace CarlitzAxSchanuel

open Polynomial

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- Value in `L` of a graph coordinate of the reduced blocks, via the chosen basis maps `π`. -/
noncomputable def reducedGraphValue (B : Blocks) {C : Type*} [Field C]
    [Algebra (RatFunc Fq) C]
    (𝔭 : Ideal (MvPowerSeries (Fin B.totalInputs) C)) [𝔭.IsPrime]
    (π : (i : Fin B.num) → Fin (blockRank (Fq := Fq) B 𝔭 i) → Fin (B.width i)) :
    (Blocks.InputIdx (reducedBlocks (Fq := Fq) B 𝔭) ⊕
      Blocks.OutputIdx (reducedBlocks (Fq := Fq) B 𝔭)) →
    FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)
  | Sum.inl a => graphBlock (Fq := Fq) B 𝔭
      (Sum.inl (reducedInputIdxMap (Fq := Fq) B 𝔭 π a))
  | Sum.inr o => graphBlock (Fq := Fq) B 𝔭
      (Sum.inr (reducedOutputIdxMap (Fq := Fq) B 𝔭 π o))

/-- Freeness for the reduced blocks: no nonzero block-supported `kBlock`-row evaluates to a
constant in `C`. -/
private lemma reduced_free_of_chosen (B : Blocks) {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (𝔭 : Ideal (MvPowerSeries (Fin B.totalInputs) C)) [𝔭.IsPrime]
    (w : (i : Fin B.num) → Fin (blockRank (Fq := Fq) B 𝔭 i) →
      FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭))
    (π : (i : Fin B.num) → Fin (blockRank (Fq := Fq) B 𝔭 i) → Fin (B.width i))
    (hπ : ∀ i, Function.Injective (π i))
    (hw : ∀ i j, w i j = graphBlock (Fq := Fq) B 𝔭 (Sum.inl ⟨i, π i j⟩))
    (hlin : ∀ i, LinearIndependent (kBlock (Fq := Fq)
      (FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)) (B.rank i)) (w i))
    (hspan : ∀ i, Submodule.span (kBlock (Fq := Fq)
          (FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)) (B.rank i))
        (Set.range (w i)) =
      Submodule.span (kBlock (Fq := Fq)
          (FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)) (B.rank i))
        (Set.range (fun ν : Fin (B.width i) =>
          graphBlock (Fq := Fq) B 𝔭 (Sum.inl ⟨i, ν⟩)))) :
    ∀ c ∈ blockRows (Fq := Fq) (reducedBlocks (Fq := Fq) B 𝔭) C,
      ∑ col' : Fin (reducedBlocks (Fq := Fq) B 𝔭).totalInputs,
        algebraMap C (FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)) (c col') *
          reducedInputs (Fq := Fq) B 𝔭 π col' ∉
        Set.range (algebraMap C
          (FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭))) := by
  classical
  let B' := reducedBlocks (Fq := Fq) B 𝔭
  let S := MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭
  let L := FractionRing S
  haveI : IsDomain S := Ideal.Quotient.isDomain 𝔭
  intro c hc
  rintro ⟨d, hd⟩
  obtain ⟨hc_ne, i, hi⟩ := hc
  let M := MvPowerSeries (Fin B.totalInputs) C
  let varIdx : Blocks.InputIdx B' → Fin B.totalInputs := fun a =>
    B.inputEquiv (reducedInputIdxMap (Fq := Fq) B 𝔭 π a)
  have hsum_a :
      (∑ a : Blocks.InputIdx B',
        algebraMap C L (c (B'.inputEquiv a)) *
          graphBlock (Fq := Fq) B 𝔭 (Sum.inl (reducedInputIdxMap (Fq := Fq) B 𝔭 π a))) =
      ∑ col' : Fin B'.totalInputs,
        algebraMap C L (c col') * reducedInputs (Fq := Fq) B 𝔭 π col' := by
    rw [← Equiv.sum_comp B'.inputEquiv (fun col' : Fin B'.totalInputs =>
      algebraMap C L (c col') * reducedInputs (Fq := Fq) B 𝔭 π col')]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [B']
    simp only [reducedInputs, Equiv.symm_apply_apply]
  have hmapC : ∀ x : C, algebraMap M L (MvPowerSeries.C x) = algebraMap C L x := by
    intro x
    rw [IsScalarTower.algebraMap_apply C M L x]
    congr 1
  have hmapX : ∀ a : Blocks.InputIdx B',
      algebraMap M L (MvPowerSeries.X (varIdx a)) =
        graphBlock (Fq := Fq) B 𝔭
          (Sum.inl (reducedInputIdxMap (Fq := Fq) B 𝔭 π a)) := by
    intro a
    simp only [graphBlock, xBlock, varIdx]
    exact (IsScalarTower.algebraMap_apply M S L
      (MvPowerSeries.X (B.inputEquiv (reducedInputIdxMap (Fq := Fq) B 𝔭 π a)))).symm
  let P : M :=
    ∑ a : Blocks.InputIdx B',
      MvPowerSeries.C (c (B'.inputEquiv a)) * MvPowerSeries.X (varIdx a) -
    MvPowerSeries.C d
  have himg : algebraMap M L P =
      (∑ a : Blocks.InputIdx B',
        algebraMap C L (c (B'.inputEquiv a)) *
          graphBlock (Fq := Fq) B 𝔭
            (Sum.inl (reducedInputIdxMap (Fq := Fq) B 𝔭 π a))) - algebraMap C L d := by
    simp only [P, map_sub, map_sum, map_mul, hmapC]
    rfl
  have hsum_eq : (∑ a : Blocks.InputIdx B',
      algebraMap C L (c (B'.inputEquiv a)) *
        graphBlock (Fq := Fq) B 𝔭
          (Sum.inl (reducedInputIdxMap (Fq := Fq) B 𝔭 π a))) = algebraMap C L d := by
    rw [hsum_a]
    exact hd.symm
  have hPzero : algebraMap M L P = 0 := by
    rw [himg, hsum_eq, sub_self]
  have hPmem : P ∈ 𝔭 := by
    have hq : Ideal.Quotient.mk 𝔭 P = 0 := by
      apply IsFractionRing.injective S L
      rw [map_zero]
      have h := IsScalarTower.algebraMap_apply M S L P
      exact h.symm.trans hPzero
    exact (Ideal.Quotient.eq_zero_iff_mem.mp hq)
  by_cases hd0 : d = 0
  · have hsum0 :
        (∑ col' : Fin B'.totalInputs,
          algebraMap C L (c col') * reducedInputs (Fq := Fq) B 𝔭 π col') = 0 := by
      have hdz : algebraMap C L d = 0 := by rw [hd0, map_zero]
      rw [← hsum_a]
      exact hsum_eq.trans hdz
    have hsum_sigma :
        (∑ a : Blocks.InputIdx B',
          algebraMap C L (c (B'.inputEquiv a)) *
            graphBlock (Fq := Fq) B 𝔭
              (Sum.inl (reducedInputIdxMap (Fq := Fq) B 𝔭 π a))) =
        ∑ k : Fin B.num, ∑ ν : Fin (B'.width k),
          algebraMap C L (c (B'.inputEquiv ⟨k, ν⟩)) *
            graphBlock (Fq := Fq) B 𝔭
              (Sum.inl (reducedInputIdxMap (Fq := Fq) B 𝔭 π ⟨k, ν⟩)) := by
      rw [Fintype.sum_sigma]
    have hsumV :
        (∑ ν : Fin (B'.width i),
          algebraMap C L (c (B'.inputEquiv ⟨i, ν⟩)) * w i ν) = 0 := by
      have h0 := hsum0
      rw [← hsum_a, hsum_sigma] at h0
      rw [Finset.sum_eq_single i] at h0
      · have hrewrite : (∑ ν : Fin (B'.width i),
            algebraMap C L (c (B'.inputEquiv ⟨i, ν⟩)) *
              graphBlock (Fq := Fq) B 𝔭
                (Sum.inl (reducedInputIdxMap (Fq := Fq) B 𝔭 π ⟨i, ν⟩))) =
            ∑ ν : Fin (B'.width i),
              algebraMap C L (c (B'.inputEquiv ⟨i, ν⟩)) * w i ν := by
          refine Finset.sum_congr rfl fun ν _ => ?_
          dsimp only [reducedInputIdxMap]
          rw [← hw i ν]
        rw [← hrewrite]
        exact h0
      · intro k _ hki
        refine Finset.sum_eq_zero fun ν _ => ?_
        have hz : c (B'.inputEquiv ⟨k, ν⟩) = 0 := (hi ⟨k, ν⟩).1 hki
        simp [hz]
      · intro hnot
        exact absurd (Finset.mem_univ i) hnot
    let k : Subfield L := kBlock (Fq := Fq) L (B.rank i)
    have hr : 0 < B.rank i := B.rank_pos i
    have himgk := kBlock_image_eq (Fq := Fq) (C := C) (L := L) (B.rank i) hr
    let coeff : Fin (B'.width i) → L := fun ν =>
      algebraMap C L (c (B'.inputEquiv ⟨i, ν⟩))
    have hcoeff_mem : ∀ ν, coeff ν ∈ k := by
      intro ν
      have hmem : c (B'.inputEquiv ⟨i, ν⟩) ∈ kBlock (Fq := Fq) C (B.rank i) :=
        (hi ⟨i, ν⟩).2 rfl
      have hmem' : coeff ν ∈ (kBlock (Fq := Fq) C (B.rank i)).map (algebraMap C L) := by
        exact Subfield.mem_map.mpr ⟨c (B'.inputEquiv ⟨i, ν⟩), hmem, rfl⟩
      rwa [himgk] at hmem'
    let g : Fin (B'.width i) → k := fun ν => ⟨coeff ν, hcoeff_mem ν⟩
    have hlin' : LinearIndependent (kBlock (Fq := Fq) L (B.rank i))
        (fun ν : Fin (B'.width i) => w i ν) := hlin i
    have hlinV : (∑ ν : Fin (B'.width i), g ν • w i ν) = 0 := by
      rw [← hsumV]
      refine Finset.sum_congr rfl fun ν _ => ?_
      change (g ν : L) * w i ν = algebraMap C L (c (B'.inputEquiv ⟨i, ν⟩)) * w i ν
      rfl
    have hzero : ∀ ν, g ν = 0 := by
      intro ν
      exact (Fintype.linearIndependent_iff.mp hlin') g hlinV ν
    have hca : ∀ a : Blocks.InputIdx B', c (B'.inputEquiv a) = 0 := by
      rintro ⟨k0, ν⟩
      by_cases hki : k0 = i
      · subst k0
        have hν := congrArg Subtype.val (hzero ν)
        change algebraMap C L (c (B'.inputEquiv ⟨i, ν⟩)) = 0 at hν
        exact (RingHom.injective (algebraMap C L) (by simpa using hν))
      · exact (hi ⟨k0, ν⟩).1 hki
    apply hc_ne
    funext col'
    rw [show col' = B'.inputEquiv (B'.inputEquiv.symm col') from
      (Equiv.apply_symm_apply _ _).symm]
    exact hca (B'.inputEquiv.symm col')
  · have hconst : MvPowerSeries.constantCoeff P = -d := by
      simp only [P, map_sub, map_sum, MvPowerSeries.constantCoeff_C]
      have hterms : ∀ a : Blocks.InputIdx B',
          MvPowerSeries.constantCoeff
            (MvPowerSeries.C (c (B'.inputEquiv a)) *
              MvPowerSeries.X (varIdx a)) = 0 := by
        intro a
        rw [map_mul, MvPowerSeries.constantCoeff_C, MvPowerSeries.constantCoeff_X, mul_zero]
      rw [Finset.sum_eq_zero (fun a _ => hterms a)]
      simp
    have hunit : IsUnit P := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff, hconst]
      exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hd0)
    exact (inferInstance : 𝔭.IsPrime).ne_top
      (Ideal.eq_top_of_isUnit_mem 𝔭 hPmem hunit)

set_option maxHeartbeats 600000

/-- Applying the forward criterion to the reduced blocks `B′` (using the reduced
`FieldData` of and reduced freeness) yields an algebraically independent subset of the
reduced graph of size `h + totalOutputs B′`. -/
theorem mixed_reduced_of_chosen (B : Blocks) {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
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
    (hlin : ∀ i, LinearIndependent (kBlock (Fq := Fq)
      (FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)) (B.rank i)) (w i))
    (hspan : ∀ i, Submodule.span (kBlock (Fq := Fq)
          (FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)) (B.rank i))
        (Set.range (w i)) =
      Submodule.span (kBlock (Fq := Fq)
          (FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)) (B.rank i))
        (Set.range (fun ν : Fin (B.width i) =>
          graphBlock (Fq := Fq) B 𝔭 (Sum.inl ⟨i, ν⟩))))
    (hR : RankCondition (blockOp (Fq := Fq) (reducedBlocks (Fq := Fq) B 𝔭) C p)
      (blockRows (Fq := Fq) (reducedBlocks (Fq := Fq) B 𝔭) C)) :
    ∃ s : Finset (Blocks.InputIdx (reducedBlocks (Fq := Fq) B 𝔭) ⊕
        Blocks.OutputIdx (reducedBlocks (Fq := Fq) B 𝔭)),
      s.card = h + (reducedBlocks (Fq := Fq) B 𝔭).totalOutputs ∧
      AlgebraicIndependent C (fun j : s => reducedGraphValue (Fq := Fq) B 𝔭 π j.1) := by
  classical
  let L := FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)
  let B' := reducedBlocks (Fq := Fq) B 𝔭
  have hD : FieldData (blockOp (Fq := Fq) B' C p) L
      (reducedInputs (Fq := Fq) B 𝔭 π) (reducedOutputs (Fq := Fq) B 𝔭 π) h :=
    fieldData_reduced (Fq := Fq) B p hp 𝔭 h hh w π hπ hw hspan
  have hfree := reduced_free_of_chosen (Fq := Fq) B 𝔭 w π hπ hw hlin hspan
  obtain ⟨s, hs, hind⟩ := forward_criterion (K := C) (p := p) hR hD hfree
  let e : (Blocks.InputIdx B' ⊕ Blocks.OutputIdx B') ≃
      (Fin B'.totalInputs ⊕ Fin B'.totalOutputs) :=
    Equiv.sumCongr B'.inputEquiv B'.outputEquiv
  refine ⟨s.map e.symm.toEmbedding, ?_, ?_⟩
  · rw [Finset.card_map]
    simpa [Nat.add_comm] using hs
  · let φ : ↥(s.map e.symm.toEmbedding) → ↥s := fun j =>
      ⟨e j.1, by
        have hj := j.2
        simp only [Finset.mem_map, Equiv.toEmbedding_apply] at hj
        obtain ⟨b, hb, hbj⟩ := hj
        have hjb : e.symm b = j.1 := hbj
        have hφval : e j.1 = b := by
          rw [← hjb, Equiv.apply_symm_apply]
        rw [hφval]
        exact hb⟩
    have hφ_inj : Function.Injective φ := by
      intro j1 j2 h
      apply Subtype.ext
      have := congrArg (fun x : ↥s => e.symm x.1) h
      simpa [φ] using this
    have hind' := hind.comp φ hφ_inj
    have hfun : (fun j : ↥(s.map e.symm.toEmbedding) =>
          reducedGraphValue (Fq := Fq) B 𝔭 π j.1) =
        (fun j : ↥(s.map e.symm.toEmbedding) =>
          Sum.elim (reducedInputs (Fq := Fq) B 𝔭 π)
            (reducedOutputs (Fq := Fq) B 𝔭 π) (φ j).1) := by
      funext j
      have hφj : (φ j).1 = e j.1 := rfl
      rw [hφj]
      rcases j with ⟨j, hj⟩
      rcases j with (a | o)
      · have he : e (Sum.inl a) = Sum.inl (B'.inputEquiv a) := rfl
        rw [he]
        change reducedGraphValue (Fq := Fq) B 𝔭 π (Sum.inl a) =
          reducedInputs (Fq := Fq) B 𝔭 π (B'.inputEquiv a)
        dsimp only [reducedGraphValue, reducedInputs, B']
        simp only [Equiv.symm_apply_apply]
      · have he : e (Sum.inr o) = Sum.inr (B'.outputEquiv o) := rfl
        rw [he]
        change reducedGraphValue (Fq := Fq) B 𝔭 π (Sum.inr o) =
          reducedOutputs (Fq := Fq) B 𝔭 π (B'.outputEquiv o)
        dsimp only [reducedGraphValue, reducedOutputs, B']
        simp only [Equiv.symm_apply_apply]
    rw [hfun]
    exact hind'


/-- General mixed-rank theorem: choose a `k_{r_i}`-basis in each block, apply
`mixed_reduced_of_chosen` to the reduced blocks, transport the independent subset back into
the original graph coordinates, and identify `totalOutputs B′` with
`∑ i, weight i * blockRank B 𝔭 i`. -/
theorem mixed_of_rankCondition (B : Blocks) {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (𝔭 : Ideal (MvPowerSeries (Fin B.totalInputs) C)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤
      ringKrullDim (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭))
    (hRC : ∀ (B' : Blocks) (p' : ℕ) [Fact p'.Prime] [CharP C p'],
      p' = ringChar Fq →
      RankCondition (blockOp (Fq := Fq) B' C p') (blockRows (Fq := Fq) B' C)) :
    ∃ s : Finset (Blocks.InputIdx B ⊕ Blocks.OutputIdx B),
      s.card = h + ∑ i : Fin B.num, B.weight i * blockRank (Fq := Fq) B 𝔭 i ∧
      AlgebraicIndependent C (fun j : s => graphBlock (Fq := Fq) B 𝔭 j.1) := by
  classical
  let p := ringChar Fq
  haveI : Fact p.Prime := ⟨CharP.char_is_prime Fq p⟩
  haveI : CharP C p :=
    charP_of_injective_ringHom ((algebraMap (RatFunc Fq) C).comp
      (algebraMap Fq (RatFunc Fq))).injective p
  let L := FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)
  haveI : CharP L p :=
    charP_of_injective_ringHom (algebraMap C L).injective p
  have hp : p = ringChar Fq := rfl
  let B' := reducedBlocks (Fq := Fq) B 𝔭
  have hchoice : ∀ i : Fin B.num,
      ∃ (w : Fin (blockRank (Fq := Fq) B 𝔭 i) → L)
        (π : Fin (blockRank (Fq := Fq) B 𝔭 i) → Fin (B.width i)),
        Function.Injective π ∧
        (∀ j, w j = graphBlock (Fq := Fq) B 𝔭 (Sum.inl ⟨i, π j⟩)) ∧
        LinearIndependent (kBlock (Fq := Fq) L (B.rank i)) w ∧
        Submodule.span (kBlock (Fq := Fq) L (B.rank i)) (Set.range w) =
          Submodule.span (kBlock (Fq := Fq) L (B.rank i))
            (Set.range (fun ν : Fin (B.width i) =>
              graphBlock (Fq := Fq) B 𝔭 (Sum.inl ⟨i, ν⟩))) := by
    intro i
    let k := kBlock (Fq := Fq) L (B.rank i)
    let v : Fin (B.width i) → L := fun ν => graphBlock (Fq := Fq) B 𝔭 (Sum.inl ⟨i, ν⟩)
    obtain ⟨w, π, hπ, hw, hlin, hspan⟩ :=
      exists_linearIndependent_subfamily_span_eq (K := k) (L := L) v
    exact ⟨w, π, hπ, hw, hlin, hspan⟩
  choose w π hπ hw hlin hspan using hchoice
  obtain ⟨s', hs', hind'⟩ :=
    mixed_reduced_of_chosen (Fq := Fq) B p hp 𝔭 h hh w π hπ hw hlin hspan
      (hRC B' p hp)
  let origMap : (Blocks.InputIdx B' ⊕ Blocks.OutputIdx B') →
      (Blocks.InputIdx B ⊕ Blocks.OutputIdx B) :=
    Sum.map (reducedInputIdxMap (Fq := Fq) B 𝔭 π)
      (reducedOutputIdxMap (Fq := Fq) B 𝔭 π)
  have hinj_in := reducedInputIdxMap_injective (Fq := Fq) B 𝔭 π hπ
  have hinj_out := reducedOutputIdxMap_injective (Fq := Fq) B 𝔭 π hπ
  have horig_inj : Function.Injective origMap := by
    rintro (a | a) (b | b) h
    · have h' : reducedInputIdxMap (Fq := Fq) B 𝔭 π a =
          reducedInputIdxMap (Fq := Fq) B 𝔭 π b := Sum.inl.inj h
      exact congrArg Sum.inl (hinj_in h')
    · exact absurd h (by simp [origMap])
    · exact absurd h (by simp [origMap])
    · have h' : reducedOutputIdxMap (Fq := Fq) B 𝔭 π a =
          reducedOutputIdxMap (Fq := Fq) B 𝔭 π b := Sum.inr.inj h
      exact congrArg Sum.inr (hinj_out h')
  let f : (Blocks.InputIdx B' ⊕ Blocks.OutputIdx B') ↪
      (Blocks.InputIdx B ⊕ Blocks.OutputIdx B) := ⟨origMap, horig_inj⟩
  refine ⟨s'.map f, ?_, ?_⟩
  · rw [Finset.card_map, hs', totalOutputs_reduced]
    rfl
  · let φ : ↥(s'.map f) → ↥s' := fun j =>
      ⟨Classical.choose (Finset.mem_map.mp j.2),
        (Classical.choose_spec (Finset.mem_map.mp j.2)).1⟩
    have hφ_spec : ∀ j : ↥(s'.map f), f (φ j).1 = j.1 := fun j =>
      (Classical.choose_spec (Finset.mem_map.mp j.2)).2
    have hφ_inj : Function.Injective φ := by
      intro j1 j2 h
      apply Subtype.ext
      have hsub := congrArg Subtype.val h
      calc j1.1 = f (φ j1).1 := (hφ_spec j1).symm
        _ = f (φ j2).1 := by rw [hsub]
        _ = j2.1 := hφ_spec j2
    have hind'' := hind'.comp φ hφ_inj
    have hred : ∀ a : Blocks.InputIdx B' ⊕ Blocks.OutputIdx B',
        reducedGraphValue (Fq := Fq) B 𝔭 π a = graphBlock (Fq := Fq) B 𝔭 (origMap a) := by
      rintro (a | o) <;> rfl
    have hfun : (fun j : ↥(s'.map f) => graphBlock (Fq := Fq) B 𝔭 j.1) =
        (fun j : ↥(s'.map f) =>
          reducedGraphValue (Fq := Fq) B 𝔭 π (φ j).1) := by
      funext j
      rw [hred (φ j).1]
      have hval : origMap (φ j).1 = j.1 := hφ_spec j
      rw [hval]
    rw [hfun]
    exact hind''

end CarlitzAxSchanuel

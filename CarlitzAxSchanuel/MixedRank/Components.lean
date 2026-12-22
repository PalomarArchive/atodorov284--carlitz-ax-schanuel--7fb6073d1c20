module

public import CarlitzAxSchanuel.MixedRank.Interfaces

@[expose] public section

set_option warningAsError false

/-!
# Assembly of the mixed-rank theorem from the rank condition
-/

namespace CarlitzAxSchanuel



variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- `theoremB_full` from the block rank condition: if the block operator satisfies
`RankCondition` with exceptional rows `blockRows`, then the graph of the blocks has
`h + totalOutputs` algebraically independent coordinates over `C`. -/
theorem mixed_of_linearIndependent_of_rankCondition
    (B : Blocks)
    {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (p : ℕ) [Fact p.Prime] [CharP C p] (hp : p = ringChar Fq)
    (hR : RankCondition (blockOp (Fq := Fq) B C p)
      (blockRows (Fq := Fq) B C))
    (𝔭 : Ideal (MvPowerSeries (Fin B.totalInputs) C)) [𝔭.IsPrime]
    (hx : ∀ i : Fin B.num,
      LinearIndependent (kBlock (Fq := Fq)
        (FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)) (B.rank i))
        (fun ν : Fin (B.width i) => graphBlock (Fq := Fq) B 𝔭 (Sum.inl ⟨i, ν⟩)))
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)) :
    ∃ s : Finset (Blocks.InputIdx B ⊕ Blocks.OutputIdx B),
      s.card = h + B.totalOutputs ∧
      AlgebraicIndependent C (fun j : s => graphBlock (Fq := Fq) B 𝔭 j.1) := by
  classical
  let S := MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭
  let L := FractionRing S
  haveI : IsDomain S := Ideal.Quotient.isDomain 𝔭
  haveI : CharP L p := charP_of_injective_ringHom (algebraMap C L).injective p
  have hfree := free_of_blockLinearIndependent (Fq := Fq) B 𝔭 hx
  obtain ⟨s, hs, hind⟩ := forward_criterion (K := C) (p := p)
    hR
    (fieldData_block (Fq := Fq) B p hp 𝔭 h hh)
    hfree
  let e : (Blocks.InputIdx B ⊕ Blocks.OutputIdx B) ≃
      (Fin B.totalInputs ⊕ Fin B.totalOutputs) :=
    Equiv.sumCongr B.inputEquiv B.outputEquiv
  refine ⟨s.map e.symm.toEmbedding, ?_, ?_⟩
  · rw [Finset.card_map, hs]
    omega
  · let φ : ↥(s.map e.symm.toEmbedding) → ↥s := fun j =>
      ⟨e j.1, by
        have hj := j.2
        simp only [Finset.mem_map, Equiv.toEmbedding_apply] at hj
        obtain ⟨b, hb, hbj⟩ := hj
        have hjb : e.symm b = j.1 := hbj
        rw [← hjb, Equiv.apply_symm_apply]
        exact hb⟩
    have hφ_inj : Function.Injective φ := by
      intro j1 j2 h
      apply Subtype.ext
      have := congrArg (fun x : ↥s => e.symm x.1) h
      simpa [φ] using this
    have hind' := hind.comp φ hφ_inj
    convert hind' using 2 with j
    have hφj : (φ j).1 = e j.1 := rfl
    rw [Function.comp_apply, hφj]
    rcases j with ⟨j, hj⟩
    rcases j with (i | o)
    · change graphBlock (Fq := Fq) B 𝔭 (Sum.inl i) =
        Sum.elim (fun col => algebraMap S L (xBlock B 𝔭 ((B.inputEquiv).symm col)))
          (fun row => algebraMap S L
            (outputBlock (Fq := Fq) B 𝔭 ((B.outputEquiv).symm row)))
          (e (Sum.inl i))
      rw [show e (Sum.inl i) = Sum.inl (B.inputEquiv i) by rfl]
      simp only [Sum.elim_inl]
      change algebraMap _ L (xBlock B 𝔭 i) =
        algebraMap _ L (xBlock B 𝔭 (B.inputEquiv.symm (B.inputEquiv i)))
      rw [Equiv.symm_apply_apply]
    · change graphBlock (Fq := Fq) B 𝔭 (Sum.inr o) =
        Sum.elim (fun col => algebraMap S L (xBlock B 𝔭 ((B.inputEquiv).symm col)))
          (fun row => algebraMap S L
            (outputBlock (Fq := Fq) B 𝔭 ((B.outputEquiv).symm row)))
          (e (Sum.inr o))
      rw [show e (Sum.inr o) = Sum.inr (B.outputEquiv o) by rfl]
      simp only [Sum.elim_inr]
      change algebraMap _ L (outputBlock (Fq := Fq) B 𝔭 o) =
        algebraMap _ L (outputBlock (Fq := Fq) B 𝔭 (B.outputEquiv.symm (B.outputEquiv o)))
      rw [Equiv.symm_apply_apply]

end CarlitzAxSchanuel

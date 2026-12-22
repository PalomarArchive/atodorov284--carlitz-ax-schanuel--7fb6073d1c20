module

public import CarlitzAxSchanuel.MixedRank.Operator
public import CarlitzAxSchanuel.MixedRank.FieldData
public import CarlitzAxSchanuel.Core.Forward

@[expose] public section

set_option warningAsError false

/-!
# Block interfaces

The abstract forward criterion `CarlitzAxSchanuel.forward_criterion` is already
generic in the operator matrix `F` and the exceptional row set `ℬ`. This file specializes its
inputs to the block operator `blockOp` and rows `blockRows`.
-/

namespace CarlitzAxSchanuel



variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]

/-- **FieldData for the block graph.** The formal family `S = C⟦X⟧/𝔭` with all inputs and all
outputs `E_{r_i,j}(x_{i,ν})` satisfies `FieldData` for `blockOp`; every requirement is inherited
from `fieldData_of_prime` (the tail of each `E_{r,j}` from `τ`-degree `b` on is a `p^b`-th
power because its coefficients are constants in `C`). -/
theorem fieldData_block (B : Blocks) (p : ℕ) [Fact p.Prime] [CharP C p]
    (hp : p = ringChar Fq)
    (𝔭 : Ideal (MvPowerSeries (Fin B.totalInputs) C)) [𝔭.IsPrime]
    [CharP (FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)) p]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤
      ringKrullDim (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)) :
    FieldData (blockOp (Fq := Fq) B C p)
      (FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭))
      (fun col : Fin B.totalInputs =>
        algebraMap _ _ (xBlock B 𝔭 ((B.inputEquiv).symm col)))
      (fun row : Fin B.totalOutputs =>
        algebraMap _ _ (outputBlock (Fq := Fq) B 𝔭 ((B.outputEquiv).symm row)))
      h := by
  classical
  haveI : IsDomain (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭) := Ideal.Quotient.isDomain 𝔭
  obtain ⟨h0, hh0⟩ := CarlitzAxSchanuel.Bridge.exists_ringKrullDim_eq_nat (C := C) 𝔭
  have hle : h ≤ h0 := by
    rw [hh0] at hh
    exact_mod_cast hh
  obtain ⟨φ, hinj, hfin⟩ :=
    CarlitzAxSchanuel.Bridge.exists_finite_injective_of_dim (C := C) 𝔭 h0 hh0
  refine ⟨⟨h0, hle,
    CarlitzAxSchanuel.Bridge.finrank_frobenius_of_finite p φ hinj hfin⟩, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨c, hc⟩ :=
      CarlitzAxSchanuel.Bridge.mem_range_of_forall_pow_of_finite p φ hinj hfin y hy
    exact ⟨c, hc.symm⟩
  · intro y
    obtain ⟨a, b, hb, hy⟩ := IsFractionRing.div_surjective
      (A := MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭) y
    have key : ∀ s : MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭,
        algebraMap _ (FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)) s ∈
          Subfield.closure
            (((frobenius (FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)) p).fieldRange :
                Set _) ∪
              Set.range (fun col : Fin B.totalInputs =>
                algebraMap _ _ (xBlock B 𝔭 ((B.inputEquiv).symm col))) ∪
              Set.range (fun row : Fin B.totalOutputs =>
                algebraMap _ _ (outputBlock (Fq := Fq) B 𝔭 ((B.outputEquiv).symm row)))) := by
      intro s
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective s
      obtain ⟨g, hg⟩ := CarlitzAxSchanuel.Bridge.exists_frobenius_decomposition (C := C) p f
      rw [hg, map_sum, map_sum]
      refine Subfield.sum_mem _ fun ε _ => ?_
      rw [map_mul, map_mul, map_pow, map_pow,
        CarlitzAxSchanuel.Bridge.monomial_eq_prod_X p ε]
      refine Subfield.mul_mem _ ?_ ?_
      · rw [map_prod, map_prod]
        simp only [map_pow]
        refine Subfield.prod_mem _ fun col _ => Subfield.pow_mem _ ?_ _
        exact Subfield.subset_closure
          (Or.inl (Or.inr ⟨col, by
            simp only [xBlock]
            rw [Equiv.apply_symm_apply]⟩))
      · exact Subfield.subset_closure (Or.inl (Or.inl ⟨_, rfl⟩))
    rw [← hy]
    exact Subfield.div_mem _ (key a) (key b)
  · intro row b
    haveI hcharFq : CharP Fq p := hp ▸ ringChar.charP Fq
    let L := FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)
    let ρ : MvPowerSeries (Fin B.totalInputs) C →+* L :=
      (algebraMap (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭) L).comp
        (Ideal.Quotient.mk 𝔭)
    let o := (B.outputEquiv).symm row
    let v := B.inputEquiv (⟨o.1, o.2.2⟩ : Blocks.InputIdx B)
    obtain ⟨z, hz⟩ := expXRank_sub_trunc_eq_pow_map (Fq := Fq) (C := C)
      (R := L) p (v := v) (r := B.rank o.1) (j := o.2.1) (b := b) ρ
    refine ⟨z, ?_⟩
    have hρC : ∀ c : C, ρ (algebraMap C (MvPowerSeries (Fin B.totalInputs) C) c) =
        algebraMap C L c := by
      intro c
      simp only [ρ, RingHom.comp_apply]
      rw [Ideal.Quotient.mk_algebraMap, ← IsScalarTower.algebraMap_apply]
    have hρX : ∀ col : Fin B.totalInputs,
        ρ (MvPowerSeries.X col) =
          algebraMap _ L (xBlock B 𝔭 ((B.inputEquiv).symm col)) := by
      intro col
      simp only [ρ, xBlock, RingHom.comp_apply]
      rw [Equiv.apply_symm_apply]
    have hFu : algebraMap _ L (outputBlock (Fq := Fq) B 𝔭 ((B.outputEquiv).symm row)) =
        ρ (expXRank (Fq := Fq) C v (B.rank o.1) o.2.1) := by
      rfl
    have hsum_eq : ∑ col : Fin B.totalInputs,
        ∑ t ∈ Finset.range b,
          algebraMap C L ((blockOp (Fq := Fq) B C p row col).coeff t) *
            (algebraMap _ L (xBlock B 𝔭 ((B.inputEquiv).symm col))) ^ (p ^ t) =
        ∑ t ∈ Finset.range b,
          ρ (algebraMap C (MvPowerSeries (Fin B.totalInputs) C)
              (algebraMap (RatFunc Fq) C
                (expRankCoeff (Fq := Fq) (B.rank o.1) o.2.1 (p ^ t))) *
            MvPowerSeries.X v ^ (p ^ t)) := by
      rw [Finset.sum_eq_single v]
      · refine Finset.sum_congr rfl fun t _ => ?_
        have hcoeff : (blockOp (Fq := Fq) B C p row v).coeff t =
            algebraMap (RatFunc Fq) C
              (expRankCoeff (Fq := Fq) (B.rank o.1) o.2.1 (p ^ t)) := by
          simp only [blockOp, Matrix.of_apply, v, o]
          rfl
        rw [hcoeff, map_mul, map_pow, hρC, hρX v]
      · intro col _ hne
        refine Finset.sum_eq_zero fun t _ => ?_
        have hne' : col ≠ B.inputEquiv (⟨o.1, o.2.2⟩ : Blocks.InputIdx B) := by
          simpa [v] using hne
        have hzero : (blockOp (Fq := Fq) B C p row col).coeff t = 0 := by
          simp only [blockOp, Matrix.of_apply]
          rw [if_neg hne']
          rfl
        rw [hzero]
        simp
      · intro hnot
        exact absurd (Finset.mem_univ v) hnot
    rw [hFu, hsum_eq]
    exact hz

/-- The algebra map `C → L` sends `kBlock C r` into `kBlock L r`. -/
private lemma kBlock_map_mem (L : Type*) [Field L] [Algebra (RatFunc Fq) L]
    [Algebra C L] [IsScalarTower (RatFunc Fq) C L] (r : ℕ) {x : C}
    (hx : x ∈ kBlock (Fq := Fq) C r) :
    algebraMap C L x ∈ kBlock (Fq := Fq) L r := by
  refine Subfield.closure_induction
    (s := Set.range (algebraMap (RatFunc Fq) C) ∪
      {y : C | y ^ (qRank (Fq := Fq) r) = y})
    (motive := fun x _ => algebraMap C L x ∈ kBlock (Fq := Fq) L r)
    ?_ ?_ ?_ ?_ ?_ ?_ hx
  · intro x hx
    rcases hx with ⟨z, rfl⟩ | hfix
    · rw [← IsScalarTower.algebraMap_apply (RatFunc Fq) C L z]
      exact Subfield.subset_closure (Or.inl ⟨z, rfl⟩)
    · apply Subfield.subset_closure
      right
      change x ^ (qRank (Fq := Fq) r) = x at hfix
      change (algebraMap C L x) ^ (qRank (Fq := Fq) r) = algebraMap C L x
      rw [← map_pow, hfix]
  · simp
  · intro x y hx hy hx' hy'
    rw [map_add]
    exact (kBlock (Fq := Fq) L r).add_mem hx' hy'
  · intro x hx hx'
    rw [map_neg]
    exact (kBlock (Fq := Fq) L r).neg_mem hx'
  · intro x hx hx'
    rw [map_inv₀]
    exact (kBlock (Fq := Fq) L r).inv_mem hx'
  · intro x y hx hy hx' hy'
    rw [map_mul]
    exact (kBlock (Fq := Fq) L r).mul_mem hx' hy'

/-- **Freeness of block-linear-independent inputs.** If every block's inputs are independent
over `k_{r_i}`, no nonzero block-supported `k_{r_i}`-row evaluates to a constant. -/
theorem free_of_blockLinearIndependent (B : Blocks)
    (𝔭 : Ideal (MvPowerSeries (Fin B.totalInputs) C)) [𝔭.IsPrime]
    (hx : ∀ i : Fin B.num,
      LinearIndependent (kBlock (Fq := Fq)
        (FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)) (B.rank i))
        (fun ν : Fin (B.width i) => graphBlock (Fq := Fq) B 𝔭 (Sum.inl ⟨i, ν⟩))) :
    ∀ c ∈ blockRows (Fq := Fq) B C,
      ∑ col : Fin B.totalInputs,
        algebraMap C (FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)) (c col) *
          graphBlock (Fq := Fq) B 𝔭
            (Sum.inl ((B.inputEquiv).symm col)) ∉
        Set.range (algebraMap C
          (FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭))) := by 
  classical
  let S := MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭
  let L := FractionRing S
  haveI : IsDomain S := Ideal.Quotient.isDomain 𝔭
  intro c hc
  rintro ⟨d, hd⟩
  obtain ⟨hc_ne, i, hi⟩ := hc
  let M := MvPowerSeries (Fin B.totalInputs) C
  -- rewrite sum over columns as sum over input indices
  have hsum_a :
      (∑ a : Blocks.InputIdx B,
        algebraMap C L (c (B.inputEquiv a)) *
          graphBlock (Fq := Fq) B 𝔭 (Sum.inl a)) =
      ∑ col : Fin B.totalInputs,
        algebraMap C L (c col) *
          graphBlock (Fq := Fq) B 𝔭 (Sum.inl ((B.inputEquiv).symm col)) := by
    rw [← Equiv.sum_comp (B.inputEquiv) (fun col : Fin B.totalInputs =>
      algebraMap C L (c col) *
        graphBlock (Fq := Fq) B 𝔭 (Sum.inl ((B.inputEquiv).symm col)))]
    simp [Equiv.symm_apply_apply]
  have hmapC : ∀ x : C, algebraMap M L (MvPowerSeries.C x) = algebraMap C L x := by
    intro x
    rw [IsScalarTower.algebraMap_apply C M L x]
    congr 1
  let P : M :=
    ∑ a : Blocks.InputIdx B,
      MvPowerSeries.C (c (B.inputEquiv a)) * MvPowerSeries.X (B.inputEquiv a) -
    MvPowerSeries.C d
  have himg : algebraMap M L P =
      (∑ a : Blocks.InputIdx B,
        algebraMap C L (c (B.inputEquiv a)) *
          graphBlock (Fq := Fq) B 𝔭 (Sum.inl a)) - algebraMap C L d := by
    simp only [P, map_sub, map_sum, map_mul, hmapC]
    rfl
  have hsum_eq : (∑ a : Blocks.InputIdx B,
      algebraMap C L (c (B.inputEquiv a)) *
        graphBlock (Fq := Fq) B 𝔭 (Sum.inl a)) = algebraMap C L d := by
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
  · -- homogeneous case: use linear independence
    have hsum0 : (∑ col : Fin B.totalInputs,
        algebraMap C L (c col) *
          graphBlock (Fq := Fq) B 𝔭 (Sum.inl ((B.inputEquiv).symm col))) = 0 := by
      have hdz : algebraMap C L d = 0 := by rw [hd0, map_zero]
      rw [← hsum_a]
      exact hsum_eq.trans hdz
    have hsum_sigma :
        (∑ a : Blocks.InputIdx B,
          algebraMap C L (c (B.inputEquiv a)) *
            graphBlock (Fq := Fq) B 𝔭 (Sum.inl a)) =
        ∑ k : Fin B.num, ∑ ν : Fin (B.width k),
          algebraMap C L (c (B.inputEquiv ⟨k, ν⟩)) *
            graphBlock (Fq := Fq) B 𝔭 (Sum.inl ⟨k, ν⟩) := by
      rw [Fintype.sum_sigma]
    have hsumV :
        (∑ ν : Fin (B.width i),
          algebraMap C L (c (B.inputEquiv ⟨i, ν⟩)) *
            graphBlock (Fq := Fq) B 𝔭 (Sum.inl ⟨i, ν⟩)) = 0 := by
      have h0 := hsum0
      rw [← hsum_a, hsum_sigma] at h0
      rw [Finset.sum_eq_single i] at h0
      · exact h0
      · intro k _ hki
        refine Finset.sum_eq_zero fun ν _ => ?_
        have hz : c (B.inputEquiv ⟨k, ν⟩) = 0 := (hi ⟨k, ν⟩).1 hki
        simp [hz]
      · intro hnot
        exact absurd (Finset.mem_univ i) hnot
    let k := kBlock (Fq := Fq) L (B.rank i)
    let coeff : Fin (B.width i) → L := fun ν =>
      algebraMap C L (c (B.inputEquiv ⟨i, ν⟩))
    have hcoeff_mem : ∀ ν, coeff ν ∈ k := by
      intro ν
      exact kBlock_map_mem (Fq := Fq) L (B.rank i)
        ((hi ⟨i, ν⟩).2 rfl)
    let g : Fin (B.width i) → k := fun ν => ⟨coeff ν, hcoeff_mem ν⟩
    have hlin : (∑ ν : Fin (B.width i), g ν • graphBlock (Fq := Fq) B 𝔭 (Sum.inl ⟨i, ν⟩)) = 0 := by
      rw [← hsumV]
      refine Finset.sum_congr rfl fun ν _ => ?_
      change (g ν : L) * graphBlock (Fq := Fq) B 𝔭 (Sum.inl ⟨i, ν⟩) =
        algebraMap C L (c (B.inputEquiv ⟨i, ν⟩)) * graphBlock (Fq := Fq) B 𝔭 (Sum.inl ⟨i, ν⟩)
      rfl
    have hzero : ∀ ν, g ν = 0 := by
      intro ν
      exact (Fintype.linearIndependent_iff.mp (hx i)) g hlin ν
    have hca : ∀ a : Blocks.InputIdx B, c (B.inputEquiv a) = 0 := by
      rintro ⟨k0, ν⟩
      by_cases hki : k0 = i
      · subst k0
        have hν := congrArg Subtype.val (hzero ν)
        change algebraMap C L (c (B.inputEquiv ⟨i, ν⟩)) = 0 at hν
        exact (RingHom.injective (algebraMap C L) (by simpa using hν))
      · exact (hi ⟨k0, ν⟩).1 hki
    apply hc_ne
    funext col
    rw [show col = B.inputEquiv (B.inputEquiv.symm col) from (Equiv.apply_symm_apply _ _).symm]
    exact hca (B.inputEquiv.symm col)
  · -- nonconstant constant case: P is a unit in the power series ring
    have hconst : MvPowerSeries.constantCoeff P = -d := by
      simp only [P, map_sub, map_sum, MvPowerSeries.constantCoeff_C]
      have hterms : ∀ a : Blocks.InputIdx B,
          MvPowerSeries.constantCoeff
            (MvPowerSeries.C (c (B.inputEquiv a)) *
              MvPowerSeries.X (B.inputEquiv a)) = 0 := by
        intro a
        rw [map_mul, MvPowerSeries.constantCoeff_C, MvPowerSeries.constantCoeff_X, mul_zero]
      rw [Finset.sum_eq_zero (fun a _ => hterms a)]
      simp
    have hunit : IsUnit P := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff, hconst]
      exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hd0)
    exact (inferInstance : 𝔭.IsPrime).ne_top
      (Ideal.eq_top_of_isUnit_mem 𝔭 hPmem hunit)

/- The unconditional block rank condition `carlitz_blockRankCondition` is stated and proved
in `CarlitzAxSchanuel.Unconditional` (the only module importing the function-field Chebotarev
theorem), to keep the worker library free of the Chebotarev/Tau Ceti imports. -/

end CarlitzAxSchanuel

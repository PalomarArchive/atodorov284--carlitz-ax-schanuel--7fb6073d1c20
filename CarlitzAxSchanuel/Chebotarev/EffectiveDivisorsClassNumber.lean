module

public import CarlitzAxSchanuel.Chebotarev.EffectiveDivisors

/-! # Eventual effective-divisor counts by class number and Riemann–Roch -/

@[expose] public section

open scoped Classical

namespace CarlitzAxSchanuel.Chebotarev

open TauCeti AlgebraicGeometry

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Under the large-degree Riemann–Roch hypothesis, the exponent of the effective-divisor count
in degree `n` may be written in natural-number subtraction form. -/
lemma toNat_add_one_sub_genus_eq {c : ℤ}
    (hc : ∀ D : Divisor k F, c ≤ Divisor.degree D →
      (Divisor.dim D : ℤ) = Divisor.degree D + 1 - (genus k F : ℤ))
    {n : ℕ} {D : Divisor k F} (hD : Divisor.degree D = (n : ℤ))
    (hlarge : c ≤ Divisor.degree D) :
    (Divisor.degree D + 1 - (genus k F : ℤ)).toNat = n + 1 - genus k F := by
  have hdim : (Divisor.dim D : ℤ) = (n : ℤ) + 1 - (genus k F : ℤ) := by
    have h := hc D hlarge; rwa [hD] at h
  have hnonneg : 0 ≤ (n : ℤ) + 1 - (genus k F : ℤ) := by
    rw [← hdim]; exact Int.natCast_nonneg _
  have hge : genus k F ≤ n + 1 := by omega
  have hnat : ((n + 1 - genus k F : ℕ) : ℤ) = (n : ℤ) + 1 - (genus k F : ℤ) := by
    rw [Nat.cast_sub hge]
    push_cast
    ring
  rw [hD, ← hnat, Int.toNat_natCast]

/-- **Eventual effective-divisor counts.** For a function field `F / k` over a finite exact
constant field, in every sufficiently large realizable degree `n` the number of effective
divisors of degree `n` equals the class number times
`∑_{i < n + 1 - g} |k|^i`; in a nonrealizable degree it is `0`. -/
theorem exists_forall_ncard_effectiveDivisors_degree (hF : IsFunctionField k F) [Finite k]
    (hex : IsIntegrallyClosedIn k F) :
    ∃ c : ℤ, ∀ n : ℕ, c ≤ (n : ℤ) →
      {A : Divisor k F | 0 ≤ A ∧ Divisor.degree A = (n : ℤ)}.ncard =
        if ∃ D : Divisor k F, Divisor.degree D = (n : ℤ) then
          Divisor.classNumber hF *
            ∑ i ∈ Finset.range (n + 1 - genus k F), Nat.card k ^ i
        else 0 := by
  classical
  obtain ⟨cRR, hcRR⟩ :=
    exists_forall_ncard_effectiveDivisors_linearlyEquivalent hF hex
  obtain ⟨cDim, hDim⟩ := exists_forall_dim_eq_degree_add_one_sub_genus hF hex
  refine ⟨max cRR cDim, fun n hn => ?_⟩
  by_cases hreal : ∃ D : Divisor k F, Divisor.degree D = (n : ℤ)
  · rw [ite_eq_left hreal]
    obtain ⟨D0, hD0⟩ := hreal
    set G := (Place.orderSystem hF).ClassGroup
    set dc := Divisor.degreeClass hF
    have hkerFin : Finite dc.ker := Divisor.finite_ker_degreeClass hF
    set Fib := {c : G // dc c = (n : ℤ)}
    have hFibFin : Finite Fib :=
      (Divisor.finite_preimage_degreeClass_singleton hF hkerFin (n : ℤ)).to_subtype
    have : Fintype Fib := Fintype.ofFinite Fib
    -- the cardinality of a nonempty degree fibre of the class map is the class number
    have hFibCard : Nat.card Fib = Divisor.classNumber hF := by
      let c0 : G := (Place.orderSystem hF).divisorClass D0
      have hc0 : dc c0 = (n : ℤ) := by
        rw [Divisor.degreeClass_divisorClass, hD0]
      have e1 : Fib ≃ {g : G // dc g = dc c0} :=
        Equiv.subtypeEquivRight (fun g => by rw [← hc0])
      have e2 : {g : G // dc g = dc c0} ≃ dc.ker :=
        (Equiv.subtypeEquivRight (fun g => by
          simp only [Set.mem_preimage, Set.mem_singleton_iff])).trans
          (dc.fiberEquivKer c0)
      rw [Nat.card_congr (e1.trans e2), Divisor.classNumber_def]
    -- the effective divisors of degree `n` are partitioned by their divisor class
    let T := {A : Divisor k F // 0 ≤ A ∧ Divisor.degree A = (n : ℤ)}
    let U (c : Fib) :=
      {A : Divisor k F // 0 ≤ A ∧ (Place.orderSystem hF).divisorClass A = c.1}
    have hBaseFin : Finite
        {D : Divisor k F // 0 ≤ D ∧ Divisor.degree D ≤ (n : ℤ)} :=
      (Divisor.finite_setOf_nonneg_degree_le hF n).to_subtype
    have hTFin : Finite T := by
      let f : T → {D : Divisor k F // 0 ≤ D ∧ Divisor.degree D ≤ (n : ℤ)} :=
        fun A => ⟨A.1, A.2.1, le_of_eq A.2.2⟩
      refine Finite.of_injective f ?_
      intro A B hAB
      exact Subtype.ext (congrArg (fun z : {D : Divisor k F //
        0 ≤ D ∧ Divisor.degree D ≤ (n : ℤ)} => z.1) hAB)
    let classOf : T → Fib := fun A =>
      ⟨(Place.orderSystem hF).divisorClass A.1, by
        rw [Divisor.degreeClass_divisorClass, A.2.2]⟩
    have hV : ∀ c : Fib,
        {A : T // classOf A = c} ≃ U c := fun c =>
      { toFun := fun A =>
          ⟨A.1.1, A.1.2.1, by
            exact congrArg Subtype.val A.2⟩
        invFun := fun A =>
          ⟨⟨A.1, A.2.1, by
              calc Divisor.degree A.1
                  = dc ((Place.orderSystem hF).divisorClass A.1) :=
                    (Divisor.degreeClass_divisorClass hF _).symm
                _ = dc c.1 := by rw [A.2.2]
                _ = (n : ℤ) := c.2⟩,
            Subtype.ext A.2.2⟩
        left_inv := fun A => by
          apply Subtype.ext
          exact Subtype.ext rfl
        right_inv := fun A => Subtype.ext rfl }
    have hTcard : Nat.card T = ∑ c : Fib, Nat.card (U c) := by
      rw [Nat.card_congr (Equiv.sigmaFiberEquiv classOf).symm, Nat.card_sigma]
      exact Finset.sum_congr rfl (fun c _ => Nat.card_congr (hV c))
    -- each class contributes the single-class Riemann–Roch count
    have hUcard : ∀ c : Fib, Nat.card (U c) =
        ∑ i ∈ Finset.range (n + 1 - genus k F), Nat.card k ^ i := by
      intro c
      obtain ⟨Ec, hEc⟩ := (Place.orderSystem hF).divisorClass_surjective c.1
      have hdegEc : Divisor.degree Ec = (n : ℤ) := by
        calc Divisor.degree Ec = dc ((Place.orderSystem hF).divisorClass Ec) :=
              (Divisor.degreeClass_divisorClass hF Ec).symm
          _ = dc c.1 := by rw [hEc]
          _ = (n : ℤ) := c.2
      have hlargeRR : cRR ≤ Divisor.degree Ec := by
        have : cRR ≤ (n : ℤ) := le_trans (le_max_left _ _) hn
        rwa [hdegEc]
      have hlargeDim : cDim ≤ Divisor.degree Ec := by
        have : cDim ≤ (n : ℤ) := le_trans (le_max_right _ _) hn
        rwa [hdegEc]
      have hcount := hcRR Ec hlargeRR
      have hset : {A : Divisor k F | 0 ≤ A ∧
            (Place.orderSystem hF).LinearlyEquivalent A Ec} =
          {A : Divisor k F | 0 ≤ A ∧
            (Place.orderSystem hF).divisorClass A = c.1} := by
        ext A
        constructor
        · rintro ⟨h0, hlin⟩
          refine ⟨h0, ?_⟩
          exact (((Place.orderSystem hF).divisorClass_eq_iff).mpr hlin).trans hEc
        · rintro ⟨h0, hA⟩
          refine ⟨h0, ?_⟩
          exact ((Place.orderSystem hF).divisorClass_eq_iff).mp (hA.trans hEc.symm)
      have hnatExp := toNat_add_one_sub_genus_eq (c := cDim) hDim hdegEc hlargeDim
      have hcount' : Nat.card (U c) =
          ∑ i ∈ Finset.range (n + 1 - genus k F), Nat.card k ^ i := by
        rw [← Set.ncard_ofPred (P := fun A : Divisor k F =>
          0 ≤ A ∧ (Place.orderSystem hF).divisorClass A = c.1)]
        rw [← hset, hcount, hnatExp]
      exact hcount'
    rw [Set.ncard_ofPred (P := fun A : Divisor k F =>
      0 ≤ A ∧ Divisor.degree A = (n : ℤ))]
    change Nat.card T = _
    rw [hTcard]
    simp only [hUcard]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
    rw [hFibCard, smul_eq_mul]
  · rw [ite_eq_right hreal]
    have hempty : {A : Divisor k F | 0 ≤ A ∧ Divisor.degree A = (n : ℤ)} = ∅ := by
      ext A
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hdeg
      exact hreal ⟨A, hdeg⟩
    rw [hempty]
    simp

/-- Closed-form version of the eventual effective-divisor count. -/
theorem exists_forall_ncard_effectiveDivisors_degree_eq_div (hF : IsFunctionField k F)
    [Finite k] (hex : IsIntegrallyClosedIn k F) :
    ∃ c : ℤ, ∀ n : ℕ, c ≤ (n : ℤ) →
      {A : Divisor k F | 0 ≤ A ∧ Divisor.degree A = (n : ℤ)}.ncard =
        if ∃ D : Divisor k F, Divisor.degree D = (n : ℤ) then
          Divisor.classNumber hF *
            ((Nat.card k ^ (n + 1 - genus k F) - 1) / (Nat.card k - 1))
        else 0 := by
  obtain ⟨c, hc⟩ := exists_forall_ncard_effectiveDivisors_degree hF hex
  refine ⟨c, fun n hn => ?_⟩
  rw [hc n hn]
  by_cases hreal : ∃ D : Divisor k F, Divisor.degree D = (n : ℤ)
  · rw [ite_eq_left hreal, ite_eq_left hreal,
      Nat.geomSum_eq (Finite.one_lt_card) (n + 1 - genus k F)]
  · rw [ite_eq_right hreal, ite_eq_right hreal]

end CarlitzAxSchanuel.Chebotarev

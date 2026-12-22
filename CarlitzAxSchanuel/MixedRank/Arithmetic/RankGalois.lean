module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.RankField

@[expose] public section

set_option warningAsError false

/-!
# Galois structure of the Frobenius field range over `kRankPow`

Transport `IsGalois (RatFunc Fq) K` to `IsGalois F E`, where
`E = (iterateFrobenius K p m).fieldRange` and `F = kRankPow K p m r`, via the Frobenius
power ring equivalences.
-/

namespace CarlitzAxSchanuel

open Polynomial

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {K : Type*} [Field K] [Algebra (RatFunc Fq) K]
variable {p : ℕ} [Fact p.Prime] [CharP K p]

/-- Under the constant-field hypothesis, the Frobenius field range `E` is Galois
over `F = kRankPow K p m r`. -/
lemma fieldRange_isGalois_over_kRankPow [FiniteDimensional (RatFunc Fq) K]
    [IsGalois (RatFunc Fq) K] (m r : ℕ) (hr : 0 < r)
    (hconst : ({y : K | y ^ (qRank (Fq := Fq) r) = y} : Set K).ncard =
      qRank (Fq := Fq) r) :
    let E := (iterateFrobenius K p m).fieldRange
    let F := kRankPow (Fq := Fq) K p m r
    letI : Algebra F E :=
      (Subfield.inclusion (kRankPow_le_fieldRange m r hr hconst)).toAlgebra
    IsGalois F E := by
  classical
  let E := (iterateFrobenius K p m).fieldRange
  let F := kRankPow (Fq := Fq) K p m r
  have hFE : F ≤ E := kRankPow_le_fieldRange (Fq := Fq) (K := K) (p := p) m r hr hconst
  letI : Algebra F E := (Subfield.inclusion hFE).toAlgebra
  let B : IntermediateField (RatFunc Fq) K :=
    (kBlock (Fq := Fq) K r).toIntermediateField
      (fun c => algebraMap_mem_kBlock (Fq := Fq) (K := K) r c)
  haveI : IsGalois B K := inferInstance
  have hinj : Function.Injective (iterateFrobenius K p m) :=
    (iterateFrobenius K p m).injective
  let φ : K ≃+* E := RingEquiv.ofBijective (iterateFrobenius K p m).rangeRestrict
    ⟨fun x y h => hinj (congrArg Subtype.val h),
      (iterateFrobenius K p m).rangeRestrict_surjective⟩
  let ψFun : B →+* F :=
    ((iterateFrobenius K p m).comp (algebraMap B K)).codRestrict F (fun x => by
      have hx : (x : K) ∈ kBlock (Fq := Fq) K r := x.2
      exact kBlock_map_frob_le_kRankPow (Fq := Fq) (K := K) (p := p) m r
        (Subfield.mem_map.mpr ⟨(x : K), hx, rfl⟩))
  have hψ_surj : Function.Surjective ψFun := by
    intro y
    have hmem : (y : K) ∈ (kBlock (Fq := Fq) K r).map (iterateFrobenius K p m) := by
      rw [← kRankPow_eq_kBlock_map_frob_of_hconst (Fq := Fq) (K := K) (p := p)
        m r hr hconst]
      exact y.2
    obtain ⟨z, hz, hzval⟩ := Subfield.mem_map.mp hmem
    refine ⟨⟨z, hz⟩, ?_⟩
    apply Subtype.ext
    exact hzval
  have hψ_bij : Function.Bijective ψFun := by
    refine ⟨?_, hψ_surj⟩
    intro x y hxy
    apply Subtype.ext
    apply hinj
    have hval := congrArg Subtype.val hxy
    exact hval
  let ψ : B ≃+* F := RingEquiv.ofBijective ψFun hψ_bij
  have hcomp : (algebraMap F E).comp (ψ : B →+* F) =
      (φ : K →+* E).comp (algebraMap B K) := by
    ext x
    change (ψ x : K) = iterateFrobenius K p m (x : K)
    rfl
  exact IsGalois.of_equiv_equiv (f := ψ) (g := φ) hcomp

end CarlitzAxSchanuel

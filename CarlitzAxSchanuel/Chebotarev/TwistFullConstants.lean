module

public import CarlitzAxSchanuel.Chebotarev.Compositum
public import TauCeti.FieldTheory.Minpoly.IsIntegrallyClosedIn
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

set_option linter.style.haveILetI false

/-! # Full constants of the twist compositum `L = K · D(θ)`

For the twist field `L = K · D(θ) = K · D` with `D = F_{q^n}` and `K / F_q(θ)` a finite
extension whose constant field has degree dividing `n` over `F_q`, the constants of `L` over
`F_q` are exactly `D`. 
-/

open scoped Classical

namespace CarlitzAxSchanuel.Chebotarev

open TauCeti AlgebraicGeometry Polynomial

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- The embedding of the twist constant field `D = F_{q^n}` into the common algebraic closure,
induced by `D → D(θ) → Ω`. -/
noncomputable def embedTwistConstants (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n] :
    twistConstants (Fq := Fq) p n →+* commonAlgebraicClosure Fq :=
  (embedTwistRational (Fq := Fq) p n).toRingHom.comp
    (algebraMap (twistConstants (Fq := Fq) p n) (twistRational (Fq := Fq) p n))

theorem embedTwistConstants_injective (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n] :
    Function.Injective (embedTwistConstants (Fq := Fq) p n) := by
  have hDinj : Function.Injective
      (algebraMap (twistConstants (Fq := Fq) p n) (twistRational (Fq := Fq) p n)) := by
    intro a b hab
    have hC : Polynomial.C a = Polynomial.C b := by
      apply RatFunc.algebraMap_injective
      simpa using hab
    exact Polynomial.C_injective hC
  exact (embedTwistRational_injective (Fq := Fq) p n).comp hDinj

/-- The `D(θ)`-embedding into the compositum as an algebra homomorphism. -/
noncomputable def twistRationalToCompositumAlgHom (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] :
    twistRational (Fq := Fq) p n →ₐ[RatFunc Fq] twistCompositum (Fq := Fq) p n K :=
  (embedTwistRational (Fq := Fq) p n).codRestrict _
    (embedTwistRational_mem_twistCompositum (Fq := Fq) p n K)

/-- The constants `D` embedded into `L = K · D(θ)` via the `D(θ)`-comap. -/
noncomputable def twistConstantsToCompositum (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] :
    twistConstants (Fq := Fq) p n →+* twistCompositum (Fq := Fq) p n K :=
  (twistRationalToCompositumAlgHom (Fq := Fq) p n K).toRingHom.comp
    (algebraMap (twistConstants (Fq := Fq) p n) (twistRational (Fq := Fq) p n))

theorem twistConstantsToCompositum_injective (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] :
    Function.Injective (twistConstantsToCompositum (Fq := Fq) p n K) := by
  have hDinj : Function.Injective
      (algebraMap (twistConstants (Fq := Fq) p n) (twistRational (Fq := Fq) p n)) := by
    intro a b hab
    have hC : Polynomial.C a = Polynomial.C b := by
      apply RatFunc.algebraMap_injective
      simpa using hab
    exact Polynomial.C_injective hC
  exact (embedTwistRationalToCompositum_injective (Fq := Fq) p n K).comp hDinj

/-- The constant field algebra structure on the twist compositum `L = K · D(θ)`. -/
noncomputable instance twistCompositumAlgebraConstants
    (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] :
    Algebra (twistConstants (Fq := Fq) p n) (twistCompositum (Fq := Fq) p n K) :=
  (twistConstantsToCompositum (Fq := Fq) p n K).toAlgebra

/-- The constants `C` of `K` embed into `D = F_{q^n}` when `[C : F_q] ∣ n`; the inclusion is
realized inside the common algebraic closure via the root-set count of `X^{q^n} - X`. -/
theorem exists_constantsMap_eq_embed (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq[X] (RatFunc Fq) K] [FiniteDimensional (RatFunc Fq) K]
    (hC : Module.finrank Fq (algebraicClosure Fq K) ∣ n) :
    ∀ c : algebraicClosure Fq K,
      ∃ d : twistConstants (Fq := Fq) p n,
        embedTwistConstants (Fq := Fq) p n d =
          embedK (Fq := Fq) K (algebraMap (algebraicClosure Fq K) K c) := by
  classical
  let C := algebraicClosure Fq K
  let D := twistConstants (Fq := Fq) p n
  let Ω := commonAlgebraicClosure Fq
  let qN : ℕ := Fintype.card Fq ^ n
  have hqN : 1 < qN := Nat.one_lt_pow (NeZero.ne n) Fintype.one_lt_card
  have : Finite C := finite_constantField (Fq := Fq) (K := K)
  let : Fintype C := Fintype.ofFinite C
  let : Fintype D := Fintype.ofFinite D
  have hDcard : Fintype.card D = qN := by
    rw [Module.card_eq_pow_finrank (K := Fq) (V := D), finrank_twistConstants (Fq := Fq) p n]
  have hCcard : Fintype.card C = Fintype.card Fq ^ Module.finrank Fq C :=
    Module.card_eq_pow_finrank (K := Fq) (V := C)
  have hfixC : ∀ c : C, c ^ qN = c := by
    intro c
    obtain ⟨k, hk⟩ := hC
    have hq : qN = Fintype.card C ^ k := by
      dsimp [qN]
      rw [hk, pow_mul, hCcard]
    rw [hq]
    exact FiniteField.pow_card_pow k c
  have hfixK : ∀ c : C,
      (embedK (Fq := Fq) K (algebraMap C K c)) ^ qN =
        embedK (Fq := Fq) K (algebraMap C K c) := by
    intro c
    rw [← map_pow (embedK (Fq := Fq) K), ← map_pow (algebraMap C K), hfixC c]
  have hfixD : ∀ d : D,
      (embedTwistConstants (Fq := Fq) p n d) ^ qN = embedTwistConstants (Fq := Fq) p n d := by
    intro d
    rw [← map_pow (embedTwistConstants (Fq := Fq) p n)]
    have hfixd : d ^ qN = d := by
      rw [← hDcard]
      exact FiniteField.pow_card d
    rw [hfixd]
  let Pz : Fq[X] := Polynomial.X ^ qN - Polynomial.X
  have hsub : Set.range (embedTwistConstants (Fq := Fq) p n) ⊆ Pz.rootSet Ω := by
    rintro x ⟨d, rfl⟩
    rw [Polynomial.mem_rootSet_of_ne (Polynomial.X_pow_sub_X_ne_zero hqN)]
    simp [hfixD d]
  have hrange : (Set.range (embedTwistConstants (Fq := Fq) p n)).ncard = qN := by
    rw [Set.ncard_range_of_injective (embedTwistConstants_injective (Fq := Fq) p n)]
    rw [← hDcard]
    exact Nat.card_eq_fintype_card
  have hroot_le : (Pz.rootSet Ω).ncard ≤ qN := by
    have := Polynomial.ncard_rootSet_le Pz Ω
    rwa [Polynomial.natDegree_X_pow_sub_X hqN] at this
  have hroot_eq : Set.range (embedTwistConstants (Fq := Fq) p n) = Pz.rootSet Ω := by
    apply Set.eq_of_subset_of_ncard_le hsub
    rw [hrange]
    exact hroot_le
  intro c
  have hroot : embedK (Fq := Fq) K (algebraMap C K c) ∈ Pz.rootSet Ω := by
    rw [Polynomial.mem_rootSet_of_ne (Polynomial.X_pow_sub_X_ne_zero hqN)]
    simp
    exact sub_eq_zero.mpr (hfixK c)
  have hmem : embedK (Fq := Fq) K (algebraMap C K c) ∈
      Set.range (embedTwistConstants (Fq := Fq) p n) := by
    rw [hroot_eq]
    exact hroot
  obtain ⟨d, hd⟩ := hmem
  exact ⟨d, hd⟩

omit [Fintype Fq] in
theorem embedK_algebraMap_fq (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K]
    [IsScalarTower Fq (RatFunc Fq) K] [FiniteDimensional (RatFunc Fq) K] (a : Fq) :
    embedK (Fq := Fq) K (algebraMap Fq K a) =
      algebraMap Fq (commonAlgebraicClosure Fq) a := by
  rw [IsScalarTower.algebraMap_apply Fq (RatFunc Fq) K a]
  rw [(embedK (Fq := Fq) K).commutes (algebraMap Fq (RatFunc Fq) a)]
  rw [IsScalarTower.algebraMap_apply Fq (RatFunc Fq) (commonAlgebraicClosure Fq)]

theorem embedTwistConstants_algebraMap_fq (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n] (a : Fq) :
    embedTwistConstants (Fq := Fq) p n (algebraMap Fq (twistConstants (Fq := Fq) p n) a) =
      algebraMap Fq (commonAlgebraicClosure Fq) a := by
  change embedTwistRational (Fq := Fq) p n
      (algebraMap (twistConstants (Fq := Fq) p n) (twistRational (Fq := Fq) p n)
        (algebraMap Fq (twistConstants (Fq := Fq) p n) a)) = _
  rw [← IsScalarTower.algebraMap_apply Fq (twistConstants (Fq := Fq) p n)
    (twistRational (Fq := Fq) p n) a]
  rw [IsScalarTower.algebraMap_apply Fq (RatFunc Fq) (twistRational (Fq := Fq) p n) a]
  rw [(embedTwistRational (Fq := Fq) p n).commutes (algebraMap Fq (RatFunc Fq) a)]
  rw [← IsScalarTower.algebraMap_apply Fq (RatFunc Fq) (commonAlgebraicClosure Fq) a]

/-- The inclusion of the constants `C` of `K` into `D = F_{q^n}`, compatible with the
embeddings into the common algebraic closure. -/
noncomputable def constantsToTwist (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K]
    (hC : Module.finrank Fq (algebraicClosure Fq K) ∣ n) :
    algebraicClosure Fq K →ₐ[Fq] twistConstants (Fq := Fq) p n := by
  classical
  let hmem := exists_constantsMap_eq_embed (Fq := Fq) p n K hC
  let f : algebraicClosure Fq K → twistConstants (Fq := Fq) p n :=
    fun c => Classical.choose (hmem c)
  have hf : ∀ c, embedTwistConstants (Fq := Fq) p n (f c) =
      embedK (Fq := Fq) K (algebraMap (algebraicClosure Fq K) K c) :=
    fun c => Classical.choose_spec (hmem c)
  let φ : algebraicClosure Fq K →+* twistConstants (Fq := Fq) p n :=
    { toFun := f
      map_one' := by
        apply embedTwistConstants_injective (Fq := Fq) p n
        rw [hf 1]
        simp
      map_mul' := fun a b => by
        apply embedTwistConstants_injective (Fq := Fq) p n
        rw [hf (a * b), map_mul (algebraMap (algebraicClosure Fq K) K),
          map_mul (embedK (Fq := Fq) K), map_mul (embedTwistConstants (Fq := Fq) p n),
          hf a, hf b]
      map_zero' := by
        apply embedTwistConstants_injective (Fq := Fq) p n
        rw [hf 0]
        simp
      map_add' := fun a b => by
        apply embedTwistConstants_injective (Fq := Fq) p n
        rw [hf (a + b), map_add (algebraMap (algebraicClosure Fq K) K),
          map_add (embedK (Fq := Fq) K), map_add (embedTwistConstants (Fq := Fq) p n),
          hf a, hf b] }
  refine { toRingHom := φ, commutes' := fun a => ?_ }
  apply embedTwistConstants_injective (Fq := Fq) p n
  change embedTwistConstants (Fq := Fq) p n (φ (algebraMap Fq (algebraicClosure Fq K) a)) =
    embedTwistConstants (Fq := Fq) p n (algebraMap Fq (twistConstants (Fq := Fq) p n) a)
  rw [show φ (algebraMap Fq (algebraicClosure Fq K) a) = f _ from rfl, hf]
  rw [← IsScalarTower.algebraMap_apply Fq (algebraicClosure Fq K) K a]
  rw [embedK_algebraMap_fq (Fq := Fq) p n K a]
  exact (embedTwistConstants_algebraMap_fq (Fq := Fq) p n a).symm

theorem embedTwistConstants_constantsToTwist (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K]
    (hC : Module.finrank Fq (algebraicClosure Fq K) ∣ n)
    (c : algebraicClosure Fq K) :
    embedTwistConstants (Fq := Fq) p n (constantsToTwist (Fq := Fq) p n K hC c) =
      embedK (Fq := Fq) K (algebraMap (algebraicClosure Fq K) K c) := by
  classical
  change embedTwistConstants (Fq := Fq) p n
      (Classical.choose (exists_constantsMap_eq_embed (Fq := Fq) p n K hC c)) = _
  exact Classical.choose_spec (exists_constantsMap_eq_embed (Fq := Fq) p n K hC c)

theorem val_twistConstantsToCompositum (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra (RatFunc Fq) K] [FiniteDimensional (RatFunc Fq) K]
    (d : twistConstants (Fq := Fq) p n) :
    ((twistConstantsToCompositum (Fq := Fq) p n K d : twistCompositum (Fq := Fq) p n K) :
        commonAlgebraicClosure Fq) = embedTwistConstants (Fq := Fq) p n d := by
  rfl

theorem val_embedKToCompositum (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra (RatFunc Fq) K] [FiniteDimensional (RatFunc Fq) K]
    (x : K) :
    ((embedKToCompositum (Fq := Fq) p n K x : twistCompositum (Fq := Fq) p n K) :
        commonAlgebraicClosure Fq) = embedK (Fq := Fq) K x := by
  rfl

/-- **T02a-2b.** The full constants of the twist compositum `L = K · D(θ)` over `D = F_{q^n}`
are exactly `D`: when `[C : F_q] ∣ n` for the full constants `C` of `K`, the field `D` is
relatively algebraically closed in `L`. -/
theorem algebraicClosure_twistCompositum_eq_bot (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K]
    (hC : Module.finrank Fq (algebraicClosure Fq K) ∣ n) :
    algebraicClosure (twistConstants (Fq := Fq) p n)
      (twistCompositum (Fq := Fq) p n K) = ⊥ := by
  classical
  let C := algebraicClosure Fq K
  let D := twistConstants (Fq := Fq) p n
  let Ω := commonAlgebraicClosure Fq
  let L := twistCompositum (Fq := Fq) p n K
  let φ : C →ₐ[Fq] D := constantsToTwist (Fq := Fq) p n K hC
  -- algebra structures on Ω needed for the field-theoretic constant lemma
  letI iKΩ : Algebra K Ω := (embedK (Fq := Fq) K).toRingHom.toAlgebra
  letI iDΩ : Algebra D Ω := (embedTwistConstants (Fq := Fq) p n).toAlgebra
  letI iCΩ : Algebra C Ω :=
    ((embedK (Fq := Fq) K).toRingHom.comp (algebraMap C K)).toAlgebra
  letI iCD : Algebra C D := φ.toRingHom.toAlgebra
  letI hCKΩ : IsScalarTower C K Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI hCDΩ : IsScalarTower C D Ω := by
    apply IsScalarTower.of_algebraMap_eq
    intro c
    change embedK (Fq := Fq) K (algebraMap C K c) =
      embedTwistConstants (Fq := Fq) p n (φ c)
    exact (embedTwistConstants_constantsToTwist (Fq := Fq) p n K hC c).symm
  -- `D` is perfect (it is finite), so `D / C` is separable
  have : Finite C := finite_constantField (Fq := Fq) (K := K)
  have : Algebra.IsAlgebraic C D := Algebra.IsAlgebraic.of_finite C D
  have : Algebra.IsSeparable C D := Algebra.IsAlgebraic.isSeparable_of_perfectField
  -- the two adjoins `K ⟮D⟯` and `fieldRange embedK ⟮D⟮θ⟯⟯` agree as subsets of `Ω`
  let S : Set Ω := Set.range (embedTwistConstants (Fq := Fq) p n)
  have hAdjoin₁ : (IntermediateField.adjoin (embedK (Fq := Fq) K).fieldRange S : Set Ω) ⊆
      (IntermediateField.adjoin K S : Set Ω) := by
    rw [IntermediateField.adjoin_subset_adjoin_iff]
    constructor
    · intro x hx
      obtain ⟨y, rfl⟩ := hx
      obtain ⟨k, hk⟩ := y.2
      change y.val ∈ IntermediateField.adjoin K S
      rw [← hk]
      exact IntermediateField.algebraMap_mem (IntermediateField.adjoin K S) k
    · intro x hx
      exact IntermediateField.subset_adjoin K S hx
  have hAdjoin₂ : (IntermediateField.adjoin K S : Set Ω) ⊆
      (IntermediateField.adjoin (embedK (Fq := Fq) K).fieldRange S : Set Ω) := by
    rw [IntermediateField.adjoin_subset_adjoin_iff]
    constructor
    · intro x hx
      obtain ⟨k, rfl⟩ := hx
      change embedK (Fq := Fq) K k ∈ IntermediateField.adjoin (embedK (Fq := Fq) K).fieldRange S
      exact IntermediateField.algebraMap_mem
        (IntermediateField.adjoin (embedK (Fq := Fq) K).fieldRange S)
        (⟨embedK (Fq := Fq) K k, ⟨k, rfl⟩⟩ : (embedK (Fq := Fq) K).fieldRange)
    · intro x hx
      exact IntermediateField.subset_adjoin _ S hx
  have hAdjoin : ∀ x : Ω, x ∈ IntermediateField.adjoin (embedK (Fq := Fq) K).fieldRange S ↔
      x ∈ IntermediateField.adjoin K S := fun x => ⟨fun hx => hAdjoin₁ hx, fun hx => hAdjoin₂ hx⟩
  -- the twist compositum is the adjoin of `K` and the constants `D`
  have hL_adjoin : ∀ x : L, (x : Ω) ∈ IntermediateField.adjoin K S := by
    intro x
    have hxL : (x : Ω) ∈ twistCompositum (Fq := Fq) p n K := x.2
    have hadj := twistCompositum_eq_adjoin_constants (Fq := Fq) p n K
    have hmem : (x : Ω) ∈ IntermediateField.adjoin (embedK (Fq := Fq) K).fieldRange S := by
      rw [hadj] at hxL
      exact hxL
    exact (hAdjoin (x : Ω)).mp hmem
  -- an element of `L` algebraic over `D` is algebraic over `D` inside `Ω`
  refine le_antisymm ?_ bot_le
  intro z hz
  rw [IntermediateField.mem_bot]
  let embL : L →ₐ[D] Ω :=
    { (IntermediateField.val L).toRingHom with
      commutes' := fun d => val_twistConstantsToCompositum (Fq := Fq) p n K d }
  have hzInt : IsIntegral D (z : Ω) := by
    have hzIntL : IsIntegral D z := by
      rwa [mem_algebraicClosure_iff'] at hz
    exact IsIntegral.map embL hzIntL
  have hsep : IsSeparable D (z : Ω) := by
    have : PerfectField D := PerfectField.ofFinite
    exact PerfectField.separable_of_irreducible (minpoly.irreducible hzInt)
  have hmem : (z : Ω) ∈ IntermediateField.adjoin K (Set.range (algebraMap D Ω)) := by
    have hS : Set.range (algebraMap D Ω) = S := by
      ext x
      constructor
      · rintro ⟨d, rfl⟩; exact ⟨d, rfl⟩
      · rintro ⟨d, rfl⟩; exact ⟨d, rfl⟩
    rw [hS]
    exact hL_adjoin z
  have hrange : (z : Ω) ∈ Set.range (algebraMap D Ω) :=
    @TauCeti.mem_range_algebraMap_of_mem_adjoin_of_isSeparable_of_isIntegrallyClosedIn
      C K Ω inferInstance inferInstance inferInstance
      inferInstance iCΩ iKΩ hCKΩ
      D inferInstance iCD iDΩ hCDΩ
      (TauCeti.isIntegrallyClosedIn_algebraicClosure (k := Fq) (F := K))
      (by infer_instance) (z : Ω) hmem hsep
  obtain ⟨d, hd⟩ := hrange
  refine ⟨d, ?_⟩
  apply Subtype.ext
  change ((twistConstantsToCompositum (Fq := Fq) p n K d :
      twistCompositum (Fq := Fq) p n K) : commonAlgebraicClosure Fq) = (z : Ω)
  rw [val_twistConstantsToCompositum (Fq := Fq) p n K d]
  exact hd

/-- **T02a-2b**, integral-closure form: `D` is integrally closed in `L = K · D(θ)`. -/
theorem isIntegrallyClosedIn_twistCompositum (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K]
    (hC : Module.finrank Fq (algebraicClosure Fq K) ∣ n) :
    IsIntegrallyClosedIn (twistConstants (Fq := Fq) p n)
      (twistCompositum (Fq := Fq) p n K) :=
  (TauCeti.algebraicClosure_eq_bot_iff_isIntegrallyClosedIn).mp
    (algebraicClosure_twistCompositum_eq_bot (Fq := Fq) p n K hC)

/-- **T02a-2b** for the compatible twist degree `a = period + offset` of `σ`: the full constants
of `L = K · D(θ)` with `D = F_{q^(a * order σ)}` are `D`. -/
theorem algebraicClosure_twistCompositum_orderOf_eq_bot (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (σ : K ≃ₐ[RatFunc Fq] K) {a : ℕ} (ha : 0 < a)
    (hcompat : ∀ y ∈ algebraicClosure Fq K, σ y = y ^ (Fintype.card Fq ^ a))
    [NeZero (a * orderOf σ)] :
    algebraicClosure (twistConstants (Fq := Fq) p (a * orderOf σ))
      (twistCompositum (Fq := Fq) p (a * orderOf σ) K) = ⊥ := by
  have _ := ha
  exact algebraicClosure_twistCompositum_eq_bot (Fq := Fq) p (a * orderOf σ) K
    (finrank_constantField_dvd_mul_orderOf (Fq := Fq) (K := K) σ hcompat)

end CarlitzAxSchanuel.Chebotarev

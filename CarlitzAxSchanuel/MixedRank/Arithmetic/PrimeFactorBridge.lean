module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.ConstantFieldEmbedding

@[expose] public section

set_option warningAsError false

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

/-!
# Prime-factor correspondence and Frobenius bridge

For a prime `P` of `O_K = integralClosure F_q[X] K` above a monic irreducible `π ∈ F_q[X]`,
we relate membership in `P` of `aeval θ h` (for `h ∈ F_{q^l}[X]`) to divisibility by the
degree-`N/l` factor `g` of `π` over `F_{q^l}` representing the residue of `θ` at `P`.
We also derive the Frobenius congruence `σ y - y^{q^N} ∈ 𝔪_P` from a `frobPrimes` witness,
and record the finite excluded set for the unramified condition `π ∉ P²`.
-/

namespace CarlitzAxSchanuel

open Polynomial CarlitzAxSchanuel.Arithmetic

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Fql : Type*} [Field Fql] [Fintype Fql] [Algebra Fq Fql]
  [FiniteDimensional Fq Fql]
variable {K : Type*} [Field K] [Algebra (RatFunc Fq) K] [Algebra Fql K]
  [Algebra Fq[X] K] [Algebra Fq K]
  [IsScalarTower Fq Fql K] [IsScalarTower Fq Fq[X] K]
  [IsScalarTower Fq[X] (RatFunc Fq) K]

/-- `θ = RatFunc.X` inside `K`. -/
noncomputable def θK : K := algebraMap (RatFunc Fq) K RatFunc.X

lemma θK_eq_algebraMap_X : θK (Fq := Fq) (K := K) = algebraMap Fq[X] K Polynomial.X := by
  unfold θK
  rw [← RatFunc.algebraMap_X (K := Fq)]
  exact (IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K Polynomial.X).symm

/-- Constants from the finite field `Fql` are integral over `Fq[θ]`. -/
lemma isIntegral_algebraMap_fql (c : Fql) :
    IsIntegral Fq[X] (algebraMap Fql K c) := by
  classical
  haveI : Algebra.IsAlgebraic Fq Fql :=
    { isAlgebraic := fun x => IsAlgebraic.of_finite Fq x }
  let y : K := algebraMap Fql K c
  have hyalg : IsAlgebraic Fq y := by
    simpa [y] using IsAlgebraic.algHom (IsScalarTower.toAlgHom Fq Fql K)
      (IsAlgebraic.of_finite Fq c)
  have hyint : IsIntegral Fq y := hyalg.isIntegral
  let g : Fq[X] := minpoly Fq y
  have hgmonic : g.Monic := minpoly.monic hyint
  have hroot : Polynomial.aeval (R := Fq) (A := K) y g = 0 := minpoly.aeval Fq y
  refine ⟨g.map (algebraMap Fq Fq[X]), hgmonic.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  have hcomp : (algebraMap Fq[X] K).comp (algebraMap Fq Fq[X]) =
      algebraMap Fq K := by
    rw [IsScalarTower.algebraMap_eq Fq Fq[X] K]
  rw [hcomp]
  exact hroot

/-- The integral-closure lift of a polynomial `h ∈ Fql[X]` evaluated at `θ`. -/
noncomputable def aevalIC (h : Fql[X]) : integralClosure Fq[X] K :=
  Polynomial.eval₂RingHom
    ((algebraMap Fql K).codRestrict (integralClosure Fq[X] K)
      (fun c => (mem_integralClosure_iff Fq[X] K).mpr (isIntegral_algebraMap_fql c)))
    ⟨θK (Fq := Fq) (K := K), by
      rw [θK_eq_algebraMap_X]
      exact isIntegral_algebraMap⟩ h

lemma aevalIC_coe (h : Fql[X]) :
    ((aevalIC (Fq := Fq) (Fql := Fql) (K := K) h : integralClosure Fq[X] K) : K) =
      Polynomial.aeval (R := Fql) (A := K) (θK (Fq := Fq) (K := K)) h := by
  classical
  induction h using Polynomial.induction_on' with
  | add p q hp hq =>
      have hadd : aevalIC (Fq := Fq) (Fql := Fql) (K := K) (p + q) =
          aevalIC (Fq := Fq) (Fql := Fql) (K := K) p +
            aevalIC (Fq := Fq) (Fql := Fql) (K := K) q := by
        unfold aevalIC
        exact map_add (Polynomial.eval₂RingHom _ _) p q
      rw [hadd, Subalgebra.coe_add, hp, hq, map_add]
  | monomial n a =>
      unfold aevalIC
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, Polynomial.aeval_monomial]
      simp [Algebra.smul_def]


/-- Membership in `P ⊂ O_K` of an integral element agrees with `InPrime`. -/
lemma inPrime_iff_mem_of_integral
    {P : Ideal (integralClosure Fq[X] K)} [P.IsPrime] (h : Fql[X]) :
    InPrime P (Polynomial.aeval (R := Fql) (A := K) (θK (Fq := Fq) (K := K)) h) ↔
      aevalIC (Fq := Fq) (Fql := Fql) (K := K) h ∈ P := by
  constructor
  · rintro ⟨a, b, haP, hbP, hbx⟩
    have hbx' : b * aevalIC (Fq := Fq) (Fql := Fql) (K := K) h = a := by
      apply Subtype.ext
      simpa [aevalIC_coe] using hbx
    have hmul : b * aevalIC (Fq := Fq) (Fql := Fql) (K := K) h ∈ P := by
      rw [hbx']; exact haP
    rcases (‹P.IsPrime›).mem_or_mem hmul with hb | hx
    · exact absurd hb hbP
    · exact hx
  · intro hmem
    refine ⟨aevalIC (Fq := Fq) (Fql := Fql) (K := K) h, 1, hmem, ?_, ?_⟩
    · intro h1
      exact (Ideal.IsPrime.ne_top ‹P.IsPrime›) ((Ideal.eq_top_iff_one P).mpr h1)
    · simp [aevalIC_coe]


/-- **Prime-factor correspondence.** If `P` is a prime of `O_K` at which the
degree-`N/l` factor `g` of `π` over `Fql` vanishes at `θ` (`g(θ) ∈ 𝔪_P`) and `g` is
irreducible, then for every `h ∈ Fql[X]`, `h(θ) ∈ 𝔪_P` iff `g ∣ h`. -/
theorem inPrime_aeval_iff_dvd
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    {g : Fql[X]} (hg_irr : Irreducible g)
    (hg_mem : InPrime P
      (Polynomial.aeval (R := Fql) (A := K) (θK (Fq := Fq) (K := K)) g)) :
    ∀ h : Fql[X],
      InPrime P (Polynomial.aeval (R := Fql) (A := K) (θK (Fq := Fq) (K := K)) h) ↔
        g ∣ h := by
  classical
  let coeffIC : Fql →+* integralClosure Fq[X] K :=
    (algebraMap Fql K).codRestrict (integralClosure Fq[X] K)
      (fun c => (mem_integralClosure_iff Fq[X] K).mpr (isIntegral_algebraMap_fql c))
  let θIC : integralClosure Fq[X] K :=
    ⟨θK (Fq := Fq) (K := K), by
      rw [θK_eq_algebraMap_X]
      exact isIntegral_algebraMap⟩
  let φIC : Fql[X] →+* integralClosure Fq[X] K :=
    Polynomial.eval₂RingHom coeffIC θIC
  have hφIC_eq : ∀ h : Fql[X],
      φIC h = aevalIC (Fq := Fq) (Fql := Fql) (K := K) h := fun h => rfl
  let ψ : Fql[X] →+* (integralClosure Fq[X] K ⧸ P) :=
    (Ideal.Quotient.mk P).comp φIC
  haveI : IsDomain (integralClosure Fq[X] K ⧸ P) := Ideal.Quotient.isDomain P
  have hker_prime : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  have hg_in_ker : g ∈ RingHom.ker ψ := by
    rw [RingHom.mem_ker]
    change Ideal.Quotient.mk P (φIC g) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, hφIC_eq g]
    exact (inPrime_iff_mem_of_integral g).mp hg_mem
  have hspan_le : Ideal.span {g} ≤ RingHom.ker ψ :=
    (Ideal.span_singleton_le_iff_mem (RingHom.ker ψ)).mpr hg_in_ker
  have hmax : (Ideal.span {g}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hg_irr
  have hker_eq : RingHom.ker ψ = Ideal.span {g} :=
    (hmax.eq_of_le hker_prime.ne_top hspan_le).symm
  intro h
  rw [inPrime_iff_mem_of_integral h]
  have hψ_iff : ψ h = 0 ↔ aevalIC (Fq := Fq) (Fql := Fql) (K := K) h ∈ P := by
    change Ideal.Quotient.mk P (φIC h) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, hφIC_eq h]
  rw [← hψ_iff, ← RingHom.mem_ker, hker_eq, Ideal.mem_span_singleton]


/-- `σ ∈ Gal(K / F_q(θ))` fixes the image of `F_q[X]`. -/
lemma sigma_fixes_algebraMap_X (σ : K ≃ₐ[RatFunc Fq] K) (q : Fq[X]) :
    σ (algebraMap Fq[X] K q) = algebraMap Fq[X] K q := by
  rw [IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K q]
  exact σ.commutes _

/-- The Frobenius congruence at `P`: if `σ` acts as the `q^N`-Frobenius on every element of
`O_K` modulo `P`, then `σ y - y^{q^N}` lies in the maximal ideal at `P` for every `y` integral
at `P`. -/
theorem inPrime_frob_sub_of_witness
    (σ : K ≃ₐ[RatFunc Fq] K) {N : ℕ}
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (hwit : ∀ y : integralClosure Fq[X] K, ∃ z : integralClosure Fq[X] K,
      (z : K) = σ (y : K) ∧ z - y ^ (Fintype.card Fq ^ N) ∈ P) :
    ∀ y : K, IntegralAt P y → InPrime P (σ y - y ^ (Fintype.card Fq ^ N)) := by
  classical
  let σhom : K →ₐ[Fq[X]] K :=
    { σ.toRingHom with
      commutes' := fun q => sigma_fixes_algebraMap_X (Fq := Fq) σ q }
  have hint : ∀ a : integralClosure Fq[X] K,
      IsIntegral Fq[X] (σ (a : K)) := fun a =>
    (isIntegral_algHom_iff σhom σ.injective).mpr a.2
  let σIC : integralClosure Fq[X] K → integralClosure Fq[X] K :=
    fun a => ⟨σ (a : K), hint a⟩
  have hσIC_coe : ∀ a : integralClosure Fq[X] K, (σIC a : K) = σ (a : K) := fun _ => rfl
  intro y hy
  obtain ⟨a, b, hbP, hbx⟩ := hy
  let qN : ℕ := Fintype.card Fq ^ N
  -- witness congruences for σ a and σ b
  obtain ⟨za, hzaK, hzaP⟩ := hwit a
  obtain ⟨zb, hzbK, hzbP⟩ := hwit b
  have hza_eq : za = σIC a := Subtype.ext hzaK
  have hzb_eq : zb = σIC b := Subtype.ext hzbK
  rw [hza_eq] at hzaP
  rw [hzb_eq] at hzbP
  let A : integralClosure Fq[X] K := σIC a * b ^ qN - a ^ qN * σIC b
  let B : integralClosure Fq[X] K := σIC b * b ^ qN
  have hA_mem : A ∈ P := by
    have hneg : b ^ qN - σIC b ∈ P := by
      simpa [neg_sub] using P.neg_mem hzbP
    have h1 : (σIC a - a ^ qN) * b ^ qN ∈ P :=
      Ideal.mul_mem_right (I := P) (b := b ^ qN) hzaP
    have h2 : a ^ qN * (b ^ qN - σIC b) ∈ P :=
      Ideal.mul_mem_left (I := P) (a := a ^ qN) hneg
    have hsum : (σIC a - a ^ qN) * b ^ qN + a ^ qN * (b ^ qN - σIC b) = A := by
      dsimp [A]; ring
    rw [← hsum]
    exact P.add_mem h1 h2
  have hB_not : B ∉ P := by
    intro hB
    have hneg : b ^ qN - σIC b ∈ P := by
      simpa [neg_sub] using P.neg_mem hzbP
    have hsq : b ^ qN * b ^ qN ∈ P := by
      have hdiff : (b ^ qN * b ^ qN) - B = (b ^ qN - σIC b) * b ^ qN := by
        dsimp [B]; ring
      have hsub : (b ^ qN * b ^ qN) - B ∈ P := by
        rw [hdiff]
        exact Ideal.mul_mem_right (I := P) (b := b ^ qN) hneg
      have hadd : b ^ qN * b ^ qN = ((b ^ qN * b ^ qN) - B) + B := by ring
      rw [hadd]
      exact P.add_mem hsub hB
    have hbqN_mem : b ^ qN ∈ P := by
      rcases (‹P.IsPrime›).mem_or_mem hsq with h' | h'
      · exact h'
      · exact h'
    have hone_not : (1 : integralClosure Fq[X] K) ∉ P := by
      intro h1
      exact (Ideal.IsPrime.ne_top ‹P.IsPrime›) ((Ideal.eq_top_iff_one P).mpr h1)
    have hpow_not : ∀ k : ℕ, 0 < k → b ^ k ∉ P := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
          intro hmem
          rw [pow_succ] at hmem
          rcases (‹P.IsPrime›).mem_or_mem hmem with hb | hb
          · cases k with
            | zero =>
                rw [pow_zero] at hb
                exact hone_not hb
            | succ k => exact ih (Nat.succ_pos k) hb
          · exact hbP hb
    exact hpow_not qN (pow_pos (Fintype.card_pos) N) hbqN_mem
  have hBmul : ((B : integralClosure Fq[X] K) : K) *
      (σ y - y ^ qN) = ((A : integralClosure Fq[X] K) : K) := by
    have h1 : ((σIC b : integralClosure Fq[X] K) : K) * σ y =
        ((σIC a : integralClosure Fq[X] K) : K) := by
      rw [hσIC_coe, hσIC_coe]
      have h := congrArg σ hbx
      simpa [map_mul] using h
    have h2 : ((b : integralClosure Fq[X] K) : K) ^ qN * y ^ qN =
        ((a : integralClosure Fq[X] K) : K) ^ qN := by
      have h := congrArg (· ^ qN) hbx
      simpa [mul_pow] using h
    have hAc : ((A : integralClosure Fq[X] K) : K) =
        ((σIC a : integralClosure Fq[X] K) : K) *
          ((b : integralClosure Fq[X] K) : K) ^ qN -
        ((a : integralClosure Fq[X] K) : K) ^ qN *
          ((σIC b : integralClosure Fq[X] K) : K) := by
      dsimp [A]
    have hBc : ((B : integralClosure Fq[X] K) : K) =
        ((σIC b : integralClosure Fq[X] K) : K) *
          ((b : integralClosure Fq[X] K) : K) ^ qN := by
      dsimp [B]
    rw [hAc, hBc]
    calc ((σIC b : K) * ((b : integralClosure Fq[X] K) : K) ^ qN) *
          (σ y - y ^ qN)
        = (((σIC b : K) * σ y) * ((b : integralClosure Fq[X] K) : K) ^ qN) -
            ((σIC b : K) * (((b : integralClosure Fq[X] K) : K) ^ qN * y ^ qN)) := by
            ring
      _ = ((σIC a : K) * ((b : integralClosure Fq[X] K) : K) ^ qN) -
            ((σIC b : K) * ((a : integralClosure Fq[X] K) : K) ^ qN) := by
            rw [h1, h2]
      _ = ((σIC a : K) * ((b : integralClosure Fq[X] K) : K) ^ qN) -
            (((a : integralClosure Fq[X] K) : K) ^ qN * (σIC b : K)) := by ring
  exact ⟨A, B, hA_mem, hB_not, hBmul⟩


/-- **Unramified condition outside a finite excluded set.** There is a finite set
`bad` of monic polynomials in `Fq[X]` (the monic irreducible divisors of a discriminant
`δ ≠ 0`) such that every monic irreducible `π ∉ bad` is unramified at every prime `P` of
`O_K` above `π`: `π ∉ P²`. -/
theorem exists_finite_unramified_excluded
    [FiniteDimensional (RatFunc Fq) K] [Algebra.IsSeparable (RatFunc Fq) K] :
    ∃ bad : Finset (Fq[X]),
      ∀ π : Fq[X], π.Monic → Irreducible π → π ∉ bad →
        ∀ P : Ideal (integralClosure Fq[X] K), P.IsPrime →
          P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π} →
            algebraMap Fq[X] (integralClosure Fq[X] K) π ∉ P ^ 2 := by
  classical
  obtain ⟨δ, hδ0, hδ⟩ := exists_disc_unramified (Fq := Fq) (K := K)
  haveI : Fintype (Polynomial Fq)ˣ := by
    refine Fintype.ofInjective
      (fun u : (Polynomial Fq)ˣ => (u : Polynomial Fq).coeff 0) ?_
    intro u v huv
    apply Units.ext
    have hu : (u : Polynomial Fq) = Polynomial.C ((u : Polynomial Fq).coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero
        (Polynomial.natDegree_eq_zero_of_isUnit ⟨u, rfl⟩)
    have hv : (v : Polynomial Fq) = Polynomial.C ((v : Polynomial Fq).coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero
        (Polynomial.natDegree_eq_zero_of_isUnit ⟨v, rfl⟩)
    rw [hu, hv]
    simp [huv]
  haveI : Fintype {x : Polynomial Fq // x ∣ δ} :=
    UniqueFactorizationMonoid.fintypeSubtypeDvd δ hδ0
  let bad : Finset (Polynomial Fq) :=
    Finset.univ.image (fun x : {x : Polynomial Fq // x ∣ δ} => x.1)
  refine ⟨bad, fun π hm hi hnot P hP hPπ => ?_⟩
  by_contra hram
  have hdiv : π ∣ δ := by
    by_contra hnd
    exact hδ π hi hnd P hP hPπ hram
  exact hnot (Finset.mem_image.mpr ⟨⟨π, hdiv⟩, Finset.mem_univ _, rfl⟩)

end CarlitzAxSchanuel

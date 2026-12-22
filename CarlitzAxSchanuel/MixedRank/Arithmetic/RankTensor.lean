module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.RankField

@[expose] public section

set_option warningAsError false

/-!
# Semilinear Frobenius descent for rank-specific tensor fields

We define the semilinear Frobenius map
`K ⊗_{kBlock K r} K → K ⊗_{kRankPow K p m r} K`, `a ⊗ b ↦ a^{p^m} ⊗ b^{p^m}`, well-defined
because `(kBlock K r)^{p^m} ⊆ kRankPow K p m r`. In a perfect field containing the `q^r`-fixed
constants, the inverse Frobenius map on tensor factors is a left inverse, hence the Frobenius
map is injective.
-/

namespace CarlitzAxSchanuel

open scoped TensorProduct

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {K : Type*} [Field K] [Algebra (RatFunc Fq) K]
variable {p : ℕ} [Fact p.Prime] [CharP K p]

/-- The canonical algebra structure of any field extension `L` as a module over
`kBlock L r`. -/
noncomputable local instance kBlockAlgebraInst (L : Type*) [Field L]
    [Algebra (RatFunc Fq) L] (r : ℕ) : Algebra (kBlock (Fq := Fq) L r) L :=
  Subfield.toAlgebra (kBlock (Fq := Fq) L r)

/-- The canonical algebra structure of any field extension `L` as a module over
`kRankPow L p m r`. -/
noncomputable local instance kRankPowAlgebraInst (L : Type*) [Field L]
    [Algebra (RatFunc Fq) L] [CharP L p] (m r : ℕ) :
    Algebra (kRankPow (Fq := Fq) L p m r) L :=
  Subfield.toAlgebra (kRankPow (Fq := Fq) L p m r)

/-- The ring homomorphism `kBlock K r → kRankPow K p m r` given by the `p^m`-th power map. -/
noncomputable def kBlockFrobHom (m r : ℕ) :
    kBlock (Fq := Fq) K r →+* kRankPow (Fq := Fq) K p m r :=
  RingHom.codRestrict
    ((iterateFrobenius K p m).comp (Subfield.subtype (kBlock (Fq := Fq) K r)))
    (kRankPow (Fq := Fq) K p m r)
    (fun c => by
      change iterateFrobenius K p m (c : K) ∈ kRankPow (Fq := Fq) K p m r
      exact kBlock_map_frob_le_kRankPow (Fq := Fq) (K := K) (p := p) m r
        (Subfield.mem_map.mpr ⟨(c : K), c.2, rfl⟩))

/-- The inverse Frobenius ring homomorphism `kRankPow K p m r → kBlock K r`, available under
the constant-field hypothesis and in a perfect field. -/
noncomputable def kRankPowInvHom [PerfectRing K p] (m r : ℕ) (hr : 0 < r)
    (hconst : ({y : K | y ^ (qRank (Fq := Fq) r) = y} : Set K).ncard =
      qRank (Fq := Fq) r) :
    kRankPow (Fq := Fq) K p m r →+* kBlock (Fq := Fq) K r :=
  RingHom.codRestrict
    (((iterateFrobeniusEquiv K p m).symm : K ≃+* K).toRingHom.comp
      (Subfield.subtype (kRankPow (Fq := Fq) K p m r)))
    (kBlock (Fq := Fq) K r)
    (fun s => by
      have hmem : (s : K) ∈ (kBlock (Fq := Fq) K r).map (iterateFrobenius K p m) := by
        rw [← kRankPow_eq_kBlock_map_frob_of_hconst (Fq := Fq) (K := K) (p := p)
          m r hr hconst]
        exact s.2
      obtain ⟨c, hc, hcval⟩ := Subfield.mem_map.mp hmem
      have hcval' : iterateFrobenius K p m c = (s : K) := hcval
      show (iterateFrobeniusEquiv K p m).symm (s : K) ∈ kBlock (Fq := Fq) K r
      rw [← hcval']
      have happ : (iterateFrobeniusEquiv K p m) c = iterateFrobenius K p m c := by
        simp [iterateFrobeniusEquiv_apply, iterateFrobenius_def]
      rw [← happ, RingEquiv.symm_apply_apply]
      exact hc)

@[simp] theorem kBlockFrobHom_apply (m r : ℕ) (c : kBlock (Fq := Fq) K r) :
    ((kBlockFrobHom (Fq := Fq) (K := K) (p := p) m r c :
        kRankPow (Fq := Fq) K p m r) : K) =
      iterateFrobenius K p m (c : K) := rfl

@[simp] theorem kRankPowInvHom_apply [PerfectRing K p] (m r : ℕ) (hr : 0 < r)
    (hconst : ({y : K | y ^ (qRank (Fq := Fq) r) = y} : Set K).ncard =
      qRank (Fq := Fq) r) (s : kRankPow (Fq := Fq) K p m r) :
    ((kRankPowInvHom (Fq := Fq) (K := K) (p := p) m r hr hconst s :
        kBlock (Fq := Fq) K r) : K) =
      (iterateFrobeniusEquiv K p m).symm (s : K) := rfl

theorem kRankPowInvHom_comp_frobHom [PerfectRing K p] (m r : ℕ) (hr : 0 < r)
    (hconst : ({y : K | y ^ (qRank (Fq := Fq) r) = y} : Set K).ncard =
      qRank (Fq := Fq) r) :
    (kRankPowInvHom (Fq := Fq) (K := K) (p := p) m r hr hconst).comp
        (kBlockFrobHom (Fq := Fq) (K := K) (p := p) m r) = RingHom.id _ := by
  ext c
  change (iterateFrobeniusEquiv K p m).symm
      (iterateFrobenius K p m (c : K)) = (c : K)
  have happ : (iterateFrobeniusEquiv K p m) (c : K) =
      iterateFrobenius K p m (c : K) := by
    simp [iterateFrobeniusEquiv_apply, iterateFrobenius_def]
  rw [← happ, RingEquiv.symm_apply_apply]

/-- The `p^m`-Frobenius map `K → K` viewed as semilinear over
`kBlock K r → kRankPow K p m r`. -/
noncomputable def frobSemilinear (m r : ℕ) :
    K →ₛₗ[kBlockFrobHom (Fq := Fq) (K := K) (p := p) m r] K :=
  { toFun := fun x => x ^ (p ^ m)
    map_add' := fun x y => by
      simpa only [iterateFrobenius_def] using map_add (iterateFrobenius K p m) x y
    map_smul' := fun c x => by
      change ((c : K) * x) ^ (p ^ m) =
        ((kBlockFrobHom (Fq := Fq) (K := K) (p := p) m r c :
          kRankPow (Fq := Fq) K p m r) : K) * x ^ (p ^ m)
      rw [kBlockFrobHom_apply, iterateFrobenius_def, mul_pow] }

/-- The inverse Frobenius map `K → K` viewed as semilinear over
`kRankPow K p m r → kBlock K r`. -/
noncomputable def invFrobSemilinear [PerfectRing K p] (m r : ℕ) (hr : 0 < r)
    (hconst : ({y : K | y ^ (qRank (Fq := Fq) r) = y} : Set K).ncard =
      qRank (Fq := Fq) r) :
    K →ₛₗ[kRankPowInvHom (Fq := Fq) (K := K) (p := p) m r hr hconst] K :=
  { toFun := fun x => (iterateFrobeniusEquiv K p m).symm x
    map_add' := fun x y => map_add (iterateFrobeniusEquiv K p m).symm x y
    map_smul' := fun s x => by
      change (iterateFrobeniusEquiv K p m).symm ((s : K) * x) =
        ((kRankPowInvHom (Fq := Fq) (K := K) (p := p) m r hr hconst s :
          kBlock (Fq := Fq) K r) : K) *
          (iterateFrobeniusEquiv K p m).symm x
      rw [kRankPowInvHom_apply, map_mul] }

/-- The semilinear Frobenius map on tensor factors
`K ⊗_{kBlock K r} K → K ⊗_{kRankPow K p m r} K`, sending `a ⊗ b` to
`a^{p^m} ⊗ b^{p^m}`. -/
noncomputable def tensorFrobenius (m r : ℕ) :
    K ⊗[kBlock (Fq := Fq) K r] K →ₛₗ[kBlockFrobHom (Fq := Fq) (K := K) (p := p) m r]
      K ⊗[kRankPow (Fq := Fq) K p m r] K :=
  TensorProduct.map (frobSemilinear (Fq := Fq) (K := K) (p := p) m r)
    (frobSemilinear (Fq := Fq) (K := K) (p := p) m r)

@[simp] theorem tensorFrobenius_tmul (m r : ℕ) (a b : K) :
    tensorFrobenius (Fq := Fq) (K := K) (p := p) m r
        (a ⊗ₜ[kBlock (Fq := Fq) K r] b) =
      (a ^ (p ^ m) : K) ⊗ₜ[kRankPow (Fq := Fq) K p m r] (b ^ (p ^ m) : K) := rfl

/-- The inverse Frobenius map on tensor factors
`K ⊗_{kRankPow K p m r} K → K ⊗_{kBlock K r} K`. -/
noncomputable def tensorFrobeniusInv [PerfectRing K p] (m r : ℕ) (hr : 0 < r)
    (hconst : ({y : K | y ^ (qRank (Fq := Fq) r) = y} : Set K).ncard =
      qRank (Fq := Fq) r) :
    K ⊗[kRankPow (Fq := Fq) K p m r] K →ₛₗ[
        kRankPowInvHom (Fq := Fq) (K := K) (p := p) m r hr hconst]
      K ⊗[kBlock (Fq := Fq) K r] K :=
  TensorProduct.map (invFrobSemilinear (Fq := Fq) (K := K) (p := p) m r hr hconst)
    (invFrobSemilinear (Fq := Fq) (K := K) (p := p) m r hr hconst)

@[simp] theorem tensorFrobeniusInv_tmul [PerfectRing K p] (m r : ℕ) (hr : 0 < r)
    (hconst : ({y : K | y ^ (qRank (Fq := Fq) r) = y} : Set K).ncard =
      qRank (Fq := Fq) r) (a b : K) :
    tensorFrobeniusInv (Fq := Fq) (K := K) (p := p) m r hr hconst
        (a ⊗ₜ[kRankPow (Fq := Fq) K p m r] b) =
      (iterateFrobeniusEquiv K p m).symm a ⊗ₜ[kBlock (Fq := Fq) K r]
        (iterateFrobeniusEquiv K p m).symm b := rfl

/-- Under the constant-field hypothesis and in a perfect field, the semilinear
Frobenius map on tensor factors is injective. -/
theorem tensorFrobenius_injective [PerfectRing K p] (m r : ℕ) (hr : 0 < r)
    (hconst : ({y : K | y ^ (qRank (Fq := Fq) r) = y} : Set K).ncard =
      qRank (Fq := Fq) r) :
    Function.Injective (tensorFrobenius (Fq := Fq) (K := K) (p := p) m r) := by
  have happ : ∀ x : K, (iterateFrobeniusEquiv K p m) x = x ^ (p ^ m) := by
    intro x
    simp [iterateFrobeniusEquiv_apply, iterateFrobenius_def]
  have hleft : ∀ z : K ⊗[kBlock (Fq := Fq) K r] K,
      tensorFrobeniusInv (Fq := Fq) (K := K) (p := p) m r hr hconst
          (tensorFrobenius (Fq := Fq) (K := K) (p := p) m r z) = z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
        rw [tensorFrobenius_tmul, tensorFrobeniusInv_tmul]
        simp only [← happ a, ← happ b, RingEquiv.symm_apply_apply]
    | add x y hx hy =>
        rw [map_add, map_add, hx, hy]
  intro x y hxy
  have h := congrArg (tensorFrobeniusInv (Fq := Fq) (K := K) (p := p) m r hr hconst) hxy
  simpa only [hleft] using h

/-- Injectivity on finite sums: if a finite sum of `p^m`-th-power tensors over
`kRankPow` vanishes, then the corresponding tensor sum over `kBlock` vanishes. -/
theorem tensor_eq_zero_of_pow_rank_of_sum [PerfectRing K p] (m r : ℕ) (hr : 0 < r)
    (hconst : ({y : K | y ^ (qRank (Fq := Fq) r) = y} : Set K).ncard =
      qRank (Fq := Fq) r) {n : ℕ} (a b : Fin n → K)
    (h0 : (∑ ν : Fin n, (a ν ^ (p ^ m) : K) ⊗ₜ[kRankPow (Fq := Fq) K p m r]
        (b ν ^ (p ^ m) : K)) = 0) :
    (∑ ν : Fin n, a ν ⊗ₜ[kBlock (Fq := Fq) K r] b ν :
      K ⊗[kBlock (Fq := Fq) K r] K) = 0 := by
  apply tensorFrobenius_injective (Fq := Fq) (K := K) (p := p) m r hr hconst
  rw [map_sum, map_zero]
  simpa only [tensorFrobenius_tmul] using h0

/-- Rank-specific generalization of `tensor_eq_zero_of_pow`: a vanishing
sum of `p^m`-th-power tensors over `kRankPow` in a finite model `E` descends along an algebra
map `ι: E → K` to vanishing of the tensor sum over `kBlock K r`, in a perfect field `K`
satisfying the constant-field hypothesis. -/
theorem tensor_eq_zero_of_pow_rank [PerfectRing K p]
    {E : Type*} [Field E] [Algebra (RatFunc Fq) E] [CharP E p]
    (ι : E →ₐ[RatFunc Fq] K) (m r : ℕ) (hr : 0 < r)
    (hconst : ({y : K | y ^ (qRank (Fq := Fq) r) = y} : Set K).ncard =
      qRank (Fq := Fq) r)
    {n : ℕ} (a b : Fin n → K) (a' b' : Fin n → E)
    (ha : ∀ ν, ι (a' ν) = a ν ^ (p ^ m)) (hb : ∀ ν, ι (b' ν) = b ν ^ (p ^ m))
    (h0 : (∑ ν : Fin n, a' ν ⊗ₜ[kRankPow (Fq := Fq) E p m r] b' ν :
      E ⊗[kRankPow (Fq := Fq) E p m r] E) = 0) :
    (∑ ν : Fin n, a ν ⊗ₜ[kBlock (Fq := Fq) K r] b ν :
      K ⊗[kBlock (Fq := Fq) K r] K) = 0 := by
  have hmap : ∀ x ∈ kRankPow (Fq := Fq) E p m r,
      ι x ∈ kRankPow (Fq := Fq) K p m r := by
    intro x hx
    refine Subfield.closure_induction
      (motive := fun y _ => ι y ∈ kRankPow (Fq := Fq) K p m r)
      ?_ ?_ ?_ ?_ ?_ ?_ hx
    · intro y hy
      rcases hy with ⟨c, rfl⟩ | hy
      · change ι (iterateFrobenius E p m (algebraMap (RatFunc Fq) E c)) ∈
          kRankPow (Fq := Fq) K p m r
        have h1 : ι (iterateFrobenius E p m (algebraMap (RatFunc Fq) E c)) =
            iterateFrobenius K p m (algebraMap (RatFunc Fq) K c) := by
          rw [iterateFrobenius_def, map_pow, ι.commutes c, ← iterateFrobenius_def]
        rw [h1]
        exact kPow_le_kRankPow (Fq := Fq) (K := K) (p := p) m r
          (RingHom.mem_fieldRange.mpr ⟨c, rfl⟩)
      · apply fixed_mem_kRankPow (Fq := Fq) (K := K) (p := p) m r
        rw [← map_pow, hy]
    · simp
    · intro x y _ _ hx hy
      rw [map_add]
      exact (kRankPow (Fq := Fq) K p m r).add_mem hx hy
    · intro x _ hx
      rw [map_neg]
      exact (kRankPow (Fq := Fq) K p m r).neg_mem hx
    · intro x _ hx
      rw [map_inv₀]
      exact (kRankPow (Fq := Fq) K p m r).inv_mem hx
    · intro x y _ _ hx hy
      rw [map_mul]
      exact (kRankPow (Fq := Fq) K p m r).mul_mem hx hy
  let σ : kRankPow (Fq := Fq) E p m r →+* kRankPow (Fq := Fq) K p m r :=
    RingHom.codRestrict
      (ι.toRingHom.comp (Subfield.subtype (kRankPow (Fq := Fq) E p m r)))
      (kRankPow (Fq := Fq) K p m r)
      (fun s => hmap s.1 s.2)
  let ιs : E →ₛₗ[σ] K :=
    { toFun := fun x => ι x
      map_add' := fun x y => map_add ι x y
      map_smul' := fun s x => by
        change ι ((s : E) * x) = ι (s : E) * ι x
        exact map_mul ι (s : E) x }
  let Φ : E ⊗[kRankPow (Fq := Fq) E p m r] E →ₛₗ[σ]
      K ⊗[kRankPow (Fq := Fq) K p m r] K :=
    TensorProduct.map ιs ιs
  have hmap0 : Φ (∑ ν : Fin n, a' ν ⊗ₜ[kRankPow (Fq := Fq) E p m r] b' ν) = 0 := by
    rw [h0, map_zero]
  rw [map_sum] at hmap0
  have hsum : (∑ ν : Fin n, (a ν ^ (p ^ m) : K) ⊗ₜ[kRankPow (Fq := Fq) K p m r]
      (b ν ^ (p ^ m) : K)) = 0 := by
    refine Eq.trans ?_ hmap0
    refine Finset.sum_congr rfl fun ν _ => ?_
    change (a ν ^ (p ^ m) : K) ⊗ₜ[kRankPow (Fq := Fq) K p m r]
        (b ν ^ (p ^ m) : K) =
      TensorProduct.map ιs ιs (a' ν ⊗ₜ[kRankPow (Fq := Fq) E p m r] b' ν)
    rw [TensorProduct.map_tmul]
    change (a ν ^ (p ^ m) : K) ⊗ₜ[kRankPow (Fq := Fq) K p m r]
        (b ν ^ (p ^ m) : K) =
      ι (a' ν) ⊗ₜ[kRankPow (Fq := Fq) K p m r] ι (b' ν)
    rw [ha ν, hb ν]
  exact tensor_eq_zero_of_pow_rank_of_sum (Fq := Fq) (K := K) (p := p) m r hr hconst a b hsum

end CarlitzAxSchanuel

module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.Count
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section

set_option warningAsError false

/-!
# Conjugate-factor twists

The coefficient-twist polynomials used in the conjugate-factor count.
-/

namespace CarlitzAxSchanuel

open Polynomial

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Fql : Type*} [Field Fql] [Algebra Fq Fql] [FiniteDimensional Fq Fql]
  [Algebra.IsAlgebraic Fq Fql]

/-- The twist raises every coefficient to the `q^a`-th power. -/
theorem frobTwistPoly_coeff (a : ℕ) (g : Fql[X]) (m : ℕ) :
    (frobTwistPoly (Fq := Fq) a g).coeff m =
      (g.coeff m) ^ (Fintype.card Fq ^ a) := by
  simp [frobTwistPoly, Polynomial.coeff_map, AlgEquiv.coe_pow,
    FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]

/-- The twist at `a = 0` is the identity. -/
theorem frobTwistPoly_zero (g : Fql[X]) :
    frobTwistPoly (Fq := Fq) 0 g = g := by
  ext m
  rw [frobTwistPoly_coeff]
  simp

/-- Twists compose additively. -/
theorem frobTwistPoly_add (a b : ℕ) (g : Fql[X]) :
    frobTwistPoly (Fq := Fq) a (frobTwistPoly (Fq := Fq) b g) =
      frobTwistPoly (Fq := Fq) (a + b) g := by
  ext m
  rw [frobTwistPoly_coeff, frobTwistPoly_coeff, frobTwistPoly_coeff]
  calc
    (g.coeff m ^ (Fintype.card Fq ^ b)) ^ (Fintype.card Fq ^ a) =
        g.coeff m ^ (Fintype.card Fq ^ b * Fintype.card Fq ^ a) := by rw [pow_mul]
    _ = g.coeff m ^ (Fintype.card Fq ^ (b + a)) := by rw [← Nat.pow_add]
    _ = g.coeff m ^ (Fintype.card Fq ^ (a + b)) := by rw [Nat.add_comm b a]

/-- The twist is a ring homomorphism on polynomials. -/
theorem frobTwistPoly_add_poly (a : ℕ) (g h : Fql[X]) :
    frobTwistPoly (Fq := Fq) a (g + h) =
      frobTwistPoly (Fq := Fq) a g + frobTwistPoly (Fq := Fq) a h := by
  simp [frobTwistPoly]

theorem frobTwistPoly_mul_poly (a : ℕ) (g h : Fql[X]) :
    frobTwistPoly (Fq := Fq) a (g * h) =
      frobTwistPoly (Fq := Fq) a g * frobTwistPoly (Fq := Fq) a h := by
  simp [frobTwistPoly]

theorem frobTwistPoly_zero_poly (a : ℕ) :
    frobTwistPoly (Fq := Fq) a (0 : Fql[X]) = 0 := by
  simp [frobTwistPoly]

theorem frobTwistPoly_one_poly (a : ℕ) :
    frobTwistPoly (Fq := Fq) a (1 : Fql[X]) = 1 := by
  simp [frobTwistPoly]

/-- Twists preserve monicity and degree of nonzero polynomials. -/
theorem frobTwistPoly_monic (a : ℕ) {g : Fql[X]} (hg : g.Monic) :
    (frobTwistPoly (Fq := Fq) a g).Monic := by
  simpa [frobTwistPoly] using hg.map
    ((FiniteField.frobeniusAlgEquivOfAlgebraic Fq Fql ^ a).toRingHom)

theorem frobTwistPoly_natDegree (a : ℕ) {g : Fql[X]} (hg : g ≠ 0) :
    (frobTwistPoly (Fq := Fq) a g).natDegree = g.natDegree := by
  unfold frobTwistPoly
  exact Polynomial.natDegree_map_eq_of_injective
    ((FiniteField.frobeniusAlgEquivOfAlgebraic Fq Fql ^ a).toRingHom).injective g

theorem frobTwistPoly_ne_zero (a : ℕ) {g : Fql[X]} (hg : g ≠ 0) :
    frobTwistPoly (Fq := Fq) a g ≠ 0 := by
  unfold frobTwistPoly
  exact (Polynomial.map_ne_zero_iff
    ((FiniteField.frobeniusAlgEquivOfAlgebraic Fq Fql ^ a).toRingHom).injective).2 hg

/-- Twists preserve divisibility. -/
theorem frobTwistPoly_dvd (a : ℕ) {g h : Fql[X]} (hgh : g ∣ h) :
    frobTwistPoly (Fq := Fq) a g ∣ frobTwistPoly (Fq := Fq) a h := by
  obtain ⟨k, rfl⟩ := hgh
  rw [frobTwistPoly_mul_poly]
  exact dvd_mul_right _ _

/-- Existence of an irreducible monic degree-`N/l` factor `g` of `π` over `Fql`
(for `l ∣ N`). -/
theorem exists_frobTwistPoly_factor_dvd (l N : ℕ) (hl : 0 < l) (hdiv : l ∣ N)
    (hfinrank : Module.finrank Fq Fql = l) {π : Fq[X]} (hπmonic : π.Monic)
    (hπirr : Irreducible π) (hπdeg : π.natDegree = N) :
    ∃ g : Fql[X], Irreducible g ∧ g.Monic ∧ g.natDegree = N / l ∧
      g ∣ π.map (algebraMap Fq Fql) := by
  classical
  letI : Fact (Irreducible π) := ⟨hπirr⟩
  letI : Module.Finite Fq (AdjoinRoot π) :=
    (AdjoinRoot.powerBasis hπirr.ne_zero).finite
  letI : Finite (AdjoinRoot π) := Module.finite_of_finite Fq
  have hKdim : Module.finrank Fq (AdjoinRoot π) = N := by
    calc
      Module.finrank Fq (AdjoinRoot π) = (AdjoinRoot.powerBasis hπirr.ne_zero).dim :=
        PowerBasis.finrank _
      _ = π.natDegree := rfl
      _ = N := hπdeg
  have hdivK : Module.finrank Fq Fql ∣ Module.finrank Fq (AdjoinRoot π) := by
    rw [hfinrank, hKdim]
    exact hdiv
  obtain ⟨φ⟩ :=
    FiniteField.nonempty_algHom_of_finrank_dvd (F := Fq) (K := Fql)
      (L := AdjoinRoot π) hdivK
  algebraize [φ.toRingHom]
  letI : Module.Finite Fql (AdjoinRoot π) := Module.Finite.right Fq Fql (AdjoinRoot π)
  let α : AdjoinRoot π := AdjoinRoot.root π
  have hprimitive : IntermediateField.adjoin Fq ({α} : Set (AdjoinRoot π)) = ⊤ := by
    simpa [α] using (IntermediateField.adjoin_root_eq_top (K := Fq) π)
  have hprimitive' : IntermediateField.adjoin Fql ({α} : Set (AdjoinRoot π)) = ⊤ :=
    IntermediateField.adjoin_eq_top_of_adjoin_eq_top Fq hprimitive
  have hdegree : (minpoly Fql α).natDegree = N / l := by
    have hαint : IsIntegral Fql α := IsIntegral.of_finite Fql α
    calc
      (minpoly Fql α).natDegree =
          Module.finrank Fql (IntermediateField.adjoin Fql ({α} : Set (AdjoinRoot π))) :=
        (IntermediateField.adjoin.finrank hαint).symm
      _ = Module.finrank Fql (AdjoinRoot π) := by rw [hprimitive']; simp
      _ = Module.finrank Fq (AdjoinRoot π) / Module.finrank Fq Fql :=
        (Module.finrank_div_finrank_cancel_left Fq Fql (AdjoinRoot π)
          (by rw [hfinrank]; exact hl.ne')).symm
      _ = N / l := by rw [hKdim, hfinrank]
  refine ⟨minpoly Fql α, minpoly.irreducible (IsIntegral.of_finite Fql α),
    minpoly.monic (IsIntegral.of_finite Fql α), hdegree, ?_⟩
  apply minpoly.dvd Fql α
  rw [Polynomial.aeval_map_algebraMap Fql α π]
  simpa [α] using AdjoinRoot.aeval_eq π

/-- A cyclic shift leaves a product over one full period unchanged. -/
private theorem prod_range_shift_eq {M : Type*} [CommMonoid M] (f : ℕ → M)
    {n : ℕ} (hn : 0 < n) (hperiod : f n = f 0) :
    (∏ i ∈ Finset.range n, f (i + 1)) = ∏ i ∈ Finset.range n, f i := by
  have hleft : (∏ i ∈ Finset.range n, f (i + 1)) =
      ∏ i ∈ Finset.Icc 1 n, f i := by
    apply Finset.prod_bij (fun i _ => i + 1)
    · intro i hi
      simp only [Finset.mem_range] at hi
      simp only [Finset.mem_Icc]
      omega
    · intro i hi j hj hij
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      refine ⟨j - 1, ?_, by omega⟩
      simp only [Finset.mem_range]
      omega
    · intro i hi
      rfl
  have hright : (∏ i ∈ Finset.range n, f i) =
      ∏ i ∈ Finset.Icc 0 (n - 1), f i := by
    apply Finset.prod_bij (fun i _ => i)
    · intro i hi
      simp only [Finset.mem_range] at hi
      simp only [Finset.mem_Icc]
      omega
    · intro i hi j hj hij
      exact hij
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      refine ⟨j, ?_, rfl⟩
      simp only [Finset.mem_range]
      omega
    · intro i hi
      rfl
  have hleftIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hrightIcc : Finset.Icc 0 (n - 1) = insert 0 (Finset.Icc 1 (n - 1)) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnmem : n ∉ Finset.Icc 1 (n - 1) := by
    simp only [Finset.mem_Icc]
    omega
  have h0mem : 0 ∉ Finset.Icc 1 (n - 1) := by
    simp only [Finset.mem_Icc]
    omega
  calc
    (∏ i ∈ Finset.range n, f (i + 1)) = ∏ i ∈ Finset.Icc 1 n, f i := hleft
    _ = f n * ∏ i ∈ Finset.Icc 1 (n - 1), f i := by
      rw [hleftIcc, Finset.prod_insert hnmem]
    _ = f 0 * ∏ i ∈ Finset.Icc 1 (n - 1), f i := by rw [hperiod]
    _ = ∏ i ∈ Finset.Icc 0 (n - 1), f i := by
      rw [hrightIcc, Finset.prod_insert h0mem]
    _ = ∏ i ∈ Finset.range n, f i := hright.symm

/-- The Frobenius orbit product of a degree-`N/l` irreducible factor `g` of `π` over
`Fql` equals `π.map`. -/
theorem frobTwistPoly_orbit_product_eq (l N : ℕ) (hl : 0 < l) (hdiv : l ∣ N)
    (hfinrank : Module.finrank Fq Fql = l) {π : Fq[X]} (hπmonic : π.Monic)
    (hπirr : Irreducible π) (hπdeg : π.natDegree = N) {g : Fql[X]}
    (hgirr : Irreducible g) (hgmonic : g.Monic) (hgdeg : g.natDegree = N / l)
    (hgdvd : g ∣ π.map (algebraMap Fq Fql)) :
    π.map (algebraMap Fq Fql) =
      ∏ a ∈ Finset.range l, frobTwistPoly (Fq := Fq) a g := by
  classical
  letI : Finite Fql := Module.finite_of_finite Fq
  letI : Fintype Fql := Fintype.ofFinite Fql
  let H : Fql[X] := ∏ a ∈ Finset.range l, frobTwistPoly (Fq := Fq) a g
  have hcard : Fintype.card Fql = Fintype.card Fq ^ l := by
    rw [Module.card_eq_pow_finrank (K := Fq) (V := Fql), hfinrank]
  have hperiod : frobTwistPoly (Fq := Fq) l g = g := by
    ext n
    rw [frobTwistPoly_coeff, ← hcard]
    exact FiniteField.pow_card (g.coeff n)
  have hshift : frobTwistPoly (Fq := Fq) 1 H =
      ∏ a ∈ Finset.range l, frobTwistPoly (Fq := Fq) (a + 1) g := by
    calc
      frobTwistPoly (Fq := Fq) 1 H =
          ∏ a ∈ Finset.range l,
            frobTwistPoly (Fq := Fq) 1 (frobTwistPoly (Fq := Fq) a g) := by
              simp [H, frobTwistPoly, Polynomial.map_prod]
      _ = ∏ a ∈ Finset.range l, frobTwistPoly (Fq := Fq) (a + 1) g := by
        apply Finset.prod_congr rfl
        intro a ha
        rw [frobTwistPoly_add]
        congr 1
        omega
  have hHfixed : frobTwistPoly (Fq := Fq) 1 H = H := by
    calc
      frobTwistPoly (Fq := Fq) 1 H =
          ∏ a ∈ Finset.range l, frobTwistPoly (Fq := Fq) (a + 1) g := hshift
      _ = ∏ a ∈ Finset.range l, frobTwistPoly (Fq := Fq) a g :=
        prod_range_shift_eq (fun a => frobTwistPoly (Fq := Fq) a g) hl (by
          rw [hperiod, frobTwistPoly_zero])
      _ = H := rfl
  have hHmonic : H.Monic := by
    change (∏ a ∈ Finset.range l, frobTwistPoly (Fq := Fq) a g).leadingCoeff = 1
    rw [Polynomial.leadingCoeff_prod]
    simp [frobTwistPoly_monic, hgmonic]
  have hHdegree : H.natDegree = N := by
    change (∏ a ∈ Finset.range l, frobTwistPoly (Fq := Fq) a g).natDegree = N
    rw [Polynomial.natDegree_prod (Finset.range l)
      (fun a => frobTwistPoly (Fq := Fq) a g) (by
        intro a ha
        exact frobTwistPoly_ne_zero a hgirr.ne_zero)]
    simp [frobTwistPoly_natDegree, hgirr.ne_zero, hgdeg, Nat.mul_div_cancel' hdiv]
  have hcoefffixed (n : ℕ) : (H.coeff n) ^ Fintype.card Fq = H.coeff n := by
    have h := congrArg (fun p : Fql[X] => p.coeff n) hHfixed
    simpa [frobTwistPoly_coeff] using h
  have hcoeffrange (n : ℕ) : ∃ b : Fq, algebraMap Fq Fql b = H.coeff n := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed (F := Fq) (E := Fql) (H.coeff n)).2
    intro σ
    have hτ :
        (FiniteField.frobeniusAlgEquivOfAlgebraic Fq Fql) (H.coeff n) = H.coeff n := by
      rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
      exact hcoefffixed n
    have hτpow : ∀ k : ℕ,
        (FiniteField.frobeniusAlgEquivOfAlgebraic Fq Fql ^ k) (H.coeff n) = H.coeff n := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => simp [pow_succ, ih, hτ]
    obtain ⟨i, hi⟩ :=
      (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow Fq Fql).2 σ
    rw [← hi]
    exact hτpow i.val
  choose b hb using hcoeffrange
  let c : ℕ →₀ Fq := Finsupp.onFinset H.support b (by
    intro n hbnz
    apply Polynomial.mem_support_iff.mpr
    intro hcoeffzero
    apply hbnz
    apply (algebraMap Fq Fql).injective
    rw [map_zero, hb n, hcoeffzero])
  let h : Fq[X] := Polynomial.ofFinsupp (AddMonoidAlgebra.ofCoeff c)
  have hmap : h.map (algebraMap Fq Fql) = H := by
    ext n
    simp [h, c, Polynomial.coeff_ofFinsupp, AddMonoidAlgebra.coeff, hb]
  have hmonic : h.Monic := by
    apply (Polynomial.monic_map_iff (f := algebraMap Fq Fql) (p := h)).mp
    rw [hmap]
    exact hHmonic
  have hdegree : h.natDegree = N := by
    calc
      h.natDegree = (h.map (algebraMap Fq Fql)).natDegree :=
        (Polynomial.natDegree_map_eq_of_injective (algebraMap Fq Fql).injective h).symm
      _ = H.natDegree := by rw [hmap]
      _ = N := hHdegree
  have hgdvdH : g ∣ H := by
    dsimp [H]
    simpa [frobTwistPoly_zero] using
      (Finset.dvd_prod_of_mem (f := fun a => frobTwistPoly (Fq := Fq) a g)
        (Finset.mem_range.mpr hl))
  have hπdvd : π ∣ h := by
    by_contra hπnotdvd
    have hcoprime : IsCoprime π h := hπirr.coprime_iff_not_dvd.mpr hπnotdvd
    have hcoprimeMap := hcoprime.map (Polynomial.mapRingHom (algebraMap Fq Fql))
    have hghmap : g ∣ h.map (algebraMap Fq Fql) := by
      rw [hmap]
      exact hgdvdH
    have hNpos : 0 < N := hπdeg ▸ hπirr.natDegree_pos
    have hldle : l ≤ N := Nat.le_of_dvd hNpos hdiv
    have hgdegreepos : 0 < N / l := Nat.div_pos hldle hl
    have hgnonunit : ¬ IsUnit g := by
      intro hgunit
      have hdegreezero := Polynomial.natDegree_eq_zero_of_isUnit hgunit
      rw [hgdeg] at hdegreezero
      omega
    exact hgnonunit (hcoprimeMap.isUnit_of_dvd' hgdvd hghmap)
  have heq : h = π := by
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hπmonic hmonic hπdvd (by
      rw [hdegree, hπdeg])
  calc
    π.map (algebraMap Fq Fql) = h.map (algebraMap Fq Fql) := by rw [heq]
    _ = ∏ a ∈ Finset.range l, frobTwistPoly (Fq := Fq) a g := hmap

/-- An irreducible degree-`N` polynomial over `Fq` splits over its degree-`l`
constant extension into the Frobenius orbit of one irreducible factor of degree `N/l`.
The extension degree is included explicitly because `Fql` ranges over arbitrary finite
extensions in this file. -/
theorem exists_frobTwistPoly_factorization (l N : ℕ) (hl : 0 < l) (hdiv : l ∣ N)
    (hfinrank : Module.finrank Fq Fql = l) {π : Fq[X]} (hπmonic : π.Monic)
    (hπirr : Irreducible π) (hπdeg : π.natDegree = N) :
    ∃ g : Fql[X], Irreducible g ∧ g.Monic ∧ g.natDegree = N / l ∧
      (π.map (algebraMap Fq Fql)) =
        ∏ a ∈ Finset.range l, frobTwistPoly (Fq := Fq) a g := by
  obtain ⟨g, hgirr, hgmonic, hgdeg, hgdvd⟩ :=
    exists_frobTwistPoly_factor_dvd l N hl hdiv hfinrank hπmonic hπirr hπdeg
  exact ⟨g, hgirr, hgmonic, hgdeg,
    frobTwistPoly_orbit_product_eq l N hl hdiv hfinrank hπmonic hπirr hπdeg
      hgirr hgmonic hgdeg hgdvd⟩

end CarlitzAxSchanuel

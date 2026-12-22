module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.DerivativeFactorization
public import CarlitzAxSchanuel.MixedRank.Arithmetic.Pole

@[expose] public section

set_option warningAsError false

set_option maxHeartbeats 1000000

/-!
# Residue form of the derivative factorization and `Urank`

For a degree-`N` irreducible `π ∈ Fq[X]` with a degree-`N/l` factor `g ∈ Fql[X]`, and
`r ∣ l`, the derivative of `twistOrbitProduct l r g` evaluated at a root `λ` of `g` agrees
with `Urank r N` evaluated at `λ` (the residue of `Urank r N` at primes above `π`).
-/

namespace CarlitzAxSchanuel

open Polynomial
open scoped Function

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- The `q`-Frobenius `Fq`-algebra endomorphism on an `Fq`-algebra, iterated `a` times, is
the `(card Fq)^a`-power map. -/
lemma frobeniusAlgHom_pow_apply {L : Type*} [Field L] [Algebra Fq L] (a : ℕ) (x : L) :
    (FiniteField.frobeniusAlgHom Fq L ^ a) x = x ^ (Fintype.card Fq ^ a) := by
  induction a with
  | zero => simp
  | succ a ih =>
      rw [pow_succ']
      change (FiniteField.frobeniusAlgHom Fq L)
        ((FiniteField.frobeniusAlgHom Fq L ^ a) x) = _
      rw [ih]
      change (x ^ (Fintype.card Fq ^ a)) ^ (Fintype.card Fq) =
        x ^ (Fintype.card Fq ^ (a + 1))
      rw [← pow_mul, pow_succ, mul_comm]

/-- Semilinear evaluation of a Frobenius twist `g^{(a)}`: twisting the coefficients by the
`q^a`-Frobenius and evaluating at the `q^a`-Frobenius of `x` equals applying the
`q^a`-Frobenius to the value of `g` at `x`. -/
lemma aeval_frobTwistPoly_frobeniusAlgHom_pow {Fql : Type*} [Field Fql] [Fintype Fql]
    [Algebra Fq Fql] [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql] {L : Type*} [Field L] [Algebra Fq L] [Algebra Fql L]
    [IsScalarTower Fq Fql L] (g : Fql[X]) (a : ℕ) (x : L) :
    Polynomial.aeval
        ((FiniteField.frobeniusAlgHom Fq L ^ a) x)
        (frobTwistPoly (Fq := Fq) a g) =
      (FiniteField.frobeniusAlgHom Fq L ^ a) (Polynomial.aeval x g) := by
  let σa : Fql →+* Fql :=
    ((FiniteField.frobeniusAlgEquivOfAlgebraic Fq Fql) ^ a).toRingHom
  let Φa : L →+* L := (FiniteField.frobeniusAlgHom Fq L ^ a).toRingHom
  have hmap : frobTwistPoly (Fq := Fq) a g = g.map σa := rfl
  have hcomp : (algebraMap Fql L).comp σa = Φa.comp (algebraMap Fql L) := by
    ext c
    have hΦ := frobeniusAlgHom_pow_apply (Fq := Fq) (L := L) a (algebraMap Fql L c)
    have hσ : σa c = c ^ (Fintype.card Fq ^ a) := by
      change ((FiniteField.frobeniusAlgEquivOfAlgebraic Fq Fql) ^ a) c =
        c ^ (Fintype.card Fq ^ a)
      rw [AlgEquiv.coe_pow]
      exact congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate Fq Fql a) c
    change algebraMap Fql L (σa c) = Φa (algebraMap Fql L c)
    change algebraMap Fql L (σa c) =
      (FiniteField.frobeniusAlgHom Fq L ^ a) (algebraMap Fql L c)
    rw [hσ, hΦ, map_pow]
  rw [hmap, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
  exact (Polynomial.hom_eval₂ g (algebraMap Fql L) Φa x).symm

/-- Reindex the twist-orbit product over the multiples of `r` by `m < l / r`. -/
lemma twistOrbitProduct_eq_prod_range {Fql : Type*} [Field Fql] [Fintype Fql]
    [Algebra Fq Fql] [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    (g : Fql[X]) (l r : ℕ) (hr : 0 < r) (hrl : r ∣ l) :
    twistOrbitProduct (Fq := Fq) l r g =
      ∏ m ∈ Finset.range (l / r), frobTwistPoly (Fq := Fq) (r * m) g := by
  classical
  rw [twistOrbitProduct]
  let s : Finset ℕ := (Finset.range l).filter (fun a => r ∣ a)
  symm
  change (∏ m ∈ Finset.range (l / r), frobTwistPoly (Fq := Fq) (r * m) g) =
    ∏ a ∈ s, frobTwistPoly (Fq := Fq) a g
  refine Finset.prod_bij (fun m _ => r * m) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_range] at hm
    simp only [s, Finset.mem_filter, Finset.mem_range]
    have h1 : r * m < r * (l / r) := Nat.mul_lt_mul_of_pos_left hm hr
    have h2 : r * (l / r) = l := Nat.mul_div_cancel' hrl
    exact ⟨h1.trans_eq h2, ⟨m, rfl⟩⟩
  · intro m1 _ m2 _ h
    exact Nat.eq_of_mul_eq_mul_left hr h
  · intro a ha
    simp only [s, Finset.mem_filter, Finset.mem_range] at ha
    obtain ⟨m, rfl⟩ := ha.2
    have hmlt : m < l / r := by
      have h2 : r * (l / r) = l := Nat.mul_div_cancel' hrl
      have h1 : r * m < r * (l / r) := by
        rw [h2]
        exact ha.1
      exact Nat.lt_of_mul_lt_mul_left h1
    exact ⟨m, Finset.mem_range.mpr hmlt, rfl⟩
  · intro m _
    rfl

/-- Evaluate `Urank r N` at an element with `x^(q^N)=x`. -/
lemma aeval_Urank_eq_prod {L : Type*} [Field L] [Algebra Fq L] (r N : ℕ) (x : L)
    (hxN : x ^ (Fintype.card Fq ^ N) = x) :
    Polynomial.aeval x (Urank (Fq := Fq) r N) =
      ∏ i ∈ Finset.Ico 1 (N / r),
        (x - x ^ (Fintype.card Fq ^ (r * i))) := by
  rw [Urank, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hT : Polynomial.aeval x (Carlitz.Tpow (Fq := Fq) N) = x := by
    change Polynomial.aeval x (Polynomial.X ^ (Carlitz.q Fq ^ N)) = x
    rw [map_pow, Polynomial.aeval_X]
    change x ^ (Fintype.card Fq ^ N) = x
    exact hxN
  have hTi : Polynomial.aeval x (Carlitz.Tpow (Fq := Fq) (r * i)) =
      x ^ (Fintype.card Fq ^ (r * i)) := by
    change Polynomial.aeval x (Polynomial.X ^ (Carlitz.q Fq ^ (r * i))) = _
    rw [map_pow, Polynomial.aeval_X]
    rfl
  rw [map_sub, hT, hTi]

/-- In the residue field `AdjoinRoot g` (a root of `g` over `Fql`), the derivative
of the twist-orbit product `∏_{a<l, r∣a} g^{(a)}` at the root `λ` of `g` equals the residue
of `Urank r N` at `λ` (a primality-independent polynomial identity at a root of `g`). -/
theorem aeval_derivative_twistOrbitProduct_eq_aeval_Urank
    {Fql : Type*} [Field Fql] [Fintype Fql]
    [Algebra Fq Fql] [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    {l N r : ℕ} (hl : 0 < l) (hfinrank : Module.finrank Fq Fql = l)
    (hdiv : l ∣ N) (hr : 0 < r) (hrl : r ∣ l)
    {π : Fq[X]} (hπmonic : π.Monic) (hπirr : Irreducible π) (hπdeg : π.natDegree = N)
    {g : Fql[X]} (hgirr : Irreducible g) (hgmonic : g.Monic)
    (hgdeg : g.natDegree = N / l) (hgdvd : g ∣ π.map (algebraMap Fq Fql)) :
    Polynomial.aeval (AdjoinRoot.root g)
        (Polynomial.derivative (twistOrbitProduct (Fq := Fq) l r g)) =
      Polynomial.aeval (AdjoinRoot.root g) (Urank (Fq := Fq) r N) := by
  classical
  let L := AdjoinRoot g
  letI : Fact (Irreducible g) := ⟨hgirr⟩
  let lam : L := AdjoinRoot.root g
  have hgne : g ≠ 0 := hgirr.ne_zero
  haveI : IsScalarTower Fq Fql L :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hrootg : Polynomial.aeval lam g = 0 := by
    change Polynomial.aeval (AdjoinRoot.root g) g = 0
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  -- A root of `g` is a root of `π`, hence its minimal polynomial over `Fq` is `π`.
  have hπeval : Polynomial.aeval lam π = 0 := by
    rw [← Polynomial.aeval_map_algebraMap (A := Fql) lam π]
    obtain ⟨qpoly, hqpoly⟩ := hgdvd
    rw [hqpoly, Polynomial.aeval_mul]
    rw [hrootg, zero_mul]
  have hminpoly_fq_eq : minpoly Fq lam = π :=
    (minpoly.eq_of_irreducible_of_monic hπirr hπeval hπmonic).symm
  -- `lam^(q^N) = lam`.
  have hpowN : lam ^ (Fintype.card Fq ^ N) = lam := by
    have hπdvd : π ∣ Polynomial.X ^ (Fintype.card Fq ^ N) - Polynomial.X := by
      have hcard : Nat.card Fq = Fintype.card Fq := Nat.card_eq_fintype_card
      have h := (hπirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := N)).mp
        (by rw [hπdeg])
      simpa [hcard] using h
    have hrootP : Polynomial.aeval lam
        ((Polynomial.X ^ (Fintype.card Fq ^ N) - Polynomial.X : Fq[X])) = 0 := by
      obtain ⟨qpoly, hqpoly⟩ := hπdvd
      rw [hqpoly, Polynomial.aeval_mul, hπeval, zero_mul]
    have hsub : lam ^ (Fintype.card Fq ^ N) - lam = 0 := by
      simpa using hrootP
    exact sub_eq_zero.mp hsub
  -- Fixed powers of the `q`-Frobenius characterize the degree `N`.
  have hfix_iff : ∀ k : ℕ, lam ^ (Fintype.card Fq ^ k) = lam ↔ N ∣ k := by
    intro k
    constructor
    · intro hfix
      have hrootP : Polynomial.aeval lam
          ((Polynomial.X ^ (Fintype.card Fq ^ k) - Polynomial.X : Fq[X])) = 0 := by
        have hsub : lam ^ (Fintype.card Fq ^ k) - lam = 0 := sub_eq_zero.mpr hfix
        simpa using hsub
      have hdvd_min : minpoly Fq lam ∣
          Polynomial.X ^ (Fintype.card Fq ^ k) - Polynomial.X :=
        minpoly.dvd Fq lam hrootP
      have hdvd : π ∣ Polynomial.X ^ (Fintype.card Fq ^ k) - Polynomial.X := by
        rwa [hminpoly_fq_eq] at hdvd_min
      have hcard : Nat.card Fq = Fintype.card Fq := Nat.card_eq_fintype_card
      have hdvd' : π ∣ Polynomial.X ^ (Nat.card Fq) ^ k - Polynomial.X := by
        simpa [hcard] using hdvd
      have hndeg : π.natDegree ∣ k :=
        hπirr.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X hdvd'
      rwa [hπdeg] at hndeg
    · intro hNk
      obtain ⟨t, rfl⟩ := hNk
      induction t with
      | zero => simp
      | succ t ih =>
          rw [Nat.mul_succ, pow_add, pow_mul, ih, hpowN]
  -- Distinct powers `lam^(q^a)` for `a < N`.
  have hpow_inj : ∀ a b : ℕ, a < N → b < N →
      lam ^ (Fintype.card Fq ^ a) = lam ^ (Fintype.card Fq ^ b) → a = b := by
    intro a b ha hb hab
    rcases lt_trichotomy a b with hlt | heq | hgt
    · have hdiff : lam ^ (Fintype.card Fq ^ (b - a)) = lam := by
        have h1 := congrArg (fun z : L => z ^ (Fintype.card Fq ^ (N - a))) hab
        have hL : (lam ^ (Fintype.card Fq ^ a)) ^ (Fintype.card Fq ^ (N - a)) = lam := by
          rw [← pow_mul, ← pow_add, Nat.add_sub_of_le ha.le, hpowN]
        have hR : (lam ^ (Fintype.card Fq ^ b)) ^ (Fintype.card Fq ^ (N - a)) =
            lam ^ (Fintype.card Fq ^ (b - a)) := by
          rw [← pow_mul, ← pow_add]
          have hbN : b + (N - a) = N + (b - a) := by omega
          rw [hbN, pow_add, pow_mul, hpowN]
        rw [hL, hR] at h1
        exact h1.symm
      have hdvd : N ∣ b - a := (hfix_iff (b - a)).mp hdiff
      have hpos : 0 < b - a := Nat.sub_pos_of_lt hlt
      have hlt' : b - a < N := by omega
      have hle : N ≤ b - a := Nat.le_of_dvd hpos hdvd
      omega
    · exact heq
    · have hdiff : lam ^ (Fintype.card Fq ^ (a - b)) = lam := by
        have h1 := congrArg (fun z : L => z ^ (Fintype.card Fq ^ (N - b))) hab
        have hR : (lam ^ (Fintype.card Fq ^ b)) ^ (Fintype.card Fq ^ (N - b)) = lam := by
          rw [← pow_mul, ← pow_add, Nat.add_sub_of_le hb.le, hpowN]
        have hL : (lam ^ (Fintype.card Fq ^ a)) ^ (Fintype.card Fq ^ (N - b)) =
            lam ^ (Fintype.card Fq ^ (a - b)) := by
          rw [← pow_mul, ← pow_add]
          have haN : a + (N - b) = N + (a - b) := by omega
          rw [haN, pow_add, pow_mul, hpowN]
        rw [hL, hR] at h1
        exact h1
      have hdvd : N ∣ a - b := (hfix_iff (a - b)).mp hdiff
      have hpos : 0 < a - b := Nat.sub_pos_of_lt hgt
      have hlt' : a - b < N := by omega
      have hle : N ≤ a - b := Nat.le_of_dvd hpos hdvd
      omega
  -- Frobenius stability of the root `g` under `q^l` (coefficients lie in `Fql`).
  have hσord : orderOf (FiniteField.frobeniusAlgEquivOfAlgebraic Fq Fql) = l := by
    rw [FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, hfinrank]
  have hσl : (FiniteField.frobeniusAlgEquivOfAlgebraic Fq Fql) ^ l = 1 := by
    rw [← hσord]
    exact pow_orderOf_eq_one _
  have htwist_l : frobTwistPoly (Fq := Fq) l g = g := by
    have hcardFql : Fintype.card Fql = Fintype.card Fq ^ l := by
      rw [← hfinrank]
      exact Module.card_eq_pow_finrank (K := Fq) (V := Fql)
    apply Polynomial.ext
    intro m
    rw [frobTwistPoly_coeff, ← hcardFql]
    exact FiniteField.pow_card (K := Fql) (g.coeff m)
  have hroot_Φl : Polynomial.aeval
      ((FiniteField.frobeniusAlgHom Fq L ^ l) lam) g = 0 := by
    have h := aeval_frobTwistPoly_frobeniusAlgHom_pow (Fq := Fq) (Fql := Fql)
      (L := L) g l lam
    rw [hrootg, map_zero] at h
    rwa [htwist_l] at h
  have hroot_Φl_iter : ∀ k : ℕ,
      Polynomial.aeval (((FiniteField.frobeniusAlgHom Fq L ^ l) ^ k) lam) g = 0 := by
    intro k
    induction k with
    | zero => simpa using hrootg
    | succ k ih =>
        have hspec := hroot_Φl
        rw [pow_succ']
        change Polynomial.aeval ((FiniteField.frobeniusAlgHom Fq L ^ l)
          (((FiniteField.frobeniusAlgHom Fq L ^ l) ^ k) lam)) g = 0
        -- apply one-step stability to the already-covered point
        have h := aeval_frobTwistPoly_frobeniusAlgHom_pow (Fq := Fq) (Fql := Fql)
          (L := L) g l (((FiniteField.frobeniusAlgHom Fq L ^ l) ^ k) lam)
        rw [ih, map_zero] at h
        rwa [htwist_l] at h
  -- Arithmetic: `l = r * (l/r)`, `N = l*(N/l)`, and `(l/r)*(N/l) = N/r`.
  have hlr : l = r * (l / r) := (Nat.mul_div_cancel' hrl).symm
  have hNl : N = l * (N / l) := (Nat.mul_div_cancel' hdiv).symm
  have hdivrN : r ∣ N := dvd_trans hrl hdiv
  have hN_eq : N = l * g.natDegree := by
    rw [hgdeg, Nat.mul_div_cancel' hdiv]
  have hgdegpos : 0 < g.natDegree := hgirr.natDegree_pos
  have hN_pos : 0 < N := by
    rw [hN_eq]
    exact Nat.mul_pos hl hgdegpos
  have hNdiv_pos : 0 < N / r := Nat.div_pos (Nat.le_of_dvd hN_pos hdivrN) hr
  haveI : NeZero (N / r) := ⟨Nat.ne_of_gt hNdiv_pos⟩
  have harith : (l / r) * (N / l) = N / r := by
    rcases hrl with ⟨t, ht⟩
    rcases hdiv with ⟨v, hv⟩
    subst ht
    subst hv
    rw [Nat.mul_div_cancel_left t hr, Nat.mul_div_cancel_left v hl]
    rw [Nat.mul_assoc, Nat.mul_div_cancel_left (t * v) hr]
  -- Residue-field conjugates `μ t = lam^(q^(r t))`.
  let μ : Fin (N / r) → L := fun t => lam ^ (Fintype.card Fq ^ (r * (t : ℕ)))
  have hμinj : Function.Injective μ := by
    intro t1 t2 hEq
    apply Fin.ext
    apply Nat.eq_of_mul_eq_mul_left hr
    apply hpow_inj
    · have hlt : r * (t1 : ℕ) < r * (N / r) :=
        Nat.mul_lt_mul_of_pos_left t1.isLt hr
      simpa [Nat.mul_div_cancel' hdivrN] using hlt
    · have hlt : r * (t2 : ℕ) < r * (N / r) :=
        Nat.mul_lt_mul_of_pos_left t2.isLt hr
      simpa [Nat.mul_div_cancel' hdivrN] using hlt
    · exact hEq
  -- Each `μ t` is a root of the twist-orbit product.
  have hroot_twist : ∀ t : Fin (N / r),
      Polynomial.aeval (μ t) (twistOrbitProduct (Fq := Fq) l r g) = 0 := by
    intro t
    let n := l / r
    have hnpos : 0 < n := Nat.div_pos (Nat.le_of_dvd hl hrl) hr
    let m := (t : ℕ) % n
    let k := (t : ℕ) / n
    have hm : m < n := Nat.mod_lt _ hnpos
    have htdecomp : (t : ℕ) = k * n + m := by
      dsimp [k, m, n]
      rw [mul_comm]
      exact (Nat.div_add_mod (t : ℕ) n).symm
    have hnr : N / r = n * g.natDegree := by
      calc N / r = (l * g.natDegree) / r := by rw [hN_eq]
        _ = (r * (l / r) * g.natDegree) / r := by rw [← hlr]
        _ = (r * (n * g.natDegree)) / r := by
              congr 1
              rw [mul_assoc]
        _ = n * g.natDegree := Nat.mul_div_cancel_left _ hr
    have hklt : k < g.natDegree := by
      have htlt : (t : ℕ) < n * g.natDegree := by
        rw [← hnr]
        exact t.isLt
      have h1 : k * n < n * g.natDegree := by
        calc k * n ≤ k * n + m := Nat.le_add_right _ _
          _ = (t : ℕ) := htdecomp.symm
          _ < n * g.natDegree := htlt
      have h1' : n * k < n * g.natDegree := by
        rw [mul_comm k n] at h1
        exact h1
      exact Nat.lt_of_mul_lt_mul_left h1'

    let a0 := r * m
    have ha0_lt : a0 < l := by
      have h1 : r * m < r * n := Nat.mul_lt_mul_of_pos_left hm hr
      have h1' : r * m < r * (l / r) := by simpa [n] using h1
      dsimp only [a0]
      rw [hlr]
      exact h1'
    have hr_dvd_a0 : r ∣ a0 := ⟨m, rfl⟩
    have hmem : a0 ∈ (Finset.range l).filter (fun a => r ∣ a) := by
      simp [a0, ha0_lt, hr_dvd_a0]
    have hkm : k * l = r * (k * n) := by
      rw [hlr]; ring
    have hrt : r * (t : ℕ) = a0 + k * l := by
      rw [htdecomp, hkm]
      ring
    have hμeq : μ t = (FiniteField.frobeniusAlgHom Fq L ^ (a0 + k * l)) lam := by
      dsimp [μ]
      rw [hrt, frobeniusAlgHom_pow_apply]
    have hsplit : (FiniteField.frobeniusAlgHom Fq L ^ (a0 + k * l)) lam =
        (FiniteField.frobeniusAlgHom Fq L ^ a0)
          ((FiniteField.frobeniusAlgHom Fq L ^ (k * l)) lam) := by
      rw [pow_add]
      rfl
    have hroot_kl : Polynomial.aeval
        ((FiniteField.frobeniusAlgHom Fq L ^ (k * l)) lam) g = 0 := by
      have h := hroot_Φl_iter k
      -- `(Φ^l)^k = Φ^(l*k) = Φ^(k*l)`
      have hpow : ((FiniteField.frobeniusAlgHom Fq L ^ l) ^ k) lam =
          (FiniteField.frobeniusAlgHom Fq L ^ (k * l)) lam := by
        rw [← pow_mul, mul_comm l k]
      rwa [hpow] at h
    have hzero_factor : Polynomial.aeval (μ t) (frobTwistPoly (Fq := Fq) a0 g) = 0 := by
      have h := aeval_frobTwistPoly_frobeniusAlgHom_pow (Fq := Fq) (Fql := Fql)
        (L := L) g a0 ((FiniteField.frobeniusAlgHom Fq L ^ (k * l)) lam)
      rw [hroot_kl, map_zero] at h
      rw [hμeq, hsplit]
      exact h
    change Polynomial.aeval (μ t)
      (∏ a ∈ (Finset.range l).filter (fun a => r ∣ a), frobTwistPoly (Fq := Fq) a g) = 0
    rw [map_prod]
    exact Finset.prod_eq_zero hmem hzero_factor
  -- Product of distinct linear factors over `L` (image of `twistOrbitProduct`).
  let p : Fql[X] := twistOrbitProduct (Fq := Fq) l r g
  let pL : L[X] := p.map (algebraMap Fql L)
  let P : L[X] := ∏ t : Fin (N / r), (Polynomial.X - Polynomial.C (μ t))
  have hroot_twistL : ∀ t : Fin (N / r), Polynomial.aeval (μ t) pL = 0 := by
    intro t
    dsimp only [pL, p]
    rw [Polynomial.aeval_map_algebraMap (A := L)]
    exact hroot_twist t
  have hP_dvd : P ∣ pL := by
    have hfac : ∀ t : Fin (N / r),
        (Polynomial.X - Polynomial.C (μ t)) ∣ pL :=
      fun t => (Polynomial.dvd_iff_isRoot).mpr (hroot_twistL t)
    have hcop : Pairwise (IsCoprime on fun t : Fin (N / r) =>
        Polynomial.X - Polynomial.C (μ t)) :=
      Polynomial.pairwise_coprime_X_sub_C hμinj
    simpa [P] using Fintype.prod_dvd_of_coprime (I := Fin (N / r)) hcop hfac
  -- Degree and monicity of `twistOrbitProduct`.
  have hdeg_twist : (twistOrbitProduct (Fq := Fq) l r g).natDegree = N / r := by
    rw [twistOrbitProduct_eq_prod_range (Fq := Fq) g l r hr hrl]
    have hmonic_i : ∀ m ∈ Finset.range (l / r),
        (frobTwistPoly (Fq := Fq) (r * m) g).Monic :=
      fun m _ => frobTwistPoly_monic (Fq := Fq) (r * m) hgmonic
    rw [Polynomial.natDegree_prod_of_monic _ _ hmonic_i]
    have hsum : (∑ m ∈ Finset.range (l / r),
        (frobTwistPoly (Fq := Fq) (r * m) g).natDegree) =
        (l / r) * (N / l) := by
      calc ∑ m ∈ Finset.range (l / r),
            (frobTwistPoly (Fq := Fq) (r * m) g).natDegree =
            ∑ m ∈ Finset.range (l / r), (N / l) := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [frobTwistPoly_natDegree (Fq := Fq) (r * m) hgne]
              exact hgdeg
        _ = (l / r) * (N / l) := by
              simp [Finset.sum_const]
    rw [hsum, harith]
  have htwist_monic : (twistOrbitProduct (Fq := Fq) l r g).Monic := by
    rw [twistOrbitProduct_eq_prod_range (Fq := Fq) g l r hr hrl]
    exact Polynomial.monic_prod_of_monic _ _ fun m _ =>
      frobTwistPoly_monic (Fq := Fq) (r * m) hgmonic
  have hpL_monic : pL.Monic := by
    dsimp only [pL, p]
    exact htwist_monic.map (algebraMap Fql L)
  have hdeg_pL : pL.natDegree = N / r := by
    dsimp only [pL, p]
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap Fql L).injective]
    exact hdeg_twist
  have hP_monic : P.Monic := Polynomial.monic_prod_X_sub_C μ Finset.univ
  have hdeg_P : P.natDegree = N / r := by
    dsimp [P]
    rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card]
    simp
  have hpL_eq_P : pL = P :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le hP_monic hpL_monic hP_dvd
      (by rw [hdeg_pL, hdeg_P])
  -- Derivative of `P` at `lam = μ 0`.
  have hμ0 : μ 0 = lam := by
    simp [μ]
  have hderiv_P : Polynomial.aeval lam (Polynomial.derivative P) =
      ∏ t ∈ Finset.univ.erase (0 : Fin (N / r)), (lam - μ t) := by
    dsimp only [P]
    rw [Polynomial.derivative_prod_finset]
    rw [map_sum, Finset.sum_eq_single (0 : Fin (N / r))]
    · rw [map_mul, map_prod]
      have hderiv0 : Polynomial.aeval lam
          (Polynomial.derivative (Polynomial.X - Polynomial.C (μ 0))) = 1 := by
        simp [Polynomial.derivative_X, Polynomial.derivative_C]
      rw [hderiv0, mul_one]
      refine Finset.prod_congr rfl fun t ht => ?_
      simp
    · intro t ht hne
      have h0mem : (0 : Fin (N / r)) ∈ Finset.univ.erase t := by
        rw [Finset.mem_erase]
        exact ⟨fun h => hne h.symm, Finset.mem_univ _⟩
      have hprod0 : Polynomial.aeval lam
          (∏ s ∈ Finset.univ.erase t, (Polynomial.X - Polynomial.C (μ s))) = 0 := by
        rw [map_prod]
        apply Finset.prod_eq_zero h0mem
        simp [hμ0]
      rw [map_mul, hprod0, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  -- `Urank` evaluated at `lam` is the same product.
  have hUrank_eval : Polynomial.aeval lam (Urank (Fq := Fq) r N) =
      ∏ t ∈ Finset.univ.erase (0 : Fin (N / r)), (lam - μ t) := by
    rw [aeval_Urank_eq_prod (Fq := Fq) r N lam hpowN]
    refine Finset.prod_bij
      (fun i hi => (⟨i, (Finset.mem_Ico.mp hi).2⟩ : Fin (N / r))) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Ico] at hi
      rw [Finset.mem_erase]
      constructor
      · intro hzero
        have hv : i = 0 := congrArg Fin.val hzero
        omega
      · exact Finset.mem_univ _
    · intro i1 hi1 i2 hi2 h
      exact congrArg Fin.val h
    · intro t ht
      rw [Finset.mem_erase] at ht
      have hpos : 0 < (t : ℕ) := by
        rcases Nat.eq_zero_or_pos (t : ℕ) with h0 | hpos
        · exact absurd (Fin.ext h0) ht.1
        · exact hpos
      refine ⟨(t : ℕ), ?_, ?_⟩
      · rw [Finset.mem_Ico]
        exact ⟨hpos, t.isLt⟩
      · apply Fin.ext
        simp
    · intro i hi
      dsimp [μ]
  -- Derivative of the original polynomial maps to the derivative of `P`.
  have hderiv_aeval_eq : Polynomial.aeval lam (Polynomial.derivative P) =
      Polynomial.aeval lam
        (Polynomial.derivative (twistOrbitProduct (Fq := Fq) l r g)) := by
    rw [← hpL_eq_P]
    have hdmap : Polynomial.derivative pL =
        (Polynomial.derivative (twistOrbitProduct (Fq := Fq) l r g)).map
          (algebraMap Fql L) := by
      dsimp only [pL, p]
      exact Polynomial.derivative_map (twistOrbitProduct (Fq := Fq) l r g)
        (algebraMap Fql L)
    rw [hdmap, Polynomial.aeval_map_algebraMap (A := L)]
  exact hderiv_aeval_eq.symm.trans (hderiv_P.trans hUrank_eval.symm)

end CarlitzAxSchanuel

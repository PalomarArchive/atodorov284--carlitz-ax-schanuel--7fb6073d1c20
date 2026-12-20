module

public import CarlitzAxSchanuel.Core.Skeleton

@[expose] public section

set_option warningAsError false

/-!
# The forward operator criterion

`forward_criterion`: the forward direction from the operator rank condition and field data to
the transcendence-degree bound for the Carlitz exponential.
-/

namespace CarlitzAxSchanuel

open SkewSeries

namespace Core

variable {C : Type*} [Field C] {p : ℕ} [Fact p.Prime] [CharP C p]
variable {L : Type*} [Field L] [Algebra C L] [CharP L p]

/-- Equivalence of sequences modulo trivial ones (equality in a `K̂/K`-type quotient):
`s ≈ s'` iff `s b − s' b ∈ K^{p^b}` for every `b ≥ 1`. -/
def HEquiv (K : IntermediateField C L) (s s' : ℕ → K) : Prop :=
  ∀ b ≥ 1, IsPowIn (p := p) K b ((s b : L) - s' b)

/-- Helper for E18a-2c: reindexing a triangular double sum over `(t, i)` with `i ≤ t < b` as a
sum over `(i, j)` with `i + j < b`. -/
lemma sum_range_sum_range_eq_fwd {M : Type*} [AddCommMonoid M] (n : ℕ)
    (F : ℕ → ℕ → M) :
    (∑ x ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (x + 1), F x i) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i + 1), F (i + j) i := by
  induction n with
  | zero => simp
  | succ n ih =>
      have htarget : (∑ i ∈ Finset.range (n + 1 + 1),
            ∑ j ∈ Finset.range (n + 1 - i + 1), F (i + j) i)
          = (∑ i ∈ Finset.range (n + 1),
              ((∑ j ∈ Finset.range (n - i + 1), F (i + j) i) + F (n + 1) i))
            + F (n + 1) (n + 1) := by
        rw [Finset.sum_range_succ]
        congr 1
        · apply Finset.sum_congr rfl
          intro i hi
          have hi' : i < n + 1 := Finset.mem_range.mp hi
          rw [show n + 1 - i + 1 = (n - i + 1) + 1 by omega]
          rw [Finset.sum_range_succ]
          congr 1
          rw [show i + (n - i + 1) = n + 1 by omega]
        · rw [show n + 1 - (n + 1) = 0 by omega]
          simp
      calc
        (∑ x ∈ Finset.range (n + 1 + 1), ∑ i ∈ Finset.range (x + 1), F x i)
            = (∑ x ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (x + 1), F x i)
                + ∑ i ∈ Finset.range (n + 1 + 1), F (n + 1) i := by
              rw [Finset.sum_range_succ]
        _ = (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i + 1), F (i + j) i)
                + ∑ i ∈ Finset.range (n + 1 + 1), F (n + 1) i := by rw [ih]
        _ = (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i + 1), F (i + j) i)
                + ((∑ i ∈ Finset.range (n + 1), F (n + 1) i) + F (n + 1) (n + 1)) := by
              rw [show (∑ i ∈ Finset.range (n + 1 + 1), F (n + 1) i)
                    = (∑ i ∈ Finset.range (n + 1), F (n + 1) i) + F (n + 1) (n + 1) from
                  Finset.sum_range_succ (fun i => F (n + 1) i) (n + 1)]
        _ = _ := by
              rw [htarget, Finset.sum_add_distrib]
              abel

/-- Helper for E18a-2c: the same triangular reindexing for `x < b`. -/
lemma sum_range_sum_range_eq_range {M : Type*} [AddCommMonoid M] (b : ℕ)
    (G : ℕ → ℕ → M) :
    (∑ x ∈ Finset.range b, ∑ i ∈ Finset.range (x + 1), G x i) =
      ∑ i ∈ Finset.range b, ∑ j ∈ Finset.range (b - i), G (i + j) i := by
  by_cases hb : b = 0
  · subst hb; simp
  · have hpos : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb
    have hb' : b - 1 + 1 = b := Nat.sub_add_cancel hpos
    have h := sum_range_sum_range_eq_fwd (b - 1) G
    rw [hb'] at h
    rw [h]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < b := Finset.mem_range.mp hi
    rw [show b - 1 - i + 1 = b - i by omega]

/-! ### E18a-2. Laws of the action `actSeq` -/

/-- **E18a-2a.** Additivity in the operator. -/
theorem actSeq_add_left (K : IntermediateField C L) (B B' : SkewSeries C p) (s : ℕ → K) :
    actSeq K (B + B') s = actSeq K B s + actSeq K B' s := by
  funext b
  simp only [actSeq, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [SkewSeries.coeff_add, map_add, add_mul]

/-- **E18a-2b.** Additivity in the sequence (characteristic `p`). -/
theorem actSeq_add_right (K : IntermediateField C L) (B : SkewSeries C p) (s s' : ℕ → K) :
    actSeq K B (s + s') = actSeq K B s + actSeq K B s' := by
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap C K).injective p
  funext b
  simp only [actSeq, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hpow : (s (b - t) + s' (b - t)) ^ (p ^ t) =
      s (b - t) ^ (p ^ t) + s' (b - t) ^ (p ^ t) :=
    add_pow_char_pow _ _ p t
  rw [hpow, mul_add]

/-- **E18a-2c.** Associativity: `(B B')·s = B·(B'·s)` (twisted convolution matches the
Frobenius exponents exactly). -/
theorem actSeq_mul (K : IntermediateField C L) (B B' : SkewSeries C p) (s : ℕ → K) :
    actSeq K (B * B') s = actSeq K B (actSeq K B' s) := by
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap C K).injective p
  have hsp : ∀ (u : Finset ℕ) (f : ℕ → K) (k : ℕ),
      (∑ x ∈ u, f x) ^ (p ^ k) = ∑ x ∈ u, (f x) ^ (p ^ k) := by
    intro u f k
    rw [← iterateFrobenius_def p k, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [iterateFrobenius_def]
  have hcombine : ∀ (a x : K) (i j : ℕ),
      a ^ (p ^ i) * x ^ (p ^ (i + j)) = (a * x ^ (p ^ j)) ^ (p ^ i) := by
    intro a x i j
    rw [mul_pow, ← pow_mul, mul_comm (p ^ j) (p ^ i), ← pow_add]
  funext b
  simp only [actSeq]
  have hcoeff : ∀ t : ℕ, (B * B').coeff t =
      ∑ i ∈ Finset.range (t + 1), B.coeff i * B'.coeff (t - i) ^ (p ^ i) := by
    intro t
    rw [SkewSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
      (fun x : ℕ × ℕ => B.coeff x.1 * B'.coeff x.2 ^ (p ^ x.1))]
  have h1 : (∑ t ∈ Finset.range b, algebraMap C K ((B * B').coeff t) * s (b - t) ^ (p ^ t))
      = ∑ t ∈ Finset.range b, ∑ i ∈ Finset.range (t + 1),
          algebraMap C K (B.coeff i) *
            ((algebraMap C K (B'.coeff (t - i)) * s (b - t) ^ (p ^ (t - i))) ^ (p ^ i)) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hcoeff t, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hit : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpowt : p ^ t = p ^ (i + (t - i)) := by
      rw [show i + (t - i) = t by omega]
    rw [map_mul, map_pow, mul_assoc, hpowt, hcombine]
  have h2 : (∑ t ∈ Finset.range b, ∑ i ∈ Finset.range (t + 1),
          algebraMap C K (B.coeff i) *
            ((algebraMap C K (B'.coeff (t - i)) * s (b - t) ^ (p ^ (t - i))) ^ (p ^ i)))
      = ∑ i ∈ Finset.range b, ∑ j ∈ Finset.range (b - i),
          algebraMap C K (B.coeff i) *
            ((algebraMap C K (B'.coeff j) * s (b - (i + j)) ^ (p ^ j)) ^ (p ^ i)) := by
    rw [sum_range_sum_range_eq_range b]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.add_sub_cancel_left]
  have h3 : (∑ i ∈ Finset.range b, ∑ j ∈ Finset.range (b - i),
          algebraMap C K (B.coeff i) *
            ((algebraMap C K (B'.coeff j) * s (b - (i + j)) ^ (p ^ j)) ^ (p ^ i)))
      = ∑ i ∈ Finset.range b, algebraMap C K (B.coeff i) *
          (∑ j ∈ Finset.range (b - i),
            algebraMap C K (B'.coeff j) * s (b - i - j) ^ (p ^ j)) ^ (p ^ i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [← Nat.sub_sub]
    rw [← Finset.mul_sum, ← hsp]
  exact h1.trans (h2.trans h3)

/-- **E18a-2d.** Level `b` only sees the coefficients below `b`. -/
theorem actSeq_congr_coeff (K : IntermediateField C L) {B B' : SkewSeries C p} {b : ℕ}
    (h : ∀ t < b, B.coeff t = B'.coeff t) (s : ℕ → K) : actSeq K B s b = actSeq K B' s b := by
  simp only [actSeq]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [h t (Finset.mem_range.mp ht)]

/-- **E18a-2e.** The action respects `≈` (`C` is perfect, so its elements are `p^b`-th powers). -/
theorem HEquiv.actSeq [IsAlgClosed C] {K : IntermediateField C L} (B : SkewSeries C p)
    {s s' : ℕ → K} (h : HEquiv (p := p) K s s') :
    HEquiv (p := p) K (actSeq K B s) (actSeq K B s') := by
  classical
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap C K).injective p
  intro b hb
  have hsp : ∀ (u : Finset ℕ) (f : ℕ → K),
      (∑ x ∈ u, f x) ^ (p ^ b) = ∑ x ∈ u, (f x) ^ (p ^ b) := by
    intro u f
    rw [← iterateFrobenius_def p b, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [iterateFrobenius_def]
  have hroot : ∀ t : ℕ, ∃ r : C, r ^ (p ^ b) = B.coeff t := fun t =>
    IsAlgClosed.exists_pow_nat_eq (B.coeff t) (pow_pos (Fact.out : p.Prime).pos b)
  choose r hr using hroot
  have hz : ∀ t : ℕ, ∃ z : K, t < b →
      ((s (b - t) - s' (b - t) : K) : L) = (z : L) ^ (p ^ (b - t)) := by
    intro t
    by_cases ht : t < b
    · obtain ⟨z, hzK, hzL⟩ := h (b - t) (by omega)
      refine ⟨⟨z, hzK⟩, fun _ => ?_⟩
      simpa using hzL
    · exact ⟨0, fun h => absurd h ht⟩
  choose z hz using hz
  have hzK_eq : ∀ t : ℕ, t < b → s (b - t) - s' (b - t) = z t ^ (p ^ (b - t)) := by
    intro t ht
    apply Subtype.ext
    simpa [map_pow] using hz t ht
  let zK : K := ∑ t ∈ Finset.range b, algebraMap C K (r t) * z t
  have hmain : CarlitzAxSchanuel.Core.actSeq K B s b -
      CarlitzAxSchanuel.Core.actSeq K B s' b = zK ^ (p ^ b) := by
    simp only [CarlitzAxSchanuel.Core.actSeq]
    rw [← Finset.sum_sub_distrib]
    have hsum : ∀ t ∈ Finset.range b,
        algebraMap C K (B.coeff t) * s (b - t) ^ (p ^ t) -
          algebraMap C K (B.coeff t) * s' (b - t) ^ (p ^ t) =
        (algebraMap C K (r t) * z t) ^ (p ^ b) := by
      intro t ht
      have htb : t < b := Finset.mem_range.mp ht
      have hpowdiff : s (b - t) ^ (p ^ t) - s' (b - t) ^ (p ^ t) = (z t) ^ (p ^ b) := by
        rw [← sub_pow_char_pow, hzK_eq t htb]
        rw [← pow_mul, ← pow_add, show b - t + t = b by omega]
      rw [← mul_sub, hpowdiff, ← hr t, map_pow, ← mul_pow]
    rw [Finset.sum_congr rfl hsum]
    have hzK_val : zK = ∑ t ∈ Finset.range b, algebraMap C K (r t) * z t := rfl
    rw [hzK_val, hsp]
  refine ⟨zK, zK.2, ?_⟩
  have := congrArg (fun x : K => (x : L)) hmain
  simpa using this

/-- `HEquiv` is symmetric. -/
theorem HEquiv.symm_fwd {K : IntermediateField C L} {s s' : ℕ → K}
    (h : HEquiv (p := p) K s s') : HEquiv (p := p) K s' s := by
  intro b hb
  obtain ⟨z, hzK, hz⟩ := h b hb
  refine ⟨-z, K.toSubfield.neg_mem hzK, ?_⟩
  have hneg : (-z : L) ^ (p ^ b) = -((z : L) ^ (p ^ b)) := by
    rw [show (-z : L) = (0 : L) - z by simp, sub_pow_char_pow,
      zero_pow (pow_ne_zero b (Fact.out : p.Prime).ne_zero), zero_sub]
  rw [show ((s' b : K) : L) - s b = -(((s b : K) : L) - s' b) by ring, hz, hneg]

/-- Reflexivity of `HEquiv`. -/
theorem HEquiv.refl_fwd {K : IntermediateField C L} (s : ℕ → K) :
    HEquiv (p := p) K s s := by
  intro b hb
  refine ⟨0, K.zero_mem, ?_⟩
  simp only [sub_self]
  exact (zero_pow (pow_ne_zero b (Fact.out : p.Prime).ne_zero)).symm

/-- Adding equivalent sequences to equivalent sequences preserves `HEquiv`. -/
theorem HEquiv.add_fwd {K : IntermediateField C L}
    {s s' r r' : ℕ → K} (h : HEquiv (p := p) K s s')
    (h' : HEquiv (p := p) K r r') :
    HEquiv (p := p) K (s + r) (s' + r') := by
  intro b hb
  obtain ⟨z, hzK, hz⟩ := h b hb
  obtain ⟨w, hwK, hw⟩ := h' b hb
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap C K).injective p
  refine ⟨z + w, K.toSubfield.add_mem hzK hwK, ?_⟩
  have hsum : (z + w : L) ^ (p ^ b) =
      (z : L) ^ (p ^ b) + (w : L) ^ (p ^ b) := by
    rw [add_pow_char_pow]
  change ((s b + r b : K) : L) - ((s' b + r' b : K) : L) = _
  rw [show ((s b + r b : K) : L) - ((s' b + r' b : K) : L) =
    (((s b : K) : L) - s' b) + (((r b : K) : L) - r' b) by push_cast; ring, hz, hw, ← hsum]

/-- A finite sum of pairwise `HEquiv` sequences is equivalent to the corresponding sum. -/
theorem HEquiv.sum_fwd {K : IntermediateField C L} {ι : Type*}
    (t : Finset ι) (s s' : ι → ℕ → K)
    (h : ∀ i ∈ t, HEquiv (p := p) K (s i) (s' i)) :
    HEquiv (p := p) K (∑ i ∈ t, s i) (∑ i ∈ t, s' i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      intro b hb
      refine ⟨0, K.zero_mem, ?_⟩
      simp only [Finset.sum_empty, Pi.zero_apply, map_zero, sub_self]
      exact (zero_pow (pow_ne_zero b (Fact.out : p.Prime).ne_zero)).symm
  | @insert a t ha ih =>
      have htail := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      have hhead := h a (Finset.mem_insert_self a t)
      simpa only [Finset.sum_insert ha] using HEquiv.add_fwd hhead htail

/-- Truncated evaluation splits over appended tuples. -/
theorem evalTrunc_append_fwd {r s : ℕ} (A : Fin r → SkewSeries C p)
    (B : Fin s → SkewSeries C p) (g : Fin r → L) (h : Fin s → L) (b : ℕ) :
    evalTrunc (Fin.append A B) (Fin.append g h) b = evalTrunc A g b + evalTrunc B h b := by
  simp [evalTrunc, Fin.sum_univ_add, Fin.append, Finset.sum_apply]

/-- Polynomial rows have constant truncated evaluations after their coefficient support. -/
theorem evalTrunc_eq_of_coeff_vanish_fwd {r : ℕ} (A : Fin r → SkewSeries C p)
    (g : Fin r → L) (N b : ℕ) (hNb : N ≤ b)
    (hA : ∀ i t, N ≤ t → (A i).coeff t = 0) :
    evalTrunc A g b = evalTrunc A g N := by
  unfold evalTrunc
  apply Finset.sum_congr rfl
  intro i hi
  symm
  apply Finset.sum_subset (Finset.range_mono hNb)
  intro t ht htn
  have htlt : ¬ t < N := by simpa using htn
  have htN : N ≤ t := Nat.le_of_not_gt htlt
  rw [hA i t htN]
  simp

/-! ### E18b. Generation of `H` by at most `d − h'` elements -/

/-- The `p`-degree of `L` is at most the transcendence degree of `K`: `L = L^p(g)` and
`K = C(g)` with `C` perfect, so a p-basis of `K` spans `L` over `L^p`. -/
lemma pdeg_le_trdeg [IsAlgClosed C] {rg : ℕ} (g : Fin rg → L)
    (K : IntermediateField C L) (hK : K = IntermediateField.adjoin C (Set.range g))
    {d h' : ℕ} (hd : ∃ t : Fin d → K, IsTranscendenceBasis C t)
    (hp' : Module.finrank (frobenius L p).fieldRange L = p ^ h')
    (gen : ∀ y : L, y ∈ Subfield.closure (((frobenius L p).fieldRange : Set L) ∪ Set.range g)) :
    h' ≤ d := by
  classical
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap C K).injective p
  obtain ⟨t', ht'⟩ := hd
  have hfg : (⊤ : IntermediateField C K).FG := by
    rw [IntermediateField.fg_top_iff, IntermediateField.essFiniteType_iff, hK]
    exact IntermediateField.fg_adjoin_of_finite (Set.finite_range g)
  obtain ⟨d0, t0, ht0⟩ := CarlitzAxSchanuel.Field.exists_pBasis (C := C) (K := K) p hfg
  have hd0 : d0 = d := pBasis_length_eq_trdeg g K hK t0 ht0 t' ht'
  subst d0
  let F : Subfield L := (frobenius L p).fieldRange
  haveI : CharP F p := (RingHom.charP_iff (algebraMap F L) (algebraMap F L).injective p).mpr ‹_›
  let tL : Fin d → L := fun i => (t0 i : L)
  have hcoeff_mem : ∀ c : (frobenius K p).fieldRange, ((c : K) : L) ∈ F := by
    intro c
    obtain ⟨k, hk⟩ := (RingHom.mem_fieldRange (f := frobenius K p)).mp c.2
    apply (RingHom.mem_fieldRange (f := frobenius L p)).mpr
    refine ⟨algebraMap K L k, ?_⟩
    rw [frobenius_def, ← map_pow, ← hk]
    rfl
  let S : Submodule F L := Submodule.span F
    (Set.range (fun e : Fin d → Fin p => ∏ i, tL i ^ (e i : ℕ)))
  have hKsub : ∀ x : K, ((x : K) : L) ∈ S := by
    intro x
    have hx : x ∈ Submodule.span (frobenius K p).fieldRange
        (Set.range (fun e : Fin d → Fin p => ∏ i, t0 i ^ (e i : ℕ))) := by
      rw [ht0.2]
      trivial
    induction hx using Submodule.span_induction with
    | mem z hz =>
        obtain ⟨e, rfl⟩ := hz
        apply Submodule.subset_span
        refine ⟨e, ?_⟩
        simp [tL]
    | zero => simp
    | add u v _ _ hu hv =>
        simpa using S.add_mem hu hv
    | smul c u _ hu =>
        have hcF : ((c : K) : L) ∈ F := hcoeff_mem c
        have hscalar : (((c • u : K) : K) : L) =
            (⟨((c : K) : L), hcF⟩ : F) • ((u : K) : L) := by
          rw [Algebra.smul_def, Algebra.smul_def]
          rfl
        rw [hscalar]
        exact S.smul_mem _ hu
  let TField : IntermediateField F L := IntermediateField.adjoin F (Set.range tL)
  have hSle : ∀ y ∈ S, y ∈ TField := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
        obtain ⟨e, rfl⟩ := hz
        exact TField.toSubfield.prod_mem fun i _ =>
          TField.toSubfield.pow_mem (IntermediateField.subset_adjoin F (Set.range tL) ⟨i, rfl⟩) _
    | zero => exact TField.zero_mem
    | add u v _ _ hu hv => exact TField.add_mem hu hv
    | smul c u _ hu =>
        have hcu : c • u = algebraMap F L c * u := by
          rw [Algebra.smul_def]
        rw [hcu]
        exact TField.mul_mem (TField.algebraMap_mem c) hu
  let gK : Fin rg → K := fun i => ⟨g i, by
    rw [hK]
    exact IntermediateField.subset_adjoin C (Set.range g) ⟨i, rfl⟩⟩
  have hg_in : ∀ i, g i ∈ TField := fun i => by
    have hmem := hSle _ (hKsub (gK i))
    simpa [gK] using hmem
  have hAdj : IntermediateField.adjoin F (Set.range g) = ⊤ := by
    ext y
    constructor
    · intro _; exact IntermediateField.mem_top
    · intro _
      have hy := gen y
      have hyF : y ∈ Subfield.closure ((F : Set L) ∪ Set.range g) := by
        simpa [F] using hy
      have hy' : y ∈ (IntermediateField.adjoin F (Set.range g)).toSubfield := by
        rw [IntermediateField.adjoin_toSubfield]
        have hset : Set.range (algebraMap F L) ∪ Set.range g = (F : Set L) ∪ Set.range g := by
          congr 1
          ext x
          constructor
          · rintro ⟨c, rfl⟩; exact c.2
          · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
        rw [hset]
        exact hyF
      exact hy'
  have hle : IntermediateField.adjoin F (Set.range g) ≤ TField := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact hg_in i
  rw [hAdj] at hle
  have hTField_top : TField = ⊤ := le_antisymm le_top hle
  have hspan : Submodule.span F
      (Set.range (fun e : Fin d → Fin p => ∏ i, tL i ^ (e i : ℕ))) = ⊤ := by
    refine CarlitzAxSchanuel.Field.span_monomials_of_field_generators (F := F) (K := L) p tL ?_ hTField_top
    intro i
    exact ⟨⟨tL i ^ p, tL i, rfl⟩, rfl⟩
  have hfin : Module.finrank F L ≤ p ^ d := by
    have := finrank_le_of_span_eq_top (R := F) (M := L)
      (v := fun e : Fin d → Fin p => ∏ i, tL i ^ (e i : ℕ)) hspan
    simpa using this
  have hfin' : p ^ h' ≤ p ^ d := by
    rw [← hp']
    exact hfin
  exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).two_le).mp hfin'

/-- Sum of two `p^b`-th powers of elements of `K` is a `p^b`-th power. -/
lemma isPowIn_add {K : IntermediateField C L} {b : ℕ} {y z : L}
    (hy : IsPowIn (p := p) K b y) (hz : IsPowIn (p := p) K b z) :
    IsPowIn (p := p) K b (y + z) := by
  obtain ⟨u, hu, rfl⟩ := hy
  obtain ⟨v, hv, rfl⟩ := hz
  exact ⟨u + v, K.add_mem hu hv, by rw [add_pow_char_pow]⟩

/-- Difference of `p^b`-th powers of elements of `K` is a `p^b`-th power. -/
lemma isPowIn_sub {K : IntermediateField C L} {b : ℕ} {y z : L}
    (hy : IsPowIn (p := p) K b y) (hz : IsPowIn (p := p) K b z) :
    IsPowIn (p := p) K b (y - z) := by
  obtain ⟨u, hu, rfl⟩ := hy
  obtain ⟨v, hv, rfl⟩ := hz
  exact ⟨u - v, K.sub_mem hu hv, by rw [sub_pow_char_pow]⟩

/-- The zero sequence lies in `H`. -/
lemma inH_zero (K : IntermediateField C L) :
    InH (p := p) K (0 : ℕ → K) := by
  constructor
  · intro b hb
    refine ⟨0, K.zero_mem, ?_⟩
    simp [zero_pow (pow_ne_zero b (Fact.out : p.Prime).ne_zero)]
  · intro b hb
    refine ⟨0, ?_⟩
    simp [zero_pow (pow_ne_zero b (Fact.out : p.Prime).ne_zero)]

/-- `H` is closed under addition. -/
lemma inH_add {K : IntermediateField C L} {s t : ℕ → K}
    (hs : InH (p := p) K s) (ht : InH (p := p) K t) :
    InH (p := p) K (s + t) := by
  obtain ⟨hsd, hsp⟩ := hs
  obtain ⟨htd, htp⟩ := ht
  constructor
  · intro b hb
    have heq : ((((s + t) (b + 1) : K) : L) - (((s + t) b : K) : L)) =
        (((s (b + 1) : K) : L) - ((s b : K) : L)) +
          (((t (b + 1) : K) : L) - ((t b : K) : L)) := by
      simp only [Pi.add_apply, IntermediateField.coe_add]
      ring
    rw [heq]
    exact isPowIn_add (hsd b hb) (htd b hb)
  · intro b hb
    obtain ⟨z, hz⟩ := hsp b hb
    obtain ⟨w, hw⟩ := htp b hb
    refine ⟨z + w, ?_⟩
    rw [add_pow_char_pow]
    simp only [Pi.add_apply, IntermediateField.coe_add]
    rw [hz, hw]

/-- `H` is closed under subtraction. -/
lemma inH_sub {K : IntermediateField C L} {s t : ℕ → K}
    (hs : InH (p := p) K s) (ht : InH (p := p) K t) :
    InH (p := p) K (s - t) := by
  obtain ⟨hsd, hsp⟩ := hs
  obtain ⟨htd, htp⟩ := ht
  constructor
  · intro b hb
    have heq : ((((s - t) (b + 1) : K) : L) - (((s - t) b : K) : L)) =
        (((s (b + 1) : K) : L) - ((s b : K) : L)) -
          (((t (b + 1) : K) : L) - ((t b : K) : L)) := by
      simp only [Pi.sub_apply]
      push_cast
      ring
    rw [heq]
    exact isPowIn_sub (hsd b hb) (htd b hb)
  · intro b hb
    obtain ⟨z, hz⟩ := hsp b hb
    obtain ⟨w, hw⟩ := htp b hb
    refine ⟨z - w, ?_⟩
    rw [sub_pow_char_pow, Pi.sub_apply]
    push_cast
    rw [hz, hw]

/-- Finite sums of elements of `H` lie in `H`. -/
lemma inH_finset_sum {K : IntermediateField C L} {ι : Type*} (σ : Finset ι)
    {s : ι → ℕ → K} (h : ∀ i ∈ σ, InH (p := p) K (s i)) :
    InH (p := p) K (∑ i ∈ σ, s i) := by
  classical
  induction σ using Finset.induction_on with
  | empty => simpa using inH_zero (p := p) K
  | insert i σ hi ih =>
      rw [Finset.sum_insert hi]
      exact inH_add (h i (Finset.mem_insert_self i σ))
        (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- **E18b-1. One step.** There are `c ≤ d − h'` elements `η` of `H` such that every `s ∈ H` is
`Σ aⱼ ηⱼ + τ·s'` modulo `≈`, with constants `a` and `s' ∈ H`. Route: pick `η` whose first
differentials are a basis of the span of all `d s(1)`, `s ∈ H` (dimension `≤ d − h'` by E7
`firstDifferentials_not_linearIndependent`); then `s − Σ aⱼηⱼ ∈ H` has zero first differential,
and L1.5 `eq_frobenius_of_firstDifferential_eq_zero` with L1.1a (`kaehlerD_eq_zero_iff`, for the
level `b = 1`) gives `s'`. -/
theorem exists_generators_step [IsAlgClosed C] {rg : ℕ} (g : Fin rg → L)
    (K : IntermediateField C L) (hK : K = IntermediateField.adjoin C (Set.range g))
    {d h' : ℕ} (hd : ∃ t : Fin d → K, IsTranscendenceBasis C t)
    (hp' : Module.finrank (frobenius L p).fieldRange L = p ^ h')
    (pinf : ∀ y : L, (∀ b : ℕ, ∃ z : L, y = z ^ (p ^ b)) → y ∈ Set.range (algebraMap C L))
    (gen : ∀ y : L, y ∈ Subfield.closure (((frobenius L p).fieldRange : Set L) ∪ Set.range g)) :
    ∃ (c : ℕ) (η : Fin c → ℕ → K), c ≤ d - h' ∧ (∀ j, InH (p := p) K (η j)) ∧
      ∀ s : ℕ → K, InH (p := p) K s → ∃ (a : Fin c → C) (s' : ℕ → K), InH (p := p) K s' ∧
        HEquiv (p := p) K s (∑ j, actSeq K (const (p := p) (a j)) (η j) + actSeq K (tau (p := p)) s') := by
  classical
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap C K).injective p
  have hle' : h' ≤ d := pdeg_le_trdeg g K hK hd hp' gen
  let ι : Type _ := {s : ℕ → K // InH (p := p) K s}
  let vD : ι → Ω[K⁄C] := fun s => KaehlerDifferential.D C K (s.1 1)
  obtain ⟨κ, a, ha_inj, hspanD, hliD⟩ := exists_linearIndependent' C vD
  let r : ℕ := d - h' + 1
  have hr : d < r + h' := by
    dsimp [r]
    omega
  have no_ind : ∀ (f : Fin r → κ), Function.Injective f → False := by
    intro f hf
    let sseq : Fin r → ℕ → K := fun k => (a (f k)).1
    have hsseq : ∀ k, InH (p := p) K (sseq k) := fun k => (a (f k)).2
    apply firstDifferentials_not_linearIndependent (C := C) (L := L) (p := p)
      g K hK hd hp' pinf gen hr sseq hsseq
    have hcomp := hliD.comp f hf
    convert hcomp using 1
    funext k
    rfl
  have hκfin : Finite κ := by
    by_contra hinf
    haveI : Infinite κ := not_finite_iff_infinite.mp hinf
    obtain ⟨F, hFcard⟩ := Infinite.exists_subset_card_eq κ r
    let eF := F.equivFinOfCardEq hFcard
    apply no_ind (fun k : Fin r => (eF.symm k).1)
    intro k1 k2 hk
    have hk' : eF.symm k1 = eF.symm k2 := Subtype.ext hk
    exact eF.symm.injective hk'
  haveI : Fintype κ := Fintype.ofFinite κ
  have hc : Fintype.card κ ≤ d - h' := by
    have hlt : Fintype.card κ < r := by
      by_contra hge
      have hle : r ≤ Fintype.card κ := Nat.le_of_not_gt hge
      obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset κ))
        (n := r) (by simpa using hle)
      let eF := F.equivFinOfCardEq hFcard
      apply no_ind (fun k : Fin r => (eF.symm k).1)
      intro k1 k2 hk
      have hk' : eF.symm k1 = eF.symm k2 := Subtype.ext hk
      exact eF.symm.injective hk'
    dsimp [r] at hlt
    omega
  let eκ : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  let η : Fin (Fintype.card κ) → ℕ → K := fun j => (a (eκ.symm j)).1
  refine ⟨Fintype.card κ, η, hc, ?_, ?_⟩
  · intro j
    exact (a (eκ.symm j)).2
  · intro s hs
    let sv : ι := ⟨s, hs⟩
    have hmem : vD sv ∈ Submodule.span C (Set.range (vD ∘ a)) := by
      rw [hspanD]
      exact Submodule.subset_span ⟨sv, rfl⟩
    obtain ⟨coeff, hcoeff⟩ :=
      (Submodule.mem_span_range_iff_exists_fun C).mp hmem
    let aFin : Fin (Fintype.card κ) → C := fun j => coeff (eκ.symm j)
    have hsumD : (∑ j : Fin (Fintype.card κ),
        aFin j • KaehlerDifferential.D C K ((η j) 1)) =
        KaehlerDifferential.D C K (s 1) := by
      have h1 : (∑ j : Fin (Fintype.card κ),
          aFin j • KaehlerDifferential.D C K ((η j) 1)) =
          ∑ j : Fin (Fintype.card κ),
            (fun i : κ => coeff i • vD (a i)) (eκ.symm j) := by
        apply Finset.sum_congr rfl
        intro j _
        rfl
      rw [h1, Equiv.sum_comp eκ.symm (fun i : κ => coeff i • vD (a i))]
      simpa only [Function.comp_apply] using hcoeff
    let s0 : ℕ → K := ∑ j : Fin (Fintype.card κ),
      actSeq K (const (p := p) (aFin j)) (η j)
    have hs0 : InH (p := p) K s0 := by
      exact inH_finset_sum (p := p) Finset.univ (fun j _ =>
        actSeq_mem_H (p := p) K (const (p := p) (aFin j)) (η j) (a (eκ.symm j)).2)
    let rseq : ℕ → K := s - s0
    have hr_inH : InH (p := p) K rseq := inH_sub hs hs0
    have hact_const_one : ∀ (a : C) (t : ℕ → K),
        actSeq K (const (p := p) a) t 1 = algebraMap C K a * t 1 := by
      intro a t
      rw [actSeq]
      simp [const]
    have hD_s0 : KaehlerDifferential.D C K (s0 1) =
        ∑ j : Fin (Fintype.card κ),
          aFin j • KaehlerDifferential.D C K ((η j) 1) := by
      have hs0_one : s0 1 = ∑ j : Fin (Fintype.card κ),
          actSeq K (const (p := p) (aFin j)) (η j) 1 := by
        simp [s0]
      rw [hs0_one, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hact_const_one]
      have hsm : algebraMap C K (aFin j) * (η j 1) = aFin j • (η j 1) := by
        rw [Algebra.smul_def]
      rw [hsm]
      exact Derivation.map_smul (KaehlerDifferential.D C K) (aFin j) ((η j) 1)
    have hDzero : KaehlerDifferential.D C K (rseq 1) = 0 := by
      have hr1 : rseq 1 = s 1 - s0 1 := by
        simp [rseq]
      rw [hr1, map_sub, hD_s0, ← hsumD, sub_self]
    obtain ⟨s', hs', hdiff⟩ :=
      eq_frobenius_of_firstDifferential_eq_zero (C := C) (L := L) (p := p)
        g K hK rseq hr_inH hDzero
    have hfgK : (⊤ : IntermediateField C K).FG := by
      rw [IntermediateField.fg_top_iff, IntermediateField.essFiniteType_iff, hK]
      exact IntermediateField.fg_adjoin_of_finite (Set.finite_range g)
    obtain ⟨y, hy⟩ :=
      (CarlitzAxSchanuel.Field.kaehlerD_eq_zero_iff (C := C) (K := K) p hfgK
        (rseq 1)).mp hDzero
    have hact_tau : ∀ b ≥ 2,
        actSeq K (tau (C := C) (p := p)) s' b = s' (b - 1) ^ p := by
      intro b hb
      unfold actSeq
      rw [Finset.sum_eq_single 1]
      · simp [tau]
      · intro t ht hne
        simp [tau, hne]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    refine ⟨aFin, s', hs', ?_⟩
    intro b hb
    by_cases hb1 : b = 1
    · subst b
      have hτ1 : actSeq K (tau (C := C) (p := p)) s' 1 = 0 := by
        rw [actSeq]
        simp [tau]
      have heq : (((s 1 : K) : L) -
            ((((∑ j, actSeq K (const (p := p) (aFin j)) (η j)) +
              actSeq K (tau (C := C) (p := p)) s') 1 : K) : L)) =
          ((rseq 1 : K) : L) := by
        simp [rseq, s0, hτ1]
      rw [heq]
      refine ⟨(y : L), y.2, ?_⟩
      rw [hy]
      simp
    · have hb2 : 2 ≤ b := by omega
      have hτb := hact_tau b hb2
      have hdiffb := hdiff (b - 1) (by omega)
      rw [show b - 1 + 1 = b by omega] at hdiffb
      have heq : (((s b : K) : L) -
            ((((∑ j, actSeq K (const (p := p) (aFin j)) (η j)) +
              actSeq K (tau (C := C) (p := p)) s') b : K) : L)) =
          ((rseq b : K) : L) - ((s' (b - 1) : K) : L) ^ p := by
        change ((s b : K) : L) - ((s0 + actSeq K (tau (C := C) (p := p)) s') b : L) =
          ((rseq b : K) : L) - ((s' (b - 1) : K) : L) ^ p
        simp only [rseq, Pi.sub_apply, Pi.add_apply, IntermediateField.coe_add]
        rw [hτb]
        push_cast
        ring
      rw [heq]
      exact hdiffb

/-! ### Helpers for E18b-2 -/

omit [Fact p.Prime] [CharP C p] in
/-- The constant `1` of `C` is the unit of the skew series ring. -/
lemma const_one_eq : const (C := C) (p := p) 1 = 1 := by
  ext n
  rfl

/-- Coefficient of `τ^t · const a`: it is `a^(p^t)` at `t` and vanishes elsewhere. -/
lemma coeff_tau_pow_const (a : C) (t n : ℕ) :
    (tau ^ t * const (p := p) a).coeff n = if n = t then a ^ (p ^ t) else 0 := by
  rw [tau_pow_mul]
  by_cases hnt : n = t
  · subst n
    have h := (coeff_mul_tau_pow (frobTwist t (const (p := p) a)) t 0).1
    simp only [zero_add] at h
    rw [h, if_pos rfl]
    simp [frobTwist, const]
  · rw [if_neg hnt]
    by_cases hlt : n < t
    · exact (coeff_mul_tau_pow (frobTwist t (const (p := p) a)) t n).2 n hlt
    · have hgt : t < n := by omega
      have h1 := (coeff_mul_tau_pow (frobTwist t (const (p := p) a)) t (n - t)).1
      have hidx : n - t + t = n := by omega
      rw [hidx] at h1
      rw [h1]
      have hnt' : n - t ≠ 0 := by omega
      change (if n - t = 0 then a else 0) ^ (p ^ t) = 0
      rw [if_neg hnt']
      exact zero_pow (pow_ne_zero t (Fact.out : p.Prime).ne_zero)

/-- Action of `τ^t · const a` on a sequence at level `b`. -/
lemma actSeq_tau_pow_const (K : IntermediateField C L) (a : C) (t b : ℕ)
    (s : ℕ → K) :
    actSeq K (tau ^ t * const (p := p) a) s b =
      if t < b then algebraMap C K (a ^ (p ^ t)) * s (b - t) ^ (p ^ t) else 0 := by
  unfold actSeq
  have hp0 : ∀ u : ℕ, p ^ u ≠ 0 := fun u => pow_ne_zero u (Fact.out : p.Prime).ne_zero
  by_cases ht : t < b
  · rw [if_pos ht]
    rw [Finset.sum_eq_single_of_mem t (Finset.mem_range.mpr ht)]
    · rw [coeff_tau_pow_const, if_pos rfl]
    · intro u _ hne
      rw [coeff_tau_pow_const, if_neg hne]
      simp [hp0 u]
  · rw [if_neg ht]
    apply Finset.sum_eq_zero
    intro u hu
    have hub : u < b := Finset.mem_range.mp hu
    have hne : u ≠ t := by omega
    rw [coeff_tau_pow_const, if_neg hne]
    simp

/-- `τ^b` acting on a sequence vanishes at level `b`. -/
lemma actSeq_tau_pow_self (K : IntermediateField C L) (b : ℕ) (s : ℕ → K) :
    actSeq K (tau (C := C) (p := p) ^ b) s b = 0 := by
  have h1 : tau (C := C) (p := p) ^ b = tau (C := C) (p := p) ^ b * const (p := p) 1 := by
    rw [const_one_eq, mul_one]
  rw [h1, actSeq_tau_pow_const, if_neg (lt_irrefl b)]

/-- Action of a skew series on the zero sequence is zero. -/
lemma actSeq_zero (K : IntermediateField C L) (B : SkewSeries C p) :
    actSeq K B (0 : ℕ → K) = 0 := by
  funext b
  have hp0 : ∀ u : ℕ, p ^ u ≠ 0 := fun u => pow_ne_zero u (Fact.out : p.Prime).ne_zero
  unfold actSeq
  apply Finset.sum_eq_zero
  intro u _
  simp only [Pi.zero_apply]
  rw [zero_pow (hp0 u), mul_zero]

/-- The action `actSeq` is additive in the sequence. -/
lemma actSeq_finset_sum (K : IntermediateField C L) {ι : Type*} (σ : Finset ι)
    (B : SkewSeries C p) (s : ι → ℕ → K) :
    actSeq K B (∑ i ∈ σ, s i) = ∑ i ∈ σ, actSeq K B (s i) := by
  classical
  induction σ using Finset.induction_on with
  | empty => simpa using actSeq_zero (p := p) K B
  | insert i σ hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, actSeq_add_right, ih]

/-- Reflexivity of `≈`. -/
lemma HEquiv_refl (K : IntermediateField C L) (s : ℕ → K) :
    HEquiv (p := p) K s s := by
  intro b _
  refine ⟨0, K.zero_mem, ?_⟩
  simp [zero_pow (pow_ne_zero b (Fact.out : p.Prime).ne_zero)]

/-- Transitivity of `≈`. -/
lemma HEquiv_trans {K : IntermediateField C L} {s s' s'' : ℕ → K}
    (h1 : HEquiv (p := p) K s s') (h2 : HEquiv (p := p) K s' s'') :
    HEquiv (p := p) K s s'' := by
  intro b hb
  have h1b := h1 b hb
  have h2b := h2 b hb
  have heq : ((s b : K) : L) - ((s'' b : K) : L) =
      (((s b : K) : L) - ((s' b : K) : L)) + (((s' b : K) : L) - ((s'' b : K) : L)) := by
    ring
  rw [heq]
  exact isPowIn_add h1b h2b

/-- Addition of congruent sequences. -/
lemma HEquiv_add {K : IntermediateField C L} {s1 s1' s2 s2' : ℕ → K}
    (h1 : HEquiv (p := p) K s1 s1') (h2 : HEquiv (p := p) K s2 s2') :
    HEquiv (p := p) K (s1 + s2) (s1' + s2') := by
  intro b hb
  have h1b := h1 b hb
  have h2b := h2 b hb
  have heq : ((((s1 + s2) b : K) : L) - ((s1' + s2') b : K)) =
      (((s1 b : K) : L) - (s1' b)) + (((s2 b : K) : L) - (s2' b)) := by
    simp only [Pi.add_apply, IntermediateField.coe_add]
    ring
  rw [heq]
  exact isPowIn_add h1b h2b

/-- **E18b-2. Iteration.** The one-step property for a family `η` gives full generation over
`C⟦τ⟧`: iterate on `s'`, collect `Bⱼ = Σₜ τᵗ·a⁽ᵗ⁾ⱼ`, and use E18a-2c/d/e (level `b` sees only the
first `b` steps). -/
theorem generators_of_step [IsAlgClosed C] (K : IntermediateField C L) {c : ℕ}
    (η : Fin c → ℕ → K)
    (hstep : ∀ s : ℕ → K, InH (p := p) K s → ∃ (a : Fin c → C) (s' : ℕ → K),
      InH (p := p) K s' ∧
        HEquiv (p := p) K s (∑ j, actSeq K (const (p := p) (a j)) (η j) + actSeq K (tau (C := C) (p := p)) s'))
    (s : ℕ → K) (hs : InH (p := p) K s) :
    ∃ B : Fin c → SkewSeries C p, HEquiv (p := p) K s (∑ j, actSeq K (B j) (η j)) := by
  classical
  choose a snext hsnext heq using hstep
  let iter : ℕ → {t : ℕ → K // InH (p := p) K t} :=
    Nat.rec ⟨s, hs⟩ (fun _ cur => ⟨snext cur.1 cur.2, hsnext cur.1 cur.2⟩)
  let sN : ℕ → ℕ → K := fun n => (iter n).1
  let aN : ℕ → Fin c → C := fun n => a (iter n).1 (iter n).2
  let B : Fin c → SkewSeries C p := fun j => ⟨fun t => (aN t j) ^ (p ^ t)⟩
  refine ⟨B, ?_⟩
  have hstepN : ∀ N, HEquiv (p := p) K (sN N)
      (∑ j : Fin c, actSeq K (const (p := p) (aN N j)) (η j) +
        actSeq K (tau (C := C) (p := p)) (sN (N + 1))) := by
    intro N
    exact heq (iter N).1 (iter N).2
  let T : ℕ → ℕ → K := fun N =>
    ∑ t ∈ Finset.range N, ∑ j : Fin c,
      actSeq K (tau (C := C) (p := p) ^ t * const (p := p) (aN t j)) (η j)
  have hB_eq : ∀ (j : Fin c) (b : ℕ), actSeq K (B j) (η j) b =
      ∑ t ∈ Finset.range b, actSeq K (tau (C := C) (p := p) ^ t * const (p := p) (aN t j)) (η j) b := by
    intro j b
    change (∑ t ∈ Finset.range b,
        algebraMap C K ((aN t j) ^ (p ^ t)) * (η j) (b - t) ^ (p ^ t)) =
      ∑ t ∈ Finset.range b, actSeq K (tau (C := C) (p := p) ^ t * const (p := p) (aN t j)) (η j) b
    apply Finset.sum_congr rfl
    intro t ht
    have htb : t < b := Finset.mem_range.mp ht
    rw [actSeq_tau_pow_const, if_pos htb]
  have hP : ∀ n : ℕ, HEquiv (p := p) K (sN 0)
      (T (n + 1) + actSeq K (tau (C := C) (p := p) ^ (n + 1)) (sN (n + 1))) := by
    intro n
    induction n with
    | zero =>
        simpa [T, pow_one, pow_zero, one_mul] using hstepN 0
    | succ n ih =>
        let Csum : ℕ → K := ∑ j : Fin c,
          actSeq K (const (p := p) (aN (n + 1) j)) (η j)
        have htrans := HEquiv.actSeq (p := p) (K := K) (tau (C := C) (p := p) ^ (n + 1)) (hstepN (n + 1))
        have h1 : actSeq K (tau (C := C) (p := p) ^ (n + 1))
              (Csum + actSeq K (tau (C := C) (p := p)) (sN (n + 1 + 1))) =
            actSeq K (tau (C := C) (p := p) ^ (n + 1)) Csum +
              actSeq K (tau (C := C) (p := p) ^ (n + 1)) (actSeq K (tau (C := C) (p := p)) (sN (n + 1 + 1))) :=
          actSeq_add_right K (tau (C := C) (p := p) ^ (n + 1)) Csum _
        have h2 : actSeq K (tau (C := C) (p := p) ^ (n + 1)) Csum =
            ∑ j : Fin c,
              actSeq K (tau (C := C) (p := p) ^ (n + 1) * const (p := p) (aN (n + 1) j)) (η j) := by
          rw [show Csum = ∑ j : Fin c,
              actSeq K (const (p := p) (aN (n + 1) j)) (η j) from rfl]
          rw [actSeq_finset_sum K Finset.univ]
          apply Finset.sum_congr rfl
          intro j _
          rw [← actSeq_mul]
        have h3 : actSeq K (tau (C := C) (p := p) ^ (n + 1))
              (actSeq K (tau (C := C) (p := p)) (sN (n + 1 + 1))) =
            actSeq K (tau (C := C) (p := p) ^ (n + 1 + 1)) (sN (n + 1 + 1)) := by
          rw [← actSeq_mul]
          congr 2
        have htrans' : HEquiv (p := p) K
            (actSeq K (tau (C := C) (p := p) ^ (n + 1)) (sN (n + 1)))
            (∑ j : Fin c,
                actSeq K (tau (C := C) (p := p) ^ (n + 1) * const (p := p) (aN (n + 1) j)) (η j) +
              actSeq K (tau (C := C) (p := p) ^ (n + 1 + 1)) (sN (n + 1 + 1))) := by
          rw [← h2, ← h3, ← h1]
          exact htrans
        have hR : HEquiv (p := p) K
            (T (n + 1) + actSeq K (tau (C := C) (p := p) ^ (n + 1)) (sN (n + 1)))
            (T (n + 1) + (∑ j : Fin c,
                actSeq K (tau (C := C) (p := p) ^ (n + 1) * const (p := p) (aN (n + 1) j)) (η j) +
              actSeq K (tau (C := C) (p := p) ^ (n + 1 + 1)) (sN (n + 1 + 1)))) :=
          HEquiv_add (HEquiv_refl K (T (n + 1))) htrans'
        have hres := HEquiv_trans ih hR
        have hT : T (n + 1 + 1) = T (n + 1) + ∑ j : Fin c,
            actSeq K (tau (C := C) (p := p) ^ (n + 1) * const (p := p) (aN (n + 1) j)) (η j) := by
          simp [T, Finset.sum_range_succ]
        have hgoal : T (n + 1 + 1) + actSeq K (tau (C := C) (p := p) ^ (n + 1 + 1)) (sN (n + 1 + 1)) =
            T (n + 1) + (∑ j : Fin c,
                actSeq K (tau (C := C) (p := p) ^ (n + 1) * const (p := p) (aN (n + 1) j)) (η j) +
              actSeq K (tau (C := C) (p := p) ^ (n + 1 + 1)) (sN (n + 1 + 1))) := by
          rw [hT, add_assoc]
        rw [hgoal]
        exact hres
  have hTeq : ∀ b : ℕ, T b b = (∑ j : Fin c, actSeq K (B j) (η j)) b := by
    intro b
    simp only [T, Finset.sum_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    exact (hB_eq j b).symm
  intro b hb
  obtain ⟨n, rfl⟩ : ∃ n, b = n + 1 := ⟨b - 1, by omega⟩
  have hpb : IsPowIn (p := p) K (n + 1)
      (((sN 0) (n + 1) : L) -
        ((T (n + 1) + actSeq K (tau (C := C) (p := p) ^ (n + 1)) (sN (n + 1))) (n + 1) : K)) :=
    hP n (n + 1) (by omega)
  have hseq : (T (n + 1) + actSeq K (tau (C := C) (p := p) ^ (n + 1)) (sN (n + 1))) (n + 1) =
      (∑ j : Fin c, actSeq K (B j) (η j)) (n + 1) := by
    rw [Pi.add_apply, hTeq (n + 1), actSeq_tau_pow_self K (n + 1) (sN (n + 1)), add_zero]
  rw [hseq] at hpb
  exact hpb

/-- Helper for E18c-1/E18e-1: `ι : C⟦τ⟧ → C((τ))` is injective. -/
lemma iota_injective_fwd :
    Function.Injective (ι : SkewSeries C p → SkewLaurent C p) := by
  intro x y h
  exact OreLocalization.numeratorHom_inj (S := nonZeroDivisors (SkewSeries C p))
    (fun z hz => hz.1) h

/-- Helper for E18c-1/E18e-1: `ι τ` is nonzero. -/
lemma iota_tau_ne_zero_fwd : ι (tau (C := C) (p := p)) ≠ 0 := by
  intro h
  have h0 : (tau (C := C) (p := p)) = 0 := iota_injective_fwd (by simpa using h)
  have hc := congrArg (fun z : SkewSeries C p => z.coeff 1) h0
  simp [SkewSeries.tau] at hc

/-- Helper for E18c-1/E18e-1: every Ore fraction `r /ₒ s` is `(ι s)⁻¹ * ι r`. -/
lemma oreDiv_eq_inv_mul_fwd (r : SkewSeries C p) (s : nonZeroDivisors (SkewSeries C p)) :
    (r /ₒ s : SkewLaurent C p) = (ι (s : SkewSeries C p))⁻¹ * ι r := by
  have hsne : (s : SkewSeries C p) ≠ 0 := nonZeroDivisors.coe_ne_zero s
  have hsneD : ι (s : SkewSeries C p) ≠ 0 := by
    intro h
    apply hsne
    apply iota_injective_fwd
    simpa using h
  have hmul : ι (s : SkewSeries C p) * (r /ₒ s : SkewLaurent C p) = ι r := by
    simpa [ι, SkewSeries.toLaurent] using
      (OreLocalization.mul_cancel (r := r) (s := s)
        (t := (1 : nonZeroDivisors (SkewSeries C p))))
  calc (r /ₒ s : SkewLaurent C p)
      = (ι (s : SkewSeries C p))⁻¹ * (ι (s : SkewSeries C p) * (r /ₒ s : SkewLaurent C p)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hsneD, one_mul]
    _ = (ι (s : SkewSeries C p))⁻¹ * ι r := by rw [hmul]

/-- Helper for E18c-1/E18e-1: every element of `C((τ))` is `(ι τ)^(-k)` times an image of a series. -/
lemma exists_tau_inv_mul_iota_fwd (x : SkewLaurent C p) :
    ∃ (k : ℕ) (a : SkewSeries C p), x = (ι (tau (C := C) (p := p)) ^ k)⁻¹ * ι a := by
  classical
  by_cases hx : x = 0
  · refine ⟨0, 0, ?_⟩
    simp [hx]
  · revert hx
    induction x using OreLocalization.ind with
    | _ r s =>
      intro hx
      have hsne : (s : SkewSeries C p) ≠ 0 := nonZeroDivisors.coe_ne_zero s
      obtain ⟨u, k, hu, horder, hsu⟩ :=
        SkewSeries.exists_isUnit_mul_tau_pow (s : SkewSeries C p) hsne
      let uinv : SkewSeries C p := ((hu.unit)⁻¹ : (SkewSeries C p)ˣ)
      have hu_mul_inv : u * uinv = 1 := by
        have h := hu.unit.mul_inv
        simp [uinv, IsUnit.unit_spec hu]
      have huinv_eq : (ι u)⁻¹ = ι uinv := by
        apply inv_eq_of_mul_eq_one_right
        rw [← map_mul, hu_mul_inv, map_one]
      refine ⟨k, uinv * r, ?_⟩
      calc (r /ₒ s : SkewLaurent C p)
          = (ι (s : SkewSeries C p))⁻¹ * ι r := oreDiv_eq_inv_mul_fwd r s
        _ = ((ι u * (ι (tau (C := C) (p := p))) ^ k))⁻¹ * ι r := by
              rw [hsu, map_mul, map_pow]
        _ = ((ι (tau (C := C) (p := p))) ^ k)⁻¹ * (ι u)⁻¹ * ι r := by rw [mul_inv_rev]
        _ = ((ι (tau (C := C) (p := p))) ^ k)⁻¹ * ι uinv * ι r := by rw [huinv_eq]
        _ = ((ι (tau (C := C) (p := p))) ^ k)⁻¹ * ι (uinv * r) := by
              rw [mul_assoc, ← map_mul]

/-! ### E18c. A relation among `m > d − h'` elements of `H` -/

/-- **E18c-1. Left kernel over `C⟦τ⟧`.** An `m × c` matrix with `c < m` has a nonzero row
vector `Y` with `Y B = 0`: rank over the division ring `C((τ))`, then clear denominators
(every nonzero series is a unit times a power of `τ`, `exists_isUnit_mul_tau_pow`). -/
theorem exists_left_kernel [PerfectRing C p] {m c : ℕ} (hcm : c < m) (B : Matrix (Fin m) (Fin c) (SkewSeries C p)) :
    ∃ Y : Fin m → SkewSeries C p, Y ≠ 0 ∧ ∀ j, ∑ k, Y k * B k j = 0 := by
  classical
  let D := SkewLaurent C p
  have hnot : ¬ LinearIndependent D (fun k : Fin m => fun j : Fin c => (ι (B k j) : D)) := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    have hrank : Module.finrank D (Fin c → D) = c := by
      simpa using (Module.finrank_fintype_fun_eq_card D (η := Fin c))
    rw [hrank] at hle
    simp only [Fintype.card_fin] at hle
    omega
  rw [Fintype.not_linearIndependent_iff] at hnot
  obtain ⟨g, hgsum, k0, hk0⟩ := hnot
  have hgj : ∀ j, ∑ k, g k * ι (B k j) = 0 := by
    intro j
    have h := congrFun hgsum j
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
  choose n a ha using fun k : Fin m => exists_tau_inv_mul_iota_fwd (g k)
  let A : ℕ := Finset.univ.sup n
  let Y : Fin m → SkewSeries C p := fun k => tau ^ (A - n k) * a k
  have hnle : ∀ k, n k ≤ A := fun k => Finset.le_sup (Finset.mem_univ k)
  have hYk : ∀ k, ι (Y k) = (ι (tau (C := C) (p := p))) ^ A * g k := by
    intro k
    rw [ha k]
    have hpow : (ι (tau (C := C) (p := p))) ^ A *
        ((ι (tau (C := C) (p := p))) ^ n k)⁻¹ =
        (ι (tau (C := C) (p := p))) ^ (A - n k) := by
      rw [← pow_sub₀ (ι (tau (C := C) (p := p))) iota_tau_ne_zero_fwd (hnle k)]
    simp only [Y, map_mul, map_pow]
    rw [← mul_assoc, hpow]
  refine ⟨Y, ?_, fun j => ?_⟩
  · intro hY
    have hYk0 : Y k0 = 0 := by rw [hY]; rfl
    have hzero : (ι (tau (C := C) (p := p))) ^ A * g k0 = 0 := by
      rw [← hYk k0, hYk0, map_zero]
    have hpow : (ι (tau (C := C) (p := p))) ^ A ≠ 0 :=
      pow_ne_zero A iota_tau_ne_zero_fwd
    exact hk0 ((mul_eq_zero.mp hzero).resolve_left hpow)
  · apply iota_injective_fwd
    rw [map_sum]
    calc ∑ k, ι (Y k * B k j)
        = ∑ k, ι (Y k) * ι (B k j) := by simp [map_mul]
      _ = ∑ k, ((ι (tau (C := C) (p := p))) ^ A * g k) * ι (B k j) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hYk k]
      _ = (ι (tau (C := C) (p := p))) ^ A * ∑ k, g k * ι (B k j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [mul_assoc]
      _ = 0 := by rw [hgj j, mul_zero]
      _ = ι (0 : SkewSeries C p) := by rw [map_zero]

/-- Action of the zero skew series is zero. -/
lemma actSeq_zero_left (K : IntermediateField C L) (s : ℕ → K) :
    actSeq K (0 : SkewSeries C p) s = 0 := by
  funext b
  simp [actSeq]

/-- The action `actSeq` is additive in the operator over finite sums. -/
lemma actSeq_finset_sum_left (K : IntermediateField C L) {ι : Type*} (σ : Finset ι)
    (B : ι → SkewSeries C p) (s : ℕ → K) :
    actSeq K (∑ i ∈ σ, B i) s = ∑ i ∈ σ, actSeq K (B i) s := by
  classical
  induction σ using Finset.induction_on with
  | empty =>
      simpa using actSeq_zero_left (p := p) K s
  | insert i σ hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, actSeq_add_left, ih]

/-- Finite sums of congruent sequences are congruent. -/
lemma HEquiv_finset_sum {K : IntermediateField C L} {ι : Type*} (σ : Finset ι)
    {s s' : ι → ℕ → K}
    (h : ∀ i ∈ σ, HEquiv (p := p) K (s i) (s' i)) :
    HEquiv (p := p) K (∑ i ∈ σ, s i) (∑ i ∈ σ, s' i) := by
  classical
  induction σ using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact HEquiv_refl K 0
  | insert i σ hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact HEquiv_add (h i (Finset.mem_insert_self i σ))
        (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- **E18c-2. Relation.** `m` elements of `H` with `d < m + h'` satisfy a nontrivial relation
over `C⟦τ⟧` modulo `≈`. From E18b-1/2 (`ηₖ ≈ Σⱼ Bₖⱼ hⱼ`, `c ≤ d − h' < m`) and E18c-1. -/
theorem exists_relation_H [IsAlgClosed C] {rg : ℕ} (g : Fin rg → L)
    (K : IntermediateField C L) (hK : K = IntermediateField.adjoin C (Set.range g))
    {d h' : ℕ} (hd : ∃ t : Fin d → K, IsTranscendenceBasis C t)
    (hp' : Module.finrank (frobenius L p).fieldRange L = p ^ h')
    (pinf : ∀ y : L, (∀ b : ℕ, ∃ z : L, y = z ^ (p ^ b)) → y ∈ Set.range (algebraMap C L))
    (gen : ∀ y : L, y ∈ Subfield.closure (((frobenius L p).fieldRange : Set L) ∪ Set.range g))
    {m : ℕ} (hm : d < m + h') (η : Fin m → ℕ → K) (hη : ∀ k, InH (p := p) K (η k)) :
    ∃ Y : Fin m → SkewSeries C p, Y ≠ 0 ∧ HEquiv (p := p) K (∑ k, actSeq K (Y k) (η k)) 0 := by
  classical
  have hpdeg : h' ≤ d := pdeg_le_trdeg g K hK hd hp' gen
  obtain ⟨c, ξ, hc, hξ, hstep⟩ :=
    exists_generators_step (p := p) g K hK hd hp' pinf gen
  have hcm : c < m := by omega
  have hrep : ∀ k : Fin m, ∃ B : Fin c → SkewSeries C p,
      HEquiv (p := p) K (η k) (∑ j, actSeq K (B j) (ξ j)) := by
    intro k
    exact generators_of_step K ξ hstep (η k) (hη k)
  choose B hB using hrep
  let M : Matrix (Fin m) (Fin c) (SkewSeries C p) := fun k j => B k j
  obtain ⟨Y, hY, hker⟩ := exists_left_kernel (p := p) hcm M
  refine ⟨Y, hY, ?_⟩
  have hstepk : ∀ k : Fin m, HEquiv (p := p) K (actSeq K (Y k) (η k))
      (∑ j : Fin c, actSeq K (Y k * B k j) (ξ j)) := by
    intro k
    have hYact := HEquiv.actSeq (p := p) (K := K) (Y k) (hB k)
    convert hYact using 1
    rw [actSeq_finset_sum K Finset.univ]
    apply Finset.sum_congr rfl
    intro j _
    rw [← actSeq_mul]
  have hsum1 : HEquiv (p := p) K (∑ k : Fin m, actSeq K (Y k) (η k))
      (∑ k : Fin m, ∑ j : Fin c, actSeq K (Y k * B k j) (ξ j)) :=
    HEquiv_finset_sum Finset.univ (fun k _ => hstepk k)
  have hzero : (∑ k : Fin m, ∑ j : Fin c, actSeq K (Y k * B k j) (ξ j)) = (0 : ℕ → K) := by
    funext b
    simp only [Finset.sum_apply, Pi.zero_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    have hM : ∑ k : Fin m, Y k * B k j = 0 := by
      simpa [M] using hker j
    rw [← Finset.sum_apply, ← actSeq_finset_sum_left K Finset.univ
      (fun k => Y k * B k j) (ξ j), hM]
    exact congrFun (actSeq_zero_left (p := p) K (ξ j)) b
  rw [hzero] at hsum1
  exact hsum1

/-! ### E18d. From the relation to the rank condition -/

/-- Coefficients of a finite sum of series are the sums of the coefficients. -/
lemma coeff_sum_series {ι : Type*} (s : Finset ι) (f : ι → SkewSeries C p) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Coefficient formula for a product, as a sum over `range (n+1)`. -/
lemma coeff_mul_eq_range (a b : SkewSeries C p) (c : ℕ) :
    (a * b).coeff c = ∑ i ∈ Finset.range (c + 1), a.coeff i * b.coeff (c - i) ^ (p ^ i) := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a.coeff i * b.coeff j ^ (p ^ i)) c

/-- **E18d-1. Graph identity.** Acting with `Y` on the graph-row sequences (L1.3a) gives the
truncated evaluation of the row `[Y F, −Y]` on `(u, Fu)`. Exact identity. -/
theorem actSeq_graphRows {n m : ℕ} (F : Matrix (Fin m) (Fin n) (SkewSeries C p))
    (u : Fin n → L) (Fu : Fin m → L) (K : IntermediateField C L) (η : Fin m → ℕ → K)
    (hη : ∀ j b, (η j b : L) =
      ∑ i, ∑ t ∈ Finset.range b, algebraMap C L ((F j i).coeff t) * u i ^ (p ^ t) - Fu j)
    (Y : Fin m → SkewSeries C p) (b : ℕ) :
    ((∑ k, actSeq K (Y k) (η k)) b : L) =
      evalTrunc (Fin.append (fun i => ∑ k, Y k * F k i) (fun k => -Y k)) (Fin.append u Fu) b := by
  have hcoe : ∀ (B : SkewSeries C p) (s : ℕ → K) (c : ℕ),
      ((actSeq K B s c : K) : L) =
        ∑ t ∈ Finset.range c, algebraMap C L (B.coeff t) * ((s (c - t) : K) : L) ^ (p ^ t) := by
    intro B s c
    simp [actSeq, map_sum]
  have hpow : ∀ (x : L) (t t' : ℕ), (x ^ (p ^ t')) ^ (p ^ t) = x ^ (p ^ (t + t')) := by
    intro x t t'
    rw [← pow_mul, ← pow_add, add_comm]
  have hflip : ∀ (b : ℕ) (g : ℕ → ℕ → L),
      ∑ t ∈ Finset.range b, ∑ t' ∈ Finset.range (b - t), g t t' =
        ∑ T ∈ Finset.range b, ∑ s ∈ Finset.range (T + 1), g s (T - s) := by
    intro b g
    exact (Finset.sum_range_diag_flip b g).symm
  have hsum : ((∑ k, actSeq K (Y k) (η k)) b : L) = ∑ k, ((actSeq K (Y k) (η k) b : K) : L) := by
    simp [Finset.sum_apply, map_sum]
  rw [hsum, evalTrunc, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, coeff_sum_series, coeff_neg, coeff_mul_eq_range,
    hcoe, hη, map_sum, map_mul, map_neg, Finset.sum_mul, neg_mul, mul_neg]
  simp only [sub_pow_char_pow, sum_pow_char_pow, mul_pow, hpow, map_pow, Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← sub_eq_add_neg, mul_sub]
  congr 1
  calc _ = ∑ k, ∑ i, ∑ t ∈ Finset.range b, ∑ t' ∈ Finset.range (b - t),
            algebraMap C L ((Y k).coeff t) * ((algebraMap C L ((F k i).coeff t')) ^ (p ^ t) *
              u i ^ (p ^ (t + t'))) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        exact Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ t ∈ Finset.range b, ∑ t' ∈ Finset.range (b - t),
            algebraMap C L ((Y k).coeff t) * ((algebraMap C L ((F k i).coeff t')) ^ (p ^ t) *
              u i ^ (p ^ (t + t'))) := Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ T ∈ Finset.range b, ∑ s ∈ Finset.range (T + 1),
            algebraMap C L ((Y k).coeff s) * algebraMap C L ((F k i).coeff (T - s)) ^ (p ^ s) *
              u i ^ (p ^ T) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        refine (hflip b (fun t t' => algebraMap C L ((Y k).coeff t) *
          ((algebraMap C L ((F k i).coeff t')) ^ (p ^ t) * u i ^ (p ^ (t + t'))))).trans ?_
        refine Finset.sum_congr rfl fun T hT => Finset.sum_congr rfl fun s hs => ?_
        have hsT : s + (T - s) = T := by
          have := Finset.mem_range.mp hs
          omega
        simp only [hsT]
        ring
    _ = ∑ i, ∑ T ∈ Finset.range b, ∑ k, ∑ s ∈ Finset.range (T + 1),
            algebraMap C L ((Y k).coeff s) * algebraMap C L ((F k i).coeff (T - s)) ^ (p ^ s) *
              u i ^ (p ^ T) := Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- **E18d-2. Choice of `[P Q]`.** If the row `[Y F, −Y]` (`Y ≠ 0`) lies in the `C((τ))`-span of
rows `R`, a maximal independent subfamily `R ∘ σ = [P Q]` is independent while the rows of
`P + Q F` are dependent (the coefficients `X` of `[YF, −Y]` give `Σ Xᵢ (Pᵢ + QᵢF) = YF − YF = 0`,
and `X ≠ 0`). Linear algebra over the division ring. -/
theorem exists_rankCondition_witness {n m e : ℕ} (F : Matrix (Fin m) (Fin n) (SkewSeries C p))
    (R : Fin e → Fin (n + m) → SkewSeries C p) (Y : Fin m → SkewSeries C p) (hY : Y ≠ 0)
    (hspan : (fun i => ι (Fin.append (fun i => ∑ k, Y k * F k i) (fun k => -Y k) i)) ∈
      Submodule.span (SkewLaurent C p) (Set.range fun k i => ι (R k i))) :
    ∃ (s : ℕ) (σ : Fin s → Fin e),
      LinearIndependent (SkewLaurent C p) (fun i : Fin s =>
        Sum.elim (fun j => ι (R (σ i) (Fin.castAdd m j))) (fun j => ι (R (σ i) (Fin.natAdd n j)))) ∧
      ¬ LinearIndependent (SkewLaurent C p) (fun i : Fin s => fun j =>
        ι (((Matrix.of fun i j => R (σ i) (Fin.castAdd m j)) +
          (Matrix.of fun i j => R (σ i) (Fin.natAdd n j)) * F) i j)) := by
  classical
  have hι : Function.Injective (ι : SkewSeries C p → SkewLaurent C p) :=
    OreLocalization.numeratorHom_inj fun x hx =>
      (mem_nonZeroDivisorsLeft_iff _).mpr fun y hy =>
        (mul_eq_zero.mp hy).resolve_left (nonZeroDivisors.ne_zero hx)
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent (SkewLaurent C p)
    (Set.range fun k j => ι (R k j) : Set (Fin (n + m) → SkewLaurent C p))
  have hbfin : b.Finite := (Set.finite_range _).subset hbsub
  haveI : Finite b := hbfin.to_subtype
  choose σ0 hσ0 using fun x : b => Set.mem_range.mp (hbsub x.2)
  obtain ⟨σ', hσ'⟩ : ∃ σ' : Fin (Nat.card b) → Fin e, ∀ i, σ' i = σ0 ((Finite.equivFin b).symm i) :=
    ⟨_, fun i => rfl⟩
  have hw : ∀ i, (fun j => ι (R (σ' i) j)) = ((Finite.equivFin b).symm i).1 := fun i => by
    rw [hσ' i]
    exact hσ0 _
  have hwli : LinearIndependent (SkewLaurent C p) (fun i => fun j => ι (R (σ' i) j)) := by
    convert hbli.comp (fun i : Fin (Nat.card b) => (Finite.equivFin b).symm i)
      (Equiv.injective _) using 1
    funext i
    exact hw i
  have hrange : Set.range (fun i => fun j => ι (R (σ' i) j)) = b := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      change (fun j => ι (R (σ' i) j)) ∈ b
      rw [hw i]
      exact ((Finite.equivFin b).symm i).2
    · intro hx
      refine ⟨Finite.equivFin b ⟨x, hx⟩, ?_⟩
      exact (hw _).trans (congrArg Subtype.val ((Finite.equivFin b).symm_apply_apply ⟨x, hx⟩))
  have hv : (fun i => ι (Fin.append (fun i => ∑ k, Y k * F k i) (fun k => -Y k) i)) ∈
      Submodule.span (SkewLaurent C p) b := by
    rw [hbspan]
    exact hspan
  rw [← hrange] at hv
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hv
  refine ⟨Nat.card b, σ', ?_, ?_⟩
  · have hT := hwli.map' (LinearEquiv.funCongrLeft (SkewLaurent C p) (SkewLaurent C p)
      (finSumFinEquiv (m := n) (n := m))).toLinearMap (LinearEquiv.ker _)
    convert hT using 1
    funext i
    funext x
    rcases x with j | j <;> rfl
  · rw [Fintype.not_linearIndependent_iff]
    refine ⟨c, ?_, ?_⟩
    · funext j
      have hP : ∀ j, ∑ i, c i * ι (R (σ' i) (Fin.castAdd m j)) = ∑ k, ι (Y k) * ι (F k j) := by
        intro j
        have h1 := congrFun hc (Fin.castAdd m j)
        simpa [Finset.sum_apply, Fin.append_left, map_sum, map_mul] using h1
      have hQ : ∀ k, ∑ i, c i * ι (R (σ' i) (Fin.natAdd n k)) = -ι (Y k) := by
        intro k
        have h1 := congrFun hc (Fin.natAdd n k)
        simpa [Finset.sum_apply, Fin.append_right, map_neg] using h1
      have hdouble : ∑ i, ∑ k, c i * (ι (R (σ' i) (Fin.natAdd n k)) * ι (F k j)) =
          ∑ k, (∑ i, c i * ι (R (σ' i) (Fin.natAdd n k))) * ι (F k j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.mul_apply,
        Matrix.of_apply, Pi.zero_apply, map_add, map_sum, map_mul, Finset.mul_sum, mul_add,
        Finset.sum_add_distrib]
      rw [hdouble, hP j]
      simp only [hQ, neg_mul, Finset.sum_neg_distrib, add_neg_cancel]
    · by_contra h
      push_neg at h
      apply hY
      have hz : (fun i => ι (Fin.append (fun i => ∑ k, Y k * F k i) (fun k => -Y k) i)) = 0 := by
        rw [← hc]
        exact Finset.sum_eq_zero fun i _ => by rw [h i, zero_smul]
      have h3 : ∀ j, -(Y j) = 0 := fun j => by
        apply hι
        rw [map_zero]
        simpa [Fin.append_right] using congrFun hz (Fin.natAdd n j)
      funext j
      simpa using h3 j

/-! ### E18e. Evaluation on the inputs -/

/-- **E18e-1. Clearing denominators.** A `C((τ))`-combination of rows of skew series with
values in skew series becomes, after multiplying by a power of `τ`, a `C⟦τ⟧`-combination. -/
theorem exists_tau_pow_mul_mem_span [PerfectRing C p] {s n : ℕ} (R : Fin s → Fin n → SkewSeries C p)
    (v : Fin n → SkewSeries C p)
    (hv : (fun j => ι (v j)) ∈ Submodule.span (SkewLaurent C p) (Set.range fun i j => ι (R i j))) :
    ∃ (a : ℕ) (Y : Fin s → SkewSeries C p), ∀ j, tau ^ a * v j = ∑ i, Y i * R i j := by
  classical
  obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv
  have hf' : ∀ j, ∑ i, f i * ι (R i j) = ι (v j) := by
    intro j
    have h := congrFun hf j
    simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [← h]
    refine (Finset.sum_subset (Finset.subset_univ f.support) ?_).symm
    intro x _ hx
    simp [Finsupp.notMem_support_iff.mp hx]
  choose n a ha using fun i : Fin s => exists_tau_inv_mul_iota_fwd (f i)
  let A : ℕ := Finset.univ.sup n
  let Y : Fin s → SkewSeries C p := fun i => tau ^ (A - n i) * a i
  have hnle : ∀ i, n i ≤ A := fun i => Finset.le_sup (Finset.mem_univ i)
  refine ⟨A, Y, fun j => ?_⟩
  apply iota_injective_fwd
  calc ι (tau ^ A * v j)
      = (ι (tau (C := C) (p := p))) ^ A * ι (v j) := by rw [map_mul, map_pow]
    _ = (ι (tau (C := C) (p := p))) ^ A * ∑ i, f i * ι (R i j) := by rw [← hf' j]
    _ = ∑ i, (ι (tau (C := C) (p := p))) ^ A * (f i * ι (R i j)) := by rw [Finset.mul_sum]
    _ = ∑ i, ι (Y i * R i j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ha i]
        have hpow : (ι (tau (C := C) (p := p))) ^ A *
            ((ι (tau (C := C) (p := p))) ^ n i)⁻¹ =
            (ι (tau (C := C) (p := p))) ^ (A - n i) := by
          rw [← pow_sub₀ (ι (tau (C := C) (p := p))) iota_tau_ne_zero_fwd (hnle i)]
        simp only [Y, map_mul, map_pow]
        rw [← mul_assoc, ← mul_assoc, hpow]
    _ = ι (∑ i, Y i * R i j) := by rw [map_sum]

/-- Evaluating a row on a tuple is the sum of the corresponding sequence actions on constant
sequences. -/
theorem evalTrunc_eq_actSeq_top {r : ℕ} (A : Fin r → SkewSeries C p) (g : Fin r → L)
    (b : ℕ) :
    evalTrunc A g b =
      ∑ i, ((actSeq (⊤ : IntermediateField C L) (A i)
        (fun _ => (⟨g i, Set.mem_univ _⟩ : ↥(⊤ : IntermediateField C L))) b :
          ↥(⊤ : IntermediateField C L)) : L) := by
  simp [evalTrunc, actSeq, Finset.sum_apply]

/-- Truncated evaluation is additive in the operator row. -/
theorem evalTrunc_add_fwd {r : ℕ} (A B : Fin r → SkewSeries C p)
    (g : Fin r → L) (b : ℕ) :
    evalTrunc (A + B) g b = evalTrunc A g b + evalTrunc B g b := by
  simp only [evalTrunc, Pi.add_apply, SkewSeries.coeff_add, map_add, add_mul]
  simp_rw [Finset.sum_add_distrib]

/-- The sequence action is additive over a finite sum of operators. -/
theorem actSeq_zero_sequence_fwd (K : IntermediateField C L) (A : SkewSeries C p) :
    actSeq K A (0 : ℕ → K) = 0 := by
  funext b
  simp only [actSeq, Pi.zero_apply]
  apply Finset.sum_eq_zero
  intro x hx
  rw [zero_pow (pow_ne_zero x (Fact.out : p.Prime).ne_zero), mul_zero]

/-- The sequence action of the zero operator vanishes. -/
theorem actSeq_zero_operator_fwd (K : IntermediateField C L) (s : ℕ → K) :
    actSeq K (0 : SkewSeries C p) s = 0 := by
  funext b
  simp [actSeq]

/-- The sequence action is additive over a finite sum of operators. -/
theorem actSeq_sum_operator_fwd (K : IntermediateField C L) {ι : Type*}
    (t : Finset ι) (A : ι → SkewSeries C p) (s : ℕ → K) :
    actSeq K (∑ i ∈ t, A i) s = ∑ i ∈ t, actSeq K (A i) s := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact actSeq_zero_operator_fwd K s
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, actSeq_add_left, Finset.sum_insert ha, ih]

/-- The sequence action is additive over a finite sum of input sequences. -/
theorem actSeq_sum_sequence_fwd (K : IntermediateField C L) (A : SkewSeries C p)
    {ι : Type*} (t : Finset ι) (s : ι → ℕ → K) :
    actSeq K A (∑ i ∈ t, s i) = ∑ i ∈ t, actSeq K A (s i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact actSeq_zero_sequence_fwd K A
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, actSeq_add_right, Finset.sum_insert ha, ih]

/-- Multiplication of skew operators corresponds to composition on sequences in the top field. -/
theorem actSeq_mul_top (A B : SkewSeries C p) (g : ℕ → L) (b : ℕ) :
    ((actSeq (⊤ : IntermediateField C L) (A * B)
      (fun n => ⟨g n, Set.mem_univ _⟩) b : ↥(⊤ : IntermediateField C L)) : L) =
      ((actSeq (⊤ : IntermediateField C L) A
        (actSeq (⊤ : IntermediateField C L) B (fun n => ⟨g n, Set.mem_univ _⟩)) b :
          ↥(⊤ : IntermediateField C L)) : L) := by
  exact congrArg Subtype.val (congrFun (actSeq_mul (⊤ : IntermediateField C L) A B
    (fun n => ⟨g n, Set.mem_univ _⟩)) b)

/-- Evaluation of a matrix product is composition of the row actions on the evaluations of its
right factor. -/
theorem evalTrunc_matrix_mul_top {r s n : ℕ}
    (A : Matrix (Fin r) (Fin s) (SkewSeries C p))
    (B : Matrix (Fin s) (Fin n) (SkewSeries C p)) (g : Fin n → L)
    (i : Fin r) (b : ℕ) :
    evalTrunc (fun j => (A * B) i j) g b =
      ((∑ k, actSeq (⊤ : IntermediateField C L) (A i k)
        (fun d => ⟨evalTrunc (fun j => B k j) g d, Set.mem_univ _⟩) b :
                ↥(⊤ : IntermediateField C L)) : L) := by
  classical
  let cseq (j : Fin n) : ℕ → ↥(⊤ : IntermediateField C L) :=
    fun _ => ⟨g j, Set.mem_univ _⟩
  let bseq (k : Fin s) : ℕ → ↥(⊤ : IntermediateField C L) :=
    fun d => ⟨evalTrunc (fun j => B k j) g d, Set.mem_univ _⟩
  have hbseq (k : Fin s) :
      bseq k = ∑ j, actSeq (⊤ : IntermediateField C L) (B k j) (cseq j) := by
    funext d
    apply Subtype.ext
    simpa [cseq, Finset.sum_apply] using evalTrunc_eq_actSeq_top (fun j => B k j) g d
  rw [evalTrunc_eq_actSeq_top]
  calc
    (∑ j, ((actSeq (⊤ : IntermediateField C L) ((A * B) i j) (cseq j) b :
        ↥(⊤ : IntermediateField C L)) : L)) =
        ∑ j, ((actSeq (⊤ : IntermediateField C L)
          (∑ k, A i k * B k j) (cseq j) b : ↥(⊤ : IntermediateField C L)) : L) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_apply]
    _ = ∑ j, ∑ k, ((actSeq (⊤ : IntermediateField C L) (A i k * B k j)
          (cseq j) b : ↥(⊤ : IntermediateField C L)) : L) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simpa using congrArg Subtype.val (congrFun
        (actSeq_sum_operator_fwd (⊤ : IntermediateField C L) Finset.univ
          (fun k => A i k * B k j) (cseq j)) b)
    _ = ∑ k, ∑ j, ((actSeq (⊤ : IntermediateField C L) (A i k * B k j)
          (cseq j) b : ↥(⊤ : IntermediateField C L)) : L) := by
      rw [Finset.sum_comm]
    _ = ∑ k, ∑ j, ((actSeq (⊤ : IntermediateField C L) (A i k)
          (actSeq (⊤ : IntermediateField C L) (B k j) (cseq j)) b :
            ↥(⊤ : IntermediateField C L)) : L) := by
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
      exact congrArg Subtype.val (congrFun (actSeq_mul (⊤ : IntermediateField C L)
        (A i k) (B k j) (cseq j)) b)
    _ = ∑ k, ((actSeq (⊤ : IntermediateField C L) (A i k) (bseq k) b :
          ↥(⊤ : IntermediateField C L)) : L) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hseq := congrArg Subtype.val (congrArg
        (fun v => actSeq (⊤ : IntermediateField C L) (A i k) v b) (hbseq k))
      have hdist := congrArg Subtype.val (congrFun
        (actSeq_sum_sequence_fwd (⊤ : IntermediateField C L) (A i k) Finset.univ
          (fun j => actSeq (⊤ : IntermediateField C L) (B k j) (cseq j))) b)
      have hsumval : ((∑ j, actSeq (⊤ : IntermediateField C L) (A i k)
          (actSeq (⊤ : IntermediateField C L) (B k j) (cseq j)) b :
            ↥(⊤ : IntermediateField C L)) : L) =
          ∑ j, ((actSeq (⊤ : IntermediateField C L) (A i k)
            (actSeq (⊤ : IntermediateField C L) (B k j) (cseq j)) b :
              ↥(⊤ : IntermediateField C L)) : L) := by
        change (algebraMap (⊤ : IntermediateField C L) L)
          (∑ j, actSeq (⊤ : IntermediateField C L) (A i k)
            (actSeq (⊤ : IntermediateField C L) (B k j) (cseq j)) b) = _
        rw [map_sum]
        rfl
      simp only [Finset.sum_apply] at hdist
      rw [hsumval] at hdist
      exact hdist.symm.trans hseq.symm
    _ = ((∑ k, actSeq (⊤ : IntermediateField C L) (A i k)
          (fun d => ⟨evalTrunc (fun j => B k j) g d, Set.mem_univ _⟩) b :
            ↥(⊤ : IntermediateField C L)) : L) := by
      have hsum : (∑ k, actSeq (⊤ : IntermediateField C L) (A i k) (bseq k) b) =
          ∑ k, actSeq (⊤ : IntermediateField C L) (A i k)
            (fun d => ⟨evalTrunc (fun j => B k j) g d, Set.mem_univ _⟩) b := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rfl
      calc
        ∑ k, ((actSeq (⊤ : IntermediateField C L) (A i k) (bseq k) b :
            ↥(⊤ : IntermediateField C L)) : L) =
            ((∑ k, actSeq (⊤ : IntermediateField C L) (A i k) (bseq k) b :
              ↥(⊤ : IntermediateField C L)) : L) := by
                change (∑ k, (algebraMap (⊤ : IntermediateField C L) L)
                  (actSeq (⊤ : IntermediateField C L) (A i k) (bseq k) b)) = _
                rw [← map_sum]
                rfl
        _ = ((∑ k, actSeq (⊤ : IntermediateField C L) (A i k)
              (fun d => ⟨evalTrunc (fun j => B k j) g d, Set.mem_univ _⟩) b :
                ↥(⊤ : IntermediateField C L)) : L) := by rw [hsum]

/-- Compatibility of `Fu` with `F(u)` makes a graph-row evaluation equivalent to its
polynomial-annihilator evaluation. -/
theorem evalTrunc_graphRow_equiv_fwd [IsAlgClosed C] {n m s h : ℕ}
    {F : Matrix (Fin m) (Fin n) (SkewSeries C p)} {u : Fin n → L} {Fu : Fin m → L}
    (hD : FieldData F L u Fu h) (P : Matrix (Fin s) (Fin n) (SkewSeries C p))
    (Q : Matrix (Fin s) (Fin m) (SkewSeries C p)) (i : Fin s) :
    HEquiv (p := p) (⊤ : IntermediateField C L)
      (fun b => ⟨evalTrunc (fun j => (P + Q * F) i j) u b, Set.mem_univ _⟩)
      (fun b => ⟨evalTrunc (Fin.append (P i) (Q i)) (Fin.append u Fu) b,
        Set.mem_univ _⟩) := by
  classical
  let cseq (j : Fin n) : ℕ → ↥(⊤ : IntermediateField C L) :=
    fun _ => ⟨u j, Set.mem_univ _⟩
  let fseq (j : Fin m) : ℕ → ↥(⊤ : IntermediateField C L) :=
    fun b => ⟨evalTrunc (fun k => F j k) u b, Set.mem_univ _⟩
  let useq (j : Fin m) : ℕ → ↥(⊤ : IntermediateField C L) :=
    fun _ => ⟨Fu j, Set.mem_univ _⟩
  let pseq : ℕ → ↥(⊤ : IntermediateField C L) :=
    fun b => ⟨evalTrunc (fun j => P i j) u b, Set.mem_univ _⟩
  let qfseq : ℕ → ↥(⊤ : IntermediateField C L) :=
    ∑ j, actSeq (⊤ : IntermediateField C L) (Q i j) (fseq j)
  let quseq : ℕ → ↥(⊤ : IntermediateField C L) :=
    ∑ j, actSeq (⊤ : IntermediateField C L) (Q i j) (useq j)
  have hcompat (j : Fin m) : HEquiv (p := p) (⊤ : IntermediateField C L)
      (useq j) (fseq j) := by
    intro b hb
    obtain ⟨z, hz⟩ := hD.compat j b
    refine ⟨z, Set.mem_univ _, ?_⟩
    simpa [useq, fseq, evalTrunc] using hz
  have hQ : HEquiv (p := p) (⊤ : IntermediateField C L) quseq qfseq := by
    change HEquiv (p := p) (⊤ : IntermediateField C L)
      (∑ j, actSeq (⊤ : IntermediateField C L) (Q i j) (useq j))
      (∑ j, actSeq (⊤ : IntermediateField C L) (Q i j) (fseq j))
    apply HEquiv.sum_fwd Finset.univ
    intro j hj
    exact HEquiv.actSeq (Q i j) (hcompat j)
  have hPval : ∀ b, ((pseq b : ↥(⊤ : IntermediateField C L)) : L) =
      evalTrunc (fun j => P i j) u b := fun _ => rfl
  have hQFval : ∀ b, ((qfseq b : ↥(⊤ : IntermediateField C L)) : L) =
      evalTrunc (fun j => (Q * F) i j) u b := by
    intro b
    symm
    simpa [qfseq, fseq] using evalTrunc_matrix_mul_top Q F u i b
  have hQuval : ∀ b, ((quseq b : ↥(⊤ : IntermediateField C L)) : L) =
      evalTrunc (fun j => Q i j) Fu b := by
    intro b
    simpa [quseq, useq] using (evalTrunc_eq_actSeq_top (fun j => Q i j) Fu b).symm
  have hS (b : ℕ) :
      ((⟨evalTrunc (fun j => (P + Q * F) i j) u b, Set.mem_univ _⟩ :
        ↥(⊤ : IntermediateField C L))) = pseq b + qfseq b := by
    apply Subtype.ext
    change evalTrunc ((fun j => P i j) + (fun j => (Q * F) i j)) u b = _
    rw [evalTrunc_add_fwd]
    push_cast
    rw [← hPval b, ← hQFval b]
  have hA (b : ℕ) :
      ((⟨evalTrunc (Fin.append (P i) (Q i)) (Fin.append u Fu) b,
        Set.mem_univ _⟩ : ↥(⊤ : IntermediateField C L))) = pseq b + quseq b := by
    apply Subtype.ext
    rw [evalTrunc_append_fwd]
    push_cast
    rw [← hPval b, ← hQuval b]
  have hrel := HEquiv.add_fwd (HEquiv.refl_fwd pseq) hQ
  have hrel' := HEquiv.symm_fwd hrel
  have hSfun : (fun b => ⟨evalTrunc (fun j => (P + Q * F) i j) u b,
      Set.mem_univ _⟩ : ℕ → ↥(⊤ : IntermediateField C L)) = pseq + qfseq := funext hS
  have hAfun : (fun b => ⟨evalTrunc (Fin.append (P i) (Q i)) (Fin.append u Fu) b,
      Set.mem_univ _⟩ : ℕ → ↥(⊤ : IntermediateField C L)) = pseq + quseq := funext hA
  rw [hSfun, hAfun]
  exact hrel'

/-- A finite sum of `p^B`-th powers is a `p^B`-th power. -/
theorem exists_pow_sum_fwd {ι : Type*} (S : Finset ι) (f : ι → L) (B : ℕ)
    (h : ∀ i ∈ S, ∃ z : L, f i = z ^ (p ^ B)) : ∃ z : L, ∑ i ∈ S, f i = z ^ (p ^ B) := by
  classical
  choose! z hz using h
  refine ⟨∑ i ∈ S, z i, ?_⟩
  rw [← iterateFrobenius_def p B, map_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [hz i hi, iterateFrobenius_def]

/-- Acting on an eventually zero sequence gives a deep Frobenius power at late levels. -/
theorem actSeq_top_eventually_zero_fwd [IsAlgClosed C] (A : SkewSeries C p) (w : ℕ → L)
    {N : ℕ} (hw : ∀ d, N ≤ d → w d = 0) (B b : ℕ) (hb : B + N ≤ b) :
    ∃ z : L, ((actSeq (⊤ : IntermediateField C L) A (fun d => ⟨w d, Set.mem_univ _⟩) b :
      ↥(⊤ : IntermediateField C L)) : L) = z ^ (p ^ B) := by
  have hval : ((actSeq (⊤ : IntermediateField C L) A (fun d => ⟨w d, Set.mem_univ _⟩) b :
      ↥(⊤ : IntermediateField C L)) : L) =
        ∑ t ∈ Finset.range b, algebraMap C L (A.coeff t) * w (b - t) ^ (p ^ t) := by
    simp [actSeq]
  rw [hval]
  apply exists_pow_sum_fwd
  intro t ht
  rw [Finset.mem_range] at ht
  by_cases htB : B ≤ t
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (A.coeff t)
      (pow_pos (Fact.out : p.Prime).pos B)
    refine ⟨algebraMap C L r * w (b - t) ^ (p ^ (t - B)), ?_⟩
    rw [mul_pow, ← map_pow, hr, ← pow_mul, ← pow_add, Nat.sub_add_cancel htB]
  · refine ⟨0, ?_⟩
    rw [hw (b - t) (by omega), zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero),
      zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), mul_zero]

/-- Coefficients of `τ^a · c`. -/
theorem coeff_tau_pow_mul_const_fwd (a : ℕ) (x : C) (t : ℕ) :
    (tau (C := C) (p := p) ^ a * const x).coeff t = if t = a then x ^ (p ^ a) else 0 := by
  rw [tau_pow_mul]
  by_cases ht : t < a
  · rw [(coeff_mul_tau_pow _ a 0).2 t ht, if_neg (by omega)]
  · obtain ⟨k, rfl⟩ : ∃ k, t = k + a := ⟨t - a, by omega⟩
    rw [(coeff_mul_tau_pow _ a k).1]
    rcases k with _ | k
    · simp [frobTwist, const]
    · simp [frobTwist, const, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]

/-- **E18e-2. Evaluation.** If `[P Q]` are polynomial rows annihilating `(u, Fu)` and the
constant row `c` lies in the `C((τ))`-span of the rows of `P + Q F`, then `c·u` is a constant.
Route: E18e-1 gives `τ^a c = Σ Yᵢ (Pᵢ + QᵢF)`; evaluate truncated at level `b`: the left side
is `(c·u)^{p^a}`, and by `compat` the right side is `≡ Σ Yᵢ·(Pᵢu + QᵢFu) = 0` modulo
`L^{p^{b−N}}` (`N` bounds the degrees). So `(c·u)^{p^a} ∈ ⋂_b L^{p^b} = C` (`pinf`), and
`c·u ∈ C` as `C` is perfect. -/
theorem mem_range_of_rankRow [IsAlgClosed C] {n m s h : ℕ}
    {F : Matrix (Fin m) (Fin n) (SkewSeries C p)} {u : Fin n → L} {Fu : Fin m → L}
    (hD : FieldData F L u Fu h)
    (P : Matrix (Fin s) (Fin n) (SkewSeries C p)) (Q : Matrix (Fin s) (Fin m) (SkewSeries C p))
    (hP : ∀ i j, (P i j).IsPoly) (hQ : ∀ i j, (Q i j).IsPoly)
    (hann : ∀ i, PolyAnnihilates (Fin.append (P i) (Q i)) (Fin.append u Fu))
    (c : Fin n → C)
    (hc : (fun j => ι (const (c j))) ∈
      Submodule.span (SkewLaurent C p) (Set.range fun i j => ι ((P + Q * F) i j))) :
    ∑ i, algebraMap C L (c i) * u i ∈ Set.range (algebraMap C L) := by
  classical
  haveI : CharP (⊤ : IntermediateField C L) p :=
    charP_of_injective_algebraMap (algebraMap C (⊤ : IntermediateField C L)).injective p
  have hp0 : ∀ k : ℕ, p ^ k ≠ 0 := fun k => pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  obtain ⟨a, Y, hY⟩ := exists_tau_pow_mul_mem_span (fun i j => (P + Q * F) i j)
    (fun j => const (c j)) hc
  set cu : L := ∑ i, algebraMap C L (c i) * u i with hcu
  -- annihilation bounds
  choose N hNc hN0 using hann
  set Nall : ℕ := ∑ k, N k
  have hNle : ∀ k, N k ≤ Nall := fun k =>
    Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  let w : Fin s → ℕ → L := fun k d => evalTrunc (Fin.append (P k) (Q k)) (Fin.append u Fu) d
  have hw : ∀ k d, Nall ≤ d → w k d = 0 := by
    intro k d hd
    simp only [w]
    rw [evalTrunc_eq_of_coeff_vanish_fwd _ _ (N k) d ((hNle k).trans hd) (hNc k)]
    exact hN0 k
  -- level-wise identity
  let Ym : Matrix (Fin 1) (Fin s) (SkewSeries C p) := fun _ i => Y i
  have hlev : ∀ b, a < b → cu ^ (p ^ a) =
      ((∑ k, actSeq (⊤ : IntermediateField C L) (Y k)
        (fun d => ⟨evalTrunc (fun j => (P + Q * F) k j) u d, Set.mem_univ _⟩) b :
          ↥(⊤ : IntermediateField C L)) : L) := by
    intro b hab
    have hmm := evalTrunc_matrix_mul_top Ym (P + Q * F) u 0 b
    have hrow : (fun j => (Ym * (P + Q * F)) 0 j) = fun j => tau ^ a * const (c j) := by
      funext j
      rw [hY j, Matrix.mul_apply]
    rw [hrow] at hmm
    rw [← hmm]
    simp only [evalTrunc, coeff_tau_pow_mul_const_fwd]
    rw [hcu, ← iterateFrobenius_def p a, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_range.mpr hab)]
    · rw [if_pos rfl, iterateFrobenius_def, mul_pow, map_pow]
    · intro t _ hta
      rw [if_neg hta, map_zero, zero_mul]
  -- deep powers
  have hdeep : ∀ B, ∃ z : L, cu ^ (p ^ a) = z ^ (p ^ B) := by
    intro B
    have hb1 : a < B + Nall + a + 1 := by omega
    rw [hlev _ hb1]
    push_cast
    apply exists_pow_sum_fwd
    intro k _
    have heq := HEquiv.actSeq (Y k) (evalTrunc_graphRow_equiv_fwd hD P Q k)
      (B + Nall + a + 1) (by omega)
    obtain ⟨z1, -, hz1⟩ := heq
    obtain ⟨z2, hz2⟩ := actSeq_top_eventually_zero_fwd (Y k) (w k) (hw k) B
      (B + Nall + a + 1) (by omega)
    refine ⟨z2 + z1 ^ (p ^ (Nall + a + 1)), ?_⟩
    rw [add_pow_char_pow, ← hz2, ← pow_mul, ← pow_add,
      show Nall + a + 1 + B = B + Nall + a + 1 by omega, ← hz1]
    simp only [w]
    ring
  obtain ⟨γ, hγ⟩ := hD.pinf (cu ^ (p ^ a)) hdeep
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq γ (pow_pos (Fact.out : p.Prime).pos a)
  refine ⟨δ, ?_⟩
  have h0 : (cu - algebraMap C L δ) ^ (p ^ a) = 0 := by
    rw [sub_pow_char_pow, ← map_pow, hδ, hγ, sub_self]
  exact (sub_eq_zero.mp (pow_eq_zero_iff (hp0 a) |>.mp h0)).symm

end Core

open Core

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- **L1.8. Forward operator criterion** (the operator criterion, (2) ⇒ (1)), for `K` algebraically
closed. -/
/- **E18 assembly route.** Put `g = Fin.append u Fu`, `K = C(g)` (as an intermediate field). If
the conclusion fails, E18f `exists_small_transcendenceBasis` (with `N = m + h`) gives
`trdeg K = d < m + h ≤ m + h'`. The graph rows give `η ∈ H` (L1.3a `graphRow_mem_H`); `gen` for
`g` comes from `FieldData.gen`; E18c-2 gives `Y ≠ 0` with `Σ Yₖ ηₖ ≈ 0`; E18d-1 turns this into
`IsPowIn K b (evalTrunc [YF, −Y] g b)`; E10 `finite_equations` gives annihilating polynomial rows
`R` with `[YF, −Y]` in their span; E18d-2 gives `[P Q]`; `RankCondition` gives `c ∈ ℬ` in the
span of `P + QF`; E18e-2 makes `c·u` constant, contradicting `hfree`. -/
theorem forward_criterion [IsAlgClosed K] {n m : ℕ} {F : Matrix (Fin m) (Fin n) (SkewSeries K p)}
    {ℬ : Set (Fin n → K)} (hR : RankCondition F ℬ)
    {L : Type*} [Field L] [Algebra K L] [CharP L p] {u : Fin n → L} {Fu : Fin m → L} {h : ℕ}
    (hD : FieldData F L u Fu h)
    (hfree : ∀ c ∈ ℬ, ∑ i, algebraMap K L (c i) * u i ∉ Set.range (algebraMap K L)) :
    ∃ s : Finset (Fin n ⊕ Fin m), s.card = m + h ∧
      AlgebraicIndependent K (fun i : s => Sum.elim u Fu i.1) := by
  classical
  let v : Fin n ⊕ Fin m → L := Sum.elim u Fu
  change ∃ s : Finset (Fin n ⊕ Fin m), s.card = m + h ∧
    AlgebraicIndependent K (fun i : s => v i.1)
  by_contra hno
  have hsmall : ∀ s : Finset (Fin n ⊕ Fin m),
      AlgebraicIndependent K (fun i : s => v i.1) → s.card < m + h := by
    intro s hs
    by_contra hge
    have hle : m + h ≤ s.card := Nat.le_of_not_gt hge
    obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq hle
    have hsub : AlgebraicIndependent K (fun i : t => v i.1) := by
      have hsub' : AlgebraicIndependent K
          (fun i : t => v (⟨i.1, hts i.2⟩ : s).1) :=
        hs.comp (fun i : t => (⟨i.1, hts i.2⟩ : s)) (by
          intro a b hab
          exact Subtype.ext (congrArg (fun x : s => x.1) hab))
      simpa using hsub'
    exact hno ⟨t, htc, hsub⟩
  obtain ⟨d, t, hdlt, ht⟩ :=
    exists_small_transcendenceBasis (C := K) (L := L) v (m + h) hsmall
  let g : Fin (n + m) → L := Fin.append u Fu
  let e : Fin n ⊕ Fin m ≃ Fin (n + m) := finSumFinEquiv
  have hgv : g = v ∘ e.symm := by
    funext i
    rcases h : e.symm i with j | j
    · have hi : i = e (Sum.inl j) := by
        simpa [h] using (e.apply_symm_apply i).symm
      rw [hi]
      simp [g, v, e, Fin.append_left]
    · have hi : i = e (Sum.inr j) := by
        simpa [h] using (e.apply_symm_apply i).symm
      rw [hi]
      simp [g, v, e, Fin.append_right]
  have hrange_gv : Set.range g = Set.range v := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e.symm i, (congrFun hgv i).symm⟩
    · rintro ⟨a, rfl⟩
      refine ⟨e a, ?_⟩
      simpa using congrFun hgv (e a)
  have hrange_v : Set.range v = Set.range u ∪ Set.range Fu := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      cases a with
      | inl i => exact Or.inl ⟨i, rfl⟩
      | inr j => exact Or.inr ⟨j, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr j, rfl⟩
  let K0 : IntermediateField K L := IntermediateField.adjoin K (Set.range v)
  have hK0 : K0 = IntermediateField.adjoin K (Set.range g) := by
    dsimp [K0]
    rw [hrange_gv]
  obtain ⟨h', hh', hp'⟩ := hD.pdeg
  have hm : d < m + h' := by omega
  have hgen : ∀ y : L, y ∈ Subfield.closure
      (((frobenius L p).fieldRange : Set L) ∪ Set.range g) := by
    intro y
    rw [hrange_gv, hrange_v, ← Set.union_assoc]
    exact hD.gen y
  have hu_mem : ∀ i, u i ∈ K0 := by
    intro i
    simpa [K0, v] using
      (IntermediateField.subset_adjoin K (Set.range v) ⟨Sum.inl i, rfl⟩)
  have hFu_mem : ∀ j, Fu j ∈ K0 := by
    intro j
    simpa [K0, v] using
      (IntermediateField.subset_adjoin K (Set.range v) ⟨Sum.inr j, rfl⟩)
  choose η hηH hηeq using fun k : Fin m =>
    graphRow_mem_H (C := K) (L := L) (p := p) hD K0 hu_mem hFu_mem k
  obtain ⟨Y, hY, hrel⟩ :=
    exists_relation_H (C := K) (L := L) (p := p) g K0 hK0 ⟨t, ht⟩ hp'
      hD.pinf hgen hm η hηH
  let A : Fin (n + m) → SkewSeries K p :=
    Fin.append (fun i => ∑ k, Y k * F k i) (fun k => -Y k)
  have hApow : ∀ b ≥ 1, IsPowIn (p := p) K0 b (evalTrunc A g b) := by
    intro b hb
    have hgraph := actSeq_graphRows (C := K) (L := L) (p := p) F u Fu K0 η hηeq Y b
    have hrelb := hrel b hb
    have hzero : (((0 : ℕ → K0) b : K0) : L) = 0 := by simp
    have heq : evalTrunc A g b =
        (((∑ k, actSeq K0 (Y k) (η k)) b : K0) : L) -
          (((0 : ℕ → K0) b : K0) : L) := by
      rw [← hgraph, hzero, sub_zero]
    rw [heq]
    exact hrelb
  obtain ⟨e0, R, hRpoly, hRann, hRspan⟩ :=
    finite_equations (C := K) (L := L) (p := p) g K0 hK0 A hApow
  have hspan : (fun i => ι (Fin.append (fun i => ∑ k, Y k * F k i) (fun k => -Y k) i)) ∈
      Submodule.span (SkewLaurent K p) (Set.range fun k i => ι (R k i)) := by
    simpa [A] using hRspan
  obtain ⟨s, σ, hLind, hDep⟩ :=
    exists_rankCondition_witness (C := K) (p := p) F R Y hY hspan
  let P : Matrix (Fin s) (Fin n) (SkewSeries K p) :=
    Matrix.of fun i j => R (σ i) (Fin.castAdd m j)
  let Q : Matrix (Fin s) (Fin m) (SkewSeries K p) :=
    Matrix.of fun i j => R (σ i) (Fin.natAdd n j)
  have hPpoly : ∀ i j, (P i j).IsPoly := by
    intro i j
    simpa [P] using hRpoly (σ i) (Fin.castAdd m j)
  have hQpoly : ∀ i j, (Q i j).IsPoly := by
    intro i j
    simpa [Q] using hRpoly (σ i) (Fin.natAdd n j)
  have hLind' : LinearIndependent (SkewLaurent K p) (fun i : Fin s =>
      Sum.elim (fun j => ι (P i j)) (fun j => ι (Q i j))) := by
    simpa [P, Q] using hLind
  have hDep' : ¬ LinearIndependent (SkewLaurent K p) (fun i : Fin s => fun j =>
      ι ((P + Q * F) i j)) := by
    simpa [P, Q] using hDep
  obtain ⟨c, hcB, hcspan⟩ := hR s P Q hPpoly hQpoly hLind' hDep'
  have hann : ∀ i, PolyAnnihilates (Fin.append (P i) (Q i)) (Fin.append u Fu) := by
    intro i
    have hrow : Fin.append (P i) (Q i) = R (σ i) := by
      change Fin.append (fun j => R (σ i) (Fin.castAdd m j))
        (fun j => R (σ i) (Fin.natAdd n j)) = R (σ i)
      exact Fin.append_castAdd_natAdd (m := n) (n := m) (f := R (σ i))
    have hg : Fin.append u Fu = g := rfl
    rw [hrow, hg]
    exact hRann (σ i)
  have hrange_mem :=
    mem_range_of_rankRow (C := K) (L := L) (p := p) hD P Q hPpoly hQpoly hann c hcspan
  exact hfree c hcB hrange_mem

end CarlitzAxSchanuel

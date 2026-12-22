module

public import CarlitzAxSchanuel.MixedRank.Operator

@[expose] public section

set_option warningAsError false

/-!
# Basis selection from finite tuples
-/

namespace CarlitzAxSchanuel

/-- From a finite tuple `v: Fin n → L` over a field extension `L/K`, choose a
linearly independent subfamily (indexed by `Fin (finrank_K (span_K v))`) with an injective
index map `π` into the original tuple, spanning the same `K`-span as `v`. -/
theorem exists_linearIndependent_subfamily_span_eq
    {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ} (v : Fin n → L) :
    ∃ (w : Fin (Module.finrank K (Submodule.span K (Set.range v))) → L)
      (π : Fin (Module.finrank K (Submodule.span K (Set.range v))) → Fin n),
      Function.Injective π ∧
      (∀ j, w j = v (π j)) ∧
      LinearIndependent K w ∧
      Submodule.span K (Set.range w) = Submodule.span K (Set.range v) := by
  classical
  have hfin : Module.Finite K (Submodule.span K (Set.range v)) :=
    Module.Finite.span_of_finite K (Set.finite_range v)
  obtain ⟨w, hwmem, hwspan, hwind⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq K (Set.range v)
  have hchoose : ∀ j, ∃ i : Fin n, v i = w j := by
    intro j
    exact hwmem j
  let π : Fin (Module.finrank K (Submodule.span K (Set.range v))) → Fin n :=
    fun j => Classical.choose (hchoose j)
  have hπ : ∀ j, v (π j) = w j := fun j => Classical.choose_spec (hchoose j)
  refine ⟨w, π, ?_, ?_, hwind, hwspan⟩
  · intro i j hij
    apply hwind.injective
    rw [← hπ i, ← hπ j, hij]
  · intro j
    exact (hπ j).symm

end CarlitzAxSchanuel

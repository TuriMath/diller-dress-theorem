import Mathlib
import Theorems.DillerDressTheorem.A
import Theorems.DillerDressTheorem.B

namespace TuriMath.DillerDressTheorem

universe u v

/-- The two notions of "Pythagorean" agree (`x ^ 2 = x * x`). -/
theorem pyth_iff (K : Type*) [Field K] : A.IsPythagorean K ↔ B.PythagoreanB K := by
  simp only [A.IsPythagorean, B.PythagoreanB, sq]

/-- "Finite" in A (finite-dimensional) agrees with B (finite spanning set). -/
theorem fin_iff (F : Type u) (E : Type v) [Field F] [Field E] [Algebra F E] :
    FiniteDimensional F E ↔ ∃ s : Finset E, ∀ x : E, ∃ c : E → F, x = ∑ e ∈ s, c e • e := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := F) (M := E)
    refine ⟨s, fun x => ?_⟩
    have hx : x ∈ Submodule.span F (s : Set E) := by rw [hs]; trivial
    obtain ⟨f, _, hf⟩ := (Submodule.mem_span_finset).1 hx
    exact ⟨f, hf.symm⟩
  · rintro ⟨s, hs⟩
    refine ⟨⟨s, ?_⟩⟩
    rw [eq_top_iff]
    intro x _
    obtain ⟨c, hc⟩ := hs x
    rw [hc]
    exact Submodule.sum_mem _ fun e he =>
      Submodule.smul_mem _ _ (Submodule.subset_span (by exact_mod_cast he))

theorem equiv : A.Statement.{u, v} ↔ B.Statement.{u, v} := by
  constructor
  · intro hA F E _ _ _ hfin hE
    have : FiniteDimensional F E := (fin_iff F E).2 hfin
    exact (pyth_iff F).1 (hA F E ((pyth_iff E).2 hE))
  · intro hB F E _ _ _ hfin hE
    exact (pyth_iff F).2 (hB F E ((fin_iff F E).1 hfin) ((pyth_iff E).1 hE))

end TuriMath.DillerDressTheorem

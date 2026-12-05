import Mathlib

/-!
# Diller–Dress theorem: statement A (Noether)

Source (issue TuriMath/diller-dress-theorem#1, Wikipedia "Pythagorean field", citing
T. Y. Lam, *Orderings, valuations and quadratic forms*, p. 45; Diller–Dress 1965):

> In algebra, a Pythagorean field is a field in which every sum of two squares is a square […]
>
> This theorem states that if *E*/*F* is a finite field extension, and *E* is Pythagorean,
> then so is *F*.
-/

namespace TuriMath.DillerDressTheorem.A

universe u v

/-- "a Pythagorean field is a field in which every sum of two squares is a square":
for all `a b : K` there is `c : K` with `a ^ 2 + b ^ 2 = c ^ 2`. Exactly two squares, as quoted;
no characteristic or ordering assumption. -/
def IsPythagorean (K : Type u) [Field K] : Prop :=
  ∀ a b : K, ∃ c : K, a ^ 2 + b ^ 2 = c ^ 2

/-- The Diller–Dress theorem.

Mapping of the source to the Lean:
* "*E*/*F* … field extension" ↦ `F E` arbitrary fields (`[Field F] [Field E]`), any
  characteristic, with `[Algebra F E]` (a field hom `F →+* E`, i.e. `E` an extension of `F`).
* "finite" ↦ `[FiniteDimensional F E]`: `E` is finite-dimensional as an `F`-vector space.
* "*E* is Pythagorean" ↦ hypothesis `IsPythagorean E`.
* "then so is *F*" ↦ conclusion `IsPythagorean F`.
* Universes: `F : Type u`, `E : Type v` independently, so no size restriction on either field. -/
def Statement : Prop :=
  ∀ (F : Type u) (E : Type v) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E],
    IsPythagorean E → IsPythagorean F

/-! ## Sanity section: the hypotheses can all hold at once. -/

/-- `ℂ` is Pythagorean (it is algebraically closed). -/
theorem complex_isPythagorean : IsPythagorean ℂ := by
  intro a b
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (a ^ 2 + b ^ 2) two_pos
  exact ⟨c, hc.symm⟩

/-- A genuine (degree 2) finite extension `ℂ / ℝ` with Pythagorean top field: every hypothesis
of `Statement` holds at once. -/
example : ∃ (F : Type) (E : Type) (_ : Field F) (_ : Field E) (_ : Algebra F E),
    FiniteDimensional F E ∧ IsPythagorean E :=
  ⟨ℝ, ℂ, inferInstance, inferInstance, inferInstance, inferInstance, complex_isPythagorean⟩

/-- Characteristic 2 is allowed: `ZMod 2 / ZMod 2` with `ZMod 2` Pythagorean
(`a ^ 2 + b ^ 2 = (a + b) ^ 2` there). -/
example : ∃ (F : Type) (E : Type) (_ : Field F) (_ : Field E) (_ : Algebra F E),
    FiniteDimensional F E ∧ IsPythagorean E :=
  ⟨ZMod 2, ZMod 2, inferInstance, inferInstance, inferInstance, inferInstance,
    fun a b => ⟨a + b, by fin_cases a <;> fin_cases b <;> decide⟩⟩

/-- The predicate is not vacuous: `ℚ` is not Pythagorean (`1 ^ 2 + 1 ^ 2 = 2` is not a square). -/
example : ¬ IsPythagorean ℚ := by
  intro h
  obtain ⟨c, hc⟩ := h 1 1
  have : Irrational (Real.sqrt 2) := irrational_sqrt_two
  apply this
  refine ⟨|c|, ?_⟩
  have h2 : ((c : ℝ)) ^ 2 = 2 := by exact_mod_cast (by norm_num at hc; linarith : c ^ 2 = 2)
  push_cast
  rw [← Real.sqrt_sq_eq_abs, h2]

end TuriMath.DillerDressTheorem.A

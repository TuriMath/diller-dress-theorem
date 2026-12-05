import Mathlib

/-!
# Diller–Dress theorem: statement B (Gauss, blind to A)

Source (Wikipedia, "Pythagorean field", citing Lam, CBMS 52, p. 45;
Diller–Dress, Arch. Math. 16 (1965)):

> In algebra, a Pythagorean field is a field in which every sum of two squares is a square […]
>
> This theorem states that if *E*/*F* is a finite field extension, and *E* is Pythagorean,
> then so is *F*.

## Mapping, source → Lean (one line each)

* "a Pythagorean field … every sum of two squares is a square"
  → `PythagoreanB K := ∀ a b : K, ∃ c : K, a * a + b * b = c * c`
  (written out with products, not `IsSquare`, to stay elementary).
* "*E*/*F* … field extension" → `[Field F] [Field E] [Algebra F E]`
  (an algebra map between fields is an injective ring hom, i.e. a field extension).
* "finite" → there is a finite set `s : Finset E` spanning `E` over `F`:
  every `x : E` equals `∑ e ∈ s, c e • e` for some coefficients `c : E → F`.
  (Elementary form of "finite-dimensional as an `F`-vector space"; no `FiniteDimensional`.)
* "*E* is Pythagorean" → hypothesis `PythagoreanB E`.
* "then so is *F*" → conclusion `PythagoreanB F`.
* Fields of any characteristic (char 2 included) and any universes `u`, `v`: no extra hypotheses.
-/

namespace TuriMath.DillerDressTheorem.B

universe u v

/-- A field `K` is Pythagorean: every sum of two squares in `K` is a square in `K`. -/
def PythagoreanB (K : Type*) [Field K] : Prop :=
  ∀ a b : K, ∃ c : K, a * a + b * b = c * c

/-- **Diller–Dress.** If `E/F` is a finite extension of fields (E is spanned over F by a finite
set) and `E` is Pythagorean, then `F` is Pythagorean. -/
def Statement : Prop :=
  ∀ (F : Type u) (E : Type v) [Field F] [Field E] [Algebra F E],
    (∃ s : Finset E, ∀ x : E, ∃ c : E → F, x = ∑ e ∈ s, c e • e) →
    PythagoreanB E → PythagoreanB F

/-! ## Sanity section: the hypotheses can all hold at once -/

/-- `ℝ` is Pythagorean: take `c = √(a² + b²)`. -/
theorem real_pythagorean : PythagoreanB ℝ := fun a b =>
  ⟨Real.sqrt (a * a + b * b),
    (Real.mul_self_sqrt (add_nonneg (mul_self_nonneg a) (mul_self_nonneg b))).symm⟩

/-- `ℂ` is Pythagorean (it is algebraically closed, so every element is a square). -/
theorem complex_pythagorean : PythagoreanB ℂ := fun a b => by
  obtain ⟨c, hc⟩ := IsAlgClosed.isSquare (a * a + b * b)
  exact ⟨c, hc⟩

/-- All hypotheses at once: `ℂ / ℝ` is spanned by `{1, I}` and `ℂ` is Pythagorean. -/
example : (∃ s : Finset ℂ, ∀ x : ℂ, ∃ c : ℂ → ℝ, x = ∑ e ∈ s, c e • e) ∧ PythagoreanB ℂ := by
  refine ⟨⟨{1, Complex.I}, fun x => ⟨fun e => if e = 1 then x.re else x.im, ?_⟩⟩,
    complex_pythagorean⟩
  have h1I : (1 : ℂ) ≠ Complex.I := by simp [Complex.ext_iff]
  rw [Finset.sum_pair h1I]
  simp [h1I.symm]

/-- Trivial extension `ℝ / ℝ` spanned by `{1}`, also all hypotheses at once. -/
example : (∃ s : Finset ℝ, ∀ x : ℝ, ∃ c : ℝ → ℝ, x = ∑ e ∈ s, c e • e) ∧ PythagoreanB ℝ :=
  ⟨⟨{1}, fun x => ⟨fun _ => x, by simp⟩⟩, real_pythagorean⟩

/-! ## Concrete checks -/

local instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

/-- `𝔽₃` is not Pythagorean: the squares are `0, 1`, and `1² + 1² = 2` is not one of them. -/
example : ¬ PythagoreanB (ZMod 3) := by
  intro h
  obtain ⟨c, hc⟩ := h 1 1
  revert c; decide

/-- `𝔽₂` is Pythagorean: `a² + b² = (a + b)²` in characteristic 2. -/
example : PythagoreanB (ZMod 2) := by
  intro a b; exact ⟨a + b, by revert a b; decide⟩

/-- `ℚ` is not Pythagorean: `1² + 1² = 2` is not a rational square. -/
example : ¬ PythagoreanB ℚ := by
  intro h
  obtain ⟨c, hc⟩ := h 1 1
  have : Irrational (Real.sqrt 2) := irrational_sqrt_two
  apply this
  refine ⟨|c|, ?_⟩
  have h2 : ((c : ℝ)) * c = 2 := by exact_mod_cast (by linarith [hc] : c * c = 2)
  rw [Rat.cast_abs, ← Real.sqrt_mul_self_eq_abs, h2]

end TuriMath.DillerDressTheorem.B

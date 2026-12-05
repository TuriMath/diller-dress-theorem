import Mathlib
import Theorems.DillerDressTheorem.A

/-!
# Diller–Dress theorem: proof

Strategy (elementary, no quadratic-form theory):
* Characteristic 2: every field is Pythagorean (`a^2 + b^2 = (a+b)^2`).
* Otherwise induct on `[E : K]` over intermediate fields `K`. If `K` is not Pythagorean there is
  `x ∈ K` with `d = 1 + x^2` a non-square in `K`; `E` Pythagorean gives `y ∈ E`, `y^2 = d`.
  `K' = K(y) = {u + v y}` is a field strictly above `K`, so Pythagorean by induction.
  Then `1 + (x+y)^2 = 2y(x+y)` is a square `β^2` in `K'`, `β = u + v y`; comparing coefficients
  and taking the norm `N = u^2 - d v^2` gives `N^2 = 4d`, so `d = (N/2)^2` is a square in `K`.
-/

namespace TuriMath.DillerDressTheorem

open TuriMath.DillerDressTheorem.A

section aux

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- The field `K(y) = {u + v y}` for `y ^ 2 = 1 + x ^ 2` with `1 + x^2` a non-square of `K`. -/
def adjSq (K : IntermediateField F E) (x y : E) (hy2 : y ^ 2 = 1 + x ^ 2)
    (hdn : ∀ c ∈ K, c ^ 2 ≠ 1 + x ^ 2) (hx : x ∈ K) : IntermediateField F E :=
  Subfield.toIntermediateField
    { carrier := {z | ∃ u ∈ K, ∃ v ∈ K, z = u + v * y}
      mul_mem' := by
        rintro _ _ ⟨u, hu, v, hv, rfl⟩ ⟨u', hu', v', hv', rfl⟩
        have hD : (1 + x ^ 2 : E) ∈ K := add_mem (one_mem K) (pow_mem hx 2)
        refine ⟨u * u' + (1 + x ^ 2) * (v * v'), ?_, u * v' + u' * v, ?_, ?_⟩
        · exact add_mem (mul_mem hu hu') (mul_mem hD (mul_mem hv hv'))
        · exact add_mem (mul_mem hu hv') (mul_mem hu' hv)
        · linear_combination (v * v') * hy2
      one_mem' := ⟨1, one_mem K, 0, zero_mem K, by simp⟩
      add_mem' := by
        rintro _ _ ⟨u, hu, v, hv, rfl⟩ ⟨u', hu', v', hv', rfl⟩
        exact ⟨u + u', add_mem hu hu', v + v', add_mem hv hv', by ring⟩
      zero_mem' := ⟨0, zero_mem K, 0, zero_mem K, by simp⟩
      neg_mem' := by
        rintro _ ⟨u, hu, v, hv, rfl⟩
        exact ⟨-u, neg_mem hu, -v, neg_mem hv, by ring⟩
      inv_mem' := by
        rintro z ⟨u, hu, v, hv, rfl⟩
        by_cases hz : u + v * y = 0
        · rw [hz]; simp only [inv_zero]; exact ⟨0, zero_mem K, 0, zero_mem K, by simp⟩
        have hN : u ^ 2 - (1 + x ^ 2) * v ^ 2 ≠ 0 := by
          intro hN
          by_cases hv0 : v = 0
          · subst hv0
            apply hz
            have : u ^ 2 = 0 := by simpa using hN
            simp [pow_eq_zero_iff (two_ne_zero) |>.1 this]
          · apply hdn (u / v) (div_mem hu hv)
            field_simp
            linear_combination hN
        have hD : (1 + x ^ 2 : E) ∈ K := add_mem (one_mem K) (pow_mem hx 2)
        refine ⟨u / (u ^ 2 - (1 + x ^ 2) * v ^ 2), ?_, -v / (u ^ 2 - (1 + x ^ 2) * v ^ 2), ?_, ?_⟩
        · exact div_mem hu (sub_mem (pow_mem hu 2) (mul_mem hD (pow_mem hv 2)))
        · exact div_mem (neg_mem hv) (sub_mem (pow_mem hu 2) (mul_mem hD (pow_mem hv 2)))
        · apply inv_eq_of_mul_eq_one_right
          rw [show u / (u ^ 2 - (1 + x ^ 2) * v ^ 2) + -v / (u ^ 2 - (1 + x ^ 2) * v ^ 2) * y
            = (u - v * y) / (u ^ 2 - (1 + x ^ 2) * v ^ 2) by ring,
            ← mul_div_assoc, div_eq_one_iff_eq hN]
          linear_combination (-v ^ 2) * hy2 }
    (fun r => ⟨algebraMap F E r, (K.algebraMap_mem r), 0, zero_mem K, by simp⟩)

theorem mem_adjSq (K : IntermediateField F E) (x y : E) (hy2 : y ^ 2 = 1 + x ^ 2)
    (hdn : ∀ c ∈ K, c ^ 2 ≠ 1 + x ^ 2) (hx : x ∈ K) (z : E) :
    z ∈ adjSq K x y hy2 hdn hx ↔ ∃ u ∈ K, ∃ v ∈ K, z = u + v * y := Iff.rfl

/-- The core computation: `K(y)` cannot be Pythagorean. -/
theorem quad_false (K K' : IntermediateField F E) (hle : K ≤ K') (x y : E) (hx : x ∈ K)
    (hy : y ∈ K') (hy2 : y ^ 2 = 1 + x ^ 2) (hdn : ∀ c ∈ K, c ^ 2 ≠ 1 + x ^ 2)
    (hK' : ∀ z ∈ K', ∃ u ∈ K, ∃ v ∈ K, z = u + v * y) (h2 : (2 : E) ≠ 0)
    (hP : IsPythagorean K') : False := by
  have hxK' : x ∈ K' := hle hx
  obtain ⟨c, hc⟩ := hP 1 ⟨x + y, add_mem hxK' hy⟩
  have hc' : (1 : E) + (x + y) ^ 2 = (c : E) ^ 2 := by
    have := congrArg Subtype.val hc
    simpa using this
  obtain ⟨u, hu, v, hv, hcuv⟩ := hK' c c.2
  rw [hcuv] at hc'
  have hD : (1 + x ^ 2 : E) ∈ K := add_mem (one_mem K) (pow_mem hx 2)
  have h2K : (2 : E) ∈ K := by
    have := add_mem (one_mem K) (one_mem K)
    rwa [one_add_one_eq_two] at this
  have hind : ∀ p q : E, p ∈ K → q ∈ K → p + q * y = 0 → p = 0 ∧ q = 0 := by
    intro p q hp hq h
    by_cases hq0 : q = 0
    · subst hq0
      simp at h
      exact ⟨h, rfl⟩
    · exfalso
      have hyK : y = -p / q := by
        field_simp
        linear_combination h
      apply hdn y _ hy2
      rw [hyK]
      exact div_mem (neg_mem hp) hq
  obtain ⟨hp0, hq0⟩ := hind (2 * (1 + x ^ 2) - (u ^ 2 + (1 + x ^ 2) * v ^ 2)) (2 * x - 2 * u * v)
    (sub_mem (mul_mem h2K hD) (add_mem (pow_mem hu 2) (mul_mem hD (pow_mem hv 2))))
    (sub_mem (mul_mem h2K hx) (mul_mem (mul_mem h2K hu) hv))
    (by linear_combination hc' + (v ^ 2 - 1) * hy2)
  have hB : u * v = x := by
    have : 2 * (u * v - x) = 0 := by linear_combination -hq0
    have := (mul_eq_zero.1 this).resolve_left h2
    linear_combination this
  have hp : u ^ 2 + (1 + x ^ 2) * v ^ 2 = 2 * (1 + x ^ 2) := by linear_combination -hp0
  apply hdn ((u ^ 2 - (1 + x ^ 2) * v ^ 2) / 2)
    (div_mem (sub_mem (pow_mem hu 2) (mul_mem hD (pow_mem hv 2))) h2K)
  field_simp
  linear_combination (u ^ 2 + (1 + x ^ 2) * v ^ 2 + 2 * (1 + x ^ 2)) * hp
    - 4 * (1 + x ^ 2) * (u * v + x) * hB

/-- Pythagoreanity transfers along ring isomorphisms. -/
theorem pyth_of_equiv {K L : Type*} [Field K] [Field L] (e : K ≃+* L) (h : IsPythagorean L) :
    IsPythagorean K := by
  intro a b
  obtain ⟨c, hc⟩ := h (e a) (e b)
  refine ⟨e.symm c, e.injective ?_⟩
  simp [hc]

end aux

section main

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

theorem key [FiniteDimensional F E] (h2 : (2 : E) ≠ 0) (hE : IsPythagorean E) :
    ∀ (n : ℕ) (K : IntermediateField F E), Module.finrank K E = n → IsPythagorean K := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro K hn
  by_contra hK
  simp only [IsPythagorean, not_forall, not_exists] at hK
  obtain ⟨a, b, hab⟩ := hK
  have ha : a ≠ 0 := by
    rintro rfl
    exact hab b (by simp)
  have haE : (a : E) ≠ 0 := by exact_mod_cast ha
  set x : K := b / a with hxdef
  have hxE : (x : E) = (b : E) / a := by simp [hxdef]
  have hdn : ∀ c ∈ K, c ^ 2 ≠ 1 + (x : E) ^ 2 := by
    intro c hc hceq
    apply hab (a * ⟨c, hc⟩)
    apply Subtype.ext
    push_cast
    rw [mul_pow, hceq, hxE]
    field_simp
  obtain ⟨y, hy⟩ := hE 1 x
  have hy2 : y ^ 2 = 1 + (x : E) ^ 2 := by simpa using hy.symm
  set K' := adjSq K x y hy2 hdn x.2 with hK'def
  have hle : K ≤ K' := fun u hu => ⟨u, hu, 0, zero_mem K, by simp⟩
  have hyK' : y ∈ K' := ⟨0, zero_mem K, 1, one_mem K, by simp⟩
  have hyK : y ∉ K := fun h => hdn y h hy2
  have hlt : K < K' := lt_of_le_of_ne hle (fun h => hyK (h ▸ hyK'))
  have hlt' : Module.finrank K' E < Module.finrank K E := IntermediateField.finrank_lt_of_gt hlt
  have hP := ih _ (hn ▸ hlt') K' rfl
  exact quad_false K K' hle x y x.2 hyK' hy2 hdn (fun z hz => hz) h2 hP

end main

/-- **Diller–Dress.** -/
theorem main : A.Statement := by
  intro F E _ _ _ _ hE
  by_cases h2 : (2 : E) = 0
  · have h2F : (2 : F) = 0 := by
      apply (algebraMap F E).injective
      rw [map_ofNat, map_zero]; exact h2
    exact fun a b => ⟨a + b, by linear_combination (-(a * b)) * h2F⟩
  · have := key (F := F) h2 hE _ ⊥ rfl
    exact pyth_of_equiv (IntermediateField.botEquiv F E).symm.toRingEquiv this

end TuriMath.DillerDressTheorem

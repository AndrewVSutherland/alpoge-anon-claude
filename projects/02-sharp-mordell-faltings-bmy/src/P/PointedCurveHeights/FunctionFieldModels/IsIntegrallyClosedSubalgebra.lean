import P.PointedCurveHeights.FunctionFieldModels.HahnSeriesCoeffSmulEq

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.Field

variable {k K : Type} [Field k] [Field K] [Algebra k K]

variable {j : K →ₐ[k] k⸨X⸩} {y : K}

theorem isIntegralIff_5 (hy : ValuationSubringAlgebraMapCondition j y) (h : (j y).order < 0) (f : K) :
    ValuationSubringAlgebraMapCondition j f ↔ IsIntegral (Algebra.adjoin k {y}) f := by
  rw [fMemP]
  exact ⟨fun hf P hP hyP => hf P hP ⟨y, hyP, h⟩, fun hf P hP hz => hf P hP (hy P hP hz)⟩

theorem isIntegralIffOrder (hp : ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) → (∀ y ∈ P, 0 ≤ (j y).order) →
    ∀ y, 0 ≤ (j y).order → y ∈ P) (h : (j y).order < 0) {f : K} (hf : ValuationSubringAlgebraMapCondition j f) (m : ℕ) :
    IsIntegral (Algebra.adjoin k {y⁻¹}) (f / y ^ m) ↔ m * (j y).order ≤ (j f).order := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  have key : 0 ≤ (j (f / y ^ m)).order ↔ m * (j y).order ≤ (j f).order := by
    rcases eq_or_ne f 0 with rfl | h0
    · simpa using mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg m) h.le
    · rw [div_eq_mul_inv, orderIdentity_4 j h0 (inv_ne_zero (pow_ne_zero m hy)), orderIdentity_5, orderIdentity_7]
      omega
  rw [fMemP, ← key]
  refine ⟨fun H => ?_, fun H P hP hyP => ?_⟩
  · obtain ⟨P, hP⟩ := orderIff j
    refine (hP _).1 (H P (fun a => (hP _).2 (algebraMapEqZero_4 j a).ge) ((hP _).2 ?_))
    rw [orderIdentity_5]
    omega
  · by_cases hz : ∃ z ∈ P, (j z).order < 0
    · rw [div_eq_mul_inv, ← inv_pow]
      exact mul_mem (hf P hP hz) (pow_mem hyP m)
    · exact hp P hP (fun z hzPImpl => not_lt.1 fun h => hz ⟨z, hzPImpl, h⟩) _ H

theorem orderNonpos {g : ℕ} (hg : AlgebraMapRangeCondition k K g) (hp : ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) →
    (∀ y ∈ P, 0 ≤ (j y).order) → ∀ y, 0 ≤ (j y).order → y ∈ P) {f : K} (hf : ValuationSubringAlgebraMapCondition j f) : (j f).order ≤ 0 := by
  by_contra h
  obtain ⟨a, rfl⟩ := fMemAlgebraMap hg (f := f) fun P hP => by
    by_cases hz : ∃ z ∈ P, (j z).order < 0
    · exact hf P hP hz
    · exact hp P hP (fun z hzPImpl => not_lt.1 fun h => hz ⟨z, hzPImpl, h⟩) _ (not_le.1 h).le
  exact h (algebraMapEqZero_4 j a).le

theorem isIntegrallyClosedSubalgebra (hr : ∀ z, z ∈ regularOff j ↔ ∃ f, ValuationSubringAlgebraMapCondition j f ∧ j f = z) (hy : ValuationSubringAlgebraMapCondition j y)
    (h : (j y).order < 0) (hc : IsIntegrallyClosed (integralClosure (Algebra.adjoin k {y}) K)) :
    IsIntegrallyClosed (regularOff j) := by
  let e : integralClosure (Algebra.adjoin k {y}) K →+* regularOff j :=
    ((j : K →+* k⸨X⸩).comp (integralClosure (Algebra.adjoin k {y}) K).val.toRingHom).codRestrict (regularOff j)
      fun f => (hr _).2 ⟨f, (isIntegralIff_5 hy h _).2 f.2, rfl⟩
  refine IsIntegrallyClosed.of_equiv (RingEquiv.ofBijective e ⟨fun a b hab => ?_, fun z => ?_⟩)
  · exact Subtype.ext (j.injective (congrArg Subtype.val hab))
  · obtain ⟨f, hf, hz⟩ := (hr _).1 z.2
    exact ⟨⟨f, (isIntegralIff_5 hy h _).1 hf⟩, Subtype.ext hz⟩

end Arithmetic.MilnorWood.Field

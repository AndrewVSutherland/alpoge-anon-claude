import P.CurvesOverFunctionFields.LieDerivativeTraces.ValueNonneg

noncomputable section

namespace Arithmetic.ModuliHeights.ArithmeticActionCondition

open FunctionFieldCurves LieDerivativeTraces Height FieldOfModuli IntermediateField Module
open scoped Classical NNReal

namespace SupSupDistribLeftZeroDefTheory

variable {L Ω K : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem logEqMax_6 {x y : ℝ≥0} (hx : 1 ≤ x) (hy : 1 ≤ y) : Real.log (x ⊔ y : ℝ≥0) = max (Real.log x) (Real.log y) := by
  have h : ∀ {x y : ℝ≥0}, 1 ≤ x → x ≤ y → Real.log x ≤ Real.log y := fun h1 h2 =>
    Real.log_le_log (by exact_mod_cast one_pos.trans_le h1) (by exact_mod_cast h2)
  rcases le_total x y with e | e
  · rw [sup_eq_right.2 e, max_eq_right (h hx e)]
  · rw [sup_eq_left.2 e, max_eq_left (h hy e)]

theorem logEqMax_7 (x : ℝ≥0) : Real.log (1 ⊔ x : ℝ≥0) = max 0 (-logLeNatAbs x) := by
  rw [logLeNatAbs, neg_neg]
  rcases le_total 1 x with e | e
  · rw [logEqMax_6 le_rfl e]; simp
  · rw [sup_eq_left.2 e, max_eq_left (Real.log_nonpos x.coe_nonneg (by exact_mod_cast e))]; simp

theorem sizeEqOne (v : K → ℝ≥0) (a : K) : size v {a} = 1 ⊔ v a := by simp [size]

theorem logGt_22 (hM : BothOffVData L t) (a : Ω) : SubmoduleColIdentityCondition fun b : FieldPointAbsoluteValueStrictData L t => Real.log (1 ⊔ b.1 a : ℝ≥0) := by
  simp only [logEqMax_7]
  by_cases h : a = 0
  · simpa [h, valueEqZero_57, Pi.zero_def] using oneNeZeroMap (L := L) (t := t)
  · exact hM.map₂ (fun x _ => max 0 (-x)) _ _ (by simp) (hM.product a h).1 (hM.product a h).1

theorem aevalIdentity_17 (hM : BothOffVData L t) (i : K → Ω) (A : Finset K) :
    (SubmoduleColIdentityCondition fun b : FieldPointAbsoluteValueStrictData L t => Real.log (size (fun a => b.1 (i a)) A)) ∧
      ∀ b : FieldPointAbsoluteValueStrictData L t, Real.log (size (fun a => b.1 (i a)) A) ≤ ∑ a ∈ A, Real.log (1 ⊔ b.1 (i a) : ℝ≥0) := by
  induction A using Finset.induction_on with
  | empty => simpa [size, Pi.zero_def] using oneNeZeroMap (L := L) (t := t)
  | insert a A ha ih =>
    have h1 : ∀ b : FieldPointAbsoluteValueStrictData L t, Real.log (size (fun a => b.1 (i a)) (insert a A)) =
        max (Real.log (1 ⊔ b.1 (i a) : ℝ≥0)) (Real.log (size (fun a => b.1 (i a)) A)) := fun b => by
      rw [← logEqMax_6 le_sup_left (show 1 ≤ size _ A from le_sup_left), size, size, Finset.sup_insert,
        sup_sup_distrib_left]
    simp only [h1]
    refine ⟨hM.map₂ max _ _ (by simp) (logGt_22 hM _) ih.1, fun b => ?_⟩
    have h2 : ∀ x : ℝ≥0, 0 ≤ Real.log (1 ⊔ x : ℝ≥0) := fun x => logEqMax_7 x ▸ le_max_left _ _
    rw [Finset.sum_insert ha]
    exact max_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => h2 _)) (le_add_of_nonneg_of_le (h2 _) (ih.2 b))

end SupSupDistribLeftZeroDefTheory

open SupSupDistribLeftZeroDefTheory in
theorem spanRangeMean_4 : NodeConditionSubCondition := by
  intro H L Ω K _ _ _ t ht i A
  have hM := H.spanRange_3.mean L Ω t ht
  obtain ⟨h1, h2⟩ := hM.vInProof.mprInProof hM.both A _ fun a _ => logGt_22 hM (i a)
  simp only [ModuliHeights.ht, sizeEqOne, id]
  rw [← h2]
  exact hM.vInProof.mono hM.both (aevalIdentity_17 hM i A).1 h1 fun b => by simpa only [Finset.sum_apply] using (aevalIdentity_17 hM i A).2 b

end Arithmetic.ModuliHeights.ArithmeticActionCondition

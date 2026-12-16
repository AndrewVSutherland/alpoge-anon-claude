import P.CurvesOverFunctionFields.CurveUltraproducts.Frames

namespace Arithmetic.Parshin.UnivFilterCondition.IsMaximalIffDegreeAddEqLeftOfTheory

open Filter Polynomial

variable {I : Type} (U : Ultrafilter I) (B : I → Type) [∀ i, Field (B i)]

def idealMvPolynomial_15 : Ideal (∀ i, B i) where
  carrier := {a | ∀ᶠ i in (U : Filter I), a i = 0}
  add_mem' {a b} ha hb := by filter_upwards [ha, hb] with i h1 h2; simp [h1, h2]
  zero_mem' := .of_forall fun _ => rfl
  smul_mem' c a ha := by filter_upwards [ha] with i h; simp [h]

theorem filterIff_18 (a : ∀ i, B i) : a ∈ idealMvPolynomial_15 U B ↔ ∀ᶠ i in (U : Filter I), a i = 0 :=
  Iff.rfl

theorem isMaximalInProof_7 : (idealMvPolynomial_15 U B).IsMaximal := by
  refine Ideal.isMaximal_iff.mpr ⟨fun h => ?_, fun J x hIJ hx hxJ => ?_⟩
  · obtain ⟨i, hi⟩ := ((filterIff_18 U B 1).mp h).exists
    exact one_ne_zero hi
  · have hNeInProof : ∀ᶠ i in (U : Filter I), x i ≠ 0 := Ultrafilter.eventually_not.mpr hx
    have hsub : 1 - x * (fun i => (x i)⁻¹) ∈ idealMvPolynomial_15 U B := by
      filter_upwards [hNeInProof] with i hi
      simp [hi]
    simpa using J.add_mem (hIJ hsub) (J.mul_mem_right (fun i => (x i)⁻¹) hxJ)

instance : (idealMvPolynomial_15 U B).IsMaximal := isMaximalInProof_7 U B

end Arithmetic.Parshin.UnivFilterCondition.IsMaximalIffDegreeAddEqLeftOfTheory

namespace Arithmetic.Parshin.UnivFilterCondition

open Filter Polynomial IsMaximalIffDegreeAddEqLeftOfTheory

theorem mvPolynomialInProof_283 : PlaceConditionCondition := by
  intro I U B _
  let _ : Field ((∀ i, B i) ⧸ idealMvPolynomial_15 U B) := Ideal.Quotient.field _
  refine ⟨_ ⧸ idealMvPolynomial_15 U B, inferInstance, Ideal.Quotient.mk _, Ideal.Quotient.mk_surjective,
    fun a => Ideal.Quotient.eq_zero_iff_mem, fun h => ?_, fun h => ?_⟩
  · refine IsAlgClosed.of_exists_root _ fun p hp hirr => ?_
    have hn : 0 < p.natDegree := Irreducible.natDegree_pos hirr
    choose c hc using fun j : Fin p.natDegree => Ideal.Quotient.mk_surjective (I := idealMvPolynomial_15 U B) (p.coeff j)
    have oneLeExpExp : ∀ i, ∃ r : B i,
        eval r (X ^ p.natDegree + ∑ j : Fin p.natDegree, C (c j i) * X ^ (j : ℕ)) = 0 := fun i =>
      IsAlgClosed.exists_root _ (by
        rw [degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_fin_lt _), degree_X_pow]
        exact_mod_cast hn.ne')
    choose r hr using oneLeExpExp
    have key : r ^ p.natDegree + ∑ j : Fin p.natDegree, c j * r ^ (j : ℕ) = 0 := by
      funext i
      have := hr i
      simp only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C] at this
      simpa [Finset.sum_apply] using this
    refine ⟨Ideal.Quotient.mk _ r, ?_⟩
    have logHeightLeFinrank : eval (Ideal.Quotient.mk _ r) p =
        Ideal.Quotient.mk (idealMvPolynomial_15 U B) (r ^ p.natDegree + ∑ j : Fin p.natDegree, c j * r ^ (j : ℕ)) := by
      conv_lhs => rw [hp.as_sum]
      rw [Finset.sum_range]
      simp [eval_finsetSum, map_sum, hc]
    rw [logHeightLeFinrank, key, map_zero]
  · refine charZero_of_inj_zero fun n hn => ?_
    rw [← map_natCast (Ideal.Quotient.mk (idealMvPolynomial_15 U B)), Ideal.Quotient.eq_zero_iff_mem, filterIff_18] at hn
    obtain ⟨i, hi⟩ := hn.exists
    simpa using hi

end Arithmetic.Parshin.UnivFilterCondition

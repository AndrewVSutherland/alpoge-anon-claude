module
public import P.EffectiveHeightBounds.FormHeights.AlgebraMap3

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

theorem algebraMapInProof_57 {A : ℕ → ℕ → ℕ → ℕ} {algebraMapInProof : ℕ → ℕ} (hCardLeR : NumberFieldFinrankCondition_163 A) (finrankLog_3 : NumberFieldFinrankCondition_65 algebraMapInProof)
    (hpreimageSub : NumberFieldPolynomialCondition_18) (hAnalyticAtLeMax : NumberFieldFormHeightCondition_5) (hAb : LogCondition_30) (hB : NumberFieldFormHeightCondition) :
    ComputableCondition_10 (algebraMapInProof_16 A algebraMapInProof) := by
  intro n e d K _ _ hd α P hnd hdegImpl k hsum hsome
  obtain ⟨hα0, oneLeExpExp⟩ := hnd
  have hc : (fun l => (P l).eval (k : K)) ≠ 0 := by
    obtain ⟨i, hi⟩ := hsome; intro h; exact hi (congrFun h i)
  obtain ⟨i, j, hij, _, _, hkeyImpl⟩ := hCardLeR K d hd n (fun l => (P l).eval (k : K)) α k hα0 hc hsum
  have hq0Impl : α i / α j ≠ 0 := div_ne_zero (hα0 i) (hα0 j)
  have hlowImpl := finrankLog_3 K d hd (α i / α j) hq0Impl (oneLeExpExp i j hij)
  have hk0Impl : (0 : ℝ) ≤ |(k : ℝ)| := abs_nonneg _
  have existsDenCast : |(k : ℝ)| ≤ (algebraMapInProof d : ℝ) * (|(k : ℝ)| * formHeight ![α i / α j]) := by
    have := mul_le_mul_of_nonneg_left hlowImpl hk0Impl
    linarith
  obtain ⟨hA0Impl, hAD⟩ := hB.1 K n α
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by simp only [formHeightLog] at hAD; linarith
  have hP0 : ∀ l, 0 ≤ formHeight (fun j : Fin (e + 1) => (P l).coeff j) := fun l => (hB.1 K _ _).1
  set SubmoduleParSubalgebraMatrixBindData : ℝ := Real.log (|(k : ℝ)| + 1) with hPowBound_81
  have hCoeffEqNormPosIff : 0 ≤ SubmoduleParSubalgebraMatrixBindData := Real.log_nonneg (by linarith)
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hLogIdentity_38 : Real.log ((e : ℝ) + 1) ≤ e := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (e : ℝ) + 1 by positivity); linarith
  have htermImpl : ∀ l, formHeight ![(P l).eval (k : K)] + formHeight ![α l] ≤
      formHeight (fun j : Fin (e + 1) => (P l).coeff j) + formHeight α + e * SubmoduleParSubalgebraMatrixBindData + e := by
    intro l
    have h1 := hpreimageSub K e (P l) (hdegImpl l) k
    have h2 := hAnalyticAtLeMax K n α l
    linarith
  have hSumLeN : ∑ l, (formHeight ![(P l).eval (k : K)] + formHeight ![α l]) ≤
      formHeightCoeff e α P + n * formHeight α + n * e * SubmoduleParSubalgebraMatrixBindData + n * e := by
    calc ∑ l, (formHeight ![(P l).eval (k : K)] + formHeight ![α l])
        ≤ ∑ l : Fin n, (formHeight (fun j : Fin (e + 1) => (P l).coeff j) + formHeight α + e * SubmoduleParSubalgebraMatrixBindData + e) :=
          Finset.sum_le_sum fun l _ => htermImpl l
      _ = (∑ l : Fin n, formHeight (fun j : Fin (e + 1) => (P l).coeff j)) + n * (formHeight α + e * SubmoduleParSubalgebraMatrixBindData + e) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ formHeightCoeff e α P + n * formHeight α + n * e * SubmoduleParSubalgebraMatrixBindData + n * e := by simp only [formHeightCoeff]; nlinarith
  set X : ℝ := 1 + formHeightCoeff e α P + Real.log |(discr K : ℝ)| with hX
  have hByIdentity_159 : 0 ≤ formHeightCoeff e α P := by
    simp only [formHeightCoeff]; exact add_nonneg hA0Impl (Finset.sum_nonneg fun l _ => hP0 l)
  have hX1 : 1 ≤ X := by linarith
  set c2 : ℝ := 2 * ((n : ℝ) ^ 2 + 2) with hc2Impl
  have hC2Nonneg : 0 ≤ c2 := by positivity
  set am : ℝ := (rangeSup A n d : ℝ) with ham
  have hCastNonnegIdentity_45 : 0 ≤ am := Nat.cast_nonneg _
  set C1 : ℝ := c2 * (n + 1 + n * e) + am with hcomapImpl
  set C2Impl : ℝ := c2 * n * e with submoduleMatrix_8
  have hValueNonneg_96 : 0 ≤ C2Impl := by positivity
  have hFormHeightEqBy_3 : formHeight α ≤ formHeightCoeff e α P := by
    simp only [formHeightCoeff]; have := Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => hP0 l; linarith
  have hbound : |(k : ℝ)| * formHeight ![α i / α j] ≤ C1 * X + C2Impl * SubmoduleParSubalgebraMatrixBindData := by
    refine hkeyImpl.trans ?_
    have h1 : c2 * ∑ l, (formHeight ![(P l).eval (k : K)] + formHeight ![α l]) ≤
        c2 * (formHeightCoeff e α P + n * formHeight α + n * e * SubmoduleParSubalgebraMatrixBindData + n * e) := mul_le_mul_of_nonneg_left hSumLeN hC2Nonneg
    have h2 : (n : ℝ) * formHeight α ≤ n * X := mul_le_mul_of_nonneg_left (by linarith) hn0Impl
    have h3 : (n : ℝ) * e ≤ n * e * X := le_mul_of_one_le_right (by positivity) hX1
    have h4 : formHeightCoeff e α P + n * formHeight α + n * e ≤ (1 + n + n * e) * X := by linarith
    have h5 : c2 * (formHeightCoeff e α P + n * formHeight α + n * e) ≤ c2 * ((1 + n + n * e) * X) :=
      mul_le_mul_of_nonneg_left h4 hC2Nonneg
    have h6Impl : am * (1 + Real.log |(discr K : ℝ)|) ≤ am * X := mul_le_mul_of_nonneg_left (by linarith) hCastNonnegIdentity_45
    have e1 : c2 * (formHeightCoeff e α P + n * formHeight α + n * e * SubmoduleParSubalgebraMatrixBindData + n * e) =
        c2 * (formHeightCoeff e α P + n * formHeight α + n * e) + c2 * n * e * SubmoduleParSubalgebraMatrixBindData := by ring
    have e2 : C1 * X + C2Impl * SubmoduleParSubalgebraMatrixBindData = c2 * ((1 + n + n * e) * X) + am * X + c2 * n * e * SubmoduleParSubalgebraMatrixBindData := by
      rw [hcomapImpl, submoduleMatrix_8]; ring
    rw [e2]
    linarith
  have hcl0 : (0 : ℝ) ≤ algebraMapInProof d := Nat.cast_nonneg _
  have hfin : |(k : ℝ)| ≤ (algebraMapInProof d : ℝ) * C1 * X + ((algebraMapInProof d : ℝ) * C2Impl) * SubmoduleParSubalgebraMatrixBindData := by
    have := mul_le_mul_of_nonneg_left hbound hcl0
    have e3Impl : (algebraMapInProof d : ℝ) * (C1 * X + C2Impl * SubmoduleParSubalgebraMatrixBindData) = (algebraMapInProof d : ℝ) * C1 * X + ((algebraMapInProof d : ℝ) * C2Impl) * SubmoduleParSubalgebraMatrixBindData := by ring
    linarith
  have habs := hAb |(k : ℝ)| ((algebraMapInProof d : ℝ) * C1 * X) ((algebraMapInProof d : ℝ) * C2Impl) hk0Impl (by positivity) hfin
  have hcast : (algebraMapInProof_16 A algebraMapInProof n e d : ℝ) = 2 * (algebraMapInProof d : ℝ) * C1 + ((algebraMapInProof d : ℝ) * C2Impl) ^ 2 := by
    simp only [algebraMapInProof_16, hcomapImpl, submoduleMatrix_8, hc2Impl, ham]; push_cast; ring
  rw [hcast]
  have hsq : ((algebraMapInProof d : ℝ) * C2Impl) ^ 2 ≤ ((algebraMapInProof d : ℝ) * C2Impl) ^ 2 * X := le_mul_of_one_le_right (by positivity) hX1
  have e4 : (2 * (algebraMapInProof d : ℝ) * C1 + ((algebraMapInProof d : ℝ) * C2Impl) ^ 2) * X =
      2 * ((algebraMapInProof d : ℝ) * C1 * X) + ((algebraMapInProof d : ℝ) * C2Impl) ^ 2 * X := by ring
  rw [e4]
  linarith

end Arithmetic.Roth.Subspace

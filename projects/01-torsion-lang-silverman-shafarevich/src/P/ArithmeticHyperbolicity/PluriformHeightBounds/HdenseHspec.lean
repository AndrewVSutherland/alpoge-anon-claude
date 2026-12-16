import P.ArithmeticHyperbolicity.SpecializationHeights.ArithmeticCondition
import P.ArithmeticHyperbolicity.PluriformHeightBounds.CountSize
import P.ArithmeticHyperbolicity.PluriformHeightBounds.MvPolynomial

noncomputable section

open MvPolynomial Arithmetic.V Arithmetic.V.SchemeSetting

namespace Arithmetic.BombieriLang.FgOfFgToSubalgebraTopToSubalgebraTheory

open RelevantSuccPredEqOfPosTheory FinsumCondEqSumOfCondIffFiniteSetTheory

theorem intermediateFieldInProof_41 (k F : Type) [Field k] [Field F] [Algebra k F]
    [FiniteDimensional k F] : (⊤ : IntermediateField k F).FG :=
  IntermediateField.fg_of_fg_toSubalgebra _ (by
    rw [IntermediateField.top_toSubalgebra]
    exact Algebra.FiniteType.out)

theorem aevalEqZero_101 (hFI : CharZeroModelCondition_3) {k K : Type} [Field k] [CharZero k] [Field K]
    [Algebra k K] (hk : (⊤ : IntermediateField ℚ k).FG) (Y : Model k K) {p m : ℕ} (τ : Fin p → K)
    (f : Fin (p + 1) → K) (hf : (countSize_4 Y).IndependentRatiosValuationSubring m τ f) (F : Type) [Field F]
    [Algebra k F] [FiniteDimensional k F] :
    ∃ (H : MvPolynomial (Fin (Y.M + 1)) k) (d : ℕ), H.IsHomogeneous d ∧ aeval Y.x H ≠ 0 ∧
      ∀ y : Fin (Y.M + 1) → F, AdditiveToMulCondition Y y → aeval y H = 0 := by
  obtain ⟨hp, ⟨hValueNeZero_18, g, hg, hLe_66⟩, -⟩ := id hf
  let i₀ : Fin p := ⟨0, hp⟩
  let j : Fin (p + 1) := i₀.succ
  have rEqZero : f 0 ≠ 0 := by
    rintro h
    apply hValueNeZero_18
    simp [existsSubalgebraAlgebraicIndependent, h]
  have hT : (PiTensorProduct.tprod K fun _ => wedgeD k p τ : PluriForm k K p m) ≠ 0 := by
    rintro h
    apply hValueNeZero_18
    simp [existsSubalgebraAlgebraicIndependent, h]
  have hFEqMvPolynomial : f j = g i₀ * f 0 := by
    have h := hLe_66 i₀
    simp only [existsSubalgebraAlgebraicIndependent, smul_smul] at h
    exact smul_left_injective K hT h
  obtain ⟨e, q, c, hc, hq⟩ := mvPolynomialNeAeval_3 Y f
  obtain ⟨G, valuationLtOne, hG, hEvalNeZero, hfin⟩ := hFI k K Y (countSize_4 Y) p m e τ f q c hk hf hc hq
  have hS := hfin F ∅ (intermediateFieldInProof_41 k F)
  let T := (hS.image fun v => v i₀).toFinset
  refine ⟨G * q 0 * ∏ a ∈ T, mvPolynomialInProof_626 (minpoly k a) (q j) (q 0),
    valuationLtOne + e + ∑ a ∈ T, e * (minpoly k a).natDegree, ?_, ?_, ?_⟩
  · exact (hG.mul (hq 0).1).mul (IsHomogeneous.prod _ _ _ fun a _ => mvPolynomialIsHomogeneous_30 _ (hq j).1 (hq 0).1)
  · have h0 : aeval Y.x (q 0) ≠ 0 := by
      rw [(hq 0).2]
      exact mul_ne_zero hc rEqZero
    simp only [map_mul, map_prod]
    refine mul_ne_zero (mul_ne_zero hEvalNeZero h0) (Finset.prod_ne_zero_iff.mpr fun a _ => ?_)
    rw [aevalIdentity_380 Y.x _ _ _ h0]
    refine mul_ne_zero (pow_ne_zero _ h0) fun h => ?_
    have ha : IsIntegral k a := Algebra.IsIntegral.isIntegral a
    have infinitePlaceInProof_41 : aeval Y.x (q j) / aeval Y.x (q 0) = g i₀ := by
      rw [(hq j).2, (hq 0).2, hFEqMvPolynomial]
      field_simp
    rw [infinitePlaceInProof_41] at h
    exact hg.transcendental i₀ ⟨minpoly k a, minpoly.ne_zero ha, h⟩
  · intro y hy
    by_contra hNeInProof
    simp only [map_mul, map_prod] at hNeInProof
    have polynomialEval_19 : aeval y G ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hNeInProof)
    have h0 : aeval y (q 0) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hNeInProof)
    have hprodImpl := right_ne_zero_of_mul hNeInProof
    let v : Fin p → F := fun i => aeval y (q i.succ) / aeval y (q 0)
    have hvImpl : ∃ y, AdditiveToMulCondition Y y ∧ aeval y G ≠ 0 ∧ (countSize_4 Y).ValuationSubringValuationCondition_4 ∅ y ∧
        ∀ i, v i * aeval y (q 0) = aeval y (q i.succ) :=
      ⟨y, hy, polynomialEval_19, fun _ _ l => l.elim0, fun i => div_mul_cancel₀ _ h0⟩
    have ha : v i₀ ∈ T := (Set.Finite.mem_toFinset _).mpr ⟨v, hvImpl, rfl⟩
    apply Finset.prod_ne_zero_iff.mp hprodImpl (v i₀) ha
    rw [aevalIdentity_380 y _ _ _ h0, minpoly.aeval, mul_zero]

end Arithmetic.BombieriLang.FgOfFgToSubalgebraTopToSubalgebraTheory

namespace Arithmetic.BombieriLang

open RelevantSuccPredEqOfPosTheory FgOfFgToSubalgebraTopToSubalgebraTheory in
theorem hdenseHspec : ArithmeticCondition_419 := by
  intro hFI k _ _ V F _ _ _ hk hdenseImpl hspec
  apply hdenseImpl
  obtain ⟨p, m, τ, f, hp, hind, hreg⟩ := hspec
  obtain ⟨Y, ι, hx, hι, hsurj⟩ := flatLeCard V
  have hc : V.coordImpl (ι 0) ≠ 0 := (coordIffIdeal V _).not.2 (hι 0)
  have hSLeUniv : (countSize_4 Y).IndependentRatiosValuationSubring m τ f :=
    ⟨hp, hind, fun i O hO => countSize_3 Y O (hreg i O hO)⟩
  obtain ⟨H, d, hH, hAevalIdentity_5, polynomialEval_20⟩ := aevalEqZero_101 hFI hk Y τ f hSLeUniv F
  refine ⟨rename ι H, d, hH.rename_isHomogeneous,
    fun hmem => hAevalIdentity_5 ((aevalIffRename V Y ι hx hc hH).2 hmem), fun y hy => ?_⟩
  have hptImpl : AdditiveToMulCondition Y (y ∘ ι) := by
    refine ⟨fun h0 => ?_, fun P e hP hPx => ?_⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy.1
      have singleInProof_50 : X i ∉ V.ideal := fun singleInProof_50 => hi (by simpa using hy.2 _ singleInProof_50)
      obtain ⟨j, rfl⟩ := hsurj i singleInProof_50
      exact hi (congrFun h0 j)
    · rw [← aeval_rename]
      exact hy.2 _ ((aevalIffRename V Y ι hx hc hP).1 hPx)
  rw [aeval_rename]
  exact polynomialEval_20 (y ∘ ι) hptImpl

end Arithmetic.BombieriLang

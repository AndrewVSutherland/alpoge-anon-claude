import P.FaltingsHeightBounds.SemiabelianReduction.DualCondition

noncomputable section

namespace Arithmetic.AbelianHeights.Semiabelian

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField IsDedekindDomain MeasureTheory Module
open WeierstrassCurve KaehlerDifferential
open scoped ENNReal NNReal

namespace eRealUnfold

variable {K F : Type} [Field K] [Field F] [Algebra K F] {g : ℕ}

theorem injectiveTensorProduct_2 :
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom K F F)
      (IsScalarTower.toAlgHom K K F)) := by
  have h : Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom K F F)
      (IsScalarTower.toAlgHom K K F) = (Algebra.TensorProduct.rid K K F).toAlgHom := by
    ext a
    simp
  rw [h]
  exact (Algebra.TensorProduct.rid K K F).injective

theorem eRealNonpos [NumberField K] (m : TopFormModel K F g)
    (differentiableOnEqExp : ∀ O : ValuationSubring F, InLogLattice O 1 (m.algebraMapCoeff K F))
    (w : HeightOneSpectrum (𝓞 K)) : m.eReal_2 w ≤ 0 := by
  unfold TopFormModel.eReal_2
  refine iInf_le_of_le K ?_
  refine iInf_le_of_le inferInstance ?_
  refine iInf_le_of_le inferInstance ?_
  refine iInf_le_of_le (Algebra.id K) ?_
  refine iInf_le_of_le F ?_
  refine iInf_le_of_le inferInstance ?_
  refine iInf_le_of_le inferInstance ?_
  refine iInf_le_of_le inferInstance ?_
  refine iInf_le_of_le (Algebra.id F) ?_
  refine iInf_le_of_le inferInstance ?_
  refine iInf_le_of_le inferInstance ?_
  refine iInf_le_of_le w ?_
  refine iInf_le_of_le injectiveTensorProduct_2 ?_
  refine iInf_le_of_le ?_ ?_
  · simp
  refine iInf_le_of_le (fun c => by simp) ?_
  refine iSup_le fun O => iSup_le fun _ => iSup_le fun _ => ?_
  refine sInf_le_of_le (b := ((0 : ℝ) : EReal)) ⟨0, ⟨1, one_ne_zero, ?_, ?_⟩, rfl⟩ le_rfl
  · simpa using differentiableOnEqExp O
  · simp [normalizedLogAbs, placeOrder]

end eRealUnfold

theorem eRealUnfold : NumberFieldTopFormModelCondition_22 := by
  intro K F _ _ _ _ g m V hV hExpBound_8 differentiableOnEqExp
  have hfin : m.eReal_4 ≤ 0 := by
    unfold TopFormModel.eReal_4
    have h0 : ∑' w : HeightOneSpectrum (𝓞 K), (m.eReal_2 w).toENNReal = 0 :=
      ENNReal.tsum_eq_zero.mpr fun w =>
        EReal.toENNReal_of_nonpos (eRealUnfold.eRealNonpos m differentiableOnEqExp w)
    rw [h0]
    simp
    exact EReal.coe_ennreal_nonneg _
  have htermImpl : ∀ s : K →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.eNNReal s) ≤
      ((Real.log V / 2 : ℝ) : EReal) := by
    intro s
    have h1 : ENNReal.log (m.eNNReal s) ≤ (Real.log V : EReal) := by
      rw [← ENNReal.log_ofReal_of_pos hV]
      exact ENNReal.log_le_log (hExpBound_8 s)
    calc ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.eNNReal s)
        ≤ ((1 / 2 : ℝ) : EReal) * (Real.log V : EReal) :=
          mul_le_mul_of_nonneg_left h1 (by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2))
      _ = ((Real.log V / 2 : ℝ) : EReal) := by
          rw [← EReal.coe_mul]
          congr 1
          ring
  have hERealBound : ∑ s : K →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.eNNReal s) ≤
      ((finrank ℚ K * (Real.log V / 2) : ℝ) : EReal) := by
    calc ∑ s : K →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.eNNReal s)
        ≤ ∑ _s : K →+* ℂ, ((Real.log V / 2 : ℝ) : EReal) :=
          Finset.sum_le_sum fun s _ => htermImpl s
      _ = ((finrank ℚ K * (Real.log V / 2) : ℝ) : EReal) := by
          rw [Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card, ← EReal.coe_nsmul,
            _root_.nsmul_eq_mul]
  unfold TopFormModel.eReal
  rw [EReal.le_neg, ← EReal.coe_neg]
  calc m.eReal_4 + ∑ s : K →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.eNNReal s)
      ≤ 0 + ((finrank ℚ K * (Real.log V / 2) : ℝ) : EReal) := add_le_add hfin hERealBound
    _ = ((-(finrank ℚ K * (-Real.log V / 2)) : ℝ) : EReal) := by
        rw [zero_add]
        congr 1
        ring

end Arithmetic.AbelianHeights.Semiabelian

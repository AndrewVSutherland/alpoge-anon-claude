import P.ArithmeticMiyaokaYau.BranchFrames.FrameConst

noncomputable section

namespace Arithmetic.Parshin.DataImpl

open Module FunctionFieldCurves IntermediateField SpecialisationHeights UnivFilterCondition Filter DynamicalSetting Val
open scoped Classical NNReal

theorem hcardHunit : LiftRegularCondition := by
  intro cl or k K _ _ _ _ X s b hb w φ hφ
  obtain ⟨-, -, -, -, ho⟩ := or k K X s b hb
  rw [formsIffCoeff cl] at hφ
  refine ⟨fun w' ψ hψ => ?_, fun ψ hψ => ?_, fun y hy => ?_, fun y hy hc => ?_⟩
  · rw [formsIffCoeff cl] at hψ ⊢
    intro y
    convert y.algebraMapInProof_3 cl.unfoldVAdd (hφ y) (hψ y) using 1
    push_cast
    ring
  · rw [formsIffCoeff cl] at hψ ⊢
    intro y
    obtain ⟨h1, h2⟩ := X.valuationIdentityDistinct cl.ratFunc cl.frameCondition cl.derivationCondition cl.ratFunc_9 y (y.evalIdentity_6 cl.ratFunc_3)
    generalize X.D y.aevalIff_4 = θ at h1 h2
    have h3 : y.oneLeFinrank (X.K y) θ⁻¹ := .inr (by rw [y.orderIdentity cl.unfoldVAdd h1, h2])
    have h4 : y.oneLeFinrank (-X.K y) θ := .inr (by rw [h2, neg_neg])
    have h5 (a) (h : y.oneLeFinrank (-(w * X.K y)) a) : ∃ f, y.oneLeFinrank 0 f ∧ a = f * θ ^ w :=
      ⟨a * θ⁻¹ ^ w, by simpa using y.algebraMapInProof_3 cl.unfoldVAdd h (algebraMapSucc cl h3 w), by simp [h1]⟩
    obtain ⟨f, hf, rfl⟩ := h5 φ (hφ y)
    obtain ⟨f', hf', rfl⟩ := h5 ψ (hψ y)
    have e : f * θ ^ w * X.D (f' * θ ^ w) - f' * θ ^ w * X.D (f * θ ^ w) = θ ^ (2 * w) * (f * X.D f' - f' * X.D f) := by
      simp only [X.D.leibniz, smul_eq_mul]
      ring
    rw [e]
    convert y.algebraMapInProof_3 cl.unfoldVAdd (algebraMapSucc cl h4 (2 * w)) (y.subEqAddNeg cl.unfoldVAdd cl.addValuationWithTop
      (y.algebraMapInProof_3 cl.unfoldVAdd hf (valuationIdentityExistsLe cl X hf')) (y.algebraMapInProof_3 cl.unfoldVAdd hf' (valuationIdentityExistsLe cl X hf))) using 1
    push_cast
    ring
  · obtain ⟨-, -, h1, h2, -⟩ := (ho y).2 _ (cl.ratFunc_2 k K y _ hy)
    have h3 : y.oneLeFinrank (X.K y) (endInProof_2 X b) := by
      by_cases hc : y.val X.x ∈ Set.range b
      · obtain ⟨i, hi⟩ := hc
        rw [endInProof_2, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← add_zero (X.K y)]
        exact y.algebraMapInProof_3 cl.unfoldVAdd (.inr (by rw [h1, hi]; omega))
          (SrcCompatAevalIffTgtData.inlMemInr cl _ fun j _ => SrcCompatAevalIffTgtData.intermediateFieldGt cl ⟨hy, rfl⟩ (.const cl (b j))).1
      · rw [h2 hc]
        exact (SrcCompatAevalIffTgtData.endInProof_2 cl ⟨hy, rfl⟩ b).1
    simpa using y.algebraMapInProof_3 cl.unfoldVAdd (hφ y) (algebraMapSucc cl h3 w)
  · have h1 := ((ho y).2 _ (cl.ratFunc_2 k K y _ hy)).2.2.2.1 hc
    have h2 : y.oneLeFinrank 0 φ := by simpa [h1] using hφ y
    exact ⟨h2, by simpa [h1] using valuationIdentityExistsLe cl X h2⟩

end Arithmetic.Parshin.DataImpl

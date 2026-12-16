import P.BombieriLangHeights.DivisorialModels.SumsCurvesPairPresentData
import P.BombieriLangHeights.DivisorialModels.LogNonneg

noncomputable section

namespace Arithmetic.MilnorWood.Cone
open AbcStatement MvPolynomial NumberField Arithmetic.V Arithmetic.V.EffectiveForm TupleHeightInequality Arithmetic.ExplicitHeights.LiftLangCondition

variable {n r : ℕ}

abbrev submoduleInProof_4.abcStatementPair (X : submoduleInProof_4 n) (x : Fin (r + 1) → X.K) (h₀ : x 0 = 1) (hx : ∀ b, x b ≠ 0) (top : gen x = ⊤) : Pair where
  K := X.K
  M := r
  x := x
  x_zero := h₀
  x_ne := hx
  hIntermediateFieldEqTop := top
  n := n
  aevalEqPolynomial := X.D
  r := 1
  g _ := 1
  deg _ := 0
  homogeneous _ := isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

section
variable {X : submoduleInProof_4 n} {x : Fin (r + 1) → X.K} (h₀ : x 0 = 1) (hx : ∀ b, x b ≠ 0) (top : gen x = ⊤) {T : Fin n → Fin (r + 1)}

theorem submoduleInProof_4.topInProof_27 (hT : x ∘ T = X.τ) {s : ℕ} (h : X.FamImpl s x) :
    AlgebraicIndependentAlgOfSize s (X.abcStatementPair x h₀ hx top) T ∧ HeightBounds.ArithmeticEffectiveFormCondition (X.abcStatementPair x h₀ hx top) T := by
  refine ⟨⟨h.1, hT ▸ X.basis.1, fun b => hT ▸ h.2 b, fun _ => ⟨by simp, ?_⟩⟩, fun i j => ?_⟩
  · simpa [MvPolynomial.support_one] using Nat.one_le_two_pow
  · simpa [← hT, @eq_comm _ i j] using X.dual j i

theorem submoduleInProof_4.topEqENNReal (u : Fin n → X.K) : (X.abcStatementPair x h₀ hx top).matrixDet u = eNNReal_2 X.D u :=
  (Matrix.det_transpose _).symm
end

theorem addBound_129 {G : ℕ → ℕ} (hG : ValuationCondition G) (s : ℕ) : 2 * s + 2 ≤ G^[2] s := by
  have h₁ : s + 2 ≤ G^[1] s := hG.addBound_4 s
  have h₂ : s + 2 + (s + 2) ≤ G^[2] s := hG.add_memInProof h₁ h₁
  omega

theorem CharZeroIntermediateFieldCondition_15.existsIsIntegralFunctionField (present : CharZeroIntermediateFieldCondition_15) (X : submoduleInProof_4 n) {s : ℕ} (hs : IndexMatrixCondition s X.τ) :
    ∃ (r : ℕ) (x : Fin (r + 1) → X.K) (T : Fin n → Fin (r + 1)), x 0 = 1 ∧ (∀ b, x b ≠ 0) ∧ gen x = ⊤ ∧ x ∘ T = X.τ ∧
      X.FamImpl (2 * s + 2) x := by
  obtain ⟨d, y, T, inj, zero, one, top, hT, hy⟩ := (present n X).2 s hs
  have ne : ∀ i, T i ≠ 0 := fun i h => X.basis.1.ne_zero i (by rw [← hT]; simp [h, zero])
  refine ⟨d, y ∘ Fin.succ, fun i => (T i).pred (ne i), one, fun b h => Fin.succ_ne_zero b (inj (h.trans zero.symm)),
    top_unique (top.ge.trans (IntermediateField.adjoin_le_iff.2 ?_)), ?_, (Nat.le_succ _).trans hy.1, fun b => hy.2 _⟩
  · rintro _ ⟨a, rfl⟩
    refine Fin.cases ?_ (fun b => IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩) a
    rw [zero]
    exact zero_mem _
  · ext i
    simp [← hT]

section
variable {K E ι : Type} [Field K] [Field E] [NumberField E] (w : Place E)

theorem lamIdentity_9 : CompleteVarieties.Place.norm w = w.norm := funext fun _ => by cases w <;> rfl

theorem arithmeticEqLog_2 : CompleteVarieties.Place.logNorm w = w.normFinrank := by cases w <;> rfl

theorem distIdentity_53 (N : ℕ+) : CompleteVarieties.Place.bound w N = w.bound N := by
  rw [CompleteVarieties.Place.bound, Place.bound, lamIdentity_9]

theorem placeLamIdentityEq (u : ι → E) : CompleteVarieties.normNormFinrank w u = w.normNormFinrank u := by
  rw [CompleteVarieties.normNormFinrank, Place.normNormFinrank, lamIdentity_9, arithmeticEqLog_2]

omit [NumberField E] in
theorem aevalEqC (z : FieldPointAbsoluteValueStrictData K E) : (⟨z.A, z.φ⟩ : PointImpl K E).val = z.val := rfl

theorem arithmeticConeEq : CompleteVarieties.factorial = factorial := rfl
end

theorem lamIdentityDistIdentity (h : CompleteVarieties.NumberFieldPlaceCondition) : NumberFieldPlaceCondition := fun F _ _ => by
  simpa only [lamIdentity_9, arithmeticEqLog_2, distIdentity_53] using h F

end Arithmetic.MilnorWood.Cone

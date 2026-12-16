import P.FixedDegreeWittMethod.InfinitePlaceShapes.NumberFieldFactorialCondition
import P.FixedDegreeWittMethod.InfinitePlaceShapes.Matrix

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Arithmetic.RelativeForm Arithmetic.RelativeForm.NumberFieldMatrixCondition_4 NumberFieldInfinitePlaceCondition_6
open Arithmetic.One (lead AbsoluteValueMatrixCondition)

namespace FinitePlaceCardBoundCondition
variable {F : Type} [Field F] [NumberField F] {s r : ℕ}

theorem oneBound_234 {w : FinitePlace F} {κ : DepTauCardDepData (Fin s ⊕ Fin r)} {u : F} (hu : u ≠ 0)
    (huw : w u ≤ 1) (hValueNeZero_21 : κ.kind = 1 → κ.e κ.i₀ ≠ 0) (hwe : κ.kind = 1 → w (κ.e κ.i₀) = 1)
    (i l : Fin s ⊕ Fin r) : w (matrixInProof_138 κ u i l) ≤ 1 := by
  by_cases hk : κ.kind = 1
  · have hM := matrixEqOne_25 (Int.cast_ne_zero.2 (hValueNeZero_21 hk) : (κ.e κ.i₀ : F) ≠ 0) hu
    simp only [matrixInProof_138, hk, ↓reduceIte, Matrix.inv_eq_right_inv hM, matrixInProof_286,
      Matrix.updateCol_apply]
    split_ifs with hl hi
    · rw [map_div₀, hwe hk, div_one]
      exact huw
    · rw [show -(κ.e i : F) = ((-κ.e i : ℤ) : F) by push_cast; rfl, map_div₀, hwe hk, div_one]
      exact oneBound_27 w _
    · rw [Matrix.one_apply]
      split_ifs <;> simp
  · simp only [matrixInProof_138, hk, ↓reduceIte, Matrix.one_apply]
    split_ifs <;> simp

omit [NumberField F] in
theorem oneBound_112 (leadInProof_8 : AbsoluteValueMatrixCondition) (leadInProof_7 : MatrixLeadCondition) {w : AbsoluteValue F ℝ}
    (hna : IsNonarchimedean w) {M : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F}
    (hM : ∀ l k, w (M l k) ≤ 1) :
    (∀ l i, w ((mulEqFactorial M (epsilonFinSumFinEquiv w M)).1 l i) ≤ 1) ∧
      ∀ i k, w ((mulEqFactorial M (epsilonFinSumFinEquiv w M)).2 i k) ≤ 1 := by
  unfold mulEqFactorial
  split_ifs with h
  · set τ := epsilonFinSumFinEquiv w M
    obtain ⟨Y, B, hSubmoduleDepMembership⟩ := leadInProof_7 F _ _ M τ h
    have hF := Classical.epsilon_spec (p := fun p : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F ×
      Matrix (Fin (s + r)) (Fin (s + r)) F => ComputableMatrixCondition M τ p.1 p.2) ⟨(Y, B), hSubmoduleDepMembership⟩
    have hτ : ∀ i l, w (One.adjugateEqPerm M τ i l) ≤ w (lead M τ i.succ) := by
      obtain ⟨τ', h', hp⟩ := leadInProof_8 F _ w _ M τ (h (Fin.last _))
      exact (Classical.epsilon_spec (p := fun τ : Fin (s + r) ≃ Fin s ⊕ Fin r =>
        (∀ i, lead M τ i ≠ 0) ∧ ∀ i l, w (One.adjugateEqPerm M τ i l) ≤ w (lead M τ i.succ))
        ⟨τ', h', fun i => (hp i).1⟩).2
    obtain ⟨hY, hB, -⟩ := hF.2.2.2.2.2 w hτ 1 (Or.inr ⟨le_rfl, hna⟩)
    exact ⟨hY, fun i k => by simpa using hB k 1 (fun l => hM l k) i⟩
  · refine ⟨hM, fun i k => ?_⟩
    change w ((1 : Matrix (Fin (s + r)) (Fin (s + r)) F) i k) ≤ 1
    rw [Matrix.one_apply]
    split_ifs <;> simp

end FinitePlaceCardBoundCondition
open FinitePlaceCardBoundCondition

theorem hshapeHorder : FinitePlaceCardBoundCondition := by
  intro leadInProof_8 leadInProof_7 F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e j w i
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hK, hMin, -⟩ := hP
  obtain ⟨hu, -, hfin, -⟩ := hK
  obtain ⟨hInlIdentity_17, hRealEqTrue, -, huw, hexpImpl, honeImpl⟩ := hfin w
  have minimalPeriodInProof := (hu false).1
  obtain ⟨hshapeImpl, horder⟩ := hC.2.1 (d.κ₁ w) hInlIdentity_17
    fun j => epsilonFinSumFinEquiv w.1 (d.matrixInProof_173 ch (d.κ₁ w) j)
  replace hshapeImpl : ch.shape (d.clsMatrix ch w) = d.κ₁ w := hshapeImpl
  replace horder : ch.order (d.clsMatrix ch w) =
      fun j : Fin (s + 1) => epsilonFinSumFinEquiv w.1 (d.matrixInProof_173 ch (d.κ₁ w) j) := horder
  have hΦ : ∀ a b, w (matrixInProof_138 (d.κ₁ w) (d.u false) a b) ≤ 1 :=
    oneBound_234 minimalPeriodInProof huw hInlIdentity_17.2.2 fun h => (honeImpl h).2
  have hM : ∀ (jjImpl : ℕ) l kkImpl, w (d.matrixInProof_173 ch (d.κ₁ w) jjImpl l kkImpl) ≤ 1 := by
    intro jjImpl l kkImpl
    simp only [NumberFieldMatrixInfinitePlaceData.matrixInProof_173, hRealEqTrue, NumberFieldMatrixInfinitePlaceData.factorialInProof_19, Bool.false_eq_true, ↓reduceIte,
      one_pow, Matrix.diagonal_one, Matrix.mul_one]
    by_cases hk : (kkImpl : ℕ) < jjImpl ∧ (kkImpl : ℕ) < s
    · simpa [Matrix.mul_apply, NumberFieldMatrixInfinitePlaceData.fieldIdentity, hk] using (hMin.2.2.1 l ⟨kkImpl, hk.2⟩).1 w
    · simpa [Matrix.mul_apply, NumberFieldMatrixInfinitePlaceData.fieldIdentity, hk] using hΦ l (ch.π jjImpl kkImpl)
  have hfac : ∀ j₀ : Fin (s + 1),
      (∀ l i, w ((d.matrixInProof_155 ch (d.clsMatrix ch w) j₀).1 l i) ≤ 1) ∧
        ∀ i k', w ((d.matrixInProof_155 ch (d.clsMatrix ch w) j₀).2 i k') ≤ 1 := by
    intro j₀
    rw [NumberFieldMatrixInfinitePlaceData.matrixInProof_155, hshapeImpl, horder]
    dsimp only
    rw [Fin.ofNat_val_eq_self]
    exact oneBound_112 leadInProof_8 leadInProof_7 (fun x y => w.add_le x y) (hM j₀)
  have hFEqMvPolynomial := hfac (j.getD 0)
  rcases i with (((_ | l) | l) | ⟨_ | l, i⟩) | _ | q
  · simpa [ShapeKindData.evalIdentity_2, NumberFieldMatrixInfinitePlaceData.cardBound_3, NumberFieldMatrixInfinitePlaceData.finrankEqLogHeight, hshapeImpl, hRealEqTrue] using huw
  · simpa [ShapeKindData.evalIdentity_2, NumberFieldMatrixInfinitePlaceData.cardBound_3, NumberFieldMatrixInfinitePlaceData.finrankEqLogHeight, hshapeImpl, hRealEqTrue] using (hexpImpl l).1
  · simp only [ShapeKindData.evalIdentity_2, NumberFieldMatrixInfinitePlaceData.cardBound_3, NumberFieldMatrixInfinitePlaceData.finrankEqLogHeight, hshapeImpl, hRealEqTrue, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    convert (hexpImpl l).2 using 2
    by_cases hk2Impl : (d.κ₁ w).kind = 2 <;>
      simp only [hk2Impl, ↓reduceIte, pow_one, pow_zero, add_zero, zpow_add₀ minimalPeriodInProof, zpow_one, zpow_neg,
        div_eq_mul_inv, mul_inv, inv_inv] <;> ring
  · simp only [ShapeKindData.evalIdentity_2, NumberFieldMatrixInfinitePlaceData.cardBound_3, NumberFieldMatrixInfinitePlaceData.finrankEqLogHeight, hshapeImpl, hRealEqTrue, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact hFEqMvPolynomial.1 _ _ | simp
  · simp only [ShapeKindData.evalIdentity_2, NumberFieldMatrixInfinitePlaceData.cardBound_3, NumberFieldMatrixInfinitePlaceData.finrankEqLogHeight, hshapeImpl, hRealEqTrue, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact hFEqMvPolynomial.1 _ _ | simp
  · simp [ShapeKindData.evalIdentity_2, NumberFieldMatrixInfinitePlaceData.cardBound_3, NumberFieldMatrixInfinitePlaceData.finrankEqLogHeight, NumberFieldMatrixInfinitePlaceData.factorialInProof_19, hshapeImpl, hRealEqTrue]
  · simpa [ShapeKindData.evalIdentity_2, NumberFieldMatrixInfinitePlaceData.cardBound_3, NumberFieldMatrixInfinitePlaceData.finrankEqLogHeight] using hFEqMvPolynomial.2 q.1 q.2

end Arithmetic.FixedDegree

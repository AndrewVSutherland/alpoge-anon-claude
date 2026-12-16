module

public import P.Framework.TensorValuations.LabelSpaceGeometry.YSub2

@[expose] public section

open Finset

namespace ArithmeticProofFramework.SubIntegralTheory.IndepCondition
open SpaceAnalyticAtCondition MulUnusedSectionVarsTheory

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω]
  [Inhabited P] (D : IndepCondition P Z Ω)

private theorem pushNeZero_2 {V V' : Type} {X : V → Type} (h : V → V') {T : (∀ v, X v) → ℚ}
    (hT : T ≠ 0) : ArithmeticProofFramework.push h T ≠ 0 := fun e =>
  hT (funext fun t => by simpa [ArithmeticProofFramework.push] using congrFun e fun _ => t)

theorem existsExpMatrix : ∃ ψ : DerivationConstLinOrdCases ℚ (P ⊕ Z) → ℝ, submoduleAddSubmonoid ψ ∧
    (∀ W : DerivationConstLinOrdCases ℚ (P ⊕ Z), W.f ≠ 0 → ψ W ≤ D.u W.f) ∧
    (∀ x : LabelledTensor P, x.T ≠ 0 →
      Real.exp (D.F.val x / D.G) ≤ ψ (matrixInProof_26 (push (Sum.inl ∘ x.y) x.T))) ∧
    ∀ S T : DerivationConstLinOrdCases ℚ (P ⊕ Z), MemExpCondition D.O S.f T.f → ψ S ≤ ψ T := by
  obtain ⟨ψ, hψ, hR⟩ := (monoRBound (D := D)).aevalIdentity_2 (oneIdentity_60 (D := D))
    ({r | ∃ W : DerivationConstLinOrdCases ℚ (P ⊕ Z), W.f ≠ 0 ∧ r = (1, W, D.u W.f, 1)} ∪
      {r | ∃ x : LabelledTensor P, x.T ≠ 0 ∧
        r = (D.φ (push x.y x.T), 1, 1, matrixInProof_26 (push (Sum.inl ∘ x.y) x.T))} ∪
      {r | ∃ S T : DerivationConstLinOrdCases ℚ (P ⊕ Z), MemExpCondition D.O S.f T.f ∧ r = (1, S, 1, T)}) (by
    rintro _ ((⟨W, hW, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨S, T, hST, rfl⟩) U <;> dsimp only <;>
      rw [one_mul]
    · exact mulBoundInProof_83 (by rw [IndepCondition.u, if_neg hW]; exact Real.exp_pos _) fun r h =>
        (h.finrankBound (IsRationalTensorRestriction.sub' (fun _ x => ((), x)) fun _ => (one_mul _).symm)).existsIntegralFinrankBound W.f
    · rw [← le_inv_mul_iff₀ (D.valuePos_48 _)]
      exact mulBoundInProof_83 (inv_pos.2 (D.valuePos_48 _)) fun r h =>
        (IntegralPushCondition.hTExistsIntegral (pushNeZero_2 x.y hx) (h.finrankBound (IsRationalTensorRestriction.sub'
          (fun w a => (a.1 (Sum.elim id (fun _ => default) w), a.2)) fun _ => rfl))).finrankBound
            (IsRationalTensorRestriction.sub' (fun _ z => z.2) fun _ => one_mul _)
    · exact mulBoundInProof_83 one_pos fun r h => by rw [one_mul]; exact h.hUExistsIntegral hST)
  exact ⟨ψ, hψ, fun W hW => by simpa [hψ.one] using hR _ (Or.inl (Or.inl ⟨W, hW, rfl⟩)),
    fun x hx => by
      simpa [hψ.one, IndepCondition.φ, D.F.push _ _ _ hx] using hR _ (Or.inl (Or.inr ⟨x, hx, rfl⟩)),
    fun S T h => by simpa using hR _ (Or.inr ⟨S, T, h, rfl⟩)⟩

theorem comapSubmoduleIdentity_20 : ∃ G : TensorValuation (P ⊕ Z), G.distLeAdd D.O ∧ G.comapSubmodule Sum.inl = D.F ∧
    ∀ x, G.val x ≤ eNNRealLeBall D.F D.w D.σ x := by
  obtain ⟨ψ, hψ, hu, hF, hmodImpl⟩ := D.existsExpMatrix
  obtain ⟨F, hVolumeIdentity⟩ := TensorValuation.logIdentity_8 hψ
  have up : ∀ x : LabelledTensor (P ⊕ Z), D.G * F.val x ≤ eNNRealLeBall D.F D.w D.σ x := by
    rintro ⟨V, X, T, y⟩
    by_cases hT : T = 0
    · subst hT
      exact (mul_eq_zero_of_right _ (F.zero (X := X) y)).trans_le (valueNonneg_114 _ _ D.nonneg _)
    obtain ⟨t, ht⟩ := Function.ne_iff.1 (pushNeZero_2 y hT)
    have h2 := hu (matrixInProof_26 (push y T)) (pushNeZero_2 y hT)
    rw [IndepCondition.u, if_neg (pushNeZero_2 y hT)] at h2
    rw [hVolumeIdentity, ← polynomialIdentity_20]
    exact (le_div_iff₀' D.valuePos_63).1
      ((Real.log_le_iff_le_exp (one_pos.trans_le (hψ.logBound_2 _ t ht))).2 h2)
  refine ⟨F.evalIff D.G D.valuePos_63.le, fun {V} _ _ _ _ _ _ S T y _ _ hS _ h => ?_, ?_, up⟩
  · refine mul_le_mul_of_nonneg_left ?_ D.valuePos_63.le
    cases isEmpty_or_nonempty V
    · rw [F.const S y fun u => isEmptyElim u, F.const T y fun u => isEmptyElim u]
    rw [hVolumeIdentity, hVolumeIdentity]
    obtain ⟨t, ht⟩ := Function.ne_iff.1 (pushNeZero_2 y hS)
    exact Real.log_le_log (one_pos.trans_le (hψ.logBound_2 _ t ht)) (hmodImpl _ _ (h.push y))
  have ext : ∀ A B : TensorValuation P, A.val = B.val → A = B := by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl
  refine ext _ _ (funext fun x => le_antisymm ((up _).trans_eq (D.polynomialIdentity_33 x)) ?_)
  rcases x with ⟨V, X, T, y⟩
  by_cases hT : T = 0
  · subst hT
    exact (D.F.zero (X := X) y).trans_le (mul_nonneg D.valuePos_63.le (F.valueNonneg_3 _))
  have hZModIdentity_13 := hF (labelledTensor T y) hT
  show _ ≤ D.G * F.val (labelledTensor T (Sum.inl ∘ y))
  rw [hVolumeIdentity, ← div_le_iff₀' D.valuePos_63, Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hZModIdentity_13)]
  exact hZModIdentity_13

end ArithmeticProofFramework.SubIntegralTheory.IndepCondition

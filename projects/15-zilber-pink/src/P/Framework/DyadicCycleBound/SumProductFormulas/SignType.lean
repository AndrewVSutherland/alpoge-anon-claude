module

public import P.Framework.DyadicCycleBound.SumProductFormulas.OwnBoth
import P.Framework.DyadicCycleBound.SumProductFormulas.Deduction
import P.Framework.DyadicCycleBound.SumProductFormulas.SubmoduleMembership
import P.Framework.DyadicCycleBound.SumProductFormulas.RoleTag

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

open LevelReduction

def LabSubmoduleCondition (P : FrameFrameNormData) (k σ₁ nR : ℕ) (minAnalyticAt sz : Bool → ℕ) {X submoduleInProof_38 : Type} [Fintype X] [Fintype submoduleInProof_38]
    (E : (submoduleInProof_38 → F) → submoduleInProof_3) (f : (X → F) → submoduleInProof_3) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (lab : R → Option (ℕ × Bool)) (V : (R → F) → (X → F) → submoduleInProof_3),
    DepSubmoduleSubgroupEquivDepData P k f lab V ∧
    card R ≤ nR ∧ ∀ factorialBound, ∃ recInl : ((R ⊕ X) ⊕ Fin (minAnalyticAt factorialBound) × submoduleInProof_38 → F) → submoduleInProof_3,
      SubmoduleValCondition (sz factorialBound) recInl ∧ (∀ x, SignTypeExactsCondition (recInl x)) ∧
      ∀ κ, factorialBound = true ∨ ValuationCondition σ₁ lab κ → ∀ x,
        V κ x = ∑ w, recInl (Sum.elim (Sum.elim κ x) w) * ∏ j, E fun i => w (j, i)

theorem linearIndependentGt_4 {P : FrameFrameNormData} {k σ₁ nR tNotMem G q₀ u l Λ : ℕ} {linearIndependentInProof : Bool → ℕ} {X submoduleInProof_23 Ls submoduleInProof_25 : Type}
    [Fintype X] [Fintype submoduleInProof_23] [Fintype Ls] [Fintype submoduleInProof_25] (e : X ≃ submoduleInProof_23 × zMod l)
    {E : (Ls ⊕ submoduleInProof_25 × zMod l → F) → submoduleInProof_3} {f : (X → F) → submoduleInProof_3}
    (h : LowOrbitRangeActionData P k σ₁ nR tNotMem G q₀ u linearIndependentInProof E fun w => f fun i => w (e i).1 (e i).2)
    (h1 : ∀ b, 2 * (linearIndependentInProof b * (u + card (Ls ⊕ submoduleInProof_25 × zMod l)) + card X + 1) ≤ 2 ^ Λ)
    (h2 : nR < 2 ^ Λ) (h3 : q₀ ≤ 2 ^ Λ) :
    LabSubmoduleCondition P k σ₁ nR linearIndependentInProof (fun b => 2 * linearIndependentInProof b * u * (q₀ + 3 * Λ) ^ 1020 + nR +
      10 ^ 6 * (linearIndependentInProof b * card (Ls ⊕ submoduleInProof_25 × zMod l) + card X + 1) * (Λ + l + 1) ^ 3) E f := by
  obtain ⟨R, submoduleInProof_49, _, _, lab, V, hV, hR, hExpIdentity_3, hS⟩ := h
  let ε : (X → F) ≃ (submoduleInProof_23 → submoduleInProof_6 l) := (e.arrowCongr (Equiv.refl F)).trans (Equiv.curry _ _ _)
  have hX : card X = card (submoduleInProof_23 × zMod l) := Fintype.card_congr e
  have hAddLeL : card submoduleInProof_23 ≤ card X := by
    rw [hX, Fintype.card_prod]; exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  refine ⟨R, inferInstance, lab, fun κ x => V κ (ε x), ?_, hR, fun factorialBound => ?_⟩
  · convert hV.isomorphicImpl_2 ε using 1
    funext x
    simp [ε]
  have hb := h1 factorialBound
  obtain ⟨algebraMapInProof, hL⟩ := valueEqZero_140 (A := submoduleInProof_23) (K := Fin Λ) (by simp only [Fintype.card_fin]; omega)
  obtain ⟨padicIntDistinct, hw⟩ := valueEqZero_140 (A := submoduleInProof_49) (K := Fin Λ) (by simpa using hExpIdentity_3.trans_lt h2)
  obtain ⟨leCiSupBddAboveRangeLe, tg, hF, -, epInProof_3⟩ := hS factorialBound (Fin (linearIndependentInProof factorialBound)) (Fin Λ) (Fin Λ) algebraMapInProof padicIntDistinct
    (linearIndependentInProof factorialBound * u) (q₀ + 3 * Λ) Λ hL hw (by simp) (by simp) (by simp only [Fintype.card_fin]; omega)
    (by linarith [Nat.zero_le (linearIndependentInProof factorialBound * card (Ls ⊕ submoduleInProof_25 × zMod l))]) h3
  have hI : card (GetRightGetLeftTheory.ExplicitConstantsFormCarrier (Fin (linearIndependentInProof factorialBound) × submoduleInProof_25) submoduleInProof_23 l) ≤ 2 ^ Λ := by
    refine (GetRightGetLeftTheory.cardBound_71 (submoduleInProof_23 := submoduleInProof_23) (matrixSubmodule_2 := Fin (linearIndependentInProof factorialBound)) (Ls := Ls) (submoduleInProof_25 := submoduleInProof_25)
      (l := l)).trans ?_
    rw [Fintype.card_fin, ← hX]
    linarith [Nat.zero_le (linearIndependentInProof factorialBound * u)]
  have hA : linearIndependentInProof factorialBound * u * (q₀ + 3 * Λ) ^ 1020 ≤ 2 * linearIndependentInProof factorialBound * u * (q₀ + 3 * Λ) ^ 1020 := by
    rw [mul_assoc 2, mul_assoc 2]
    exact Nat.le_mul_of_pos_left _ two_pos
  let := Val.aevalEqZero_2
  refine ⟨_, submoduleInProof_27 (GetRightGetLeftTheory.inlGt e hL hw hF hI) ?_, fun x => SignTypeExactsCondition.adjoinEqTop _, fun κ hκ x => ?_⟩
  · refine (Nat.add_le_add_right hA _).trans ?_
    rw [Fintype.card_fin, ← hX]
    exact Nat.add_le_add_right (Nat.le_add_right _ _) _
  · exact GetRightGetLeftTheory.sumIdentity_167 (epInProof_3 κ hκ) (ε x)

theorem submoduleFrame_7 [Val] {P : FrameFrameNormData} {k σ₁ nR T submoduleInProof_29 x : ℕ} {minAnalyticAt sz : Bool → ℕ} {X submoduleInProof_38 Q : Type}
    [Fintype X] [Fintype submoduleInProof_38] [Fintype Q] {E : (submoduleInProof_38 → F) → submoduleInProof_3} {f : (X → F) → submoduleInProof_3}
    (h : LabSubmoduleCondition P k σ₁ nR minAnalyticAt sz E f) (h0 : E 0 = 1)
    (hT : 10 ^ 8 ≤ T) (h1 : card Q * 2 ^ T ≤ P.Q) (h2 : 2 * k * P.σ ≤ σ₁ * (submoduleInProof_29 * 2 ^ T))
    (h3 : (card Q + submoduleInProof_29 + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) (h5 : card Q * nR ≤ 2 ^ T) :
    submoduleInProof_22 P.frameInProof P.i₀ P.c ⟨k, 0, 10 ^ 6 * (card Q * (sz false + minAnalyticAt false * card submoduleInProof_38 + nR + (k + 1) * T) +
            submoduleInProof_29 * (sz true + minAnalyticAt true * card submoduleInProof_38 + nR + card X) + (k + 1) * T ^ 2) + 2 * x * T ^ 4,
            x * T ^ 2,
            card Q * (nR + minAnalyticAt false * card submoduleInProof_38 + 3 * T) + submoduleInProof_29 * (nR + card X + minAnalyticAt true * card submoduleInProof_38 + 3 * T)⟩
      (submoduleInProof_98 (T := T) (J := Q) f)
      (both (submoduleInProof_93 (J := Q ⊕ Fin submoduleInProof_29) (submoduleSubmonoidEnd := Fin T ⊕ Fin T) (Kv := Fin nR ⊕ X))
        (submoduleInProof_98 (J := Q × Fin (minAnalyticAt false) ⊕ Fin submoduleInProof_29 × Fin (minAnalyticAt true)) E)) := by
  obtain ⟨R, _, lab, V, hV, hR, h⟩ := h
  obtain ⟨R₀, n₀, s₀, v₀⟩ := h false
  obtain ⟨R₁, n₁, s₁, v₁⟩ := h true
  obtain ⟨e⟩ : Nonempty (R ↪ Fin nR) := Function.Embedding.nonempty_of_card_le (by simpa using hR)
  have hQ := Nat.mul_le_mul_left (card Q) hR
  have hB := Nat.mul_le_mul_left submoduleInProof_29 hR
  have cbImpl : card (zMod T × Fin submoduleInProof_29) = submoduleInProof_29 * 2 ^ T := by simp [mul_comm]
  have hW : submoduleInProof_29 ≤ 2 ^ T := by
    have := Nat.le_mul_of_pos_right submoduleInProof_29 (pow_pos (by omega : 0 < T) 5)
    nlinarith [Nat.zero_le (card Q * T ^ 5)]
  open CompUnusedVariablesTheory_2 in
  refine ⟨elimInProof_2 Q (Fin submoduleInProof_29) R X (Fin T ⊕ Fin T) (Fin (minAnalyticAt false)) (Fin (minAnalyticAt true)) submoduleInProof_38, inferInstance,
    submoduleMembership_2 (encodeBound_2 finSumFinEquiv) lab P.σ σ₁ R₀ R₁, matrixAckMembership e, ?_,
    (cardSubmoduleMembership hV.1 finSumFinEquiv n₀ n₁ hT rfl (hQ.trans h5) (by simpa using h3) h4).mono ?_ le_rfl
      fun _ _ => rfl,
    fun z => ⟨by simpa using (submoduleMembershipLab s₀ s₁ z).filterLeB, (submoduleMembershipLab s₀ s₁ z).epImpl⟩,
    elimInr_40 e, fun h => ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul_left (card Q) (by omega : 2 ≤ T),
      Nat.mul_le_mul_left submoduleInProof_29 (by omega : 2 ≤ T)]
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have a1 : 2 * k * (T + 1) ^ 2 ≤ 10 * ((k + 1) * T ^ 2) := by
      nlinarith [Nat.mul_le_mul_left k (by nlinarith : (T + 1) ^ 2 ≤ 4 * T ^ 2)]
    have a2 : card Q * ((k + 1) * (T + 1 + 1)) ≤ card Q * (2 * ((k + 1) * T)) :=
      Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_left (k + 1) (by omega : 2 ≤ T)])
    generalize (k + 1) * (T + 1 + 1) = a, (k + 1) * T = b, (k + 1) * T ^ 2 = c,
      2 * k * (T + 1) ^ 2 = d,
      minAnalyticAt false * card submoduleInProof_38 = u, minAnalyticAt true * card submoduleInProof_38 = v at *
    simp only [mul_add, mul_left_comm (card Q), mul_left_comm submoduleInProof_29, mul_assoc 2] at *
    omega
  · refine (hV.rw (h := h) (c := P.c) (m := 0) (Y := Unit) (Q := zMod T × Q)
      (by simpa [mul_comm] using h1)
      (fun (_ : zMod T → Q × X → F) (_ _ : Unit) _ => 1) (fun z _ _ _ q i => z q.1 (q.2, i))
      (fun _ _ _ _ => SignTypeExactsCondition.ackMembership.epImpl) (by simp) le_rfl).congr (fun z _ _ => ?_) fun z _ _ => ?_
    · simp [submoduleInProof_98, Fintype.prod_prod_type]
    · open CompUnusedVariablesTheory_2 in
      rw [labGt_5 hV.1 (cbImpl ▸ h2)
        (injectiveEncodeBound _ (by rw [cbImpl, pow_add]; exact Nat.mul_le_mul_right _ hW)) e h0
        (fun κ a => v₀ κ (.inr a)) fun κ => v₁ κ (.inl rfl)]
      simp

def signType_6 (d : ℕ) (v : Fin (d + 1) → F) : SignType × ℤ := (1, (normedFieldEqNorm v : ℤ) - 2 ^ d)

theorem submoduleFrame_4 [V : Val] {frameInProof : Frame} {T i c h D₁ m d k W : ℕ} {J submoduleInProof_38 : Type} [Fintype J] [Fintype submoduleInProof_38]
    {E : (submoduleInProof_38 → F) → submoduleInProof_3}
    (hE : ∀ x, idealEqLog D₁ (E x) ≤ 2 ^ m ∧ CoeffSupportCondition 0 i (E x)) (h0 : 0 < D₁) (h1 : D₁ * m + m < 2 ^ d)
    (h2 : 2 ^ d ≤ frameInProof.D)
    (hV : ∀ j ≤ i, V.SrcCompatAevalIffTgtData j (signType_6 d)) (h3 : card submoduleInProof_38 + (i + 1) * (d + 1) + 3 ≤ k)
    (h4 : 2 * card J ≤ W * 2 ^ (2 * k))
    (hF : frameInProof.Flat i (i + 1) h) (hc : c + 2 * (card J * k + 1) * 2 ^ T + frameInProof.s ≤ h) :
    submoduleInProof_22 frameInProof i c ⟨1, card J * k, 10 * (card J * k + 1), 0, card J * k + 1⟩ (submoduleInProof_98 (T := T) (J := J) E)
      (submoduleInProof_148 (Q := Fin W) (J := Fin (2 ^ (2 * k))) (submoduleSubmonoidEnd := Fin (k - 2)) (Kv := Fin 2)) := by
  exact SignTypeExtendApplyTheory.pre hE h0 h1 h2 hV h3 h4 hF hc

end
end ArithmeticProofFramework.DyadicCycleBound

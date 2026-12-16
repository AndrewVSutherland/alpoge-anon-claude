module

public import P.Framework.TensorValuations.LabelSpaceGeometry.ComapSubmodule
import Q.WittVectorsAndTensors.TensorValuationMetrics.Module

@[expose] public section


open Finset

namespace ArithmeticProofFramework.ForAllDataTranscendentalCondition.UnusedVariablesUnusedSectionVarsTheory

theorem distBound_43 {O : MemConstMaxMaxData} (h : ¬ MaxCondition_2 O) {V : Type} {F : TensorValuation V} (hF : F.distLeAdd O)
    (a b c e : V) :
    F.d a c + F.d b e ≤ max (F.d a b + F.d c e) (F.d a e + F.d b c) := by
  by_contra hc
  exact h ⟨F.comapSubmodule ![a, b, c, e], hF.comapSubmodule _, by simpa using not_le.1 hc⟩

def toFunEn {V E E' : Type} [Fintype E] [Fintype E'] (en : E → Bool → V) (en' : E' → Bool → V)
    (a : E → ℝ) (a' : E' → ℝ) : (V → V → ℝ) →ₗ[ℝ] ℝ where
  toFun D := ∑ e, a' e * D (en' e false) (en' e true) - ∑ e, a e * D (en e false) (en e true)
  map_add' D D' := by
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
    ring
  map_smul' c D := by simp [mul_sub, mul_sum, mul_left_comm c]

private theorem sumIdentity_393 {V E : Type} [Fintype E] (en : E → Bool → V) (a : E → ℝ) (S : V → Prop)
    [DecidablePred S] :
    ∑ e, a e * (if S (en e false) ↔ S (en e true) then 0 else 1) =
      ∑ e with ¬ (S (en e false) ↔ S (en e true)), a e := by
  rw [sum_filter]
  exact sum_congr rfl fun e _ => by split_ifs <;> simp_all

theorem sumLeEn {O : MemConstMaxMaxData} (h : ¬ MaxCondition_2 O) {V E E' : Type} [Fintype V] [Fintype E]
    [Fintype E'] (en : E → Bool → V) (en' : E' → Bool → V) (a : E → ℝ) (a' : E' → ℝ)
    (hc : ∀ (S : V → Prop) [DecidablePred S], ∑ e with ¬ (S (en e false) ↔ S (en e true)), a e ≤
      ∑ e with ¬ (S (en' e false) ↔ S (en' e true)), a' e) (F : TensorValuation V) (hF : F.distLeAdd O) :
    ∑ e, a e * F.d (en e false) (en e true) ≤ ∑ e, a' e * F.d (en' e false) (en' e true) := by
  classical
  rcases isEmpty_or_nonempty V with hV | ⟨⟨o⟩⟩
  · have : IsEmpty E := ⟨fun e => hV.false (en e false)⟩
    have : IsEmpty E' := ⟨fun e => hV.false (en' e false)⟩
    simp
  have : Inhabited V := ⟨o⟩
  set G : V → V → ℝ := fun u v => (F.d u o + F.d v o - F.d u v) / 2 with hG
  have key := MulUnusedSectionVarsTheory.finrankBound_7 (toFunEn en en' a a') (fun S => by
      simp only [toFunEn, LinearMap.coe_mk, AddHom.coe_mk]
      rw [sumIdentity_393, sumIdentity_393]
      exact sub_nonneg.2 (hc S)) _ G rfl
    (fun u v => by have := F.addBound_12 u o v; rw [F.orCommEq o v] at this; simp only [hG]; linarith)
    (fun u v => by simp only [hG, F.orCommEq u v]; ring)
    (fun u v w => by
      rcases le_max_iff.1 (distBound_43 h hF u v w o) with h1 | h1
      · exact (min_le_left _ _).trans (by simp only [hG]; linarith)
      · exact (min_le_right _ _).trans (by simp only [hG]; linarith))
  have hd : (fun u v => G u u + G v v - 2 * G u v) = F.d := by
    funext u v
    simp only [hG, TensorValuation.valueEqZero_35]
    ring
  rw [hd] at key
  simpa [toFunEn, sub_nonneg] using key

end ArithmeticProofFramework.ForAllDataTranscendentalCondition.UnusedVariablesUnusedSectionVarsTheory

import P.NumberFieldAbc.DenominatorBounds.EffectiveFormExplicitInequalities
import P.NumberFieldAbc.DenominatorBounds.NumberFieldDen

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial NumberField Arithmetic.V Arithmetic.WittVectorMethod.RationalPointInProof modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open Arithmetic.V.EffectiveForm (Bounded)

theorem oneLeDerivation (bGt : NumberFieldLogFinrankCondition) (cancel : NumberFieldCondition_5) {G : ℕ → ℕ}
    (bound : EffectiveForm.ModelProximityRelations.MvPolynomialBoundedDegreeCondition_2 G) {γ α β : Type} (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) {g B : ℕ} (hden : Bounded g den) (hB : 1 ≤ B) {F : Type}
        [Field F]
    [NumberField F] {ρ J : ℝ} {c : γ → 𝓞 F} {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ} {M : 𝓞 F}
    (hP : NumberFieldDenMvPolynomialMonData den num g B ρ J c z τ M) (kInProof : 0 < ρ) (hρ : ρ ≤ 1 / 2) :
    1 ≤ J ∧ 1 ≤ ρ * J ∧ varLocalHeight (derivationInProof_2 c (z ∘ Sum.inl) den) ≤ G g * ((g + 1) * J) ∧
      ∃ a : 𝓞 F, varLocalHeight a ≤ J + 2 ∧ J ≤ normFinrank (1 + a * derivationInProof_2 c (z ∘ Sum.inl) den) ∧
        varLocalHeight (1 + a * derivationInProof_2 c (z ∘ Sum.inl) den) ≤ (G g * (g + 1) + 4) * J := by
  obtain ⟨hfE, hSLImpl⟩ := bGt F
  have hl := Arithmetic.V.DegreeOneTransfer.finrankFinrankPos F
  have hRels_3 : 1 ≤ cfInProof_2 F := hfE ▸ (hSLImpl 1).1
  have hMulEqLog : cfInProof_2 F ≤ ρ * J := by rw [← hfE]; exact ((hSLImpl 1).2.2 B hB).trans hP.logInProof
  have hJ0Impl : 0 < J := pos_of_mul_pos_right (by linarith) kInProof.le
  have hMulEqMulLeOfLeOneLeft_2 : ρ * J ≤ J / 2 := by nlinarith
  have hMulIdentity_23 : 1 ≤ ρ * J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hMulIdentity_10 : J ≤ (g + 1) * J := by nlinarith
  have hgJ : (g : ℝ) * J ≤ (g + 1) * J := by nlinarith
  have hDle : varLocalHeight (derivationInProof_2 c (z ∘ Sum.inl) den) ≤ G g * ((g + 1) * J) :=
    ((bound γ α den g hden).2 F c ((g + 1) * J) (hJ1.trans hMulIdentity_10)
      (fun j => (hP.small j).trans (by linarith))).2 (z ∘ Sum.inl) fun l =>
        ((hP.size (.inl l)).1.trans
          (mul_le_mul_of_nonneg_right (hP.size (.inl l)).2 hJ0Impl.le)).trans hgJ
  refine ⟨hJ1, hMulIdentity_23, hDle, ?_⟩
  obtain ⟨a, ha, hU⟩ := cancel F (derivationInProof_2 c (z ∘ Sum.inl) den) (J + 1) hP.denNeZero (by linarith)
  refine ⟨a, by linarith, by linarith, ?_⟩
  have h1 := (hl.2 1 (a * derivationInProof_2 c (z ∘ Sum.inl) den)).2.1
  rw [Arithmetic.Variants.DegreeOneTransferLemmas.BirationalData.DegreeApplyMonTheory.valueEqZero_122 Arithmetic.V.DegreeOneTransfer.finrankFinrankPos,
    max_eq_right (hl.2 _ 0).2.2.2.1] at h1
  have h2 := (hl.2 a (derivationInProof_2 c (z ∘ Sum.inl) den)).1
  have h4 : ((G g : ℝ) * (g + 1) + 4) * J = G g * ((g + 1) * J) + 4 * J := by ring
  linarith

end Arithmetic.FixedDegree

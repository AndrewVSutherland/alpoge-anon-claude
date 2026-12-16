import P.EffectiveVojtaInequality.FunctionFieldDerivations.EffectiveFormLiftCondition
import P.EffectiveVojtaInequality.FunctionFieldDerivations.LiftCondition18

noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials NumberField AbcStatement Arithmetic.V Arithmetic.V.UniformlyEncardCondition Arithmetic.V.EffectiveForm.ModelProximityRelations.LiftCondition_8
open Fintype (card)

namespace LiftCondition_8

theorem explicitInequalities_9 (bGt : NumberFieldLogFinrankCondition) {γ σ ν ζ φ : Type} {𝒜 : UniformlyEncardCondition γ (σ ⊕ ν) ζ φ}
    {I : Ideal (MvPolynomial γ ℤ)} {e B B' : ℕ} {δ C r ρ : ℝ} (hB : B ≤ B') (h : NumberFieldInfinitePlaceCondition_3 𝒜 I e B δ C r ρ) :
    NumberFieldInfinitePlaceCondition_3 𝒜 I e B' δ C r ρ :=
  fun F _ _ J c t ϑ a b hs => h F J c t ϑ a b ((((bGt F).2 B).2.2 B' hB).trans hs)

end LiftCondition_8

open LiftCondition_8 in
theorem liftCondition_16 : LiftCondition_8 := by
  intro bGt lift G G' hL sum base form h γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e g δ C r _ hn etaleLam formsImpl hsum hcs hδ hC hr
  have hG := hL.1
  have hN : 𝒜.W.natDegree ≤ g := hcs.2.1.1
  have hM : ∀ f, (𝒜.β f).natDegree ≤ g ∧ ∀ i, (𝒜.z f i).natDegree ≤ g :=
    fun f => ⟨(hcs.2.2.2 f).1, fun i => (hcs.2.2.1 f i).1⟩
  obtain ⟨E, k', naturalInProof_42, hE, hk, form⟩ := form 𝒜.W.natDegree g n k hn
  obtain ⟨τ, hInjectiveEqRingHom, hτ⟩ := sum 𝒜.W.natDegree E
  have hτ₁ : EffectiveForm.Bounded (g + g + G (𝒜.W.natDegree + E + k')) τ :=
    boundedDegree hInjectiveEqRingHom ((hG.1 (by omega : 𝒜.W.natDegree + E ≤ 𝒜.W.natDegree + E + k')).trans (by omega))
  obtain ⟨ℬ, hℬs, hℬ⟩ := base γ σ ν ζ φ 𝒜 g (g + g + G (𝒜.W.natDegree + E + k')) τ (by omega)
    (boundedDegree_12 hcs (by omega)) hτ₁
  set g₁ := g + g + G (𝒜.W.natDegree + E + k') with hg₁
  have et' : ℬ.CharZeroMvPolynomialCondition_2 I := fun S _ c x Θ _ _ _ => by simp [hℬ.trivial, evalDerivation]
  have coverInProof_3 : ℬ.AlgebraMapRedCondition I n k' e := fun p _ hp c hc => by
    obtain ⟨m, Q, A, R, aevalEqEvalEval, h₀, he, hg, hR⟩ := formsImpl p (hk.trans_lt hp) c hc
    choose R' h₁ h₂ using fun i f => form γ σ ν ζ φ 𝒜 I τ ℬ rfl hM etaleLam hτ hℬ p c f (Q i) hc
      fun S _ _ _ x hD => ⟨R i f, ((hR i).2 f).1, fun Θ β Z => ((hR i).2 f).2 S x Θ β Z hD⟩
    exact ⟨m, Q, A, R', aevalEqEvalEval, h₀, he, hg, fun i =>
      ⟨depIffSupport.2 fun a ha => (depIffSupport.1 (hR i).1 a ha).trans (Nat.cast_le.2 hk), fun f => ⟨h₁ i f, h₂ i f⟩⟩⟩
  have hk₁ : k' ≤ G (𝒜.W.natDegree + E + k') := (hG.valuationStrictBound_2 _).le.trans' (by omega)
  have hsq := powBoundInProof_693 hG g₁
  have hζ : (card ζ + 1) * (g + 1) ≤ (g + 1) * (g + 1) := Nat.mul_le_mul_right _ (by omega)
  have hcard : n + k' + e + card γ + card σ + card (Option ν) + card (Base 𝒜.W.natDegree g ζ) + card φ ≤
      G g₁ := by
    simp only [Base, Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_unit]
    refine le_trans ?_ hsq
    nlinarith [hg₁]
  have hgg : g ≤ G g₁ := le_trans (by omega) (hG.valuationStrictBound_2 g₁).le
  obtain ⟨ρ, hρ, hDenIdentity_3⟩ := h γ σ (Option ν) (Base 𝒜.W.natDegree g ζ) φ ℬ I n k' e (G g₁) δ C r
    (by simp [hℬ.trivial]) hn et' coverInProof_3 hcard hℬs (oneLeMul_7 hgg hδ)
    (hC.trans (Nat.cast_le.2 hgg)) (oneLeMul_7 hgg hr)
  have h₄ : 𝒜.W.natDegree + E + k' ≤ G^[4] g := by
    have h₀ : g ≤ G^[0] g := le_rfl
    have h₂ : 𝒜.W.natDegree + g + n + k ≤ G^[2] g :=
      (hG.add_memInProof (hG.add_memInProof h₀ h₀) (hG.add_memInProof h₀ h₀)).trans' (by omega)
    have h₃ : E + k' ≤ G^[3] g := naturalInProof_42.trans (hG.powBoundInProof_4 h₂)
    exact (hG.add_memInProof (hG.up h₀ (by omega : 0 ≤ 3)) h₃).trans' (by omega)
  have h₆ : g₁ ≤ G^[6] g := by
    have h₀ : g ≤ G^[0] g := le_rfl
    exact hG.add_memInProof (hG.up (hG.add_memInProof h₀ h₀) (by omega)) (hG.powBoundInProof_4 h₄)
  have h₈ : G (G g₁) ≤ G' g := hL.le (hG.powBoundInProof_4 (hG.powBoundInProof_4 h₆)) (by omega)
  exact ⟨ρ, oneLeMul_7 h₈ hρ,
    lift γ σ ν ζ φ 𝒜 I g E τ ℬ e (G' g) δ C r ρ hE etaleLam hτ hℬ (explicitInequalities_9 bGt h₈ hDenIdentity_3)⟩

end Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl

module

public import P.ResidueBoxProfiles.ShiftedFamilyCores.CorePrimes
public import P.ResidueBoxProfiles.ShiftedFamilyCores.ZModBound
public import P.ResidueBoxProfiles.ShiftedFamilyCores.DistCore
public import P.ResidueBoxProfiles.ShiftedFamilyCores.CoefficientNormLtOfLtOfLe
public import P.ResidueBoxProfiles.ShiftedFamilyCores.DistGt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ShiftedCoefficientFamilies.DependsOnCoreTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations ArtinLSeries.ShiftedCoefficientFamilies ArtinLSeries.ShiftedCoefficientFamilies.SysCoreTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

theorem zModLeSqrt {sc : UltrafilterTendstoAtTopRepData} (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) (v : SpecAlgebraicClosureCarrier) (hvImpl : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (g α))
    (hst : ∀ α, MeasurableCondition sc.n (g α)) (hg : ∀ α m μ, g α m μ ≤ 1)
    (hQ : ∀ α β, 3 ^ r * (r + 1) * (Q' β : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α)
    (differentiableOnEqExp : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : MixedSampleSpace → ∀ α, ZMod (Q' α)) (A₁ A₂ : MixedSampleSpace → ∀ α, ZMod (Q α)) (h₁ : IsUniformLocal (pairVariables X A₁))
    (h₂ : IsUniformLocal (pairVariables X A₂)) {I I₁ : Finset MixedAlphabetIndex} (hd : Disjoint I I₁)
    (hI : DependsOn (pairVariables X A₁) (I : Set MixedAlphabetIndex)) (hI₁ : DependsOn A₂ (I₁ : Set MixedAlphabetIndex)) :
    sc.ω.EvalGtNcardCondition (ResidueFamilyEstimates.oneInProof sc 5 / 2) fun P =>
      ∀ E : MixedSampleSpace → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n), IsUniformLocal E →
        (∀ α, eventProbability (fun o => E o α ≠ submoduleInProof_2 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ sc.τ / sc.T) →
        dist (zModLift v ρ₀ (famZMod_11 ρ₀ J) (pairVariables X A₁)) (zModLift v ρ₀ (famZMod_11 ρ₀ J) (pairVariables X A₂)) ≤
          Real.sqrt 2 * radius (coreInProof_27 (w := w) P ρ₀ A₁) + 4 * ResidueFamilyEstimates.oneInProof sc 3 := by
  have hP1 := RpowSubLeMulInvIffTheory.zModBound_21 hscImpl v hvImpl ρ₀ hρ J hst hg hQ hQ' differentiableOnEqExp hnm X A₁ h₁
  have hP2 := RpowSubLeMulInvIffTheory.zModBound_21 hscImpl v hvImpl ρ₀ hρ J hst hg hQ hQ' differentiableOnEqExp hnm X A₂ h₂
  have hT := DivLeDivIffNeZeroTheory.distGt_10 hscImpl
    (DivLeDivIffNeZeroTheory.coefficientNormLtOfLtOfLe hscImpl v ρ₀ hρ J differentiableOnEqExp hnm X A₁ h₁)
    (DivLeDivIffNeZeroTheory.coefficientNormLtOfLtOfLe hscImpl v ρ₀ hρ J differentiableOnEqExp hnm X A₂ h₂)
  have hSmoothHypersurfacesEqIdx : ResidueFamilyEstimates.oneInProof sc 5 / 8 + ResidueFamilyEstimates.oneInProof sc 5 / 8 + ResidueFamilyEstimates.oneInProof sc 5 / 4 ≤ ResidueFamilyEstimates.oneInProof sc 5 / 2 := by linarith
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω hP1 hP2) hT) hSmoothHypersurfacesEqIdx ?_
  rintro P - ⟨⟨h1, h2⟩, h3⟩ E hE hEX
  have d1 := h1 E hE hEX
  have d2 := h2 E hE hEX
  have hparImpl := DivLeDivIffNeZeroTheory.distCore (w := w) P ρ₀ X A₁ A₂ h₁ h₂ hd hI hI₁
  have hMvPolynomialEqK : dist ((w.core P).evalEqZero_2 (coreInProof_24 P sc.n (artinLSeriesMatrix ρ₀ g) E v ⊞₂ coreInProof_27 P ρ₀ A₁))
      ((w.core P).evalEqZero_2 (coreInProof_24 P sc.n (artinLSeriesMatrix ρ₀ g) E v ⊞₂ coreInProof_27 P ρ₀ A₂)) ≤
      dist (coreInProof_27 (w := w) P ρ₀ A₁) (coreInProof_27 (w := w) P ρ₀ A₂) := by
    rw [(w.core P).isometryInProof.dist_eq]
    calc _ ≤ dist (coreInProof_24 (w := w) P sc.n (artinLSeriesMatrix ρ₀ g) E v) (coreInProof_24 (w := w) P sc.n (artinLSeriesMatrix ρ₀ g) E v) +
          dist (coreInProof_27 (w := w) P ρ₀ A₁) (coreInProof_27 (w := w) P ρ₀ A₂) := distBound _ _ _ _
      _ = _ := by rw [dist_self, zero_add]
  have h4 := dist_triangle4 (w.A.reduceFiltration P (zModLift v ρ₀ (famZMod_11 ρ₀ J) (pairVariables X A₁)))
    ((w.core P).evalEqZero_2 (coreInProof_24 P sc.n (artinLSeriesMatrix ρ₀ g) E v ⊞₂ coreInProof_27 P ρ₀ A₁))
    ((w.core P).evalEqZero_2 (coreInProof_24 P sc.n (artinLSeriesMatrix ρ₀ g) E v ⊞₂ coreInProof_27 P ρ₀ A₂))
    (w.A.reduceFiltration P (zModLift v ρ₀ (famZMod_11 ρ₀ J) (pairVariables X A₂)))
  rw [dist_comm ((w.core P).evalEqZero_2 (coreInProof_24 P sc.n (artinLSeriesMatrix ρ₀ g) E v ⊞₂ coreInProof_27 P ρ₀ A₂))] at h4
  linarith

end ArtinLSeries.ShiftedCoefficientFamilies.DependsOnCoreTheory

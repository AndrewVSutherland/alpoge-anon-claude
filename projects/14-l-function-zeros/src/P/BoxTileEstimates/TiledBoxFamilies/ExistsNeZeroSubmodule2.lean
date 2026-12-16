module

public import P.BoxTileEstimates.TiledBoxFamilies.SubmoduleZMod2
public import P.BoxTileEstimates.TiledBoxFamilies.NeZeroFamZModCellData
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.BoxTileEstimates.TiledBoxFamilies.PrimePrimeLogPosTilesData
public import P.BoxTileEstimates.TiledBoxFamilies.NeZeroIdentity
public import P.BoxTileEstimates.TiledBoxFamilies.SIdentity2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.BoxIndicatorApplyLeTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates

theorem existsNeZeroSubmodule_6 (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ (B' : MixedSampleSpace → Box Q) (Z : MixedSampleSpace → Box N), IsUniformLocal (pairVariables B' Z) →
        ∃ (Q₂ : σ → ℕ) (_ : ∀ α, NeZero (Q₂ α)) (D : MixedSampleSpace → Box Q₂) (a₂ : w.A.M.F),
          IsUniformLocal (fun o => (B' o, Z o, D o)) ∧ a₂.firstMoment = 0 ∧
          IsFixedByStabilizer (pairVariables (fun o => D o + (fun α => ((B' o α).val : ZMod (Q₂ α)))) Z) a₂ ∧
          dist ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).Y (fun o => zMod_2 (B' o) (Z o)) ⊞₂
              entropyFiltration w.A.toGaussianGeometry D) (a₂ ⊞₂ entropyFiltration w.A.toGaussianGeometry D) ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨cS, hN⟩ := ArtinLSeries.BoxTileEstimates.BoxOneLeSqrtTheory.sIdentity_40 hS c₁
  obtain ⟨mvPolynomialBound, hC⟩ := ArtinLSeries.BoxTileEstimates.neZeroIdentity hS (max cS 1) (le_max_right _ _)
  refine ⟨max cS mvPolynomialBound, fun c hc w sc g hR hG Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ H hsetImpl J u hu B' Z hBZ => ?_⟩
  obtain ⟨sc₂, Q₂, hQ₂, J₂, hω, hn, hlo, hY, hT, he, hG₂, hτ, hR₂, hexpImpl, differentiableOnEqExp, hMatrixBound⟩ :=
    hC c (le_of_max_le_right hc) w sc g hR hG e st m l L q₀ N Q H hsetImpl
  have hle : ∀ α, (Q α : ℝ) * sc.T ^ c ≤ Q₂ α := by
    intro α
    have hpos : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
    have hPle : (Q α : ℝ) ≤ Real.exp (sc.T / 100) := by
      rw [← Real.exp_log hpos]; exact Real.exp_le_exp.mpr (hsetImpl.hLogBound_3 α)
    have hT0Impl : (0 : ℝ) ≤ sc.T ^ c := pow_nonneg (by linarith [sc.tEqLeSelfPowLe]) c
    exact (mul_le_mul_of_nonneg_right hPle hT0Impl).trans (hexpImpl α)
  obtain ⟨D, hD, hDi⟩ := isRatLeSqrt (Box Q₂) hBZ.1
  have hP : IsUniformLocal (pairVariables D (pairVariables B' Z)) := indepIff.2 ⟨hD, hBZ, hDi⟩
  have hU : IsUniformLocal (fun o => (B' o, Z o, D o)) :=
    hP.comp (uniqueApplySymmApply ((Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _)))
  have hsh := Indep.mvPolynomialDvdAeval hD hDi
    (fun elimInProof_5 : Box Q × Box N => Equiv.addRight (fun α => ((elimInProof_5.1 α).val : ZMod (Q₂ α))))
  have hV : IsUniformLocal (pairVariables (fun o => D o + fun α => ((B' o α).val : ZMod (Q₂ α))) Z) :=
    indepIff.2 ⟨hsh.1, ExportDependsOnTheory.submoduleHASubmodule hBZ,
      Indep.mono hsh.2 (ExportDependsOnTheory.submoduleInjectiveSubmodule _) (ExportDependsOnTheory.dependsOnGt (pairVariables B' Z) (fun elimInProof_5 : Box Q × Box N => elimInProof_5.2))⟩
  have hW : IsUniformLocal (fun o => zMod_2 (D o + fun α => ((B' o α).val : ZMod (Q₂ α))) (Z o)) :=
    hV.comp boxGtZMod
  refine ⟨Q₂, hQ₂, D, (famBox e (fun α => (J₂ α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).Y
    (fun o => zMod_2 (D o + fun α => ((B' o α).val : ZMod (Q₂ α))) (Z o)), hU,
    (famBox e (fun α => (J₂ α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).mean _ hW, ?_, ?_⟩
  · exact IsFixedByStabilizer.mono ((famBox e (fun α => (J₂ α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).fix _ hW)
      (fun o o' h => congrArg (fun p : Box Q₂ × Box N => zMod_2 p.1 p.2) h)
  · exact hN c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q H hsetImpl J u hu sc₂ Q₂ J₂
      hω hn hlo hY hT he hG₂ hτ (max cS 1) (le_max_left _ _) hR₂ hle differentiableOnEqExp hMatrixBound B' Z D hU

end ArtinLSeries.BoxTileEstimates.BoxIndicatorApplyLeTheory

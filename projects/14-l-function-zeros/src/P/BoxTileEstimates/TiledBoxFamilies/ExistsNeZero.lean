module

public import P.BoxTileEstimates.TiledBoxFamilies.SubmoduleZMod2
public import P.BoxTileEstimates.TiledBoxFamilies.NeZeroFamZModCellData
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.BoxTileEstimates.TiledBoxFamilies.PrimePrimeLogPosTilesData
public import P.BoxTileEstimates.TiledBoxFamilies.NeZeroIdentity
public import P.BoxTileEstimates.TiledBoxFamilies.SIdentity
public import P.GaloisPrimeEstimates.ParameterInequalities.ParWidthFactorialBoundTestDataMono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.BoxMeasureTheoryTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates

theorem existsNeZero_2 (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ (Q' : σ → ℕ) [∀ α, NeZero (Q' α)], PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q' H →
        ∀ J' : ∀ α, w.AtTopMeasureCondition sc (Q' α) (st α),
          FamilyOperations.CondSuccCondition (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N)
            (subInProof_30 e (fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N) (sc.T ^ c₁)⁻¹ := by
  obtain ⟨cN, hN⟩ := sIdentity_54 hS c₁
  obtain ⟨mvPolynomialBound, hC⟩ := neZeroIdentity hS (cN + 1) (by omega)
  refine ⟨max cN mvPolynomialBound, fun c hc w sc g hR hG Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ H hsetImpl J u hu Q' _ hRangeIdentity_13 J' => ?_⟩
  obtain ⟨sc₂, Q₂, hQ₂, J₂, hω, hn, hlo, hY, hT, he, hG₂, hτ, hR₂, hexpImpl, differentiableOnEqExp, hMatrixBound⟩ :=
    hC c (le_of_max_le_right hc) w sc g hR hG e st m l L q₀ N Q H hsetImpl
  have hR₂' : ParWidthFactorialBoundTestData cN sc₂ g := ZeroFreeHalfPlane.ParWidthFactorialBoundTestData.mono (by omega) hR₂
  have hle : ∀ (P : σ → ℕ) [∀ α, NeZero (P α)], PrimePrimeLogPosTilesData c sc g e st m l L q₀ N P H →
      ∀ α, (P α : ℝ) * sc.T ^ c ≤ Q₂ α := by
    intro P _ hP α
    have hpos : (0 : ℝ) < P α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (P α))
    have hPle : (P α : ℝ) ≤ Real.exp (sc.T / 100) := by
      rw [← Real.exp_log hpos]; exact Real.exp_le_exp.mpr (hP.hLogBound_3 α)
    have hT0Impl : (0 : ℝ) ≤ sc.T ^ c := pow_nonneg (by linarith [sc.tEqLeSelfPowLe]) c
    exact (mul_le_mul_of_nonneg_right hPle hT0Impl).trans (hexpImpl α)
  have h1 := hN c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q H hsetImpl J u hu sc₂ Q₂ J₂
    hω hn hlo hY hT he hG₂ hτ hR₂' (hle Q hsetImpl) differentiableOnEqExp hMatrixBound
  have h2 := hN c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q' H hRangeIdentity_13 J' u hu sc₂ Q₂ J₂
    hω hn hlo hY hT he hG₂ hτ hR₂' (hle Q' hRangeIdentity_13) differentiableOnEqExp hMatrixBound
  intro X hX
  calc dist _ _ ≤ dist ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y X)
          ((subInProof_30 e (fun α => (J₂ α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y X) +
        dist ((subInProof_30 e (fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y X)
          ((subInProof_30 e (fun α => (J₂ α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y X) := dist_triangle_right _ _ _
    _ ≤ (sc.T ^ c₁)⁻¹ / 2 + (sc.T ^ c₁)⁻¹ / 2 := add_le_add (h1 X hX) (h2 X hX)
    _ = (sc.T ^ c₁)⁻¹ := by ring

end ArtinLSeries.BoxTileEstimates.BoxMeasureTheoryTheory

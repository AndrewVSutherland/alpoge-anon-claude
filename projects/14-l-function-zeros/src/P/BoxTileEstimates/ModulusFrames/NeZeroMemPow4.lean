module
public import P.BoxTileEstimates.ModulusFrames.ZModNeZero
public import P.BoxTileEstimates.TiledBoxFamilies.NeZeroFamZModCellData
public import P.BoxTileEstimates.ModulusFrames.HexDifNeg
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.BoxTileEstimates.ModulusFrames.NeZeroMembership
public import P.BoxTileEstimates.ModulusFrames.NeZeroMemPow2
public import P.BoxTileEstimates.ModulusFrames.DLeAdd

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.SqrtFrameTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries

theorem neZeroMemPow_2 (hH : NeZeroMeasurableConditionCondition) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : PairMemDomUpperData), ValuationSubringDistCondition w.A →
    ∀ (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (S z : ℝ), SubmoduleSubmoduleConditionCondition c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (q α) (a α)) (M : σ → ℕ), (∀ α, (q α : ℝ) * (g.β * sc.T) ^ c ≤ M α) →
      (∀ α, Real.log (M α) + z ≤ sc.T / 2) →
      (∀ α (Q : ℕ) [NeZero Q], M α ≤ Q → Q ≤ M α * q α → Nonempty (w.AtTopMeasureCondition sc Q (a α))) →
    ∀ (ch : Finset σ) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
      (∀ α ∈ ch, (5 : ℝ) ^ sc.n * sc.T ^ c ≤ q' α) → (∀ α ∈ ch, (q' α : ℝ) * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (ζ' : ∀ α, α ∈ ch → NeZeroFamZModCellData w sc (q' α) (a α)),
      (∀ α (h : α ∈ ch) (X : MixedSampleSpace → ZMod (q' α)), IsUniformLocal X →
        |radius ((ζ' α h).Y X) ^ 2 - rangeIoi sc.n (a α) (a α)| ≤ 1 / sc.T) →
    ∀ (y : FamImpl w (∀ k : σ × Fin N, ZMod (q k.1))) (R D o ε : ℝ),
      (∀ X : MixedSampleSpace → ∀ k : σ × Fin N, ZMod (q k.1), IsUniformLocal X → w.IsHomogeneousSubalgebraCondition (y.Y X) R D o ∧
        dist (y.Y X) (w.spanUniv_7 N J fun k ω => X ω k) ≤ ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) →
      1 ≤ R → R ≤ sc.T → 0 ≤ D → D ≤ g.β * sc.T → 0 ≤ o → o ≤ (S ^ 10)⁻¹ → 0 ≤ ε → ε ≤ 1 →
    ∀ (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), (m : ℝ) ≤ z → Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → ∑ j, Real.log (Q j) ≤ 2 * z → (∀ j, A j ⊆ ch) →
      (∀ j, ∀ X : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q k.1), IsUniformLocal (fun ω k => X k ω) →
        N * ∑ α ∈ A j, rangeIoi_8 sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 ≤
          w.rootInProof_3 (Q j) (w.spanUniv_7 N J X) (w.fderivBound N (expInProof_25 sc g) Ω (Q j) (A j) X)) →
    ∀ (submoduleInProof_35 : σ → ℕ) [∀ α, NeZero (submoduleInProof_35 α)], (∀ α ∈ ch, submoduleInProof_35 α = univFilter_6 Q A α) →
      (∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (submoduleInProof_35 α) P) →
      (∀ α ∈ ch, (submoduleInProof_35 α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (C : MixedSampleSpace → MatrixDimDimData N ch q submoduleInProof_35) (Z : MixedSampleSpace → finrankIdentityLowRange N ch q q'), IsUniformLocal (pairVariables C Z) →
      w.IsHomogeneousSubalgebraCondition (projFixedByStabilizer Z (pre N ch q q' submoduleInProof_35 y (S ^ 10).toNNReal C Z))
        (2 * R + S ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T)
        (D - N * ∑ j, Real.log (Q j) * ∑ α ∈ A j, rangeIoi_8 sc.n (a α) +
          ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z))
        (o + 2 / sc.T) := by
  obtain ⟨isAdicCompleteIdeal_2, hA⟩ := PiCongrRightApplyTilesTheory.neZeroMembership hH
  obtain ⟨cBImpl, hB⟩ := SqrtPosOneDivLeOneDivOfLeTheory.dLeAdd_2
  refine ⟨max isAdicCompleteIdeal_2 cBImpl, ?_⟩
  intro c hc w hw sc g S z hmid σ _ _ N a q Ω _ hfr J M hM1 hM2 hM3 ch q' _ hOneLeIffNeZeroIdentity_2 hLogBound_66 ζ' hζ' y R D o ε hy hR1
    hR2Impl hD1 hD2Impl hPrimrecSuccIdentity hPrimrecSuccIdentity_2 hSubMemPow hε2 m Q A hm hQ hLogLePow_11 hL hA' hprim submoduleInProof_35 _ hNBound_4 hcop hSubmoduleEqBy_3 C Z hAddLeZ_2
  by_cases hσ : Fintype.card σ = 0
  · exact EqEmptyOfIsEmptyCardEqZeroIffTheory.neZeroMemPow_4 c w hw sc g S z hmid σ N a q Ω hfr hσ J M hM1 hM2 hM3 ch q' hOneLeIffNeZeroIdentity_2 hLogBound_66 ζ'
      hζ' y R D o ε hy hR1 hR2Impl hD1 hD2Impl hPrimrecSuccIdentity hPrimrecSuccIdentity_2 hSubMemPow hε2 m Q A hm hQ hLogLePow_11 hL hA' hprim submoduleInProof_35 hNBound_4 hcop hSubmoduleEqBy_3 C Z hAddLeZ_2
  obtain ⟨R₁, D₁, hR₁, hR₁', hPowBound_73, hEraseIdxEqMemOfMemTake, hap⟩ := hA c (le_of_max_le_left hc) w hw sc g S z hmid σ N a q Ω hfr
    (Nat.pos_of_ne_zero hσ) J M hM1 hM2 hM3 ch q' hOneLeIffNeZeroIdentity_2 hLogBound_66 ζ' hζ' y R D o ε hy hR1 hR2Impl hD1 hD2Impl hPrimrecSuccIdentity hPrimrecSuccIdentity_2 hSubMemPow hε2
    m Q A hm hQ hLogLePow_11 hL hA' hprim submoduleInProof_35 hNBound_4 hcop hSubmoduleEqBy_3 C Z hAddLeZ_2
  have hS : (1 : ℝ) ≤ S := by linarith [hmid.hOneLeZ, hmid.mulLeDim]
  have hN : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hS) hfr.posCardLe
  have hcs : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hσ
  have monicInProof_38 : (1 : ℝ) ≤ ((Fintype.card σ * N : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have hP := hB c (le_of_max_le_right hc) w sc g S z hmid ((Fintype.card σ * N : ℕ) : ℝ) monicInProof_38 Z hAddLeZ_2.snd _ R₁ D₁ _ hap hR₁ hPowBound_73
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : 1 / (2 * sc.T) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hidImpl : ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 9 / z) + ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z =
      ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z) := by
    ring
  refine ZeroFreeHalfPlane.PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono _ hP ?_ ?_ (le_of_eq (by ring))
  · linarith
  · linarith

end ArtinLSeries.SqrtFrameTheory

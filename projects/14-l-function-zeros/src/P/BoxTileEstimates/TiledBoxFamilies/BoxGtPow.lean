module

public import P.BoxTileEstimates.TiledBoxFamilies.SubmoduleZMod2
public import P.BoxTileEstimates.TiledBoxFamilies.NeZeroFamZModCellData
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.BoxTileEstimates.TiledBoxFamilies.PrimePrimeLogPosTilesData
public import P.BoxTileEstimates.RationalApproximation.SpanGePow
public import P.ResidueBoxProfiles.RationalPointProperty.DistEqCone
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.MatrixEqZero

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.BoxMeasureTheoryTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates

theorem spanIdentity_139 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Pl rInProof_4 σ : Type} [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
    {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] (J : ∀ α, FamImpl w (ZMod (Q α))) (u : ℤ)
    (B' : MixedSampleSpace → Box Q) (Z : MixedSampleSpace → Box N) (h : IsUniformLocal (pairVariables B' Z)) :
    (subInProof_30 e J u N).Y Z = projFixedByStabilizer Z (boxSum Finset.univ (fun α => (J α).Y fun o => e.mvPolynomialDvdAeval u (zMod_2 (B' o) (Z o)) α) ⊞₂
      (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry B') := by
  unfold subInProof_30
  rw [FamImpl.projIdentity_3 _ B' Z h]
  rfl

theorem boxGtPow_2 (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ Z : MixedSampleSpace → Box N, IsUniformLocal Z →
        w.IsHomogeneousSubalgebraCondition ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y Z) (sc.G ^ 5) (sc.G ^ 5) (sc.T ^ c₁)⁻¹ := by
  refine ⟨3 * c₁ + 30, ?_⟩
  intro c hc w sc g hR hG Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ H hsetImpl J u _ Z hZImpl
  have hT : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : 1 ≤ sc.T := by linarith
  have hβ : sc.T ^ c ≤ g.β := hR.2.2.2.1
  have hAddBound_15 : 1 ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hβ
  have isPreconnectedInProof_12 : sc.T ^ c ≤ sc.G :=
    (pow_le_pow_left₀ (by linarith) (by nlinarith) c).trans hG
  have hPG : (sc.T ^ c₁) ^ 3 * sc.T ^ 30 ≤ sc.G := by
    refine le_trans (le_of_eq ?_) ((pow_le_pow_right₀ coefficientNormInProof hc).trans isPreconnectedInProof_12)
    rw [← pow_mul, ← pow_add]
    ring_nf
  have he : sc.e ≤ (sc.T ^ c₁ * sc.T ^ 2)⁻¹ := by
    refine hR.1.1.trans (inv_anti₀ (by positivity) ?_)
    rw [← pow_add]
    exact pow_le_pow_right₀ coefficientNormInProof (by omega)
  have hK : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine hsetImpl.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  obtain ⟨B', hB', hi⟩ := ArithmeticProofFramework.ResidueGeometry.isRatLeSqrt (Box Q) hZImpl.1
  have hBZ : IsUniformLocal (pairVariables B' Z) := indepIff.2 ⟨hB', hZImpl, hi⟩
  have hV : IsUniformLocal fun o => zMod_2 (B' o) (Z o) :=
    FamilyOperations.comapGt (boxGtZMod (Q := Q) (N := N)) _ hBZ
  have hW : IsUniformLocal fun o => e.mvPolynomialDvdAeval u (zMod_2 (B' o) (Z o)) :=
    FamilyOperations.comapGt (e.submoduleCondition_3 u) _ hV
  have hX : ∀ α, IsUniformLocal fun o => e.mvPolynomialDvdAeval u (zMod_2 (B' o) (Z o)) α := fun α =>
    volumeIco (X := fun α o => e.mvPolynomialDvdAeval u (zMod_2 (B' o) (Z o)) α) hW α
  have hH : ArithmeticProofFramework.ResidueGeometry.H B' ≤ sc.T ^ 2 := by
    rw [logIdentity_4 hB', Fintype.card_pi]
    simp only [ZMod.card]
    rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
    calc ∑ α, Real.log (Q α : ℝ) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hsetImpl.hLogBound_3 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
      _ ≤ sc.T ^ 2 := by nlinarith
  rw [spanIdentity_139 e _ u B' Z hBZ]
  exact LeSqrtOfSqLeOneDivLeOneDivOfLeTheory.spanGePow w _ B' Z hB'.1 hZImpl.1 hT (one_le_pow₀ coefficientNormInProof) hPG hK hH he
    (fun α => (J α).toNeZeroSubmoduleZModDigitsData.mean _ (hX α)) (fun α => (J α).toNeZeroSubmoduleZModDigitsData.approx _ (hX α))

end ArtinLSeries.BoxTileEstimates.BoxMeasureTheoryTheory

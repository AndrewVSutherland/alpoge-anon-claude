module
public import P.BoxTileEstimates.ModulusFrames.ZModNeZero
public import P.BoxTileEstimates.TiledBoxFamilies.NeZeroFamZModCellData
public import P.BoxTileEstimates.ModulusFrames.HexDifNeg
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.BoxTileEstimates.ModulusFrames.OneLeLog
public import P.BoxTileEstimates.ModulusFrames.SubmoduleIdentity
public import P.BoxTileEstimates.ModulusFrames.ParWidthFactorialBoundTestData
public import P.BoxTileEstimates.ModulusFrames.CardBound
public import P.BoxTileEstimates.ModulusFrames.NeZeroMemPow3
public import P.BoxTileEstimates.ModulusFrames.ZModGtX
public import P.BoxTileEstimates.ModulusFrames.EvalTaylor
public import P.BoxTileEstimates.ModulusFrames.FderivBoundIdentity
public import P.ResidueBoxFamilies.OrderReduction.MvPolynomialLeSqrt
public import P.ResidueGeometry.ResidueApproximation.ZModInr
public import P.GaloisPrimeEstimates.DigitExpansions.UnfoldEqOrLtLe
public import P.GaloisPrimeEstimates.DigitExpansions.IsRatLePrimes
public import P.GaloisReductionEstimates.RationalBoxSums.MoveHx

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.SqrtFrameTheory.PiCongrRightApplyTilesTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries

theorem zModSubmoduleGt_2 {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {q q' submoduleInProof_35 : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (submoduleInProof_35 α)] [∀ α, NeZero (q' α)] (ch : Finset σ)
    (X₁ : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q k.1)) (E : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (submoduleInProof_35 k.1))
    (X' : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q' k.1)) (hU : IsUniformLocal (fun ω k => (X₁ k ω, E k ω, X' k ω))) :
    IsUniformLocal (fun ω k => submoduleZMod_41 ch X₁ E X' k ω) := by
  let h : ∀ k : σ × Fin N, ZMod (submoduleInProof_35 k.1) × ZMod (q' k.1) → ZMod (q k.1) := fun k b =>
    if k.1 ∈ ch then (b.1.val : ZMod (q k.1)) + ((submoduleInProof_35 k.1 * b.2.val : ℕ) : ZMod (q k.1)) else 0
  let sh : ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (submoduleInProof_35 k.1) × ZMod (q' k.1) ≃
      ZMod (q k.1) × ZMod (submoduleInProof_35 k.1) × ZMod (q' k.1) := fun k =>
    { toFun := fun p => (p.1 + h k p.2, p.2)
      invFun := fun p => (p.1 - h k p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h1 := ArithmeticProofFramework.Ultralimits.NatCastModDivLtOfLtMulTheory.submoduleIndep hU (Equiv.piCongrRight sh)
  have h2 : (fun ω => (Equiv.piCongrRight sh) (fun k => (X₁ k ω, E k ω, X' k ω))) =
      fun ω k => (submoduleZMod_41 ch X₁ E X' k ω, (E k ω, X' k ω)) := by
    funext ω k
    simp only [Equiv.piCongrRight_apply, sh, h, Equiv.coe_fn_mk, submoduleZMod_41]
    by_cases hk : k.1 ∈ ch <;> simp [hk, add_assoc]
  rw [h2] at h1
  exact submoduleIndepEquivGt h1

theorem valueNonneg_319 (n : ℕ) (a : ℕ → ℝ → ℝ≥0) : 0 ≤ rangeIoi_8 n a :=
  Finset.sum_nonneg fun _ _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun _ _ => NNReal.coe_nonneg _

theorem neZeroMembership (hH : NeZeroMeasurableConditionCondition) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : PairMemDomUpperData), ValuationSubringDistCondition w.A →
    ∀ (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (S z : ℝ), SubmoduleSubmoduleConditionCondition c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω → 0 < Fintype.card σ →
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
      ∃ R₁ D₁ : ℝ, R₁ ≤ 4 * sc.T ^ 2 ∧
        R₁ + 1 ≤ 2 * R + S ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T ∧
        D₁ ≤ 2 * g.β * sc.T ∧
        D₁ ≤ D - N * ∑ j, Real.log (Q j) * ∑ α ∈ A j, rangeIoi_8 sc.n (a α) +
          ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 9 / z) ∧
        w.IsHomogeneousSubalgebraCondition (pre N ch q q' submoduleInProof_35 y (S ^ 10).toNNReal C Z) R₁ D₁ (o + 1 / sc.T) := by
  obtain ⟨IsDomainHenselianLocalRingCondition, extInProof_5, weierstrassPInProof_14⟩ := oneLeLog_32
  obtain ⟨spanBoundSubmodule, hI⟩ := TilesCoeFnMkTheory.neZeroMemPow_3 hH
  obtain ⟨cBImpl, hB⟩ := PiCongrRightApplyCoeFnMkTheory.zModGtX hH
  obtain ⟨cN, hquotInProof_2⟩ := OneLeMulOfOneLeOfOneLeSqrtTheory.sqrtBound_25 IsDomainHenselianLocalRingCondition extInProof_5
  refine ⟨max (max (max spanBoundSubmodule cBImpl) cN) 2, ?_⟩
  intro c hc w hw sc g S z hmid σ _ _ N a q Ω _ hfr hσ J M hM1 hM2 hM3 ch q' _ hOneLeIffNeZeroIdentity_2 hLogBound_66 ζ' hζ' y R D o ε hy
    hR1 hR2Impl hD1 hD2Impl hPrimrecSuccIdentity hPrimrecSuccIdentity_2 hSubMemPow hε2 m Q A hm hQ hLogLePow_11 hL hA' hprim submoduleInProof_35 _ hNBound_4 hcop hSubmoduleEqBy_3 C Z hAddLeZ_2
  have hCIdentity_3 : spanBoundSubmodule ≤ c := by omega
  have hCBound_2 : cBImpl ≤ c := by omega
  have cardInProof_126 : cN ≤ c := by omega
  have hc2Impl : 2 ≤ c := by omega
  have hz : (100 : ℝ) ≤ z := hmid.hOneLeZ
  have hS1 : (1 : ℝ) ≤ S := by linarith [hmid.mulLeDim]
  have hPowEqLeTrans_10 : (1 : ℝ) ≤ S ^ 10 := one_le_pow₀ hS1
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hN1 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hS1) hfr.posCardLe
  have hcs : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hσ
  have hMc : (1 : ℝ) ≤ ((Fintype.card σ * N : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have hCardIdentity_130 : (1 : ℝ) ≤ 3 * z * ((Fintype.card σ * N : ℕ) : ℝ) := by nlinarith
  have hSqrtEqBy_35 : (1 : ℝ) ≤ Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) := by
    have := Real.sqrt_le_sqrt hCardIdentity_130
    rwa [Real.sqrt_one] at this
  have hρ : ((S ^ 10).toNNReal : ℝ) = S ^ 10 := Real.coe_toNNReal _ (by positivity)
  have hExpEqBy_69 : 0 ≤ expInProof_25 sc g := by
    unfold expInProof_25
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) g.hValuePos.le) (Real.exp_pos _).le
  have ht : ((expInProof_25 sc g).toNNReal : ℝ) = expInProof_25 sc g := Real.coe_toNNReal _ hExpEqBy_69
  obtain ⟨X₁, E, X', hU, hrm, -, -, -⟩ := zModIdentity_25 N ch q q' submoduleInProof_35 w C Z hAddLeZ_2
  have hXv : IsUniformLocal (fun ω k => onePointSubfield_5 N ch q q' submoduleInProof_35 (C ω, Z ω) k) := by
    have e : (fun ω k => onePointSubfield_5 N ch q q' submoduleInProof_35 (C ω, Z ω) k) = fun ω k => submoduleZMod_41 ch X₁ E X' k ω := by
      funext ω k
      exact hrm k ω
    rw [e]
    exact zModSubmoduleGt_2 ch X₁ E X' hU
  obtain ⟨hyA, distInProof_13⟩ := hy _ hXv
  have hC : IsUniformLocal C := hAddLeZ_2.computableGt
  have scaleInProof_6 : ArithmeticProofFramework.ResidueGeometry.H C ≤ 3 * z * ((Fintype.card σ * N : ℕ) : ℝ) :=
    CardSubtypeLeCardPiTheory.cardBound_137 N ch q submoduleInProof_35 (by linarith) hfr.hCardBound Q A hNBound_4 hL C hC
  have hnx : radius (entropyFiltration w.A.toGaussianGeometry C) ^ 2 ≤ 3 * z * ((Fintype.card σ * N : ℕ) : ℝ) := by
    rw [radius_sq_entropyFiltration_eq_entropy hC.1]
    exact scaleInProof_6
  have hSqrtIdentity_3 : radius (entropyFiltration w.A.toGaussianGeometry C) ≤ Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) :=
    (le_abs_self _).trans (Real.abs_le_sqrt hnx)
  have h4 : (1 : ℝ) ≤ 4 * sc.T * S ^ 10 := by nlinarith
  have hδ1 : 1 / (4 * sc.T * S ^ 10) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact h4
  obtain ⟨yr, hyr, hdr, -⟩ := isRatLePrimes w.bGt hC.1 hSqrtEqBy_35 (by positivity) hδ1
    (by rw [Real.sq_sqrt (by linarith)]; exact scaleInProof_6)
  have toSInProof : w.IsHomogeneousSubalgebraCondition ((S ^ 10).toNNReal • entropyFiltration w.A.toGaussianGeometry C)
      (OneLeMulOfOneLeOfOneLeSqrtTheory.sqrtLog_6 sc.T S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)))
      (OneLeMulOfOneLeOfOneLeSqrtTheory.sqrtInProof_18 S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ))) (1 / (4 * sc.T)) := by
    have h0 : w.IsHomogeneousSubalgebraCondition ((S ^ 10).toNNReal • entropyFiltration w.A.toGaussianGeometry C)
        (((S ^ 10).toNNReal : ℝ) * (20 * Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) *
          (1 + Real.log (Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) / (1 / (4 * sc.T * S ^ 10))))))
        (((S ^ 10).toNNReal : ℝ) * (2000 * (Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) + 1)))
        (((S ^ 10).toNNReal : ℝ) * (1 / (4 * sc.T * S ^ 10))) :=
      ⟨(S ^ 10).toNNReal • yr, IsRat.smul w.bGt hyr _, by
        rw [RadialMetricAction.distIdentity]
        exact mul_le_mul_of_nonneg_left hdr (NNReal.coe_nonneg _)⟩
    refine ZeroFreeHalfPlane.PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono _ h0 ?_ ?_ ?_
    · rw [hρ]
      exact le_of_eq rfl
    · rw [hρ]
      exact le_of_eq rfl
    · rw [hρ]
      apply le_of_eq
      field_simp
  have hCardEqBy_55 : (1 : ℝ) ≤ OneLeMulOfOneLeOfOneLeSqrtTheory.sqrtLog_6 sc.T S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) := by
    unfold OneLeMulOfOneLeOfOneLeSqrtTheory.sqrtLog_6
    have hargImpl : (1 : ℝ) ≤ Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) / (1 / (4 * sc.T * S ^ 10)) := by
      rw [one_div, div_inv_eq_mul]
      exact one_le_mul_of_one_le_of_one_le hSqrtEqBy_35 h4
    have hl := Real.log_nonneg hargImpl
    have h1 := mul_le_mul hSqrtEqBy_35 (by linarith : (1 : ℝ) ≤ 1 + Real.log
      (Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) / (1 / (4 * sc.T * S ^ 10)))) zero_le_one (by positivity)
    have h2 : (1 : ℝ) ≤ 20 * Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) *
        (1 + Real.log (Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) / (1 / (4 * sc.T * S ^ 10)))) := by
      linarith
    exact one_le_mul_of_one_le_of_one_le hPowEqLeTrans_10 h2
  have algebraMapInProof_148 : (1 : ℝ≥0) ≤ (S ^ 10).toNNReal := by
    have : (1 : ℝ) ≤ ((S ^ 10).toNNReal : ℝ) := by rw [hρ]; exact hPowEqLeTrans_10
    exact_mod_cast this
  have hInlLogIdentity : o ≤ 1 := hPrimrecSuccIdentity_2.trans (inv_le_one_of_one_le₀ hPowEqLeTrans_10)
  have isIntegralInProof_182 := weierstrassPInProof_14 w (y.Y fun ω k => onePointSubfield_5 N ch q q' submoduleInProof_35 (C ω, Z ω) k) (entropyFiltration w.A.toGaussianGeometry C) R D o
    (3 * z * ((Fintype.card σ * N : ℕ) : ℝ))
    (OneLeMulOfOneLeOfOneLeSqrtTheory.sqrtLog_6 sc.T S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)))
    (OneLeMulOfOneLeOfOneLeSqrtTheory.sqrtInProof_18 S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ))) sc.T (S ^ 10).toNNReal
    (expInProof_25 sc g).toNNReal (Finset.univ.image Q)
    (fun P => w.rootInProof_3 P (y.Y fun ω k => onePointSubfield_5 N ch q q' submoduleInProof_35 (C ω, Z ω) k)
      ((expInProof_25 sc g).toNNReal • entropyFiltration w.A.toGaussianGeometry C))
    (y.mean _ hXv) hyA (setoidKer_2 hC.1) hnx toSInProof hR1 hCardIdentity_130 hCardEqBy_55
    (by unfold OneLeMulOfOneLeOfOneLeSqrtTheory.sqrtInProof_18; positivity) hT hPrimrecSuccIdentity hInlLogIdentity algebraMapInProof_148 (fun P _ => le_rfl)
  have hUnivEqLog : ∑ P ∈ Finset.univ.image Q, Real.log P = ∑ j, Real.log (Q j) :=
    Finset.sum_image fun i _ j _ h => hQ h
  have hRangeEqInfinitePlace : ∑ P ∈ Finset.univ.image Q, Real.log P * w.rootInProof_3 P (y.Y fun ω k => onePointSubfield_5 N ch q q' submoduleInProof_35 (C ω, Z ω) k)
        ((expInProof_25 sc g).toNNReal • entropyFiltration w.A.toGaussianGeometry C) =
      ∑ j, Real.log (Q j) * w.rootInProof_3 (Q j) (y.Y fun ω k => onePointSubfield_5 N ch q q' submoduleInProof_35 (C ω, Z ω) k)
        ((expInProof_25 sc g).toNNReal • entropyFiltration w.A.toGaussianGeometry C) :=
    Finset.sum_image fun i _ j _ h => hQ h
  have hLogLePow_12 : ∀ j, 0 ≤ Real.log (Q j) := fun j => Real.log_nonneg (by
    have := (Q j).prop.two_le
    exact_mod_cast (by omega : 1 ≤ (Q j : ℕ)))
  have hBj := hB c hCBound_2 w hw sc g S z hmid σ N a q Ω hfr J ch q' m Q A hQ hLogLePow_11 hA' hprim submoduleInProof_35 hNBound_4 hSubmoduleEqBy_3 C Z hAddLeZ_2
    (y.Y fun ω k => onePointSubfield_5 N ch q q' submoduleInProof_35 (C ω, Z ω) k) ε (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) hSubMemPow distInProof_13 hnx
  have hLogMembership : N * ∑ j, Real.log (Q j) * ∑ α ∈ A j, rangeIoi_8 sc.n (a α) -
      (∑ j, Real.log (Q j)) * (2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 +
        ((Fintype.card σ * N : ℕ) : ℝ) * g.β / S ^ 2 + ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) *
        expInProof_25 sc g * Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ))) ≤
      ∑ j, Real.log (Q j) * w.rootInProof_3 (Q j) (y.Y fun ω k => onePointSubfield_5 N ch q q' submoduleInProof_35 (C ω, Z ω) k)
        ((expInProof_25 sc g).toNNReal • entropyFiltration w.A.toGaussianGeometry C) := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have := mul_le_mul_of_nonneg_left (hBj j) (hLogLePow_12 j)
    linarith
  have hIp := hI c hCIdentity_3 w hw sc g S z hmid σ N a q Ω hfr J M hM1 hM2 hM3 ch q' hOneLeIffNeZeroIdentity_2 hLogBound_66 ζ' hζ' m Q A hm hQ hLogLePow_11 hL
    hA' submoduleInProof_35 hNBound_4 hcop hSubmoduleEqBy_3 C Z hAddLeZ_2
  have hSqrtBound_5 : conePairing (y.Y fun ω k => onePointSubfield_5 N ch q q' submoduleInProof_35 (C ω, Z ω) k) (entropyFiltration w.A.toGaussianGeometry C) ≤
      100 * ((Fintype.card σ * N : ℕ) : ℝ) / Real.sqrt sc.T + ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) *
        Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) := by
    have hd := ArithmeticProofFramework.RadialMetricAction.matrixLeDist (entropyFiltration w.A.toGaussianGeometry C) (y.Y fun ω k => onePointSubfield_5 N ch q q' submoduleInProof_35 (C ω, Z ω) k)
      (w.spanUniv_7 N J fun k ω => onePointSubfield_5 N ch q q' submoduleInProof_35 (C ω, Z ω) k)
    rw [matrixIdentity (entropyFiltration w.A.toGaussianGeometry C), matrixIdentity (entropyFiltration w.A.toGaussianGeometry C)] at hd
    have hm := mul_le_mul hSqrtIdentity_3 distInProof_13 dist_nonneg (Real.sqrt_nonneg _)
    linarith
  have hAdjoinMembership_2 : (sc.n : ℝ) * (g.K * g.η) ≤ z := by
    have h1 := Real.add_one_le_exp (g.K * g.η)
    have h2 : g.K * g.η ≤ 1 := by linarith [hmid.expBound_4]
    calc (sc.n : ℝ) * (g.K * g.η) ≤ sc.n * 1 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ ≤ z := by linarith [hmid.addBound_6]
  have he : 100 * sc.e * sc.T ≤ 1 := by
    have h1 : sc.e ≤ (sc.T ^ 2)⁻¹ :=
      hmid.logBound.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof hc2Impl))
    calc 100 * sc.e * sc.T ≤ 100 * (sc.T ^ 2)⁻¹ * sc.T := by gcongr
      _ = 100 / sc.T := by field_simp
      _ ≤ 1 := by rw [div_le_one (by linarith)]; exact hT
  have hArtinLSeriesIdentity_3 := ArtinLSeries.MeanDisjointFilterTheory.DisjointFilterToNNRealZeroTheory.cardBound_17 w (fun k : σ × Fin N => J k.1) (fun k => hfr.tiles k.1) hAdjoinMembership_2 he
    (fun k ω => onePointSubfield_5 N ch q q' submoduleInProof_35 (C ω, Z ω) k) hXv
  rw [Fintype.card_prod, Fintype.card_fin] at hArtinLSeriesIdentity_3
  have hSqrtBound_2 : radius (y.Y fun ω k => onePointSubfield_5 N ch q q' submoduleInProof_35 (C ω, Z ω) k) ≤
      Real.sqrt (((Fintype.card σ * N : ℕ) : ℝ) * (z + 1)) + ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by
    have h1 := ArtinLSeries.BoxShearEstimates.SqrtEqZeroNodesTheory.distBound_74 (y.Y fun ω k => onePointSubfield_5 N ch q q' submoduleInProof_35 (C ω, Z ω) k)
      (w.spanUniv_7 N J fun k ω => onePointSubfield_5 N ch q q' submoduleInProof_35 (C ω, Z ω) k)
    have h2 : radius (w.spanUniv_7 N J fun k ω => onePointSubfield_5 N ch q q' submoduleInProof_35 (C ω, Z ω) k) ≤
        Real.sqrt (((Fintype.card σ * N : ℕ) : ℝ) * (z + 1)) := by
      exact hArtinLSeriesIdentity_3
    linarith
  obtain ⟨matroidInProof_2, hRS, hLogInProof_16, hDt⟩ := hquotInProof_2 c cardInProof_126 sc g S z hmid σ N a q Ω hfr hσ R D o ε (∑ j, Real.log (Q j))
    (N * ∑ j, Real.log (Q j) * ∑ α ∈ A j, rangeIoi_8 sc.n (a α))
    (conePairing (y.Y fun ω k => onePointSubfield_5 N ch q q' submoduleInProof_35 (C ω, Z ω) k) (entropyFiltration w.A.toGaussianGeometry C))
    (radius (y.Y fun ω k => onePointSubfield_5 N ch q q' submoduleInProof_35 (C ω, Z ω) k)) hR1 hR2Impl hD1 hD2Impl hPrimrecSuccIdentity hPrimrecSuccIdentity_2 hSubMemPow hε2
    (Finset.sum_nonneg fun j _ => hLogLePow_12 j) hL
    (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ =>
      mul_nonneg (hLogLePow_12 j) (Finset.sum_nonneg fun α _ => valueNonneg_319 _ _)))
    hSqrtBound_5 (RadialMetricAction.valueNonneg _) hSqrtBound_2
  refine ⟨_, _, matroidInProof_2, hRS, hLogInProof_16, hDt, ?_⟩
  refine ZeroFreeHalfPlane.PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono _ isIntegralInProof_182 le_rfl ?_ le_rfl
  rw [hUnivEqLog, hRangeEqInfinitePlace, hρ, ht]
  unfold OneLeMulOfOneLeOfOneLeSqrtTheory.evalTaylor
  linarith [hLogMembership]

end ArtinLSeries.SqrtFrameTheory.PiCongrRightApplyTilesTheory

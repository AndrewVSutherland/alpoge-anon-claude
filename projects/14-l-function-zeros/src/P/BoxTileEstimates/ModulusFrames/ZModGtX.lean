module
public import P.BoxTileEstimates.ModulusFrames.ZModNeZero
public import P.BoxTileEstimates.TiledBoxFamilies.NeZeroFamZModCellData
public import P.BoxTileEstimates.ModulusFrames.HexDifNeg
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.BoxTileEstimates.ModulusFrames.OneLeLog
public import P.BoxTileEstimates.ModulusFrames.SubmoduleIdentity
public import P.BoxTileEstimates.ModulusFrames.ParWidthFactorialBoundTestData
public import P.GaloisReductionEstimates.RationalPointHeights.PolynomialMvPolynomial
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.MatrixEqZero
public import P.GaloisPrimeEstimates.DigitExpansions.UnfoldEqOrLtLe
public import P.ResidueGeometry.ResidueApproximation.ZModInr
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.SqrtFrameTheory.PiCongrRightApplyCoeFnMkTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries

private theorem zModSubmoduleGt {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {q q' submoduleInProof_35 : σ → ℕ}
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

theorem zModGtX (hH : NeZeroMeasurableConditionCondition) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : PairMemDomUpperData), ValuationSubringDistCondition w.A →
    ∀ (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (S z : ℝ), SubmoduleSubmoduleConditionCondition c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (q α) (a α)) (ch : Finset σ) (q' : σ → ℕ) [∀ α, NeZero (q' α)]
      (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → (∀ j, A j ⊆ ch) →
      (∀ j, ∀ X : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q k.1), IsUniformLocal (fun ω k => X k ω) →
        N * ∑ α ∈ A j, rangeIoi_8 sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 ≤
          w.rootInProof_3 (Q j) (w.spanUniv_7 N J X) (w.fderivBound N (expInProof_25 sc g) Ω (Q j) (A j) X)) →
    ∀ (submoduleInProof_35 : σ → ℕ) [∀ α, NeZero (submoduleInProof_35 α)], (∀ α ∈ ch, submoduleInProof_35 α = univFilter_6 Q A α) →
      (∀ α ∈ ch, (submoduleInProof_35 α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (C : MixedSampleSpace → MatrixDimDimData N ch q submoduleInProof_35) (Z : MixedSampleSpace → finrankIdentityLowRange N ch q q'), IsUniformLocal (pairVariables C Z) →
    ∀ (y₀ : w.A.M.F) (ε Hx : ℝ), 0 ≤ ε →
      dist y₀ (w.spanUniv_7 N J fun k ω => onePointSubfield_5 N ch q q' submoduleInProof_35 (C ω, Z ω) k) ≤
        ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) →
      radius (entropyFiltration w.A.toGaussianGeometry C) ^ 2 ≤ Hx →
    ∀ j, N * ∑ α ∈ A j, rangeIoi_8 sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 -
        ((Fintype.card σ * N : ℕ) : ℝ) * g.β / S ^ 2 -
        ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * expInProof_25 sc g * Real.sqrt Hx ≤
      w.rootInProof_3 (Q j) y₀ ((expInProof_25 sc g).toNNReal • entropyFiltration w.A.toGaussianGeometry C) := by
  obtain ⟨c₀, hR⟩ := submoduleIdentity_120 hH
  refine ⟨c₀, ?_⟩
  intro c hc w hw sc g S z separableInProof_20 σ _ _ N a q Ω _ hLinearIndependentGt J ch q' _ m Q A hQ hLogLePow_11 hA hyp submoduleInProof_35 _ hNBound_4 hLogBound_45 C Z hAddLeZ_2 y₀ ε Hx
    hε hy₀ hAevalIdentity_5 j
  obtain ⟨X₁, E, X', hU, hrm, logHeightInProof_10, -, -⟩ := SqrtFrameTheory.zModIdentity_25 N ch q q' submoduleInProof_35 w C Z hAddLeZ_2
  have hUV : IsUniformLocal (fun ω k => submoduleZMod_41 ch X₁ E X' k ω) := zModSubmoduleGt ch X₁ E X' hU
  have h1 := hyp j (submoduleZMod_41 ch X₁ E X') hUV
  have h2 := hR c hc w hw sc g S z separableInProof_20 σ N a q Ω hLinearIndependentGt J ch q' submoduleInProof_35 m Q A hQ hLogLePow_11 hA hNBound_4 hLogBound_45 X₁ E X' hU j
  rw [← logHeightInProof_10] at h2
  have hArtinLSeriesIdentity_3 : w.spanUniv_7 N J (fun k ω => onePointSubfield_5 N ch q q' submoduleInProof_35 (C ω, Z ω) k) = w.spanUniv_7 N J (submoduleZMod_41 ch X₁ E X') := by
    congr 1; funext k ω; exact hrm k ω
  rw [hArtinLSeriesIdentity_3] at hy₀
  set y := w.spanUniv_7 N J (submoduleZMod_41 ch X₁ E X') with hy
  set t : ℝ := expInProof_25 sc g with ht
  set x := t.toNNReal • entropyFiltration w.A.toGaussianGeometry C with hx
  have ht0Impl : 0 ≤ t := by
    rw [ht]; unfold expInProof_25
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) g.hValuePos.le) (Real.exp_pos _).le
  have hxm : x.firstMoment = 0 := by
    rw [hx, L2Filtration.mulIdentity_2, valueEqZero_44 w.A.toGaussianGeometry (ExportDependsOnTheory.submoduleSubmoduleHA hAddLeZ_2).1, mul_zero]
  have key := ((w.A.pl (Q j)).integralIdentityIdentity y y₀).2.2.2.2 ((w.A.pl (Q j)).isUnitIffEval x) L2Point.o
    ((w.A.pl (Q j)).integralIdentityIdentity x x).2.1 (w.A.pl (Q j)).integralIdentityEqZero
  simp only [(w.A.pl (Q j)).valueEqZero_16, sub_zero] at key
  rw [(w.A.pl (Q j)).distIdentity_5, xIdentity_3 hxm] at key
  have hc' : dist y.shiftByNegFirstMoment y₀.shiftByNegFirstMoment ≤ dist y y₀ := L2Filtration.distBound_2 (subEqOne w.A) y y₀
  have hAddBound_16 : radius (entropyFiltration w.A.toGaussianGeometry C) ≤ Real.sqrt Hx := by
    have := Real.abs_le_sqrt hAevalIdentity_5
    rwa [abs_of_nonneg (RadialMetricAction.valueNonneg _)] at this
  have hnx : radius x = t * radius (entropyFiltration w.A.toGaussianGeometry C) := by
    rw [hx, RadialMetricAction.valuationIdentity_3, Real.coe_toNNReal _ ht0Impl]
  have hd : dist y y₀ ≤ ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by rw [dist_comm]; exact hy₀
  have hprodImpl : dist y.shiftByNegFirstMoment y₀.shiftByNegFirstMoment * radius x ≤
      ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * t * Real.sqrt Hx := by
    rw [hnx]
    calc dist y.shiftByNegFirstMoment y₀.shiftByNegFirstMoment * (t * radius (entropyFiltration w.A.toGaussianGeometry C))
        ≤ (ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) * (t * Real.sqrt Hx) :=
          mul_le_mul (hc'.trans hd) (mul_le_mul_of_nonneg_left hAddBound_16 ht0Impl)
            (mul_nonneg ht0Impl (RadialMetricAction.valueNonneg _)) (mul_nonneg hε (Real.sqrt_nonneg _))
      _ = ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * t * Real.sqrt Hx := by ring
  have hb : w.rootInProof_3 (Q j) y x - w.rootInProof_3 (Q j) y₀ x ≤
      ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * t * Real.sqrt Hx := by
    unfold PairMemDomUpperData.rootInProof_3
    exact (le_abs_self _).trans (key.trans hprodImpl)
  linarith

end ArtinLSeries.SqrtFrameTheory.PiCongrRightApplyCoeFnMkTheory

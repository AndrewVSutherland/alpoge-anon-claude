module

public import P.FrobeniusLocalAnalysis.IteratedBoxSums.MulPosCoeZero
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.ToNNRealUniv
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.ZMemRange
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixLePow
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ExpIdentityBound2
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.LogPos
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2.REqRLeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem encodeBoundGt {E : LocalResolutionData L} (F : E.LocalLogConditionRLeTopLeData) : IsUniformLocal fun ω (j : Fin F.S.r) => F.X.X' j ω :=
  IsUniformLocal.computableGt (F.X.matrixZModZModGt F.S.r le_rfl)

theorem leRflExpIdentityGt_3 {E : LocalResolutionData L} (F : E.LocalLogConditionRLeTopLeData) :
    IsUniformLocal fun ω (j : Fin F.S.r) => (Zd F j ω, F.X.U ω j) := by
  have h := F.X.matrixZModZModGt F.S.r le_rfl
  let e : ((i : Fin F.S.r) → expIdentity E.w.D (F.S.N i)) ×
      ((i : Fin (F.S.r + 1 - F.S.r)) → expIdentity E.w.D (F.S.N (F.S.r + (i : ℕ)))) × (Fin F.S.r → expIdentity E.w.D F.S.ForAllDataFrameCondition) ≃
      ((j : Fin F.S.r) → expIdentity E.w.D (F.S.N j) × expIdentity E.w.D F.S.ForAllDataFrameCondition) ×
        ((i : Fin (F.S.r + 1 - F.S.r)) → expIdentity E.w.D (F.S.N (F.S.r + (i : ℕ)))) :=
    { toFun := fun p => (fun j => (p.1 j - LocalImpl.ZeroEmodSubEmodTheory.expIdentity_12 (F.S.N j) (p.2.2 j), p.2.2 j), p.2.1)
      invFun := fun q => (fun j => (q.1 j).1 + LocalImpl.ZeroEmodSubEmodTheory.expIdentity_12 (F.S.N j) (q.1 j).2, q.2,
        fun j => (q.1 j).2)
      left_inv := fun p => by
        obtain ⟨a, b, c⟩ := p
        simp only [sub_add_cancel]
      right_inv := fun q => by
        obtain ⟨a, b⟩ := q
        refine Prod.ext (funext fun j => ?_) rfl
        simp }
  have h2 : IsUniformLocal (pairVariables (fun ω (j : Fin F.S.r) => (Zd F j ω, F.X.U ω j))
      (fun ω (i : Fin (F.S.r + 1 - F.S.r)) => F.X.X (F.S.r + i) ω)) :=
    ExportDependsOnTheory.submoduleIndep h e
  exact IsUniformLocal.computableGt h2

theorem aIdentity (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.LocalLogConditionRLeTopLeData,
    -(E.Z ^ k)⁻¹ ≤ conePairing (u₀ F) (hasStrictFDerivAtInProof F) := by
  intro k
  obtain ⟨c₀, hc₀⟩ := ArtinLSeries.LocalResolutionData.OfPredFalseMeasureRealEmptyTheory.MeasurableSetNNRealTheory.powBoundInProof_97 (L := L) (k + 2)
  refine ⟨max c₀ 3, fun E hE F => ?_⟩
  have distInProof_12 : E.SubringLamCondition c₀ := hE.mono (le_max_left _ _)
  have hcR : 3 ≤ E.matrixInProof_11 := (le_max_right _ _).trans hE.1
  have hc1 : 1 ≤ E.matrixInProof_11 := le_trans (by norm_num) hcR
  have hr := F.r_eq
  have hZImpl := E.hZBound
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) hZImpl
  have hZ0 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos hZ1
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := by linarith [E.sc.tEqLeSelfPowLe]
  have filterInProof_54 : 0 < E.g.β := E.g.hValuePos
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [LocalResolutionData.A, Real.coe_toNNReal _ (mul_nonneg filterInProof_54.le hZ0.le)]
  have hA0Impl : (0 : ℝ) < E.A := by rw [hA]; positivity
  have hm1 : 1 ≤ F.m' := F.hOneLeM.trans F.natAbsLeSubgroup
  have initInProof_2 : ∀ j, lamInProof E.w E.sc E.matrixInProof_11 E.B F.m' (F.e j) :=
    fun j => ⟨hm1, F.hLe_17, E.g, E.logBound, E.hMulLeB, REqIsGaloisTheory.REqIsGaloisTheory_3.subringInProof_47 F j⟩
  have hAdm : ∀ i : Fin F.S.r, IntegralIdentityLogCondition E.w E.sc F.m' (F.S.N i) := fun i => F.adm i (by have := i.isLt; omega)
  have hUX' : ∀ i : Fin F.S.r, IsUniformLocal (F.X.X' i) := fun i => (iffCardSubmoduleIndep.1 (encodeBoundGt F)).1 i
  have hCardEqCardLeUniv_2 : ∀ j : Fin F.S.r, IsUniformLocal (Zd F j) := fun j => IsUniformLocal.computableGt ((iffCardSubmoduleIndep.1 (leRflExpIdentityGt_3 F)).1 j)
  have hHZ : ∀ j : Fin F.S.r, H (Zd F j) ≤ E.sc.T ^ 2 := by
    intro j
    rw [(hCardEqCardLeUniv_2 j).H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    have h1 := (hAdm j).2
    have h2 : E.sc.T ≤ E.sc.T ^ 2 := le_self_pow₀ coefficientNormInProof (by norm_num)
    linarith
  have he0 : 0 < E.sc.e := E.sc.valuePos
  have hq0Impl : 0 ≤ E.sc.e * E.sc.T ^ 2 := by positivity
  have pairInProof_27 : ∀ i j : Fin F.S.r, -(E.sc.e * E.sc.T ^ 2) ≤
      conePairing (E.ℛ.fractionRingAlgebraMap (F.e i) (F.S.N i) (F.X.X' i)) (entropyFiltration E.w.W (Zd F j)) := fun i j =>
    ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.mulLeMatrix E.ℛ hc1 (initInProof_2 i) (hAdm i) (hUX' i) (hCardEqCardLeUniv_2 j).1 (hHZ j)
  have mulLeAdd : ∀ j : Fin F.S.r, -((F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤ conePairing (u₀ F) (entropyFiltration E.w.W (Zd F j)) := by
    intro j
    unfold u₀ LocalResolutionData.spanUniv
    rw [ArithmeticProofFramework.RadialMetricAction.matrixIdentity]
    refine le_trans ?_ (ArtinLSeries.LocalResolutionData.LimTendstoAtTopAntiData.matrixBound_30 Finset.univ _ _)
    calc -((F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2)) = ∑ _i : Fin F.S.r, -(E.sc.e * E.sc.T ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => by rw [ArithmeticProofFramework.RadialMetricAction.matrixIdentity]; exact pairInProof_27 i j
  have hq1Impl : 0 ≤ (F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2) := by positivity
  have hUnfoldIdentity : -((F.S.r : ℝ) * (E.g.β * E.Z * ((F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2)))) ≤
      conePairing (u₀ F) (spanUniv_12 F) := by
    unfold spanUniv_12
    refine le_trans ?_ (ArtinLSeries.LocalResolutionData.LimTendstoAtTopAntiData.matrixBound_30 Finset.univ _ _)
    simp only [ArithmeticProofFramework.RadialMetricAction.matrixIdentity_2]
    have htermImpl : ∀ j : Fin F.S.r, -(E.g.β * E.Z * ((F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2))) ≤
        ((F.σ j).toNNReal : ℝ) * conePairing (u₀ F) (entropyFiltration E.w.W (Zd F j)) := by
      intro j
      have hs0 : (0 : ℝ) ≤ (F.σ j).toNNReal := NNReal.coe_nonneg _
      have hs1 : ((F.σ j).toNNReal : ℝ) ≤ E.g.β * E.Z := by
        rw [Real.coe_toNNReal']
        exact max_le (F.hMulBound j) (by positivity)
      have p1 := mul_le_mul_of_nonneg_left (mulLeAdd j) hs0
      have p2 := mul_le_mul_of_nonneg_right hs1 hq1Impl
      linarith
    calc _ = ∑ _j : Fin F.S.r, -(E.g.β * E.Z * ((F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun j _ => htermImpl j
  have realInProof_42 : (F.S.r : ℝ) ≤ E.Z := by
    rw [hr]; exact le_trans (by exact_mod_cast F.r_le) F.realInProof_11
  have hEBound : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 2))⁻¹ := hc₀ E distInProof_12
  unfold hasStrictFDerivAtInProof
  rw [ArithmeticProofFramework.RadialMetricAction.matrixIdentity_2, NNReal.coe_inv]
  have h1 := mul_le_mul_of_nonneg_left hUnfoldIdentity (inv_nonneg.mpr hA0Impl.le)
  have hNeInProof : E.g.β * E.Z ≠ 0 := by positivity
  have e1 : (E.A : ℝ)⁻¹ * -((F.S.r : ℝ) * (E.g.β * E.Z * ((F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2)))) =
      -((F.S.r : ℝ) ^ 2 * (E.sc.e * E.sc.T ^ 2)) := by
    rw [hA]; field_simp
  have hr2Impl : (F.S.r : ℝ) ^ 2 ≤ E.Z ^ 2 := pow_le_pow_left₀ (by positivity) realInProof_42 2
  have h2 : (F.S.r : ℝ) ^ 2 * (E.sc.e * E.sc.T ^ 2) ≤ E.Z ^ 2 * (E.Z ^ (k + 2))⁻¹ :=
    mul_le_mul hr2Impl hEBound hq0Impl (by positivity)
  have e2 : E.Z ^ 2 * (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ := by
    rw [pow_add]; field_simp
  linarith

end ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2.REqRLeTheory

end

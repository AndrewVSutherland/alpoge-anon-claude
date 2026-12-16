module

public import P.FrobeniusLocalAnalysis.IteratedBoxSums.MulPosCoeZero
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.ZMemRange
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixLePow
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ExpIdentityBound2
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2.REqCoeToNNRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : LocalResolutionData L}

theorem leRflExpIdentityGt (F : E.LocalLogConditionRLeTopLeData) : IsUniformLocal fun ω (j : Fin F.S.r) => (Zd F j ω, F.X.U ω j) := by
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

theorem powBoundInProof_1386 (F : E.LocalLogConditionRLeTopLeData) (j : Fin F.S.r) : IsUniformLocal (Zd F j) ∧ H (Zd F j) ≤ E.sc.T ^ 2 := by
  have hCardEqCardLeUniv_2 : IsUniformLocal (Zd F j) := by
    let g : ((i : Fin F.S.r) → expIdentity E.w.D (F.S.N i) × expIdentity E.w.D F.S.ForAllDataFrameCondition) →+ expIdentity E.w.D (F.S.N j) :=
      (AddMonoidHom.fst _ _).comp
        (Pi.evalAddMonoidHom (fun i : Fin F.S.r => expIdentity E.w.D (F.S.N i) × expIdentity E.w.D F.S.ForAllDataFrameCondition) j)
    have hg : Function.Surjective g := fun y =>
      ⟨Pi.single (M := fun i : Fin F.S.r => expIdentity E.w.D (F.S.N i) × expIdentity E.w.D F.S.ForAllDataFrameCondition) j (y, 0), by
        show (Pi.single (M := fun i : Fin F.S.r => expIdentity E.w.D (F.S.N i) × expIdentity E.w.D F.S.ForAllDataFrameCondition) j (y, 0) j).1 = y
        rw [Pi.single_eq_same]⟩
    exact IsUniformLocal.comp (leRflExpIdentityGt F) (cardEqFintypeCardCardSubtype g hg)
  refine ⟨hCardEqCardLeUniv_2, ?_⟩
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hAdm : IntegralIdentityLogCondition E.w E.sc F.m' (F.S.N j) := F.adm j (by have h1 := j.isLt; have h2 := F.r_eq; omega)
  rw [IsUniformLocal.H hCardEqCardLeUniv_2]
  have hcard : Real.log (Fintype.card (expIdentity E.w.D (F.S.N j))) =
      (Fintype.card E.w.D : ℝ) * Real.log (F.S.N j) := by
    have : (Fintype.card (expIdentity E.w.D (F.S.N j)) : ℝ) = ((F.S.N j : ℕ) : ℝ) ^ Fintype.card E.w.D := by
      simp [expIdentity, Fintype.card_pi, ZMod.card]
    rw [this, Real.log_pow]
  rw [hcard]
  exact hAdm.2.trans (le_self_pow₀ coefficientNormInProof (by norm_num))

end ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2.REqCoeToNNRealTheory

namespace ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2.REqRLeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem valuationIdentity_5 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.LocalLogConditionRLeTopLeData,
    -(E.g.β * (E.Z ^ k)⁻¹) ≤ (E.A : ℝ) * conePairing F.B (hasStrictFDerivAtInProof F) := by
  intro k
  obtain ⟨c₀, hc₀⟩ := ArtinLSeries.LocalResolutionData.OfPredFalseMeasureRealEmptyTheory.MeasurableSetNNRealTheory.powBoundInProof_97 (L := L) (k + 2)
  refine ⟨max c₀ 3, fun E hE F => ?_⟩
  have distInProof_12 : E.SubringLamCondition c₀ := hE.mono (le_max_left _ _)
  have hcR : 3 ≤ E.matrixInProof_11 := (le_max_right _ _).trans hE.1
  have hZImpl := E.hZBound
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) hZImpl
  have hZ0 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos hZ1
  have filterInProof_54 : 0 < E.g.β := E.g.hValuePos
  have hClosedBallMembership : IsUniformLocal (F.X.X 0) := by
    have h := F.X.matrixZModZModGt 0 (Nat.zero_le _)
    let g : ((i : Fin 0) → expIdentity E.w.D (F.S.N i)) ×
        ((i : Fin (F.S.r + 1 - 0)) → expIdentity E.w.D (F.S.N (0 + (i : ℕ)))) × (Fin F.S.r → expIdentity E.w.D F.S.ForAllDataFrameCondition) →+
        expIdentity E.w.D (F.S.N 0) :=
      (Pi.evalAddMonoidHom (fun i : Fin (F.S.r + 1 - 0) => expIdentity E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩).comp
        ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _))
    have hg : Function.Surjective g := fun y =>
      ⟨(0, Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => expIdentity E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y, 0),
        by
          show Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => expIdentity E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y ⟨0, by omega⟩ = y
          exact Pi.single_eq_same _ _⟩
    exact IsUniformLocal.comp h (cardEqFintypeCardCardSubtype g hg)
  have hc1 : 1 ≤ E.matrixInProof_11 := le_trans (by omega) hcR
  have initInProof_2 : ArtinLSeries.lamInProof E.w E.sc E.matrixInProof_11 E.B F.m (E.coneAckMembershipNe F.v) :=
    ⟨F.topBound_2.1, F.topBound_2.2.1, E.g, E.logBound, E.hMulLeB, F.topBound_2.2.2.2.1⟩
  have hip : ∀ j : Fin F.S.r, -(E.sc.e * E.sc.T ^ 2) ≤ conePairing F.B (entropyFiltration E.w.W (REqIsGaloisTheory_2.Zd F j)) := fun j =>
    ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.mulLeMatrix E.ℛ hc1 initInProof_2 F.topBound_2.2.2.2.2 hClosedBallMembership (REqCoeToNNRealTheory.powBoundInProof_1386 F j).1.1
      (REqCoeToNNRealTheory.powBoundInProof_1386 F j).2
  have hEBound : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 2))⁻¹ := hc₀ E distInProof_12
  have hy0 : (0 : ℝ) ≤ (E.Z ^ (k + 2))⁻¹ := by positivity
  have htermImpl : ∀ j : Fin F.S.r, -(E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹) ≤
      ((F.σ j).toNNReal : ℝ) * conePairing F.B (entropyFiltration E.w.W (REqIsGaloisTheory_2.Zd F j)) := by
    intro j
    have hs0 : (0 : ℝ) ≤ (F.σ j).toNNReal := NNReal.coe_nonneg _
    have hs1 : ((F.σ j).toNNReal : ℝ) ≤ E.g.β * E.Z := by
      rw [Real.coe_toNNReal']
      exact max_le (F.hMulBound j) (by positivity)
    have hi := hip j
    have p1 := mul_nonneg hs0
      (by linarith : (0 : ℝ) ≤ conePairing F.B (entropyFiltration E.w.W (REqIsGaloisTheory_2.Zd F j)) + E.sc.e * E.sc.T ^ 2)
    have p2 := mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ (E.Z ^ (k + 2))⁻¹ - E.sc.e * E.sc.T ^ 2)
    have p3Impl := mul_nonneg (by linarith : (0 : ℝ) ≤ E.g.β * E.Z - (F.σ j).toNNReal) hy0
    nlinarith
  have hsum : -(E.g.β * (E.Z ^ k)⁻¹) ≤ conePairing F.B (REqIsGaloisTheory_2.spanUniv_12 F) := by
    unfold ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2.spanUniv_12
    refine le_trans ?_ (ArtinLSeries.LocalResolutionData.LimTendstoAtTopAntiData.matrixBound_30 Finset.univ _ F.B)
    simp only [ArithmeticProofFramework.RadialMetricAction.matrixIdentity_2]
    have hr : (F.S.r : ℝ) ≤ E.Z := by
      rw [F.r_eq]
      exact le_trans (by exact_mod_cast F.r_le) F.realInProof_11
    have hq : 0 ≤ E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹ := by positivity
    have e1 : E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹ * E.Z = E.g.β * (E.Z ^ k)⁻¹ := by
      rw [pow_add]
      field_simp
      try ring
    have hqr := mul_le_mul_of_nonneg_left hr hq
    calc -(E.g.β * (E.Z ^ k)⁻¹) ≤ ∑ _j : Fin F.S.r, -(E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg, neg_le_neg_iff]
          calc (F.S.r : ℝ) * (E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹)
              = E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹ * F.S.r := mul_comm _ _
            _ ≤ E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹ * E.Z := hqr
            _ = E.g.β * (E.Z ^ k)⁻¹ := e1
      _ ≤ _ := Finset.sum_le_sum fun j _ => htermImpl j
  have hA0Impl : (E.A : ℝ) ≠ 0 := by exact_mod_cast valueNeZero_210 E
  rw [hasStrictFDerivAtInProof]
  simp only [ArithmeticProofFramework.RadialMetricAction.matrixIdentity_2, NNReal.coe_inv]
  rw [← mul_assoc, mul_inv_cancel₀ hA0Impl, one_mul]
  exact hsum

end ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2.REqRLeTheory

end

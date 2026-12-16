module
public import P.GaloisReductionEstimates.LocalResidueTowers.ToNNReal
public import P.GaloisReductionEstimates.LocalResidueTowers.FinrankBoundGt
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixLePow
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.IsGaloisBigOperatorsTheory_2.IsGaloisMeasureTheoryTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace NumberFieldAbsoluteValueCondition

theorem mulBoundInProof_382 {a s x ε : ℝ} (ha0 : 0 ≤ a) (hasImpl : a ≤ s) (hx : -ε ≤ x) (hε : 0 ≤ ε) :
    -(s * ε) ≤ a * x := by
  nlinarith [mul_le_mul_of_nonneg_left hx ha0, mul_le_mul_of_nonneg_right hasImpl hε]

theorem unfoldLocalLe (S : LocalImpl.ZeroEmodSubEmodTheory.LogCondition_3) (j : ℕ) : S.N j ≤ S.N 0 := by
  unfold LocalImpl.ZeroEmodSubEmodTheory.LogCondition_3.N
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne S.P))
  have := Nat.mul_le_mul_right (S.υ + 1) (Nat.sub_le S.r j)
  simp only [Nat.sub_zero]
  omega

theorem cardLePow_94 (E : LocalResolutionData L) {q : ℕ} (hq0Impl : 0 < q) (hq : q ≤ E.top) :
    (Fintype.card E.w.D : ℝ) * Real.log q ≤ E.Z ^ 6 := by
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hZ0 : (0 : ℝ) < E.Z := by linarith
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast le_trans (by norm_num) E.mBound
  have polynomialInProof_117 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith) _) E.pow_le
  have hCardEqBy_3 : Real.log E.Z ≤ E.Z - 1 := Real.log_le_sub_one_of_pos hZ0
  have hLogEqLogNonneg_52 : 0 ≤ Real.log E.Z := Real.log_nonneg hZ1
  have hConstantCoeffEqZero_2 : (0 : ℝ) < q := by exact_mod_cast hq0Impl
  have hqt : (q : ℝ) ≤ (E.top : ℝ) := by exact_mod_cast hq
  have htop : Real.log (E.top : ℝ) = (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log (E.P : ℝ) := by
    rw [LocalResolutionData.top, Nat.cast_pow, Real.log_pow]
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hl : Real.log q ≤ Real.log (E.top : ℝ) := Real.log_le_log hConstantCoeffEqZero_2 hqt
  have hD0 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have hValueNonneg_30 : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
  calc (Fintype.card E.w.D : ℝ) * Real.log q
      ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) := mul_le_mul_of_nonneg_left hl hD0
    _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by rw [htop]; ring
    _ ≤ (E.Z ^ 5 + 1) * Real.log E.Z := mul_le_mul hceil polynomialInProof_117 (mul_nonneg hD0 hValueNonneg_30) (by positivity)
    _ ≤ (E.Z ^ 5 + 1) * (E.Z - 1) := mul_le_mul_of_nonneg_left hCardEqBy_3 (by positivity)
    _ ≤ E.Z ^ 6 := by
        have h5 : E.Z ≤ E.Z ^ 5 := le_self_pow₀ hZ1 (by norm_num)
        have e : (E.Z ^ 5 + 1) * (E.Z - 1) = E.Z ^ 6 - E.Z ^ 5 + E.Z - 1 := by ring
        rw [e]; linarith

theorem sqrtLeAdd {r β Z T e : ℝ} (k : ℕ) (hβ : 0 < β) (hZImpl : 1 ≤ Z) (hr : r ≤ Z) (hT : 100 ≤ T)
    (he0 : 0 ≤ e) (he : e * T ^ (k + 8) ≤ 1) (hZT : Z ^ (k + 8) ≤ T) :
    (r + 1) * (β * Z * (e * T ^ 2)) ≤ β * (Z ^ k)⁻¹ := by
  have hZ0 : 0 < Z := by linarith
  have hT0Impl : 0 < T := by linarith
  have hPowEqPowAdd : 0 < Z ^ k := pow_pos hZ0 k
  have hZ2 : Z ^ (k + 2) ≤ T := le_trans (pow_le_pow_right₀ hZImpl (by omega)) hZT
  have hPowIdentity_159 : e * T ^ 3 * 100 ≤ 1 := by
    have h1 : T ^ 3 * 100 ≤ T ^ (k + 8) := by
      calc T ^ 3 * 100 ≤ T ^ 3 * T := mul_le_mul_of_nonneg_left hT (by positivity)
        _ = T ^ 4 := by ring
        _ ≤ T ^ (k + 8) := pow_le_pow_right₀ (by linarith) (by omega)
    calc e * T ^ 3 * 100 = e * (T ^ 3 * 100) := by ring
      _ ≤ e * T ^ (k + 8) := mul_le_mul_of_nonneg_left h1 he0
      _ ≤ 1 := he
  have hmainImpl : (r + 1) * (Z * (e * T ^ 2)) * Z ^ k ≤ 1 := by
    have hr1 : r + 1 ≤ 2 * Z := by linarith
    have hA : 0 ≤ Z * (e * T ^ 2) * Z ^ k := by positivity
    calc (r + 1) * (Z * (e * T ^ 2)) * Z ^ k = (r + 1) * (Z * (e * T ^ 2) * Z ^ k) := by ring
      _ ≤ 2 * Z * (Z * (e * T ^ 2) * Z ^ k) := mul_le_mul_of_nonneg_right hr1 hA
      _ = 2 * Z ^ (k + 2) * (e * T ^ 2) := by ring
      _ ≤ 2 * T * (e * T ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith
      _ = 2 * (e * T ^ 3) := by ring
      _ ≤ 1 := by linarith
  have e1 : (r + 1) * (β * Z * (e * T ^ 2)) = β * ((r + 1) * (Z * (e * T ^ 2))) := by ring
  rw [e1]
  apply mul_le_mul_of_nonneg_left _ hβ.le
  have e2 : (r + 1) * (Z * (e * T ^ 2)) = (r + 1) * (Z * (e * T ^ 2)) * Z ^ k * (Z ^ k)⁻¹ := by
    rw [mul_assoc _ (Z ^ k), mul_inv_cancel₀ hPowEqPowAdd.ne', mul_one]
  rw [e2]
  exact mul_le_of_le_one_left (inv_nonneg.2 hPowEqPowAdd.le) hmainImpl

end NumberFieldAbsoluteValueCondition

theorem powLeMatrix_33 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ F : E.LocalLogConditionRLeTopLeData, E.NeZeroSubmoduleCondition F.m F.r (E.Z ^ k')⁻¹ (E.coneAckMembershipNe F.v) →
      ∀ {m : ℕ} (C : MixedSampleSpace → Fin m), IsUniformLocal (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      IsDeterminedBy C (fun ω => (F.X.V ω, F.X.A ω)) →
      IsDeterminedBy (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      -(E.g.β * (E.Z ^ k)⁻¹) ≤ conePairing F.B (spanUniv_20 F C) := by
  intro k
  refine ⟨0, k + 8, ?_⟩
  intro E hE F _ m C hU hC _
  have hZImpl := E.hZBound
  have hZ1 : (1 : ℝ) ≤ E.Z := by linarith
  have hZ0 : (0 : ℝ) < E.Z := by linarith
  have hcR : k + 8 ≤ E.matrixInProof_11 := hE.1
  have hZT : E.Z ^ (k + 8) ≤ E.sc.T := hE.2.1
  have hTBound_2 : (100 : ℝ) ≤ E.sc.T := E.sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := by linarith
  have hT0Impl : (0 : ℝ) < E.sc.T := by linarith
  have he0 : 0 ≤ E.sc.e := E.sc.valuePos.le
  have filterInProof_54 : 0 < E.g.β := E.g.hValuePos
  have hEBound : E.sc.e * E.sc.T ^ (k + 8) ≤ 1 := by
    have h1 : E.sc.e ≤ (E.sc.T ^ (k + 8))⁻¹ :=
      E.logBound.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof hcR))
    calc E.sc.e * E.sc.T ^ (k + 8) ≤ (E.sc.T ^ (k + 8))⁻¹ * E.sc.T ^ (k + 8) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hPowEqLeTrans_84 : E.Z ^ 4 ≤ E.sc.T := le_trans (pow_le_pow_right₀ hZ1 (by omega)) hZT
  have hPowIdentity_69 : E.Z ^ 8 ≤ E.sc.T ^ 2 := by
    have e : E.Z ^ 8 = (E.Z ^ 4) ^ 2 := by ring
    rw [e]; exact pow_le_pow_left₀ (by positivity) hPowEqLeTrans_84 2
  have hPowEqPowLePowRight_168 : E.Z ^ 6 ≤ E.Z ^ 8 := pow_le_pow_right₀ hZ1 (by norm_num)
  have realInProof_42 : (F.S.r : ℝ) ≤ E.Z := by
    have h1 : F.S.r ≤ F.m' := F.r_eq ▸ F.r_le
    exact le_trans (by exact_mod_cast h1) F.realInProof_11
  have hTopEqPosOfNeZero : 0 < E.top := Nat.pos_of_ne_zero (NeZero.ne _)
  have hTopEqBy_7 : F.S.N 0 ≤ E.top :=
    le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))) F.top_le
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
  obtain ⟨hHEqSpan, hCuImpl, -⟩ := indepIff.mp hU
  have hLogIdentity_41 : ∀ j : Fin F.S.r, IsUniformLocal (F.X.H j) := fun j => (iffCardSubmoduleIndep.mp hHEqSpan).1 j
  have hPowEqBy_600 : ∀ j : Fin F.S.r, H (F.X.H j) ≤ E.sc.T ^ 2 := by
    intro j
    rw [(hLogIdentity_41 j).H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    have hNsubH : F.S.AlgSpanBoundCondition j ≤ E.top := by
      have h1 : F.S.AlgSpanBoundCondition j ≤ F.S.N j := by
        rw [LocalImpl.ZeroEmodSubEmodTheory.LogCondition_3.mulIdentity_180]
        exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne _))
      exact h1.trans ((NumberFieldAbsoluteValueCondition.unfoldLocalLe F.S j).trans hTopEqBy_7)
    have := NumberFieldAbsoluteValueCondition.cardLePow_94 E (Nat.pos_of_ne_zero (NeZero.ne _)) hNsubH
    linarith
  have hAlgebraMapMemA : IsUniformLocal (fun ω => (F.X.V ω, F.X.A ω)) := by
    let f : expIdentity E.w.D F.S.Ω × expIdentity E.w.D F.S.cardOnePoint × ((j : Fin F.S.r) → expIdentity E.w.D (F.S.N (j + 1))) ×
        (Fin F.S.r → expIdentity E.w.D F.S.ForAllDataFrameCondition) →+ expIdentity E.w.D F.S.cardOnePoint × ((j : Fin F.S.r) → expIdentity E.w.D (F.S.N (j + 1))) :=
      ((AddMonoidHom.id _).prodMap (AddMonoidHom.fst _ _)).comp (AddMonoidHom.snd _ _)
    have hf : Function.Surjective f := by
      rintro ⟨v, a⟩
      exact ⟨(0, v, a, 0), rfl⟩
    exact IsUniformLocal.comp F.X.valuationIdentity_2 (cardEqFintypeCardCardSubtype f hf)
  have hPowEqBy_666 : H (fun ω => (F.X.V ω, F.X.A ω)) ≤ E.sc.T ^ 2 := by
    have hNV : F.S.cardOnePoint ≤ E.top := by
      have h1 : F.S.cardOnePoint ≤ F.S.N 0 := by
        rw [LocalImpl.ZeroEmodSubEmodTheory.LogCondition_3.mulIdentity_95]
        exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne _))
      exact h1.trans hTopEqBy_7
    have hcard : Fintype.card (expIdentity E.w.D F.S.cardOnePoint × ((j : Fin F.S.r) → expIdentity E.w.D (F.S.N (j + 1)))) ≤
        E.top ^ Fintype.card E.w.D * (E.top ^ Fintype.card E.w.D) ^ F.S.r := by
      simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ]
      refine Nat.mul_le_mul (Nat.pow_le_pow_left hNV _) ((Finset.prod_le_prod' fun j _ =>
        Nat.pow_le_pow_left ((NumberFieldAbsoluteValueCondition.unfoldLocalLe F.S _).trans hTopEqBy_7) _).trans (le_of_eq ?_))
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hAlgebraMapMemA.H]
    have hpos : (0 : ℝ) < Fintype.card (expIdentity E.w.D F.S.cardOnePoint × ((j : Fin F.S.r) → expIdentity E.w.D (F.S.N (j + 1)))) := by
      exact_mod_cast Fintype.card_pos
    have htlImpl := NumberFieldAbsoluteValueCondition.cardLePow_94 E hTopEqPosOfNeZero le_rfl
    have htop1 : (1 : ℝ) ≤ E.top := by exact_mod_cast hTopEqPosOfNeZero
    have hlt : 0 ≤ Real.log (E.top : ℝ) := Real.log_nonneg htop1
    refine (Real.log_le_log hpos (Nat.cast_le.mpr hcard)).trans ?_
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    have h1 : (F.S.r : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ)) ≤ E.Z * E.Z ^ 6 :=
      mul_le_mul realInProof_42 htlImpl (mul_nonneg (Nat.cast_nonneg _) hlt) (by linarith)
    have h7 : E.Z ^ 7 * 2 ≤ E.Z ^ 8 := by
      have e8 : E.Z ^ 8 = E.Z ^ 7 * E.Z := by ring
      rw [e8]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hLe_77 : E.Z ^ 6 ≤ E.Z ^ 7 := pow_le_pow_right₀ hZ1 (by norm_num)
    have e7Impl : E.Z * E.Z ^ 6 = E.Z ^ 7 := by ring
    nlinarith [htlImpl, h1, h7, hLe_77, hPowIdentity_69]
  have scaleInProof_6 : H C ≤ E.sc.T ^ 2 := (logIdentityCardBoundLe hAlgebraMapMemA.1 hC).trans hPowEqBy_666
  have hc1 : 1 ≤ E.matrixInProof_11 := by omega
  have initInProof_2 : ArtinLSeries.lamInProof E.w E.sc E.matrixInProof_11 E.B F.m (E.coneAckMembershipNe F.v) :=
    ⟨F.topBound_2.1, F.topBound_2.2.1, E.g, E.logBound, E.hMulLeB, F.topBound_2.2.2.2.1⟩
  have hMatrixIdentity_146 : ∀ j : Fin F.S.r, -(E.sc.e * E.sc.T ^ 2) ≤ conePairing F.B (entropyFiltration E.w.W (F.X.H j)) := fun j =>
    ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.mulLeMatrix E.ℛ hc1 initInProof_2 F.topBound_2.2.2.2.2 hClosedBallMembership (hLogIdentity_41 j).1 (hPowEqBy_600 j)
  have hMatrixIdentity_52 : -(E.sc.e * E.sc.T ^ 2) ≤ conePairing F.B (entropyFiltration E.w.W C) :=
    ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.mulLeMatrix E.ℛ hc1 initInProof_2 F.topBound_2.2.2.2.2 hClosedBallMembership hCuImpl.1 scaleInProof_6
  have hε0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := by positivity
  have hRevIdentity : F.σ F.r = 0 := F.hEqInProof_4 F.r le_rfl
  have algebraMapInProof_146 : 0 ≤ F.σ 0 := hRevIdentity ▸ F.antitoneInProof (Nat.zero_le F.r)
  have hRootDistinct : F.σ 0 ≤ E.g.β * E.Z := F.hMulBound 0
  have htermImpl : ∀ j : Fin F.S.r, -(E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2)) ≤
      conePairing F.B ((F.σ 0 - F.σ j).toNNReal • entropyFiltration E.w.W (F.X.H j)) := by
    intro j
    have hj : (j : ℕ) ≤ F.r := by have := j.2; have h2 := F.r_eq; omega
    have hLogIdentity_27 : 0 ≤ F.σ j := hRevIdentity ▸ F.antitoneInProof hj
    rw [ArithmeticProofFramework.RadialMetricAction.matrixIdentity_2, Real.coe_toNNReal _ (sub_nonneg.mpr (F.antitoneInProof (Nat.zero_le _)))]
    exact NumberFieldAbsoluteValueCondition.mulBoundInProof_382 (sub_nonneg.mpr (F.antitoneInProof (Nat.zero_le _))) (by linarith) (hMatrixIdentity_146 j) hε0
  have hMatrixEqBy_43 : -(E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2)) ≤ conePairing F.B ((F.σ 0).toNNReal • entropyFiltration E.w.W C) := by
    rw [ArithmeticProofFramework.RadialMetricAction.matrixIdentity_2, Real.coe_toNNReal _ algebraMapInProof_146]
    exact NumberFieldAbsoluteValueCondition.mulBoundInProof_382 algebraMapInProof_146 hRootDistinct hMatrixIdentity_52 hε0
  have hsum : -((F.S.r : ℝ) * (E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2))) ≤
      conePairing F.B (boxSum Finset.univ fun j : Fin F.S.r => (F.σ 0 - F.σ j).toNNReal • entropyFiltration E.w.W (F.X.H j)) := by
    refine le_trans ?_ (ArithmeticProofFramework.ResidueGeometry.matrixBound_2 F.B Finset.univ _)
    calc -((F.S.r : ℝ) * (E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2)))
        = ∑ _j : Fin F.S.r, -(E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun j _ => htermImpl j
  have prodMulDistribHprod := ArithmeticProofFramework.RadialMetricAction.matrixBound F.B
    (boxSum Finset.univ fun j : Fin F.S.r => (F.σ 0 - F.σ j).toNNReal • entropyFiltration E.w.W (F.X.H j))
    ((F.σ 0).toNNReal • entropyFiltration E.w.W C)
  have hSumMemPowerset := NumberFieldAbsoluteValueCondition.sqrtLeAdd k filterInProof_54 hZ1 realInProof_42 hTBound_2 he0 hEBound hZT
  have haddImpl : -(((F.S.r : ℝ) + 1) * (E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2))) ≤ conePairing F.B (spanUniv_20 F C) :=
    le_trans (by linarith) prodMulDistribHprod
  linarith

end ArtinLSeries.LocalResolutionData.IsGaloisBigOperatorsTheory_2.IsGaloisMeasureTheoryTheory

end

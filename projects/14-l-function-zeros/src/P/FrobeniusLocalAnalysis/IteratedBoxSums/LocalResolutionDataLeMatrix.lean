module

public import P.FrobeniusLocalAnalysis.IteratedBoxSums.ToNNRealUniv
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.ZMemRange
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixLePow
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ExpIdentityBound2
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2.UnivNonemptyIffREqTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem localResolutionDataLeMatrix_2 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ F : E.LocalLogConditionRLeTopLeData, E.NeZeroSubmoduleCondition F.m F.r (E.Z ^ k')⁻¹ (E.coneAckMembershipNe F.v) →
      -(E.g.β * (E.Z ^ k)⁻¹) ≤ conePairing F.B (REqIsGaloisTheory_2.spanUniv_18 F) := by
  intro k
  obtain ⟨c₀, hc₀⟩ := ArtinLSeries.LocalResolutionData.OfPredFalseMeasureRealEmptyTheory.MeasurableSetNNRealTheory.powBoundInProof_97 (L := L) (k + 2)
  refine ⟨0, max c₀ 3, fun E hE F _ => ?_⟩
  have distInProof_12 : E.SubringLamCondition c₀ := hE.mono (le_max_left _ _)
  have hcR : 3 ≤ E.matrixInProof_11 := (le_max_right _ _).trans hE.1
  have hZImpl := E.hZBound
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) hZImpl
  have hZ0 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos hZ1
  have hZT : E.Z ^ 3 ≤ E.sc.T := (pow_le_pow_right₀ hZ1 (le_max_right c₀ 3)).trans hE.2.1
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
  have hU : ∀ j : Fin F.S.r, IsUniformLocal (fun ω => F.X.U ω j) := by
    intro j
    let f : expIdentity E.w.D F.S.Ω × expIdentity E.w.D F.S.cardOnePoint × ((j : Fin F.S.r) → expIdentity E.w.D (F.S.N (j + 1))) ×
        (Fin F.S.r → expIdentity E.w.D F.S.ForAllDataFrameCondition) →+ expIdentity E.w.D F.S.ForAllDataFrameCondition :=
      (Pi.evalAddMonoidHom (fun _ : Fin F.S.r => expIdentity E.w.D F.S.ForAllDataFrameCondition) j).comp
        ((AddMonoidHom.snd _ _).comp ((AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)))
    have hf : Function.Surjective f := fun y => ⟨(0, 0, 0, fun _ => y), rfl⟩
    exact IsUniformLocal.comp F.X.valuationIdentity_2 (cardEqFintypeCardCardSubtype f hf)
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast le_trans (by norm_num) E.mBound
  have polynomialInProof_117 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith) _) E.pow_le
  have hCardEqBy_3 : Real.log E.Z ≤ E.Z - 1 := Real.log_le_sub_one_of_pos hZ0
  have hNUImpl : (F.S.ForAllDataFrameCondition : ℝ) ≤ (E.top : ℝ) := by
    have h1 : F.S.ForAllDataFrameCondition ≤ F.S.N F.r :=
      le_trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne _))) F.monotoneLe
    have h2 : F.S.N F.r ≤ E.top := by
      rcases (F.side F.r le_rfl).2.2 with h | h
      · exact le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))) h
      · exact h.le
    exact_mod_cast h1.trans h2
  have hCardEqBy_149 : (Fintype.card E.w.D : ℝ) * Real.log F.S.ForAllDataFrameCondition ≤ E.Z ^ 6 := by
    have hPosOfNeZeroIdentity_14 : (0 : ℝ) < F.S.ForAllDataFrameCondition := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have htop : Real.log (E.top : ℝ) = (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log (E.P : ℝ) := by
      rw [LocalResolutionData.top, Nat.cast_pow, Real.log_pow]
    have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hl : Real.log F.S.ForAllDataFrameCondition ≤ Real.log (E.top : ℝ) := Real.log_le_log hPosOfNeZeroIdentity_14 hNUImpl
    have hD0 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    have hValueNonneg_30 : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
    calc (Fintype.card E.w.D : ℝ) * Real.log F.S.ForAllDataFrameCondition
        ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) := mul_le_mul_of_nonneg_left hl hD0
      _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by rw [htop]; ring
      _ ≤ (E.Z ^ 5 + 1) * Real.log E.Z :=
          mul_le_mul hceil polynomialInProof_117 (mul_nonneg hD0 hValueNonneg_30) (by positivity)
      _ ≤ (E.Z ^ 5 + 1) * (E.Z - 1) := mul_le_mul_of_nonneg_left hCardEqBy_3 (by positivity)
      _ ≤ E.Z ^ 6 := by
          have h5 : E.Z ≤ E.Z ^ 5 := le_self_pow₀ hZ1 (by norm_num)
          have e : (E.Z ^ 5 + 1) * (E.Z - 1) = E.Z ^ 6 - E.Z ^ 5 + E.Z - 1 := by ring
          rw [e]; linarith
  have hPowEqBy_281 : E.Z ^ 6 ≤ E.sc.T ^ 2 := by
    have e : E.Z ^ 6 = (E.Z ^ 3) ^ 2 := by ring
    rw [e]; exact pow_le_pow_left₀ (pow_nonneg hZ0.le 3) hZT 2
  have hc1 : 1 ≤ E.matrixInProof_11 := le_trans (by omega) hcR
  have initInProof_2 : ArtinLSeries.lamInProof E.w E.sc E.matrixInProof_11 E.B F.m (E.coneAckMembershipNe F.v) :=
    ⟨F.topBound_2.1, F.topBound_2.2.1, E.g, E.logBound, E.hMulLeB, F.topBound_2.2.2.2.1⟩
  have hip : ∀ j : Fin F.S.r, -(E.sc.e * E.sc.T ^ 2) ≤ conePairing F.B (entropyFiltration E.w.W (fun ω => F.X.U ω j)) := by
    intro j
    have hHUImpl : H (fun ω => F.X.U ω j) ≤ E.sc.T ^ 2 := by
      rw [(hU j).H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
      linarith
    exact ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.mulLeMatrix E.ℛ hc1 initInProof_2 F.topBound_2.2.2.2.2 hClosedBallMembership (hU j).1 hHUImpl
  have hEBound : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 2))⁻¹ := hc₀ E distInProof_12
  have hy0 : (0 : ℝ) ≤ (E.Z ^ (k + 2))⁻¹ := by positivity
  have htermImpl : ∀ j : Fin F.S.r, -(E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹) ≤
      ((F.σ j).toNNReal : ℝ) * conePairing F.B (entropyFiltration E.w.W (fun ω => F.X.U ω j)) := by
    intro j
    have hs0 : (0 : ℝ) ≤ (F.σ j).toNNReal := NNReal.coe_nonneg _
    have hs1 : ((F.σ j).toNNReal : ℝ) ≤ E.g.β * E.Z := by
      rw [Real.coe_toNNReal']
      exact max_le (F.hMulBound j) (by positivity)
    have hi := hip j
    have p1 := mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ conePairing F.B (entropyFiltration E.w.W (fun ω => F.X.U ω j)) + E.sc.e * E.sc.T ^ 2)
    have p2 := mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ (E.Z ^ (k + 2))⁻¹ - E.sc.e * E.sc.T ^ 2)
    have p3Impl := mul_nonneg (by linarith : (0 : ℝ) ≤ E.g.β * E.Z - (F.σ j).toNNReal) hy0
    nlinarith
  unfold ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2.spanUniv_18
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

end ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2.UnivNonemptyIffREqTheory

end

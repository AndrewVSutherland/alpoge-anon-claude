module

public import P.FrobeniusLocalAnalysis.IteratedBoxSums.MulPosCoeZero
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.PowEqLog
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.LogPos
public import P.GaloisReductionEstimates.LocalResidueTowers.MatrixZModZModGt

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2.REqRLeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem spanEqSum_10 (E : LocalResolutionData L) {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F) :
    (boxSum s u).firstMoment = ∑ i ∈ s, (u i).firstMoment := by
  have key : ∀ l : List E.w.W.M.F, (l.foldr (· ⊞₂ ·) 0).firstMoment = (l.map L2Filtration.firstMoment).sum := by
    intro l
    induction l with
    | nil => simpa using L2Filtration.valueEqZero_6
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, L2Filtration.addIdentity, ih]
  unfold boxSum
  rw [key, List.map_map]
  exact Finset.sum_map_toList s _

theorem spanLeSum_7 (E : LocalResolutionData L) {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F) :
    radius (boxSum s u) ≤ ∑ i ∈ s, radius (u i) := by
  have prodMulDistribHprod : ∀ x y : E.w.W.M.F, radius (x ⊞₂ y) ≤ radius x + radius y := by
    intro x y
    have h := powEqMatrix x y
    have hi := (abs_le.mp (matrixLeMul x y)).2
    nlinarith [valueNonneg (x ⊞₂ y), valueNonneg x, valueNonneg y]
  have key : ∀ l : List E.w.W.M.F, radius (l.foldr (· ⊞₂ ·) 0) ≤ (l.map radius).sum := by
    intro l
    induction l with
    | nil => simp [valueEqZero_8]
    | cons x l ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      exact (prodMulDistribHprod _ _).trans (by linarith)
  unfold boxSum
  refine (key _).trans (le_of_eq ?_)
  rw [List.map_map]
  exact Finset.sum_map_toList s _

theorem valueEqZero_1365 (E : LocalResolutionData L) {m q : ℕ} [NeZero q] {a : MeasurableBddAboveCarrier L} {X : MixedSampleSpace → expIdentity E.w.D q}
    (h1 : 1 ≤ m) (hn : m ≤ E.sc.n) (ha : MeasurableBddAboveCarrier.subringInProof_3 E.g m a) (hq : IntegralIdentityLogCondition E.w E.sc m q) (hX : IsUniformLocal X) :
    (E.ℛ.fractionRingAlgebraMap a q X).firstMoment = 0 :=
  (E.indep.size _ _ ⟨m, q, inferInstance, a, a, X, h1, hn, ha, ha, hq, hX, rfl⟩).1.1

theorem logLePow_117 (E : LocalResolutionData L) {m r q : ℕ} (h : E.NumberFieldCloseLogHeightSetupData m r q) (hq : 1 ≤ q) :
    Real.log q ≤ (E.Z ^ 5 + 1) * E.Z := by
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have ncardInProof_6 : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.mBound
  have hAddLeZ : ((E.p.1.P : ℕ) : ℝ) ≤ E.Z := by
    have hm : (E.m₁ : ℝ) ≤ E.intermediateFieldAlgebraicClosure := by exact_mod_cast E.hLe_27
    have h1 : Real.log ((E.p.1.P : ℕ) : ℝ) ≤ E.g.K * E.g.η := by
      rw [← E.cellInProof, E.valuationIdentityIdentity_5]; push_cast
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)) E.g.hValuePos_2.le
    calc ((E.p.1.P : ℕ) : ℝ) = Real.exp (Real.log ((E.p.1.P : ℕ) : ℝ)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (E.g.K * E.g.η) := Real.exp_le_exp.2 h1
      _ ≤ E.Z := E.expBound_4
  have hTopEqLeTrans : q ≤ E.top := by
    rcases h.2.2 with h' | h'
    · have hOneLePowIdentity_4 : 1 ≤ E.Υ := Nat.one_le_pow _ _ (by have := E.mBound; show 0 < (E.p.1.P : ℕ); omega)
      calc q = q * 1 := (mul_one _).symm
        _ ≤ q * E.Υ := Nat.mul_le_mul_left _ hOneLePowIdentity_4
        _ ≤ E.top := h'
    · exact h'.le
  have hMulLeM : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : (q : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by
    have h0 : (q : ℝ) ≤ (E.top : ℝ) := by exact_mod_cast hTopEqLeTrans
    simpa [LocalResolutionData.top, LocalResolutionData.P] using h0
  have h2 := Real.log_le_log hMulLeM h1
  rw [Real.log_pow] at h2
  have h3 : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hLogEqLogNonneg_34 : 0 ≤ Real.log ((E.p.1.P : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have hValueNonneg_30 : Real.log ((E.p.1.P : ℕ) : ℝ) ≤ E.Z :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc Real.log q ≤ (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ) := h2
    _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul h3 hValueNonneg_30 hLogEqLogNonneg_34 (by positivity)

theorem cNePolynomial (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∃ κ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.LocalLogConditionRLeTopLeData,
    F.B.firstMoment = 0 ∧ radius F.B ≤ E.Z ^ κ ∧ (u₀ F).firstMoment = 0 ∧ radius (u₀ F) ≤ E.Z ^ κ ∧
      (hasStrictFDerivAtInProof F).firstMoment = 0 ∧ radius (hasStrictFDerivAtInProof F) ≤ E.Z ^ κ := by
  obtain ⟨c₁, hc₁⟩ := powBoundInProof_44 (L := L)
  obtain ⟨c₂, hc₂⟩ := powBoundInProof_42 (L := L) 1
  refine ⟨8, c₁ + c₂, fun E hE F => ?_⟩
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ1 : (1 : ℝ) ≤ E.Z := by linarith
  have hm1 : 1 ≤ F.m' := F.hOneLeM.trans F.natAbsLeSubgroup
  have realInProof_42 : (F.S.r : ℝ) ≤ E.Z := by
    rw [F.r_eq]; exact (Nat.cast_le.2 F.r_le).trans F.realInProof_11
  have hfr : IsUniformLocal (pairVariables (fun ω (i : Fin F.S.r) => F.X.X' i ω)
      (fun ω => ((fun i : Fin (F.S.r + 1 - F.S.r) => F.X.X (F.S.r + i) ω), F.X.U ω))) :=
    LocalImpl.ZeroEmodSubEmodTheory.Frame.matrixZModZModGt F.X F.S.r le_rfl
  obtain ⟨hXs, -, hi⟩ := indepIff.1 hfr
  have hX' : ∀ j : Fin F.S.r, IsUniformLocal (F.X.X' j) := fun j => (iffCardSubmoduleIndep.1 hXs).1 j
  have hClosedBallMembership : IsUniformLocal (F.X.X 0) := by
    have h0 := LocalImpl.ZeroEmodSubEmodTheory.Frame.matrixZModZModGt F.X 0 (Nat.zero_le _)
    exact (iffCardSubmoduleIndep.1 (ExportDependsOnTheory.submoduleSubmoduleHA (ExportDependsOnTheory.submoduleHASubmodule h0))).1 ⟨0, by omega⟩
  have hZIdentity : ∀ j : Fin F.S.r, IsUniformLocal (Zd F j) := by
    intro j
    have hij : ArithmeticProofFramework.ResidueGeometry.Indep (F.X.X' j) (fun ω => F.X.U ω) :=
      hi.mono (fun x y h => congrFun h j) (fun x y h => congrArg Prod.snd h)
    exact (ArithmeticProofFramework.ResidueGeometry.Indep.mvPolynomialDvdAeval (hX' j) hij
      fun u => Equiv.subRight (LocalImpl.ZeroEmodSubEmodTheory.expIdentity_12 (F.S.N j) (u j))).1
  have hadm : ∀ j : Fin F.S.r, IntegralIdentityLogCondition E.w E.sc F.m' (F.S.N j) := fun j =>
    F.adm j (by have h1 : (j : ℕ) < F.S.r := j.2; have h2 := F.r_eq; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact valueEqZero_1365 E F.topBound_2.1 F.topBound_2.2.1 F.topBound_2.2.2.2.1 F.topBound_2.2.2.2.2 hClosedBallMembership
  · have h : radius F.B ^ 2 ≤ E.Z ^ 2 :=
      hc₁ E (hE.mono (by omega)) F.m (F.S.N 0) (E.coneAckMembershipNe F.v) (F.X.X 0) F.topBound_2 hClosedBallMembership
    have hle : radius F.B ≤ E.Z := (pow_le_pow_iff_left₀ (valueNonneg _) (by linarith) (by norm_num)).1 h
    exact hle.trans (le_self_pow₀ hZ1 (by norm_num))
  · show (boxSum Finset.univ fun j : Fin F.S.r => E.ℛ.fractionRingAlgebraMap (F.e j) (F.S.N j) (F.X.X' j)).firstMoment = 0
    rw [spanEqSum_10 E]
    exact Finset.sum_eq_zero fun j _ =>
      valueEqZero_1365 E hm1 F.hLe_17 (REqIsGaloisTheory.REqIsGaloisTheory_3.subringInProof_47 F j) (hadm j) (hX' j)
  · have hcard : (Fintype.card (Fin F.S.r) : ℝ) ≤ E.Z ^ 1 := by
      rw [Fintype.card_fin, pow_one]; exact realInProof_42
    have h := hc₂ E (hE.mono (by omega)) F.m' (fun j : Fin F.S.r => F.e j) (fun j => F.S.N j)
      (fun j => F.X.X' j) hcard
      (fun j => ⟨hm1, F.hLe_17, F.realInProof_11, REqIsGaloisTheory.REqIsGaloisTheory_3.subringInProof_47 F j, hadm j⟩) hX'
    exact h.trans (pow_le_pow_right₀ hZ1 (by norm_num))
  · show ((E.A)⁻¹ • spanUniv_12 F).firstMoment = 0
    rw [L2Filtration.mulIdentity_2]
    have h0 : (spanUniv_12 F).firstMoment = 0 := by
      unfold spanUniv_12
      rw [spanEqSum_10 E]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hm : (entropyFiltration E.w.W (Zd F j)).firstMoment = 0 := (E.w.W.normIdentity (setoidKer (hZIdentity j).1)).1
      rw [L2Filtration.mulIdentity_2, hm, mul_zero]
    rw [h0, mul_zero]
  · show radius ((E.A)⁻¹ • spanUniv_12 F) ≤ E.Z ^ 8
    rw [valuationIdentity_3]
    have hIsIntegralEqBy : 0 < E.g.β * E.Z := mul_pos E.g.hValuePos (by linarith)
    have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ hIsIntegralEqBy.le
    have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
      have h1 : (1 : ℝ) + Fintype.card E.w.D * 1 ≤ (1 + 1) ^ Fintype.card E.w.D :=
        one_add_mul_le_pow (by norm_num) _
      have hP : (2 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast le_trans (by norm_num) E.mBound
      have h2 : (2 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
        pow_le_pow_left₀ (by norm_num) hP _
      have h3 := E.pow_le
      norm_num at h1
      linarith
    have hPowEqLeTrans_6 : E.Z ^ 5 + 1 ≤ E.Z ^ 6 := by
      have h5 : 1 ≤ E.Z ^ 5 := one_le_pow₀ hZ1
      have h7 : 100 * E.Z ^ 5 ≤ E.Z * E.Z ^ 5 := mul_le_mul_of_nonneg_right hZImpl (by positivity)
      have e : E.Z ^ 6 = E.Z * E.Z ^ 5 := by ring
      rw [e]; linarith
    have hF : ∀ j : Fin F.S.r, radius (entropyFiltration E.w.W (Zd F j)) ≤ E.Z ^ 4 := by
      intro j
      have h1 := powEqLog E (Zd F j) (hZIdentity j)
      have hN1 : 1 ≤ F.S.N j := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
      have hj : (j : ℕ) ≤ F.r := by have h1 : (j : ℕ) < F.S.r := j.2; have h2 := F.r_eq; omega
      have differentiableOnEqExp := logLePow_117 E (F.side j hj) hN1
      have hc : (Fintype.card (expIdentity E.w.D (F.S.N j)) : ℝ) = (F.S.N j : ℝ) ^ Fintype.card E.w.D := by
        simp [expIdentity, Fintype.card_pi, ZMod.card]
      have hAlgebraMapNeZero : 0 ≤ Real.log (F.S.N j : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
      have h2 : radius (entropyFiltration E.w.W (Zd F j)) ^ 2 ≤ (E.Z ^ 4) ^ 2 := by
        rw [h1, hc, Real.log_pow]
        calc ((Fintype.card E.w.D : ℕ) : ℝ) * Real.log (F.S.N j) ≤ E.Z * ((E.Z ^ 5 + 1) * E.Z) :=
              mul_le_mul hd differentiableOnEqExp hAlgebraMapNeZero (by linarith)
          _ ≤ E.Z * (E.Z ^ 6 * E.Z) := by gcongr
          _ = (E.Z ^ 4) ^ 2 := by ring
      exact (pow_le_pow_iff_left₀ (valueNonneg _) (by positivity) (by norm_num)).1 h2
    have hσ : ∀ j : Fin F.S.r, ((F.σ j).toNNReal : ℝ) ≤ E.g.β * E.Z := fun j => by
      rw [Real.coe_toNNReal']; exact max_le (F.hMulBound j) hIsIntegralEqBy.le
    have hT : radius (spanUniv_12 F) ≤ F.S.r * (E.g.β * E.Z * E.Z ^ 4) := by
      unfold spanUniv_12
      refine (spanLeSum_7 E _ _).trans ?_
      calc ∑ j : Fin F.S.r, radius ((F.σ j).toNNReal • entropyFiltration E.w.W (Zd F j)) ≤
            ∑ _j : Fin F.S.r, E.g.β * E.Z * E.Z ^ 4 := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [valuationIdentity_3]
            exact mul_le_mul (hσ j) (hF j) (valueNonneg _) hIsIntegralEqBy.le
        _ = F.S.r * (E.g.β * E.Z * E.Z ^ 4) := by simp
    rw [NNReal.coe_inv, hA]
    calc (E.g.β * E.Z)⁻¹ * radius (spanUniv_12 F) ≤ (E.g.β * E.Z)⁻¹ * (F.S.r * (E.g.β * E.Z * E.Z ^ 4)) :=
          mul_le_mul_of_nonneg_left hT (inv_nonneg.2 hIsIntegralEqBy.le)
      _ = F.S.r * E.Z ^ 4 * ((E.g.β * E.Z)⁻¹ * (E.g.β * E.Z)) := by ring
      _ = F.S.r * E.Z ^ 4 := by rw [inv_mul_cancel₀ hIsIntegralEqBy.ne', mul_one]
      _ ≤ E.Z * E.Z ^ 4 := mul_le_mul_of_nonneg_right realInProof_42 (by positivity)
      _ = E.Z ^ 5 := by ring
      _ ≤ E.Z ^ 8 := pow_le_pow_right₀ hZ1 (by norm_num)

end ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2.REqRLeTheory

end

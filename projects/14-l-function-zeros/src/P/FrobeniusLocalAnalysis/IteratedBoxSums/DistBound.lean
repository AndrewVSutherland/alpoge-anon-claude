module

public import P.FrobeniusLocalAnalysis.IteratedBoxSums.NormLeBoundedContinuousFunction
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.Coord
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.SpanIdentity
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.AMemT
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.CardLeExp
public import P.GaloisResidueFamilies.AdmissibleParameters.TotalDegree
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv
public import P.GaloisPrimeEstimates.TelescopingSums.RpowNonnegConditionMono

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.REqIsGaloisTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open REqIsGaloisTheory_3 in
theorem distBound_224 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ (F : E.LocalLogConditionRLeTopLeData) (k : ℕ),
    k < F.r → dist (E.S.isUnitIffEval (E.A • normLeBoundedContinuousFunction F (k + 1))) (E.S.isUnitIffEval (E.A • normLeBoundedContinuousFunction F k)) ≤ E.g.β / E.sc.T := by
  classical
  obtain ⟨c₀, hc₀⟩ := ArtinLSeries.ResidueInvariance.existsToExtValuationSubring hH
  refine ⟨c₀ + 10, ?_⟩
  intro E hE F k hk
  obtain ⟨hcR, hZc, -⟩ := hE
  have hr := F.r_eq
  have hMulNonneg : k < F.S.r := by omega
  have hm1 : 1 ≤ F.m' := F.hOneLeM.trans F.natAbsLeSubgroup
  have hn : (ArtinLSeries.UltrafilterTendstoAtTopRepData.depth E.sc F.m').n = F.m' := ArtinLSeries.UltrafilterTendstoAtTopRepData.depthEqM hm1 F.hLe_17
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ1 : (1 : ℝ) ≤ E.Z := by linarith
  have hTBound_2 : (100 : ℝ) ≤ E.sc.T := E.sc.tEqLeSelfPowLe
  have hPowBound_108 : E.Z ^ 10 ≤ E.sc.T := (pow_le_pow_right₀ hZ1 (by omega : 10 ≤ c₀ + 10)).trans hZc
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ hZ1 (by norm_num : (10 : ℕ) ≠ 0)).trans hPowBound_108
  have hStepIdentity_2 := E.logBound.2.1
  have hPowBound_72 : E.sc.T ^ E.matrixInProof_11 ≤ E.g.β := hStepIdentity_2.2.2.1
  have hlo : (E.g.β * E.sc.T) ^ E.matrixInProof_11 ≤ E.sc.lo := hStepIdentity_2.2.2.2.1
  have hAddBound_15 : (1 : ℝ) ≤ E.g.β := (one_le_pow₀ (by linarith)).trans hPowBound_72
  have logInProof_149 : (1 : ℝ) ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 (by linarith)
  have hAlgebraMapIdentity_9 : E.g.β⁻¹ ≤ E.sc.τ := E.logBound.1.1.2
  have hPowEqPowLePowRight_148 : (E.g.β * E.sc.T) ^ 10 ≤ E.sc.lo := (pow_le_pow_right₀ logInProof_149 (by omega)).trans hlo
  have hLoNonneg_2 : (E.g.β * E.sc.T) ^ c₀ ≤ E.sc.lo := (pow_le_pow_right₀ logInProof_149 (by omega)).trans hlo
  have hLogEqBy_2 : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo := (pow_le_pow_right₀ logInProof_149 (by omega)).trans hlo
  have hOneLeLo : (1 : ℝ) ≤ E.sc.lo := (one_le_pow₀ logInProof_149).trans hPowEqPowLePowRight_148
  have hOneBound_29 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    simp only [LocalResolutionData.Υ, Nat.cast_pow]; exact E.hPowBound_9
  have hLeSelfPowIdentity : E.sc.lo ≤ (E.Υ : ℝ) := (le_self_pow₀ hOneLeLo (by norm_num)).trans hOneBound_29
  have hPowIdentity_167 : E.sc.T ^ c₀ ≤ (E.Υ : ℝ) :=
    ((pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) hAddBound_15) c₀).trans hLoNonneg_2).trans hLeSelfPowIdentity
  have hY0Impl : 0 ≤ E.sc.Y := by
    obtain ⟨P, hP⟩ : E.sc.ω.S.Nonempty := by
      by_contra h0
      rw [Finset.not_nonempty_iff_eq_empty] at h0
      have h1 := E.sc.ω.expLeAdd
      rw [h0, Finset.sum_empty] at h1
      exact zero_ne_one h1
    have h2 := (E.sc.existsComputableEffectiveCase P hP).2
    have h3 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := cardBound_19 E
  have ncardInProof_6 : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.mBound
  have hAddLeZ : ((E.p.1.P : ℕ) : ℝ) ≤ E.Z := by
    have hm : (E.m₁ : ℝ) ≤ E.intermediateFieldAlgebraicClosure := by exact_mod_cast E.hLe_27
    have h1 : Real.log ((E.p.1.P : ℕ) : ℝ) ≤ E.g.K * E.g.η := by
      rw [← E.cellInProof, E.valuationIdentityIdentity_5]; push_cast
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)) E.g.hValuePos_2.le
    calc ((E.p.1.P : ℕ) : ℝ) = Real.exp (Real.log ((E.p.1.P : ℕ) : ℝ)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (E.g.K * E.g.η) := Real.exp_le_exp.2 h1
      _ ≤ E.Z := E.expBound_4
  have hPdimT : ((E.p.1.P : ℕ) : ℝ) ≤ E.sc.T := hAddLeZ.trans hZT
  have hSP : F.S.P = E.P := F.intermediateFieldIdentity_5
  have integerInProof_15 : (F.S.N k : ℝ) = (E.P : ℝ) * E.Υ * F.S.N (k + 1) := by
    rw [F.S.powIdentity_26 k hMulNonneg, hSP, F.hEqInProof_24]; push_cast [LocalResolutionData.Υ]; ring
  have realInProof_42 : (F.S.r : ℝ) ≤ E.Z := by rw [hr]; exact (Nat.cast_le.2 F.r_le).trans F.realInProof_11
  have hCardEqBy_31 : (Fintype.card (Option (Spec k F.S.r ⊕ Unit)) : ℝ) ≤ 2 * E.Z := by
    have h1 : Fintype.card (Option (Spec k F.S.r ⊕ Unit)) = F.S.r + 1 := by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega
    rw [h1]; push_cast; linarith
  have hPowEqLeTrans_7 : E.Z ^ 3 ≤ E.Z ^ 10 := pow_le_pow_right₀ hZ1 (by norm_num)
  have hColIdentityIdentity_3 : 2 * E.Z ^ 2 ≤ E.Z ^ 3 := by
    have e : E.Z ^ 3 = E.Z * E.Z ^ 2 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hPowEqLeSelfPow_34 : E.Z ≤ E.Z ^ 2 := le_self_pow₀ hZ1 (by norm_num)
  have hcardTImpl : (Fintype.card (Option (Spec k F.S.r ⊕ Unit)) : ℝ) ≤ E.sc.T := by
    linarith [hCardEqBy_31, hColIdentityIdentity_3, hPowEqLeTrans_7, hPowBound_108, hPowEqLeSelfPow_34]
  have hcard : (Fintype.card E.w.D : ℝ) * Fintype.card (Option (Spec k F.S.r ⊕ Unit)) ≤ E.sc.T := by
    calc _ ≤ E.Z * (2 * E.Z) := mul_le_mul hd hCardEqBy_31 (Nat.cast_nonneg _) (by linarith)
      _ = 2 * E.Z ^ 2 := by ring
      _ ≤ E.sc.T := (hColIdentityIdentity_3.trans hPowEqLeTrans_7).trans hPowBound_108
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_pos E.g.hValuePos (by linarith)).le
  have toIntegerInProof : ∀ (q : ℕ) [NeZero q],
      (Fintype.card (expIdentity E.w.D q) : ℝ) = Real.exp ((Fintype.card E.w.D : ℝ) * Real.log q) := by
    intro q _
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [← Real.log_pow, Real.exp_log (pow_pos hq _)]
    simp [expIdentity, Fintype.card_pi, ZMod.card]
  have hCardIdentity_53 : ∀ (q : ℕ) [NeZero q], (Fintype.card (expIdentity E.w.D q) : ℝ) = (q : ℝ) ^ Fintype.card E.w.D := by
    intro q _
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [toIntegerInProof, ← Real.log_pow, Real.exp_log (pow_pos hq _)]
  have cardExpIdentity : (Fintype.card (expIdentity E.w.D (F.S.N (k + 1))) : ℝ) ≤ Real.exp E.sc.T := by
    rw [toIntegerInProof]; exact Real.exp_le_exp.2 (F.adm (k + 1) (by omega)).2
  have cardInProof_138 : (Fintype.card (ExpIdentityCarrier F k) : ℝ) ≤ Real.exp E.sc.T := cardLeExp_6 F hk hPowBound_108
  have hAlgOfSizeIdentity_6 : ∀ γ : Spec k F.S.r ⊕ Unit, E.sc.Y ^ (ArtinLSeries.UltrafilterTendstoAtTopRepData.depth E.sc F.m').n * (E.g.β * E.sc.T) ^ c₀ ≤
      (AlgebraicNumbersImpl F k γ : ℝ) ∧ (Fintype.card E.w.D : ℝ) * Real.log (AlgebraicNumbersImpl F k γ) ≤ E.sc.T := by
    intro γ
    have ha := F.adm _ (aIdentityLeCard F hk (some γ))
    rw [hn]
    exact ⟨(mul_le_mul_of_nonneg_left hLoNonneg_2 (pow_nonneg hY0Impl _)).trans ha.1, ha.2⟩
  have hCardIdentity_38 : (AlgebraicNumbersImpl F k (.inr ()) : ℝ) * E.sc.T ^ c₀ ≤ F.S.N k ∧
      (Fintype.card E.w.D : ℝ) * Real.log (F.S.N k) ≤ E.sc.T := by
    refine ⟨?_, (F.adm k hk.le).2⟩
    show (F.S.N (k + 1) : ℝ) * E.sc.T ^ c₀ ≤ F.S.N k
    rw [integerInProof_15]
    have inlInr : (0 : ℝ) ≤ F.S.N (k + 1) := Nat.cast_nonneg _
    have hPowEqOneLeMulOfOneLeOfOneLe_5 : E.sc.T ^ c₀ ≤ (E.P : ℝ) * E.Υ := hPowIdentity_167.trans (le_mul_of_one_le_left (by positivity) (by linarith))
    calc (F.S.N (k + 1) : ℝ) * E.sc.T ^ c₀ ≤ F.S.N (k + 1) * ((E.P : ℝ) * E.Υ) := mul_le_mul_of_nonneg_left hPowEqOneLeMulOfOneLeOfOneLe_5 inlInr
      _ = (E.P : ℝ) * E.Υ * F.S.N (k + 1) := by ring
  have hOneLeC_2 : 1 ≤ E.w.algebraMapInProof := by linarith [E.w.algebraMapInProof_5.hundred]
  have hAlgebraMapEqPowLePowRight : E.w.algebraMapInProof ^ 3 ≤ E.Z := (pow_le_pow_right₀ hOneLeC_2 (by norm_num)).trans E.algebraMapLeS
  have h4 : 4 * (Fintype.card E.w.D : ℝ) * E.w.algebraMapInProof ^ 3 * (F.S.P : ℝ) * F.S.N (k + 1) ≤ E.sc.τ * F.S.N k := by
    have hCardEqBy_83 : 4 * (Fintype.card E.w.D : ℝ) * E.w.algebraMapInProof ^ 3 ≤ E.sc.τ * E.Υ := by
      have h1 : (Fintype.card E.w.D : ℝ) * E.w.algebraMapInProof ^ 3 ≤ E.Z * E.Z :=
        mul_le_mul hd hAlgebraMapEqPowLePowRight (by positivity) (by linarith)
      have h2 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 10 ≤ E.sc.τ * E.Υ :=
        mul_le_mul hAlgebraMapIdentity_9 (hPowEqPowLePowRight_148.trans hLeSelfPowIdentity) (by positivity) (by linarith [E.sc.valuePos_2])
      have h3 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 10 = E.g.β ^ 9 * E.sc.T ^ 10 := by
        have : E.g.β ≠ 0 := by linarith
        field_simp
      have h5 : E.sc.T ^ 10 ≤ E.g.β ^ 9 * E.sc.T ^ 10 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hAddBound_15)
      have h6Impl : 4 * (E.Z * E.Z) ≤ E.sc.T ^ 10 := by
        have e0 : E.Z * E.Z ≤ E.sc.T * E.sc.T := mul_le_mul hZT hZT (by linarith) (by linarith)
        have e1 : 4 * (E.Z * E.Z) ≤ E.sc.T * E.sc.T * E.sc.T := by
          calc 4 * (E.Z * E.Z) ≤ 4 * (E.sc.T * E.sc.T) := by linarith
            _ ≤ E.sc.T * (E.sc.T * E.sc.T) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = E.sc.T * E.sc.T * E.sc.T := by ring
        have e2 : E.sc.T * E.sc.T * E.sc.T = E.sc.T ^ 3 := by ring
        rw [e2] at e1
        exact e1.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
      rw [h3] at h2
      linarith [h1, h6Impl, h5, h2]
    rw [integerInProof_15, show (F.S.P : ℝ) = (E.P : ℝ) by rw [hSP]]
    have hPN : (0 : ℝ) ≤ (E.P : ℝ) * F.S.N (k + 1) := by positivity
    calc 4 * (Fintype.card E.w.D : ℝ) * E.w.algebraMapInProof ^ 3 * (E.P : ℝ) * F.S.N (k + 1) =
          (4 * (Fintype.card E.w.D : ℝ) * E.w.algebraMapInProof ^ 3) * ((E.P : ℝ) * F.S.N (k + 1)) := by ring
      _ ≤ (E.sc.τ * E.Υ) * ((E.P : ℝ) * F.S.N (k + 1)) := mul_le_mul_of_nonneg_right hCardEqBy_83 hPN
      _ = E.sc.τ * ((E.P : ℝ) * E.Υ * F.S.N (k + 1)) := by ring
  have hTypeInProof_8 := posGt_2 F hk
  have hBoundedDegreeIdentity : IsUniformLocal (F.X.X k) := ExportDependsOnTheory.submoduleSubmoduleHA hTypeInProof_8
  have hk1Impl : k + 1 ≤ F.S.r := by omega
  have hHNames_2 : IsUniformLocal (F.X.X' k) :=
    (iffCardSubmoduleIndep.1 (ExportDependsOnTheory.submoduleSubmoduleHA (F.X.matrixZModZModGt (k + 1) hk1Impl))).1 ⟨k, by omega⟩
  have hNames := coordInProof_6 F hk
  have hIsOpenImmersionEqHU : ∀ γ, IsUniformLocal (sizeInProof_5 F k γ) := fun γ => (iffCardSubmoduleIndep.1 hNames).1 γ
  have hValuationEqBy_4 : ∀ α, IsUniformLocal (eisensteinSeriesUpperHalfPlane F k (aIdentity k F.S.r α)) := by
    rintro (_ | γ)
    · show IsUniformLocal (eisensteinSeriesUpperHalfPlane F k k); rw [artinLSeriesLocalResolutionDataEq]; exact hBoundedDegreeIdentity
    · exact hIsOpenImmersionEqHU γ
  have hAIdentityEqBy : ∀ α, IsUniformLocal (eisensteinSeriesUpperHalfPlane F (k + 1) (aIdentity k F.S.r α)) := by
    rintro (_ | γ)
    · show IsUniformLocal (eisensteinSeriesUpperHalfPlane F (k + 1) k); rw [addIdentity_412]; exact hHNames_2
    · rw [aIdentityIdentity_3]; exact hIsOpenImmersionEqHU γ
  have initInProof_2 : ∀ j, ArtinLSeries.lamInProof E.w E.sc E.matrixInProof_11 E.B F.m' (F.e j) :=
    fun j => ⟨hm1, F.hLe_17, E.g, E.logBound, E.hMulLeB, subringInProof_47 F j⟩
  have htrImpl : ∀ kkImpl, (kkImpl = k ∨ kkImpl = k + 1) → (∀ α, IsUniformLocal (eisensteinSeriesUpperHalfPlane F kkImpl (aIdentity k F.S.r α))) →
      E.w.SubmoduleZModCondition (ArtinLSeries.UltrafilterTendstoAtTopRepData.depth E.sc F.m') (mulEqDiagonal F k) (fun α => E.w.submoduleInProof_5 1 (eisensteinSeriesUpperHalfPlane F kkImpl (aIdentity k F.S.r α))) (normLeBoundedContinuousFunction F kkImpl) := by
    intro kkImpl hkkImpl hU
    have h := E.ℛ.submoduleZMod_16 F.m' (fun α : Option (Spec k F.S.r ⊕ Unit) => F.e (aIdentity k F.S.r α))
      (fun α => F.S.N (aIdentity k F.S.r α)) (fun α => eisensteinSeriesUpperHalfPlane F kkImpl (aIdentity k F.S.r α)) (fun _ => 1) hcardTImpl
      (fun α => initInProof_2 _) (fun α => F.adm _ (aIdentityLeCard F hk α)) hU (fun _ => le_rfl)
    simp only [one_smul] at h
    rw [spanIdentity_36 F hk hkkImpl]
    exact h
  have hx1 := htrImpl (k + 1) (Or.inr rfl) hAIdentityEqBy
  have hx0 := htrImpl k (Or.inl rfl) hValuationEqBy_4
  have hV1 : (fun α : Option (Spec k F.S.r ⊕ Unit) => E.w.submoduleInProof_5 1 (eisensteinSeriesUpperHalfPlane F (k + 1) (aIdentity k F.S.r α))) =
      fun α => α.elim (E.w.submoduleInProof_5 1 (F.X.X' k)) fun γ => E.w.submoduleInProof_5 1 (sizeInProof_5 F k γ) := by
    funext α
    rcases α with _ | γ
    · show E.w.submoduleInProof_5 1 (eisensteinSeriesUpperHalfPlane F (k + 1) k) = E.w.submoduleInProof_5 1 (F.X.X' k)
      rw [addIdentity_412]
    · show E.w.submoduleInProof_5 1 (eisensteinSeriesUpperHalfPlane F (k + 1) (aIdentity k F.S.r (some γ))) = E.w.submoduleInProof_5 1 (sizeInProof_5 F k γ)
      rw [aIdentityIdentity_3]; rfl
  have hV0 : (fun α : Option (Spec k F.S.r ⊕ Unit) => E.w.submoduleInProof_5 1 (eisensteinSeriesUpperHalfPlane F k (aIdentity k F.S.r α))) =
      fun α => α.elim (E.w.submoduleInProof_5 1 (F.X.X k)) fun γ => E.w.submoduleInProof_5 1 (sizeInProof_5 F k γ) := by
    funext α
    rcases α with _ | γ
    · show E.w.submoduleInProof_5 1 (eisensteinSeriesUpperHalfPlane F k k) = E.w.submoduleInProof_5 1 (F.X.X k)
      rw [artinLSeriesLocalResolutionDataEq]
    · rfl
  rw [hV1] at hx1
  rw [hV0] at hx0
  have submoduleZMod_29 : ∀ P ∈ (ArtinLSeries.UltrafilterTendstoAtTopRepData.depth E.sc F.m').ω.S, ∃ optionInProof_2 : (Spec k F.S.r ⊕ Unit) × (L ≃ₐ[ℚ] L) → MixedSampleSpace →
      ZMod ((P : ℕ) ^ (ArtinLSeries.UltrafilterTendstoAtTopRepData.depth E.sc F.m').n),
      E.w.ScCondition P (ArtinLSeries.UltrafilterTendstoAtTopRepData.depth E.sc F.m').n ((ArtinLSeries.UltrafilterTendstoAtTopRepData.depth E.sc F.m').τ / 4) optionInProof_2 (fun γ => E.w.submoduleInProof_5 1 (sizeInProof_5 F k γ)) := by
    intro P hP
    have hPs : P ∈ E.w.submoduleAddSubmonoid := E.logBound.2.2.1.2.1 (Finset.mem_coe.mpr hP)
    set rulesImpl : ℝ := E.g.β * E.sc.T with hBdefImpl
    have hB : 100 ≤ rulesImpl := by
      rw [hBdefImpl]
      exact le_trans (by linarith : (100 : ℝ) ≤ 1 * E.sc.T) (mul_le_mul_of_nonneg_right hAddBound_15 (by linarith))
    have hB2 : (10000 : ℝ) ≤ rulesImpl ^ 2 := by
      calc (10000 : ℝ) = 100 * 100 := by norm_num
        _ ≤ rulesImpl * rulesImpl := mul_le_mul hB hB (by norm_num) (by linarith)
        _ = rulesImpl ^ 2 := by ring
    set M : ℕ := ⌊rulesImpl ^ 2⌋₊ with hMdefImpl
    have hM1 : rulesImpl ^ 2 - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
    have hM2 : (M : ℝ) ≤ rulesImpl ^ 2 := Nat.floor_le (sq_nonneg _)
    have hMPos : (0 : ℝ) < M := by linarith
    have hHNames : 0 < M := by exact_mod_cast hMPos
    have hPY : ((P : ℕ) : ℝ) ≤ E.sc.Y := (E.sc.existsComputableEffectiveCase P hP).2
    have hSumMemRange : (0 : ℝ) < ((P : ℕ) : ℝ) ^ (ArtinLSeries.UltrafilterTendstoAtTopRepData.depth E.sc F.m').n := pow_pos (by exact_mod_cast P.2.pos) _
    obtain ⟨optionInProof_2, idealSpan_49⟩ := E.w.zModGt_4 hPs (ArtinLSeries.UltrafilterTendstoAtTopRepData.depth E.sc F.m').n (q := AlgebraicNumbersImpl F k)
      ((P : ℕ) ^ (ArtinLSeries.UltrafilterTendstoAtTopRepData.depth E.sc F.m').n * M) (Nat.le_mul_of_pos_right _ hHNames)
      (fun γ => by
        have h₁ := (F.adm _ (aIdentityLeCard F hk (some γ))).1
        have h₂ : ((P : ℕ) : ℝ) ^ (ArtinLSeries.UltrafilterTendstoAtTopRepData.depth E.sc F.m').n * M ≤ E.sc.Y ^ F.m' * E.sc.lo := by
          rw [hn]
          exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hPY _) (hM2.trans hLogEqBy_2) hMPos.le
            (pow_nonneg hY0Impl _)
        have h₃ : ((((P : ℕ) ^ (ArtinLSeries.UltrafilterTendstoAtTopRepData.depth E.sc F.m').n * M : ℕ)) : ℝ) ≤ (AlgebraicNumbersImpl F k γ : ℝ) := by
          push_cast; exact h₂.trans h₁
        exact_mod_cast h₃)
      (sizeInProof_5 F k) hNames
    refine ⟨optionInProof_2, idealSpan_49.1, fun α τ' => (idealSpan_49.2 α τ').trans ?_⟩
    push_cast
    rw [mul_comm (Fintype.card E.w.D : ℝ), mul_div_mul_left _ _ hSumMemRange.ne',
      div_le_div_iff₀ hMPos (by norm_num)]
    have filterInProof_54 : 0 < E.g.β := by linarith
    have hkeyImpl : (Fintype.card E.w.D : ℝ) * 4 ≤ E.g.β⁻¹ * (rulesImpl ^ 2 / 2) := by
      have : E.g.β⁻¹ * (rulesImpl ^ 2 / 2) = E.g.β * E.sc.T ^ 2 / 2 := by
        rw [hBdefImpl]; field_simp
      rw [this]
      have k1Impl : (Fintype.card E.w.D : ℝ) * 4 ≤ 4 * E.sc.T := by linarith [hd, hZT]
      have k2Impl : 8 * E.sc.T ≤ E.sc.T * E.sc.T := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have k3 : E.sc.T * E.sc.T ≤ E.g.β * E.sc.T ^ 2 := by
        rw [← sq]; exact le_mul_of_one_le_left (sq_nonneg _) hAddBound_15
      linarith
    calc (Fintype.card E.w.D : ℝ) * 4 ≤ E.g.β⁻¹ * (rulesImpl ^ 2 / 2) := hkeyImpl
      _ ≤ E.sc.τ * M := mul_le_mul hAlgebraMapIdentity_9 (by linarith) (by positivity) (by linarith [inv_pos.mpr filterInProof_54])
  let divisorsImage : ZeroFreeHalfPlane.Field.QuantitativeImpl.NeZeroAlgebraicNumbersNoneData E.w (ArtinLSeries.UltrafilterTendstoAtTopRepData.depth E.sc F.m') E.g c₀ (Spec k F.S.r) Unit (ExpIdentityCarrier F k)
      (expIdentity E.w.D (F.S.N (k + 1))) (F.S.N k) (AlgebraicNumbersImpl F k) :=
    { j := ()
      τ := F.τ
      card := hcard
      a := mulEqDiagonal F k
      of_applyInProof := fun t => by rw [hn]; exact (subringInProof_47 F _ t.2).1
      lamCondition := fun t => (subringInProof_47 F _ t.2).2.1
      le_one := fun t => (subringInProof_47 F _ t.2).2.2
      matrixInProof_19 := E.g.β * E.Z
      hMatrixBound_3 := le_mul_of_one_le_right (by linarith) hZ1
      hMatrixLePow := mul_le_mul_of_nonneg_left (hZT.trans (le_self_pow₀ (by linarith) (by norm_num))) (by linarith)
      int := fun m μ => toSubringMembership_5 F k m μ
      completionIdentity := fun m μ h => by
        have := powLeAdd_18 F k m μ (by linarith) h
        rw [hA] at this
        exact ⟨this.1, this.2.1⟩
      eq := fun τ' h => addIdentity_526 F k h
      X := F.X.X k
      T₀ := T₀ F k
      T₁ := F.X.X (k + 1)
      hCardLeExp := cardInProof_138
      hCardLeExp_2 := cardExpIdentity
      valuationIdentity_2 := hTypeInProof_8
      U := sizeInProof_5 F k
      noneInProof := hIsOpenImmersionEqHU
      inlInProof_10 := fun a => by
        rcases a with i | i
        · rw [sizeIdentity_10]
          intro ω ω' h
          exact congrFun (congrArg Prod.fst h) i
        · rw [sizeEqAdd_2]
          intro ω ω' h
          exact congrFun (congrArg Prod.snd h) i
      inrInProof_3 := fun b => by
        obtain ⟨⟩ := b
        rw [sizeEqAdd]
        exact ExportDependsOnTheory.submoduleInjectiveSubmodule _
      hPowLeAlgebraicNumbers := hAlgOfSizeIdentity_6
      submoduleZMod_29 := submoduleZMod_29
      hAlgebraicNumbersLeCard := hCardIdentity_38 }
  have hw := logPos F hZT
  have sizesInProof_7 : divisorsImage.AddMonoidAlgebraCondition (E.expInProof_12 F.i) (expInProof_70 E F.i) := fun m μ h => by
    have := powLeAdd_18 F k m μ (by linarith) h
    exact ⟨this.2.2.1, this.2.2.2⟩
  have hu : E.p.1.ι (F.τ • ((F.S.P : ℕ) : 𝓞 L)) = 0 := by
    have h1 : F.τ • ((F.S.P : ℕ) : 𝓞 L) = ((F.S.P : ℕ) : 𝓞 L) := by
      first
        | simp
        | exact map_natCast (MulSemiringAction.toRingHom _ _ F.τ) _
    rw [h1, hSP]
    exact ZeroFreeHalfPlane.Field.ringHomMembership _
  have hu0 : E.p.1.ι (F.τ • (0 : 𝓞 L)) = 0 := by rw [_root_.smul_zero, map_zero]
  have hl : Real.log (1 + NumberField.house ((((F.S.P : ℕ) : 𝓞 L)) : L)) ≤ E.sc.T := by
    have h1 : NumberField.house ((((F.S.P : ℕ) : 𝓞 L)) : L) = (F.S.P : ℝ) := by
      have := NumberField.house_intCast (K := L) (F.S.P : ℤ)
      simpa using this
    rw [h1]
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + F.S.P by positivity)
    have h3 : (F.S.P : ℝ) ≤ E.sc.T := by rw [hSP]; exact hPdimT
    linarith
  have hAlgebraMapNeZero : Real.log (1 + NumberField.house (((0 : 𝓞 L)) : L)) ≤ E.sc.T := by
    have h1 : NumberField.house (((0 : 𝓞 L)) : L) = 0 := by simp [NumberField.house]
    rw [h1]; simp; linarith
  have hLocEqBy : Loc (E.w.submoduleInProof_5 1 (F.X.X' k)) := Loc.comp hHNames_2.1 (fun z : expIdentity E.w.D (F.S.N k) => lieLeNorm (E.w.linearIndependentMemSubmodule 1) z)
  have hLocEqBy_4 : Loc (E.w.submoduleInProof_5 1 (F.X.X k)) := Loc.comp hBoundedDegreeIdentity.1 (fun z : expIdentity E.w.D (F.S.N k) => lieLeNorm (E.w.linearIndependentMemSubmodule 1) z)
  have hp1 : eventProbability (fun o => E.w.submoduleInProof_5 1 (F.X.X' k) o ≠
      E.w.submoduleInProof_5 1 (F.X.X k) o + ((F.S.P : ℕ) : 𝓞 L) * E.w.submoduleInProof_5 1 (sizeInProof_5 F k (.inr ())) o) ≤ E.sc.τ / 4 := by
    rw [sizeEqAdd]; exact aMemT F hk h4
  have hp0 : eventProbability (fun o => E.w.submoduleInProof_5 1 (F.X.X k) o ≠
      E.w.submoduleInProof_5 1 (F.X.X k) o + (0 : 𝓞 L) * E.w.submoduleInProof_5 1 (sizeInProof_5 F k (.inr ())) o) ≤ E.sc.τ / 4 := by
    have : eventProbability (fun o => E.w.submoduleInProof_5 1 (F.X.X k) o ≠
        E.w.submoduleInProof_5 1 (F.X.X k) o + (0 : 𝓞 L) * E.w.submoduleInProof_5 1 (sizeInProof_5 F k (.inr ())) o) = 0 := by simp [eventProbability]
    rw [this]; linarith [E.sc.valuePos_2]
  have hS := hc₀ E.w E.cp E.p E.S
  exact hS (ArtinLSeries.UltrafilterTendstoAtTopRepData.depth E.sc F.m') E.g (ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.RpowNonnegCondition.mono E.w (by omega) E.logBound) hPdimT
    (Spec k F.S.r) Unit (ExpIdentityCarrier F k) (expIdentity E.w.D (F.S.N (k + 1))) (F.S.N k) (AlgebraicNumbersImpl F k) divisorsImage
    (E.expInProof_12 F.i) (expInProof_70 E F.i) hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 sizesInProof_7
    ((F.S.P : ℕ) : 𝓞 L) 0 hu hu0 hl hAlgebraMapNeZero (E.w.submoduleInProof_5 1 (F.X.X' k)) (E.w.submoduleInProof_5 1 (F.X.X k)) hLocEqBy hLocEqBy_4 hp1 hp0
    (normLeBoundedContinuousFunction F (k + 1)) (normLeBoundedContinuousFunction F k) hx1 hx0

end ArtinLSeries.LocalResolutionData.REqIsGaloisTheory

end

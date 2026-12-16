module

public import P.ResidueBoxFamilies.OrderReduction.BoxEvalAddMonoidHom
public import P.ResidueBoxFamilies.OrderReduction.OrderReductionHypotheses
public import P.ResidueBoxFamilies.OrderReduction.PadicAlgCl
public import P.ResidueBoxFamilies.OrderReduction.ZModEqSpanRange
public import P.ResidueBoxFamilies.OrderReduction.LamEqMul
public import P.ResidueBoxFamilies.OrderReduction.MatrixInProofShift
public import P.ResidueBoxFamilies.OrderReduction.SubmoduleMatrix
public import P.ResidueBoxFamilies.OrderReduction.OfApplyMatrix2
public import P.LogMeasureWeights.ConePointAverages.DistLeCard
public import P.LogMeasureWeights.ConePointAverages.MatrixCondition
public import P.PrimeDigitModels.FibDistanceBounds.SpanRangeIdentity
public import P.LogMeasureWeights.ConePointAverages.ValuationIdentity
public import P.ResidueConePoints.ProjectiveLinePoints.OnePoint

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.HNcardCoeUnitOfCoprimeTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxShearEstimates.RangeEqTopOfSurjectiveEvalAddTheory ArtinLSeries.CoeLeCoeLeTsubOfAddLeRightTheory

theorem existsLamOrderReductionHypotheses : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {Θ : ℝ}
    {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] {e : InjectiveElimCondition Pl rInProof_4 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ}
    {Hn J ϖ lam : ℝ} {t : ℝ≥0} {wi : ℤ},
    OrderReductionHypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t → padicAlgCl c Θ sc h η (Fintype.card σ) → (m : ℝ) ≤ Θ →
    sc.T ^ c ≤ (t : ℝ) → AlgNumberFieldDegPadicValNatData a ν Hn wi →
    ∀ π, SubmoduleZModCondition_29 w sc ν a wi t (ofApply h η (matrixInProof_118 A f) (e.up π)) (ofApply h η (matrixInProof_118 A f) (e.lo π))
      (ofApply h η (matrixInProof_148 e h η lam A f) (e.up π)) (ofApply h η (matrixInProof_148 e h η lam A f) (e.lo π))
      (Θ * Real.sqrt η / 2) := by
  refine ⟨1, ?_⟩
  intro w sc h η m k₀ k₁ Θ σ Pl rInProof_4 _ _ _ _ e f A q a k ν Hn J ϖ lam t wi hH hMaxEqBy_2 hMBound_6 tendstoFilter_6 hEvalGtElim π
  classical
  have hValueNonneg_21 : 0 < η := hH.hValuePos_2
  have ht0Impl : (0 : ℝ) < t := by exact_mod_cast hH.valuePos_5
  have listHeightLog : 0 < h := lt_of_lt_of_le ht0Impl hH.wLeV
  have hOneStrictBound_2 : 1 ≤ Θ := by
    have coefficientNormMvPolynomial : (3 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (3 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hH.subfieldIdentity_2.1
    have hExpIdentity_2 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hl : 1 ≤ Real.log sc.T := by
      rw [Real.le_log_iff_exp_le (by linarith)]; linarith
    linarith [hMaxEqBy_2.logBound_22]
  have hOneBound_22 : η ≤ 1 := by
    have h1 := hMaxEqBy_2.hLe_3
    have h2 : Θ ^ (-((1 : ℕ) : ℝ)) ≤ 1 := by
      rw [Nat.cast_one, Real.rpow_neg_one]; exact inv_le_one_of_one_le₀ hOneStrictBound_2
    linarith
  have hk3 : 3 ≤ k := hH.powLeCur
  have hA2 : (1 / 2 : ℝ) ≤ A := by exact_mod_cast hH.rBound_4
  have hsa : MeasurableCondition sc.n (ofApply h η (matrixInProof_118 A f) (e.up π)) :=
    measurableCondition_4 (MatrixInProof.measurableConditionOfApply (hH.ok _) h η) hH.natAbsLeSubgroup
  have hslImpl : MeasurableCondition sc.n (ofApply h η (matrixInProof_118 A f) (e.lo π)) :=
    measurableCondition_4 (MatrixInProof.measurableConditionOfApply (hH.ok _) h η) hH.natAbsLeSubgroup
  have hX : MeasurableCondition sc.n (ofApply h η (matrixInProof_148 e h η lam A f) (e.up π)) :=
    measurableCondition_4 (MatrixInProof.measurableConditionOfApply (lamInProof_21 hH _) h η) hH.natAbsLeSubgroup
  have hY : MeasurableCondition sc.n (ofApply h η (matrixInProof_148 e h η lam A f) (e.lo π)) :=
    measurableCondition_4 (MatrixInProof.measurableConditionOfApply (lamInProof_21 hH _) h η) hH.natAbsLeSubgroup
  have hint : ∀ j μ, ofApply h η (matrixInProof_118 A f) (e.lo π) j μ ≤ ofApply h η (matrixInProof_118 A f) (e.up π) j μ ∧
      ofApply h η (matrixInProof_118 A f) (e.up π) (j + 1) μ ≤ ofApply h η (matrixInProof_118 A f) (e.lo π) j μ := by
    intro j μ
    rcases le_or_gt μ 0 with hμ | hμ
    · simp [ofApplyEqZero_4 _ hμ]
    · rw [ofApplyEqLog _ _ hμ, ofApplyEqLog _ _ hμ, ofApplyEqLog _ _ hμ]
      obtain ⟨p1, p2⟩ := hH.finsuppEqAdd π (⌈Real.log (μ / h) / η⌉ - 1)
      constructor
      · apply mul_le_mul_of_nonneg_left _ bot_le
        split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
      · apply mul_le_mul_of_nonneg_left _ bot_le
        split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  have hMatrixBound_18 : ∀ j μ, (t • ofApply h η (matrixInProof_118 A f) (e.lo π)) j μ ≤ (t • ofApply h η (matrixInProof_118 A f) (e.up π)) j μ ∧
      (t • ofApply h η (matrixInProof_118 A f) (e.up π)) (j + 1) μ ≤ (t • ofApply h η (matrixInProof_118 A f) (e.lo π)) j μ := by
    intro j μ
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_le_mul_of_nonneg_left (hint j μ).1 bot_le, mul_le_mul_of_nonneg_left (hint j μ).2 bot_le⟩
  have hMatrixBound : ∀ j μ, (t • ofApply h η (matrixInProof_118 A f) (e.up π)) j μ = (t • ofApply h η (matrixInProof_118 A f) (e.lo π)) j μ ∨
      (2 * μ / k ≤ ((t • ofApply h η (matrixInProof_118 A f) (e.up π)) j μ : ℝ) - (t • ofApply h η (matrixInProof_118 A f) (e.lo π)) j μ ∧
        ((t • ofApply h η (matrixInProof_118 A f) (e.up π)) j μ : ℝ) - (t • ofApply h η (matrixInProof_118 A f) (e.lo π)) j μ ≤ μ) := by
    intro j μ
    rcases le_or_gt μ 0 with hμ | hμ
    · left; simp [ofApplyEqZero_4 _ hμ]
    simp only [Pi.smul_apply, smul_eq_mul, ofApplyEqLog _ _ hμ]
    obtain ⟨p1, p2⟩ := hH.finsuppEqAdd π (⌈Real.log (μ / h) / η⌉ - 1)
    by_cases hu : j < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1) <;>
      by_cases hl : j < f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1)
    · left; simp [hu, hl]
    · right
      have hD : j = f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) ∧
          f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1) := by omega
      obtain ⟨-, hHNcard_2, formHeightInProof_9, -⟩ := jLtExp_2 hH π j hμ hD
      simp only [hu, hl, if_true, if_false, mul_one, mul_zero, NNReal.coe_mul, NNReal.coe_zero, sub_zero]
      have hA1 : (A : ℝ) ≤ 1 := by exact_mod_cast hH.powBoundInProof_5
      have hk0Impl : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have hlam : lam = k * (t : ℝ) := hH.univIdentity
      have hLamEqPowBound : 16 * h ≤ lam := hH.powBoundInProof_15
      constructor
      · rw [div_le_iff₀ hk0Impl]
        have : (t : ℝ) * A * k = A * lam := by rw [hlam]; ring
        rw [this]
        nlinarith
      · have : (t : ℝ) * A ≤ t := by nlinarith
        linarith [hH.wLeV]
    · exfalso; omega
    · left; simp [hu, hl]
  obtain ⟨hbSImpl, triMapIntCastEq, hConeBoundMeasurableCondition⟩ := coneBound_2 (k := k) (measurableCondition_2 hsa t) (measurableCondition_2 hslImpl t) hMatrixBound_18 hMatrixBound
  have hfin : η / 4 * Real.sqrt (m * Real.log (2 * h / h)) + η / 4 * Real.sqrt (m * Real.log (2 * h / h)) ≤
      Θ * Real.sqrt η / 2 := by
    have hl2Impl : Real.log (2 * h / h) = Real.log 2 := by rw [mul_div_assoc, div_self listHeightLog.ne', mul_one]
    rw [hl2Impl]
    have hLogIdentity_3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hLogNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hsq : Real.sqrt (m * Real.log 2) ≤ Real.sqrt Θ :=
      Real.sqrt_le_sqrt (by nlinarith)
    have existsCongr : Real.sqrt η * Real.sqrt η = η := Real.mul_self_sqrt hValueNonneg_21.le
    have hCarrierBound : Real.sqrt Θ * Real.sqrt Θ = Θ := Real.mul_self_sqrt (by linarith)
    have hSubalgebraEqMulNonneg : Real.sqrt η ≤ 1 := Real.sqrt_le_one.mpr hOneBound_22
    have hSupportEqMemCoe : 1 ≤ Real.sqrt Θ := Real.one_le_sqrt.mpr hOneStrictBound_2
    have hSqrtEqSqrtNonneg_9 : 0 ≤ Real.sqrt η := Real.sqrt_nonneg η
    have key : η * Real.sqrt Θ ≤ Θ * Real.sqrt η := by
      have hle : Real.sqrt η ≤ Real.sqrt Θ := le_trans hSubalgebraEqMulNonneg hSupportEqMemCoe
      have e1 : η * Real.sqrt Θ = Real.sqrt η * (Real.sqrt η * Real.sqrt Θ) := by
        linear_combination (-Real.sqrt Θ) * existsCongr
      have e2 : Θ * Real.sqrt η = Real.sqrt Θ * (Real.sqrt η * Real.sqrt Θ) := by
        linear_combination (-Real.sqrt η) * hCarrierBound
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right hle (mul_nonneg hSqrtEqSqrtNonneg_9 (Real.sqrt_nonneg Θ))
    calc η / 4 * Real.sqrt (m * Real.log 2) + η / 4 * Real.sqrt (m * Real.log 2)
        = η * Real.sqrt (m * Real.log 2) / 2 := by ring
      _ ≤ η * Real.sqrt Θ / 2 := by gcongr
      _ ≤ Θ * Real.sqrt η / 2 := by linarith
  refine unfoldFilterFalseOfMem _ _ (by norm_num) _ fun P h7 => ?_
  intro E₁ E₂ hU hInjectiveEqAlgebraMap ha0 _ z hz
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI := (w.core P).dense
  have hcone : ∀ (b : ℕ → ℝ → ℝ≥0) (E : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n)),
      w.coneImpl P sc.n b E = (w.core P).evalEqZero_2 (spanRange (w.sys P h7) sc.n b E) := fun b E => by
    simp only [PairMemDomUpperData.coneImpl, dif_pos h7]
  have hInjectiveIdentity_21 : Function.Injective fun v => ((ν v : ℤ) : ZMod (P : ℕ)) := by
    intro v v' hvv
    apply hInjectiveEqAlgebraMap
    have := congrArg (algebraMap (ZMod (P : ℕ)) (AlgebraicClosure (ZMod (P : ℕ)))) hvv
    simpa [map_intCast] using this
  have hNcard : (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))).card = k := by
    rw [Finset.card_image_of_injective _ (fun v v' hvv => hInjectiveIdentity_21 (OnePoint.coe_injective hvv))]
    simp
  have hAsIdealIffValuation : ((a : ℕ) : ZMod (P : ℕ)) ≠ 0 := by
    intro h0
    apply ha0
    have := congrArg (algebraMap (ZMod (P : ℕ)) (AlgebraicClosure (ZMod (P : ℕ)))) h0
    simpa [map_natCast] using this
  have presheafInProof_2 : IsUniformLocal (fun ω => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
      (E₁ ω + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) + E₂ ω) := by
    have haU : IsUnit ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) := by
      have hnd : ¬ (P : ℕ) ∣ a := fun hd => hAsIdealIffValuation ((ZMod.natCast_eq_zero_iff a P).2 hd)
      have hcop : Nat.Coprime a ((P : ℕ) ^ sc.n) :=
        Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd P.2).2 hnd).symm
      exact ⟨ZMod.unitOfCoprime a hcop, ZMod.coe_unitOfCoprime a hcop⟩
    have hg : IsUnit (!![((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)),
        ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) * ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) + 1; 0, 1]) := by
      rw [Matrix.isUnit_iff_isUnit_det]
      simpa [Matrix.det_fin_two_of] using haU
    have h := (LevelLift.zModGt_6 hU hg).computableGt
    convert h using 1
    funext ω
    simp [natDegreeNeEval, Fin.sum_univ_two]
    ring
  have hU2Impl : IsUniformLocal E₂ := hU.snd
  have hzvImpl : ∀ v, z (((ν v : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) =
      (w.core P).evalEqZero_2 (Cone.labSpanRange (w.sys P h7) sc.n (t • ofApply h η (matrixInProof_118 A f) (e.up π))
        (t • ofApply h η (matrixInProof_118 A f) (e.lo π)) E₁ E₂ (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) := by
    intro v
    have hF := matrixConditionGtZMod (p := (P : ℕ)) E₁ E₂ (ν v)
    have hL := Cone.OnePointConeTheory.MatrixCondition_2.valuationIdentity_2 hF hU
    rw [hz v, Cone.spanRangeIdentity_6 (w.sys P h7) (measurableCondition_2 hsa t) (measurableCondition_2 hslImpl t)
      (fun m' μ _ => hMatrixBound_18 m' μ) hU hF, hcone, hcone, Cone.matrixMatrixMembershipMem (w.sys P h7) hsa t hL.computableGt,
      Cone.matrixMatrixMembershipMem (w.sys P h7) hslImpl t hL.snd, ← RadialMetricAction.boxIdentity, Core.isometryDistEqEq, Core.coneIdentityMatrixEq]
  have hSLeUniv := univIdentity_46 (w.core P) ν
    (fun u => Cone.labSpanRange (w.sys P h7) sc.n (t • ofApply h η (matrixInProof_118 A f) (e.up π))
        (t • ofApply h η (matrixInProof_118 A f) (e.lo π)) E₁ E₂ u) z hzvImpl
    ((wi : ZMod (P : ℕ)) + ((a : ℕ) : ZMod (P : ℕ))⁻¹)
  have hptImpl : ((((wi : ℤ) : AlgebraicClosureZMod P) + ((a : ℕ) : AlgebraicClosureZMod P)⁻¹ : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) =
      ((algebraMap (ZMod (P : ℕ)) (AlgebraicClosure (ZMod (P : ℕ)))
        ((wi : ZMod (P : ℕ)) + ((a : ℕ) : ZMod (P : ℕ))⁻¹) : AlgebraicClosure (ZMod (P : ℕ))) :
          OnePoint (AlgebraicClosure (ZMod (P : ℕ)))) := by
    simp [map_add, map_inv₀, map_intCast, map_natCast]
  have hcs := Cone.cardIdentity_9 (w.sys P h7) w.fueterPolyaConjectureStatement (measurableCondition_2 hsa t) (measurableCondition_2 hslImpl t)
    (fun i μ _ => hMatrixBound_18 i μ) (by rw [hNcard]; exact hk3) (fun m' μ _ => by rw [hNcard]; exact hMatrixBound m' μ) hU
    (AbsSubLeExpectEqSumDivCardTheory.indepGt hU.1) (y := fun _ => (0 : (w.core P).W'.M.F)) (fun _ _ => submoduleMatrix_12 _)
    (((wi : ZMod (P : ℕ)) + ((a : ℕ) : ZMod (P : ℕ))⁻¹ : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))
  simp only [boxEqTop] at hcs
  rw [hNcard, show fibZMod (P : ℕ) _ (fun _ => (0 : (w.core P).W'.M.F)) _ = 0 from WiExistsFinSuccTheory.valueEqZero_38 _ _,
    boxEqTop] at hcs
  rw [hptImpl, hSLeUniv, hcs, ← Core.isometryDistEqEq, smul_smul]
  have zeroLeCardDistinct : ((k : ℝ≥0) * t)⁻¹ * (k : ℝ≥0) = t⁻¹ := by
    have hk0Impl : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    field_simp
  rw [zeroLeCardDistinct, zModEqSpanRange_2 (w.sys P h7) hbSImpl triMapIntCastEq (fun i μ _ => hConeBoundMeasurableCondition i μ) hU wi a hAsIdealIffValuation, RadialMetricAction.boxIdentity,
    ← Cone.matrixMatrixMembershipMem (w.sys P h7) hbSImpl _ presheafInProof_2, ← Cone.matrixMatrixMembershipMem (w.sys P h7) triMapIntCastEq _ hU2Impl, hcone, hcone, ← Core.coneIdentityMatrixEq,
    (w.core P).isometryInProof.dist_eq]
  refine (distBound _ _ _ _).trans (le_trans (add_le_add ?_ ?_) hfin)
  · exact distLeSqrt_11 (w.sys P h7) (measurableCondition_2 hbSImpl _) hX presheafInProof_2 listHeightLog (by linarith) (by linarith)
      (fun i μ => (ofApplyMatrix_3 hH π i μ).1) (fun i μ hNeInProof => (ofApplyMatrix_3 hH π i μ).2 hNeInProof)
  · exact distLeSqrt_11 (w.sys P h7) (measurableCondition_2 triMapIntCastEq _) hY hU2Impl listHeightLog (by linarith) (by linarith)
      (fun i μ => (ofApplyMatrix hH π i μ).1) (fun i μ hNeInProof => (ofApplyMatrix hH π i μ).2 hNeInProof)

end ArtinLSeries.BoxShearEstimates.HNcardCoeUnitOfCoprimeTheory

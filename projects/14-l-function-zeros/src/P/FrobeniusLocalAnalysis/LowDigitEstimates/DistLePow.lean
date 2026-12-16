module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.IndicatorOfNotMemIfNeg
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.LocalResolutionDataMatrix3
public import P.GaloisResidueFamilies.DepthFamilyDistances.DistLePow2
public import P.GaloisResidueFamilies.DepthFamilyDistances.PowLeMatrix
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.Sector
public import P.GaloisReductionEstimates.FiltrationReduction.DistBound
public import P.GaloisReductionEstimates.FiltrationReduction.ResIdentity
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.Framework.SubmoduleSystems.L2Filtrations.CompStep
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.IsGaloisNeZeroTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem unfoldLe_4 (E : LocalResolutionData L) (f : MvPolynomialSubringCondition L) (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) (τ : L ≃ₐ[ℚ] L) (j : ℕ) :
    logInProof_65 E f A τ j ≤ f τ j := by
  unfold logInProof_65
  split_ifs <;> omega

theorem disjointUnionBound_5 (E : LocalResolutionData L) (f : MvPolynomialSubringCondition L) {A : Finset ((L ≃ₐ[ℚ] L) × ℕ)}
    {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∉ A) :
    E.disjointUnionImpl (logInProof_65 E f A) + E.disjointUnionImpl (logInProof_81 E f V) ≤ E.disjointUnionImpl f := by
  unfold LocalResolutionData.disjointUnionImpl logInProof_81 logInProof_65
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun τ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2 h2
  · rw [Finset.mem_singleton] at h2
    exact absurd (h2.2 ▸ h1.2) hV
  all_goals omega

theorem leTransMulLeMulRight_2 (E : LocalResolutionData L) {m r r' q : ℕ} (hr : r' ≤ r) (h : E.NumberFieldCloseLogHeightSetupData m r q) : E.NumberFieldCloseLogHeightSetupData m r' q :=
  ⟨h.1, le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right E.p.1.P.prop.pos hr)) h.2.1, h.2.2⟩

theorem emptyExpIdentity (E : LocalResolutionData L) {q : ℕ} [NeZero q] {X : MixedSampleSpace → expIdentity E.w.D q} (hX : IsUniformLocal X) :
    E.LocalResolutionDataCondition (q := fun _ : Option Empty => q) (fun _ => X) := by
  let e : expIdentity E.w.D q ≃ (Option Empty → expIdentity E.w.D q) :=
    { toFun := fun x _ => x
      invFun := fun g => g none
      left_inv := fun _ => rfl
      right_inv := fun g => funext fun i => by
        cases i with
        | none => rfl
        | some x => exact x.elim }
  exact ExportDependsOnTheory.submoduleIndep hX e

theorem univIdentity_72 : (Finset.univ : Finset (Option Empty)) = {none} := by
  ext i
  cases i with
  | none => exact iff_of_true (Finset.mem_univ _) (Finset.mem_singleton_self _)
  | some x => exact x.elim

theorem emptyIdentity_12 (E : LocalResolutionData L) (a : MeasurableBddAboveCarrier L) (q : ℕ) [NeZero q] (X : MixedSampleSpace → expIdentity E.w.D q) :
    E.spanUniv (fun _ : Option Empty => a) (fun _ => q) (fun _ => X) = E.ℛ.fractionRingAlgebraMap a q X := by
  unfold LocalResolutionData.spanUniv boxSum
  rw [univIdentity_72, Finset.toList_singleton]
  simp [RadialMetricAction.boxEqTop]

theorem valueEqZero_1349 (E : LocalResolutionData L) {m q : ℕ} [NeZero q] {a : MeasurableBddAboveCarrier L} {X : MixedSampleSpace → expIdentity E.w.D q} (h1 : 1 ≤ m)
    (hn : m ≤ E.sc.n) (ha : MeasurableBddAboveCarrier.subringInProof_3 E.g m a) (hq : IntegralIdentityLogCondition E.w E.sc m q) (hX : IsUniformLocal X) :
    (E.ℛ.fractionRingAlgebraMap a q X).firstMoment = 0 :=
  (E.indep.size _ _ ⟨m, q, inferInstance, a, a, X, h1, hn, ha, ha, hq, hX, rfl⟩).1.1

theorem yIdentity_74 (E : LocalResolutionData L) {y : E.w.W.M.F} (h : y.firstMoment = 0) : y.shiftByNegFirstMoment = y := by
  unfold L2Filtration.shiftByNegFirstMoment
  rw [h, neg_zero]
  exact L2Filtration.natAbsEqX y

open Classical in
theorem distLePow_46 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m q : ℕ) [NeZero q] (v : PrimesResLargeErrData L) (f : MvPolynomialSubringCondition L) (X : MixedSampleSpace → expIdentity E.w.D q), 1 ≤ m → (m : ℝ) ≤ E.Z →
      m ≤ E.sc.n → (∀ τ j, f τ j ≤ m) → MeasurableBddAboveCarrier.subringInProof_3 E.g m (E.coneAckMembershipNe v) →
      (∀ τ j μ, E.coneAckMembershipNe v τ j μ ≤ E.idealInclusion f τ j μ) → IntegralIdentityLogCondition E.w E.sc m q → E.NumberFieldCloseLogHeightSetupData m (E.disjointUnionImpl f) q → IsUniformLocal X →
      dist (E.rangeInclusion (E.coneAckMembershipNe v) q X) (boxSum E.kernelInProof fun V => E.rangeInclusion (E.coneAckMembershipNe (E.logInProof_41 v V)) q X) ≤
        (E.Z ^ k)⁻¹ := by
  intro k
  obtain ⟨c₁, hc₁⟩ := ArtinLSeries.LocalResolutionData.localResolutionDataMatrix_2 hH 0 (2 * k + 6)
  refine ⟨max c₁ (2 * k + 8), ?_⟩
  intro E hE m q _ v f X hMeasurableConstIdentity realInProof_34 hmn hf hon hle hadm hCardBound_12 hX
  have hCoeffMemExpBound : E.SubringLamCondition c₁ := LocalResolutionData.SubringLamCondition.mono (le_max_left _ _) hE
  have hcR : 2 * k + 8 ≤ E.matrixInProof_11 := le_trans (le_max_right _ _) hE.1
  have hc1 : 1 ≤ E.matrixInProof_11 := by omega
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hZ0 : (0 : ℝ) < E.Z := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < E.sc.T := by linarith
  have hZT : E.Z ≤ E.sc.T :=
    le_trans (le_self_pow₀ hZ1 (by omega : 2 * k + 8 ≠ 0))
      (le_trans (pow_le_pow_right₀ hZ1 (le_max_right c₁ (2 * k + 8))) hE.2.1)
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (E.Z ^ (k + 3))⁻¹ := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hx1 : x ≤ 1 := by rw [hx]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hZ1)
  have hx2 : x ^ 2 = (E.Z ^ (2 * k + 6))⁻¹ := by
    rw [hx, inv_pow, ← pow_mul]
    ring_nf
  have hEBound : E.sc.e * E.sc.T ^ 2 ≤ x ^ 2 := by
    rw [hx2]
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right E.logBound.1.1.1 (by positivity)
      _ ≤ (E.sc.T ^ (2 * k + 6 + 2))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by omega)))
            (by positivity)
      _ = (E.sc.T ^ (2 * k + 6))⁻¹ := by
          rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (E.Z ^ (2 * k + 6))⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hZ0.le hZT _)
  have initInProof_2 : ∀ a : MeasurableBddAboveCarrier L, MeasurableBddAboveCarrier.subringInProof_3 E.g m a → lamInProof E.w E.sc E.matrixInProof_11 E.B m a :=
    fun a ha => ⟨hMeasurableConstIdentity, hmn, E.g, E.logBound, E.hMulLeB, ha⟩
  have hSubringIdentity_59 : ∀ s, MeasurableBddAboveCarrier.subringInProof_3 E.g m (E.coneAckMembershipNe (logInProof_67 E v s)) := fun s => subringInProof_184 E hon s
  have hSubringEqBy_25 : ∀ V, MeasurableBddAboveCarrier.subringInProof_3 E.g m (E.coneAckMembershipNe (E.logInProof_41 v V)) := by
    intro V
    rw [← localResolutionDataIfPosEq]
    exact subringInProof_184 E hon {V}
  have step : ∀ (s : Finset ((L ≃ₐ[ℚ] L) × ℕ)) (V : (L ≃ₐ[ℚ] L) × ℕ), V ∉ s → ∀ Y : E.S.R.F,
      dist (E.rangeInclusion (E.coneAckMembershipNe (logInProof_67 E v (insert V s))) q X) (E.rangeInclusion (E.coneAckMembershipNe (E.logInProof_41 v V)) q X ⊞₂ Y) ≤
        3 * x + dist (E.rangeInclusion (E.coneAckMembershipNe (logInProof_67 E v s)) q X) Y := by
    intro s V hV Y
    have hab : MeasurableBddAboveCarrier.subringInProof_3 E.g m (E.coneAckMembershipNe (logInProof_67 E v s) + E.coneAckMembershipNe (E.logInProof_41 v V)) := by
      rw [← insertEqAdd_2 E v hV]
      exact hSubringIdentity_59 _
    rw [insertEqAdd_2 E v hV]
    set a := E.coneAckMembershipNe (logInProof_67 E v s) with mvPowerSeriesSlice
    set b := E.coneAckMembershipNe (E.logInProof_41 v V) with hcposInProof_3
    have hA : MeasurableBddAboveCarrier.subringInProof_3 E.g m a := hSubringIdentity_59 s
    have hB : MeasurableBddAboveCarrier.subringInProof_3 E.g m b := hSubringEqBy_25 V
    set maxMatrix := E.ℛ.fractionRingAlgebraMap a q X with hya
    set yb := E.ℛ.fractionRingAlgebraMap b q X with hyb
    have h1 : dist (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap (a + b) q X)) (E.S.polynomialIdentity (maxMatrix ⊞₂ yb)) ≤ x := by
      refine le_trans (E.S.res.distBound_9 _ _) ?_
      refine le_trans (QuantitativeNeZeroSubmoduleDepthData.SumToFinsetLeDivSelfTheory.distLePow_4 E.ℛ hc1 (initInProof_2 a hA) (initInProof_2 b hB) (initInProof_2 _ hab) hadm hX) ?_
      nlinarith
    have hca : maxMatrix.shiftByNegFirstMoment = maxMatrix := yIdentity_74 E (valueEqZero_1349 E hMeasurableConstIdentity hmn hA hadm hX)
    have hcb : yb.shiftByNegFirstMoment = yb := yIdentity_74 E (valueEqZero_1349 E hMeasurableConstIdentity hmn hB hadm hX)
    have hResIdentity_19 : (E.S.res.resInProof maxMatrix).shiftByNegFirstMoment = E.S.res.resInProof maxMatrix := by rw [← E.S.res.resIdentity_6, hca]
    have hResIdentity_16 : (E.S.res.resInProof yb).shiftByNegFirstMoment = E.S.res.resInProof yb := by rw [← E.S.res.resIdentity_6, hcb]
    have prodMulDistribHprod : dist (E.S.polynomialIdentity (maxMatrix ⊞₂ yb)) (E.S.polynomialIdentity maxMatrix ⊞₂ E.S.polynomialIdentity yb) ^ 2 ≤
        2 * (conePairing (E.S.polynomialIdentity maxMatrix) (E.S.polynomialIdentity yb) - conePairing maxMatrix yb) := by
      have h := ArtinLSeries.LamDenseIsDenseLamData.distLeMatrix_8 E.S.res maxMatrix yb
      rw [hResIdentity_19, hResIdentity_16, hca, hcb] at h
      exact h
    have hneg : -(E.sc.e * E.sc.T ^ 2) ≤ conePairing maxMatrix yb :=
      QuantitativeNeZeroSubmoduleDepthData.IsGaloisDistTriangleTheory.powLeMatrix_5 E.ℛ hc1 (initInProof_2 a hA) (initInProof_2 b hB) hadm hadm hX hX
    have coeffInProof_52 := disjointUnionBound_5 E f hV
    have hPowEqLeTrans_7 : ((E.disjointUnionImpl (logInProof_65 E f s) + E.disjointUnionImpl (logInProof_81 E f V) : ℕ) : ℝ) ≤ E.Z ^ 3 := by
      have h3 := disjointUnionBound E realInProof_34 hf
      have h4 : ((E.disjointUnionImpl (logInProof_65 E f s) + E.disjointUnionImpl (logInProof_81 E f V) : ℕ) : ℝ) ≤ (E.disjointUnionImpl f : ℝ) := by
        exact_mod_cast coeffInProof_52
      have h5 : (0 : ℝ) ≤ E.Z ^ 3 := by positivity
      linarith
    have hsdImpl : E.NumberFieldCloseLogHeightSetupData m (E.disjointUnionImpl (logInProof_65 E f s) + E.disjointUnionImpl (logInProof_81 E f V)) q := leTransMulLeMulRight_2 E coeffInProof_52 hCardBound_12
    have hJImpl := emptyExpIdentity E hX
    have hpr : ∀ i : Option Empty,
        eventProbability (fun ω => E.finrankBound (E.disjointUnionImpl (logInProof_65 E f s) + E.disjointUnionImpl (logInProof_81 E f V)) ((fun _ => X) i) ω ≠
          E.submoduleExpIdentity_6 1 (E.disjointUnionImpl (logInProof_65 E f s) + E.disjointUnionImpl (logInProof_81 E f V)) (q := fun _ => q) (fun _ => X) i ω) ≤
          E.sc.τ / 16 := by
      intro i
      rw [ExportDependsOnTheory.valueEqZero_26]
      · have := E.sc.valuePos_2
        positivity
      · intro ω h
        apply h
        cases i with
        | none =>
          simp only [LocalResolutionData.submoduleExpIdentity_6, univIdentity_72, Finset.sum_singleton, Matrix.one_apply_eq, one_smul]
        | some x => exact x.elim
    have hEmptyEqBy : ∀ (i : Option Empty) τ j μ', (fun _ : Option Empty => b) i τ j μ' ≤ E.idealInclusion (logInProof_81 E f V) τ j μ' := by
      intro _ τ j μ'
      simp only [hcposInProof_3]
      rw [← localResolutionDataIfPosEq]
      exact idealInclusionBound_2 E hle {V} τ j μ'
    have ho := hc₁ E hCoeffMemExpBound (μ := Empty) m (logInProof_65 E f s) (logInProof_81 E f V) (fun _ => a) (fun _ => b) 1
      (fun _ => q) (fun _ => q) (fun _ => X) (fun _ => X) (Or.inl rfl) (by simp) hMeasurableConstIdentity realInProof_34 hmn
      (fun τ j => (unfoldLe_4 E f s τ j).trans (hf τ j)) (fun τ j => (unfoldLe_4 E f {V} τ j).trans (hf τ j))
      (ifNegHV E f f hV) hPowEqLeTrans_7 (fun _ => ⟨hMeasurableConstIdentity, hmn, realInProof_34, hA, hadm⟩) (fun _ => ⟨hMeasurableConstIdentity, hmn, realInProof_34, hB, hadm⟩)
      (fun _ => idealInclusionBound_2 E hle s) hEmptyEqBy (fun _ => hsdImpl) (fun _ => hsdImpl) hJImpl hJImpl hpr
    rw [emptyIdentity_12, emptyIdentity_12, ← hx2] at ho
    have h2 : dist (E.S.polynomialIdentity (maxMatrix ⊞₂ yb)) (E.S.polynomialIdentity maxMatrix ⊞₂ E.S.polynomialIdentity yb) ≤ 2 * x := by
      have hd := dist_nonneg (x := E.S.polynomialIdentity (maxMatrix ⊞₂ yb)) (y := E.S.polynomialIdentity maxMatrix ⊞₂ E.S.polynomialIdentity yb)
      nlinarith
    have h3 : dist (E.S.polynomialIdentity maxMatrix ⊞₂ E.S.polynomialIdentity yb) (E.S.polynomialIdentity yb ⊞₂ Y) ≤ dist (E.S.polynomialIdentity maxMatrix) Y := by
      rw [RadialMetricAction.boxMidIdentityEq (E.S.polynomialIdentity yb) Y]
      have h := RadialMetricAction.distBound (E.S.polynomialIdentity maxMatrix) (E.S.polynomialIdentity yb) Y (E.S.polynomialIdentity yb)
      rw [dist_self, add_zero] at h
      exact h
    have h4 := dist_triangle4 (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap (a + b) q X)) (E.S.polynomialIdentity (maxMatrix ⊞₂ yb))
      (E.S.polynomialIdentity maxMatrix ⊞₂ E.S.polynomialIdentity yb) (E.S.polynomialIdentity yb ⊞₂ Y)
    show dist (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap (a + b) q X)) (E.S.polynomialIdentity yb ⊞₂ Y) ≤ 3 * x + dist (E.S.polynomialIdentity maxMatrix) Y
    linarith
  have key : ∀ l : List ((L ≃ₐ[ℚ] L) × ℕ), l.Nodup →
      dist (E.rangeInclusion (E.coneAckMembershipNe (logInProof_67 E v l.toFinset)) q X)
          ((l.map fun V => E.rangeInclusion (E.coneAckMembershipNe (E.logInProof_41 v V)) q X).foldr (· ⊞₂ ·) 0) ≤
        l.length * (3 * x) := by
    intro l
    induction l with
    | nil =>
      intro _
      have h0 : E.coneAckMembershipNe (logInProof_67 E v (([] : List ((L ≃ₐ[ℚ] L) × ℕ)).toFinset)) = 0 := by
        funext τ j μ
        simp [LocalResolutionData.coneAckMembershipNe, logInProof_67]
      rw [h0]
      show dist (E.S.res.resInProof (E.ℛ.fractionRingAlgebraMap 0 q X)) 0 ≤ _
      rw [E.ℛ.zero q X]
      have h := (E.S.res.resIdentity_2 0).2
      unfold RadialMetricAction.radius at h
      rw [h]
      simp
    | cons V t ih =>
      intro hl
      rw [List.nodup_cons] at hl
      have hV : V ∉ t.toFinset := by simpa using hl.1
      have hs := step t.toFinset V hV ((t.map fun V => E.rangeInclusion (E.coneAckMembershipNe (E.logInProof_41 v V)) q X).foldr (· ⊞₂ ·) 0)
      have hi := ih hl.2
      simp only [List.toFinset_cons, List.map_cons, List.foldr_cons, List.length_cons]
      push_cast
      linarith
  have hfin := key E.kernelInProof.toList E.kernelInProof.nodup_toList
  rw [Finset.toList_toFinset, unfoldLocalResolutionDataEq_2, Finset.length_toList] at hfin
  have hcard := cardLePow_18 E
  have hfin' : dist (E.rangeInclusion (E.coneAckMembershipNe v) q X) (boxSum E.kernelInProof fun V => E.rangeInclusion (E.coneAckMembershipNe (E.logInProof_41 v V)) q X) ≤
      E.Z ^ 2 * (3 * x) :=
    le_trans hfin (mul_le_mul_of_nonneg_right hcard (by positivity))
  refine le_trans hfin' ?_
  have hPowEqPowAdd : 0 < E.Z ^ k := by positivity
  have heq : E.Z ^ 2 * (3 * x) = 3 / E.Z * (E.Z ^ k)⁻¹ := by
    rw [hx, pow_add]
    field_simp
  rw [heq]
  have hByIdentity_742 : 3 / E.Z ≤ 1 := by
    rw [div_le_one hZ0]
    linarith [E.hZBound]
  calc 3 / E.Z * (E.Z ^ k)⁻¹ ≤ 1 * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_right hByIdentity_742 (by positivity)
    _ = (E.Z ^ k)⁻¹ := one_mul _

end ArtinLSeries.LocalResolutionData.IsGaloisNeZeroTheory_2

end


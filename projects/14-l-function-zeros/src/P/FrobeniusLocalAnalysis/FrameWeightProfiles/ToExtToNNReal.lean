module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.CardInfinitePlaceCondition
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.PiSplitAtProdProdProdComm
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.SubmoduleMatrix
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.DistLePow3
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.SubmoduleMatrixGtSpan
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
public import P.GaloisReductionEstimates.CoordinateRenamings.Matrix
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.Reindex
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.IsGaloisProdCongrTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace HUTToNNRealLeOneTheory

theorem submoduleMatrix_91 (w : QuantitativeImpl.PairMemDomUpperData L) {Γ Δ : Type} {Y : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (h : IsDeterminedBy Y Z)
    {y : w.W.M.F} (hy : IsFixedByStabilizer Y y) : IsFixedByStabilizer Z y := by
  intro g hg
  apply hy g
  funext ω
  exact h _ _ (congrFun hg ω)

theorem matrixCondition_82 (w : QuantitativeImpl.PairMemDomUpperData L) : IsPolarToInvariants (0 : w.W.M.F) := by
  have h0 : IsPolarToInvariants (entropyFiltration w.W (fun _ : MixedSampleSpace => ())) := matrixCondition ⟨∅, fun _ _ _ => rfl⟩
  have := (w.toExt.isClosedMatrixCondition).2.2 0 _ h0
  rwa [RadialMetricAction.valueEqZero_3] at this

theorem matrixConditionSpan_8 (w : QuantitativeImpl.PairMemDomUpperData L) {ι : Type} (s : Finset ι) (u : ι → w.W.M.F) (hu : ∀ i, IsPolarToInvariants (u i)) :
    IsPolarToInvariants (boxSum s u) := by
  unfold boxSum
  generalize s.toList = l
  induction l with
  | nil => exact matrixCondition_82 w
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (w.toExt.isClosedMatrixCondition).2.1 _ _ (hu a) ih

theorem distBound_18 (w : QuantitativeImpl.PairMemDomUpperData L) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {T : MixedSampleSpace → Γ} {T' : MixedSampleSpace → Δ}
    (hT : IsUniformLocal (pairVariables T T')) {a b r : w.W.M.F} (ha : IsFixedByStabilizer T a) (hb : IsFixedByStabilizer T b) (hr : IsFixedByStabilizer T' r) (haN : IsPolarToInvariants a)
    (isIntegralAdjoin_72 : IsPolarToInvariants b) (hrN : IsPolarToInvariants r) : dist (a ⊞₂ r) (b ⊞₂ r) = dist a b := by
  have h1 := (submoduleMatrix_18 w hT ha hb hr hr haN isIntegralAdjoin_72 hrN hrN).2
  have h2 := (submoduleMatrix_18 w hT ha ha hr hr haN haN hrN hrN).2
  have h3 := (submoduleMatrix_18 w hT hb hb hr hr isIntegralAdjoin_72 isIntegralAdjoin_72 hrN hrN).2
  have e1 := RadialMetricAction.integrableOnEqIoi (a ⊞₂ r) (b ⊞₂ r)
  have e2 := RadialMetricAction.integrableOnEqIoi a b
  have i1Impl := RadialMetricAction.matrixEqPow (a ⊞₂ r)
  have i2Impl := RadialMetricAction.matrixEqPow (b ⊞₂ r)
  have i3Impl := RadialMetricAction.matrixEqPow a
  have i4Impl := RadialMetricAction.matrixEqPow b
  have hsq : dist (a ⊞₂ r) (b ⊞₂ r) ^ 2 = dist a b ^ 2 := by linarith
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 hsq

end HUTToNNRealLeOneTheory

open HUTToNNRealLeOneTheory

theorem move : ∀ infinitePlaceInProof : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (detEqFromCols : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → MixedSampleSpace → expIdentity E.w.D q) (Xb : ι → MixedSampleSpace → expIdentity E.w.D q'),
      E.CardInfinitePlaceCondition infinitePlaceInProof detEqFromCols m q q' X Xb →
    ∀ (Θ : ι → MeasurableBddAboveCarrier L) (s : ℝ), (∀ b, MeasurableBddAboveCarrier.subringInProof_3 E.g m (Θ b)) → (∀ b τ j μ, (E.A : ℝ) * (Θ b τ j μ : ℝ) ≤ s) →
      s ≤ E.A → E.g.β ≤ s → ∀ k₁ : κ,
      dist (E.spanUniv_23 detEqFromCols Θ s X Xb)
        (E.A • (E.ℛ.fractionRingAlgebraMap (Θ (detEqFromCols k₁)) q (X k₁) ⊞₂
          (boxSum (Finset.univ.filter fun b => b ≠ detEqFromCols k₁) (fun b => E.ℛ.fractionRingAlgebraMap (Θ b) q' (Xb b)) ⊞₂
            (s / E.A).toNNReal • E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb))) ≤ 3 * E.A * (E.sc.e * E.sc.T ^ 2) := by
  intro infinitePlaceInProof
  refine ⟨infinitePlaceInProof + 1, ?_⟩
  intro E hE ι κ _ _ _ _ detEqFromCols m q q' _ _ X Xb hF Θ s hdiscInProof_2 hΘ hsA hSStrictBound k₁
  obtain ⟨hU, hVLeK⟩ := liftInProof_4 E detEqFromCols m q q' X Xb infinitePlaceInProof hF
  obtain ⟨hUnitGt, hpr, -⟩ := hVLeK k₁
  obtain ⟨hm1, realInProof_34, corollariesInProof_536, -, -, hLinearMapEqInfEqRight, -, hAdm, hHnormal, -, -, -⟩ := hF
  set b₀ := detEqFromCols k₁ with hb₀
  set monoidAlgebraColIdentity : MixedSampleSpace → κ → expIdentity E.w.D q := fun o k => E.submoduleExpIdentity_10 detEqFromCols X Xb k o with hZord
  set T : MixedSampleSpace → expIdentity E.w.D q' × (κ → expIdentity E.w.D q) := pairVariables (Xb b₀) monoidAlgebraColIdentity with hT
  set T' : MixedSampleSpace → {b // b ≠ b₀} → expIdentity E.w.D q' := fun o b => Xb b.1 o with hT'
  have hByIdentity_770 : IsUniformLocal (pairVariables T T') := by
    let e : (ι → expIdentity E.w.D q') × (κ → expIdentity E.w.D q) ≃
        (expIdentity E.w.D q' × (κ → expIdentity E.w.D q)) × ({b // b ≠ b₀} → expIdentity E.w.D q') :=
      { toFun := fun p => ((p.1 b₀, p.2), fun b => p.1 b.1)
        invFun := fun r => (fun b => if h : b = b₀ then r.1.1 else r.2 ⟨b, h⟩, r.1.2)
        left_inv := fun p => by
          refine Prod.ext (funext fun b => ?_) rfl
          by_cases h : b = b₀
          · subst h; simp
          · simp [h]
        right_inv := fun r => by
          refine Prod.ext (Prod.ext (by simp) rfl) (funext fun b => ?_)
          simp [b.2] }
    exact ExportDependsOnTheory.submoduleIndep hU e
  have hUT : IsUniformLocal T := IsUniformLocal.computableGt hByIdentity_770
  have hUT' : IsUniformLocal T' := IsUniformLocal.snd hByIdentity_770
  have hComputableGtIdentity_2 : IsUniformLocal (Xb b₀) := IsUniformLocal.computableGt hUT
  have hCardEqCardLeUniv_2 : IsUniformLocal monoidAlgebraColIdentity := IsUniformLocal.snd hUT
  have hToNNReal_6 : IsUniformLocal (fun o b => Xb b o) := IsUniformLocal.computableGt hU
  have hUbImpl : ∀ b, IsUniformLocal (Xb b) := fun b => IsUniformLocal.ackMembership hToNNReal_6 b
  have hCardNeZero : IsUniformLocal (fun o k => X k o) := IsUniformLocal.computableGt corollariesInProof_536
  have hToExt_13 : IsUniformLocal (X k₁) := (iffCardSubmoduleIndep.1 hCardNeZero).1 k₁
  have hmn : m ≤ E.sc.n := by exact_mod_cast realInProof_34.trans E.hZLeSc
  have initInProof_2 : ∀ b, lamInProof E.w E.sc E.matrixInProof_11 E.B m (Θ b) := fun b => ⟨hm1, hmn, E.g, E.logBound, E.hMulLeB, hdiscInProof_2 b⟩
  have hfB : IsDeterminedBy (Xb b₀) T := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    exact h1
  have hLinearIndependentEqBy_3 : IsDeterminedBy monoidAlgebraColIdentity T := by
    intro ω ω' h
    have h1 := congrArg Prod.snd h
    exact h1
  have hfK : IsDeterminedBy (X k₁) T := by
    intro ω ω' h
    apply hUnitGt ω ω'
    exact Prod.ext (hfB ω ω' h) (congrFun (hLinearIndependentEqBy_3 ω ω' h) k₁)
  have hfR : ∀ b, b ≠ b₀ → IsDeterminedBy (Xb b) T' := fun b hb ω ω' h => congrFun h ⟨b, hb⟩
  set x := E.ℛ.fractionRingAlgebraMap (Θ b₀) q' (Xb b₀) with hx
  set y := E.ℛ.fractionRingAlgebraMap (Θ b₀) q (X k₁) with hy
  set t := (s / E.A).toNNReal • E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb with ht
  set sumMemSubmodule_2 := boxSum (Finset.univ.filter fun b => b ≠ b₀) (fun b => E.ℛ.fractionRingAlgebraMap (Θ b) q' (Xb b)) with hrestImpl
  have hxF : IsFixedByStabilizer T x := submoduleMatrix_91 E.w hfB (E.ℛ.fix (Xb b₀) (initInProof_2 b₀) hHnormal hComputableGtIdentity_2)
  have nonnegativeGt : IsFixedByStabilizer T y := submoduleMatrix_91 E.w hfK (E.ℛ.fix (X k₁) (initInProof_2 b₀) hAdm hToExt_13)
  have analyticAtInProof_74 : IsFixedByStabilizer T (E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb) := submoduleMatrix_91 E.w hLinearIndependentEqBy_3 (submoduleMatrix_3 hCardEqCardLeUniv_2.1)
  have htF : IsFixedByStabilizer T t := (submoduleMatrixIsClosed T).1.smul _ _ analyticAtInProof_74
  have hGt_12 : IsFixedByStabilizer T' sumMemSubmodule_2 := (submoduleMatrixIsClosed T').1.spanInProof fun b hb =>
    submoduleMatrix_91 E.w (hfR b (Finset.mem_filter.1 hb).2) (E.ℛ.fix (Xb b) (initInProof_2 b) hHnormal (hUbImpl b))
  have hSubmoduleMatrixIdentity_111 : IsFixedByStabilizer T' (0 : E.w.W.M.F) := (submoduleMatrixIsClosed T').1.zero
  have hxNImpl : IsPolarToInvariants x := E.ℛ.topInProof_2 (Xb b₀) (initInProof_2 b₀) hHnormal hComputableGtIdentity_2
  have minpolyInProof_4 : IsPolarToInvariants y := E.ℛ.topInProof_2 (X k₁) (initInProof_2 b₀) hAdm hToExt_13
  have hNormEqLtOfLeOfLt : IsPolarToInvariants t := (matrixCondition hCardEqCardLeUniv_2.1 : IsPolarToInvariants (E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb)).smul _
  have hrN : IsPolarToInvariants sumMemSubmodule_2 := matrixConditionSpan_8 E.w _ _ fun b => E.ℛ.topInProof_2 (Xb b) (initInProof_2 b) hHnormal (hUbImpl b)
  have hLtOfLeOfLtIdentity_2 : IsPolarToInvariants (0 : E.w.W.M.F) := matrixCondition_82 E.w
  have hP : (x ⊞₂ sumMemSubmodule_2) ⊞₂ t = (x ⊞₂ t) ⊞₂ sumMemSubmodule_2 := by
    have h := (submoduleMatrix_18 E.w hByIdentity_770 hxF htF hGt_12 hSubmoduleMatrixIdentity_111 hxNImpl hNormEqLtOfLeOfLt hrN hLtOfLeOfLtIdentity_2).1
    rwa [boxEqTop, boxEqTop] at h
  have hQ : y ⊞₂ (sumMemSubmodule_2 ⊞₂ t) = (y ⊞₂ t) ⊞₂ sumMemSubmodule_2 := by
    have h := (submoduleMatrix_18 E.w hByIdentity_770 nonnegativeGt htF hSubmoduleMatrixIdentity_111 hGt_12 minpolyInProof_4 hNormEqLtOfLeOfLt hLtOfLeOfLtIdentity_2 hrN).1
    rwa [boxEqTop, xIdentity, boxMidIdentityEq t sumMemSubmodule_2] at h
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hZ0 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos hZ1
  have filterInProof_54 : 0 < E.g.β := E.g.hValuePos
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [LocalResolutionData.A, Real.coe_toNNReal _ (mul_nonneg filterInProof_54.le hZ0.le)]
  have hA0Impl : (0 : ℝ) < E.A := by rw [hA]; positivity
  have hs0 : 0 ≤ s := filterInProof_54.le.trans hSStrictBound
  have hscImpl : s.toNNReal = E.A * (s / E.A).toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hs0, Real.coe_toNNReal _ (div_nonneg hs0 hA0Impl.le)]
    field_simp
  have hu : E.spanUniv_23 detEqFromCols Θ s X Xb = E.A • ((x ⊞₂ sumMemSubmodule_2) ⊞₂ t) := by
    have hinsImpl : (Finset.univ : Finset ι) = insert b₀ (Finset.univ.filter fun b => b ≠ b₀) := by
      ext b; by_cases h : b = b₀ <;> simp [h]
    have hnot : b₀ ∉ Finset.univ.filter fun b => b ≠ b₀ := by simp
    have hsplit : boxSum Finset.univ (fun b => E.ℛ.fractionRingAlgebraMap (Θ b) q' (Xb b)) = x ⊞₂ sumMemSubmodule_2 := by
      rw [hinsImpl]
      exact ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.spanIdentity_4 hToNNReal_6 _ (fun b => E.ℛ.topInProof_2 (Xb b) (initInProof_2 b) hHnormal (hUbImpl b))
        (fun b => E.ℛ.fix (Xb b) (initInProof_2 b) hHnormal (hUbImpl b)) hnot
    rw [LocalResolutionData.spanUniv_23, show boxSum Finset.univ (fun b => E.A • E.ℛ.fractionRingAlgebraMap (Θ b) q' (Xb b)) =
        E.A • boxSum Finset.univ (fun b => E.ℛ.fractionRingAlgebraMap (Θ b) q' (Xb b)) from (ZeroFreeHalfPlane.spanIdentity_3 _ _ _).symm,
      hsplit, hscImpl, ← smul_smul, boxIdentity E.A (x ⊞₂ sumMemSubmodule_2) t, ht]
  have hc1 : 1 ≤ E.matrixInProof_11 := le_trans (by omega) hE.1
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hH : H monoidAlgebraColIdentity ≤ E.sc.T ^ 2 := by
    have hHZ : H monoidAlgebraColIdentity = E.cardLog κ q := by
      rw [IsUniformLocal.H hCardEqCardLeUniv_2, LocalResolutionData.cardLog, Fintype.card_fun, Fintype.card_fun, ZMod.card]
      push_cast
      rw [Real.log_pow, Real.log_pow]
      ring
    rw [hHZ]
    calc E.cardLog κ q ≤ E.Z ^ infinitePlaceInProof := hLinearMapEqInfEqRight
      _ ≤ E.Z ^ (infinitePlaceInProof + 1) := pow_le_pow_right₀ hZ1 (by omega)
      _ ≤ E.sc.T := hE.2.1
      _ ≤ E.sc.T ^ 2 := by nlinarith
  have hOneNeZeroIdentity : ∀ τ j μ, Θ b₀ τ j μ ≤ (s / E.A).toNNReal := by
    intro τ j μ
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (div_nonneg hs0 hA0Impl.le), le_div_iff₀ hA0Impl]
    linarith [hΘ b₀ τ j μ]
  have hs1 : (s / E.A).toNNReal ≤ 1 := by
    rw [Real.toNNReal_le_one]
    exact (div_le_one hA0Impl).2 hsA
  have hpr' : eventProbability (fun o => E.w.submoduleInProof_5 1 (X k₁) o ≠
      1 * E.w.submoduleInProof_5 1 (Xb b₀) o + (fun z : κ → expIdentity E.w.D q => lieLeNorm (E.w.linearIndependentMemSubmodule 1) (z k₁)) (monoidAlgebraColIdentity o)) ≤
      E.sc.τ / 8 := by
    have he : (fun o => E.w.submoduleInProof_5 1 (X k₁) o ≠
        1 * E.w.submoduleInProof_5 1 (Xb b₀) o + (fun z : κ → expIdentity E.w.D q => lieLeNorm (E.w.linearIndependentMemSubmodule 1) (z k₁)) (monoidAlgebraColIdentity o)) =
        (fun o => E.w.submoduleInProof_5 1 (X k₁) o ≠ E.w.submoduleInProof_5 1 (Xb b₀) o + E.w.submoduleInProof_5 1 (E.submoduleExpIdentity_10 detEqFromCols X Xb k₁) o) := by
      funext o
      rw [one_mul]
    rw [he]
    linarith [E.sc.valuePos_2]
  have hsh := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.distLePow_28 E.ℛ hc1 (initInProof_2 b₀) hHnormal hAdm hUT hToExt_13 hH hOneNeZeroIdentity hs1 1
    (Or.inl rfl) (fun z : κ → expIdentity E.w.D q => lieLeNorm (E.w.linearIndependentMemSubmodule 1) (z k₁)) hpr'
  have hSubmoduleMatrixEqBox_7 : IsFixedByStabilizer T (x ⊞₂ t) := (submoduleMatrixIsClosed T).1.box _ hxF _ htF
  have hSubmoduleMatrixEqBox_5 : IsFixedByStabilizer T (y ⊞₂ t) := (submoduleMatrixIsClosed T).1.box _ nonnegativeGt _ htF
  have hMatrixConditionEqToExt : IsPolarToInvariants (x ⊞₂ t) := (E.w.toExt.isClosedMatrixCondition).2.1 _ _ hxNImpl hNormEqLtOfLeOfLt
  have hMatrixConditionEqToExt_2 : IsPolarToInvariants (y ⊞₂ t) := (E.w.toExt.isClosedMatrixCondition).2.1 _ _ minpolyInProof_4 hNormEqLtOfLeOfLt
  have hd : dist ((x ⊞₂ t) ⊞₂ sumMemSubmodule_2) ((y ⊞₂ t) ⊞₂ sumMemSubmodule_2) = dist (x ⊞₂ t) (y ⊞₂ t) :=
    distBound_18 E.w hByIdentity_770 hSubmoduleMatrixEqBox_7 hSubmoduleMatrixEqBox_5 hGt_12 hMatrixConditionEqToExt hMatrixConditionEqToExt_2 hrN
  have key : dist (E.A • ((x ⊞₂ sumMemSubmodule_2) ⊞₂ t)) (E.A • (y ⊞₂ (sumMemSubmodule_2 ⊞₂ t))) ≤
      3 * E.A * (E.sc.e * E.sc.T ^ 2) := by
    rw [RadialMetricAction.dist_smul_eq_mul, hP, hQ, hd, dist_comm]
    calc (E.A : ℝ) * dist (y ⊞₂ t) (x ⊞₂ t) ≤ E.A * (3 * (E.sc.e * E.sc.T ^ 2)) :=
          mul_le_mul_of_nonneg_left hsh E.A.coe_nonneg
      _ = 3 * E.A * (E.sc.e * E.sc.T ^ 2) := by ring
  rw [hu]
  exact key

end ArtinLSeries.IsGaloisProdCongrTheory

end

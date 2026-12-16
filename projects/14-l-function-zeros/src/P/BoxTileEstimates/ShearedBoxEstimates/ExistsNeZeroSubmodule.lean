module

public import P.BoxTileEstimates.ShearedBoxEstimates.BoxNeZero
public import P.BoxTileEstimates.ShearedBoxEstimates.FamBox
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData
public import P.ResidueConePoints.PrimewiseSpans.SubmoduleZMod
public import P.ResidueConePoints.PrimewiseSpans.TsubLeSelfInvPos
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.LogLeMatrix
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
public import P.LogMeasureWeights.ConePointAverages.MeasurableLeC
public import P.GaloisPrimeEstimates.PrimeFamilies.ExtendGt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.NcardLeCardMeasureRealBiUnionTheory_2

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Cone ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates ArtinLSeries.BoxTileEstimates.BoxNeZeroTheory

private theorem unfoldMeasureRealMonoLe_2 {A B : MixedSampleSpace → Prop} (h : ∀ o, A o → B o) : eventProbability A ≤ eventProbability B :=
  measureReal_mono fun o ho => h o ho

private theorem sumBound_32 {ι : Type} [Fintype ι] (A : ι → MixedSampleSpace → Prop) :
    eventProbability (fun o => ∃ i, A i o) ≤ ∑ i, eventProbability (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold eventProbability
  rw [e]
  exact measureReal_biUnion_finset_le _ _

private theorem artinLSeriesGt_3 {Γ Δ : Type} (f : Γ → Δ) (Z : MixedSampleSpace → Γ) : IsDeterminedBy (fun o => f (Z o)) Z :=
  fun ω ω' h => by simp only [h]

private theorem injectiveElimInr_10 {Pl rInProof_4 σ : Type} (e : InjectiveElimCondition Pl rInProof_4 σ) : Function.Injective (elimInr_18 e) := by
  rintro (a | a) (b | b) h <;> simp only [elimInr_18, Sum.elim_inl, Sum.elim_inr, InjectiveElimCondition.lo] at h
  · have := e.injective h; simp only [Sum.inl.injEq, Prod.mk.injEq] at this; rw [this.1]
  · exact absurd (e.injective h) (by simp)
  · exact absurd (e.injective h) (by simp)
  · have := e.injective h; simp only [Sum.inr.injEq] at this; rw [this]

private theorem expLePow {T : ℝ} (hT : 100 ≤ T) {k c : ℕ} (realInProof_40 : k + 2 ≤ c) :
    2 * T * (T ^ c)⁻¹ ≤ (T ^ k)⁻¹ := by
  have coefficientNormInProof : 1 ≤ T := by linarith
  have hMaxEqPowLePowRight : 0 < T ^ c := by positivity
  have hPowEqRpowNonneg_12 : 0 < T ^ k := by positivity
  have hk : T ^ k * T ^ 2 ≤ T ^ c := by rw [← pow_add]; exact pow_le_pow_right₀ coefficientNormInProof realInProof_40
  rw [← div_eq_mul_inv, div_le_iff₀ hMaxEqPowLePowRight]
  calc 2 * T ≤ T ^ 2 := by nlinarith
    _ = (T ^ k)⁻¹ * (T ^ k * T ^ 2) := by field_simp
    _ ≤ (T ^ k)⁻¹ * T ^ c := mul_le_mul_of_nonneg_left hk (by positivity)

private theorem spanIdentity_148 {K : Type} [Field K] (W : GaussianGeometry K) {ι : Type} [Fintype ι] [DecidableEq ι]
    {m : ℕ} [NeZero m] {AnalyticOnNhdBallMapsToKroneckerData : MixedSampleSpace → ι → ZMod m} (hNormLeMul : IsUniformLocal AnalyticOnNhdBallMapsToKroneckerData) :
    entropyFiltration W AnalyticOnNhdBallMapsToKroneckerData = boxSum Finset.univ fun x => entropyFiltration W (fun o => AnalyticOnNhdBallMapsToKroneckerData o x) := by
  obtain ⟨hu, hI⟩ := (iffCardSubmoduleIndep (E := fun x o => AnalyticOnNhdBallMapsToKroneckerData o x)).1 hNormLeMul
  have h := yIdentity W hI fun x => (hu x).1
  simp only [ZeroFreeHalfPlane.normLeBoundedContinuousFunction, Pi.one_apply, one_smul] at h
  exact h.symm

private theorem existsCondInrDist {K : Type} [Field K] (W : GaussianGeometry K) {ι : Type} [Fintype ι] [DecidableEq ι]
    {N' q : ι → ℕ} [∀ x, NeZero (N' x)] [∀ x, NeZero (q x)] {m : ℕ} [NeZero m]
    {subringInProof_37 : MixedSampleSpace → ∀ x, ZMod (N' x)} {Bl : MixedSampleSpace → ∀ x, ZMod (q x)} (hU : IsUniformLocal (pairVariables subringInProof_37 Bl))
    {AnalyticOnNhdBallMapsToKroneckerData : MixedSampleSpace → ι → ZMod m} (hNormLeMul : IsUniformLocal AnalyticOnNhdBallMapsToKroneckerData) {τ : ℝ}
    (hE : ∀ x, eventProbability (fun o => AnalyticOnNhdBallMapsToKroneckerData o x ≠ ((Bl o x).val : ZMod m)) ≤ τ) (hm : ∀ x, m ≤ q x)
    (h₁ : ∑ x, (m : ℝ) / q x ≤ 1) (h₂ : ∑ x, (τ + (m : ℝ) / q x) ≤ 1) :
    ∃ condInr : W.M.F, SubmoduleMatrixSubmoduleSize condInr ∧ dist (entropyFiltration W (pairVariables subringInProof_37 Bl)) (entropyFiltration W AnalyticOnNhdBallMapsToKroneckerData ⊞₂ condInr) ≤
      2 * toFunToLex (∑ x, (m : ℝ) / q x) (Real.log (Fintype.card (∀ x, ZMod (q x)))) +
      2 * toFunToLex (∑ x, (τ + (m : ℝ) / q x)) (Real.log (Fintype.card (ι → ZMod m))) := by
  obtain ⟨hZu, hBuImpl, disjointSupport⟩ := indepIff.1 hU
  obtain ⟨optionInProof_2, Qh, hGt_9, overIndep_2, hsh⟩ := expIdentityLePow (X := fun x o => Bl o x) hBuImpl hZu.1 disjointSupport.symm hm
  set F : MixedSampleSpace → ι → ZMod m := fun o x => optionInProof_2 x o with hArgIdentity
  set intermediateFieldInProof_8 : MixedSampleSpace → ∀ x, Fin (q x / m) := fun o x => Qh x o with intermediateFieldSubmodule
  let evalIdentity_158 : (∀ x, ZMod m × Fin (q x / m)) ≃ (ι → ZMod m) × (∀ x, Fin (q x / m)) :=
    { toFun := fun f => (fun x => (f x).1, fun x => (f x).2)
      invFun := fun p x => (p.1 x, p.2 x)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hAevalEqDerivation : IsUniformLocal (pairVariables F intermediateFieldInProof_8) := ExportDependsOnTheory.submoduleIndep hGt_9 evalIdentity_158
  have hd1Impl := ArithmeticCondition.distLog W hBuImpl hAevalEqDerivation hsh h₁
  have hIndepIdentity_108 : Indep subringInProof_37 (pairVariables F intermediateFieldInProof_8) :=
    overIndep_2.symm.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule subringInProof_37) (fun ω ω' h => congrArg (fun t => (t.2.1, t.2.2)) h)
  have hIndepEqIndepIff_18 : Indep F intermediateFieldInProof_8 := (indepIff.1 hAevalEqDerivation).2.2
  have hIndepIdentity_144 : Indep F (pairVariables subringInProof_37 intermediateFieldInProof_8) := (Indep.elimInProof hIndepIdentity_108 hIndepEqIndepIff_18).2
  have hIndepEqMono_5 : Indep subringInProof_37 intermediateFieldInProof_8 := hIndepIdentity_108.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule subringInProof_37) (ExportDependsOnTheory.submoduleInjective_2 F intermediateFieldInProof_8)
  have hLocEqIndepIff_3 : Loc (pairVariables subringInProof_37 intermediateFieldInProof_8) := (indepIff.2 ⟨hZu, ExportDependsOnTheory.submoduleHASubmodule hAevalEqDerivation, hIndepEqMono_5⟩).1
  have e1 : entropyFiltration W (pairVariables subringInProof_37 Bl) = entropyFiltration W subringInProof_37 ⊞₂ entropyFiltration W Bl := (entropyFiltration_pair_and_orthogonal_of_indep (W := W) disjointSupport).1
  have e2 : entropyFiltration W subringInProof_37 ⊞₂ entropyFiltration W (pairVariables F intermediateFieldInProof_8) = entropyFiltration W F ⊞₂ entropyFiltration W (pairVariables subringInProof_37 intermediateFieldInProof_8) := by
    rw [← (entropyFiltration_pair_and_orthogonal_of_indep (W := W) hIndepIdentity_108).1, ← (entropyFiltration_pair_and_orthogonal_of_indep (W := W) hIndepIdentity_144).1]
    exact leAntisymmSetoidBoundEq (fun ω ω' h => congrArg (fun t => (t.2.1, (t.1, t.2.2))) h)
      (fun ω ω' h => congrArg (fun t => (t.2.1, (t.1, t.2.2))) h)
  have hFE : eventProbability (fun o => F o ≠ AnalyticOnNhdBallMapsToKroneckerData o) ≤ ∑ x, (τ + (m : ℝ) / q x) := by
    refine (unfoldMeasureRealMonoLe_2 fun o ho => Function.ne_iff.1 ho).trans ((sumBound_32 _).trans
      (Finset.sum_le_sum fun x _ => ?_))
    have a := ArithmeticCondition.addBound_66 (fun o => F o x) (fun o => ((Bl o x).val : ZMod m)) (fun o => AnalyticOnNhdBallMapsToKroneckerData o x)
    have b : eventProbability (fun o => F o x ≠ ((Bl o x).val : ZMod m)) ≤ (m : ℝ) / q x :=
      ArithmeticCondition.zModGt_23 (Z := Bl) (F := F) (Q := intermediateFieldInProof_8) hsh x
    have c := hE x
    linarith
  have hr : ∀ Y : MixedSampleSpace → ι → ZMod m, (Set.range Y).ncard ≤ Fintype.card (ι → ZMod m) :=
    fun Y => (Set.ncard_le_card _).trans Nat.card_eq_fintype_card.le
  have inlInProof_57 : 0 ≤ ∑ x, (τ + (m : ℝ) / q x) := le_trans (ExportDependsOnTheory.valueNonneg_6 _) hFE
  have hd2Impl := distLeLog_2 W (ExportDependsOnTheory.submoduleSubmoduleHA hAevalEqDerivation).1 hNormLeMul.1 (hr F) (hr AnalyticOnNhdBallMapsToKroneckerData) inlInProof_57 h₂ hFE
  refine ⟨entropyFiltration W (pairVariables subringInProof_37 intermediateFieldInProof_8), IsFixedByStabilizer.impMono (submoduleMatrix_3 (W := W) hLocEqIndepIff_3) hLocEqIndepIff_3, ?_⟩
  calc dist (entropyFiltration W (pairVariables subringInProof_37 Bl)) (entropyFiltration W AnalyticOnNhdBallMapsToKroneckerData ⊞₂ entropyFiltration W (pairVariables subringInProof_37 intermediateFieldInProof_8))
      ≤ dist (entropyFiltration W (pairVariables subringInProof_37 Bl)) (entropyFiltration W subringInProof_37 ⊞₂ entropyFiltration W (pairVariables F intermediateFieldInProof_8)) +
        dist (entropyFiltration W subringInProof_37 ⊞₂ entropyFiltration W (pairVariables F intermediateFieldInProof_8)) (entropyFiltration W AnalyticOnNhdBallMapsToKroneckerData ⊞₂ entropyFiltration W (pairVariables subringInProof_37 intermediateFieldInProof_8)) := dist_triangle _ _ _
    _ ≤ (dist (entropyFiltration W subringInProof_37) (entropyFiltration W subringInProof_37) + dist (entropyFiltration W Bl) (entropyFiltration W (pairVariables F intermediateFieldInProof_8))) +
        (dist (entropyFiltration W F) (entropyFiltration W AnalyticOnNhdBallMapsToKroneckerData) + dist (entropyFiltration W (pairVariables subringInProof_37 intermediateFieldInProof_8)) (entropyFiltration W (pairVariables subringInProof_37 intermediateFieldInProof_8))) := by
        refine add_le_add ?_ ?_
        · rw [e1]; exact distBound _ _ _ _
        · rw [e2]; exact distBound _ _ _ _
    _ ≤ _ := by simp only [dist_self, zero_add, add_zero]; exact add_le_add hd1Impl hd2Impl

open Classical in
theorem existsNeZeroSubmodule_3 (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (B' : MixedSampleSpace → Box Q) (Z : MixedSampleSpace → Box N), IsUniformLocal (pairVariables B' Z) →
      sc.ω.EvalGtNcardCondition (sc.T ^ c₁)⁻¹ fun P => ∀ (naturalInProof_35 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime],
        ∀ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), SubmoduleCondition_2 sc.τ E (fun α => lieLeNorm fun o => zMod_2 (B' o) (Z o) α) →
          ∃ condInr : (w.core P).W'.M.F, SubmoduleMatrixSubmoduleSize condInr ∧
            dist (w.A.reduceFiltration P (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e Z) ⊞₂ entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e B')))
              ((w.core P).evalEqZero_2 (boxSum Finset.univ (Sum.elim
                (fun π => spanRange (w.sys P naturalInProof_35) sc.n (coneInProof_2 sc.n fun _ => 1) (E (e.lo π)))
                (fun i => spanRange (w.sys P naturalInProof_35) sc.n (coneInProof_2 sc.n fun _ => 1) (E (e (Sum.inr i))))) ⊞₂ condInr)) ≤
              (sc.T ^ c₁)⁻¹ := by
  refine ⟨19 * (c₁ + 1) + 2, ?_⟩
  intro c hc w sc g hAddLeFoldl hExpLeMul_5 Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ H hcs B' Z hU
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have coefficientNormInProof : 1 ≤ sc.T := by linarith
  have hinj := injectiveElimInr_10 e
  set ElimInlCondition : MixedSampleSpace → Box Q := fun o => zMod_2 (B' o) (Z o) with hOneBound_30
  let eqv : (Box Q × Box N) ≃ (Box Q × Box N) :=
    { toFun := fun V => (zMod_2 V.1 V.2, V.2)
      invFun := fun V => (fun α => V.1 α - ((V.2 α).val : ZMod (Q α)), V.2)
      left_inv := fun V => Prod.ext (funext fun α => by simp [zMod_2]) rfl
      right_inv := fun V => Prod.ext (funext fun α => by simp [zMod_2]) rfl }
  have hU2Impl : IsUniformLocal (pairVariables ElimInlCondition Z) := ExportDependsOnTheory.submoduleIndep hU eqv
  obtain ⟨-, hZu, hIndepIdentity_4⟩ := indepIff.1 hU
  obtain ⟨hBuImpl, -, hBZ⟩ := indepIff.1 hU2Impl
  have locInProof_66 : IsUniformLocal (submoduleZMod_34 e Z) := GaloisConjugateShifts.SumComplSumCongrTheory.posGt_5 N (elimInr_18 e) hinj (fun β o => Z o β) hZu
  have hbasisInl : IsUniformLocal (submoduleZMod_34 e ElimInlCondition) := GaloisConjugateShifts.SumComplSumCongrTheory.posGt_5 Q (elimInr_18 e) hinj (fun β o => ElimInlCondition o β) hBuImpl
  have hIndepIdentity_147 : Indep (submoduleZMod_34 e Z) (submoduleZMod_34 e B') :=
    hIndepIdentity_4.symm.mono (fun ω ω' h => congrArg (fun z x => z (elimInr_18 e x)) h)
      (fun ω ω' h => congrArg (fun z x => z (elimInr_18 e x)) h)
  have hIndepIdentity_116 : Indep (submoduleZMod_34 e Z) (submoduleZMod_34 e ElimInlCondition) :=
    hBZ.symm.mono (fun ω ω' h => congrArg (fun z x => z (elimInr_18 e x)) h)
      (fun ω ω' h => congrArg (fun z x => z (elimInr_18 e x)) h)
  have hAlgebraMapBound_8 : IsUniformLocal (pairVariables (submoduleZMod_34 e Z) (submoduleZMod_34 e ElimInlCondition)) := indepIff.2 ⟨locInProof_66, hbasisInl, hIndepIdentity_116⟩
  have hexact : entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e Z) ⊞₂ entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e B') =
      entropyFiltration w.A.toGaussianGeometry (pairVariables (submoduleZMod_34 e Z) (submoduleZMod_34 e ElimInlCondition)) := by
    rw [← (entropyFiltration_pair_and_orthogonal_of_indep (W := w.A.toGaussianGeometry) hIndepIdentity_147).1]
    refine leAntisymmSetoidBoundEq ?_ ?_
    · intro ω ω' h
      simp only [pairVariables, Prod.mk.injEq] at h ⊢
      refine ⟨h.1, funext fun x => ?_⟩
      have e1 := congrFun h.1 x
      have e2 := congrFun h.2 x
      simp only [submoduleZMod_34, hOneBound_30, zMod_2] at e1 e2 ⊢
      rw [e1] at e2
      exact add_right_cancel e2
    · intro ω ω' h
      simp only [pairVariables, Prod.mk.injEq] at h ⊢
      refine ⟨h.1, funext fun x => ?_⟩
      have e1 := congrFun h.1 x
      have e2 := congrFun h.2 x
      simp only [submoduleZMod_34, hOneBound_30, zMod_2] at e1 e2 ⊢
      rw [e1, e2]
  have hCardEqCardLeOfInjective : (Fintype.card (Pl ⊕ rInProof_4) : ℝ) ≤ sc.T := by
    have h1 : Fintype.card (Pl ⊕ rInProof_4) ≤ Fintype.card σ := Fintype.card_le_of_injective _ hinj
    have h2 : (Fintype.card σ : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) := hcs.card_le
    have h3 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
      calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
        _ = sc.T := Real.rpow_one _
    calc (Fintype.card (Pl ⊕ rInProof_4) : ℝ) ≤ Fintype.card σ := by exact_mod_cast h1
      _ ≤ sc.T := h2.trans h3
  have hCardLeG : sc.τ ≤ (sc.T ^ c)⁻¹ := by
    have he0 := sc.valuePos
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self he0.le coefficientNormInProof
    have h2 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one hT0Impl]; linarith [sc.addLeLog, (div_le_one hT0Impl).mpr (show (1 : ℝ) ≤ sc.T from coefficientNormInProof)]
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    have h3 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one h0 h2 (by norm_num)
    linarith [sc.hPowBound_2, hAddLeFoldl.1.1]
  have logInProof_149 : sc.T ^ c ≤ (g.β * sc.T) ^ c := by
    have hAddBound_15 : 1 ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) hAddLeFoldl.2.2.2.1
    exact pow_le_pow_left₀ hT0Impl.le (by nlinarith) c
  have hSmoothHypersurfacesEqIdx := expLePow hT (show 19 * (c₁ + 1) + 2 ≤ c by omega)
  have hPowEqOneLePow_39 : (sc.T ^ (19 * (c₁ + 1)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ coefficientNormInProof)
  have hPowIdentity_626 : 0 ≤ (sc.T ^ c)⁻¹ := by positivity
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.arithmeticInProof_4 sc.ω fun P hP => hP) (by positivity) fun P hP _ => ?_
  intro naturalInProof_35 _ E hE
  have errInProof_14 := sc.existsComputableEffectiveCase P hP
  have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.prop.pos
  have hSqrtBound_2 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0.le errInProof_14.2 _
  have hMLeIntermediateField : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ (sc.T ^ c)⁻¹ * Q α := by
    intro α
    have hQ := hcs.hPowBound_17 α
    calc (((P : ℕ) ^ sc.n : ℕ) : ℝ) = ((P : ℕ) : ℝ) ^ sc.n := by push_cast; ring
      _ ≤ sc.Y ^ sc.n := hSqrtBound_2
      _ = (sc.T ^ c)⁻¹ * (sc.Y ^ sc.n * sc.T ^ c) := by field_simp
      _ ≤ (sc.T ^ c)⁻¹ * (sc.Y ^ sc.n * (g.β * sc.T) ^ c) := by
          have : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) hSqrtBound_2
          gcongr
      _ ≤ (sc.T ^ c)⁻¹ * Q α := by gcongr
  have hmqImpl : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / Q α ≤ (sc.T ^ c)⁻¹ := fun α => by
    rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α)))]
    exact hMLeIntermediateField α
  have hmle : ∀ α, (P : ℕ) ^ sc.n ≤ Q α := fun α => by
    have h1 : (sc.T ^ c)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ coefficientNormInProof)
    have hAevalGtElim : (0 : ℝ) ≤ Q α := Nat.cast_nonneg _
    have h2 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ Q α := by nlinarith [hMLeIntermediateField α]
    exact_mod_cast h2
  have hInrMembership : ∑ x : Pl ⊕ rInProof_4, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / Q (elimInr_18 e x) ≤ sc.T * (sc.T ^ c)⁻¹ := by
    calc _ ≤ ∑ _x : Pl ⊕ rInProof_4, (sc.T ^ c)⁻¹ := Finset.sum_le_sum fun x _ => hmqImpl _
      _ = Fintype.card (Pl ⊕ rInProof_4) * (sc.T ^ c)⁻¹ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T * (sc.T ^ c)⁻¹ := mul_le_mul_of_nonneg_right hCardEqCardLeOfInjective hPowIdentity_626
  have hsum2 : ∑ x : Pl ⊕ rInProof_4, (sc.τ + (((P : ℕ) ^ sc.n : ℕ) : ℝ) / Q (elimInr_18 e x)) ≤
      2 * sc.T * (sc.T ^ c)⁻¹ := by
    calc _ ≤ ∑ _x : Pl ⊕ rInProof_4, 2 * (sc.T ^ c)⁻¹ := Finset.sum_le_sum fun x _ => by linarith [hmqImpl (elimInr_18 e x)]
      _ = Fintype.card (Pl ⊕ rInProof_4) * (2 * (sc.T ^ c)⁻¹) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T * (2 * (sc.T ^ c)⁻¹) := mul_le_mul_of_nonneg_right hCardEqCardLeOfInjective (by positivity)
      _ = 2 * sc.T * (sc.T ^ c)⁻¹ := by ring
  have hs1 : sc.T * (sc.T ^ c)⁻¹ ≤ 2 * sc.T * (sc.T ^ c)⁻¹ := by nlinarith
  have squarefreeInProof_10 := (iffCardSubmoduleIndep.1 hE.1).1
  have hNormLeMul : IsUniformLocal (fun o x => E (elimInr_18 e x) o) :=
    GaloisConjugateShifts.SumComplSumCongrTheory.posGt_5 (fun _ => (P : ℕ) ^ sc.n) (elimInr_18 e) hinj E hE.1
  have hEx : ∀ x, eventProbability (fun o => (fun o x => E (elimInr_18 e x) o) o x ≠
      ((submoduleZMod_34 e ElimInlCondition o x).val : ZMod ((P : ℕ) ^ sc.n))) ≤ sc.τ := by
    intro x
    refine le_trans (unfoldMeasureRealMonoLe_2 ?_) (hE.2 (elimInr_18 e x))
    intro o ho he
    apply ho
    show E (elimInr_18 e x) o = _
    rw [he]
    exact Int.cast_natCast _
  obtain ⟨condInr, heiImpl, hdist⟩ := existsCondInrDist (w.core P).W' hAlgebraMapBound_8 hNormLeMul hEx (fun x => hmle _)
    (hInrMembership.trans (hs1.trans (hSmoothHypersurfacesEqIdx.trans hPowEqOneLePow_39))) (hsum2.trans (hSmoothHypersurfacesEqIdx.trans hPowEqOneLePow_39))
  refine ⟨condInr, heiImpl, ?_⟩
  rw [hexact, ZeroFreeHalfPlane.PiCommSMulCommClassTheory.resIdentity_31 w P hAlgebraMapBound_8.1, ← (w.core P).rangeStepEq hAlgebraMapBound_8.1, (w.core P).isometryInProof.dist_eq]
  have prodMulDistribHprod : boxSum Finset.univ (Sum.elim
      (fun π => spanRange (w.sys P naturalInProof_35) sc.n (coneInProof_2 sc.n fun _ => 1) (E (e.lo π)))
      (fun i => spanRange (w.sys P naturalInProof_35) sc.n (coneInProof_2 sc.n fun _ => 1) (E (e (Sum.inr i))))) =
      entropyFiltration (w.core P).W' (fun o x => E (elimInr_18 e x) o) := by
    rw [spanIdentity_148 _ hNormLeMul]
    congr 1
    funext x
    rcases x with π | i
    · simp only [Sum.elim_inl]
      rw [← ZeroFreeHalfPlane.CoeMinMeasurableCoeNnrealRealTheory.spanRangeIdentity_24 (w.sys P naturalInProof_35) w.fueterPolyaConjectureStatement (squarefreeInProof_10 (e.lo π)) 1, one_smul]; rfl
    · simp only [Sum.elim_inr]
      rw [← ZeroFreeHalfPlane.CoeMinMeasurableCoeNnrealRealTheory.spanRangeIdentity_24 (w.sys P naturalInProof_35) w.fueterPolyaConjectureStatement (squarefreeInProof_10 (e (Sum.inr i))) 1, one_smul]; rfl
  rw [prodMulDistribHprod]
  refine hdist.trans ?_
  have hSBound_3 : (100 : ℝ) ≤ sc.T ^ (c₁ + 1) := le_trans hT (le_self_pow₀ coefficientNormInProof (by omega))
  have hTS : sc.T ≤ sc.T ^ (c₁ + 1) := le_self_pow₀ coefficientNormInProof (by omega)
  have hS0 : 0 < sc.T ^ (c₁ + 1) := by positivity
  have hCardEqCardLeUniv : (sc.T ^ (c₁ + 1))⁻¹ ^ 19 = (sc.T ^ (19 * (c₁ + 1)))⁻¹ := by
    rw [inv_pow, ← pow_mul, mul_comm]
  have hT2Impl : sc.T ^ 2 ≤ (sc.T ^ (c₁ + 1)) ^ 2 := pow_le_pow_left₀ hT0Impl.le hTS 2
  have hh1Impl := (ArithmeticCondition.zModLePow_4 hbasisInl hT0Impl.le (fun x => (hcs.hLogBound_3 _).trans (by linarith)) hCardEqCardLeOfInjective).2
  have logInProof_153 : Real.log ((((P : ℕ) ^ sc.n : ℕ) : ℝ)) ≤ sc.T := by
    rw [Nat.cast_pow, Real.log_pow]
    exact le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 errInProof_14.2) (Nat.cast_nonneg _)) sc.hLogLeT
  have hh2Impl := (ArithmeticCondition.zModLePow_4 (q := fun _ : Pl ⊕ rInProof_4 => (P : ℕ) ^ sc.n) hNormLeMul hT0Impl.le (fun _ => logInProof_153) hCardEqCardLeOfInjective).2
  have hk1Impl := ArithmeticCondition.mulLePow_20 hSBound_3 (Finset.sum_nonneg fun x _ => by positivity)
    (hInrMembership.trans (hs1.trans (hSmoothHypersurfacesEqIdx.trans hCardEqCardLeUniv.symm.le))) (Real.log_natCast_nonneg _) (hh1Impl.trans hT2Impl)
  have hk2Impl := ArithmeticCondition.mulLePow_20 hSBound_3 (Finset.sum_nonneg fun x _ => by have := sc.valuePos_2; positivity)
    (hsum2.trans (hSmoothHypersurfacesEqIdx.trans hCardEqCardLeUniv.symm.le)) (Real.log_natCast_nonneg _) (hh2Impl.trans hT2Impl)
  have isIntegralInProof_185 : (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ / 100 := by
    rw [pow_succ, mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hT) (by positivity)
  have hPowBound_77 : (sc.T ^ (c₁ + 1))⁻¹ ^ 6 ≤ (sc.T ^ (c₁ + 1))⁻¹ :=
    pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
  have hc0 : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
  calc _ ≤ (sc.T ^ (c₁ + 1))⁻¹ ^ 6 + (sc.T ^ (c₁ + 1))⁻¹ ^ 6 := add_le_add hk1Impl hk2Impl
    _ ≤ (sc.T ^ c₁)⁻¹ := by linarith

end ArtinLSeries.BoxTileEstimates.NcardLeCardMeasureRealBiUnionTheory_2

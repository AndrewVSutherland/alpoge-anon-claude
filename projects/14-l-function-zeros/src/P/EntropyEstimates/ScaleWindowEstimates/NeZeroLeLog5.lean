module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.EntropyEstimates.ScaleWindowEstimates.MatrixLeCard
public import P.EntropyEstimates.ScaleWindowEstimates.CardLePow
public import P.EntropyEstimates.ScaleWindowEstimates.RpowOneZMod
public import P.EntropyEstimates.ScaleWindowEstimates.ExistsTop
public import P.EntropyEstimates.ScaleWindowEstimates.ExistsPrimeExp
public import P.GaloisReductionEstimates.EquivariantFamilies.DistLeSqrt
public import P.EntropyEstimates.ScaleWindowEstimates.DistLeMul
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.GaloisPrimeEstimates.ScaleParameters.SpanIdentity
public import P.GaloisReductionEstimates.EquivariantFamilies.SubmoduleMatrix2
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.MatrixDerivationCondition
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
public import P.EntropyEstimates.ScaleWindowEstimates.BinEntropyLeMul

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section



namespace ArtinLSeries.Filter

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones

theorem neZeroLeLog_3 (hH : NeZeroMeasurableConditionCondition) : ∃ C c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl hMap : ℕ),
      PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap →
    ∀ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), Function.Injective (matrixInProof_47 𝓔 N) →
    ∀ qInProof : ℝ, (∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) → Real.log qInProof ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, qInProof * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : matrixInProof_2 κ m, w.AtTopMeasureCondition sc (Q α.2) (icoIndicator_2 g i₀ kl hMap α),
    ∀ (B' : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q) (X : MixedSampleSpace → CoeffEvalCondition 𝓔 N), IsUniformLocal (pairVariables B' X) →
      dist ((arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y X ⊞₂ entropyFiltration w.A.toGaussianGeometry B')
        ((FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y (fun o => zMod_19 1 (B' o) (X o)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B') ≤
        ResidueFamilyEstimates.oneInProof sc 5 := by
  classical
  obtain ⟨subringInProof_20, interInProof⟩ := ArtinLSeries.InvAntiPowLeOfLeOneTheory.ScLeOneTheory.zModEqComb hH 100
  obtain ⟨cF, hHsnIdentity⟩ := ArtinLSeries.MatrixDimDimData.existsPrimeExp hH 100
  refine ⟨10, subringInProof_20 + cF + 100, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl hMap hS 𝓔 hinj qInProof matrixInProof_955 hLogLePow_15 Q _ hQ hLogLePow_12 J B' X hU
  have hε := hS.ε_pos
  obtain ⟨q₀, hExistsPrimeLtAndLeTwoMulExp, hLe_120, realInProof_141⟩ : ∃ q₀ : ℕ, q₀.Prime ∧ 4 / ε ≤ q₀ ∧ (q₀ : ℝ) ≤ 10 / ε := by
    have hn : ⌈4 / ε⌉₊ ≠ 0 := by
      have : 0 < 4 / ε := by positivity
      exact (Nat.ceil_pos.2 this).ne'
    obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul _ hn
    refine ⟨p, hp, ?_, ?_⟩
    · have h1 : 4 / ε ≤ (⌈4 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈4 / ε⌉₊ : ℝ) < p := by exact_mod_cast hlt
      linarith
    · have h1 : (⌈4 / ε⌉₊ : ℝ) < 4 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (p : ℝ) ≤ 2 * ⌈4 / ε⌉₊ := by exact_mod_cast hle
      have h3 : 2 ≤ 2 / ε := by
        rw [le_div_iff₀ hε]; nlinarith [hS.cardDepLe]
      have h4 : (10 : ℝ) / ε = 2 * (4 / ε) + 2 / ε := by ring
      linarith
  have hArtinLSeriesIdentity_20 : ∀ α : matrixInProof_2 κ m, ArtinLSeries.InvAntiPowLeOfLeOneTheory.UltrafilterTendstoTendstoCharZero subringInProof_20 sc g q₀ (i₀ - kl) (kl + hMap) m (icoIndicator_2 g i₀ kl hMap α) N :=
    fun α => ArtinLSeries.HgoalCoprimeOneLeftTheory.artinLSeries_37 hE hS (by norm_num) (by omega) hExistsPrimeLtAndLeTwoMulExp hLe_120 realInProof_141 α
  have hArtinLSeriesIdentity_4 : ∀ α : matrixInProof_2 κ m, ArtinLSeries.InvAntiPowLeOfLeOneTheory.UltrafilterTendstoTendstoCharZero cF sc g q₀ (i₀ - kl) (kl + hMap) m (icoIndicator_2 g i₀ kl hMap α) N :=
    fun α => ArtinLSeries.HgoalCoprimeOneLeftTheory.artinLSeries_37 hE hS (by norm_num) (by omega) hExistsPrimeLtAndLeTwoMulExp hLe_120 realInProof_141 α
  have hEqInProof_35 : (10 : ℝ) ^ 12 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 12 ≤ 5000)) hE.subfieldIdentity_2.1
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hEqInProof_35
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have isPreconnectedInProof_12 : sc.T ^ 100 ≤ sc.T ^ (subringInProof_20 + cF + 100) := pow_le_pow_right₀ coefficientNormInProof (by omega)
  have hTBound_2 : 2 * sc.T ^ 10 ≤ sc.T ^ 100 := by
    have h1 : sc.T ^ 100 = sc.T ^ 90 * sc.T ^ 10 := by rw [← pow_add]
    have h2 : (2 : ℝ) ≤ sc.T ^ 90 := le_trans (by norm_num) (le_trans hEqInProof_35 (le_self_pow₀ coefficientNormInProof (by norm_num)))
    rw [h1]; nlinarith [pow_pos hT0Impl 10]
  have hN2 : (2 : ℝ) ≤ N := by
    have h1 : (1 : ℝ) ≤ ((10 : ℕ) : ℝ) / ε := by
      rw [le_div_iff₀ hε]
      push_cast
      linarith [hS.cardDepLe]
    have h2 : (1 : ℝ) ≤ (((10 : ℕ) : ℝ) / ε) ^ r := one_le_pow₀ h1
    have h3 : sc.T ≤ sc.T ^ (subringInProof_20 + cF + 100) := le_self_pow₀ coefficientNormInProof (by omega)
    have h4 := hS.posCardLe
    have h5 : (2 : ℝ) ≤ sc.T := le_trans (by norm_num) hEqInProof_35
    have h6Impl : sc.T ^ (subringInProof_20 + cF + 100) ≤ (((10 : ℕ) : ℝ) / ε) ^ r * sc.T ^ (subringInProof_20 + cF + 100) :=
      le_mul_of_one_le_left (by positivity) h2
    linarith
  have hByIdentity_126 : (N : ℝ) / 2 ≤ qInProof := by
    obtain ⟨dimInProof_29⟩ : Nonempty MixedSampleSpace := inferInstance
    have hκ' : 0 < κ := by
      rw [hS.hPowIdentity]
      exact Nat.ceil_pos.2 (by positivity)
    let α₁ : matrixInProof_2 κ m := (⟨0, hκ'⟩, 0)
    let e := (X dimInProof_29).1
    have hN1 : 1 ≤ N := by
      have : (1 : ℝ) ≤ N := by linarith
      exact_mod_cast this
    have hvalImpl : (((N - 1 : ℕ) : ZMod N)).val = N - 1 := ZMod.val_natCast_of_lt (by omega)
    have h1 := matrixInProof_955 (e, fun _ => 0) α₁
    have h2 := matrixInProof_955 (e, fun _ => ((N - 1 : ℕ) : ZMod N)) α₁
    simp only [matrixInProof_47, ZMod.val_zero, hvalImpl] at h1 h2
    push_cast [Nat.cast_sub hN1] at h1 h2
    set z : ℤ := (e : matrixInProof_2 κ m → ℤ) α₁
    rcases le_or_gt 0 z with hz | hz
    · have hz' : (0 : ℝ) ≤ z := by exact_mod_cast hz
      have h3 := le_abs_self ((N : ℝ) * z + ((N : ℝ) - 1))
      have h4 : (0 : ℝ) ≤ N * z := by positivity
      linarith
    · have hz' : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
      rw [add_zero] at h1
      have h3 := neg_le_abs ((N : ℝ) * z)
      have h4 : (N : ℝ) * z ≤ -N := by nlinarith
      linarith
  have polynomialCondition_12 : ∀ i, (N : ℝ) * sc.T ^ 10 ≤ Q i := by
    intro i
    refine le_trans ?_ (hQ i)
    have inlInr : (0 : ℝ) ≤ N := by linarith
    calc (N : ℝ) * sc.T ^ 10 = (N / 2) * (2 * sc.T ^ 10) := by ring
      _ ≤ qInProof * sc.T ^ (subringInProof_20 + cF + 100) := by
        apply mul_le_mul hByIdentity_126 (hTBound_2.trans isPreconnectedInProof_12) (by positivity) (by linarith)
  have hLogEqMulLeMulOfNonnegLeft : ∀ i, Real.log (Q i) ≤ sc.T / 2 := by
    intro i
    refine (hLogLePow_12 i).trans ?_
    have : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
        _ = sc.T := Real.rpow_one _
    linarith
  have hκ : 0 < κ := by
    rw [hS.hPowIdentity]
    exact Nat.ceil_pos.2 (by positivity)
  let α₀ : matrixInProof_2 κ m := (⟨0, hκ⟩, 0)
  choose hG he hJ' Q₂ hCoefficientNorm_4 hQ₂ hLogIdentity_22 hEqInProof_41 using fun α : matrixInProof_2 κ m =>
    interInProof w sc g q₀ (i₀ - kl) (kl + hMap) m (icoIndicator_2 g i₀ kl hMap α) N (hArtinLSeriesIdentity_20 α) (Q α.2) (polynomialCondition_12 α.2) (hLogEqMulLeMulOfNonnegLeft α.2) (J α)
  have : ∀ α, NeZero (Q₂ α) := hCoefficientNorm_4
  let sc' := ArtinLSeries.InvAntiPowLeOfLeOneTheory.ScLeOneTheory.existsTop sc 100 (hG α₀) (he α₀)
  let J' : ∀ α : matrixInProof_2 κ m, w.AtTopMeasureCondition sc' (Q α.2) (icoIndicator_2 g i₀ kl hMap α) := fun α => (hJ' α).choose
  have hHJIdentity : ∀ α, (J' α).Y = (J α).Y := fun α => (hJ' α).choose_spec
  let J₂ : ∀ α : matrixInProof_2 κ m, w.AtTopMeasureCondition sc' (Q₂ α) (icoIndicator_2 g i₀ kl hMap α) := fun α => (hEqInProof_41 α).some
  obtain ⟨I, hI⟩ : Loc (pairVariables B' X) := hU.1
  obtain ⟨D, JD, hdisj, hValuationEqOne, hHdisjFinsuppIdentity⟩ := finsuppIdentity (∀ α : matrixInProof_2 κ m, ZMod (Q₂ α)) I
  have valuationSubringInProof_116 : Indep (pairVariables B' X) D :=
    indepInProof hI (ExportDependsOnTheory.dependsOnInProof_2 hHdisjFinsuppIdentity) hdisj
  have hB' : IsUniformLocal B' := ((indepIff).1 hU).1
  have hX : IsUniformLocal X := ((indepIff).1 hU).2.1
  have hB'X : Indep B' X := ((indepIff).1 hU).2.2
  have naturalInProof_47 : IsUniformLocal (pairVariables (pairVariables B' X) D) := (indepIff).2 ⟨hU, hValuationEqOne, valuationSubringInProof_116⟩
  have hNormLeExp : IsUniformLocal fun ω => (B' ω, X ω, D ω) :=
    FamilyOperations.comapGt (cardOfBijectiveCardCongrGt (Equiv.prodAssoc _ _ _).bijective) _ naturalInProof_47
  let ι : AffineHeightSubfieldCondition (κ := κ) Q → ∀ α : matrixInProof_2 κ m, ZMod (Q₂ α) := fun b α => (((b α).val : ℤ) : ZMod (Q₂ α))
  let B'' : MixedSampleSpace → ∀ α : matrixInProof_2 κ m, ZMod (Q₂ α) := fun ω => D ω + ι (B' ω)
  let F : ∀ α : matrixInProof_2 κ m, FamImpl w (ZMod (Q α.2)) := fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl
  let F₂ : ∀ α : matrixInProof_2 κ m, FamImpl w (ZMod (Q₂ α)) := fun α => (J₂ α).toNeZeroSubmoduleZModDigitsData.toFamImpl
  let V : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q := fun o => zMod_19 1 (B' o) (X o)
  let V₂ : MixedSampleSpace → ∀ α : matrixInProof_2 κ m, ZMod (Q₂ α) := fun ω α => D ω α + ((((B' ω α).val : ℤ) + matrixInProof_47 𝓔 N (X ω) α : ℤ) : ZMod (Q₂ α))
  have hOneIdentity_15 : IsUniformLocal V := FamilyOperations.comapGt zModToFun (pairVariables B' X) hU
  have hByIdentity_313 : IsUniformLocal V₂ := by
    have h1 : IsUniformLocal (pairVariables D (pairVariables B' X)) := (indepIff).2 ⟨hValuationEqOne, hU, valuationSubringInProof_116.symm⟩
    have h2 := IsUniformLocal.addGt h1 (fun p : AffineHeightSubfieldCondition (κ := κ) Q × CoeffEvalCondition 𝓔 N => fun α : matrixInProof_2 κ m =>
      ((((p.1 α).val : ℤ) + matrixInProof_47 𝓔 N p.2 α : ℤ) : ZMod (Q₂ α)))
    exact ((indepIff).1 h2).1
  set a := (FamImpl.productSubmodules F).Y V with mvPowerSeriesSlice
  set a₂ := (FamImpl.productSubmodules F₂).Y V₂ with famProductSubmodules_8
  have ha : a.firstMoment = 0 := (FamImpl.productSubmodules F).mean V hOneIdentity_15
  have hfaImpl : IsFixedByStabilizer (pairVariables B' X) a := IsFixedByStabilizer.mono ((FamImpl.productSubmodules F).fix V hOneIdentity_15) (fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    simp only [V, h.1, h.2])
  have ha₂ : a₂.firstMoment = 0 := (FamImpl.productSubmodules F₂).mean V₂ hByIdentity_313
  have hSubmoduleMatrixGtAdd : IsFixedByStabilizer (pairVariables (fun ω => D ω + ι (B' ω)) X) a₂ := IsFixedByStabilizer.mono ((FamImpl.productSubmodules F₂).fix V₂ hByIdentity_313) (fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    funext α
    have h1 := congrFun h.1 α
    simp only [V₂, ι, Pi.add_apply] at h1 ⊢
    push_cast at h1 ⊢
    rw [← add_assoc, ← add_assoc, h1, h.2])
  have hcard : ∀ α, (Q₂ α : ℝ) ≤ Real.exp sc'.T := by
    intro α
    have hpos : (0 : ℝ) < Q₂ α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q₂ α))
    rw [← Real.exp_log hpos]
    apply Real.exp_le_exp.2
    show Real.log (Q₂ α) ≤ 4 * sc.T
    linarith [hLogIdentity_22 α]
  have extInProof_16 : ∀ α : matrixInProof_2 κ m, qInProof / (Q α.2 : ℝ) ≤ 1 / 8 := by
    intro α
    have hpos : (0 : ℝ) < Q α.2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α.2))
    rw [div_le_iff₀ hpos]
    have h8Impl : (8 : ℝ) ≤ sc.T ^ (subringInProof_20 + cF + 100) := le_trans (le_trans (by norm_num) hEqInProof_35) (le_self_pow₀ coefficientNormInProof (by omega))
    have := hQ α.2
    nlinarith
  have hd0Impl := ArtinLSeries.HgoalCoprimeOneLeftTheory.distLeSum_10 w J' J₂ (fun α => hQ₂ α) hcard hNormLeExp (fun x α => matrixInProof_47 𝓔 N x α)
    (fun x α => matrixInProof_955 x α) extInProof_16
  have hA : (FamImpl.productSubmodules fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y
      (fun ω α => B' ω α + ((matrixInProof_47 𝓔 N (X ω) α : ℤ) : ZMod (Q α.2))) = a := by
    show FamImpl.spanUniv_5 _ _ = FamImpl.spanUniv_5 _ _
    unfold FamImpl.spanUniv_5
    congr 1
    funext α
    show (J' α).Y _ = (J α).Y _
    rw [hHJIdentity α]
    congr 1
    funext ω
    simp [V, zMod_19]
  rw [hA] at hd0Impl
  have submoduleZMod_126 : ∀ α (B₀ : MixedSampleSpace → ZMod (Q α.2)) (X₀ : MixedSampleSpace → ZMod N), IsUniformLocal (pairVariables B₀ X₀) →
      conePairing ((F α).Y (mvPolynomialPolynomial_2 B₀ (lieLeNorm X₀))) (entropyFiltration w.A.toGaussianGeometry B₀) ≤ (sc.T ^ 100)⁻¹ := by
    intro α B₀ X₀ hu
    obtain ⟨hR, hCoeffMemSubring, hp, hMulLeMulOfNonnegLeftIdentity_3, hAlgebraMapEqLL, hexpImpl, hmn, hst, hle1, hon, hsupp, hNatDegreeBound, -⟩ := hArtinLSeriesIdentity_4 α
    exact hHsnIdentity w sc g hR hCoeffMemSubring q₀ hp hMulLeMulOfNonnegLeftIdentity_3 (i₀ - kl) (kl + hMap) hAlgebraMapEqLL hexpImpl (icoIndicator_2 g i₀ kl hMap α) m hmn hst hle1 hon
      hsupp N hNatDegreeBound (Q α.2) (polynomialCondition_12 α.2) (hLogEqMulLeMulOfNonnegLeft α.2) (J α) B₀ X₀ hu
  have hMatrixIdentity_6 := ArtinLSeries.HgoalCoprimeOneLeftTheory.matrixLeCard_5 w F (N := N) (B := B') (E := fun ω => (X ω).1)
    (Ξ := fun ω => (X ω).2) hU (fun e α => (N : ℤ) * e.1 α) submoduleZMod_126
  have hV : (fun ω α => B' ω α + (((N : ℤ) * ((X ω).1 : matrixInProof_2 κ m → ℤ) α + (((X ω).2 α).val : ℤ) : ℤ) :
      ZMod (Q α.2))) = V := by
    funext ω α
    simp [V, zMod_19, matrixInProof_47]
  rw [hV] at hMatrixIdentity_6
  have hDistGtToNNReal := ArtinLSeries.MatrixDimDimData.distLeSqrt_3 w.A hNormLeExp ι ha hfaImpl ha₂ hSubmoduleMatrixGtAdd hd0Impl hMatrixIdentity_6
  have withZeroInProof : (arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y X = projFixedByStabilizer X (a ⊞₂ entropyFiltration w.A.toGaussianGeometry B') := by
    unfold arithmeticSearchHeights
    rw [ArtinLSeries.FamImpl.projIdentity_3 _ B' X hU]
    simp only [FamilyOperations.distDistBound, FamilyOperations.comapSubmodule, FamImpl.comapSubmodule, one_smul]
    rfl
  rw [withZeroInProof, dist_comm]
  refine hDistGtToNNReal.2.2.trans ?_
  have hΘ := hS.leTransLe
  have hLogLePow_14 : (Fintype.card (matrixInProof_2 κ m) : ℝ) ≤ sc.T := by
    have hcard : (Fintype.card (matrixInProof_2 κ m) : ℝ) = κ * (m + 1) := by
      simp [matrixInProof_2, Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have h1 : (κ : ℝ) ≤ Θ := hS.realInProof_6
    have h2 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.hMLeR) hS.r_le
    have h3 : Θ ^ 3 ≤ Θ ^ (subringInProof_20 + cF + 100) := pow_le_pow_right₀ (by linarith) (by omega)
    have h4 := hS.hPowBound_7
    have h5 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul h1 (by linarith) (by positivity) (by linarith)
    have h6Impl : Θ * (Θ + 1) ≤ Θ ^ 3 := by nlinarith
    linarith
  have independentInProof_2 : H B' ≤ sc.T ^ 2 := by
    rw [IsUniformLocal.H hB']
    have hc : (Fintype.card (AffineHeightSubfieldCondition (κ := κ) Q) : ℝ) = ∏ α : matrixInProof_2 κ m, (Q α.2 : ℝ) := by
      simp [AffineHeightSubfieldCondition, Fintype.card_pi, ZMod.card]
    rw [hc, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Q α.2))]
    calc ∑ α : matrixInProof_2 κ m, Real.log (Q α.2) ≤ ∑ _α : matrixInProof_2 κ m, sc.T / 2 :=
          Finset.sum_le_sum fun α _ => hLogEqMulLeMulOfNonnegLeft α.2
      _ = (Fintype.card (matrixInProof_2 κ m) : ℝ) * (sc.T / 2) := by simp
      _ ≤ sc.T ^ 2 := by nlinarith
  have hSideEqBy : sc'.e ≤ (sc.T ^ 21)⁻¹ := by
    show ((4 * sc.T) ^ (100 + 1))⁻¹ ≤ (sc.T ^ 21)⁻¹
    apply inv_anti₀ (by positivity)
    calc sc.T ^ 21 ≤ sc.T ^ (100 + 1) := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
      _ ≤ (4 * sc.T) ^ (100 + 1) := pow_le_pow_left₀ hT0Impl.le (by linarith) _
  have hAddEqLeTrans : sc'.τ ≤ (sc.T ^ 84)⁻¹ := by
    show sc.τ ≤ (sc.T ^ 84)⁻¹
    have hE2Nonneg : sc.e ≤ (sc.T ^ 20)⁻¹ := by
      have h0 := hE.subfieldIdentity_2.2.2
      have memComplSingletonIff : sc.T ^ (20 : ℝ) = sc.T ^ (20 : ℕ) := by
        rw [← Real.rpow_natCast]
        norm_num
      rwa [Real.rpow_neg hT0Impl.le, memComplSingletonIff] at h0
    have hq : sc.e / sc.T ≤ (sc.T ^ 21)⁻¹ := by
      rw [div_le_iff₀ hT0Impl]
      calc sc.e ≤ (sc.T ^ 20)⁻¹ := hE2Nonneg
        _ = (sc.T ^ 21)⁻¹ * sc.T := by
          rw [show sc.T ^ 21 = sc.T ^ 20 * sc.T from pow_succ _ _, mul_inv, mul_assoc, inv_mul_cancel₀ hT0Impl.ne',
            mul_one]
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.hPowBound_2
      _ ≤ ((sc.T ^ 21)⁻¹) ^ 4 := pow_le_pow_left₀ (div_nonneg sc.valuePos.le hT0Impl.le) hq 4
      _ = (sc.T ^ 84)⁻¹ := by rw [inv_pow, ← pow_mul]
  have hLeTransIdentity_66 : 0 < qInProof := by linarith
  have hy0 : ∀ α : matrixInProof_2 κ m, 0 ≤ qInProof / (Q α.2 : ℝ) := fun α => div_nonneg hLeTransIdentity_66.le (Nat.cast_nonneg _)
  have hy : ∀ α : matrixInProof_2 κ m, qInProof / (Q α.2 : ℝ) ≤ (sc.T ^ 100)⁻¹ := by
    intro α
    have hpos : (0 : ℝ) < Q α.2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α.2))
    rw [div_le_iff₀ hpos, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    have := hQ α.2
    nlinarith
  have hfin := ArtinLSeries.HgoalCoprimeOneLeftTheory.cardLePow_41 (fun α : matrixInProof_2 κ m => qInProof / (Q α.2 : ℝ)) hEqInProof_35 sc'.valuePos.le hSideEqBy sc'.valuePos_2.le hAddEqLeTrans hy0 hy
    hLogLePow_14 independentInProof_2
  exact hfin

end ArtinLSeries.Filter

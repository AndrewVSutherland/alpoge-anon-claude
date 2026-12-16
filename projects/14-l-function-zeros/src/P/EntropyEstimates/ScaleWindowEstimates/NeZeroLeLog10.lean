module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.GaloisReductionEstimates.EquivariantFamilies.DistLeSqrt
public import P.EntropyEstimates.ScaleWindowEstimates.NeZeroLeLog2
public import P.EntropyEstimates.ScaleWindowEstimates.PolynomialNeNum
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.RpowLeRpowRLeTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

theorem sqrtBound_58 {T h : ℝ} (hT : 1 ≤ T) (hh : Real.sqrt h ≤ T) :
    (T ^ 3)⁻¹ + Real.sqrt (2 * (T ^ 3)⁻¹ + 2 * (T ^ 3)⁻¹ * Real.sqrt h) ≤ 3 / T := by
  have hT0Impl : 0 < T := by linarith
  set t : ℝ := (T ^ 3)⁻¹ with ht
  have ht0Impl : 0 ≤ t := by positivity
  have htT : t * T = (T ^ 2)⁻¹ := by
    rw [ht, show T ^ 3 = T ^ 2 * T by ring, mul_inv, mul_assoc, inv_mul_cancel₀ hT0Impl.ne', mul_one]
  have h1 : t * Real.sqrt h ≤ t * T := mul_le_mul_of_nonneg_left hh ht0Impl
  have h2 : t * 1 ≤ t * T := mul_le_mul_of_nonneg_left hT ht0Impl
  have h4 : (2 / T) ^ 2 = 4 * (t * T) := by rw [htT]; ring
  have hsq : 2 * t + 2 * t * Real.sqrt h ≤ (2 / T) ^ 2 := by rw [h4]; nlinarith
  have hs : Real.sqrt (2 * t + 2 * t * Real.sqrt h) ≤ 2 / T :=
    calc Real.sqrt (2 * t + 2 * t * Real.sqrt h) ≤ Real.sqrt ((2 / T) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 2 / T := Real.sqrt_sq (by positivity)
  have htle : t ≤ 1 / T := by
    rw [ht, one_div]
    have h3 : T ≤ T ^ 3 :=
      calc T = T * 1 := (mul_one T).symm
        _ ≤ T * T ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hT) hT0Impl.le
        _ = T ^ 3 := by ring
    exact inv_anti₀ hT0Impl h3
  calc t + Real.sqrt (2 * t + 2 * t * Real.sqrt h) ≤ 1 / T + 2 / T := add_le_add htle hs
    _ = 3 / T := by ring

theorem hsdefRpowPosOfPosLe (sc : UltrafilterTendstoAtTopRepData) (hT : (100 : ℝ) ≤ sc.T) : 6 / sc.T ≤ ResidueFamilyEstimates.oneInProof sc 4 := by
  have hT0Impl : 0 < sc.T := by linarith
  have coefficientNormInProof : 1 ≤ sc.T := by linarith
  show 6 / sc.T ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 4))
  rw [show ((1 / 3 : ℝ) ^ 4) = 1 / 81 by norm_num]
  have hmarkedImpl : (100 : ℝ) ^ (1 / 2 : ℝ) = 10 := by
    rw [← Real.sqrt_eq_rpow, show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h10Impl : (10 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := by
    rw [← hmarkedImpl]
    exact Real.rpow_le_rpow (by norm_num) hT (by norm_num)
  have h80 : sc.T ^ (1 / 2 : ℝ) ≤ sc.T ^ (80 / 81 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hsplit : sc.T ^ (80 / 81 : ℝ) = sc.T * sc.T ^ (-(1 / 81 : ℝ)) := by
    rw [show (80 / 81 : ℝ) = 1 + -(1 / 81) by norm_num, Real.rpow_add hT0Impl, Real.rpow_one]
  rw [div_le_iff₀ hT0Impl, mul_comm, ← hsplit]
  linarith

theorem locLogBound {κ m : ℕ} (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)] {T : ℝ}
    (hQ : ∀ i, Real.log (Q i) ≤ T) {B : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q} (hB : Loc B) :
    H B ≤ (κ * (m + 1) : ℝ) * T := by
  classical
  refine (ZeroFreeHalfPlane.logBound_3 hB).trans ?_
  rw [Fintype.card_pi]
  simp only [ZMod.card]
  rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α.2)))]
  calc ∑ α : matrixInProof_2 κ m, Real.log (Q α.2) ≤ ∑ _α : matrixInProof_2 κ m, T := Finset.sum_le_sum fun α _ => hQ α.2
    _ = (κ * (m + 1) : ℝ) * T := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      ring

theorem submoduleFam {w : ZeroFreeHalfPlane.PairMemDomUpperData} {κ m N : ℕ} [NeZero N] (𝓔 : Finset (matrixInProof_2 κ m → ℤ)) {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] (J : ∀ α : matrixInProof_2 κ m, FamImpl w (ZMod (Q α.2))) (B : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q)
    (X : MixedSampleSpace → CoeffEvalCondition 𝓔 N) (h : IsUniformLocal (pairVariables B X)) :
    (arithmeticSearchHeights (N := N) 𝓔 J).Y X =
      projFixedByStabilizer X ((FamImpl.productSubmodules J).Y (fun o => zMod_19 1 (B o) (X o)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B) := by
  refine (FamImpl.projIdentity_3 (FamilyOperations.distDistBound (1 : ℝ≥0) Prod.fst (FamilyOperations.comapSubmodule (fun p : AffineHeightSubfieldCondition (κ := κ) Q × CoeffEvalCondition 𝓔 N =>
    zMod_19 1 p.1 p.2) zModToFun (FamImpl.productSubmodules J))) B X h).trans ?_
  show projFixedByStabilizer X ((FamilyOperations.comapSubmodule (fun p : AffineHeightSubfieldCondition (κ := κ) Q × CoeffEvalCondition 𝓔 N => zMod_19 1 p.1 p.2) zModToFun
    (FamImpl.productSubmodules J)).Y (pairVariables B X) ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun o => (pairVariables B X o).1)) = _
  rw [one_smul]
  rfl

theorem famSubmodule_2 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (matrixInProof_2 κ m → ℤ)}
    {Q Q₂ : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] [∀ i, NeZero (Q₂ i)]
    (P : FamImpl w (AffineHeightSubfieldCondition (κ := κ) Q)) (P₂ : FamImpl w (AffineHeightSubfieldCondition (κ := κ) Q₂)) {B : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q} {X : MixedSampleSpace → CoeffEvalCondition 𝓔 N}
    {V : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q₂} (hBX : IsUniformLocal (pairVariables B X)) (hOneIdentity_15 : IsUniformLocal V) (hV : Indep V (pairVariables B X)) {t : ℝ}
    (hd : ∀ D : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q₂, IsUniformLocal (fun o => (B o, X o, D o)) →
      dist (P.Y (fun o => zMod_19 1 (B o) (X o)) ⊞₂ entropyFiltration w.A.toGaussianGeometry D)
        (P₂.Y (fun o => zMod_19 1 (fun α => D o α + (((B o α).val : ℕ) : ZMod (Q₂ α.2))) (X o)) ⊞₂
          entropyFiltration w.A.toGaussianGeometry D) ≤ t)
    (hip : conePairing (P.Y (fun o => zMod_19 1 (B o) (X o))) (entropyFiltration w.A.toGaussianGeometry B) ≤ t) :
    dist (projFixedByStabilizer X (P.Y (fun o => zMod_19 1 (B o) (X o)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B))
      (projFixedByStabilizer X (P₂.Y (fun o => zMod_19 1 (V o) (X o)) ⊞₂ entropyFiltration w.A.toGaussianGeometry V)) ≤
      t + Real.sqrt (2 * t + 2 * t * Real.sqrt (H B)) := by
  classical
  have hX : IsUniformLocal X := ExportDependsOnTheory.submoduleHASubmodule hBX
  have hEqInProof_39 : Indep V X := hV.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule V) (ExportDependsOnTheory.submoduleInjective_2 B X)
  have hIndepIffIdentity_44 : IsUniformLocal (pairVariables V X) := indepIff.2 ⟨hOneIdentity_15, hX, hEqInProof_39⟩
  obtain ⟨ι, hι⟩ : ∃ ι : AffineHeightSubfieldCondition (κ := κ) Q → AffineHeightSubfieldCondition (κ := κ) Q₂,
      ι = fun (b : AffineHeightSubfieldCondition (κ := κ) Q) (α : matrixInProof_2 κ m) => (((b α).val : ℕ) : ZMod (Q₂ α.2)) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q₂, D = fun o => V o - ι (B o) := ⟨_, rfl⟩
  have hDV : (fun o => D o + ι (B o)) = V := by
    funext o
    rw [hD]
    exact sub_add_cancel _ _
  have hU : IsUniformLocal fun o => (B o, X o, D o) := by
    let e : AffineHeightSubfieldCondition (κ := κ) Q₂ × (AffineHeightSubfieldCondition (κ := κ) Q × CoeffEvalCondition 𝓔 N) ≃ AffineHeightSubfieldCondition (κ := κ) Q × CoeffEvalCondition 𝓔 N × AffineHeightSubfieldCondition (κ := κ) Q₂ :=
      { toFun := fun p => (p.2.1, p.2.2, p.1 - ι p.2.1)
        invFun := fun p => (p.2.2 + ι p.1, (p.1, p.2.1))
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    have h := IsUniformLocal.comp (indepIff.2 ⟨hOneIdentity_15, hBX, hV⟩) (ResidueGeometry.uniqueApplySymmApply e)
    rw [hD]
    exact h
  have hres : (fun o => zMod_19 (𝓔 := 𝓔) (N := N) 1
      (fun α : matrixInProof_2 κ m => D o α + (((B o α).val : ℕ) : ZMod (Q₂ α.2))) (X o)) = fun o => zMod_19 1 (V o) (X o) := by
    funext o
    congr 1
    funext α
    rw [hD, hι]
    simp
  have hd' := hd D hU
  rw [hres] at hd'
  have hs := MatrixDimDimData.distLeSqrt_3 w.A hU ι
    (a := (FamilyOperations.comapSubmodule (fun p : AffineHeightSubfieldCondition (κ := κ) Q × CoeffEvalCondition 𝓔 N => zMod_19 1 p.1 p.2) zModToFun P).Y (pairVariables B X))
    (a₂ := (FamilyOperations.comapSubmodule (fun p : AffineHeightSubfieldCondition (κ := κ) Q₂ × CoeffEvalCondition 𝓔 N => zMod_19 1 p.1 p.2) zModToFun P₂).Y (pairVariables V X))
    ((FamilyOperations.comapSubmodule _ zModToFun P).mean _ hBX) ((FamilyOperations.comapSubmodule _ zModToFun P).fix _ hBX)
    ((FamilyOperations.comapSubmodule _ zModToFun P₂).mean _ hIndepIffIdentity_44)
    (by rw [hDV]; exact (FamilyOperations.comapSubmodule _ zModToFun P₂).fix _ hIndepIffIdentity_44) hd' hip
  rw [hDV] at hs
  exact hs.2.1

theorem neZeroLeLog_7 (hH : NeZeroMeasurableConditionCondition) : ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl hMap : ℕ),
      PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap →
    ∀ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), Function.Injective (matrixInProof_47 𝓔 N) →
    ∀ qInProof : ℝ, (∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) → Real.log qInProof ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, qInProof * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : matrixInProof_2 κ m, w.AtTopMeasureCondition sc (Q α.2) (icoIndicator_2 g i₀ kl hMap α),
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], (∀ i, qInProof * sc.T ^ c ≤ Q' i) →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J' : ∀ α : matrixInProof_2 κ m, w.AtTopMeasureCondition sc (Q' α.2) (icoIndicator_2 g i₀ kl hMap α),
      FamilyOperations.CondSuccCondition (arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)
        (arithmeticSearchHeights (N := N) 𝓔 fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ResidueFamilyEstimates.oneInProof sc 4) := by
  classical
  obtain ⟨C₁, c₁, hHsnIdentity⟩ := PowLeOfLeOneInvAntiTheory.neZeroLeLog_5 hH 3
  obtain ⟨C₂, c₂, toMultilinearMapInProof⟩ := PowLeOfLeOneInvAntiTheory.polynomialNeNum hH 3
  refine ⟨max C₁ C₂, max (max c₁ c₂) 3, ?_⟩
  intro C c hC hc w sc g hMaxEqBy_2 ε Θ r κ m N _ ϖ i₀ kl hMap hS 𝓔 hinj qInProof matrixInProof_955 hLogLePow_15 Q _ hQ hLogLePow_11 J Q' _ hQ' hLogLePow_19 J' X
    hX
  have hC₁ : C₁ ≤ C := le_trans (le_max_left _ _) hC
  have hC₂ : C₂ ≤ C := le_trans (le_max_right _ _) hC
  have hc₁ : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hc₂ : c₂ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hc3 : 3 ≤ c := le_trans (le_max_right _ _) hc
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hPowEqHc_2 : sc.T ^ (1 / 1000 : ℝ) / 2 ≤ sc.T := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      simpa using Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    have h0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (by linarith) _
    linarith
  have hΘ : (100 : ℝ) ≤ Θ := hS.leTransLe
  have hPowEqLeTrans : Θ ^ 3 ≤ sc.T := (pow_le_pow_right₀ (by linarith) hc3).trans hS.hPowBound_7
  have hCardEqStep : (κ : ℝ) * (m + 1) ≤ sc.T := by
    have hm : (m : ℝ) ≤ Θ := (Nat.cast_le.2 hS.hMLeR).trans hS.r_le
    have hk : (κ : ℝ) ≤ Θ := hS.realInProof_6
    have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul hk (by linarith) (by positivity) (by linarith)
    nlinarith
  have realInProof_55 : ∀ {Q₀ : Fin (m + 1) → ℕ} [∀ i, NeZero (Q₀ i)],
      (∀ i, Real.log (Q₀ i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) → ∀ B₀ : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q₀, Loc B₀ →
      Real.sqrt (H B₀) ≤ sc.T := by
    intro Q₀ _ inrInProof_38 B₀ hB₀
    have h := locLogBound Q₀ (fun i => (inrInProof_38 i).trans hPowEqHc_2) hB₀
    have h2 : H B₀ ≤ sc.T ^ 2 := h.trans (by nlinarith)
    calc Real.sqrt (H B₀) ≤ Real.sqrt (sc.T ^ 2) := Real.sqrt_le_sqrt h2
      _ = sc.T := Real.sqrt_sq (by linarith)
  obtain ⟨Q₂, hQ₂, K, hK⟩ := toMultilinearMapInProof C c hC₂ hc₂ w sc g hMaxEqBy_2 ε Θ r κ m N ϖ i₀ kl hMap hS 𝓔 hinj qInProof matrixInProof_955 hLogLePow_15
    (fun i => max (Q i) (Q' i)) (fun i => by
      show Real.log ((max (Q i) (Q' i) : ℕ) : ℝ) ≤ _
      rcases le_total (Q i) (Q' i) with h | h
      · rw [max_eq_right h]; exact hLogLePow_19 i
      · rw [max_eq_left h]; exact hLogLePow_11 i)
  obtain ⟨B, hBuImpl, hBX⟩ := isRatLeSqrt (AffineHeightSubfieldCondition (κ := κ) Q) hX.1
  have hIndepIffIdentity_6 : IsUniformLocal (pairVariables B X) := indepIff.2 ⟨hBuImpl, hX, hBX⟩
  obtain ⟨B', hZModEqBy_2, indepInProof_55⟩ := isRatLeSqrt (AffineHeightSubfieldCondition (κ := κ) Q') hIndepIffIdentity_6.1
  have hIndepIffIdentity_19 : IsUniformLocal (pairVariables B' (pairVariables B X)) := indepIff.2 ⟨hZModEqBy_2, hIndepIffIdentity_6, indepInProof_55⟩
  obtain ⟨V, hOneIdentity_15, hFilterIdentity⟩ := isRatLeSqrt (AffineHeightSubfieldCondition (κ := κ) Q₂) hIndepIffIdentity_19.1
  have hB'X : Indep B' X := indepInProof_55.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule B') (ExportDependsOnTheory.submoduleInjective_2 B X)
  have hIndepIffIdentity_15 : IsUniformLocal (pairVariables B' X) := indepIff.2 ⟨hZModEqBy_2, hX, hB'X⟩
  have hIndepIdentity_126 : Indep V (pairVariables B X) :=
    hFilterIdentity.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule V) (ExportDependsOnTheory.submoduleInjective_2 B' (pairVariables B X))
  have hIndepEqMono_34 : Indep V (pairVariables B' X) := hFilterIdentity.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule V) (fun ω ω' h => by
    simp only [pairVariables, Prod.mk.injEq] at h ⊢
    exact ⟨h.1, h.2.2⟩)
  have hs₁ := famSubmodule_2 (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (FamImpl.productSubmodules K) hIndepIffIdentity_6 hOneIdentity_15 hIndepIdentity_126
    (hK Q hQ (fun i => le_max_left _ _) J B X)
    (hHsnIdentity C c hC₁ hc₁ w sc g hMaxEqBy_2 ε Θ r κ m N ϖ i₀ kl hMap hS 𝓔 hinj qInProof matrixInProof_955 hLogLePow_15 Q hQ hLogLePow_11 J B X hIndepIffIdentity_6)
  have hs₂ := famSubmodule_2 (FamImpl.productSubmodules fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (FamImpl.productSubmodules K) hIndepIffIdentity_15 hOneIdentity_15 hIndepEqMono_34
    (hK Q' hQ' (fun i => le_max_right _ _) J' B' X)
    (hHsnIdentity C c hC₁ hc₁ w sc g hMaxEqBy_2 ε Θ r κ m N ϖ i₀ kl hMap hS 𝓔 hinj qInProof matrixInProof_955 hLogLePow_15 Q' hQ' hLogLePow_19 J' B' X hIndepIffIdentity_15)
  rw [submoduleFam 𝓔 _ B X hIndepIffIdentity_6, submoduleFam 𝓔 _ B' X hIndepIffIdentity_15]
  refine (dist_triangle_right _ _ (projFixedByStabilizer X ((FamImpl.productSubmodules K).Y (fun o => zMod_19 1 (V o) (X o)) ⊞₂
    entropyFiltration w.A.toGaussianGeometry V))).trans ?_
  calc _ ≤ 3 / sc.T + 3 / sc.T :=
        add_le_add (hs₁.trans (sqrtBound_58 coefficientNormInProof (realInProof_55 hLogLePow_11 B hBuImpl.1))) (hs₂.trans (sqrtBound_58 coefficientNormInProof (realInProof_55 hLogLePow_19 B' hZModEqBy_2.1)))
    _ = 6 / sc.T := by ring
    _ ≤ ResidueFamilyEstimates.oneInProof sc 4 := hsdefRpowPosOfPosLe sc sc.tEqLeSelfPowLe

end ArtinLSeries.Filter.RpowLeRpowRLeTheory

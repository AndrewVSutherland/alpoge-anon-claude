module

public import P.ResidueBoxFamilies.RampProfiles.FamZMod
import P.ResidueBoxFamilies.FamilyClosenessBounds.SmulIdentity
import P.ResidueBoxFamilies.FamilyOperations.EquivArrowProdEquivProdArrow
import P.ResidueBoxFamilies.FamilyClosenessBounds.DistBound8
import P.ResidueBoxFamilies.FamilyClosenessBounds.LogBound
import P.ResidueBoxFamilies.FamilyClosenessBounds.LogBound2
import P.ResidueBoxFamilies.FamilyClosenessBounds.UnivCard
import P.GaloisPrimeEstimates.ScaleParameters.SpanIdentity
import P.ResidueBoxFamilies.FamilyClosenessBounds.DistBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.SqrtLeSqrtSqSqrtTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ResidueFamilyEstimates

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem updateGt {V : MixedSampleSpace → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : IsUniformLocal V) :
    IsUniformLocal fun o => (zMod_2 (V o).1 (V o).2, (V o).2) := by
  let e : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) ≃ ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) :=
    { toFun := fun a => (zMod_2 a.1 a.2, a.2)
      invFun := fun a => (fun α => a.1 α - ((a.2 α).val : ZMod (q α)), a.2)
      left_inv := fun a => by
        refine Prod.ext ?_ rfl
        funext α
        simp [zMod_2]
      right_inv := fun a => by
        refine Prod.ext ?_ rfl
        funext α
        simp [zMod_2] }
  exact comapGt (FamilyOperations.uniqueApplySymmApply e) V hV

omit [Fintype σ] [DecidableEq σ] [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] in
theorem zModIdentity_188 (V : MixedSampleSpace → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) :
    entropyFiltration w.A.toGaussianGeometry (fun o => (zMod_2 (V o).1 (V o).2, (V o).2)) = entropyFiltration w.A.toGaussianGeometry V := by
  refine leAntisymmSetoidBoundEq (fun ω ω' h => ?_) (fun ω ω' h => ?_)
  · rw [h]
  · simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    refine Prod.ext ?_ h2
    funext α
    have := congrFun h1 α
    simp only [zMod_2] at this
    rw [h2] at this
    exact add_right_cancel this

theorem distLeCard_23 {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : σ → ℕ → ℝ → ℝ≥0} (hT : TendstoNhdsCondition sc)
    (ζ : ∀ α, NeZeroFamZModCellData w sc (q α) (a α)) (ζ' : ∀ α, NeZeroFamZModCellData w sc (q' α) (a α)) (hζ : ∀ α, NeZeroSubmoduleZModData (ζ α))
    (hζ' : ∀ α, NeZeroSubmoduleZModData (ζ' α)) (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hLogLePow_11 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (a α))
    {V : MixedSampleSpace → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : IsUniformLocal V) :
    dist ((FamImpl.productSubmodules fun α => (ζ α).toFamImpl).Y (fun o => zMod_2 (V o).1 (V o).2) ⊞₂
        entropyFiltration w.A.toGaussianGeometry (fun o => (V o).1))
      ((FamImpl.productSubmodules fun α => (ζ' α).toFamImpl).Y (fun o => (V o).2) ⊞₂ entropyFiltration w.A.toGaussianGeometry (fun o => (V o).1)) ≤
      √(Fintype.card σ) * oneInProof sc 2 := by
  classical
  have hZu : IsUniformLocal fun o => (V o).1 := (LevelLift.indepGt_5 hV).1
  have hValuationEqOne : IsUniformLocal fun o => zMod_2 (V o).1 (V o).2 := (LevelLift.indepGt_5 (updateGt hV)).1
  have hW : IsUniformLocal fun o α => ((V o).1 α, (V o).2 α) := by
    have h := comapGt
      (FamilyOperations.uniqueApplySymmApply (FamilyOperations.equivArrowProdEquivProdArrow (Γ := fun α => ZMod (q α)) (Φ := fun α => ZMod (q' α)))) V hV
    exact h
  obtain ⟨hHX_14, hHX_16⟩ := iffCardSubmoduleIndep.mp hW
  obtain ⟨hHX_12, hHX_15⟩ := iffCardSubmoduleIndep.mp hZu
  obtain ⟨hHX_13, -⟩ := iffCardSubmoduleIndep.mp hValuationEqOne
  have logHeightInProof_10 := ZeroFreeHalfPlane.spanIdentity_11 w.A hHX_15 fun k => (hHX_12 k).1
  have hA : ∀ k, IsFixedByStabilizer (fun o => ((V o).1 k, (V o).2 k)) ((ζ k).Y fun o => zMod_2 (V o).1 (V o).2 k) ∧
      ((ζ k).Y fun o => zMod_2 (V o).1 (V o).2 k).firstMoment = 0 := fun k =>
    ⟨IsFixedByStabilizer.mono ((ζ k).fix _ (hHX_13 k)) fun ω ω' h => by
        simp only [Prod.mk.injEq] at h
        simp only [zMod_2, h.1, h.2],
      (ζ k).mean _ (hHX_13 k)⟩
  have hB : ∀ k, IsFixedByStabilizer (fun o => ((V o).1 k, (V o).2 k)) ((ζ' k).Y fun o => (V o).2 k) ∧
      ((ζ' k).Y fun o => (V o).2 k).firstMoment = 0 := fun k =>
    ⟨IsFixedByStabilizer.mono ((ζ' k).fix _ (LevelLift.indepGt_5 (hHX_14 k)).2.1) fun ω ω' h => by
        simp only [Prod.mk.injEq] at h
        simp only [h.2],
      (ζ' k).mean _ (LevelLift.indepGt_5 (hHX_14 k)).2.1⟩
  have hF : ∀ k, IsFixedByStabilizer (fun o => ((V o).1 k, (V o).2 k)) (entropyFiltration w.A.toGaussianGeometry fun o => (V o).1 k) ∧
      (entropyFiltration w.A.toGaussianGeometry fun o => (V o).1 k).firstMoment = 0 := fun k =>
    ⟨IsFixedByStabilizer.mono (submoduleMatrix_3 (hHX_12 k).1) fun ω ω' h => by
        simp only [Prod.mk.injEq] at h
        simp only [h.1],
      by simpa [FamImpl.filterLocal] using (FamImpl.filterLocal (w := w) (1 : ℝ≥0)).mean _ (hHX_12 k)⟩
  have e1 : (2 * (1 / 2 : ℝ≥0)) = 1 := by norm_num
  have submoduleValuationSubring := ZeroFreeHalfPlane.spanIdentity_49 w.A hHX_16 _ _ hA hF (1 / 2)
  have arithmeticConstantTuple := ZeroFreeHalfPlane.spanIdentity_49 w.A hHX_16 _ _ hB hF (1 / 2)
  rw [e1, one_smul] at submoduleValuationSubring arithmeticConstantTuple
  simp only [one_smul] at submoduleValuationSubring arithmeticConstantTuple
  have hsq := ZeroFreeHalfPlane.distIdentity_25 w.A hHX_16 _ _
    (fun k => ⟨ShareDistSmulTheory.submoduleMatrixGt (hA k).1 (hF k).1, by rw [L2Filtration.addIdentity, (hA k).2, (hF k).2, add_zero]⟩)
    (fun k => ⟨ShareDistSmulTheory.submoduleMatrixGt (hB k).1 (hF k).1, by rw [L2Filtration.addIdentity, (hB k).2, (hF k).2, add_zero]⟩)
  have hk : ∀ k, dist ((ζ k).Y (fun o => zMod_2 (V o).1 (V o).2 k) ⊞₂ entropyFiltration w.A.toGaussianGeometry fun o => (V o).1 k)
      ((ζ' k).Y (fun o => (V o).2 k) ⊞₂ entropyFiltration w.A.toGaussianGeometry fun o => (V o).1 k) ≤ oneInProof sc 2 := fun k =>
    ArtinLSeries.ResidueFamilyEstimates.distBound_83 (hq k) (hQ k) (hLogLePow_11 k) hT (J k) (hζ k) (hζ' k) (hHX_14 k)
  have hP : (FamImpl.productSubmodules fun α => (ζ α).toFamImpl).Y (fun o => zMod_2 (V o).1 (V o).2) ⊞₂
      entropyFiltration w.A.toGaussianGeometry (fun o => (V o).1) = boxSum Finset.univ fun k =>
        (ζ k).Y (fun o => zMod_2 (V o).1 (V o).2 k) ⊞₂ entropyFiltration w.A.toGaussianGeometry fun o => (V o).1 k := by
    rw [← submoduleValuationSubring, logHeightInProof_10]
    rfl
  have hP' : (FamImpl.productSubmodules fun α => (ζ' α).toFamImpl).Y (fun o => (V o).2) ⊞₂
      entropyFiltration w.A.toGaussianGeometry (fun o => (V o).1) = boxSum Finset.univ fun k =>
        (ζ' k).Y (fun o => (V o).2 k) ⊞₂ entropyFiltration w.A.toGaussianGeometry fun o => (V o).1 k := by
    rw [← arithmeticConstantTuple, logHeightInProof_10]
    rfl
  rw [hP, hP']
  have e2 : 0 ≤ oneInProof sc 2 := Real.rpow_nonneg (le_trans (by positivity) hT.1) _
  have hs : dist (boxSum Finset.univ fun k =>
        (ζ k).Y (fun o => zMod_2 (V o).1 (V o).2 k) ⊞₂ entropyFiltration w.A.toGaussianGeometry fun o => (V o).1 k)
      (boxSum Finset.univ fun k => (ζ' k).Y (fun o => (V o).2 k) ⊞₂ entropyFiltration w.A.toGaussianGeometry fun o => (V o).1 k) ^ 2 ≤
      (√(Fintype.card σ) * oneInProof sc 2) ^ 2 := by
    rw [hsq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc _ ≤ ∑ _k : σ, oneInProof sc 2 ^ 2 := Finset.sum_le_sum fun k _ => pow_le_pow_left₀ dist_nonneg (hk k) 2
      _ = _ := by simp [Finset.card_univ]
  exact (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) e2) two_ne_zero).mp hs

theorem zModGt_107 {V : MixedSampleSpace → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : IsUniformLocal V) :
    (∀ α, IsUniformLocal fun o => ((V o).1 α, (V o).2 α)) ∧ MutuallyIndependent fun α o => ((V o).1 α, (V o).2 α) := by
  have hW : IsUniformLocal fun o => (FamilyOperations.equivArrowProdEquivProdArrow (Γ := fun α => ZMod (q α)) (Φ := fun α => ZMod (q' α))) (V o) :=
    comapGt (FamilyOperations.uniqueApplySymmApply FamilyOperations.equivArrowProdEquivProdArrow) V hV
  exact (iffCardSubmoduleIndep (E := fun α o => ((V o).1 α, (V o).2 α))).mp hW

theorem distBound_255 {q₀ realInProof_178 : ℕ} [NeZero q₀] [NeZero realInProof_178] {a₀ : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0} (hθ : θ ≤ 1)
    {isOfFinOrderInProof_8 : NeZeroFamZModCellData w sc q₀ a₀} {hXInProof_21 : NeZeroFamZModCellData w sc realInProof_178 a₀} (isPrimitiveRoot_16 : NeZeroSubmoduleZModData isOfFinOrderInProof_8) (hXInProof_20 : NeZeroSubmoduleZModData hXInProof_21)
    {Z : MixedSampleSpace → ZMod q₀} {X : MixedSampleSpace → ZMod realInProof_178} (setoidInProof_19 : IsUniformLocal fun o => (Z o, X o))
    (hDX : IsUniformLocal fun o => (Z o + ((X o).val : ZMod q₀), X o)) :
    dist (θ • entropyFiltration w.A.toGaussianGeometry (fun o => (Z o, X o))) (isOfFinOrderInProof_8.Y fun o => Z o + ((X o).val : ZMod q₀)) ^ 2 ≤
      dist (θ • entropyFiltration w.A.toGaussianGeometry (fun o => (Z o, X o))) (hXInProof_21.Y X) ^ 2 + 6 / sc.T := by
  obtain ⟨hValuationEqOne, hXLeExp, hIndepGt_5⟩ := LevelLift.indepGt_5 hDX
  obtain ⟨-, -, hIndepIff_29⟩ := LevelLift.indepGt_5 setoidInProof_19
  have hIsUnitIdentity : IsUniformLocal fun o => Z o + ((X o).val : ZMod q₀) := hValuationEqOne
  have hCircleMapIdentity_3 : IsUniformLocal X := hXLeExp
  have hIndepIdentity_124 : Indep (fun o => Z o + ((X o).val : ZMod q₀)) X := hIndepGt_5
  have hIndepIdentity_81 : Indep X Z := Indep.symm hIndepIff_29
  have specInProof : IsFixedByStabilizer (fun o => Z o + ((X o).val : ZMod q₀)) (isOfFinOrderInProof_8.Y fun o => Z o + ((X o).val : ZMod q₀)) :=
    isOfFinOrderInProof_8.fix _ hIsUnitIdentity
  have specInProof_3 : IsFixedByStabilizer X (hXInProof_21.Y X) := hXInProof_21.fix _ hCircleMapIdentity_3
  have e1 : entropyFiltration w.A.toGaussianGeometry (fun o => (Z o, X o)) =
      entropyFiltration w.A.toGaussianGeometry (pairVariables (fun o => Z o + ((X o).val : ZMod q₀)) X) := by
    refine leAntisymmSetoidBoundEq (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · simp only [pairVariables, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      rw [h2] at h1
      simp only [Prod.mk.injEq]
      exact ⟨add_right_cancel h1, h2⟩
    · simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      simp only [pairVariables, h1, h2]
  have e2 : entropyFiltration w.A.toGaussianGeometry (fun o => (Z o, X o)) = entropyFiltration w.A.toGaussianGeometry (pairVariables X Z) := by
    refine leAntisymmSetoidBoundEq (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · simp only [pairVariables, Prod.mk.injEq] at h
      simp only [h.1, h.2]
    · simp only [Prod.mk.injEq] at h
      simp only [pairVariables, h.1, h.2]
  have iA := (matrixIdentity_19 (W := w.A.toGaussianGeometry) hIndepIdentity_124 specInProof).1
  have iMemRules := (matrixIdentity_19 (W := w.A.toGaussianGeometry) hIndepIdentity_81 specInProof_3).1
  rw [← e1] at iA
  rw [← e2] at iMemRules
  have hAuxBnd := isPrimitiveRoot_16.powEqFinrank _ hIsUnitIdentity
  have pAImpl := isPrimitiveRoot_16.submoduleZMod_73 _ hIsUnitIdentity
  have powBoundInProof_14 := hXInProof_20.powEqFinrank _ hCircleMapIdentity_3
  have pB := hXInProof_20.submoduleZMod_73 _ hCircleMapIdentity_3
  rw [integrableOnEqIoi, integrableOnEqIoi, matrixIdentity_4, matrixIdentity_4, matrixIdentity (entropyFiltration _ _) (isOfFinOrderInProof_8.Y _),
    matrixIdentity (entropyFiltration _ _) (hXInProof_21.Y X), iA, iMemRules]
  have hT : 0 < sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hValuePos_26 : (0 : ℝ) ≤ θ := θ.2
  have hOneLeExp : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  rw [abs_le] at hAuxBnd pAImpl powBoundInProof_14 pB
  have hEncardEqLtOfLeOfLt : 0 < 1 / sc.T := by positivity
  have h6Impl : 6 / sc.T = 6 * (1 / sc.T) := by ring
  rw [h6Impl]
  nlinarith [mul_le_mul_of_nonneg_left (show conePairing (hXInProof_21.Y X) (entropyFiltration w.A.toGaussianGeometry X) -
    conePairing (isOfFinOrderInProof_8.Y fun o => Z o + ((X o).val : ZMod q₀)) (entropyFiltration w.A.toGaussianGeometry fun o => Z o + ((X o).val : ZMod q₀)) ≤
      2 * (1 / sc.T) by linarith) hValuePos_26]

theorem distLePow_58 {q₀ realInProof_178 Q₀ : ℕ} [NeZero q₀] [NeZero realInProof_178] [NeZero Q₀] {a₀ : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}
    (hθ : θ ≤ 1) (hT : TendstoNhdsCondition sc) {hXInProof_21 : NeZeroFamZModCellData w sc realInProof_178 a₀} (hXInProof_20 : NeZeroSubmoduleZModData hXInProof_21)
    (hq : (realInProof_178 : ℝ) * sc.T ^ 4 ≤ q₀) (hQ : (q₀ : ℝ) * sc.T ^ 10 ≤ Q₀)
    (hLogLePow_11 : Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ)) (J : w.AtTopMeasureCondition sc Q₀ a₀)
    {Z : MixedSampleSpace → ZMod q₀} {X : MixedSampleSpace → ZMod realInProof_178} (setoidInProof_19 : IsUniformLocal fun o => (Z o, X o)) :
    dist (θ • entropyFiltration w.A.toGaussianGeometry (fun o => (Z o, X o))) (hXInProof_21.Y X) ^ 2 ≤ 6 * (sc.T ^ (1 / 1000 : ℝ) + 1) := by
  have hXLeExp : IsUniformLocal X := (LevelLift.indepGt_5 setoidInProof_19).2.1
  have powBoundInProof_14 := hXInProof_20.powEqFinrank X hXLeExp
  obtain ⟨E, hE, -⟩ := isRatLeSqrt (ZMod Q₀) setoidInProof_19.1
  have hG := ContinuousCoeContinuousOnInvTheory.logBound_81 J hE
  have hByIdentity := hT.2.1
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have hLamEqLamSubmodule : radius (entropyFiltration w.A.toGaussianGeometry (fun o => (Z o, X o))) ^ 2 = Real.log ((q₀ : ℝ) * realInProof_178) := by
    rw [radius_sq_entropyFiltration_eq_entropy setoidInProof_19.1, IsUniformLocal.H setoidInProof_19, Fintype.card_prod, ZMod.card, ZMod.card]
    push_cast
    rfl
  have hq0Impl : (0 : ℝ) < q₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₀)
  have hConstantCoeffEqZero_2 : (0 : ℝ) < realInProof_178 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne realInProof_178)
  have hcoordEach_2 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ (by linarith)
  have hExpBound_10 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (by linarith)
  have hqqImpl : (realInProof_178 : ℝ) ≤ q₀ := le_trans (le_mul_of_one_le_right hConstantCoeffEqZero_2.le hcoordEach_2) hq
  have hqQ : (q₀ : ℝ) ≤ Q₀ := le_trans (le_mul_of_one_le_right hq0Impl.le hExpBound_10) hQ
  have l1 : Real.log q₀ ≤ sc.T ^ (1 / 1000 : ℝ) := (Real.log_le_log hq0Impl hqQ).trans hLogLePow_11
  have l2Impl : Real.log realInProof_178 ≤ Real.log q₀ := Real.log_le_log hConstantCoeffEqZero_2 hqqImpl
  rw [Real.log_mul hq0Impl.ne' hConstantCoeffEqZero_2.ne'] at hLamEqLamSubmodule
  have hd : dist (θ • entropyFiltration w.A.toGaussianGeometry (fun o => (Z o, X o))) (hXInProof_21.Y X) ≤
      radius (θ • entropyFiltration w.A.toGaussianGeometry (fun o => (Z o, X o))) + radius (hXInProof_21.Y X) := by
    have := dist_triangle (θ • entropyFiltration w.A.toGaussianGeometry (fun o => (Z o, X o))) 0 (hXInProof_21.Y X)
    rwa [dist_comm _ (0 : w.A.M.F), LeSqrtPowLePowIffLeftTheory.distIdentity_103, LeSqrtPowLePowIffLeftTheory.distIdentity_103] at this
  rw [valuationIdentity_3] at hd
  have hValuePos_26 : (0 : ℝ) ≤ θ := θ.2
  have hOneLeExp : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  rw [abs_le] at powBoundInProof_14
  have hEncardEqLtOfLeOfLt : 1 / sc.T ≤ 1 := by rw [div_le_one hT0Impl]; linarith
  have n0 : 0 ≤ radius (entropyFiltration w.A.toGaussianGeometry (fun o => (Z o, X o))) := by
    rw [← LeSqrtPowLePowIffLeftTheory.distIdentity_103]; exact dist_nonneg
  have n1 : 0 ≤ radius (hXInProof_21.Y X) := by
    rw [← LeSqrtPowLePowIffLeftTheory.distIdentity_103]; exact dist_nonneg
  have d0 := dist_nonneg (x := θ • entropyFiltration w.A.toGaussianGeometry (fun o => (Z o, X o))) (y := hXInProof_21.Y X)
  have stdAddCharInProof_13 : ((θ : ℝ) * radius (entropyFiltration w.A.toGaussianGeometry (fun o => (Z o, X o)))) ^ 2 ≤
      2 * sc.T ^ (1 / 1000 : ℝ) := by
    rw [mul_pow]
    have : (θ : ℝ) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (radius (entropyFiltration w.A.toGaussianGeometry (fun o => (Z o, X o))))]
  nlinarith [sq_nonneg ((θ : ℝ) * radius (entropyFiltration w.A.toGaussianGeometry (fun o => (Z o, X o))) - radius (hXInProof_21.Y X))]

theorem distBound_210 {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0} (hθ : θ ≤ 1)
    (ζ : ∀ α, NeZeroFamZModCellData w sc (q α) (a α)) (ζ' : ∀ α, NeZeroFamZModCellData w sc (q' α) (a α)) (hζ : ∀ α, NeZeroSubmoduleZModData (ζ α))
    (hζ' : ∀ α, NeZeroSubmoduleZModData (ζ' α)) {V : MixedSampleSpace → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : IsUniformLocal V) :
    dist (θ • entropyFiltration w.A.toGaussianGeometry V) ((FamImpl.productSubmodules fun α => (ζ α).toFamImpl).Y (fun o => zMod_2 (V o).1 (V o).2)) ≤
      dist (θ • entropyFiltration w.A.toGaussianGeometry V) ((FamImpl.productSubmodules fun α => (ζ' α).toFamImpl).Y (fun o => (V o).2)) +
        √(6 * Fintype.card σ / sc.T) := by
  classical
  obtain ⟨hBoundedDegreeIdentity, overIndep_2⟩ := zModGt_107 hV
  obtain ⟨hCardEqCardLeUniv, -⟩ := zModGt_107 (updateGt hV)
  have hFV : entropyFiltration w.A.toGaussianGeometry V =
      boxSum Finset.univ fun α => entropyFiltration w.A.toGaussianGeometry (fun o => ((V o).1 α, (V o).2 α)) := by
    rw [ZeroFreeHalfPlane.spanIdentity_11 w.A overIndep_2 (fun α => (hBoundedDegreeIdentity α).1)]
    refine leAntisymmSetoidBoundEq (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · have h1 : (V ω).1 = (V ω').1 := funext fun α => (Prod.mk.inj (congrFun h α)).1
      have h2 : (V ω).2 = (V ω').2 := funext fun α => (Prod.mk.inj (congrFun h α)).2
      exact Prod.ext h1 h2
    · funext α
      simp only [h]
  have tendstoAtTop_26 : θ • entropyFiltration w.A.toGaussianGeometry V =
      boxSum Finset.univ fun α => θ • entropyFiltration w.A.toGaussianGeometry (fun o => ((V o).1 α, (V o).2 α)) := by
    rw [hFV, ZeroFreeHalfPlane.spanIdentity_3]
  have hx : ∀ α, IsFixedByStabilizer (fun o => ((V o).1 α, (V o).2 α))
      (θ • entropyFiltration w.A.toGaussianGeometry (fun o => ((V o).1 α, (V o).2 α))) ∧
      (θ • entropyFiltration w.A.toGaussianGeometry (fun o => ((V o).1 α, (V o).2 α))).firstMoment = 0 :=
    fun α => ⟨(FamImpl.filterLocal (w := w) θ).fix _ (hBoundedDegreeIdentity α), (FamImpl.filterLocal (w := w) θ).mean _ (hBoundedDegreeIdentity α)⟩
  have hB : ∀ α, IsFixedByStabilizer (fun o => ((V o).1 α, (V o).2 α)) ((ζ' α).Y fun o => (V o).2 α) ∧
      ((ζ' α).Y fun o => (V o).2 α).firstMoment = 0 := by
    intro α
    have hX' : IsUniformLocal fun o => (V o).2 α := (LevelLift.indepGt_5 (hBoundedDegreeIdentity α)).2.1
    refine ⟨IsFixedByStabilizer.mono ((ζ' α).fix _ hX') (fun ω ω' h => ?_), (ζ' α).mean _ hX'⟩
    simp only [Prod.mk.injEq] at h
    simp only [h.2]
  have dBImpl := ZeroFreeHalfPlane.distIdentity_25 w.A overIndep_2 _ _ hx hB
  have logHeightInProof_8 : (FamImpl.productSubmodules fun α => (ζ' α).toFamImpl).Y (fun o => (V o).2) =
      boxSum Finset.univ fun α => (ζ' α).Y fun o => (V o).2 α := rfl
  have hA : ∀ α, IsFixedByStabilizer (fun o => ((V o).1 α, (V o).2 α)) ((ζ α).Y fun o => zMod_2 (V o).1 (V o).2 α) ∧
      ((ζ α).Y fun o => zMod_2 (V o).1 (V o).2 α).firstMoment = 0 := by
    intro α
    have hD' : IsUniformLocal fun o => zMod_2 (V o).1 (V o).2 α := (LevelLift.indepGt_5 (hCardEqCardLeUniv α)).1
    refine ⟨IsFixedByStabilizer.mono ((ζ α).fix _ hD') (fun ω ω' h => ?_), (ζ α).mean _ hD'⟩
    simp only [Prod.mk.injEq] at h
    simp only [zMod_2, h.1, h.2]
  have dA := ZeroFreeHalfPlane.distIdentity_25 w.A overIndep_2 _ _ hx hA
  have absoluteValueInProof_13 : (FamImpl.productSubmodules fun α => (ζ α).toFamImpl).Y (fun o => zMod_2 (V o).1 (V o).2) =
      boxSum Finset.univ fun α => (ζ α).Y fun o => zMod_2 (V o).1 (V o).2 α := rfl
  rw [absoluteValueInProof_13, logHeightInProof_8, tendstoAtTop_26]
  have hsum : (∑ α, dist (θ • entropyFiltration w.A.toGaussianGeometry (fun o => ((V o).1 α, (V o).2 α)))
      ((ζ α).Y fun o => zMod_2 (V o).1 (V o).2 α) ^ 2) ≤
      (∑ α, dist (θ • entropyFiltration w.A.toGaussianGeometry (fun o => ((V o).1 α, (V o).2 α))) ((ζ' α).Y fun o => (V o).2 α) ^ 2) +
        Fintype.card σ * (6 / sc.T) := by
    calc _ ≤ ∑ α, (dist (θ • entropyFiltration w.A.toGaussianGeometry (fun o => ((V o).1 α, (V o).2 α)))
          ((ζ' α).Y fun o => (V o).2 α) ^ 2 + 6 / sc.T) :=
          Finset.sum_le_sum fun α _ => distBound_255 hθ (hζ α) (hζ' α) (hBoundedDegreeIdentity α) (hCardEqCardLeUniv α)
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← dA, ← dBImpl] at hsum
  have hT0Impl : 0 < sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hs0 : 0 ≤ 6 * (Fintype.card σ : ℝ) / sc.T := by positivity
  have hs := Real.sq_sqrt hs0
  have hsn := Real.sqrt_nonneg (6 * (Fintype.card σ : ℝ) / sc.T)
  have e : (Fintype.card σ : ℝ) * (6 / sc.T) = 6 * (Fintype.card σ : ℝ) / sc.T := by ring
  rw [e] at hsum
  nlinarith [dist_nonneg (x := boxSum Finset.univ fun α => θ • entropyFiltration w.A.toGaussianGeometry (fun o => ((V o).1 α, (V o).2 α)))
      (y := boxSum Finset.univ fun α => (ζ α).Y fun o => zMod_2 (V o).1 (V o).2 α),
    dist_nonneg (x := boxSum Finset.univ fun α => θ • entropyFiltration w.A.toGaussianGeometry (fun o => ((V o).1 α, (V o).2 α)))
      (y := boxSum Finset.univ fun α => (ζ' α).Y fun o => (V o).2 α)]

theorem distLeCard_24 {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}
    (hθ : θ ≤ 1) (hT : TendstoNhdsCondition sc) (ζ' : ∀ α, NeZeroFamZModCellData w sc (q' α) (a α)) (hζ' : ∀ α, NeZeroSubmoduleZModData (ζ' α))
    (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hLogLePow_11 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (a α))
    {V : MixedSampleSpace → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : IsUniformLocal V) :
    dist (θ • entropyFiltration w.A.toGaussianGeometry V) ((FamImpl.productSubmodules fun α => (ζ' α).toFamImpl).Y (fun o => (V o).2)) ≤
      √(6 * Fintype.card σ * (sc.T ^ (1 / 1000 : ℝ) + 1)) := by
  classical
  obtain ⟨hBoundedDegreeIdentity, overIndep_2⟩ := zModGt_107 hV
  obtain ⟨hCardEqCardLeUniv, -⟩ := zModGt_107 (updateGt hV)
  have hFV : entropyFiltration w.A.toGaussianGeometry V =
      boxSum Finset.univ fun α => entropyFiltration w.A.toGaussianGeometry (fun o => ((V o).1 α, (V o).2 α)) := by
    rw [ZeroFreeHalfPlane.spanIdentity_11 w.A overIndep_2 (fun α => (hBoundedDegreeIdentity α).1)]
    refine leAntisymmSetoidBoundEq (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · have h1 : (V ω).1 = (V ω').1 := funext fun α => (Prod.mk.inj (congrFun h α)).1
      have h2 : (V ω).2 = (V ω').2 := funext fun α => (Prod.mk.inj (congrFun h α)).2
      exact Prod.ext h1 h2
    · funext α
      simp only [h]
  have tendstoAtTop_26 : θ • entropyFiltration w.A.toGaussianGeometry V =
      boxSum Finset.univ fun α => θ • entropyFiltration w.A.toGaussianGeometry (fun o => ((V o).1 α, (V o).2 α)) := by
    rw [hFV, ZeroFreeHalfPlane.spanIdentity_3]
  have hx : ∀ α, IsFixedByStabilizer (fun o => ((V o).1 α, (V o).2 α))
      (θ • entropyFiltration w.A.toGaussianGeometry (fun o => ((V o).1 α, (V o).2 α))) ∧
      (θ • entropyFiltration w.A.toGaussianGeometry (fun o => ((V o).1 α, (V o).2 α))).firstMoment = 0 :=
    fun α => ⟨(FamImpl.filterLocal (w := w) θ).fix _ (hBoundedDegreeIdentity α), (FamImpl.filterLocal (w := w) θ).mean _ (hBoundedDegreeIdentity α)⟩
  have hB : ∀ α, IsFixedByStabilizer (fun o => ((V o).1 α, (V o).2 α)) ((ζ' α).Y fun o => (V o).2 α) ∧
      ((ζ' α).Y fun o => (V o).2 α).firstMoment = 0 := by
    intro α
    have hX' : IsUniformLocal fun o => (V o).2 α := (LevelLift.indepGt_5 (hBoundedDegreeIdentity α)).2.1
    refine ⟨IsFixedByStabilizer.mono ((ζ' α).fix _ hX') (fun ω ω' h => ?_), (ζ' α).mean _ hX'⟩
    simp only [Prod.mk.injEq] at h
    simp only [h.2]
  have dBImpl := ZeroFreeHalfPlane.distIdentity_25 w.A overIndep_2 _ _ hx hB
  have logHeightInProof_8 : (FamImpl.productSubmodules fun α => (ζ' α).toFamImpl).Y (fun o => (V o).2) =
      boxSum Finset.univ fun α => (ζ' α).Y fun o => (V o).2 α := rfl
  rw [logHeightInProof_8, tendstoAtTop_26, ← Real.sqrt_sq dist_nonneg, dBImpl]
  apply Real.sqrt_le_sqrt
  calc _ ≤ ∑ _α : σ, 6 * (sc.T ^ (1 / 1000 : ℝ) + 1) :=
        Finset.sum_le_sum fun α _ => distLePow_58 hθ hT (hζ' α) (hq α) (hQ α) (hLogLePow_11 α) (J α) (hBoundedDegreeIdentity α)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end ArtinLSeries.SqrtLeSqrtSqSqrtTheory

module

public import P.EntropyEstimates.ShiftedEntropyInequality.ScInvAnti
public import P.EntropyEstimates.ShiftedEntropyInequality.LogLePow
public import P.EntropyEstimates.ShiftedEntropyInequality.ConeLeMul
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.BiUnionIcoIocMapSuccExistsPropTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

private theorem iocExpEqArtinLSeries (g : TendstoFinsetSumCondition) (i₀ kl hMap : ℕ) :
    RLeIndicatorTheory.iocExp g i₀ kl hMap = ArtinLSeries.Filter.iocExp g i₀ kl hMap := by
  have hf : Monotone fun i : ℕ => g.β * Real.exp ((i : ℝ) * g.η) := fun a b hab =>
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) g.hValuePos_2.le)) g.hValuePos.le
  have h := hf.biUnion_Ico_Ioc_map_succ (i₀ - kl) (i₀ + hMap)
  unfold RLeIndicatorTheory.iocExp ArtinLSeries.Filter.iocExp
  rw [← h]
  ext x
  simp only [Set.mem_iUnion, Finset.mem_Ico, Set.mem_Ico, TendstoFinsetSumCondition.tendstoGtElimDistinct, Order.succ_eq_add_one, Nat.cast_add,
    Nat.cast_one, exists_prop]

private theorem famLeCard_2 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {F M : ℝ} (Y : ∀ α, FamImpl w (Γ α)) (c : σ → ℝ≥0) (hc : ∀ α, (c α : ℝ) ≤ M)
    (hY : ∀ α (Z : MixedSampleSpace → Γ α), IsUniformLocal Z → radius ((Y α).Y Z) ≤ F) (X : MixedSampleSpace → ∀ α, Γ α) (hX : IsUniformLocal X) :
    radius ((FamImpl.productSubmodules fun α => FamImpl.smul (c α) (Y α)).Y X) ≤ Fintype.card σ * (M * F) := by
  show radius (boxSum Finset.univ fun α => (c α) • (Y α).Y fun o => X o α) ≤ _
  refine (ArtinLSeries.FloorNonnegCardIccTheory_2.spanLeSum_2 _ _).trans ?_
  have hHyx_2 := ((iffCardSubmoduleIndep (E := fun α o => X o α)).mp hX).1
  calc ∑ α, radius (c α • (Y α).Y fun o => X o α) ≤ ∑ _α : σ, M * F := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [valuationIdentity_3]
        exact mul_le_mul (hc α) (hY α _ (hHyx_2 α)) (valueNonneg _) (le_trans (NNReal.coe_nonneg _) (hc α))
    _ = Fintype.card σ * (M * F) := by simp

private theorem finsuppBound (m i : ℕ) : (((m : ℝ≥0) - (i : ℝ≥0) : ℝ≥0) : ℝ) ≤ m := by
  have h : (m : ℝ≥0) - (i : ℝ≥0) ≤ m := tsub_le_self
  exact_mod_cast h

private theorem famCard {sc : UltrafilterTendstoAtTopRepData} {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    {a : ℕ → ℝ → ℝ≥0} (J : ∀ i, w.AtTopMeasureCondition sc (Q i) a) {F : ℝ}
    (hJImpl : ∀ i (Z : MixedSampleSpace → ZMod (Q i)), IsUniformLocal Z → radius ((J i).Y Z) ≤ F) (v : SpecAlgebraicClosureCarrier)
    (X : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q) (hX : IsUniformLocal X) :
    radius ((famInProof_7 (κ := κ) J v).Y X) ≤ (Fintype.card (matrixInProof_2 κ m) : ℝ) * (m * F) := by
  cases v with
  | some b =>
    exact famLeCard_2 (fun α : matrixInProof_2 κ m => (J α.2).toNeZeroSubmoduleZModDigitsData.toFamImpl) (fun α => (m : ℝ≥0) - (α.2 : ℕ))
      (fun α => finsuppBound m α.2) (fun α Z hZImpl => hJImpl α.2 Z hZImpl) (fun o => existsEquivPerm b (X o))
      (FamilyOperations.comapGt (cardOfBijectiveCardCongrGt (bijectiveInProof b)) X hX)
  | none =>
    exact famLeCard_2 (fun α : matrixInProof_2 κ m => (J (Fin.rev α.2)).toNeZeroSubmoduleZModDigitsData.toFamImpl)
      (fun α => (m : ℝ≥0) - (α.2 : ℕ)) (fun α => finsuppBound m α.2)
      (fun α Z hZImpl => hJImpl (Fin.rev α.2) Z hZImpl) (fun o => matrixZMod_12 (X o))
      (FamilyOperations.comapGt (cardOfBijectiveCardCongrGt bijectiveMatrixZMod) X hX)

private theorem powLeRangeIoi {sc : UltrafilterTendstoAtTopRepData} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc)
    (J : w.AtTopMeasureCondition sc q a) {X : MixedSampleSpace → ZMod q} (hX : IsUniformLocal X) :
    radius (J.Y X) ^ 2 ≤ rangeIoi sc.n a a + 100 := by
  have h := PairMemDomUpperData.AtTopMeasureCondition.rangeIoiLeMul w J hX
  obtain ⟨coefficientNormInProof, -, he⟩ := hT
  have hLtOfLtOfLeIdentity : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) coefficientNormInProof
  have hMulBound_26 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) coefficientNormInProof
  have he1 : sc.e ≤ sc.T⁻¹ := by
    refine he.trans ?_
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hMulBound_26 (by norm_num)
  have hEBound : sc.e * sc.T ≤ 1 := by
    calc sc.e * sc.T ≤ sc.T⁻¹ * sc.T := mul_le_mul_of_nonneg_right he1 hLtOfLtOfLeIdentity.le
      _ = 1 := inv_mul_cancel₀ hLtOfLtOfLeIdentity.ne'
  have h2 := (abs_le.mp h).2
  nlinarith

theorem famLeTrans {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc sc' : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {C c : ℕ} {ε Θ : ℝ} {r κ m N : ℕ} {ϖ : ℝ≥0}
    {i₀ kl hMap : ℕ} (hS : PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap) (hT' : ResidueFamilyEstimates.TendstoNhdsCondition sc') (hn : sc'.n = m)
    (hϖ : (40 : ℝ) ≤ ϖ) (R' : ℕ) {Q' : Fin (m + 1) → ℕ} [∀ i, NeZero (Q' i)]
    (K : ∀ i, w.AtTopMeasureCondition sc' (Q' i) (Cone.coneInProof_2 sc'.n ((iocExp g i₀ kl hMap).indicator fun _ => (1 : ℝ≥0))))
    (B : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q') (hB : IsUniformLocal B) :
    radius ((famInProof_10 (κ := κ) ϖ R' K).Y B) ≤ Θ ^ 6 := by
  have hΘ := hS.leTransLe
  have hFrameIdentity_4 : (0 : ℝ) ≤ Θ := by linarith
  have hNNRealIdentity_2 : 0 < ϖ := by exact_mod_cast (show (0 : ℝ) < ϖ by linarith)
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.hMLeR) hS.r_le
  have hκ : (κ : ℝ) ≤ Θ := hS.realInProof_6
  have transvectionInProof_6 : rangeIoi sc'.n (Cone.coneInProof_2 sc'.n ((iocExp g i₀ kl hMap).indicator fun _ => (1 : ℝ≥0)))
      (Cone.coneInProof_2 sc'.n ((iocExp g i₀ kl hMap).indicator fun _ => (1 : ℝ≥0))) ≤ Θ * Θ := by
    have h := ArtinLSeries.FloorNonnegCardIccTheory_2.coneLeMul (g := g) (m := sc'.n) (n := sc'.n) (i₀ := i₀) le_rfl hS.nBound_2
      hS.ε_pos hS.cardDepLe hS.hLogIdentity hS.finCasesEq
    rw [iocExpEqArtinLSeries] at h
    refine h.trans ?_
    rw [hn]
    exact mul_le_mul hm hS.hLe_36 (inv_nonneg.mpr hS.ε_pos.le) hFrameIdentity_4
  have hK : ∀ i (Z : MixedSampleSpace → ZMod (Q' i)), IsUniformLocal Z → radius ((K i).Y Z) ≤ 2 * Θ := by
    intro i Z hZImpl
    have h := powLeRangeIoi hT' (K i) hZImpl
    have h0 := valueNonneg ((K i).Y Z)
    nlinarith
  have hcard : (Fintype.card (matrixInProof_2 κ m) : ℝ) ≤ 2 * Θ ^ 2 := by
    simp only [matrixInProof_2, Fintype.card_prod, Fintype.card_fin]
    push_cast
    nlinarith
  have hH : ∀ v (X : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q'), IsUniformLocal X → radius ((famInProof_7 (κ := κ) K v).Y X) ≤ 4 * Θ ^ 4 := by
    intro v X hX
    refine (famCard K hK v X hX).trans ?_
    have h1 : (m : ℝ) * (2 * Θ) ≤ Θ * (2 * Θ) := mul_le_mul_of_nonneg_right hm (by linarith)
    calc (Fintype.card (matrixInProof_2 κ m) : ℝ) * (m * (2 * Θ)) ≤ (2 * Θ ^ 2) * (Θ * (2 * Θ)) :=
          mul_le_mul hcard h1 (by positivity) (by positivity)
      _ = 4 * Θ ^ 4 := by ring
  have hC := ArtinLSeries.FloorNonnegCardIccTheory_2.addBound_278 hNNRealIdentity_2 R' (fun v => famInProof_7 (κ := κ) K v) hH B hB
  have hCutEqMin : radius ((famInProof_10 (κ := κ) ϖ R' K).Y B) ≤ radius ((famInProof_3 ϖ R' fun v => famInProof_7 (κ := κ) K v).Y B) :=
    ArtinLSeries.FloorNonnegCardIccTheory_2.distBoundImpMonoLe_2 _ hB.1 ((famInProof_3 ϖ R' fun v => famInProof_7 (κ := κ) K v).fix B hB)
  have zModCastHom_3 : (2 : ℝ) / ϖ + 22 / ϖ ≤ 1 := by
    rw [show (2 : ℝ) / ϖ + 22 / ϖ = 24 / ϖ by ring, div_le_one (by linarith)]
    linarith
  have hPowEqPowPos_2 : 1 ≤ Θ ^ 4 := one_le_pow₀ (by linarith)
  have h6Impl : Θ ^ 6 = Θ ^ 2 * Θ ^ 4 := by ring
  have hTBound_3 : 10000 ≤ Θ ^ 2 := by nlinarith
  have h7 : 10000 * Θ ^ 4 ≤ Θ ^ 2 * Θ ^ 4 := mul_le_mul_of_nonneg_right hTBound_3 (by linarith)
  linarith

end ArtinLSeries.Filter.BiUnionIcoIocMapSuccExistsPropTheory

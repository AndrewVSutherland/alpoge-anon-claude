module

public import P.EntropyEstimates.ShiftedEntropyInequality.IcoIndicator
public import P.EntropyEstimates.ShiftedEntropyInequality.CardLeIcc
public import P.ResidueBoxFamilies.FamilyClosenessBounds.PowBound2
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.RLeIndicatorTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.FloorNonnegCardIccTheory_2


section Bounds

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

private lemma submoduleLeB_2 {Γ : Type} [Fintype Γ] (y : FamImpl w Γ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ X : MixedSampleSpace → Γ, IsUniformLocal X → radius (y.Y X) ≤ B) : FamilyOperations.submoduleInProof_46 y ≤ B := by
  by_cases hX : ∃ X : MixedSampleSpace → Γ, IsUniformLocal X
  · obtain ⟨X, hXLeExp⟩ := hX
    rw [FamilyOperations.submoduleIdentity_5 y X hXLeExp]
    exact h X hXLeExp
  · simp [FamilyOperations.submoduleInProof_46, hX, hB]

private lemma powBoundInProof_1561 {sc : UltrafilterTendstoAtTopRepData} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc)
    (J : w.AtTopMeasureCondition sc q a) {X : MixedSampleSpace → ZMod q} (hX : IsUniformLocal X) : radius (J.Y X) ≤ 2 * sc.T ^ (1 / 2000 : ℝ) := by
  have h := ResidueFamilyEstimates.LeOneAddRightTheory.powBoundInProof_245 hT J hX
  have hT0Impl : 0 ≤ sc.T := le_trans (by positivity) hT.1
  have hs : (sc.T ^ (1 / 2000 : ℝ)) ^ 2 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0Impl]
    norm_num
  have h0 : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg hT0Impl _
  nlinarith [valueNonneg (J.Y X)]

private lemma famLeCard_2 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {B M : ℝ} (F : ∀ α, FamImpl w (Γ α)) (c : σ → ℝ≥0) (hc : ∀ α, (c α : ℝ) ≤ M)
    (hF : ∀ α (Z : MixedSampleSpace → Γ α), IsUniformLocal Z → radius ((F α).Y Z) ≤ B) (X : MixedSampleSpace → ∀ α, Γ α) (hX : IsUniformLocal X) :
    radius ((FamImpl.productSubmodules fun α => FamImpl.smul (c α) (F α)).Y X) ≤ Fintype.card σ * (M * B) := by
  show radius (boxSum Finset.univ fun α => (c α) • (F α).Y fun o => X o α) ≤ _
  refine (spanLeSum _ _).trans ?_
  have hHyx_2 := ((iffCardSubmoduleIndep (E := fun α o => X o α)).mp hX).1
  calc ∑ α, radius (c α • (F α).Y fun o => X o α) ≤ ∑ _α : σ, M * B := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [valuationIdentity_3]
        exact mul_le_mul (hc α) (hF α _ (hHyx_2 α)) (valueNonneg _) (le_trans (NNReal.coe_nonneg _) (hc α))
    _ = Fintype.card σ * (M * B) := by simp

private lemma finsuppBound (m i : ℕ) : (((m : ℝ≥0) - (i : ℝ≥0) : ℝ≥0) : ℝ) ≤ m := by
  have h : (m : ℝ≥0) - (i : ℝ≥0) ≤ m := tsub_le_self
  exact_mod_cast h

private lemma famCard {sc : UltrafilterTendstoAtTopRepData} {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    {a : ℕ → ℝ → ℝ≥0} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) (J : ∀ i, w.AtTopMeasureCondition sc (Q i) a) (v : SpecAlgebraicClosureCarrier)
    (X : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q) (hX : IsUniformLocal X) :
    radius ((famInProof_7 (κ := κ) J v).Y X) ≤ (Fintype.card (matrixInProof_2 κ m) : ℝ) * (m * (2 * sc.T ^ (1 / 2000 : ℝ))) := by
  cases v with
  | some b =>
    exact famLeCard_2 (fun α : matrixInProof_2 κ m => (J α.2).toNeZeroSubmoduleZModDigitsData.toFamImpl) (fun α => (m : ℝ≥0) - (α.2 : ℕ))
      (fun α => finsuppBound m α.2) (fun α Z hZImpl => powBoundInProof_1561 hT (J α.2) hZImpl) (fun o => existsEquivPerm b (X o))
      (FamilyOperations.comapGt (cardOfBijectiveCardCongrGt (bijectiveInProof b)) X hX)
  | none =>
    exact famLeCard_2 (fun α : matrixInProof_2 κ m => (J (Fin.rev α.2)).toNeZeroSubmoduleZModDigitsData.toFamImpl)
      (fun α => (m : ℝ≥0) - (α.2 : ℕ)) (fun α => finsuppBound m α.2)
      (fun α Z hZImpl => powBoundInProof_1561 hT (J (Fin.rev α.2)) hZImpl) (fun o => matrixZMod_12 (X o))
      (FamilyOperations.comapGt (cardOfBijectiveCardCongrGt bijectiveMatrixZMod) X hX)

private lemma oneLeIffNeZeroPos {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {ε Θ : ℝ} {r κ m N : ℕ} [NeZero N] {ϖ : ℝ≥0}
    {i₀ kl hMap C c : ℕ} (hS : PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap) (realInProof_154 : (40 : ℝ) ≤ ϖ)
    (𝓔 : Finset (matrixInProof_2 κ m → ℤ)) (hinj : Function.Injective (matrixInProof_47 𝓔 N)) {qInProof : ℝ}
    (matrixInProof_955 : ∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) (differentiableOnEqExp : Real.log qInProof ≤ Θ ^ 2) (R : ℕ)
    (X : MixedSampleSpace → CoeffEvalCondition 𝓔 N) (hXLeExp : IsUniformLocal X) : radius ((mulNotMemNonunits (w := w) 𝓔 N ϖ R).Y X) ≤ Θ ^ 4 := by
  have hΘ := hS.leTransLe
  have hNNRealIdentity_2 : 0 < ϖ := by exact_mod_cast (show (0 : ℝ) < ϖ by linarith)
  have hOneStrictBound_3 : 1 ≤ κ := by
    rw [hS.hPowIdentity]
    exact Nat.one_le_iff_ne_zero.mpr (by
      have := hS.ε_pos
      exact (Nat.ceil_pos.mpr (by positivity)).ne')
  have hR0Impl : 0 ≤ qInProof :=
    le_trans (abs_nonneg _) (matrixInProof_955 (X (Classical.arbitrary MixedSampleSpace)) (⟨0, hOneStrictBound_3⟩, 0))
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.hMLeR) hS.r_le
  have hκ : (κ : ℝ) ≤ Θ := hS.realInProof_6
  have hLogIdentity_3 : Real.log (2 * qInProof + 1) ≤ 2 * Θ ^ 2 := by
    rcases le_or_gt qInProof 1 with h1 | h1
    · have : Real.log (2 * qInProof + 1) ≤ Real.log 3 := Real.log_le_log (by linarith) (by linarith)
      have h3 : Real.log 3 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
        linarith
      nlinarith
    · have h3 : Real.log (2 * qInProof + 1) ≤ Real.log 3 + Real.log qInProof := by
        rw [← Real.log_mul (by norm_num) (by linarith)]
        exact Real.log_le_log (by linarith) (by linarith)
      have h4 : Real.log 3 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
        linarith
      nlinarith
  have hcardpos : (0 : ℝ) < Fintype.card (CoeffEvalCondition 𝓔 N) := by
    have : Nonempty (CoeffEvalCondition 𝓔 N) := ⟨X (Classical.arbitrary MixedSampleSpace)⟩
    exact_mod_cast Fintype.card_pos
  have hL : Real.log (Fintype.card (CoeffEvalCondition 𝓔 N)) ≤ 4 * Θ ^ 4 := by
    have hc := cardLeIcc 𝓔 hinj matrixInProof_955 hR0Impl
    have h1 : Real.log (Fintype.card (CoeffEvalCondition 𝓔 N)) ≤ (κ * (m + 1) : ℕ) * Real.log (2 * qInProof + 1) := by
      rw [← Real.log_pow]
      exact Real.log_le_log hcardpos hc
    have h2 : ((κ * (m + 1) : ℕ) : ℝ) ≤ 2 * Θ ^ 2 := by
      push_cast
      nlinarith
    have h3 : 0 ≤ Real.log (2 * qInProof + 1) := Real.log_nonneg (by linarith)
    calc Real.log (Fintype.card (CoeffEvalCondition 𝓔 N)) ≤ (κ * (m + 1) : ℕ) * Real.log (2 * qInProof + 1) := h1
      _ ≤ (2 * Θ ^ 2) * (2 * Θ ^ 2) := mul_le_mul h2 hLogIdentity_3 h3 (by positivity)
      _ = 4 * Θ ^ 4 := by ring
  have hsq : √(Real.log (Fintype.card (CoeffEvalCondition 𝓔 N))) ≤ 2 * Θ ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hF : ∀ v (Y : MixedSampleSpace → CoeffEvalCondition 𝓔 N), IsUniformLocal Y → radius ((famInProof (w := w) m v (matrixInProof_47 𝓔 N)).Y Y) ≤ 2 * Θ ^ 3 := by
    intro v Y hY
    refine (logCard_9 v (matrixInProof_47 𝓔 N) Y hY).trans ?_
    calc (m : ℝ) * √(Real.log (Fintype.card (CoeffEvalCondition 𝓔 N))) ≤ Θ * (2 * Θ ^ 2) :=
          mul_le_mul hm hsq (Real.sqrt_nonneg _) (by linarith)
      _ = 2 * Θ ^ 3 := by ring
  have hH := addBound_202 hNNRealIdentity_2 R (fun v => famInProof (w := w) m v (matrixInProof_47 𝓔 N)) hF X hXLeExp
  have hCutEqMin : radius ((mulNotMemNonunits (w := w) 𝓔 N ϖ R).Y X) ≤ radius ((MvPolynomialIsHomogeneousCondition (w := w) 𝓔 N ϖ R).Y X) :=
    distBoundImpMonoLe _ hXLeExp.1 ((MvPolynomialIsHomogeneousCondition (w := w) 𝓔 N ϖ R).fix X hXLeExp)
  have hb : radius ((mulNotMemNonunits (w := w) 𝓔 N ϖ R).Y X) ≤ Θ ^ 4 := by
    have zModCastHom_3 : (2 : ℝ) / ϖ + 22 / ϖ ≤ 1 := by
      rw [show (2 : ℝ) / ϖ + 22 / ϖ = 24 / ϖ by ring, div_le_one (by linarith)]
      linarith
    have : radius ((MvPolynomialIsHomogeneousCondition (w := w) 𝓔 N ϖ R).Y X) ≤ 3 * ((4 * (2 * Θ ^ 3) + 2 / ϖ) + 22 / ϖ) := hH
    have hPowEqLeTrans : 1 ≤ Θ ^ 3 := one_le_pow₀ (by linarith)
    have h4 : Θ ^ 4 = Θ * Θ ^ 3 := by ring
    have h5 : 100 * Θ ^ 3 ≤ Θ * Θ ^ 3 := mul_le_mul_of_nonneg_right hΘ (by linarith)
    linarith
  exact hb

private lemma addLeOne_5 {sc : UltrafilterTendstoAtTopRepData} {Θ a b : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ sc.T) (hΘ : 100 ≤ Θ)
    (hpowImpl : Θ ^ 2916 ≤ sc.T) (ha : a ≤ 48 * Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ) + 2) (hb : b ≤ Θ ^ 4) :
    ResidueFamilyEstimates.oneInProof sc 5 * (1 + a + b) ≤ 1 := by
  have hLtOfLtOfLeIdentity : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have coefficientNormInProof : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hFrameIdentity_4 : 0 ≤ Θ := by linarith
  have hPowBound_3 : Θ ≤ sc.T ^ (1 / 2916 : ℝ) := by
    have h1 : (Θ ^ 2916 : ℝ) ^ (1 / 2916 : ℝ) ≤ sc.T ^ (1 / 2916 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hpowImpl (by norm_num)
    have h2 : (Θ ^ 2916 : ℝ) ^ (1 / 2916 : ℝ) = Θ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hFrameIdentity_4]
      norm_num
    linarith
  have hAevalEqPow : ∀ k : ℕ, Θ ^ k ≤ sc.T ^ ((k : ℝ) / 2916) := by
    intro k
    have h1 : Θ ^ k ≤ (sc.T ^ (1 / 2916 : ℝ)) ^ k := pow_le_pow_left₀ hFrameIdentity_4 hPowBound_3 k
    have h2 : (sc.T ^ (1 / 2916 : ℝ)) ^ k = sc.T ^ ((k : ℝ) / 2916) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLtOfLtOfLeIdentity.le]
      congr 1
      ring
    linarith
  set x := sc.T ^ (1 / 486 : ℝ) with hx
  have h3 : Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ) ≤ x := by
    have h1 := hAevalEqPow 3
    have h2 : sc.T ^ (((3 : ℕ) : ℝ) / 2916) * sc.T ^ (1 / 2000 : ℝ) ≤ x := by
      rw [← Real.rpow_add hLtOfLtOfLeIdentity]
      exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    exact le_trans (mul_le_mul_of_nonneg_right h1 (by positivity)) h2
  have h4 : Θ ^ 4 ≤ x :=
    le_trans (hAevalEqPow 4) (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num))
  have hMulLeMulOfNonnegRightIdentity_5 : (52 : ℝ) ≤ x := by
    have h1 : ((10 : ℝ) ^ 5000) ^ (1 / 486 : ℝ) ≤ x := Real.rpow_le_rpow (by positivity) hT (by norm_num)
    have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 486 : ℝ) = (10 : ℝ) ^ (((5000 : ℕ) : ℝ) * (1 / 486 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have h3 : (10 : ℝ) ^ ((2 : ℕ) : ℝ) ≤ (10 : ℝ) ^ (((5000 : ℕ) : ℝ) * (1 / 486 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_natCast] at h3
    linarith
  have hxx : x * x = sc.T ^ ((1 / 3 : ℝ) ^ 5) := by
    rw [hx, ← Real.rpow_add hLtOfLtOfLeIdentity]
    norm_num
  have hErrBound : ResidueFamilyEstimates.oneInProof sc 5 = (x * x)⁻¹ := by
    rw [hxx]
    unfold ResidueFamilyEstimates.oneInProof
    rw [Real.rpow_neg hLtOfLtOfLeIdentity.le]
  have hx0 : 0 < x := by linarith
  have hsum : 1 + a + b ≤ x * x := by nlinarith
  rw [hErrBound, inv_mul_le_iff₀ (by positivity)]
  linarith

end Bounds

theorem logLePow_97 (hH : NeZeroMeasurableConditionCondition) : ∃ C c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl hMap : ℕ),
      PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap →
    ∀ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), Function.Injective (matrixInProof_47 𝓔 N) →
    ∀ qInProof : ℝ, (∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) → Real.log qInProof ≤ Θ ^ 2 →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], (∀ i, qInProof * (g.β * sc.T) ^ c ≤ Q' i) →
      (∀ i, sc.T ^ (1 / 2000 : ℝ) ≤ Real.log (Q' i)) → (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
      UnivFilterCondition_2 ((g.β * sc.T) ^ c) Q' →
    ∀ Jb : ∀ i, w.AtTopMeasureCondition sc (Q' i) (Cone.coneInProof_2 m ((iocExp g i₀ kl hMap).indicator 1)),
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ResidueFamilyEstimates.oneInProof sc 5 * (1 + FamilyOperations.submoduleInProof_46 (famInProof_10 (κ := κ) Jb ϖ R') + FamilyOperations.submoduleInProof_46 (mulNotMemNonunits (w := w) 𝓔 N ϖ R)) ≤ 1 := by
  refine ⟨0, 2916, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl hMap hS 𝓔 hinj qInProof matrixInProof_955 differentiableOnEqExp Q' _ _ _ _ _ Jb R _ _ R' _ _
  have hT := hE.subfieldIdentity_2
  have hΘ := hS.leTransLe
  have hβ : (100 : ℝ) ≤ g.β := by
    have hw := hE.logBound.2.2.2.1
    have := sc.tEqLeSelfPowLe
    have : sc.T ≤ sc.T ^ 2916 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have realInProof_154 : (40 : ℝ) ≤ ϖ := by
    rw [hS.hExpIdentity]
    have : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.hValuePos_2; positivity)
    nlinarith
  have hNNRealIdentity_2 : 0 < ϖ := by exact_mod_cast (show (0 : ℝ) < ϖ by linarith)
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.hMLeR) hS.r_le
  have hκ : (κ : ℝ) ≤ Θ := hS.realInProof_6
  have hs0 : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg (le_trans (by positivity) hT.1) _
  have hF : ∀ v (Y : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q'), IsUniformLocal Y →
      radius ((famInProof_7 (κ := κ) Jb v).Y Y) ≤ 4 * Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ) := by
    intro v Y hY
    refine (famCard hT Jb v Y hY).trans ?_
    have hK : (Fintype.card (matrixInProof_2 κ m) : ℝ) ≤ 2 * Θ ^ 2 := by
      simp only [matrixInProof_2, Fintype.card_prod, Fintype.card_fin]
      push_cast
      nlinarith
    have hM : (m : ℝ) * (2 * sc.T ^ (1 / 2000 : ℝ)) ≤ Θ * (2 * sc.T ^ (1 / 2000 : ℝ)) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    calc (Fintype.card (matrixInProof_2 κ m) : ℝ) * (m * (2 * sc.T ^ (1 / 2000 : ℝ)))
        ≤ 2 * Θ ^ 2 * (Θ * (2 * sc.T ^ (1 / 2000 : ℝ))) :=
          mul_le_mul hK hM (by positivity) (by positivity)
      _ = 4 * Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ) := by ring
  have hxi : FamilyOperations.submoduleInProof_46 (famInProof_10 (κ := κ) Jb ϖ R') ≤ 48 * Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ) + 2 := by
    refine submoduleLeB_2 _ (by positivity) fun X hX => ?_
    have h1 := addBound_202 hNNRealIdentity_2 R' (famInProof_7 (κ := κ) Jb) hF X hX
    have h2 : radius ((famInProof_10 (κ := κ) Jb ϖ R').Y X) ≤ radius ((famInProof_3 ϖ R' (famInProof_7 (κ := κ) Jb)).Y X) :=
      distBoundImpMonoLe _ hX.1 ((famInProof_3 ϖ R' (famInProof_7 (κ := κ) Jb)).fix X hX)
    have h3 : (72 : ℝ) / ϖ ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have h4 : 3 * ((4 * (4 * Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ)) + 2 / ϖ) + 22 / ϖ) =
        48 * Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ) + 72 / ϖ := by ring
    linarith
  have hum : FamilyOperations.submoduleInProof_46 (mulNotMemNonunits (w := w) 𝓔 N ϖ R) ≤ Θ ^ 4 :=
    submoduleLeB_2 _ (by positivity) fun X hX => oneLeIffNeZeroPos hS realInProof_154 𝓔 hinj matrixInProof_955 differentiableOnEqExp R X hX
  exact addLeOne_5 hT.1 hΘ hS.hPowBound_7 hxi hum

end ArtinLSeries.Filter.RLeIndicatorTheory

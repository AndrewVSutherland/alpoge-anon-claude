module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.EntropyEstimates.ScaleWindowEstimates.IdealInclusion
public import P.ResidueBoxProfiles.RationalPointProperty.DistEqCone
public import P.ResidueGeometry.SplittingSteps.FinitePlaceEqFinrank
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.ExactModel
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Isomorphic

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.GtIffLtRevTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

private theorem stepCondition_18 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {u : w.A.M.F} {R : ℝ} (hu : StepCondition u R) (t : ℝ≥0) :
    StepCondition (t • u) (t * R) := by
  rcases eq_or_ne t 0 with ht | ht
  · subst ht
    rw [RadialMetricAction.valueEqZero_3, NNReal.coe_zero, zero_mul]
    exact InjInjectivePadicValNatData.negNonposTransLt
  · have ht0Impl : (0 : ℝ) < t := lt_of_le_of_ne t.2 (by exact_mod_cast ht.symm)
    obtain ⟨h1, h2⟩ := hu
    refine ⟨?_, fun a ha => ?_⟩
    · rw [L2Filtration.stepBoundInProof ht, neg_div, mul_div_cancel_left₀ _ ht0Impl.ne']
      exact h1
    · rw [L2Filtration.stepBoundInProof ht]
      apply h2
      rw [gt_iff_lt, lt_div_iff₀ ht0Impl, mul_comm]
      exact ha

private theorem coeffConditionGtFam {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Γ] {Q : σ → ℕ} [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α))
    (wt : σ → ℝ≥0) (M : ℝ≥0) (hwt : ∀ α, wt α ≤ M) (c : ℝ≥0) (g : Γ → ∀ α, ZMod (Q α)) (hg : SubmoduleCondition_3 g) :
    FamilyOperations.CoeffCondition_3 (FamImpl.smul c (FamilyOperations.comapSubmodule g hg (FamImpl.productSubmodules fun α => FamImpl.smul (wt α) (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)))
      (c * (Fintype.card σ * M * sc.G)) (c * (Fintype.card σ * M * sc.e)) := by
  intro X hX
  have hG : 0 ≤ sc.G := by linarith [sc.tEqLeSelfPowLe, sc.maxBound]
  have hGDivisibility : IsUniformLocal fun o => g (X o) := FamilyOperations.comapGt hg X hX
  have hHyx_2 : ∀ α, IsUniformLocal fun o => g (X o) α := ZeroFreeHalfPlane.volumeIco (X := fun α o => g (X o) α) hGDivisibility
  choose u hu hd using fun α => (J α).toNeZeroSubmoduleZModDigitsData.approx _ (hHyx_2 α)
  refine ⟨c • boxSum Finset.univ (fun α => wt α • u α), ?_, ?_⟩
  · have prodMulDistribHprod : StepCondition (boxSum Finset.univ (fun α => wt α • u α)) (∑ α : σ, (wt α : ℝ) * sc.G) :=
      spanMembership_4 (r := fun x a => StepCondition x a) InjInjectivePadicValNatData.negNonposTransLt
        (fun x a y b hx hy => hx.box hy) (fun α _ => stepCondition_18 (hu α).range (wt α))
    have hsum : (∑ α : σ, (wt α : ℝ) * sc.G) ≤ Fintype.card σ * M * sc.G := by
      calc (∑ α : σ, (wt α : ℝ) * sc.G) ≤ ∑ _α : σ, (M : ℝ) * sc.G :=
            Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hwt α) hG
        _ = Fintype.card σ * M * sc.G := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have hR0Impl : 0 ≤ (∑ α : σ, (wt α : ℝ) * sc.G) :=
      Finset.sum_nonneg fun α _ => mul_nonneg (wt α).2 hG
    refine (stepCondition_18 prodMulDistribHprod c).mono ?_
    exact mul_le_mul_of_nonneg_left hsum c.2
  · change dist (c • boxSum Finset.univ (fun α => wt α • u α))
      (c • boxSum Finset.univ (fun α => wt α • (J α).Y fun o => g (X o) α)) ≤ _
    rw [RadialMetricAction.dist_smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ c.2
    calc dist (boxSum Finset.univ (fun α => wt α • u α)) (boxSum Finset.univ (fun α => wt α • (J α).Y fun o => g (X o) α))
        ≤ ∑ α : σ, dist (wt α • u α) (wt α • (J α).Y fun o => g (X o) α) := distBound_7 _ _ _
      _ = ∑ α : σ, (wt α : ℝ) * dist (u α) ((J α).Y fun o => g (X o) α) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [RadialMetricAction.dist_smul_eq_mul]
      _ ≤ ∑ _α : σ, (M : ℝ) * sc.e := Finset.sum_le_sum fun α _ =>
          mul_le_mul (by exact_mod_cast hwt α) (hd α) dist_nonneg M.2
      _ = Fintype.card σ * M * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring


theorem coeffConditionGe : ∃ c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (ϖ : ℝ≥0) (R : ℕ), sc.T ≤ ϖ → (ϖ : ℝ) * sc.G ^ 2 ≤ R →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)] (a : ℕ → ℝ → ℝ≥0) (J : ∀ i, w.AtTopMeasureCondition sc (Q i) a) (v : SpecAlgebraicClosureCarrier),
      FamilyOperations.CoeffCondition_3 (FamImpl.smul (padicIntDistinct v) (famInProof_7 (κ := κ) J v)) (R / ϖ) (ResidueFamilyEstimates.oneInProof sc 2) := by
  refine ⟨4, ?_⟩
  intro w sc g hE Θ hΘ hPowBound_3 κ m hm hMBound_6 hLe_51 ϖ R hByIdentity_8 hR Q _ a J v
  have hT : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have hIndepGt : sc.T ≤ sc.G := sc.maxBound
  have he : sc.e ≤ (sc.T ^ 4)⁻¹ := hE.logBound.1.1
  have he0 : 0 < sc.e := sc.valuePos
  set K : ℝ := 4 * ((κ * (m + 1) : ℕ) * (m : ℝ)) with hK
  have hOneLeMul_2 : K ≤ sc.T := by
    have hm1 : ((m + 1 : ℕ) : ℝ) ≤ 2 * Θ := by push_cast; linarith
    have hValueNonneg_22 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have h1 : K ≤ 4 * (Θ * (2 * Θ) * Θ) := by
      rw [hK]; push_cast
      have := mul_le_mul hLe_51 (by push_cast at hm1; exact hm1) (by positivity) (by linarith)
      have := mul_le_mul this hMBound_6 hm0 (by positivity)
      nlinarith
    have h2 : 4 * (Θ * (2 * Θ) * Θ) ≤ Θ ^ 4 := by
      have h3 : 0 ≤ Θ ^ 3 := by positivity
      calc 4 * (Θ * (2 * Θ) * Θ) = Θ ^ 3 * 8 := by ring
        _ ≤ Θ ^ 3 * Θ := mul_le_mul_of_nonneg_left (by linarith) h3
        _ = Θ ^ 4 := by ring
    linarith
  have algebraMapInProof_149 : (padicIntDistinct v : ℝ) ≤ 4 := by cases v <;> norm_num [padicIntDistinct]
  have hMemIcc : (0 : ℝ) ≤ padicIntDistinct v := (padicIntDistinct v).2
  have hwt : ∀ α : matrixInProof_2 κ m, (m : ℝ≥0) - (α.2 : ℕ) ≤ (m : ℝ≥0) := fun α => tsub_le_self
  have hcard : (Fintype.card (matrixInProof_2 κ m) : ℝ) = ((κ * (m + 1) : ℕ) : ℝ) := by
    simp [matrixInProof_2, Fintype.card_prod, Fintype.card_fin]
  have key : FamilyOperations.CoeffCondition_3 (FamImpl.smul (padicIntDistinct v) (famInProof_7 (κ := κ) J v))
      (padicIntDistinct v * (Fintype.card (matrixInProof_2 κ m) * (m : ℝ≥0) * sc.G)) (padicIntDistinct v * (Fintype.card (matrixInProof_2 κ m) * (m : ℝ≥0) * sc.e)) := by
    cases v with
    | none =>
      exact coeffConditionGtFam (Γ := AffineHeightSubfieldCondition (κ := κ) Q) (fun α : matrixInProof_2 κ m => J (Fin.rev α.2)) _ _ hwt _ matrixZMod_12
        (cardOfBijectiveCardCongrGt bijectiveMatrixZMod)
    | some b =>
      exact coeffConditionGtFam (Γ := AffineHeightSubfieldCondition (κ := κ) Q) (fun α : matrixInProof_2 κ m => J α.2) _ _ hwt _ (existsEquivPerm b)
        (cardOfBijectiveCardCongrGt (bijectiveInProof b))
  have hValueNeZero_16 : (0 : ℝ) < ϖ := by linarith
  have hG0Impl : 0 ≤ sc.G := by linarith
  have hR' : padicIntDistinct v * (Fintype.card (matrixInProof_2 κ m) * (m : ℝ≥0) * sc.G) ≤ (R : ℝ) / ϖ := by
    rw [hcard, le_div_iff₀ hValueNeZero_16]
    have h1 : (padicIntDistinct v : ℝ) * (((κ * (m + 1) : ℕ) : ℝ) * ((m : ℝ≥0) : ℝ) * sc.G) ≤ K * sc.G := by
      rw [hK]; push_cast
      have : (0:ℝ) ≤ (κ : ℝ) * (m + 1) * m * sc.G := by positivity
      nlinarith
    have h2 : K * sc.G ≤ sc.G * sc.G := mul_le_mul_of_nonneg_right (hOneLeMul_2.trans hIndepGt) hG0Impl
    have h3 : sc.G * sc.G * ϖ ≤ R := by nlinarith
    have h4 : 0 ≤ (padicIntDistinct v : ℝ) * (((κ * (m + 1) : ℕ) : ℝ) * ((m : ℝ≥0) : ℝ) * sc.G) := by positivity
    nlinarith
  have hEImpl : padicIntDistinct v * (Fintype.card (matrixInProof_2 κ m) * (m : ℝ≥0) * sc.e) ≤ ResidueFamilyEstimates.oneInProof sc 2 := by
    rw [hcard]
    have h1 : (padicIntDistinct v : ℝ) * (((κ * (m + 1) : ℕ) : ℝ) * ((m : ℝ≥0) : ℝ) * sc.e) ≤ K * sc.e := by
      rw [hK]; push_cast
      have : (0:ℝ) ≤ (κ : ℝ) * (m + 1) * m * sc.e := by positivity
      nlinarith
    have hT0Impl : 0 < sc.T := by linarith
    have h2 : K * sc.e ≤ sc.T * (sc.T ^ 4)⁻¹ :=
      mul_le_mul hOneLeMul_2 he he0.le hT0Impl.le
    have h3 : sc.T * (sc.T ^ 4)⁻¹ = sc.T ^ (-(3 : ℝ)) := by
      rw [Real.rpow_neg hT0Impl.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
    have h4 : sc.T ^ (-(3 : ℝ)) ≤ ResidueFamilyEstimates.oneInProof sc 2 := by
      unfold ResidueFamilyEstimates.oneInProof
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith
  intro X hX
  obtain ⟨u, hu, hd⟩ := key X hX
  exact ⟨u, hu.mono hR', hd.trans hEImpl⟩

end ArtinLSeries.Filter.GtIffLtRevTheory

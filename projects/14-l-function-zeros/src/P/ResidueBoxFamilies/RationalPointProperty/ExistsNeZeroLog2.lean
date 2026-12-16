module

public import P.ResidueBoxFamilies.RationalPointProperty.Matrix2
public import P.ResidueBoxFamilies.RationalPointProperty.RangeFilter
public import P.ResidueBoxFamilies.RationalPointProperty.LogIdentity
public import P.BoxTileEstimates.SaturatedSystems.AdjugateEqPerm
public import P.ResidueBoxProfiles.ShiftedFamilyCores.MulVec
public import P.ResidueBoxFamilies.RationalPointProperty.SomeRev
public import P.ResidueBoxProfiles.RampProfileBounds.MatrixGt
public import P.ResidueBoxProfiles.RampProfileBounds.FamGt
public import P.ResidueBoxFamilies.FamilyOperations.EquivArrowProdEquivProdArrow
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.ResidueBoxFamilies.BoxSideParameters.LeTransMaxBound
public import P.ResidueBoxFamilies.FamilyClosenessBounds.MulBound
public import P.GaloisPrimeEstimates.ScaleParameters.ExistsNeZeroMeasurableCondition
public import P.ResidueBoxFamilies.RationalPointProperty.PowBound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base.BoxNeZeroTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.Filter ArtinLSeries.CoefficientNets ArtinLSeries.RampProfiles

section Helpers

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

private theorem yInProof_2 {Γ : Type} [Fintype Γ] {y y' y'' : FamImpl w Γ} {e e' : ℝ} (h : CondSuccCondition y y' e)
    (h' : CondSuccCondition y' y'' e') : CondSuccCondition y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

private theorem sqrtInProof_11 {Γ : Type} [Fintype Γ] {y y' : FamImpl w Γ} {e e' : ℝ} (h : CondSuccCondition y y' e) (he : e ≤ e') :
    CondSuccCondition y y' e' := fun X hX => (h X hX).trans he

private theorem distCommTransLe {Γ : Type} [Fintype Γ] {y y' : FamImpl w Γ} {e : ℝ} (h : CondSuccCondition y y' e) : CondSuccCondition y' y e :=
  fun X hX => by rw [dist_comm]; exact h X hX

private theorem iIdentity_25 {g : TendstoFinsetSumCondition} {i i' : ℕ} {μ : ℝ} (h : μ ∈ g.tendstoGtElimDistinct i) (h' : μ ∈ g.tendstoGtElimDistinct i') : i = i' := by
  unfold TendstoFinsetSumCondition.tendstoGtElimDistinct at h h'
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1Impl, h2'⟩ := h'
  by_contra hNeInProof
  have key : ∀ a b : ℕ, a < b → g.β * Real.exp ((a + 1) * g.η) ≤ g.β * Real.exp (b * g.η) := by
    intro a b hab
    apply mul_le_mul_of_nonneg_left _ g.hValuePos.le
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ g.hValuePos_2.le
    exact_mod_cast Nat.succ_le_of_lt hab
  rcases Nat.lt_or_gt_of_ne hNeInProof with hlt | hlt
  · linarith [key i i' hlt]
  · linarith [key i' i hlt]

private theorem fullLeOne (g : TendstoFinsetSumCondition) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) : FullImpl.rangeIndicator_2 g f j μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.tendstoGtElimDistinct i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    unfold FullImpl.rangeIndicator_2
    rw [Finset.sum_eq_single i₀]
    · split_ifs <;> simp [hμ]
    · intro i _ hNeInProof
      have hn : μ ∉ g.tendstoGtElimDistinct i := fun h => hNeInProof (iIdentity_25 h hμ)
      split_ifs <;> simp [hn]
    · intro h
      exact absurd (Finset.mem_range.mpr hi₀) h
  · push Not at h
    unfold FullImpl.rangeIndicator_2
    rw [Finset.sum_eq_zero]
    · exact zero_le_one
    intro i hi
    have hn := h i (Finset.mem_range.mp hi)
    split_ifs <;> simp [hn]

private theorem measurableConditionFull_2 (g : TendstoFinsetSumCondition) {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i, f i ≤ n) :
    MeasurableCondition n (FullImpl.rangeIndicator_2 g f) := by
  refine ⟨fun j => ?_, ⟨1, fullLeOne g f⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold FullImpl.rangeIndicator_2
    refine Finset.measurable_sum _ fun i _ => ?_
    split_ifs
    · exact measurable_const.indicator (show MeasurableSet (g.tendstoGtElimDistinct i) from measurableSet_Ioc)
    · exact measurable_const
  · unfold FullImpl.rangeIndicator_2
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h1 h2 <;> first | exact le_rfl | positivity | (exfalso; omega)
  · funext μ
    unfold FullImpl.rangeIndicator_2
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ¬ j < f i := by have := hf i; omega
    simp [this]

private theorem mulIdentity_1406 {h : ℝ} (hh : 0 < h) : ((toNNRealInProof_12 h : ℝ≥0) : ℝ) = 2 / 5 * h := by
  unfold toNNRealInProof_12
  rw [Real.coe_toNNReal _ (by positivity)]

private theorem iLtIcc_2 {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (existsCongr : η ≤ 1 / 50) (i₀ hMap i : ℕ)
    (hi : i ∈ rangeFilter_19 η i₀ hMap) :
    i < (expMulPos h η hh hη existsCongr i₀ hMap).K ∧
      (expMulPos h η hh hη existsCongr i₀ hMap).tendstoGtElimDistinct i ⊆ Set.Icc (3 * ((toNNRealInProof_12 h : ℝ≥0) : ℝ)) (4 * ((toNNRealInProof_12 h : ℝ≥0) : ℝ)) := by
  simp only [rangeFilter_19, Finset.mem_filter, Finset.mem_range] at hi
  obtain ⟨hlt, hb⟩ := hi
  unfold RampProfiles.ExpCondition_6 at hb
  obtain ⟨hb1, hb2⟩ := hb
  push_cast at hb1 hb2
  refine ⟨hlt, ?_⟩
  intro μ hμ
  unfold TendstoFinsetSumCondition.tendstoGtElimDistinct at hμ
  obtain ⟨h1, h2⟩ := hμ
  have e1 : (expMulPos h η hh hη existsCongr i₀ hMap).β * Real.exp (i * (expMulPos h η hh hη existsCongr i₀ hMap).η) =
      h * Real.exp (((i : ℝ) - i₀) * η) := by
    show h * Real.exp (-(i₀ * η)) * Real.exp (i * η) = _
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  have e2 : (expMulPos h η hh hη existsCongr i₀ hMap).β * Real.exp ((i + 1) * (expMulPos h η hh hη existsCongr i₀ hMap).η) =
      h * Real.exp (((i : ℝ) - i₀ + 1) * η) := by
    show h * Real.exp (-(i₀ * η)) * Real.exp ((i + 1) * η) = _
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  rw [e1] at h1
  rw [e2] at h2
  rw [mulIdentity_1406 hh]
  have l1 := mul_le_mul_of_nonneg_left hb1 hh.le
  have l2Impl := mul_le_mul_of_nonneg_left hb2 hh.le
  constructor <;> linarith

private theorem fullEqZero (v : ArtinLSeries.ProjectiveLineCones.SpecAlgebraicClosureCarrier) : FullImpl.artinLSeriesFull 0 v = 0 := by
  cases v <;> simp [FullImpl.artinLSeriesFull]

private theorem existsArtinLSeriesBase {sc : UltrafilterTendstoAtTopRepData} {Q : ℕ} [NeZero Q] {a b : ℕ → ℝ → ℝ≥0} (hab : a = b)
    (J : w.AtTopMeasureCondition sc Q a) : ∃ J' : w.AtTopMeasureCondition sc Q b, J'.toNeZeroSubmoduleZModDigitsData.toFamImpl = J.toNeZeroSubmoduleZModDigitsData.toFamImpl := by
  subst hab
  exact ⟨J, rfl⟩

private theorem univCardGt {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {Γ' : Type} [Fintype Γ'] (θ : ℝ≥0) (f : Γ' → ∀ α, Γ α) (hf : SubmoduleCondition_3 f) (F : ∀ α, FamImpl w (Γ α)) :
    CondSuccCondition (univCard θ (comapSubmodule f hf (FamImpl.productSubmodules F))) (comapSubmodule f hf (FamImpl.productSubmodules fun α => univCard θ (F α))) 0 := by
  intro X hX
  have hU := comapGt hf X hX
  have key := univCardEqFam θ F (fun o => f (X o)) hU
  show dist ((univCard θ (FamImpl.productSubmodules F)).Y fun o => f (X o)) ((FamImpl.productSubmodules fun α => univCard θ (F α)).Y fun o => f (X o)) ≤ 0
  rw [key, dist_self]

private theorem comapSubmoduleGtFam {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q : Φ × Fin (r + 1) → ℕ}
    [∀ α, NeZero (q α)] (c : ℝ≥0) (F : ∀ α : Φ × Fin (r + 1), FamImpl w (ZMod (q α))) :
    CondSuccCondition (comapSubmodule (ShiftedCoefficientFamilies.boxInProof_5 q) (FamilyOperations.uniqueApplySymmApply (ShiftedCoefficientFamilies.boxInProof_5 q))
        (FamImpl.productSubmodules fun φ => FamImpl.smul c (FamImpl.productSubmodules fun β : Unit × Fin (r + 1) => F (φ, β.2))))
      (FamImpl.smul c (FamImpl.productSubmodules F)) 0 := by
  intro X hX
  have h0 := (CondSuccCondition.smul c (FullImpl.FoldrToListTheory.famGt_3 F)) X hX
  rw [mul_zero] at h0
  rw [dist_comm]
  refine le_of_eq_of_le ?_ h0
  congr 1
  exact (ResidueFamilyEstimates.MeasureIooLtTopOfForallSdiffEqZeroTheory.spanIdentity_3 _ _ c).symm

end Helpers

theorem existsNeZeroLog_14 (hH : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) (hT : ArtinLSeriesCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∀ A : ℝ, ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∃ c : ℕ,
    ∀ (B x : ℝ) (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η ε Θ : ℝ) (m κ kl hMap N R : ℕ) [NeZero N],
    ∀ hS : InjectiveMulVecCondition ce C c B x sc h η ε Θ m κ kl hMap N R,
    ∀ i₀ : ℕ, ⌈C * Real.log Θ / η⌉₊ ≤ i₀ → (i₀ : ℝ) * η ≤ C * Real.log Θ + 1 →
    ∀ (e q : ℕ) [NeZero q], 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
      e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) → (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q →
      Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ J₀ : Fin κ → w.AtTopMeasureCondition sc q (FullImpl.rangeIndicator_2 (expMulPos h η hS.hh hS.hη hS.existsCongr i₀ hMap)
      fun i => if i ∈ rangeFilter_19 η i₀ hMap then m else 0),
    ∀ J : ∀ α : matrixInProof_2 κ m, w.AtTopMeasureCondition sc (2 ^ e) ((matrixInProof_128 η m α.2).of_applyInProof h η),
      CondSuccCondition (univCard (5 * m : ℝ≥0) (famInProof_3 (toNNRealInProof_12 h) (κ * ⌈(toNNRealInProof_12 h : ℝ) * sc.G ^ 2⌉₊) fun v =>
          ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : matrixInProof_2 κ m => 2 ^ e) v 0 (ShiftedCoefficientFamilies.famZMod (Q := fun _ : matrixInProof_2 κ m => q) 0 fun α => J₀ α.1)))
        (FamImpl.smul (m : ℝ≥0) (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl))
        (Θ ^ (-A) * Real.sqrt (Fintype.card (matrixInProof_2 κ m))) := by
  obtain ⟨c₀, hminImpl⟩ := FullImpl.adjugateEqPerm hT hH
  refine ⟨c₀, fun ce hce A => ?_⟩
  obtain ⟨subringMvPolynomial_2, cf, hM⟩ := hminImpl ce hce (⌈A⌉₊ + 1)
  refine ⟨subringMvPolynomial_2, fun C hC => ?_⟩
  obtain ⟨c', torsionPoints⟩ := RampProfiles.logIdentity_48 c₀ (max C cf)
  refine ⟨max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))), ?_⟩
  intro B x w sc h η ε Θ m κ kl hMap N R _ hS i₀ hi₀ hi₀' e q _ he1 he2Impl hq hlq J₀ J
  have hMaxEqLeMaxLeft : c' ≤ max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))) := le_max_left _ _
  have hMaxIdentity_66 : cf ≤ max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hc3 : 3000 ≤ max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))) :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hCNotMemAdjoin : 729 * (⌈A⌉₊ + 2) ≤ max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))) :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hG1Impl : (1 : ℝ) ≤ sc.G := coefficientNormInProof.trans sc.maxBound
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hS.leTransLe
  have hFrameIdentity_4 : 0 < Θ := by linarith
  have hLogBound_55 : 0 ≤ Real.log Θ := Real.log_nonneg hOneStrictBound_2
  have hPowLeT : ∀ k : ℕ, k ≤ max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))) → Θ ^ k ≤ sc.T :=
    fun k hk => (pow_le_pow_right₀ hOneStrictBound_2 hk).trans hS.hPowBound_11
  have hx : 1 ≤ x := by
    have h1 : 1 < ⌈x⌉₊ := lt_of_lt_of_le (by have := hS.hLe_33; omega) hS.isDedekindDomainNeIsIntegral.addBound_6
    have := Nat.lt_ceil.mp h1
    push_cast at this
    linarith
  obtain ⟨hk1Impl, hmkImpl, hnm, hq', hLe_57, realInProof_86, hPowBound_127, hCf⟩ := HceilPowRpowInvNatCastTheory.powBoundInProof_635 hS hc3 e he1
  haveI : Nonempty (Fin κ) := ⟨⟨0, hk1Impl⟩⟩
  have hMaxEqBy_34 : (i₀ : ℝ) * η ≤ ((max C cf : ℕ) : ℝ) * Real.log Θ + 1 := by
    have : (C : ℝ) * Real.log Θ ≤ ((max C cf : ℕ) : ℝ) * Real.log Θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left C cf) hLogBound_55
    linarith
  obtain ⟨invLeInv, hStepIdentity_2, hExpLeMul_5⟩ := torsionPoints ce B x sc h η Θ hS.hh hS.hη hS.existsCongr i₀ hMap
    (CutOutInWeightImpl.PostCarrier.leTransMaxBound hx hMaxEqLeMaxLeft hS.isDedekindDomainNeIsIntegral) hce hS.subfieldIdentity_2 hS.leTransLe (hPowLeT c' hMaxEqLeMaxLeft) hS.hLe_37 hMaxEqBy_34 hS.hLogIdentity
  have hAddBound_15 : 1 ≤ (expMulPos h η hS.hh hS.hη hS.existsCongr i₀ hMap).β := (one_le_pow₀ coefficientNormInProof).trans hStepIdentity_2.2.2.1
  have hBaseIdentity_4 : 1 ≤ (expMulPos h η hS.hh hS.hη hS.existsCongr i₀ hMap).β * sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  have hWfImpl : SubringOrderExponentTestData cf sc (expMulPos h η hS.hh hS.hη hS.existsCongr i₀ hMap) sc.T := ZeroFreeHalfPlane.SubringOrderExponentTestData.oneLePowOneLeMulOfOneLeOfOneLe hStepIdentity_2 coefficientNormInProof (le_max_right _ _)
  have hPowEqPowLePowRight_180 : ((expMulPos h η hS.hh hS.hη hS.existsCongr i₀ hMap).β * sc.T) ^ cf ≤ sc.G := (pow_le_pow_right₀ hBaseIdentity_4 (le_max_right C cf)).trans hExpLeMul_5
  have hPowEqPowLePowRight : sc.G ^ cf ≤ sc.ω.Λ := (pow_le_pow_right₀ hG1Impl hMaxIdentity_66).trans hS.isDedekindDomainNeIsIntegral.hPowBound_15
  have filterInProof_54 : 0 < (expMulPos h η hS.hh hS.hη hS.existsCongr i₀ hMap).β := (expMulPos h η hS.hh hS.hη hS.existsCongr i₀ hMap).hValuePos
  have formHeightInProof_10 : (expMulPos h η hS.hh hS.hη hS.existsCongr i₀ hMap).β ≤ h := by
    show h * Real.exp (-((i₀ : ℝ) * η)) ≤ h
    have : Real.exp (-((i₀ : ℝ) * η)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) hS.hη.le))
    exact (mul_le_mul_of_nonneg_left this hS.hh.le).trans (mul_one h).le
  have hLogIdentity_32 : Real.log ((expMulPos h η hS.hh hS.hη hS.existsCongr i₀ hMap).β * sc.T) ≤ Θ :=
    (Real.log_le_log (mul_pos filterInProof_54 (by linarith)) (mul_le_mul_of_nonneg_right formHeightInProof_10 (by linarith))).trans hS.hLogBound_11
  have hExistsCongrEqBy_2 : (expMulPos h η hS.hh hS.hη hS.existsCongr i₀ hMap).η ≤ 1 / 10 := by
    show η ≤ 1 / 10
    linarith [hS.existsCongr]
  have hLogEqBy_236 : ⌈(subringMvPolynomial_2 : ℝ) * Real.log Θ / (expMulPos h η hS.hh hS.hη hS.existsCongr i₀ hMap).η⌉₊ ≤ i₀ := by
    refine le_trans (Nat.ceil_mono ?_) hi₀
    show (subringMvPolynomial_2 : ℝ) * Real.log Θ / η ≤ C * Real.log Θ / η
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hC) hLogBound_55) hS.hη.le
  have hK : i₀ + ⌈Real.log 2 / (expMulPos h η hS.hh hS.hη hS.existsCongr i₀ hMap).η⌉₊ ≤ (expMulPos h η hS.hh hS.hη hS.existsCongr i₀ hMap).K := by
    show i₀ + ⌈Real.log 2 / η⌉₊ ≤ i₀ + hMap
    rw [hS.hLogIdentity]
  have hExpIdentity_88 : ((toNNRealInProof_12 h : ℝ≥0) : ℝ) = 2 / 5 * ((expMulPos h η hS.hh hS.hη hS.existsCongr i₀ hMap).β * Real.exp (i₀ * (expMulPos h η hS.hh hS.hη hS.existsCongr i₀ hMap).η)) := by
    show _ = 2 / 5 * (h * Real.exp (-((i₀ : ℝ) * η)) * Real.exp (i₀ * η))
    rw [mulIdentity_1406 hS.hh, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hPowBound_121 : ((⌈(toNNRealInProof_12 h : ℝ) * sc.G ^ 2⌉₊ : ℕ) : ℝ) ≤ sc.G ^ 4 :=
    le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hk1Impl)) hPowBound_127
  have hLogIdentity_3 : Real.log q + Real.log ((2 ^ e : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    linarith
  have hq2Impl : ((2 ^ e : ℕ) : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q := by
    push_cast
    exact hq
  have hExistsCongrEqBy : (subringMvPolynomial_2 : ℝ) ^ m * sc.Y ^ sc.n * ((expMulPos h η hS.hh hS.hη hS.existsCongr i₀ hMap).β * sc.T) ^ cf ≤ ((2 ^ e : ℕ) : ℝ) := by
    push_cast
    exact hCf subringMvPolynomial_2 cf (expMulPos h η hS.hh hS.hη hS.existsCongr i₀ hMap).β hC hMaxIdentity_66 filterInProof_54 formHeightInProof_10
  have hJt : ∀ α : matrixInProof_2 κ m, ∃ labOfApply : w.AtTopMeasureCondition sc (2 ^ e) (FullImpl.filterIndicator (expMulPos h η hS.hh hS.hη hS.existsCongr i₀ hMap) (rangeFilter_19 η i₀ hMap) m α.2),
      labOfApply.toNeZeroSubmoduleZModDigitsData.toFamImpl = (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl := fun α =>
    existsArtinLSeriesBase (ofApplyEqFull hS.hh hS.hη hS.existsCongr hS.m_pos i₀ hMap hS.hLogIdentity α.2) (J α)
  choose J' hJ' using hJt
  have hform : ∀ φ : Fin κ, CondSuccCondition (univCard (5 * m : ℝ≥0)
      (FullImpl.famZMod_6 m 0 (J₀ φ) (2 ^ e) (toNNRealInProof_12 h) ⌈(toNNRealInProof_12 h : ℝ) * sc.G ^ 2⌉₊))
      (FamImpl.smul (m : ℝ≥0) (FamImpl.productSubmodules fun β : Unit × Fin (m + 1) => (J (φ, β.2)).toNeZeroSubmoduleZModDigitsData.toFamImpl))
      (Θ ^ (-((⌈A⌉₊ + 1 : ℕ) : ℝ))) := by
    intro φ
    have key := hM w sc (expMulPos h η hS.hh hS.hη hS.existsCongr i₀ hMap) invLeInv hWfImpl hPowEqPowLePowRight_180 hS.subfieldIdentity_2 hPowEqPowLePowRight hS.isDedekindDomainNeIsIntegral.fderivEqElim Θ m hS.m_pos hS.natAbsLeSubgroup hS.realInProof_9 hS.leTransLe
      (hPowLeT cf hMaxIdentity_66) hS.hLogBound_18 hLogIdentity_32 hExistsCongrEqBy_2 (toNNRealInProof_12 h) i₀ hLogEqBy_236 hK hExpIdentity_88 (rangeFilter_19 η i₀ hMap) m le_rfl hS.natAbsLeSubgroup
      (fun i hi => iLtIcc_2 hS.hh hS.hη hS.existsCongr i₀ hMap i hi) ⌈(toNNRealInProof_12 h : ℝ) * sc.G ^ 2⌉₊ (Nat.le_ceil _) hPowBound_121
      q (2 ^ e) ⟨e, rfl⟩ hq2Impl hLogIdentity_3 hExistsCongrEqBy (J₀ φ) (fun l => J' (φ, l))
    simpa only [hJ'] using key
  have hInjBound := (FullImpl.matrixGt_22 (w := w) (Φ := Fin κ) (m := m) (k := 0) (q := q) (q' := 2 ^ e)
    (a := fun _ => FullImpl.rangeIndicator_2 (expMulPos h η hS.hh hS.hη hS.existsCongr i₀ hMap) fun i => if i ∈ rangeFilter_19 η i₀ hMap then m else 0) hS.subfieldIdentity_2
    (fun _ => measurableConditionFull_2 (expMulPos h η hS.hh hS.hη hS.existsCongr i₀ hMap) fun i => by split_ifs <;> [exact hS.natAbsLeSubgroup; exact Nat.zero_le _])
    (fun _ => fullLeOne (expMulPos h η hS.hh hS.hη hS.existsCongr i₀ hMap) _) J₀ (by push_cast; linarith)
    (by simpa [Fintype.card_prod, Fintype.card_fin] using hnm) (by push_cast; linarith [hq]) hLogIdentity_3
    (by push_cast; exact hq') (ϖ := toNNRealInProof_12 h) hLe_57 realInProof_86 (R' := ⌈(toNNRealInProof_12 h : ℝ) * sc.G ^ 2⌉₊)
    (R₁ := κ * ⌈(toNNRealInProof_12 h : ℝ) * sc.G ^ 2⌉₊) (Nat.le_ceil _) (by simp)).1
  simp only [fullEqZero] at hInjBound
  have h2 := CondSuccCondition.univCard (5 * m : ℝ≥0) hInjBound
  have h3 := univCardGt (5 * m : ℝ≥0) (ShiftedCoefficientFamilies.boxInProof_5 fun _ : Fin κ × Fin (m + 1) => 2 ^ e)
    (FamilyOperations.uniqueApplySymmApply (ShiftedCoefficientFamilies.boxInProof_5 fun _ : Fin κ × Fin (m + 1) => 2 ^ e))
    (fun φ => FullImpl.famZMod_6 m 0 (J₀ φ) (2 ^ e) (toNNRealInProof_12 h) ⌈(toNNRealInProof_12 h : ℝ) * sc.G ^ 2⌉₊)
  have h4 := CondSuccCondition.comapSubmodule (FamilyOperations.uniqueApplySymmApply (ShiftedCoefficientFamilies.boxInProof_5 fun _ : Fin κ × Fin (m + 1) => 2 ^ e)) (CondSuccCondition.productSubmodules hform)
  have h5 := comapSubmoduleGtFam (q := fun _ : Fin κ × Fin (m + 1) => 2 ^ e) (m : ℝ≥0)
    (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)
  refine sqrtInProof_11 (yInProof_2 (yInProof_2 (yInProof_2 h2 h3) h4) h5) ?_
  show ResidueFamilyEstimates.oneInProof sc 6 + 0 + Real.sqrt (∑ _φ : Fin κ, (Θ ^ (-((⌈A⌉₊ + 1 : ℕ) : ℝ))) ^ 2) + 0 ≤ _
  have hy0 : 0 < Θ ^ (-A) := Real.rpow_pos_of_pos hFrameIdentity_4 _
  have hz : Θ ^ (-(A + 1)) = Θ ^ (-A) / Θ := by
    rw [neg_add, Real.rpow_add hFrameIdentity_4, Real.rpow_neg_one, div_eq_mul_inv]
  have hPowerSeriesBound : Θ ^ (-A) / Θ ≤ Θ ^ (-A) / 100 :=
    div_le_div_of_nonneg_left hy0.le (by norm_num) hS.leTransLe
  have hz0Impl : 0 ≤ Θ ^ (-A) / Θ := div_nonneg hy0.le hFrameIdentity_4.le
  have hx1 : Θ ^ (-((⌈A⌉₊ + 1 : ℕ) : ℝ)) ≤ Θ ^ (-A) / Θ := by
    rw [← hz]
    apply Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2
    push_cast
    linarith [Nat.le_ceil A]
  have hx0 : 0 ≤ Θ ^ (-((⌈A⌉₊ + 1 : ℕ) : ℝ)) := (Real.rpow_pos_of_pos hFrameIdentity_4 _).le
  have hErrBound : ResidueFamilyEstimates.oneInProof sc 6 ≤ Θ ^ (-A) / Θ := by
    rw [← hz]
    unfold ResidueFamilyEstimates.oneInProof
    have ha : (1 / 3 : ℝ) ^ 6 = 1 / 729 := by norm_num
    rw [ha]
    have hMaxEqBy_50 : (729 : ℝ) * (⌈A⌉₊ + 2) ≤ (max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))) : ℕ) := by
      exact_mod_cast hCNotMemAdjoin
    have hMaxEqPowPos : 0 < Θ ^ (max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2))))) := pow_pos hFrameIdentity_4 _
    calc sc.T ^ (-(1 / 729 : ℝ)) = (sc.T ^ (1 / 729 : ℝ))⁻¹ := Real.rpow_neg (by linarith) _
      _ ≤ ((Θ ^ (max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))))) ^ (1 / 729 : ℝ))⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos hMaxEqPowPos _) (Real.rpow_le_rpow hMaxEqPowPos.le hS.hPowBound_11 (by norm_num))
      _ = Θ ^ (-(((max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2))))) : ℕ) * (1 / 729 : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hFrameIdentity_4.le, Real.rpow_neg hFrameIdentity_4.le]
      _ ≤ Θ ^ (-(A + 1)) := by
          apply Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2
          have := Nat.le_ceil A
          linarith
  have hsum : ∑ _φ : Fin κ, (Θ ^ (-((⌈A⌉₊ + 1 : ℕ) : ℝ))) ^ 2 = κ * (Θ ^ (-((⌈A⌉₊ + 1 : ℕ) : ℝ))) ^ 2 := by
    simp
  have hcard : (Fintype.card (matrixInProof_2 κ m) : ℝ) = κ * (m + 1) := by
    simp [matrixInProof_2, Fintype.card_prod]
  have hs1 : 1 ≤ Real.sqrt κ := Real.one_le_sqrt.mpr (by exact_mod_cast hk1Impl)
  have hss : Real.sqrt κ ≤ Real.sqrt (Fintype.card (matrixInProof_2 κ m)) := by
    apply Real.sqrt_le_sqrt
    rw [hcard]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  rw [hsum, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hx0]
  have p1 := mul_le_mul_of_nonneg_left hx1 (Real.sqrt_nonneg (κ : ℝ))
  have p2 : Θ ^ (-A) / Θ ≤ Real.sqrt κ * (Θ ^ (-A) / Θ) := le_mul_of_one_le_left hz0Impl hs1
  have p3Impl := mul_le_mul_of_nonneg_left hPowerSeriesBound (Real.sqrt_nonneg (κ : ℝ))
  have primrecGtPair := mul_le_mul_of_nonneg_left hss hy0.le
  have primrecGt : 0 ≤ Real.sqrt κ * Θ ^ (-A) := mul_nonneg (Real.sqrt_nonneg _) hy0.le
  have mulVecAddMulVecSmul : Real.sqrt κ * (Θ ^ (-A) / 100) = Real.sqrt κ * Θ ^ (-A) / 100 := by ring
  linarith

end ArtinLSeries.Base.BoxNeZeroTheory

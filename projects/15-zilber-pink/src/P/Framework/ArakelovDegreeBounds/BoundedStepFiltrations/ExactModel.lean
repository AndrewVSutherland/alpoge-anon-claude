module

public import P.ResidueGeometry.ScaleRegimes.GoodLam
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.UnivFilterCondition
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.DoubleFactorialLePow

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction

section Exact
variable {L : Type*} [CompleteRankLattice L]

private theorem iffTopLeIffAnti {z : L2Filtration L} {R : ℝ} : StepCondition z R ↔ z.LowStepFtopData R :=
  ⟨fun h => ⟨fun _ ha => top_unique (h.1.symm.le.trans (z.anti ha)), h.2⟩,
    fun h => ⟨h.low _ le_rfl, h.high⟩⟩
theorem StepCondition.mono {z : L2Filtration L} {R R' : ℝ} (h : StepCondition z R) (hR : R ≤ R') : StepCondition z R' :=
  iffTopLeIffAnti.2 ((iffTopLeIffAnti.1 h).mono hR)
theorem StepCondition.sizeLePow {z : L2Filtration L} {R : ℝ} (h : StepCondition z R) (hL : totalRank L = 1) : 0 ≤ R := by
  by_contra hR
  have e := h.2 (-R) (by linarith)
  rw [h.1] at e
  exact one_ne_zero (hL.symm.trans (show totalRank L = 0 by rw [totalRank, e, CompleteRankLattice.val_bot]))
theorem StepCondition.filterLeB {z : L2Filtration L} {R : ℝ} (h : StepCondition z R) (hL : totalRank L = 1) :
    radius z ≤ R ∧ |z.firstMoment| ≤ R := by
  have hn := (iffTopLeIffAnti.1 h).filterLeB (h.sizeLePow hL) hL.le
  exact ⟨hn, (L2Filtration.sqEqSqValueNonnegLe hL z).trans hn⟩
theorem StepCondition.smul {z : L2Filtration L} {R : ℝ} (h : StepCondition z R) (c : ℝ≥0) : StepCondition (c • z) (c * R) :=
  iffTopLeIffAnti.2 ((iffTopLeIffAnti.1 h).smul c)
theorem StepCondition.natAbsInProof {z : L2Filtration L} {R : ℝ} (h : StepCondition z R) (c : ℝ) :
    StepCondition (z.shift c) (R + |c|) := by
  refine ⟨?_, fun a ha => ?_⟩ <;> rw [L2Filtration.natAbsEqStep]
  exacts [top_unique (h.1.symm.le.trans (z.anti (by linarith [neg_abs_le c]))),
    h.2 _ (by linarith [le_abs_self c])]
theorem StepCondition.box {y z : L2Filtration L} {R R' : ℝ} (h : StepCondition y R) (h' : StepCondition z R') :
    StepCondition (y ⊞₂ z) (R + R') := by
  refine ⟨top_unique ?_, fun a ha => bot_unique ?_⟩
  · simpa [h.1, h'.1, neg_add_rev, add_comm] using L2Filtration.stepBoundInProof_3 y z (-R) (-R')
  refine (L2Filtration.stepBoundInProof_5 (z := L2Filtration.const (R + R')) (fun b c => ?_) a).trans
    (L2Filtration.constEqBot_3 ha).le
  rcases lt_or_ge R b with hb | hb
  · simp [h.2 b hb]
  rcases lt_or_ge R' c with hc | hc
  · simp [h'.2 c hc]
  simp [L2Filtration.constEqTop_2 (by linarith : b + c ≤ R + R')]
theorem stepCondition_2 (a : ℝ≥0) (z : L2Filtration L) : StepCondition (z.truncate a) a :=
  iffTopLeIffAnti.2 (L2Filtration.lowIteEqLeft z a)
theorem StepCondition.lamIdentity_2 {z : L2Filtration L} {a : ℝ≥0} (h : StepCondition z a) : z.truncate a = z :=
  (iffTopLeIffAnti.1 h).lamIdentity_2
theorem distBound_2 (hL : totalRank L = 1) (y : L2Filtration L) {x : L2Filtration L} (hx : x.firstMoment = 0) :
    dist y.shiftByNegFirstMoment x ≤ dist y x ∧ |y.firstMoment| ≤ dist y x := by
  have hc : x.shiftByNegFirstMoment = x := by rw [L2Filtration.shiftByNegFirstMoment, hx, neg_zero, L2Filtration.natAbsEqX]
  have d := L2Filtration.distBound_2 hL y x
  have e := L2Filtration.distIdentity_12 hL y x
  rw [hc] at d e; rw [hx, sub_zero] at e
  exact ⟨d, abs_le_of_sq_le_sq (by linarith [sq_nonneg (dist y.shiftByNegFirstMoment x)]) dist_nonneg⟩
private theorem maxLePow_5 {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    max (|t| - a) 0 ^ 2 ≤ a ^ 2 / a ^ (2 * k) * t ^ (2 * k) := by
  rcases le_or_gt |t| a with h | h
  · rw [max_eq_right (by linarith), zero_pow two_ne_zero, pow_mul t]; positivity
  have h1 : 1 ≤ t ^ 2 / a ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [abs_nonneg t, sq_abs t]
  calc _ ≤ a ^ 2 * (t ^ 2 / a ^ 2) := by
        rw [max_eq_left (by linarith), mul_div_cancel₀ _ (by positivity)]
        nlinarith [abs_nonneg t, sq_abs t]
    _ ≤ a ^ 2 * (t ^ 2 / a ^ 2) ^ k := by gcongr; exact le_self_pow₀ h1 (by omega)
    _ = _ := by rw [div_pow, ← pow_mul, ← pow_mul]; ring
theorem IntegrableDoubleFactorialCondition.distIdentity_15 {L : Type} [CompleteRankLattice L] {x : L2Filtration L} (h : IntegrableDoubleFactorialCondition x) {σ : ℝ} (hσ : radius x ≤ σ)
    {a : ℝ≥0} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) :
    dist x (x.truncate a) ^ 2 ≤ a ^ 2 * (2 * k * σ ^ 2 / a ^ 2) ^ k := by
  obtain ⟨hint, hIntegrableOnGtRexp⟩ := h k
  rw [L2Filtration.distEqMax]
  calc _ ≤ ∫ t, (a : ℝ) ^ 2 / a ^ (2 * k) * t ^ (2 * k) ∂x.rankMeasure :=
        integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (hint.const_mul _)
          (.of_forall (maxLePow_5 ha hk))
    _ ≤ a ^ 2 / a ^ (2 * k) * (((2 * k) ^ k : ℕ) * σ ^ (2 * k)) := by
        rw [integral_const_mul]
        gcongr
        refine hIntegrableOnGtRexp.trans (mul_le_mul ?_ (pow_le_pow_left₀ (valueNonneg x) hσ _)
          (pow_nonneg (valueNonneg x) _) (by positivity))
        exact_mod_cast doubleFactorialLePow k
    _ = _ := by push_cast; simp only [div_pow, mul_pow, ← pow_mul]; ring
private theorem powLeExp_6 {t σ a : ℝ} (ht : 2 ≤ t) (ha : 0 < a) (hσ : 0 ≤ σ)
    (h : 10 * √t * σ ≤ a) : (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-t) := by
  have hn : (⌈t⌉₊ : ℝ) < t + 1 := Nat.ceil_lt_add_one (by linarith)
  have hs := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)] at hs
  have hr : 2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2 ≤ Real.exp (-1) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hn.le (sq_nonneg σ), mul_nonneg (by linarith : 0 ≤ t - 2)
      (sq_nonneg σ), mul_le_mul_of_nonneg_right Real.exp_neg_one_gt_d9.le (sq_nonneg a)]
  refine (pow_le_pow_left₀ (by positivity) hr _).trans ?_
  rw [← Real.exp_nat_mul, mul_neg_one, Real.exp_le_exp, neg_le_neg_iff]
  exact Nat.le_ceil t
theorem distBound_23 (c : ℕ) : ∀ᶠ s : Sc in subIff_2, ∀ {L : Type} [CompleteRankLattice L] (x : L2Filtration L) (a : ℝ≥0),
    IntegrableDoubleFactorialCondition x → (a : ℝ) ≤ s.lam ^ c → 10 * √s.t * radius x ≤ a → dist x (x.truncate a) ≤ s.tiImpl c := by
  filter_upwards [lamBound_2, lamBound 1 (4 * c)] with s hs hJImpl
  obtain ⟨ht, htlImpl, hLamEqDivEqMulInv⟩ := hs
  intro L _ x a hx hac hxa
  have hp : 0 < s.lam ^ c := pow_pos (by linarith) c
  have hti : 0 ≤ s.tiImpl c := by rw [Sc.tiImpl, inv_pow]; positivity
  rcases eq_or_ne a 0 with rfl | ha
  · rw [NNReal.coe_zero] at hxa
    obtain rfl : x = 0 := dist_eq_zero.1
      (by nlinarith [valueNonneg x, Real.sqrt_pos.2 (by linarith : 0 < s.t)] : radius x = 0)
    have hz : StepCondition (0 : L2Filtration L) ((0 : ℝ≥0) : ℝ) := ⟨by simp [L2Filtration.stepEqBot],
      fun b hb => by simp [L2Filtration.stepEqBot, not_le.2 (by simpa using hb : (0 : ℝ) < b)]⟩
    rwa [hz.lamIdentity_2, dist_self]
  have ha' : 0 < a := pos_iff_ne_zero.2 ha
  have hd := (IntegrableDoubleFactorialCondition.distIdentity_15 hx le_rfl ha' (Nat.lt_ceil.2 (by simp; linarith))).trans
    (mul_le_mul_of_nonneg_left (powLeExp_6 ht ha' (valueNonneg x) hxa) (sq_nonneg _))
  have hIdealEqBy : 0 < s.J := by linarith
  rw [Sc.t, Real.exp_neg, Real.exp_log hIdealEqBy] at hd
  refine (sq_le_sq₀ dist_nonneg hti).1 (hd.trans ?_)
  rw [show s.lam ^ (4 * c) = (s.lam ^ c) ^ 2 * (s.lam ^ c) ^ 2 by ring] at hJImpl
  calc _ ≤ (s.lam ^ c) ^ 2 * ((s.lam ^ c) ^ 2 * (s.lam ^ c) ^ 2)⁻¹ :=
        mul_le_mul (pow_le_pow_left₀ a.2 hac 2) (inv_anti₀ (by positivity) (by linarith))
          (inv_nonneg.2 hIdealEqBy.le) (sq_nonneg _)
    _ = s.tiImpl c ^ 2 := by
        rw [Sc.tiImpl, inv_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hp.ne'), one_mul,
          inv_pow]

end Exact

section Model
variable {K : Type} [Field K] {W : GaussianGeometry K}

theorem lawGaussianReal {x : PartitionPath MixedAlphabetIndex} (h : x.IsFinitelySupportedFiltration) : IntegrableDoubleFactorialCondition (W.F x) := by
  have hn := (W.normIdentity h).2
  have hm : AEMeasurable (fun z : ℝ => x.norm * z) (ProbabilityTheory.gaussianReal 0 1) :=
    (measurable_const_mul _).aemeasurable
  have hPowEqMatrix : (W.F x).rankMeasure = (ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z :=
    L2Filtration.measureExtOfIciEq _ fun b => by
      rw [map_measureReal_apply (measurable_const_mul _) measurableSet_Ici]
      exact (W.stepEqNorm h b).symm
  intro k
  rw [hPowEqMatrix, hn]
  refine ⟨?_, ?_⟩
  · rw [integrable_map_measure (continuous_pow _).aestronglyMeasurable hm]
    simpa [Function.comp_def, mul_pow] using
      (integrableGtGaussianReal_2 (2 * k)).const_mul (x.norm ^ (2 * k))
  · rw [integral_map hm (continuous_pow _).aestronglyMeasurable]
    simp_rw [mul_pow]; rw [integral_const_mul, gaussianRealEqDoubleFactorial, mul_comm]
theorem submoduleCondition (I : Finset MixedAlphabetIndex) : (PartitionPath.negativeStep ⊤ I).IsFinitelySupportedFiltration := ⟨I, PartitionPath.submoduleCondition_2 le_top⟩
theorem submoduleSizeSubmoduleCondition {Γ : Type} {Z : MixedSampleSpace → Γ} (h : Loc Z) : IntegrableDoubleFactorialCondition (entropyFiltration W Z) := lawGaussianReal (setoidKer h)
theorem powEqSubmoduleSize (I : Finset MixedAlphabetIndex) : IntegrableDoubleFactorialCondition (negCoordinateFiltration W I) ∧ radius (negCoordinateFiltration W I) ^ 2 = H (submoduleSize I) := by
  refine ⟨lawGaussianReal (submoduleCondition I), ?_⟩
  have hl : Loc (submoduleSize I) := ⟨I, by intro ω ω' hω; exact funext fun n => hω n n.2⟩
  rw [← radius_sq_entropyFiltration_eq_entropy (W := W) hl, entropyFiltration, setoidIdentity]
  exact congrArg (· ^ 2) (matrixIdentity_21 (W.valuationBound_30 I)).1
theorem actStepConditionEq (g : mixedRenamingGroup) (a : ℝ≥0) (u : W.M.F) : g • u.truncate a = (g • u).truncate a :=
  FiniteMassSubmoduleSystem.coneIdentity_6 (W.act.hom g) (W.rank_act g Unit) a u
theorem StepCondition.projSubmoduleMatrix {Γ : Type} (Z : MixedSampleSpace → Γ) {u : W.M.F} {R : ℝ} (h : StepCondition u R) :
    StepCondition (projFixedByStabilizer Z u) R := by
  have hc : IsCompleteCAT0.IsClosedConvexNonempty {y : W.M.F | IsFixedByStabilizer Z y} := (submoduleMatrixIsClosed Z).1.projIdentitySmul (submoduleMatrixIsClosed Z).2
  lift R to ℝ≥0 using h.sizeLePow W.mass
  have hp : IsFixedByStabilizer Z (ResidueGeometry.projFixedByStabilizer Z u) := IsCompleteCAT0.projMembership hc u
  have hmem : (ResidueGeometry.projFixedByStabilizer Z u).truncate R ∈ {y : W.M.F | IsFixedByStabilizer Z y} := fun g hg => by
    rw [actStepConditionEq, hp g hg]
  have hd : dist u ((ResidueGeometry.projFixedByStabilizer Z u).truncate R) ≤ dist u (ResidueGeometry.projFixedByStabilizer Z u) := by
    have := (L2Filtration.lipschitzWithGtLam R).dist_le_mul u (ResidueGeometry.projFixedByStabilizer Z u)
    rwa [h.lamIdentity_2, NNReal.coe_one, one_mul] at this
  have heq : (ResidueGeometry.projFixedByStabilizer Z u).truncate R = ResidueGeometry.projFixedByStabilizer Z u := IsCompleteCAT0.pEqProj hc hmem hd
  rw [← heq]; exact stepCondition_2 R _
theorem stepCondition_6 {L L' : Type*} [CompleteRankLattice L] [CompleteRankLattice L'] (f : L →o L')
    (hvImpl : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤) {u : L2Filtration L} {δ R : ℝ} :
    (StepCondition u R → StepCondition (L2Filtration.mapRankPreserving f hvImpl ht u) R) ∧
      (StepStepConditionCondition u δ R → StepStepConditionCondition (L2Filtration.mapRankPreserving f hvImpl ht u) δ R) := by
  have r : StepCondition u R → StepCondition (L2Filtration.mapRankPreserving f hvImpl ht u) R := fun h =>
    ⟨by rw [L2Filtration.stepIdentity_2, h.1, ht], fun a ha => by
      rw [L2Filtration.stepIdentity_2, h.2 a ha]
      exact CompleteRankLattice.aEqBot (by rw [hvImpl, CompleteRankLattice.val_bot])⟩
  exact ⟨r, fun h => ⟨fun a => congrArg f (h.1 a), r h.2⟩⟩
theorem stepCondition_3 (g : mixedRenamingGroup) {u : W.M.F} {δ R : ℝ} :
    (StepCondition u R → StepCondition (g • u) R) ∧ (StepStepConditionCondition u δ R → StepStepConditionCondition (g • u) δ R) :=
  stepCondition_6 _ (W.rank_act g Unit) ((W.act.hom g).app Unit).map_top'

end Model

end ArithmeticProofFramework.ResidueGeometry

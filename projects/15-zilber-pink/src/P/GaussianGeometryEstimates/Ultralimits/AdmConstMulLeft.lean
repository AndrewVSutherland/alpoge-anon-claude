module

public import P.ResidueGeometry.PrimeErrorTerms.IndepCondition
public import P.GaussianGeometryMethod.RandomIntegerVariables.PairwiseGtDisjoint
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound
import P.GaussianGeometryEstimates.Ultralimits.LamIdentity

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits

open RadialMetricAction TransIsBigOCeilLtAddOneTheory
namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R)
abbrev filterInProof_6 := ArithmeticProofFramework.Ultralimits.filterInProof_6 R S.lam S.A
abbrev IntegralIdentityLogCondition := ArithmeticProofFramework.Ultralimits.IntegralIdentityLogCondition S.d R S.lam
abbrev InlCondition := ArithmeticProofFramework.Ultralimits.InlCondition S.d R S.lam
abbrev lamInProof_5 := ArithmeticProofFramework.Ultralimits.lamInProof_5 S.d R S.lam
abbrev lamInProof := ArithmeticProofFramework.Ultralimits.lamInProof S.d R S.lam
abbrev sInfInlCondition := ArithmeticProofFramework.Ultralimits.sInfInlCondition S.d R S.lam
def ht (y : ℕ → S.A.M.F) : ℝ := ultralimit R.U fun i => S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i)

theorem lipschitzWithGt (g : ProjectiveVarietiesImpl) (i : ℕ) : LipschitzWith 1 fun y : S.A.M.F => g i • y := by
  exact (isometry_smul _ (g i)).lipschitzWith
theorem existsFilter (g : ProjectiveVarietiesImpl) : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
    |1 / (S.lam i : ℝ)| * dist (g i • (0 : S.A.M.F)) 0 ≤ C := by
  exact ⟨0, .of_forall fun i => by simp [GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.existsFilter]⟩
def filterInProof_13 (g : ProjectiveVarietiesImpl) : S.filterInProof_6 → S.filterInProof_6 :=
  (separationQuotientUltrafilter.injectiveEqIsPushout (fun i y => g i • y) 1 (S.lipschitzWithGt g) (S.existsFilter g)).choose
theorem lipschitzWithGtLam (a : ℝ≥0) (i : ℕ) :
    LipschitzWith 1 fun y : S.A.M.F => (y.truncate (a * S.lam i)).shiftByNegFirstMoment := by
  exact .of_dist_le_mul fun x y =>
    (L2Filtration.distBound_2 (matrixIdentity_7 S.A) _ _).trans ((L2Filtration.lipschitzWithGtLam (a * S.lam i)).dist_le_mul x y)
theorem existsFilter_2 (a : ℝ≥0) : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
    |1 / (S.lam i : ℝ)| * dist (((0 : S.A.M.F).truncate (a * S.lam i)).shiftByNegFirstMoment) 0 ≤ C := by
  exact ⟨0, .of_forall fun i => by rw [TransIsBigOCeilLtAddOneTheory.existsFilter_2, L2Filtration.valueEqZero_42, dist_self, mul_zero]⟩
def filterInProof_12 (a : ℝ≥0) : S.filterInProof_6 → S.filterInProof_6 :=
  (separationQuotientUltrafilter.injectiveEqIsPushout (fun i y => (y.truncate (a * S.lam i)).shiftByNegFirstMoment) 1 (S.lipschitzWithGtLam a) (S.existsFilter_2 a)).choose

private abbrev submoduleInProof_22 := UltrafilterMetricSpaceBddData R.U (fun _ => S.A.M.F) (fun _ => 0) fun i => 1 / (S.lam i : ℝ)

private theorem lipschitzWithFilter (g : ProjectiveVarietiesImpl) : LipschitzWith 1 (S.filterInProof_13 g) := by
  exact (separationQuotientUltrafilter.injectiveEqIsPushout _ 1 (S.lipschitzWithGt g) (S.existsFilter g)).choose_spec.1
private def submoduleInProof_22.map {S : IndepCondition R} (f : ℕ → S.A.M.F → S.A.M.F) (evalBoundInProof : ∀ i, LipschitzWith 1 (f i))
    (zero : ∀ i, f i 0 = 0) (p : S.submoduleInProof_22) : S.submoduleInProof_22 :=
  ⟨fun i => f i (p.val i), p.bdd.imp fun _ h => h.mono fun i hi => le_trans
    (mul_le_mul_of_nonneg_left (by simpa [zero] using (evalBoundInProof i).dist_le_mul (p.val i) 0)
      (abs_nonneg _)) hi⟩
private def submoduleInProof_22.valuationStrictBound {S : IndepCondition R} (g : ProjectiveVarietiesImpl) : S.submoduleInProof_22 → S.submoduleInProof_22 :=
  submoduleInProof_22.map (fun i y => g i • y) (S.lipschitzWithGt g) fun i => S.A.toGaussianGeometry.existsFilter (g i)
private def submoduleInProof_22.inlConditionLeDist {S : IndepCondition R} (a : ℝ≥0) : S.submoduleInProof_22 → S.submoduleInProof_22 :=
  submoduleInProof_22.map (fun i y => (y.truncate (a * S.lam i)).shiftByNegFirstMoment) (S.lipschitzWithGtLam a) fun i => by
    rw [TransIsBigOCeilLtAddOneTheory.existsFilter_2, L2Filtration.valueEqZero_42]

private theorem filterIdentity_29 (g : ProjectiveVarietiesImpl) (p : S.submoduleInProof_22) : S.filterInProof_13 g (separationQuotientUltrafilter.mk p) = separationQuotientUltrafilter.mk (p.valuationStrictBound g) := by
  exact (separationQuotientUltrafilter.injectiveEqIsPushout _ 1 (S.lipschitzWithGt g) (S.existsFilter g)).choose_spec.2 p _ fun _ => rfl
private theorem filterIdentity_20 (a : ℝ≥0) (p : S.submoduleInProof_22) : S.filterInProof_12 a (separationQuotientUltrafilter.mk p) = separationQuotientUltrafilter.mk (p.inlConditionLeDist a) := by
  exact (separationQuotientUltrafilter.injectiveEqIsPushout _ 1 (S.lipschitzWithGtLam a) (S.existsFilter_2 a)).choose_spec.2 p _ fun _ => rfl
variable {S} {x z : S.filterInProof_6} {y y' : ℕ → S.A.M.F}
private theorem submoduleInProof_22.tendstoGtDist (p q : S.submoduleInProof_22) :
    Tendsto (fun i => dist (p.val i) (q.val i) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (dist (separationQuotientUltrafilter.mk p) (separationQuotientUltrafilter.mk q))) := by
  exact (separationQuotientUltrafilter.tendstoGtDist p q).congr fun i => lamIdentity_14 S i _
private theorem submoduleInProof_22.rep (p : S.submoduleInProof_22) (h : S.IntegralIdentityLogCondition y)
    (e : Tendsto (fun i => dist (p.val i) (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) :
    S.InlCondition y (separationQuotientUltrafilter.mk p) := by
  obtain ⟨C, hC⟩ := p.bdd
  refine ⟨h, ⟨1 + C, ?_⟩, separationQuotientUltrafilter.mk_eq_mkImpl.2 (e.congr fun i => (lamIdentity_14 S i _).symm)⟩
  filter_upwards [hC, e.eventually (Iic_mem_nhds one_pos)] with i h₁ h₂
  rw [lamIdentity_14] at h₁ ⊢
  have := div_le_div_of_nonneg_right (dist_triangle_left (y i) 0 (p.val i))
    (Nat.cast_nonneg (S.lam i))
  rw [add_div] at this
  linarith
private theorem filterIdentity_32 (h : (fun i => (y i).firstMoment) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ))
    (e : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) :
    (fun i => (y' i).firstMoment) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  refine (h.add (fEqFilter S (squeeze_zero_norm (fun i => ?_) e))).congr_left
    fun i => add_sub_cancel _ _
  rw [norm_div, Real.norm_natCast, Real.norm_eq_abs, abs_sub_comm]
  exact div_le_div_of_nonneg_right (L2Filtration.subLeDist_2 (matrixIdentity_7 S.A) _ _) (Nat.cast_nonneg _)
private theorem tendstoGtDist_6 {c : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (y' i) ≤ c) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  exact tendstoGtLam_5 S (h.mono fun i hi => by rwa [abs_of_nonneg dist_nonneg])
private theorem lamEqFilter_5 (c : ℝ≥0) :
    (fun i => ((⌈(c : ℝ) * S.lam i⌉₊ : ℕ) : ℝ)) =O[(R.U : Filter ℕ)]
      fun i => R.J i ^ (1 / 10 : ℝ) := by
  simpa using addEqFilter (fun i => by positivity) ((lamEqFilter S).const_mul_left _) 0
private theorem IntegralIdentityLogCondition.filterIdentity_10 (h : S.IntegralIdentityLogCondition y) (fin : ∀ i, S.A.IsFiniteStepGenerated (y' i)) {t : ℝ}
    (le : ∀ i, S.d.D (y' i) ≤ t * S.d.D (y i)) :
    (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
  exact (IsBigO.of_norm_le fun i => by
    rw [Real.norm_of_nonneg (S.d.valueNonneg_4 (fin i))]; exact le i).trans (h.height.const_mul_left t)
theorem InlCondition.tendstoGtDist (h : S.InlCondition y x) (h' : S.InlCondition y' z) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x z)) := by
  obtain ⟨-, hy, rfl⟩ := h
  obtain ⟨-, hy', rfl⟩ := h'
  exact submoduleInProof_22.tendstoGtDist ⟨y, hy⟩ ⟨y', hy'⟩
theorem InlCondition.tendstoGtLim (h : S.InlCondition y x) (h' : S.InlCondition y' z) :
    Tendsto (fun i => RadialMetricAction.conePairing (y i) (y' i) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ)
      (𝓝 (RadialMetricAction.conePairing x z)) := by
  obtain ⟨-, hy, rfl⟩ := h
  obtain ⟨-, hy', rfl⟩ := h'
  exact (separationQuotientUltrafilter.tendstoGtLim (⟨y, hy⟩ : S.submoduleInProof_22) ⟨y', hy'⟩).congr fun i => by ring
theorem InlCondition.tendstoGtLam (h : S.InlCondition y x) :
    Tendsto (fun i => RadialMetricAction.radius (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (RadialMetricAction.radius x)) ∧
    Tendsto (fun i => RadialMetricAction.radius (y i).shiftByNegFirstMoment / S.lam i) (R.U : Filter ℕ) (𝓝 (RadialMetricAction.radius x)) ∧
    Tendsto (fun i => dist (y i) (y i).shiftByNegFirstMoment / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  obtain ⟨ha, hy, rfl⟩ := h
  have n₁ := (separationQuotientUltrafilter.tendstoGtLam (⟨y, hy⟩ : S.submoduleInProof_22)).congr
    (f₂ := fun i => RadialMetricAction.radius (y i) / S.lam i) fun i => lamIdentity_14 S i _
  have n₃ : Tendsto (fun i => dist (y i) (y i).shiftByNegFirstMoment / S.lam i) R.U (𝓝 0) := by
    simpa [TransIsBigOCeilLtAddOneTheory.distIdentity_7 (matrixIdentity_7 S.A), abs_div] using
      ha.mean.tendsto_div_nhds_zero.abs
  refine ⟨n₁, n₁.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) n₃), n₃⟩
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_dist_sub_le _ _ _) (Nat.cast_nonneg _)
theorem IntegralIdentityLogCondition.tendstoBound_3 (h : S.IntegralIdentityLogCondition y) :
    Tendsto (fun i => S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 (S.ht y)) ∧
      0 ≤ S.ht y := by
  obtain ⟨C, hC⟩ := filterLeC_2 S h.height
  have t := tendstoTendstoGt R.U hC
  refine ⟨t, ge_of_tendsto t ?_⟩
  filter_upwards [lamPos S] with i hi
  exact div_nonneg (S.d.valueNonneg_4 (h.fin i)) hi.le
theorem IntegralIdentityLogCondition.idealBound_2 (h : S.IntegralIdentityLogCondition y)
    (hb : ∃ C, ∀ᶠ i in (R.U : Filter ℕ), RadialMetricAction.radius (y i) ≤ C * S.lam i) :
    ∃ x, S.InlCondition y x := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨separationQuotientUltrafilter.mk ⟨y, C, ?_⟩, h, _, rfl⟩
  filter_upwards [hC, lamBound_3 S] with i hi hl
  rw [lamIdentity_14, div_le_iff₀ (by linarith)]
  exact hi
theorem InlCondition.rootFilter (h : S.InlCondition y x) (h' : S.IntegralIdentityLogCondition y')
    (e : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) : S.InlCondition y' x := by
  obtain ⟨-, hy, rfl⟩ := h
  exact submoduleInProof_22.rep ⟨y, hy⟩ h' e
theorem supportMonomialIdentity (y : ℕ → S.A.M.F) (ρ : ℕ → ℕ)
    (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFiniteStepGenerated (y i) ∧ BinaryForms.IsIntegerStepWithin (y i) (ρ i))
    (hρ : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (hm : (fun i => (y i).firstMoment) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ))
    (hD : (fun i => S.d.D (y i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i) :
    ∃ y', S.IntegralIdentityLogCondition y' ∧ (∀ i, BinaryForms.IsIntegerStepWithin (y' i) (ρ i)) ∧ ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := by
  classical
  obtain ⟨y', k, e⟩ : ∃ y' : ℕ → S.A.M.F, (∀ i, S.A.IsFiniteStepGenerated (y' i) ∧ BinaryForms.IsIntegerStepWithin (y' i) (ρ i)) ∧
      y' =ᶠ[(R.U : Filter ℕ)] y :=
    ⟨fun i => if S.A.IsFiniteStepGenerated (y i) ∧ BinaryForms.IsIntegerStepWithin (y i) (ρ i) then y i else 0, fun i => by
      dsimp only
      split_ifs with hi
      exacts [hi, ⟨.aevalIff, BinaryForms.IsIntegerStepWithin.aevalIff.lamInProof_2 (Nat.zero_le _)⟩], h.mono fun i hi => ite_eq_left hi⟩
  exact ⟨y', ⟨fun i => (k i).1, ⟨ρ, fun i => (k i).2, hρ⟩,
    hm.congr' (e.fun_comp L2Filtration.firstMoment).symm .rfl,
    hD.congr' (e.fun_comp S.d.D).symm .rfl⟩, fun i => (k i).2, e⟩
private theorem IntegralIdentityLogCondition.heightLogHeight (h : S.IntegralIdentityLogCondition y) (h' : S.IntegralIdentityLogCondition y') {t : ℝ}
    (le : ∀ i, S.d.D (y' i) ≤ t * S.d.D (y i)) :
    S.ht y' ≤ t * S.ht y := by
  refine le_of_tendsto_of_tendsto (IntegralIdentityLogCondition.tendstoBound_3 h').1 ((IntegralIdentityLogCondition.tendstoBound_3 h).1.const_mul t) ?_
  filter_upwards [lamPos S] with i hi
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (le i) hi.le
theorem repEqZero_2 : S.InlCondition (fun _ => 0) 0 := by
  refine ⟨⟨fun _ => .aevalIff, ⟨fun _ => 0, fun _ => BinaryForms.IsIntegerStepWithin.aevalIff, ?_⟩, ?_, ?_⟩, _, separationQuotientUltrafilter.constIdentity_2⟩
  · simp only [Nat.cast_zero]; exact isBigO_zero _ _
  · simp only [L2Filtration.valueEqZero_6]; exact isLittleO_zero _ _
  · simp only [ArakelovDegree.depEqOne]; exact isBigO_zero _ _
private theorem IntegralIdentityLogCondition.box (h : S.IntegralIdentityLogCondition y) (h' : S.IntegralIdentityLogCondition y') :
    S.IntegralIdentityLogCondition (fun i => y i ⊞₂ y' i) ∧ S.ht (fun i => y i ⊞₂ y' i) ≤ S.ht y + S.ht y' := by
  obtain ⟨ρ, hρ, hAbsurdIdentity⟩ := h.range
  obtain ⟨ρ', hLamBound_4, hByIdentity_196⟩ := h'.range
  have box (i : ℕ) := logBound_70 S.d S.hA.nonneg S.hA.box (r := ρ i + ρ' i + 1) (by omega)
    (h.fin i) (h'.fin i) ((hρ i).lamInProof_2 (by omega)) ((hLamBound_4 i).lamInProof_2 (by omega))
  have m := (powEqFilter S (f := fun i => ((ρ i + ρ' i + 1 : ℕ) : ℝ))
    (by simpa using (hAbsurdIdentity.add hByIdentity_196).add (filterIdentity_5 R 1))).const_mul_left (2 * S.c₀)
  have adm : S.IntegralIdentityLogCondition (fun i => y i ⊞₂ y' i) := ⟨fun i => (h.fin i).box (h'.fin i),
    ⟨_, fun i => (hρ i).box (hLamBound_4 i), by push_cast; exact hAbsurdIdentity.add hByIdentity_196⟩,
    by simpa only [L2Filtration.addIdentity] using h.mean.add h'.mean,
    (IsBigO.of_norm_le fun i => by
      rw [Real.norm_of_nonneg (S.d.valueNonneg_4 ((h.fin i).box (h'.fin i)))]
      exact box i).trans ((h.height.add h'.height).add m.isBigO)⟩
  refine ⟨adm, (le_of_tendsto_of_tendsto (IntegralIdentityLogCondition.tendstoBound_3 adm).1 (((IntegralIdentityLogCondition.tendstoBound_3 h).1.add
    (IntegralIdentityLogCondition.tendstoBound_3 h').1).add m.tendsto_div_nhds_zero) ?_).trans_eq (add_zero _)⟩
  filter_upwards [lamPos S] with i hi
  exact (div_le_div_of_nonneg_right (box i) hi.le).trans_eq (by ring)
theorem InlCondition.box (h : S.InlCondition y x) (h' : S.InlCondition y' z) :
    S.InlCondition (fun i => y i ⊞₂ y' i) (x ⊞₂ z) ∧ S.ht (fun i => y i ⊞₂ y' i) ≤ S.ht y + S.ht y' := by
  obtain ⟨ha, hy, rfl⟩ := h
  obtain ⟨ha', hy', rfl⟩ := h'
  have hb := IntegralIdentityLogCondition.box ha ha'
  obtain ⟨⟨w, wbImpl⟩, hw, e⟩ := separationQuotientUltrafilter.existsDistBoundBox (⟨y, hy⟩ : S.submoduleInProof_22) ⟨y', hy'⟩
  obtain rfl : w = fun i => y i ⊞₂ y' i := funext hw
  exact ⟨⟨hb.1, wbImpl, e⟩, hb.2⟩
theorem InlCondition.smul (h : S.InlCondition y x) (t : ℝ≥0) : ∃ y', S.InlCondition y' (t • x) ∧ S.ht y' ≤ t * S.ht y ∧
    (∀ i, dist (y' i) (t • y i) ≤ 2) ∧
    ∀ i ρ, BinaryForms.IsIntegerStepWithin (y i) ρ → BinaryForms.IsIntegerStepWithin (y' i) (⌈(t : ℝ) * ρ⌉₊ + 1) := by
  obtain ⟨ha, hy, rfl⟩ := h
  choose y' fin le isOpenMemTarget lab using fun i => existsAlgebraMapRange S.d (ha.fin i) t
  obtain ⟨ρ, hρ, hAbsurdIdentity⟩ := ha.range
  have e := tendstoGtDist_6 (y := fun i => t • y i) (c := 2)
    (.of_forall fun i => (dist_comm _ _).trans_le (isOpenMemTarget i))
  have adm : S.IntegralIdentityLogCondition y' := ⟨fin, ⟨_, fun i => lab i _ (hρ i),
      addEqFilter (fun i => by positivity) (hAbsurdIdentity.const_mul_left _) 1⟩,
    filterIdentity_32 (by simpa only [L2Filtration.mulIdentity_2] using ha.mean.const_mul_left (t : ℝ)) e,
    IntegralIdentityLogCondition.filterIdentity_10 ha fin le⟩
  refine ⟨y', ?_, IntegralIdentityLogCondition.heightLogHeight ha adm le, isOpenMemTarget, lab⟩
  exact submoduleInProof_22.rep (separationQuotientUltrafilter.distTendstoNhdsUnique t ⟨y, hy⟩) adm e
theorem InlCondition.valuationStrictBound (h : S.InlCondition y x) (g : ProjectiveVarietiesImpl) :
    S.InlCondition (fun i => g i • y i) (S.filterInProof_13 g x) ∧ S.ht (fun i => g i • y i) = S.ht y := by
  obtain ⟨ha, hy, rfl⟩ := h
  obtain ⟨ρ, hρ, hAbsurdIdentity⟩ := ha.range
  have hD i : S.d.D (g i • y i) = S.d.D (y i) := S.d.actNatAbsEq (g i) (ha.fin i)
  have adm : S.IntegralIdentityLogCondition (fun i => g i • y i) :=
    ⟨fun i => (ha.fin i).valuationStrictBound (g i), ⟨ρ, fun i => mapTopMapBot (hρ i) (g i), hAbsurdIdentity⟩,
      ha.mean.congr_left fun i => (S.A.toGaussianGeometry.subgroupEquivMatrixEq (g i) (y i)).symm,
      ha.height.congr_left fun i => (hD i).symm⟩
  exact ⟨⟨adm, _, S.filterIdentity_29 g ⟨y, hy⟩⟩, by simp only [IndepCondition.ht, hD]⟩
theorem InlCondition.inlConditionLeDist (h : S.InlCondition y x) (a : ℝ≥0) : ∃ y', S.InlCondition y' (S.filterInProof_12 a x) ∧ S.ht y' ≤ S.ht y ∧
    (∀ i, dist (y' i) (((y i).truncate (a * S.lam i)).shiftByNegFirstMoment) ≤ 3) ∧
    ∀ i, BinaryForms.IsIntegerStepWithin (y' i) ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊ := by
  obtain ⟨ha, hy, rfl⟩ := h
  obtain ⟨ρ, hρ, -⟩ := ha.range
  choose y' fin le isOpenMemTarget lab using fun i => distBound_29 S.d (ha.fin i) (hρ i) (a * S.lam i)
  have lab' i : BinaryForms.IsIntegerStepWithin (y' i) ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊ := by
    convert lab i using 2; push_cast; ring
  have e := tendstoGtDist_6 (y := fun i => ((y i).truncate (a * S.lam i)).shiftByNegFirstMoment) (c := 2)
    (.of_forall fun i => (dist_comm _ _).trans_le (isOpenMemTarget i))
  have le1Impl i : S.d.D (y' i) ≤ 1 * S.d.D (y i) := by rw [one_mul]; exact le i
  have adm : S.IntegralIdentityLogCondition y' := ⟨fin, ⟨_, lab', lamEqFilter_5 (2 * a)⟩, filterIdentity_32 (by
    simp only [L2Filtration.valueEqZero_13 (matrixIdentity_7 S.A)]; exact isLittleO_zero _ _) e,
    IntegralIdentityLogCondition.filterIdentity_10 ha fin le1Impl⟩
  refine ⟨y', ?_, by simpa using IntegralIdentityLogCondition.heightLogHeight ha adm le1Impl, fun i => (isOpenMemTarget i).trans (by norm_num), lab'⟩
  rw [S.filterIdentity_20]
  exact submoduleInProof_22.rep (submoduleInProof_22.inlConditionLeDist a ⟨y, hy⟩) adm e
theorem lamInProof_5.powDvdIdeal {a} (h : x ∈ S.lamInProof_5 a) : x ∈ S.lamInProof := by
  exact ⟨h.imp fun _ hy => hy.1, subset_closure (Set.mem_iUnion.2 ⟨a, h⟩)⟩
theorem lamInProof_5.mono {a a'} (h : x ∈ S.lamInProof_5 a) (ha : a ≤ a') : x ∈ S.lamInProof_5 a' := by
  obtain ⟨y, hy, hl⟩ := h
  exact ⟨y, hy, hl.mono fun i hi => hi.lamInProof_2 (Nat.ceil_mono
    (mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (Nat.cast_nonneg _)))⟩
theorem lamInProof_5.smul {a} (h : x ∈ S.lamInProof_5 a) (t : ℝ≥0) : t • x ∈ S.lamInProof_5 (t * a) := by
  obtain ⟨y, hy, hl⟩ := h
  obtain ⟨y₁, h₁, -, -, hSupportMonomialEqLab⟩ := InlCondition.smul hy t
  obtain ⟨ρ₁, hSizeLePow, -⟩ := h₁.1.range
  set n : ℕ → ℕ := fun i => ⌈((t * a : ℝ≥0) : ℝ) * S.lam i⌉₊
  have e := tendstoGtDist_6 (y' := fun i => (y₁ i).truncate (n i)) (c := t + 2) (by
    filter_upwards [hl] with i hi
    set c := ⌈(a : ℝ) * S.lam i⌉₊
    have := distLeSub (matrixIdentity_7 S.A) (y₁ i) (⌈(t : ℝ) * c⌉₊ + 1 : ℕ) (n i)
    rw [TransIsBigOCeilLtAddOneTheory.lamIdentity_2 (hSupportMonomialEqLab i _ hi)] at this
    have c₁ : (c : ℝ) < a * S.lam i + 1 := Nat.ceil_lt_add_one (by positivity)
    have c₂ : (a : ℝ) * S.lam i ≤ c := Nat.le_ceil _
    have c₃ : ((t * a : ℝ≥0) : ℝ) * S.lam i ≤ n i := Nat.le_ceil _
    have c₄ : (n i : ℝ) < (t * a : ℝ≥0) * S.lam i + 1 := Nat.ceil_lt_add_one (by positivity)
    push_cast at this c₃ c₄
    refine this.trans (abs_le.2 ⟨?_, ?_⟩) <;> nlinarith [Nat.le_ceil ((t : ℝ) * c), t.coe_nonneg,
      Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ t * c)])
  have hIntegrableOnGtRel i : S.A.IsFiniteStepGenerated ((y₁ i).truncate (n i)) := (h₁.1.fin i).inlConditionLeDist _
  exact ⟨_, InlCondition.rootFilter h₁ ⟨hIntegrableOnGtRel, ⟨n, fun i => lowCeilLe (hSizeLePow i) _, lamEqFilter_5 (t * a)⟩,
    filterIdentity_32 h₁.1.mean e, IntegralIdentityLogCondition.filterIdentity_10 h₁.1 hIntegrableOnGtRel (t := 1) fun i => by
      rw [one_mul]; exact S.d.negLeNegIntegralMonoLe (h₁.1.fin i) _⟩ e, .of_forall fun i => lowCeilLe (hSizeLePow i) _⟩
private theorem lamInProof_5.box {a a'} (h : x ∈ S.lamInProof_5 a) (h' : z ∈ S.lamInProof_5 a') :
    x ⊞₂ z ∈ S.lamInProof_5 (a + a' + 2) := by
  obtain ⟨y, hy, hl⟩ := h
  obtain ⟨y', hy', hl'⟩ := h'
  refine ⟨_, (InlCondition.box hy hy').1, ?_⟩
  filter_upwards [hl, hl', lamBound_3 S] with i h₁ h₂ h₃
  refine (h₁.box h₂).lamInProof_2 ((Nat.cast_le (α := ℝ)).1 ?_)
  have := Nat.le_ceil (((a + a' + 2 : ℝ≥0) : ℝ) * S.lam i)
  push_cast at this ⊢
  linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ a * S.lam i),
    Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ a' * S.lam i)]
private theorem lamInProof_5.valuationStrictBound {a} (h : x ∈ S.lamInProof_5 a) (g : ProjectiveVarietiesImpl) : S.filterInProof_13 g x ∈ S.lamInProof_5 a := by
  obtain ⟨y, hy, hl⟩ := h
  exact ⟨_, (InlCondition.valuationStrictBound hy g).1, hl.mono fun i hi => mapTopMapBot hi (g i)⟩
private theorem InlCondition.filterMemLam (h : S.InlCondition y x) (a : ℝ≥0) : S.filterInProof_12 a x ∈ S.lamInProof_5 (2 * a) := by
  obtain ⟨y', hy', -, -, lab⟩ := InlCondition.inlConditionLeDist h a
  exact ⟨y', hy', .of_forall lab⟩
theorem InlCondition.powDvdIdeal (h : S.InlCondition y x)
    (ht : ∀ ε > 0, ∃ a : ℝ≥0, ∀ᶠ i in (R.U : Filter ℕ),
      dist (y i) ((y i).truncate (a * S.lam i)) ≤ ε * S.lam i) :
    x ∈ S.lamInProof := by
  have hn := (InlCondition.tendstoGtLam h).2.2
  refine ⟨⟨y, h⟩, Metric.mem_closure_iff.2 fun ε hε => ?_⟩
  obtain ⟨a, ha⟩ := ht (ε / 4) (by positivity)
  refine ⟨S.filterInProof_12 a x, Set.mem_iUnion.2 ⟨2 * a, InlCondition.filterMemLam h a⟩, ?_⟩
  obtain ⟨-, hy, rfl⟩ := h
  rw [S.filterIdentity_20]
  refine (le_of_tendsto_of_tendsto (submoduleInProof_22.tendstoGtDist _ _) (hn.add_const (ε / 4)) ?_).trans_lt
    (by linarith)
  filter_upwards [ha, (TransIsBigOCeilLtAddOneTheory.tendstoGtLam_2 S).eventually_gt_atTop 0] with i hi hl
  show dist (y i) ((y i).truncate (a * S.lam i)).shiftByNegFirstMoment / S.lam i ≤ _
  rw [div_add' _ _ _ hl.ne', div_le_div_iff_of_pos_right hl]
  linarith [dist_triangle (y i) (y i).shiftByNegFirstMoment ((y i).truncate (a * S.lam i)).shiftByNegFirstMoment,
    L2Filtration.distBound_2 (matrixIdentity_7 S.A) (y i) ((y i).truncate (a * S.lam i))]
private theorem coeffMapToIntAlgHom {f : S.filterInProof_6 → S.filterInProof_6} (hf : Continuous f)
    (rep : ∀ y x, S.InlCondition y x → ∃ y', S.InlCondition y' (f x))
    (bdd : ∀ a, ∀ x ∈ S.lamInProof_5 a, ∃ a', f x ∈ S.lamInProof_5 a') : ∀ x ∈ S.lamInProof, f x ∈ S.lamInProof := by
  rintro x ⟨⟨y, hy⟩, hx⟩
  refine ⟨rep y x hy, closure_mono ?_ (image_closure_subset_closure_image hf ⟨x, hx, rfl⟩)⟩
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hw
  obtain ⟨a', h'⟩ := bdd a w ha
  exact Set.mem_iUnion.2 ⟨a', h'⟩
variable (S)
theorem filterMemLam_2 : (0 : S.filterInProof_6) ∈ S.lamInProof := by
  exact lamInProof_5.powDvdIdeal (a := 0) ⟨fun _ => 0, repEqZero_2, .of_forall fun i => by
    simpa using BinaryForms.IsIntegerStepWithin.aevalIff⟩
theorem lamMembership_2 (t : ℝ≥0) : ∀ x ∈ S.lamInProof, t • x ∈ S.lamInProof := by
  exact coeffMapToIntAlgHom (LipschitzWith.of_dist_le_mul fun x y => (RadialMetricAction.distIdentity t x y).le).continuous
    (fun _ _ h => (InlCondition.smul h t).imp fun _ h => h.1) fun a _ h => ⟨t * a, lamInProof_5.smul h t⟩
theorem lamGtRange : ∀ x ∈ S.lamInProof, ∀ z ∈ S.lamInProof, x ⊞₂ z ∈ S.lamInProof := by
  rintro x ⟨⟨y, hy⟩, hx⟩ z ⟨⟨y', hy'⟩, hz⟩
  refine ⟨⟨_, (InlCondition.box hy hy').1⟩,
    map_mem_closure₂ (f := fun a b => a ⊞₂ b) RadialMetricAction.continuousGt hx hz ?_⟩
  intro a ha b hb
  obtain ⟨c, hc⟩ := Set.mem_iUnion.1 ha
  obtain ⟨c', hc'⟩ := Set.mem_iUnion.1 hb
  exact Set.mem_iUnion.2 ⟨_, lamInProof_5.box hc hc'⟩
theorem filterMemLam_3 (g : ProjectiveVarietiesImpl) : ∀ x ∈ S.lamInProof, S.filterInProof_13 g x ∈ S.lamInProof := by
  exact coeffMapToIntAlgHom (S.lipschitzWithFilter g).continuous (fun _ _ h => ⟨_, (InlCondition.valuationStrictBound h g).1⟩)
    fun a _ h => ⟨a, lamInProof_5.valuationStrictBound h g⟩
theorem filterMemLam (a : ℝ≥0) : ∀ x ∈ S.lamInProof, S.filterInProof_12 a x ∈ S.lamInProof_5 (2 * a) := by
  rintro x ⟨⟨y, hy⟩, -⟩
  exact InlCondition.filterMemLam hy a
theorem filterEqX (x : S.filterInProof_6) : S.filterInProof_13 1 x = x := by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 x
  rw [S.filterIdentity_29]
  exact separationQuotientUltrafilter.mk_congrImpl (.of_forall fun i => one_smul _ (p.val i))
theorem filterIdentity_13 (g h : ProjectiveVarietiesImpl) (x : S.filterInProof_6) : S.filterInProof_13 (g * h) x = S.filterInProof_13 g (S.filterInProof_13 h x) := by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 x
  rw [S.filterIdentity_29, S.filterIdentity_29, S.filterIdentity_29]
  exact separationQuotientUltrafilter.mk_congrImpl (.of_forall fun i => mul_smul (g i) (h i) (p.val i))
theorem filterIdentity_18 (g : ProjectiveVarietiesImpl) (x z : S.filterInProof_6) : S.filterInProof_13 g (x ⊞₂ z) = S.filterInProof_13 g x ⊞₂ S.filterInProof_13 g z := by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 x
  obtain ⟨q, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 z
  obtain ⟨w, hw, e⟩ := separationQuotientUltrafilter.existsDistBoundBox p q
  obtain ⟨w', hw', e'⟩ := separationQuotientUltrafilter.existsDistBoundBox (submoduleInProof_22.valuationStrictBound g p) (submoduleInProof_22.valuationStrictBound g q)
  rw [e, S.filterIdentity_29, S.filterIdentity_29, S.filterIdentity_29, e']
  exact separationQuotientUltrafilter.mk_congrImpl (.of_forall fun i => (congrArg _ (hw i)).trans
    ((S.A.toGaussianGeometry.subgroupEquivNatAbsEq_2 _ _ _).trans (hw' i).symm))
theorem filterIdentity_7 (g : ProjectiveVarietiesImpl) (t : ℝ≥0) (x : S.filterInProof_6) : S.filterInProof_13 g (t • x) = t • S.filterInProof_13 g x := by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 x
  rw [separationQuotientUltrafilter.subfieldIdentityEq, S.filterIdentity_29, S.filterIdentity_29, separationQuotientUltrafilter.subfieldIdentityEq]
  exact separationQuotientUltrafilter.mk_congrImpl (.of_forall fun i => S.A.toGaussianGeometry.subgroupEquivNatAbsEq (g i) t (p.val i))
theorem matrixIdentity_389 (g : ProjectiveVarietiesImpl) (x z : S.filterInProof_6) : RadialMetricAction.conePairing (S.filterInProof_13 g x) (S.filterInProof_13 g z) = RadialMetricAction.conePairing x z := by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 x
  obtain ⟨q, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 z
  rw [S.filterIdentity_29, S.filterIdentity_29]
  exact tendsto_nhds_unique (separationQuotientUltrafilter.tendstoGtLim (submoduleInProof_22.valuationStrictBound g p) (submoduleInProof_22.valuationStrictBound g q)) ((separationQuotientUltrafilter.tendstoGtLim p q).congr
    fun i => congrArg _ (GaussianGeometry.matrixIdentity_34 _ (g i) (p.val i) (q.val i)).symm)
end IndepCondition

end ArithmeticProofFramework.Ultralimits

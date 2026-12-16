module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.Frobenius
import P.Framework.GaussianModels.StepRankIntegrals.StepGt
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubInfBotEq
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.CeilSubIntCastStep

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
theorem IsL2Filtration.lowInt {L : Type*} [CompleteRankLattice L] {f : ℝ → L} (anti : Antitone f)
    (left : ∀ a, ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, f s = f a) (low : ∃ a, f a = ⊤) (high : ∃ a, f a = ⊥) :
    IsL2Filtration f := by
  obtain ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩ := And.intro low high
  have hlo : ∀ a ≤ -(|a₀| + |b₀|), f a = ⊤ := fun a ha =>
    top_le_iff.1 (ha₀ ▸ anti (by linarith [neg_abs_le a₀, abs_nonneg b₀]))
  have hhi : ∀ a > |a₀| + |b₀|, f a = ⊥ := fun a ha =>
    le_bot_iff.1 (hb₀ ▸ anti (by linarith [le_abs_self b₀, abs_nonneg a₀]))
  have computableGt_9 := L2Filtration.integrableOnGtIoi anti hlo hhi
  refine ⟨anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti hb.le) ?_,
    top_le_iff.1 (le_iSup_of_le _ (hlo _ le_rfl).ge),
    le_bot_iff.1 (iInf_le_of_le _ (hhi _ (lt_add_one _)).le), computableGt_9.1, computableGt_9.2⟩
  obtain ⟨ε, hε, hs⟩ := left a
  exact iInf₂_le_of_le (a - ε / 2) (by simpa)
    (hs _ ⟨by linarith, by linarith⟩).le

namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

section
variable {J : Type} [Fintype J]
theorem iffEquivIdentity (A : J → M.Sub Unit) (x : J → M.W) : x ∈ (piSubspace A).1 ↔ ∀ j, (fun _ => x j) ∈ (A j).1 := by
  unfold piSubspace
  rw [FiniteMassSubmoduleSystem.iffIInfLeOfFinite]
  refine forall_congr' fun j => Iff.of_eq ?_
  change (arithmeticAction M.W _ x ∈ (A j).1) = _
  congr 1
  funext u
  exact (arithmeticActionEqSum _ x u).trans (by classical simp)
theorem sumIdentity_7 (A : J → M.Sub Unit) : FiniteMassSubmoduleSystem.rank (piSubspace A) = ∑ j, FiniteMassSubmoduleSystem.rank (A j) := by
  have e : piSubspace A = (SubmoduleSystem.Sub.pi A).comap (selImpl K (Equiv.punitProd J)) := SubmoduleSystem.Sub.ext fun x => by
    rw [iffEquivIdentity, SubmoduleSystem.Sub.comapSubmoduleIff_2, SubmoduleSystem.Sub.submoduleSystemIff]
    rfl
  rw [e, FiniteMassSubmoduleSystem.comapSubmoduleSel, FiniteMassSubmoduleSystem.submoduleSystemEqSum]
theorem submoduleSystemSubGt (A B : J → M.Sub Unit) : piSubspace A ⊓ piSubspace B = piSubspace fun j => A j ⊓ B j :=
  SubmoduleSystem.Sub.ext fun x => by simp only [SubmoduleSystem.Sub.subMatrixEq, Submodule.mem_inf, iffEquivIdentity, forall_and]
theorem subTopUniqueLe {A B : J → M.Sub Unit} (h : ∀ j, A j ≤ B j) : piSubspace A ≤ piSubspace B :=
  SubmoduleSystem.Sub.iffIffConst.2 fun x hx => (iffEquivIdentity B x).2 fun j => h j ((iffEquivIdentity A x).1 hx j)
theorem subEqTop : piSubspace (fun _ : J => (⊤ : M.Sub Unit)) = ⊤ :=
  SubmoduleSystem.Sub.ext fun x => by simp [iffEquivIdentity]
theorem subEqBot_6 : piSubspace (fun _ : J => (⊥ : M.Sub Unit)) = ⊥ :=
  SubmoduleSystem.Sub.ext fun x => by simp [iffEquivIdentity, funext_iff]
theorem stepGt_11 (x : J → M.F) : IsL2Filtration fun a => piSubspace fun j => (x j).step a :=
  L2Filtration.stepGt_4 (f := piSubspace) (fun _ _ h => subTopUniqueLe h) subEqTop subEqBot_6
    (fun U V _ => by simp [FiniteMassSubmoduleSystem.subCardEq, sumIdentity_7]) x
def subInProof_42 (x : J → M.F) : L2Filtration (M.Sub J) := (stepGt_11 x).toL2Filtration
private theorem stepIdentity_82 (x : J → M.F) (a : ℝ) :
    (subInProof_42 x).step a = piSubspace fun j => (x j).step a := rfl
private theorem sumIdentity_361 (x y : J → M.F) :
    L2Filtration.jointRankMeasure (subInProof_42 x) (subInProof_42 y) = ∑ j, L2Filtration.jointRankMeasure (x j) (y j) := by
  refine L2Filtration.measureIdentity _ _ fun a b => ?_
  rw [measureReal_def, Measure.coe_finsetSum, Finset.sum_apply,
    ENNReal.toReal_sum fun j _ => measure_ne_top _ _, stepIdentity_82, stepIdentity_82, submoduleSystemSubGt]
  exact (Finset.sum_congr rfl fun j _ => L2Filtration.jointRankMeasure_Ici_prod_Ici _ _ a b).trans (sumIdentity_7 _).symm
theorem matrixIdentity_142 (x y : J → M.F) : conePairing (subInProof_42 x) (subInProof_42 y) = ∑ j, conePairing (x j) (y j) := by
  simp only [L2Filtration.lowIdentity]
  rw [sumIdentity_361, integral_finsetSum_measure (f := fun p : ℝ × ℝ => p.1 * p.2)
    fun j _ => (L2Filtration.memLpGtMeasure _ _).integrable_mul (L2Filtration.memLpGtMeasure_2 _ _)]
private theorem distIdentity_61 (x y : J → M.F) :
    dist (subInProof_42 x) (subInProof_42 y) ^ 2 = ∑ j, dist (x j) (y j) ^ 2 := by
  simp only [integrableOnEqIoi, ← matrixEqPow, matrixIdentity_142]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
theorem stepIdentityExactsGt (c : ℝ≥0) (x : J → M.F) : c • subInProof_42 x = subInProof_42 fun j => c • x j := by
  refine L2Filtration.ext (funext fun a => ?_)
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [RadialMetricAction.valueEqZero_3, stepIdentity_82, L2Filtration.stepEqBot]
    split_ifs <;> simp [subEqTop, subEqBot_6]
  · simp only [L2Filtration.stepBoundInProof hc, stepIdentity_82]
theorem stepIdentitySumIdentityGt (x y : J → M.F) : subInProof_42 x ⊞₂ subInProof_42 y = subInProof_42 fun j => x j ⊞₂ y j := by
  have injectiveEqAlgebraMap : ∀ {c : ℝ} (u v : J → M.F), 0 ≤ c → (∀ j, dist (u j) (v j) = c * dist (x j) (y j)) →
      dist (subInProof_42 u) (subInProof_42 v) = c * dist (subInProof_42 x) (subInProof_42 y) := fun u v hc h => by
    rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg hc dist_nonneg), mul_pow, distIdentity_61, distIdentity_61,
      Finset.mul_sum]
    simp only [h, mul_pow]
  have mulMemOfReal : (1 / 2 : ℝ≥0) • (subInProof_42 fun j => x j ⊞₂ y j) = subInProof_42 fun j => mid (x j) (y j) := by
    simp only [stepIdentityExactsGt, midIdentity]
  have e : (1 / 2 : ℝ≥0) • (subInProof_42 fun j => x j ⊞₂ y j) = mid (subInProof_42 x) (subInProof_42 y) := by
    refine pIdentity (t := 1 / 2) (by norm_num) ?_ ?_ <;> rw [mulMemOfReal]
    · exact (injectiveEqAlgebraMap _ _ (by norm_num) fun j => distIdentity_13 _ _ (by norm_num)).le
    · exact (injectiveEqAlgebraMap _ _ (by norm_num) fun j => distIdentity_16 _ _ (by norm_num)).le
  change (2 : ℝ≥0) • mid (subInProof_42 x) (subInProof_42 y) = _
  rw [← e, ← mul_smul]
  norm_num
end

private theorem IsIntegerStepWithin.computableGtRange {z : M.F} {R : ℕ} (h : IsIntegerStepWithin z R) : z.LowStepFtopData R :=
  CeilAddLeCeilSubIntCastTheory.StepCondition_6.existsComputableEffectiveCase h.1 h.2.1 h.2.2
private theorem lowNegLeNeg_2 {z : M.F} {R : ℕ} (h : CeilAddLeCeilSubIntCastTheory.StepCondition_6 z) {r : ℝ}
    (hr : z.LowStepFtopData r) (le : r ≤ R) : IsIntegerStepWithin z R :=
  ⟨h, (hr.mono le).low _ le_rfl, (hr.mono le).high _ (by linarith)⟩
private theorem stepIdentity_15 (R : ℕ) (z : M.F) (a : ℝ) :
    (roundedTruncation R z).step a = (z.truncate R).step (⌈a⌉ : ℤ) := by
  simp [roundedTruncation]
theorem rangeStepIdentity (R : ℕ) (z : M.F) : IsIntegerStepWithin (roundedTruncation R z) R := by
  refine ⟨fun a => by simp [stepIdentity_15], ?_, ?_⟩
  · simp [stepIdentity_15, L2Filtration.stepIdentity, Int.ceil_neg]
  · rw [stepIdentity_15]
    exact (L2Filtration.lowIteEqLeft z R).high _ (by simp)
theorem IsIntegerStepWithin.zIdentity {z : M.F} {R : ℕ} (h : IsIntegerStepWithin z R) : roundedTruncation R z = z := by
  refine L2Filtration.ext (funext fun a => ?_)
  rw [stepIdentity_15, L2Filtration.LowStepFtopData.lamIdentity_2 (by simpa using h.computableGtRange)]
  exact (h.1 a).symm
theorem IsIntegerStepWithin.mono {z : M.F} {R R' : ℕ} (h : IsIntegerStepWithin z R) (hR : R ≤ R') : IsIntegerStepWithin z R' :=
  lowNegLeNeg_2 h.1 h.computableGtRange (by exact_mod_cast hR)
theorem IsIntegerStepWithin.aevalIff : IsIntegerStepWithin (0 : M.F) 0 :=
  ⟨CeilAddLeCeilSubIntCastTheory.StepCondition_6.aevalIff, by simp [L2Filtration.stepEqBot], by simp [L2Filtration.stepEqBot]⟩
theorem IsIntegerStepWithin.box {z z' : M.F} {R R' : ℕ} (h : IsIntegerStepWithin z R) (h' : IsIntegerStepWithin z' R') : IsIntegerStepWithin (z ⊞₂ z') (R + R') :=
  lowNegLeNeg_2 (CeilAddLeCeilSubIntCastTheory.StepCondition_6.box h.1 h'.1) (CeilAddLeCeilSubIntCastTheory.sumConst h.computableGtRange h'.computableGtRange)
    (by simp)
theorem IsIntegerStepWithin.stepEqIcc {z z' : M.F} {R R' : ℕ} (h : IsIntegerStepWithin z R) (h' : IsIntegerStepWithin z' R') (c : ℤ) :
    (z ⊞₂ z').step c = ⨆ a : ℤ, z.step a ⊓ z'.step (c - a : ℤ) := by
  rw [CeilAddLeCeilSubIntCastTheory.StepCondition_6.stepEqIcc h.1 h'.1, Int.ceil_intCast]
theorem IsIntegerStepWithin.smul {z : M.F} {R : ℕ} (h : IsIntegerStepWithin z R) (n : ℕ) : IsIntegerStepWithin ((n : ℝ≥0) • z) (n * R) :=
  lowNegLeNeg_2 (CeilAddLeCeilSubIntCastTheory.StepCondition_6.smul h.1 n) (h.computableGtRange.smul n) (by simp)
theorem IsIntegerStepWithin.natAbsInProof {z : M.F} {R : ℕ} (h : IsIntegerStepWithin z R) (q : ℤ) : IsIntegerStepWithin (z.shift q) (R + q.natAbs) := by
  have := abs_le.1 (le_refl |(q : ℝ)|)
  refine lowNegLeNeg_2 (CeilAddLeCeilSubIntCastTheory.StepCondition_6.natAbsInProof h.1 q) (r := R + |(q : ℝ)|)
    ⟨fun a ha => h.computableGtRange.low _ (by linarith), fun a ha => h.computableGtRange.high _ (by linarith)⟩
    (by simp)
theorem IsIntegerStepWithin.addEqRange {z : M.F} {R : ℕ} (h : IsIntegerStepWithin z R) :
    z.firstMoment + R * M.mass = ∑ i ∈ Finset.range (2 * R), FiniteMassSubmoduleSystem.rank (z.step (R - i)) :=
  CeilAddLeCeilSubIntCastTheory.StepCondition_6.addEqRange h.1 h.computableGtRange
theorem IsIntegerStepWithin.powEqFinrank {z : M.F} {R : ℕ} (h : IsIntegerStepWithin z R) :
    radius z ^ 2 = R ^ 2 * M.mass + ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * FiniteMassSubmoduleSystem.rank (z.step (R - i)) :=
  CeilAddLeCeilSubIntCastTheory.StepCondition_6.powEqFinrank h.1 h.computableGtRange
theorem IsIntegerStepWithin.matrixEqRange_2 {z : M.F} {R : ℕ} (h : IsIntegerStepWithin z R) (S : M.Sub Unit) :
    conePairing (L2Filtration.ofLatticeElement S) z + R * FiniteMassSubmoduleSystem.rank S = ∑ i ∈ Finset.range (2 * R), FiniteMassSubmoduleSystem.rank (M := M) (S ⊓ z.step (R - i)) :=
  CeilAddLeCeilSubIntCastTheory.StepCondition_6.matrixEqRange_2 h.1 h.computableGtRange S

end BinaryForms
end ArithmeticProofFramework

module
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Isomorphic2
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.LaxApp

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingLaxTheory
open RadialMetricAction BinaryForms
variable {K : Type} [Field K] [Infinite K]
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N : Finset (OnePoint K)) (s : OnePoint K)

theorem powEqImage [DecidableEq (OnePoint K)] {M : FiniteMassSubmoduleSystem.{0} K} (w : OnePoint K → OneCoordFiltration M) (e : ℕ) :
    frobeniusLimit p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v) s =
      ((p : ℝ≥0) ^ e)⁻¹ • frobeniusLimit p (N.image (pNeNatDegree p e)) (fun v => w ((Frobenius.ofPerfectRing K p).up e v)) (pNeNatDegree p e s) := by
  have hq : ((p : ℝ≥0) ^ e) ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  have h := imageEqPow p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v) s e
  simp only [smul_smul, mul_inv_cancel₀ hq, one_smul] at h
  rw [h, smul_smul, inv_mul_cancel₀ hq, one_smul]

omit [Infinite K] in
theorem distLeMul_35 {M : FiniteMassSubmoduleSystem.{0} K} (x : M.F) {A Q : ℝ≥0} (hQ : Q ≠ 0) {R : ℕ} (hR : Q * A ≤ R) :
    dist x (Q⁻¹ • roundedTruncation R (Q • x.truncate A)) ≤ dist x (x.truncate A) + (Q⁻¹ : ℝ≥0) * √M.mass := by
  have hz : (Q • x.truncate A).LowStepFtopData ((R : ℝ≥0) : ℝ) :=
    ((L2Filtration.lowIteEqLeft x A).smul Q).mono (by exact_mod_cast hR)
  have hr : dist (Q • x.truncate A) (roundedTruncation R (Q • x.truncate A)) ≤ √M.mass := by
    simpa [roundedTruncation, hz.lamIdentity_2, FiniteMassSubmoduleSystem.matrixEqRange] using L2Filtration.distLeMul (θ := 0) one_pos (Q • x.truncate A)
  have hd : dist (x.truncate A) (Q⁻¹ • roundedTruncation R (Q • x.truncate A)) =
      ((Q⁻¹ : ℝ≥0) : ℝ) * dist (Q • x.truncate A) (roundedTruncation R (Q • x.truncate A)) := by
    rw [← RadialMetricAction.distIdentity, smul_smul, inv_mul_cancel₀ hQ, one_smul]
  calc _ ≤ dist x (x.truncate A) + dist (x.truncate A) (Q⁻¹ • roundedTruncation R (Q • x.truncate A)) := dist_triangle _ _ _
    _ ≤ _ := by rw [hd]; gcongr

omit [Infinite K] in
theorem lowTopLeIff {M : FiniteMassSubmoduleSystem.{0} K} {x : M.F} {R : ℕ} (h : IsIntegerStepWithin x R) : x.LowStepFtopData (R : ℝ≥0) := by
  obtain ⟨hc, hlo, hhi⟩ := h
  refine ⟨fun a ha => top_unique ?_, fun a ha => le_bot_iff.1 ?_⟩
  · rw [← hlo]
    exact x.anti (by simpa using ha)
  · have h1 : (R : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by simpa using ha)
    rw [hc a, ← hhi]
    exact x.anti (by exact_mod_cast (show (R : ℤ) + 1 ≤ ⌈a⌉ by omega))

variable {I : Type} {𝒰 : Ultrafilter I} {M : I → FiniteMassSubmoduleSystem.{0} K} {M' : FiniteMassSubmoduleSystem.{0} K} {U : FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct 𝒰 M M'}
  {w : OnePoint K → ∀ i, (M i).F} {y : OnePoint K → OneCoordFiltration M'} {R : ℕ}

theorem intStepIffGt (hw : ∀ v ∈ N, ∀ i, IsIntegerStepWithin (w v i) R) (hy : ∀ v ∈ N, StepIciData U (w v) (y v)) :
    StepIciData U (fun i => frobeniusLimit p N (fun v => w v i) s) (frobeniusLimit p N y s) := by
  have hyR : ∀ v ∈ N, IsIntegerStepWithin (y v) R := fun v hvImpl => (hy v hvImpl).mulGeValuation (hw v hvImpl)
  have e1 : ∀ i, frobeniusLimit p N (fun v => w v i) s = onePointData N (fun v => w v i) R s :=
    fun i => rangeConditionDataEq p N _ s fun v hvImpl => hw v hvImpl i
  refine stepIff_2 fun a => ?_
  simp only [e1, rangeConditionDataEq p N y s hyR]
  refine idealInclusionEqStep (D := fun i => dataOfPoints N (fun v => w v i) R) (D' := dataOfPoints N y R) (fun _ => rfl) (fun _ => rfl)
    (fun v b => ?_) (valueNeZero_4 s) a
  have hvImpl := (N.equivFin.symm v).2
  have e2 : ∀ i, roundedTruncation R (w (N.equivFin.symm v).1 i) = w _ i := fun i => (hw _ hvImpl i).zIdentity
  show (U.idealInclusion fun i => (roundedTruncation R (w (N.equivFin.symm v).1 i)).step b) = (roundedTruncation R (y (N.equivFin.symm v).1)).step b
  simp only [e2, (hyR _ hvImpl).zIdentity]
  exact (hy _ hvImpl).idealInclusionEqIio (hw _ hvImpl) b

theorem powGt_19 (hw : ∀ v ∈ N, ∀ i, IsIntegerStepWithin (w v i) R) (hy : ∀ v ∈ N, StepIciData U (w v) (y v)) (e : ℕ) :
    StepIciData U (fun i => frobeniusLimit p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v i) s)
      (frobeniusLimit p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • y v) s) := by
  classical
  simp only [powEqImage]
  refine StepIciData.smul ?_ (inv_ne_zero (pow_ne_zero _ (NeZero.ne _)))
  refine intStepIffGt p _ _ (w := fun v => w ((Frobenius.ofPerfectRing K p).up e v)) (R := R)
    (Finset.forall_mem_image.2 fun u hu => by simpa [Frobenius.sIdentity_5] using hw u hu)
    (Finset.forall_mem_image.2 fun u hu => by simpa [Frobenius.sIdentity_5] using hy u hu)

omit [Infinite K] [CharP K p] [PerfectRing K p] in
theorem tendstoIdentity {C : ℝ} (hC : ∀ i, (M i).mass ≤ C) {x : OnePoint K → ∀ i, (M i).F} (hx : ∀ v ∈ N, FilterDistCondition 𝒰 (x v))
    {ε : ℝ} (hε : 0 < ε) : ∃ (e R : ℕ) (w : OnePoint K → ∀ i, (M i).F), (∀ v i, IsIntegerStepWithin (w v i) R) ∧
      ∀ᶠ i in (𝒰 : Filter I), ∀ v ∈ N, dist (x v i) (((p : ℝ≥0) ^ e)⁻¹ • w v i) ≤ ε := by
  obtain ⟨A, hA⟩ := filterBound_2 N hx (half_pos hε)
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (√C / (ε / 2)) (by exact_mod_cast (Fact.out : p.Prime).one_lt : (1 : ℝ) < p)
  have hQ : ((p : ℝ≥0) ^ e) ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  have key : (((((p : ℝ≥0) ^ e)⁻¹ : ℝ≥0)) : ℝ) * √C ≤ ε / 2 := by
    rw [div_lt_iff₀ (half_pos hε)] at he
    rw [NNReal.coe_inv, inv_mul_le_iff₀ (by positivity)]
    push_cast
    linarith
  refine ⟨e, ⌈(p : ℝ≥0) ^ e * A⌉₊, fun v i => roundedTruncation _ (((p : ℝ≥0) ^ e) • (x v i).truncate A),
    fun v i => rangeStepIdentity _ _, ?_⟩
  filter_upwards [hA] with i hi v hvImpl
  refine (distLeMul_35 _ hQ (Nat.le_ceil _)).trans ?_
  linarith [hi v hvImpl, (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hC i)) (NNReal.coe_nonneg _)).trans key]

end ArithmeticProofFramework.ResidueGeometry.PerfectRingLaxTheory

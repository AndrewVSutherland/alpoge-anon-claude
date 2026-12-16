module

public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.MatrixBound
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.BetweenIsFiniteMeasure

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.AemeasurableMeasurableFstTheory
universe u
open RadialMetricAction L2Filtration

section One
variable {L : Type*} [CompleteRankLattice L]

theorem integrableGtNorm_2 (x : L2Filtration L) : Integrable (fun a : ℝ => ‖a‖ ^ 2) x.rankMeasure := by
  simpa [Real.norm_eq_abs, sq_abs] using (memLpInProof x).integrable_sq

theorem distEqEval (A : ℝ≥0) (x : L2Filtration L) : dist x (x.truncate A) ^ 2 = ∫ a, evalInProof_2 A a ∂x.rankMeasure := by
  simpa [evalInProof_2, Real.norm_eq_abs] using L2Filtration.distEqMax A x

theorem monoMeasurableEq {φ : ℝ → ℝ} (h : PrimesPminLogPminData φ) (x : L2Filtration L) : (comp φ h x).rankMeasure = x.rankMeasure.map φ := by
  have hφ : Measurable φ := h.mono.measurable
  simp only [L2Filtration.rankMeasure]
  rw [measureIdentity_10 φ φ h h x x, Measure.map_map measurable_fst (by fun_prop),
    Measure.map_map hφ measurable_fst]
  rfl

theorem distBound_233 {φ : ℝ → ℝ} (h : PrimesPminLogPminData φ) {K : ℝ≥0} (hK : ∀ a, |φ a| ≤ K * (1 + |a|))
    (A : ℝ≥0) (x : L2Filtration L) :
    dist (comp φ h x) ((comp φ h x).truncate (K * (1 + A))) ≤ K * dist x (x.truncate A) := by
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, distEqEval, distEqEval, monoMeasurableEq, ← integral_const_mul,
    integral_map h.mono.measurable.aemeasurable (continuousEval _).aestronglyMeasurable]
  refine integral_mono_of_nonneg (ae_of_all _ fun a => by simp only [evalInProof_2]; positivity)
    ((integrableEval (integrableGtNorm_2 x) A).const_mul _) (ae_of_all _ fun a => ?_)
  simp only [evalInProof_2, Real.norm_eq_abs, ← mul_pow]
  refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (by positivity)) 2
  push_cast
  nlinarith [hK a, mul_le_mul_of_nonneg_left (le_max_left (|a| - A) 0) K.coe_nonneg]

theorem constIff_2 {x : L2Filtration L} {R : ℝ} (h₁ : const (-R) ≤ x) (h₂ : x ≤ const R) : LowStepFtopData x R :=
  constIff.2 ⟨h₁, h₂⟩

theorem sumConst {x y : L2Filtration L} {R R' : ℝ} (hx : LowStepFtopData x R) (hy : LowStepFtopData y R') :
    LowStepFtopData (x ⊞₂ y) (R + R') := by
  obtain ⟨hx₁, hx₂⟩ := constIff.1 hx
  obtain ⟨hy₁, hy₂⟩ := constIff.1 hy
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · refine top_unique ((le_of_eq ?_).trans (boxInclusion (L := L) hx₁ hy₁ a))
    rw [constEqNatAbs, natAbsEqStep, constEqTop_2 (by linarith)]
  · refine le_bot_iff.1 ((boxInclusion (L := L) hx₂ hy₂ a).trans (le_of_eq ?_))
    rw [constEqNatAbs, natAbsEqStep, constEqBot_3 (by linarith)]

end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteRankLattice (L i)] {x y : ∀ i, L2Filtration (L i)}

def FilterDistCondition (𝒰 : Ultrafilter I) (x : ∀ i, L2Filtration (L i)) : Prop :=
  ∀ ε > 0, ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).truncate A) ≤ ε

namespace FilterDistCondition

theorem lowLeRfl {R : ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), LowStepFtopData (x i) R) : FilterDistCondition 𝒰 x := by
  intro ε hε
  refine ⟨R.toNNReal, h.mono fun i hi => ?_⟩
  rw [(hi.mono (Real.le_coe_toNNReal R)).lamIdentity_2, dist_self]
  exact hε.le

theorem rootFilter (h : ∀ ε > 0, ∃ y, FilterDistCondition 𝒰 y ∧ ∀ᶠ i in (𝒰 : Filter I), dist (x i) (y i) ≤ ε) :
    FilterDistCondition 𝒰 x := by
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := h (ε / 3) (by positivity)
  obtain ⟨A, hA⟩ := hy (ε / 3) (by positivity)
  refine ⟨A, (hxy.and hA).mono fun i ⟨h₁, h₂⟩ => ?_⟩
  have h₃ : dist ((y i).truncate A) ((x i).truncate A) ≤ dist (x i) (y i) := by
    simpa [dist_comm] using (lipschitzWithGtLam (L := L i) A).dist_le_mul (y i) (x i)
  linarith [dist_triangle4 (x i) (y i) ((y i).truncate A) ((x i).truncate A)]

theorem congr (hx : FilterDistCondition 𝒰 x) (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : FilterDistCondition 𝒰 y := by
  intro ε hε
  obtain ⟨A, hA⟩ := hx ε hε
  exact ⟨A, (hA.and h).mono fun i ⟨h₁, h₂⟩ => h₂ ▸ h₁⟩

theorem valuationToNNRealCoe {L' : I → Type u} [∀ i, CompleteRankLattice (L' i)] {x' : ∀ i, L2Filtration (L' i)} (hx : FilterDistCondition 𝒰 x)
    (h : ∀ᶠ i in (𝒰 : Filter I), (x' i).rankMeasure = (x i).rankMeasure) : FilterDistCondition 𝒰 x' := by
  intro ε hε
  obtain ⟨A, hA⟩ := hx ε hε
  refine ⟨A, (hA.and h).mono fun i ⟨h₁, h₂⟩ => Eq.trans_le ?_ h₁⟩
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, distEqEval, distEqEval, h₂]

theorem boxLimIdentity {μ : Measure ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), (x i).rankMeasure = μ) : FilterDistCondition 𝒰 x := by
  obtain ⟨i₀, hi₀⟩ := h.exists
  have hc : FilterDistCondition 𝒰 (L := fun _ => L i₀) fun _ => x i₀ := by
    intro ε hε
    obtain ⟨n, hn⟩ := ((tendsto_order.1 (tendstoGtDist_2 (x i₀))).2 ε hε).exists
    exact ⟨n, Eventually.of_forall fun _ => by simpa using hn.le⟩
  exact valuationToNNRealCoe hc (h.mono fun i hi => hi.trans hi₀.symm)

theorem polynomialNeNum {ι : Type*} (s : Finset ι) {z : ι → ∀ i, L2Filtration (L i)}
    (h : ∀ k ∈ s, FilterDistCondition 𝒰 (z k)) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), ∀ k ∈ s, dist (z k i) ((z k i).truncate A) ≤ ε := by
  choose! A hA using fun k hk => h k hk (ε / 2) (half_pos hε)
  refine ⟨s.sup A, (eventually_all_finset s).2 fun k hk => (hA k hk).mono fun i hi => ?_⟩
  linarith [distBound_80 (z k i) (Finset.le_sup (f := A) hk)]

theorem evalEqZero (hx : FilterDistCondition 𝒰 x) (hy : FilterDistCondition 𝒰 y) {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I),
    dist (x i) ((x i).truncate A) ≤ ε ∧ dist (y i) ((y i).truncate A) ≤ ε := by
  obtain ⟨A, hA⟩ := hx (ε / 2) (half_pos hε)
  obtain ⟨B, hB⟩ := hy (ε / 2) (half_pos hε)
  refine ⟨max A B, (hA.and hB).mono fun i ⟨h₁, h₂⟩ => ⟨?_, ?_⟩⟩
  · linarith [distBound_80 (x i) (le_max_left A B)]
  · linarith [distBound_80 (y i) (le_max_right A B)]

theorem comp (hx : FilterDistCondition 𝒰 x) {φ : ℝ → ℝ} (h : PrimesPminLogPminData φ) : FilterDistCondition 𝒰 fun i => (x i).comp φ h := by
  obtain ⟨C, hC⟩ := h.rankLePow
  set K : ℝ≥0 := C.toNNReal
  have hK : ∀ a, |φ a| ≤ K * (1 + |a|) := fun a =>
    (hC a).trans (by gcongr; exact Real.le_coe_toNNReal C)
  intro ε hε
  obtain ⟨A, hA⟩ := hx (ε / (K + 1)) (by positivity)
  refine ⟨K * (1 + A), hA.mono fun i hi => (distBound_233 h hK A (x i)).trans ?_⟩
  have hq : ε / (K + 1) * (K + 1) = ε := div_mul_cancel₀ ε (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hi K.coe_nonneg,
    div_nonneg hε.le (by positivity : (0 : ℝ) ≤ K + 1)]

theorem box (hx : FilterDistCondition 𝒰 x) (hy : FilterDistCondition 𝒰 y) : FilterDistCondition 𝒰 fun i => x i ⊞₂ y i := by
  refine rootFilter fun ε hε => ?_
  obtain ⟨A, hA⟩ := evalEqZero hx hy (half_pos hε)
  refine ⟨fun i => (x i).truncate A ⊞₂ (y i).truncate A,
    lowLeRfl (R := A + A) (Eventually.of_forall fun i =>
      sumConst (lowIteEqLeft _ _) (lowIteEqLeft _ _)),
    hA.mono fun i ⟨h₁, h₂⟩ => (distBound _ _ _ _).trans (by linarith)⟩

end FilterDistCondition
end ArithmeticProofFramework.AemeasurableMeasurableFstTheory

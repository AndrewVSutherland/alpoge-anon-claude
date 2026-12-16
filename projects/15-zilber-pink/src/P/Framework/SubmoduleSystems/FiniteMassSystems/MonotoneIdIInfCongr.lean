module

public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Isomorphic
public import P.Framework.GaussianModels.StepRankIntegrals.StepGt

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.AemeasurableMeasurableFstTheory
universe u
open RadialMetricAction L2Filtration

section One
variable {L : Type*} [CompleteRankLattice L]

theorem integralEqMeasure (x : L2Filtration L) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ a, f a ∂x.rankMeasure = ∫ p, f p.1 ∂jointRankMeasure x x := by
  rw [← L2Filtration.map_fst_jointRankMeasure x x, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]

theorem monotoneId : PrimesPminLogPminData id :=
  ⟨monotone_id, 1, fun a => by simp⟩

theorem mulGt_9 (t : ℝ≥0) : PrimesPminLogPminData fun a => t * a :=
  ⟨fun _ _ h => mul_le_mul_of_nonneg_left h t.2, t, fun a => by
    rw [abs_mul, NNReal.abs_eq]
    gcongr
    linarith⟩

theorem maxGt_4 (A : ℝ≥0) : PrimesPminLogPminData fun a => max (-A) (min A a) :=
  ⟨fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h), A, fun a =>
    (abs_le.2 ⟨le_max_left _ _, max_le (by linarith [A.2]) (min_le_left _ _)⟩).trans
      (le_mul_of_one_le_right A.2 (by linarith [abs_nonneg a]))⟩

theorem distEqMeasure_2 {φ : ℝ → ℝ} (h : PrimesPminLogPminData φ) (x y : L2Filtration L) :
    dist (comp φ h x) y ^ 2 = ∫ p, (φ p.1 - p.2) ^ 2 ∂jointRankMeasure x y := by
  have hφ : Measurable φ := h.mono.measurable
  have e := L2Filtration.measureIdentity_10 φ id h monotoneId x y
  simp only [L2Filtration.monotoneIdEqX, id_eq] at e
  rw [L2Filtration.dist_sq_eq_integral_sq_sub, e, integral_map (by fun_prop) (by fun_prop)]

theorem distLeMul_22 (x : L2Filtration L) (c d : ℝ) :
    dist (x.shift c) (x.shift d) ≤ |c - d| * √(totalRank L) := by
  refine L2Filtration.distLeMul_4 (abs_nonneg _) ?_ ?_ <;> intro a <;>
    simp only [L2Filtration.natAbsEqStep] <;> apply x.anti <;>
    linarith [le_abs_self (c - d), neg_abs_le (c - d)]

theorem powEqMatrix_4 (x y : L2Filtration L) : radius (x ⊞₂ y) ^ 2 = conePairing (x ⊞₂ y) x + conePairing (x ⊞₂ y) y := by
  have h1 := integrableOnEqIoi x (x ⊞₂ y)
  have h2 := integrableOnEqIoi y (y ⊞₂ x)
  rw [distIdentity_4] at h1 h2
  rw [boxMidIdentityEq] at h2
  linarith [matrixIdentity (x ⊞₂ y) x, matrixIdentity (x ⊞₂ y) y]
end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteRankLattice (L i)] {N : Type u} [CompleteRankLattice N]
  {U : CompleteRankLattice.UltrafilterSubmoduleSystemProduct 𝒰 L N} {x y : ∀ i, L2Filtration (L i)} {z w : L2Filtration N}

namespace StepIciData

theorem tendstoGtIntegral_3 (hx : StepIciData U x z) {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ a, |f a| ≤ C * (1 + a ^ 2)) :
    Tendsto (fun i => ∫ a, f a ∂(x i).rankMeasure) 𝒰 (𝓝 (∫ a, f a ∂z.rankMeasure)) := by
  simp only [integralEqMeasure _ hf]
  exact hx.tendstoGtIntegral hx (f := fun p => f p.1) (hf.comp continuous_fst) (C := C) fun p => by
    nlinarith [hC p.1, (abs_nonneg _).trans (hC 0), sq_nonneg p.2]

theorem tendstoGtLim (hx : StepIciData U x z) (hy : StepIciData U y w) :
    Tendsto (fun i => conePairing (x i) (y i)) 𝒰 (𝓝 (conePairing z w)) := by
  simp only [L2Filtration.lowIdentity]
  exact hx.tendstoGtIntegral hy (f := fun p => p.1 * p.2) (by fun_prop) (C := 1) fun p => by
    rw [abs_mul]; nlinarith [abs_mul_abs_self p.1, abs_mul_abs_self p.2, sq_nonneg (|p.1| - |p.2|)]

theorem tendstoGtLam (hx : StepIciData U x z) : Tendsto (fun i => radius (x i)) 𝒰 (𝓝 (radius z)) := by
  simpa only [matrixEqPow, Real.sqrt_sq (valueNonneg _)] using (hx.tendstoGtLim hx).sqrt

theorem tendstoGtDist (hx : StepIciData U x z) (hy : StepIciData U y w) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist z w)) := by
  simpa only [← integrableOnEqIoi, Real.sqrt_sq dist_nonneg] using (((hx.tendstoGtLam.pow 2).add
    (hy.tendstoGtLam.pow 2)).sub ((hx.tendstoGtLim hy).const_mul 2)).sqrt

theorem tendstoGtLim_2 (hx : StepIciData U x z) : Tendsto (fun i => (x i).firstMoment) 𝒰 (𝓝 z.firstMoment) := by
  simp only [L2Filtration.firstMoment]
  exact hx.tendstoGtIntegral_3 (f := fun a => a) continuous_id (C := 1) fun a => by
    nlinarith [abs_mul_abs_self a, sq_nonneg (|a| - 1)]

theorem congr (hx : StepIciData U x z) (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : StepIciData U y z := by
  have hc : clsStep U x = clsStep U y :=
    funext fun b => U.clsIdentity (h.mono fun i hi => congrArg (·.step b) hi)
  exact ⟨hx.lamGt.congr h, fun a => by rw [hx.step a, iioClsStep, iioClsStep, hc]⟩

theorem zXCondition_6 (hx : FilterDistCondition 𝒰 x) (h : ∀ a, clsStep U x a = z.step a) : StepIciData U x z :=
  ⟨hx, fun a => by rw [z.left a, iioClsStep]; simp only [h]⟩

theorem evalBoundInProof_4 (hx : StepIciData U x z) (h : Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 0)) :
    StepIciData U y z := by
  have hy : FilterDistCondition 𝒰 y := FilterDistCondition.rootFilter fun ε hε =>
    ⟨x, hx.lamGt, (h.eventually (ge_mem_nhds hε)).mono fun i hi => by rwa [dist_comm]⟩
  obtain ⟨v, hvImpl⟩ := existsIntMeasurable U hy
  have e : dist z v = 0 := tendsto_nhds_unique (hx.tendstoGtDist hvImpl) h
  rwa [dist_eq_zero.1 e]

theorem adjoinEqTop (U : CompleteRankLattice.UltrafilterSubmoduleSystemProduct 𝒰 L N) (S : ∀ i, L i) :
    StepIciData U (fun i => ofLatticeElement (S i)) (ofLatticeElement (U.cls S)) := by
  refine zXCondition_6 (FilterDistCondition.lowLeRfl (R := 1) (.of_forall fun i => ?_)) fun a => ?_
  · refine constIff_2 ?_ ?_ <;> intro a <;> simp only [L2Filtration.constEqBot, L2Filtration.stepEqBot_2] <;>
      split_ifs <;> simp <;> linarith
  simp only [clsStep, L2Filtration.stepEqBot_2]
  split_ifs <;> first | exact U.idealInclusionEqTop | exact U.clsEqBot | rfl

theorem const (U : CompleteRankLattice.UltrafilterSubmoduleSystemProduct 𝒰 L N) (c : ℝ) : StepIciData U (fun _ => const c) (const c) := by
  refine zXCondition_6 (FilterDistCondition.lowLeRfl (R := |c|) (.of_forall fun i => ?_)) fun a => ?_
  · refine constIff_2 ?_ ?_ <;> intro a <;> simp only [L2Filtration.constEqBot] <;> split_ifs <;>
      simp <;> linarith [neg_abs_le c, le_abs_self c]
  simp only [clsStep, L2Filtration.constEqBot]
  split_ifs <;> first | exact U.idealInclusionEqTop | exact U.clsEqBot

theorem box (hx : StepIciData U x z) (hy : StepIciData U y w) : StepIciData U (fun i => x i ⊞₂ y i) (z ⊞₂ w) := by
  obtain ⟨v, hvImpl⟩ := existsIntMeasurable U (hx.lamGt.box hy.lamGt)
  have e1 : radius v ^ 2 = radius (z ⊞₂ w) ^ 2 := tendsto_nhds_unique (hvImpl.tendstoGtLam.pow 2) (by
    simpa only [powEqMatrix] using
      ((hx.tendstoGtLam.pow 2).add (hy.tendstoGtLam.pow 2)).add ((hx.tendstoGtLim hy).const_mul 2))
  have e2 : conePairing v z + conePairing v w = radius v ^ 2 :=
    tendsto_nhds_unique ((hvImpl.tendstoGtLim hx).add (hvImpl.tendstoGtLim hy))
      (Tendsto.congr (fun i => powEqMatrix_4 (x i) (y i)) (hvImpl.tendstoGtLam.pow 2))
  have hn := (pow_left_inj₀ (valueNonneg v) (valueNonneg _) two_ne_zero).1 e1
  exact (wIdentity hn.le (e1.symm.trans e2.symm).le) ▸ hvImpl

theorem comp (hx : StepIciData U x z) {φ : ℝ → ℝ} (h : PrimesPminLogPminData φ) (hc : Continuous φ) :
    StepIciData U (fun i => (x i).comp φ h) (z.comp φ h) := by
  obtain ⟨v, hvImpl⟩ := existsIntMeasurable U (hx.lamGt.comp h)
  obtain ⟨K, hK⟩ := h.rankLePow
  have hb : ∀ p : ℝ × ℝ, |(φ p.1 - p.2) ^ 2| ≤ (4 * K ^ 2 + 2) * (1 + p.1 ^ 2 + p.2 ^ 2) :=
      fun p => by
    have := sq_le_sq' (abs_le.1 (hK p.1)).1 (abs_le.1 (hK p.1)).2
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (φ p.1 + p.2), mul_nonneg (sq_nonneg K) (sq_nonneg (|p.1| - 1)),
      abs_mul_abs_self p.1, mul_nonneg (sq_nonneg K) (sq_nonneg p.2), sq_nonneg p.1]
  have lim := hx.tendstoGtIntegral hvImpl (f := fun p => (φ p.1 - p.2) ^ 2) (by fun_prop) hb
  simp only [← distEqMeasure_2 h, dist_self] at lim
  have e : dist (z.comp φ h) v ^ 2 = 0 ^ 2 := tendsto_nhds_unique lim tendsto_const_nhds
  rwa [dist_eq_zero.1 ((pow_left_inj₀ dist_nonneg le_rfl two_ne_zero).1 e)]

theorem inlConditionLeDist (hx : StepIciData U x z) (A : ℝ≥0) : StepIciData U (fun i => (x i).truncate A) (z.truncate A) := by
  simp only [L2Filtration.stepIdentityLeMaxLeftEq A (maxGt_4 A)]
  exact hx.comp (maxGt_4 A) (by fun_prop)

theorem smul (hx : StepIciData U x z) {t : I → ℝ≥0} {τ : ℝ≥0} (ht : Tendsto t 𝒰 (𝓝 τ)) :
    StepIciData U (fun i => t i • x i) (τ • z) := by
  have h1 : StepIciData U (fun i => τ • x i) (τ • z) := by
    simp only [L2Filtration.maxMinEq τ (mulGt_9 τ)]
    exact hx.comp (mulGt_9 τ) (by fun_prop)
  refine h1.evalBoundInProof_4 ?_
  have e : ∀ i, dist (τ • x i) (t i • x i) = |(τ : ℝ) - t i| * radius (x i) :=
    fun i => RadialMetricAction.dist_smul_smul_eq_abs_sub _ _ _
  simp only [e]
  simpa using
    ((tendsto_const_nhds (x := (τ : ℝ))).sub (NNReal.tendsto_coe.2 ht)).abs.mul hx.tendstoGtLam

theorem natAbsInProof (hx : StepIciData U x z) {c : I → ℝ} {γ : ℝ} (hc : Tendsto c 𝒰 (𝓝 γ)) :
    StepIciData U (fun i => (x i).shift (c i)) (z.shift γ) := by
  have h1 : StepIciData U (fun i => (x i).shift γ) (z.shift γ) := by
    simpa only [L2Filtration.constEqNatAbs] using hx.box (StepIciData.const U γ)
  refine h1.evalBoundInProof_4
    (squeeze_zero (fun i => dist_nonneg) (fun i => distLeMul_22 (x i) γ (c i)) ?_)
  simpa using ((tendsto_const_nhds (x := γ)).sub hc).abs.mul U.tendstoGtLam_4.sqrt

private theorem lamInProof_2 {M : I → Type u} [∀ i, CompleteRankLattice (M i)] {N' : Type u} [CompleteRankLattice N']
    {U' : CompleteRankLattice.UltrafilterSubmoduleSystemProduct 𝒰 M N'} {x' : ∀ i, L2Filtration (M i)} {u v : L2Filtration N'} (hvImpl : StepIciData U' x' v)
    (hm : Tendsto (fun i => (x' i).firstMoment) 𝒰 (𝓝 u.firstMoment)) (hle : ∀ a, u.step a ≤ v.step a) :
    StepIciData U' x' u := by
  have hPowEqMatrix := integralEqIffOfAeLeIntegrableGtEq hle (tendsto_nhds_unique hvImpl.tendstoGtLim_2 hm).le
  exact L2Filtration.ext (funext fun a => eq_of_le_of_not_lt (hle a) fun hlt =>
    (RealValuedLattice.strict hlt).ne (by rw [← L2Filtration.rankMeasure_Ici_eq_val_step, ← L2Filtration.rankMeasure_Ici_eq_val_step, hPowEqMatrix])) ▸ hvImpl

theorem isometryOfDistEq {L' : I → Type u} [∀ i, CompleteRankLattice (L' i)] {N' : Type u} [CompleteRankLattice N']
    (U' : CompleteRankLattice.UltrafilterSubmoduleSystemProduct 𝒰 L' N')
    (f : ∀ i, L i →o L' i) (hvImpl : ∀ i a, val (f i a) = val a) (ht : ∀ i, f i ⊤ = ⊤) (F : N →o N')
    (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤) (hF : ∀ a, F (U.cls a) = U'.cls fun i => f i (a i))
    (hx : StepIciData U x z) :
    StepIciData U' (fun i => mapRankPreserving (f i) (hvImpl i) (ht i) (x i)) (mapRankPreserving F hV hT z) := by
  obtain ⟨v, hvl⟩ :=
    existsIntMeasurable U' (hx.lamGt.valuationToNNRealCoe (Eventually.of_forall fun i => L2Filtration.stepIdentityEq _ _ _ _))
  refine hvl.lamInProof_2 (by simpa only [L2Filtration.measurableSndEq] using hx.tendstoGtLim_2) fun a => ?_
  rw [L2Filtration.stepIdentity_2, hvl.step a, hx.step a, iioClsStep]
  exact le_iInf₂ fun b hb => (F.monotone (clsStepBound U x hb)).trans_eq (hF _)

theorem keyMvPolynomial {L₀ : Type*} [CompleteRankLattice L₀] (f : ∀ i, L₀ →o L i) (hvImpl : ∀ i a, val (f i a) = val a)
    (ht : ∀ i, f i ⊤ = ⊤) (F : L₀ →o N) (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤)
    (hF : ∀ a, F a = U.cls fun i => f i a) (z : L2Filtration L₀) :
    StepIciData U (fun i => L2Filtration.mapRankPreserving (f i) (hvImpl i) (ht i) z) (L2Filtration.mapRankPreserving F hV hT z) := by
  obtain ⟨v, hvl⟩ := existsIntMeasurable U (FilterDistCondition.boxLimIdentity (μ := z.rankMeasure)
    (Eventually.of_forall fun i => L2Filtration.stepIdentityEq (f i) (hvImpl i) (ht i) z))
  refine hvl.lamInProof_2 (by simp only [L2Filtration.measurableSndEq]; exact tendsto_const_nhds) fun a => ?_
  rw [L2Filtration.stepIdentity_2, hvl.step a, iioClsStep]
  exact le_iInf₂ fun b hb => (F.monotone (z.anti (le_of_lt hb))).trans_eq (hF _)

end StepIciData
end ArithmeticProofFramework.AemeasurableMeasurableFstTheory

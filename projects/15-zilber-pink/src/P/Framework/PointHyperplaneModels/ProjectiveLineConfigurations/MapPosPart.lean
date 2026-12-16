module

public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe
public import P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData
public import P.Framework.GaussianModels.StepRankIntegrals.StepGt

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration
open RadialMetricAction RealValuedLattice
variable {L : Type*} [CompleteRankLattice L] {x x' n n' y : L2Filtration L} {S T : L}

private theorem relIdentity_96 (a b : L) : rankDistance a b = rel a b + rel b a := by
  have := RealValuedLattice.val_sup_add_val_inf a b
  simp only [RealValuedLattice.rankDistance, RealValuedLattice.rel, inf_comm b a]; linarith

theorem IsOpposite.matrixNonposMatrixIdentity_2 (hx : IsOpposite x x') (hn : IsOpposite n n') (h : PairingsCancelOnSteps n n' x) (h' : PairingsCancelOnSteps n n' x') :
    PairingsCancelOnSteps x x' n ∧ PairingsCancelOnSteps x x' n' := by
  constructor <;> refine (hx.sEqStep _).2 ?_ <;> linarith [(hn.sEqStep x).1 h,
    (hn.sEqStep x').1 h', hx.matrixNonpos n, hx.matrixNonpos n', matrixIdentity x n, matrixIdentity x n', matrixIdentity x' n,
    matrixIdentity x' n']

theorem IsOpposite.unfoldMatrixNonpos (h : IsOpposite x x') (hS : PairingsCancelAt x x' S) (hT : PairingsCancelAt x x' T) :
    PairingsCancelAt x x' (S ⊔ T) ∧ PairingsCancelAt x x' (S ⊓ T) :=
  ⟨h.supClosedInclusion.2.2.1 hS hT, h.supClosedInclusion.2.2.2.1 hS hT⟩

theorem mapInProof_2 (x x' : L2Filtration L) : PairingsCancelAt x x' ⊥ := by
  simp [PairingsCancelAt, botEqZero]

theorem IsOpposite.addEqZero_3 (h : IsOpposite x x') : x.firstMoment + x'.firstMoment = 0 := by
  rw [h.eNNRealLeBall]; ring

theorem IsOpposite.mapInProof (h : IsOpposite x x') : PairingsCancelAt x x' ⊤ := h.supClosedInclusion.2.1

theorem IsOpposite.supInProof (h : IsOpposite x x') {J : Type*} (s : Finset J) {A : J → L}
    (hA : ∀ j ∈ s, PairingsCancelAt x x' (A j)) : PairingsCancelAt x x' (s.sup A) :=
  Finset.sup_induction (mapInProof_2 x x')
    (fun _ ha _ hb => h.supClosedInclusion.2.2.1 ha hb) hA

theorem PairingsCancelAt.smul (h : PairingsCancelAt x x' S) (c : ℝ≥0) : PairingsCancelAt (c • x) (c • x') S := by
  simp_all [PairingsCancelAt, matrixIdentity_2, ← mul_add]

theorem IsOpposite.yIdentity_14 (h : IsOpposite x x') (h' : IsOpposite x y) (hy : PairingsCancelOnSteps x x' y) : y = x' :=
  h.equivEqZero hy h.constSmulConst
    ((h'.symm : y ⊞₂ x = 0).trans (Eq.symm h.symm))

theorem IsOpposite.stepIdentity_11 (h : IsOpposite x x') {a b : ℝ} (hab : 0 < a + b) : x.step a ⊓ x'.step b = ⊥ := by
  refine disjoint_iff.1 ((h.isComplMemIoi a).disjoint.mono_right ?_)
  exact le_biSup _ (mem_Ioi.2 (by linarith))

theorem leOrGtConstIdentity (h : ∀ a b, 0 < a + b → x.step a ⊓ x'.step b = ⊥)
    (hm : 0 ≤ x.firstMoment + x'.firstMoment) : IsOpposite x x' := by
  refine zIdentity_6 (fun a b => ?_) (by rwa [valueEqZero_6])
  rw [stepEqBot]; split_ifs with hab
  exacts [le_top, (h a b (not_le.1 hab)).le]

theorem IsOpposite.natAbsInProof (h : IsOpposite x x') (c : ℝ) : IsOpposite (x.shift c) (x'.shift (-c)) := by
  refine leOrGtConstIdentity (fun a b hab => ?_) ?_
  · simp only [natAbsEqStep, sub_neg_eq_add]; exact h.stepIdentity_11 (by linarith)
  · rw [natAbsEqAdd, natAbsEqAdd]; linarith [h.addEqZero_3]

theorem IsOpposite.distIdentity_11 (hx : IsOpposite x x') (hn : IsOpposite n n') (h : PairingsCancelOnSteps n n' x') (h' : PairingsCancelOnSteps x x' n) :
    dist x' n' = dist x n := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, integrableOnEqIoi x' n', integrableOnEqIoi x n, (matrixIdentity_21 hx).1,
    (matrixIdentity_21 hn).1]
  linarith [(hn.sEqStep x').1 h, (hx.sEqStep n).1 h', matrixIdentity x' n, matrixIdentity n x]

theorem mulIdentity_66 {c : ℝ≥0} (hc : c ≠ 0) (A : ℝ≥0) (x : L2Filtration L) :
    (c • x).truncate (c * A) = c • x.truncate A := by
  refine L2Filtration.ext (funext fun a => ?_)
  simp only [stepIdentity, stepBoundInProof hc, NNReal.coe_mul, div_le_iff₀ (NNReal.coe_pos.2 hc.bot_lt),
    neg_mul, mul_comm (A : ℝ)]

private theorem measureEqStep_8 (x y : L2Filtration L) :
    ∫ p, |p.1 - p.2| ∂jointRankMeasure x y = ∫ a, rankDistance (x.step a) (y.step a) := by
  have hyx := maxEqRel y x
  rw [measureIdentity_8 x y, integral_map measurable_swap.aemeasurable (by fun_prop)] at hyx
  simp only [← max_zero_add_max_neg_zero_eq_abs_self, neg_sub, relIdentity_96]
  rw [integral_add (integrableGtRel_2 x y) (integrableGtRel_2 y x), ← maxEqRel,
    ← hyx]
  exact integral_add ((integrableGt_2 x y).sub (integrableGtMeasure_2 x y)).pos_part
    ((integrableGtMeasure_2 x y).sub (integrableGt_2 x y)).pos_part

theorem distLeMul_82 {R η : ℝ} (hR : 0 ≤ R) (hx : LowStepFtopData x R) (hy : LowStepFtopData y R)
    (h : ∀ a, rankDistance (x.step a) (y.step a) ≤ η) : dist x y ≤ 2 * R * √η := by
  have hη : 0 ≤ η := (valueNonneg_8 _ _).trans (h 0)
  have hd1Impl : ∀ a, a ∉ Ioc (-R) R → rankDistance (x.step a) (y.step a) = 0 := fun a ha => by
    rw [mem_Ioc, not_and_or, not_lt, not_le] at ha
    rcases ha with h | h
    · simp [hx.low a h, hy.low a h, RealValuedLattice.rankDistance]
    · simp [hx.high a h, hy.high a h, RealValuedLattice.rankDistance]
  have hI : ∫ a, rankDistance (x.step a) (y.step a) ≤ 2 * R * η := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hd1Impl]
    refine (Real.le_norm_self _).trans
      ((norm_setIntegral_le_of_norm_le_const (C := η) measure_Ioc_lt_top fun a _ => ?_).trans_eq ?_)
    · exact (Real.norm_of_nonneg (valueNonneg_8 _ _)).trans_le (h a)
    · rw [Real.volume_real_Ioc_of_le (by linarith)]; ring
  have hsq := measureEqStep_8 x y ▸ (distLeMeasure hx hy).1
  rw [← sq_le_sq₀ dist_nonneg (by positivity), mul_pow, Real.sq_sqrt hη]; nlinarith

theorem distBound_77 {η : ℝ} (h : ∀ a, rankDistance (x.step a) (y.step a) ≤ η) (A : ℝ≥0) :
    dist x y ≤ dist x (x.truncate A) + dist y (y.truncate A) + 2 * A * √η := by
  have hc : dist (x.truncate A) (y.truncate A) ≤ 2 * A * √η := by
    refine distLeMul_82 A.2 (lowIteEqLeft x A) (lowIteEqLeft y A) (fun a => ?_)
    rw [stepIdentity, stepIdentity]
    split_ifs <;> first | exact h a | simpa [RealValuedLattice.rankDistance] using (valueNonneg_8 _ _).trans (h 0)
  linarith [dist_triangle4 x (x.truncate A) (y.truncate A) y, dist_comm (y.truncate A) y]

theorem distIdentity_58 {L' : Type*} [CompleteRankLattice L'] {y : L2Filtration L'} (h : x.rankMeasure = y.rankMeasure) (A : ℝ≥0) :
    dist x (x.truncate A) = dist y (y.truncate A) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, distEqMax, distEqMax, h]

private theorem continuousGtMatrix_3 (w : L2Filtration L) : Continuous fun z : L2Filtration L => conePairing z w := by
  simp only [RadialMetricAction.conePairing, RadialMetricAction.radius]
  fun_prop

private theorem valueEqZero_451 {g : ℝ → ℝ} (ae : g =ᵐ[volume] 0) {a : ℝ}
    (hg : Tendsto g (𝓝[<] a) (𝓝 (g a))) : g a = 0 := by
  by_contra hNeInProof
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (hg.eventually_ne hNeInProof)
  have h0 : volume (Ioo l a) = 0 := measure_mono_null hsub (ae_iff.1 ae)
  simp at h0; linarith [mem_Iio.1 hl]

section Map
variable {L' : Type*} [CompleteRankLattice L'] (f : L →o L') (hvImpl : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

theorem matrixIdentity_630 {V : L2Filtration L}
    (h : conePairing (mapRankPreserving f hvImpl ht V) (mapRankPreserving f hvImpl ht y) ≤ conePairing V y) (a : ℝ) :
    conePairing (ofLatticeElement (f (V.step a))) (mapRankPreserving f hvImpl ht y) = conePairing (ofLatticeElement (V.step a)) y := by
  set g : ℝ → ℝ := fun b => conePairing (ofLatticeElement (f (V.step b))) (mapRankPreserving f hvImpl ht y) - conePairing (ofLatticeElement (V.step b)) y
  have g0Impl : ∀ b, 0 ≤ g b := fun b =>
    sub_nonneg.2 (by simpa [stepIdentityApplyIteEq] using (matrixIdentity_18 f hvImpl ht (ofLatticeElement (V.step b)) y).1)
  have hA := integrableGtStep_2 (mapRankPreserving f hvImpl ht V) (mapRankPreserving f hvImpl ht y)
  have hB := integrableGtStep_2 V y
  have pushNegEnd : Integrable g :=
    (hA.sub hB).congr (ae_of_all _ fun b => by simp [g, stepIdentity_2, measurableSndEq])
  have hGEqVolume : g =ᵐ[volume] 0 := by
    refine (integral_eq_zero_iff_of_nonneg g0Impl pushNegEnd).1 (le_antisymm ?_ (integral_nonneg g0Impl))
    have := sub_nonpos.2 h
    rw [integrableEqStep (mapRankPreserving f hvImpl ht V), integrableEqStep V y, ← integral_sub hA hB] at this
    simpa [g, stepIdentity_2, measurableSndEq] using this
  have gc : Tendsto g (𝓝[<] a) (𝓝 (g a)) := by
    simpa only [Function.comp_def, stepIdentity_2, g] using
      (((continuousGtMatrix_3 _).tendsto _).comp (tendstoGtStep_3 (mapRankPreserving f hvImpl ht V) a)).sub
        (((continuousGtMatrix_3 y).tendsto _).comp (tendstoGtStep_3 V a))
  exact sub_eq_zero.1 (valueEqZero_451 hGEqVolume gc)

theorem matrixIdentity_311 {V : L2Filtration L}
    (h : conePairing (mapRankPreserving f hvImpl ht V) (mapRankPreserving f hvImpl ht y) ≤ conePairing V y)
    (hx : ∀ a, x.step a = ⊤ ∨ x.step a = ⊥ ∨ ∃ b, x.step a = V.step b) :
    conePairing (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht y) = conePairing x y := by
  rw [integrableEqStep (mapRankPreserving f hvImpl ht x), integrableEqStep x y]
  simp only [stepIdentity_2, measurableSndEq]
  congr 1; funext a; congr 1
  rcases hx a with e | e | ⟨b, e⟩
  · simp [e, ht, topIdentity_3, measurableSndEq]
  · simp [e, botIdentity_2 f hvImpl, botEqZero]
  · rw [e]; exact matrixIdentity_630 f hvImpl ht h b
end Map

end L2Filtration
end ArithmeticProofFramework

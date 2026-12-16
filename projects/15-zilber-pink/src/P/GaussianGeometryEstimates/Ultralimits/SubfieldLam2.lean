module
public import P.GaussianGeometryEstimates.Ultralimits.SubfieldLam
import P.GaussianGeometryEstimates.Ultralimits.LamIdentity
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.OfDistEqIsIsometricSMulTheory
open TransIsBigOCeilLtAddOneTheory

variable {R : UltrafilterFilterAtTopUniformOnData} {S : IndepCondition R} {T : ℕ → MetricSpaceCountablePolynomialDep S.A}

private theorem lamBound_64 {a b c : ℝ} (i : ℕ) (h : a ≤ b * c) :
    a / (S.lam i : ℝ) ^ 2 ≤ |1 / (S.lam i : ℝ)| * b * (|1 / (S.lam i : ℝ)| * c) := by
  calc a / (S.lam i : ℝ) ^ 2 ≤ b * c / (S.lam i : ℝ) ^ 2 := div_le_div_of_nonneg_right h (sq_nonneg _)
    _ = _ := by rw [lamIdentity_14, lamIdentity_14]; ring

private theorem existsValuationSubring {x : S.filterInProof_6} {y : ℕ → S.A.M.F} (h : S.InlCondition y x) :
    ∃ c : lamSubmodule_3 S, (∀ i, c.val i = (y i).shiftByNegFirstMoment) ∧ separationQuotientUltrafilter.mk c = x := by
  have e := h.tendstoGtLam.2.2
  obtain ⟨-, ⟨C, hC⟩, rfl⟩ := h
  refine ⟨⟨fun i => (y i).shiftByNegFirstMoment, C, hC.mono fun i hi => le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) hi⟩,
    fun _ => rfl, separationQuotientUltrafilter.mk_eq_mkImpl.2 (e.congr fun i => ?_)⟩
  · have d := L2Filtration.distBound_2 (matrixIdentity_7 S.A) (y i) 0
    rwa [L2Filtration.valueEqZero_42] at d
  · rw [lamIdentity_14, dist_comm]

private theorem tendstoGtMatrix_18 {x z : S.filterInProof_6} {y y'} (h : S.InlCondition y x) (h' : S.InlCondition y' z) :
    Tendsto (fun i => RadialMetricAction.conePairing (y i).shiftByNegFirstMoment (y' i).shiftByNegFirstMoment / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 (RadialMetricAction.conePairing x z)) := by
  obtain ⟨c, hc, rfl⟩ := existsValuationSubring h
  obtain ⟨c', hc', rfl⟩ := existsValuationSubring h'
  refine (separationQuotientUltrafilter.tendstoGtLim c c').congr fun i => ?_
  rw [hc, hc']; ring

variable (H : ∀ᶠ i in (R.U : Filter ℕ), (T i).ModelCondition)
include H

private theorem subfieldIdentity_30 (g : ProjectiveVarietiesImpl) (x : S.X) : subfieldInProof_6 H (g • x).1 = g • subfieldInProof_6 H x.1 := by
  obtain ⟨-, b, e⟩ := S.inlConditionRep x
  obtain ⟨-, b', e'⟩ := ((S.inlConditionRep x).valuationStrictBound g).1
  change subfieldInProof_6 H (S.filterInProof_13 g x.1) = _
  rw [e', e, subfieldEqSubmodule, subfieldEqSubmodule, subfieldIdentityEq]
  exact separationQuotientUltrafilter.mk_congrImpl (H.mono fun i hi => hi.subgroupEquiv_5 (g i) _)

private theorem distIdentity_140 (x : S.X) : dist (subfieldInProof_6 H x.1) (subfieldInProof_6 H 0) = RadialMetricAction.radius x.1 := by
  have h := S.inlConditionRep x
  have lim := h.tendstoGtLam.2.1
  obtain ⟨-, b, e⟩ := h
  rw [e] at lim ⊢
  rw [subfieldEqSubmodule, subfieldEqSubmodule_2]
  refine tendsto_nhds_unique (separationQuotientUltrafilter.tendstoGtDist _ _) (lim.congr' (H.mono fun i hi => ?_))
  simp only [submoduleInProof_208, submoduleInProof_22.algebraMapIdentity]
  rw [lamIdentity_14, hi.hDistIdentity_3]

private theorem distProj (x : S.filterInProof_6) : IsCompleteCAT0.IsGeodesicallyConcave (lamInProof_26 x : subfieldInProof_3 S T → ℝ) := by
  intro p q t ht
  obtain ⟨y, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 x
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 p
  obtain ⟨q, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 q
  obtain ⟨z, hz⟩ := separationQuotientUltrafilter.distBound_37 p q ht
  rw [separationQuotientUltrafilter.pIdentitySurjectiveEq p q z ht hz]
  refine le_of_tendsto_of_tendsto (((tendstoGtLam_12 H y p).const_mul _).add ((tendstoGtLam_12 H y q).const_mul _))
    (tendstoGtLam_12 H y z) (H.mono fun i hi => ?_)
  dsimp only
  rw [hz, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (hi.distSubZero _ _ _ t ht) (sq_nonneg _)

private theorem lamEqZero (x : S.filterInProof_6) : lamInProof_26 x (subfieldInProof_6 H 0) = 0 := by
  obtain ⟨y, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 x
  rw [subfieldEqSubmodule_2]
  exact tendsto_nhds_unique (tendstoGtLam_12 H y submoduleInProof_22.algebraMapIdentity)
    (tendsto_const_nhds.congr' (H.mono fun i hi => by simp [submoduleInProof_22.algebraMapIdentity, hi.valueEqZero_54]))

private theorem tendstoLimUnderEqGe (t : ℝ≥0) (x : S.filterInProof_6) (p : subfieldInProof_3 S T) : lamInProof_26 (t • x) p = t * lamInProof_26 x p := by
  obtain ⟨y, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 x
  obtain ⟨q, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 p
  rw [separationQuotientUltrafilter.subfieldIdentityEq]
  refine tendsto_nhds_unique (tendstoGtLam_12 H _ q)
    (((tendstoGtLam_12 H y q).const_mul (t : ℝ)).congr' (H.mono fun i hi => ?_))
  simp only [separationQuotientUltrafilter.distTendstoNhdsUnique, hi.natAbsEqMul, mul_div_assoc]

private theorem lamIdentity_55 (g : ProjectiveVarietiesImpl) (x : S.X) (p : subfieldInProof_3 S T) : lamInProof_26 (g • x).1 (g • p) = lamInProof_26 x.1 p := by
  obtain ⟨-, b, e⟩ := S.inlConditionRep x
  obtain ⟨-, b', e'⟩ := ((S.inlConditionRep x).valuationStrictBound g).1
  obtain ⟨q, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 p
  change lamInProof_26 (S.filterInProof_13 g x.1) _ = _
  rw [e', e, subfieldIdentityEq]
  exact tendsto_nhds_unique (tendstoGtLam_12 H _ _)
    ((tendstoGtLam_12 H _ q).congr' (H.mono fun i hi => congrArg (· / _) (hi.subgroupEquiv_6 (g i) _ _).symm))

private theorem lamLeDist (x z : S.filterInProof_6) (p q : subfieldInProof_3 S T) :
    (lamInProof_26 x p - lamInProof_26 z p) - (lamInProof_26 x q - lamInProof_26 z q) ≤ dist x z * dist p q := by
  obtain ⟨y, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 x
  obtain ⟨y', rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 z
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 p
  obtain ⟨q, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 q
  refine le_of_tendsto_of_tendsto
    (((tendstoGtLam_12 H y p).sub (tendstoGtLam_12 H y' p)).sub ((tendstoGtLam_12 H y q).sub (tendstoGtLam_12 H y' q)))
    ((separationQuotientUltrafilter.tendstoGtDist y y').mul (separationQuotientUltrafilter.tendstoGtDist p q)) (H.mono fun i hi => ?_)
  dsimp only
  rw [← sub_div, ← sub_div, ← sub_div]
  exact lamBound_64 i (hi.subLeDist_3 _ _ _ _)

private theorem matrixLeLam_2 (x z : S.X) : RadialMetricAction.conePairing x.1 z.1 ≤ lamInProof_26 x.1 (subfieldInProof_6 H z.1) := by
  have hx := S.inlConditionRep x
  have hz := S.inlConditionRep z
  have lim := tendstoGtMatrix_18 hx hz
  obtain ⟨-, b, e⟩ := hx
  obtain ⟨-, b', e'⟩ := hz
  rw [e, e'] at lim ⊢
  rw [subfieldEqSubmodule]
  exact le_of_tendsto_of_tendsto lim (tendstoGtLam_12 H _ _)
    (H.mono fun i hi => div_le_div_of_nonneg_right (hi.matrixBound_9 _ _) (sq_nonneg _))

private theorem distBound_124 (x : S.filterInProof_6) (p : subfieldInProof_3 S T) :
    dist p (subfieldInProof_6 H x) ^ 2 ≤ dist p (subfieldInProof_6 H 0) ^ 2 + RadialMetricAction.radius x ^ 2 - 2 * lamInProof_26 x p := by
  obtain ⟨y, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 x
  obtain ⟨q, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 p
  rw [subfieldEqSubmodule, subfieldEqSubmodule_2]
  refine le_of_tendsto_of_tendsto ((separationQuotientUltrafilter.tendstoGtDist q (submoduleInProof_208 H y)).pow 2)
    ((((separationQuotientUltrafilter.tendstoGtDist q submoduleInProof_22.algebraMapIdentity).pow 2).add ((separationQuotientUltrafilter.tendstoGtLam y).pow 2)).sub
      ((tendstoGtLam_12 H y q).const_mul 2)) (H.mono fun i hi => ?_)
  have h := div_le_div_of_nonneg_right (hi.hDistBound_4 (y.val i) (q.val i)) (sq_nonneg (S.lam i : ℝ))
  have e : ∀ a : ℝ, (|1 / (S.lam i : ℝ)| * a) ^ 2 = a ^ 2 / (S.lam i : ℝ) ^ 2 := fun a => by
    rw [lamIdentity_14]; ring
  simp only [submoduleInProof_208, submoduleInProof_22.algebraMapIdentity, e]
  rwa [sub_div, add_div, mul_div_assoc] at h

theorem subfieldLam_2 : (subfieldLam H).ModelCondition where
  subgroupEquiv_5 g x := subfieldIdentity_30 H g x
  hDistBound x z := by
    have h := (subfieldIdentity_4 H).choose_spec.1.dist_le_mul x.1 z.1
    rwa [NNReal.coe_one, one_mul] at h
  hDistIdentity_3 x := distIdentity_140 H x
  distSubZero x := distProj H x.1
  valueEqZero_54 x := lamEqZero H x.1
  natAbsEqMul t x p := tendstoLimUnderEqGe H t x.1 p
  subgroupEquiv_6 g x p := lamIdentity_55 H g x p
  subLeDist_3 x z p q := lamLeDist H x.1 z.1 p q
  matrixBound_9 x z := matrixLeLam_2 H x z
  hDistBound_4 x p := distBound_124 H x.1 p

end ArithmeticProofFramework.Ultralimits.OfDistEqIsIsometricSMulTheory

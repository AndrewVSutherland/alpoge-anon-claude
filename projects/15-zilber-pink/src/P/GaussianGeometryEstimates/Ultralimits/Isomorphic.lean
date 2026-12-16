module

public import P.GaussianGeometryEstimates.Ultralimits.Dense
public import P.GaussianGeometryEstimates.Ultralimits.DistLePow
import P.GaussianGeometryEstimates.Ultralimits.LamIdentity

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits

open RadialMetricAction
namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R)
abbrev TorCondition := ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F
def CondSuccCondition (w w' : S.TorCondition) : Prop := (fun p => dist (w p) (w' p)) =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ)
variable {S} {x z : S.X} {w w' w'' : S.TorCondition}

private theorem filterPrimesIdentity_3 (c : ℝ) : (fun _ => c) =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ) := by
  exact isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp
    ((TransIsBigOCeilLtAddOneTheory.tendstoGtLam_2 S).comp R.tendstoFilterPrimes)))
private theorem tendstoGtDist_6 {e : ℕ × Nat.Primes → ℝ} (he : e =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ))
    (h : ∀ᶠ p in R.filterPrimes, dist (w p) (w' p) ≤ e p) : S.CondSuccCondition w w' := by
  refine (IsBigO.of_bound' (h.mono fun p hp => ?_)).trans_isLittleO he
  rw [Real.norm_of_nonneg dist_nonneg]
  exact hp.trans (Real.le_norm_self _)
private theorem tendstoGtLam_25 {a b e : ℕ × Nat.Primes → ℝ} {c : ℝ}
    (he : e =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ))
    (h : ∀ p, |a p - b p| ≤ e p) (ha : Tendsto (fun p => a p / S.lam p.1) R.filterPrimes (𝓝 c)) :
    Tendsto (fun p => b p / S.lam p.1) R.filterPrimes (𝓝 c) := by
  have hd : (fun p => a p - b p) =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ) :=
    (IsBigO.of_bound' (.of_forall fun p => (h p).trans (Real.le_norm_self _))).trans_isLittleO he
  simpa [sub_div] using ha.sub hd.tendsto_div_nhds_zero
theorem CondSuccCondition.symm (h : S.CondSuccCondition w w') : S.CondSuccCondition w' w := by
  unfold CondSuccCondition at *
  simpa only [dist_comm] using h
theorem CondSuccCondition.trans (h : S.CondSuccCondition w w') (h' : S.CondSuccCondition w' w'') : S.CondSuccCondition w w'' := by
  exact tendstoGtDist_6 (IsLittleO.add h h') (.of_forall fun p => dist_triangle _ _ _)
theorem isLittleOZeroMono (h : ∀ᶠ p in R.filterPrimes, w p = w' p) : S.CondSuccCondition w w' := by
  exact tendstoGtDist_6 (filterPrimesIdentity_3 0) (h.mono fun p hp => by simp [hp])
theorem resGt {y} (h : S.InlCondition y x.1) : S.KillingFormToSubmoduleCondition x fun p => S.A.reduceFiltration p.2 (y p.1) := by
  exact ⟨y, h, (filterPrimesIdentity_3 0).congr_left fun p => (dist_self _).symm⟩
theorem KillingFormToSubmoduleCondition.isOpenMemTarget (h : S.KillingFormToSubmoduleCondition x w) (h' : S.KillingFormToSubmoduleCondition x w') : S.CondSuccCondition w w' := by
  obtain ⟨y, hy, hn⟩ := h
  obtain ⟨y₀, h₀, hn'⟩ := h'
  have lim : Tendsto (fun i => dist (y i) (y₀ i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
    simpa only [dist_self] using InlCondition.tendstoGtDist hy h₀
  refine CondSuccCondition.trans (CondSuccCondition.symm (w := fun p => S.A.reduceFiltration p.2 (y p.1)) hn) (CondSuccCondition.trans (tendstoGtDist_6
    ((TransIsBigOCeilLtAddOneTheory.fEqFilter S lim).comp_tendsto R.tendstoFilterPrimes) (.of_forall fun p => ?_)) hn')
  simpa using (ArithmeticGaussianGeometry.distBound_3 p.2).dist_le_mul (y p.1) (y₀ p.1)
theorem KillingFormToSubmoduleCondition.congr (h : S.KillingFormToSubmoduleCondition x w) (e : S.CondSuccCondition w w') : S.KillingFormToSubmoduleCondition x w' := by
  obtain ⟨y, hy, hn⟩ := h
  exact ⟨y, hy, CondSuccCondition.trans (w := fun p => S.A.reduceFiltration p.2 (y p.1)) hn e⟩
theorem scalarColumnImageLeDist {y y' : ℕ → S.A.M.F} {ρ : ℕ → ℕ}
    (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFiniteStepGenerated (y i) ∧ S.A.IsFiniteStepGenerated (y' i) ∧ BinaryForms.IsIntegerStepWithin (y i) (ρ i) ∧
      BinaryForms.IsIntegerStepWithin (y' i) (ρ i) ∧
      1 ≤ ρ i ∧ (ρ i : ℝ) ≤ R.J i ∧ S.d.D (y i) ≤ R.J i ^ 3 ∧ S.d.D (y' i) ≤ R.J i ^ 3) :
    ∀ᶠ p in R.filterPrimes, S.A.scalarColumnImage p.2 (y p.1) (y' p.1) ≤ 1 / R.J p.1 ^ 2 ∧
      dist (S.A.reduceFiltration p.2 (y p.1 ⊞₂ y' p.1))
        (S.A.reduceFiltration p.2 (y p.1) ⊞₂ S.A.reduceFiltration p.2 (y' p.1)) ≤ 1 := by
  have hc := S.hA.nonneg
  have hTendstoFilterIdentity := (UltrafilterFilterAtTopUniformOnData.tendstoFilter (R := R)).eventually_ge_atTop (8 + 2 * S.c₀)
  refine ((R.powBoundInProof_58 _ (.of_forall fun i P => ArithmeticGaussianGeometry.scalarColumnImageNonneg P (y i) (y' i))
    ((h.and hTendstoFilterIdentity).mono fun i ⟨⟨xEqZero, closeInProof, hy, hy', h1, hρ, hD, hD'⟩, hJImpl⟩ s => ?_)).and
    (R.tendstoFilterPrimes.eventually (h.and hTendstoFilterIdentity))).mono
      fun p ⟨hp, ⟨xEqZero, closeInProof, hy, hy', _, hρ, _⟩, hJImpl⟩ => ⟨hp, ?_⟩
  · have box := S.hA.box _ _ 1 _ one_pos (by exact_mod_cast h1) xEqZero closeInProof (supportMonomialIff.2 hy)
      (supportMonomialIff.2 hy')
    have := (S.d.summableGtLog_2 one_pos xEqZero closeInProof (supportMonomialIff.2 hy)
      (supportMonomialIff.2 hy')).sum_le_tsum s fun P _ =>
        mul_nonneg (Real.log_natCast_nonneg _) (ArithmeticGaussianGeometry.scalarColumnImageNonneg P _ _)
    have := mul_le_mul_of_nonneg_left (Real.log_le_self (x := 2 * ρ i / 1) (by positivity))
      (mul_nonneg hc (Nat.cast_nonneg (ρ i)))
    have h3 := pow_nonneg (by linarith : 0 ≤ R.J i) 3
    simp only [ArakelovDegree.primesLog] at box
    beta_reduce
    simp only [mul_comm (S.A.scalarColumnImage _ _ _)]
    linarith [S.d.valueNonneg_4 (xEqZero.box closeInProof), mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (Nat.cast_nonneg _) hρ 2) hc, mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith :
      1 ≤ R.J i) (by norm_num : 2 ≤ 3)) hc, mul_le_mul_of_nonneg_right hJImpl h3]
  · refine (sq_le_one_iff₀ dist_nonneg).1 ((S.d.distLeScalarColumnImage one_pos xEqZero closeInProof (supportMonomialIff.2 hy)
      (supportMonomialIff.2 hy') p.2).1.trans ?_)
    have hcol := ArithmeticGaussianGeometry.scalarColumnImageNonneg p.2 (y p.1) (y' p.1)
    beta_reduce at hp
    rw [le_div_iff₀ (by nlinarith)] at hp
    nlinarith [mul_nonneg hcol (by linarith : 0 ≤ R.J p.1)]
private theorem filterInProof_37 {f : ℕ → ℝ} (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i := by
  obtain ⟨C, hC⟩ := h.bound
  have hJImpl := UltrafilterFilterAtTopUniformOnData.tendstoFilter (R := R)
  filter_upwards [hC,
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 10)).comp hJImpl).eventually_ge_atTop C,
    hJImpl.eventually_gt_atTop 0] with i hi hb h0
  have h1 := Real.rpow_nonneg h0.le (1 / 10 : ℝ)
  have e : R.J i ^ (9 / 10 : ℝ) * R.J i ^ (1 / 10 : ℝ) = R.J i := by
    rw [← Real.rpow_add h0]; norm_num
  replace hb : C ≤ R.J i ^ (9 / 10 : ℝ) := hb
  rw [Real.norm_of_nonneg h1] at hi
  linarith [Real.le_norm_self (f i), mul_le_mul_of_nonneg_right hb h1]
private theorem IntegralIdentityLogCondition.exceptionalLeLogHeight {y} (h : S.IntegralIdentityLogCondition y) :
    ∀ᶠ i in (R.U : Filter ℕ), S.d.D (y i) ≤ R.J i ^ 3 := by
  obtain ⟨C, hC⟩ := h.height.bound
  filter_upwards [hC, filterInProof_37 ((TransIsBigOCeilLtAddOneTheory.lamEqFilter S).const_mul_left (max C 1)),
    TransIsBigOCeilLtAddOneTheory.oneBound_6 R] with i hi hl hJImpl
  have hm := (le_mul_of_one_le_left (Nat.cast_nonneg _) (le_max_right C 1)).trans hl
  have hJ0Impl : 0 ≤ R.J i := by linarith
  rw [norm_mul, norm_pow, Real.norm_natCast, Real.norm_of_nonneg hJ0Impl] at hi
  have h0 : (0 : ℝ) ≤ S.lam i := Nat.cast_nonneg _
  nlinarith [(Real.le_norm_self (S.d.D (y i))).trans hi, le_max_left C 1, mul_nonneg h0 hJ0Impl,
    mul_nonneg (mul_nonneg h0 h0) hJ0Impl, sq_nonneg (R.J i)]
theorem KillingFormToSubmoduleCondition.box (h : S.KillingFormToSubmoduleCondition x w) (h' : S.KillingFormToSubmoduleCondition z w') : S.KillingFormToSubmoduleCondition (x ⊞ z) fun p => w p ⊞₂ w' p := by
  obtain ⟨y, hy, hn⟩ := h
  obtain ⟨y', hy', hn'⟩ := h'
  obtain ⟨ρ, lab, hρ⟩ := hy.1.range
  obtain ⟨ρ', lab', hLamBound_4⟩ := hy'.1.range
  have of_le : ∀ {u : S.A.M.F} {r r' : ℕ}, BinaryForms.IsIntegerStepWithin u r → r ≤ r' → BinaryForms.IsIntegerStepWithin u r' :=
    fun {u r r'} hu hr => ⟨hu.1, top_unique (hu.2.1 ▸ u.anti (by simpa using hr)),
      le_bot_iff.1 (hu.2.2 ▸ u.anti (by simpa using hr))⟩
  refine ⟨_, (InlCondition.box hy hy').1, tendstoGtDist_6 ((filterPrimesIdentity_3 1).add (hn.add hn'))
    ((scalarColumnImageLeDist (ρ := fun i => ρ i + ρ' i + 1) ?_).mono fun p hp =>
      (dist_triangle _ _ _).trans (add_le_add hp.2 (RadialMetricAction.distBound _ _ _ _)))⟩
  filter_upwards [filterInProof_37 ((hρ.add hLamBound_4).add (TransIsBigOCeilLtAddOneTheory.filterIdentity_5 R 1)),
    IntegralIdentityLogCondition.exceptionalLeLogHeight hy.1, IntegralIdentityLogCondition.exceptionalLeLogHeight hy'.1] with i hi hD hD'
  exact ⟨hy.1.fin i, hy'.1.fin i, of_le (lab i) (by omega), of_le (lab' i) (by omega), by omega,
    by push_cast; linarith, hD, hD'⟩
theorem KillingFormToSubmoduleCondition.smul (h : S.KillingFormToSubmoduleCondition x w) (t : ℝ≥0) : S.KillingFormToSubmoduleCondition (t • x) fun p => t • w p := by
  obtain ⟨y, hy, hn⟩ := h
  obtain ⟨y', hy', -, isOpenMemTarget, -⟩ := InlCondition.smul hy t
  exact ⟨y', hy', tendstoGtDist_6 ((filterPrimesIdentity_3 2).add (hn.const_mul_left t)) (.of_forall fun p =>
    (dist_triangle _ (S.A.reduceFiltration p.2 (t • y p.1)) _).trans (add_le_add
      (((ArithmeticGaussianGeometry.distBound_3 p.2).dist_le_mul _ _).trans (by simpa using isOpenMemTarget p.1))
      (le_of_eq (by rw [ArithmeticGaussianGeometry.resIdentity, RadialMetricAction.distIdentity]))))⟩
theorem KillingFormToSubmoduleCondition.valuationStrictBound (h : S.KillingFormToSubmoduleCondition x w) (g : ProjectiveVarietiesImpl) : S.KillingFormToSubmoduleCondition (g • x) fun p => g p.1 • w p := by
  obtain ⟨y, hy, hn⟩ := h
  refine ⟨_, (InlCondition.valuationStrictBound hy g).1, hn.congr_left fun p => ?_⟩
  simp only [GaussianGeometry.arithmeticActionLeftMulMatrix, ArithmeticGaussianGeometry.resIdentity_5]
  exact (((S.A.res p.2).isometryInProof_2 (g p.1)).dist_eq _ _).symm
theorem polynomialIdentityEqZero : S.KillingFormToSubmoduleCondition 0 fun _ => 0 := by
  have h0 : ∀ P, S.A.reduceFiltration P 0 = 0 := fun P => L2Filtration.valueEqZero_47 _ _ _
  exact ⟨fun _ => 0, repEqZero_2, (filterPrimesIdentity_3 0).congr_left fun p => by simp [h0]⟩
private theorem tendstoGtRes {y} (h : S.InlCondition y x.1) :
    Tendsto (fun p => RadialMetricAction.radius (S.A.reduceFiltration p.2 (y p.1)) / S.lam p.1) R.filterPrimes (𝓝 (idealEqLog x)) :=
  ((InlCondition.tendstoGtLam h).1.comp R.tendstoFilterPrimes).congr fun p => by
    simp only [Function.comp_apply, ArithmeticGaussianGeometry.resIdentity_3]
private theorem InlCondition.tendstoGtDist_14 {y y'} (h : S.InlCondition y x.1) (h' : S.InlCondition y' z.1) :
    Tendsto (fun p =>
    dist (S.A.reduceFiltration p.2 (y p.1)) (S.A.reduceFiltration p.2 (y' p.1)) / S.lam p.1) R.filterPrimes (𝓝 (dist x z)) := by
  obtain ⟨w, hw, hn⟩ := KillingFormToSubmoduleCondition.box (resGt h) (resGt h')
  have lim := ((((tendstoGtRes h).pow 2).const_mul 2).add (((tendstoGtRes h').pow 2).const_mul 2)).sub
    ((tendstoGtLam_25 hn (fun p => by unfold RadialMetricAction.radius; exact abs_dist_sub_le _ _ _) (tendstoGtRes hw)
    (b := fun p => RadialMetricAction.radius (S.A.reduceFiltration p.2 (y p.1) ⊞₂ S.A.reduceFiltration p.2 (y' p.1)))).pow 2) |>.sqrt
  rw [show 2 * idealEqLog x ^ 2 + 2 * idealEqLog z ^ 2 - idealEqLog (x ⊞ z) ^ 2 = dist x z ^ 2 by
    rw [MetricSpaceZeroMulActionCombClass.powEqFinrank, MetricSpaceZeroMulActionCombClass.powEqFinrank, MetricSpaceZeroMulActionCombClass.powEqFinrank, MetricSpaceZeroMulActionCombClass.hMatrixIdentity, MetricSpaceZeroMulActionCombClass.distEqSubmodule]; ring,
    Real.sqrt_sq dist_nonneg] at lim
  refine lim.congr fun p => ?_
  rw [← Real.sqrt_sq (div_nonneg dist_nonneg (Nat.cast_nonneg (S.lam p.1)))]
  simp only [div_pow, RadialMetricAction.integrableOnEqIoi, RadialMetricAction.powEqMatrix]
  ring_nf
theorem KillingFormToSubmoduleCondition.tendstoGtDist (h : S.KillingFormToSubmoduleCondition x w) (h' : S.KillingFormToSubmoduleCondition z w') :
    Tendsto (fun p => dist (w p) (w' p) / S.lam p.1) R.filterPrimes (𝓝 (dist x z)) := by
  obtain ⟨y, hy, hn⟩ := h
  obtain ⟨y', hy', hn'⟩ := h'
  refine tendstoGtLam_25 (hn.add hn') (fun p => ?_) (InlCondition.tendstoGtDist_14 hy hy')
  beta_reduce
  rw [← Real.dist_eq]
  exact dist_dist_dist_le _ _ _ _
theorem KillingFormToSubmoduleCondition.tendstoGtLam (h : S.KillingFormToSubmoduleCondition x w) :
    Tendsto (fun p => RadialMetricAction.radius (w p) / S.lam p.1) R.filterPrimes (𝓝 (idealEqLog x)) := by
  obtain ⟨y, hy, hn⟩ := h
  refine tendstoGtLam_25 hn (fun p => ?_) (tendstoGtRes hy)
  beta_reduce
  exact abs_dist_sub_le _ _ _
theorem KillingFormToSubmoduleCondition.tendstoGtLim (h : S.KillingFormToSubmoduleCondition x w) (h' : S.KillingFormToSubmoduleCondition z w') :
    Tendsto (fun p => RadialMetricAction.conePairing (w p) (w' p) / (S.lam p.1 : ℝ) ^ 2) R.filterPrimes (𝓝 (matrixInProof x z)) := by
  have lim := ((h.tendstoGtLam.pow 2).add (h'.tendstoGtLam.pow 2)).sub
    ((h.tendstoGtDist h').pow 2) |>.div_const 2
  rw [← MetricSpaceZeroMulActionCombClass.lowIdentity] at lim
  refine lim.congr fun p => ?_
  simp only [RadialMetricAction.conePairing, div_pow]
  ring
theorem KillingFormToSubmoduleCondition.isomorphicImpl (h : S.KillingFormToSubmoduleCondition x w) (h' : S.KillingFormToSubmoduleCondition z w) : x = z := by
  have lim := h.tendstoGtDist h'
  simp only [dist_self, zero_div] at lim
  exact dist_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds lim).symm
end IndepCondition

end ArithmeticProofFramework.Ultralimits

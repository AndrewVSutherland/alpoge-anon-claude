module

public import P.PrimeDigitModels.StableGLModPrimePower.HgOnePoint
public import P.PrimeDigitModels.StableGLModPrimePower.ExistsDifferentiableExp

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.OnePointIcoTheory
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {D : PrimeDigitModel W} {η l : ℝ} {G : PrimePowerFiltrationRule W j}

abbrev ValuationMvPolynomialCondition (G : PrimePowerFiltrationRule W j) (G' : PrimePowerFiltrationRule W (j + 1)) (α : ℝ≥0) : PrimePowerFiltrationRule W (j + 1) :=
  fun E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E

omit [Fact p.Prime] in
private theorem mulIdentity_113 (h : IsAdmissibleWindow p η l) {α : ℝ≥0} (hα : α ≤ 1) {k : ℕ}
    (hk : 2 * Real.exp (windowMass η) ≤ k * α)
    {γ : ℝ → ℝ≥0} (e : ∀ μ, (γ μ : ℝ) = lo η l * α * windowIndicator η l μ) (μ : ℝ) :
    (γ μ = 0 ∨ 2 * μ ≤ k * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) ∧
      (expEqPow_2 k γ μ : ℝ) = (k * α * lo η l - μ) * windowIndicator η l μ ∧
      (existsDifferentiableExp γ μ : ℝ) = μ * windowIndicator η l μ := by
  have existsToAlgebraIsIntegral := valuePos_9 h
  by_cases hw : μ ∈ window η l
  · have hγ : (γ μ : ℝ) = lo η l * α := by rw [e, indicatorBaseEqOne hw, NNReal.coe_one, mul_one]
    have top : μ < lo η l * Real.exp (windowMass η) := expIdentity_21 h ▸ hw.2
    have two : 2 * μ ≤ k * (γ μ : ℝ) := by
      rw [hγ]; nlinarith [mul_le_mul_of_nonneg_left hk existsToAlgebraIsIntegral.le]
    obtain ⟨on, off⟩ := mulIdentity_124 (k := k)    (existsToAlgebraIsIntegral.trans hw.1) two
    rw [on, off, hγ, indicatorBaseEqOne hw, NNReal.coe_one]
    refine ⟨Or.inr ⟨hγ ▸ two, ?_⟩, by ring, by ring⟩
    nlinarith [hw.1, (NNReal.coe_le_coe.2 hα : (α : ℝ) ≤ 1), α.2]
  · have z : γ μ = 0 := by simpa [indicatorBaseEqZero hw] using e μ
    simp [z, expEqPow_2, existsDifferentiableExp, indicatorBaseEqZero hw]

private theorem logHeightBound_3 (h : IsAdmissibleWindow p η l) {k : ℝ} (hk : 0 < k) (μ : ℝ) :
    |(μ / (k * lo η l) - k⁻¹) * windowIndicator η l μ| ≤ η / k * windowIndicator η l μ := by
  by_cases hw : μ ∈ window η l
  · rw [indicatorBaseEqOne hw, NNReal.coe_one, mul_one, mul_one]
    have existsToAlgebraIsIntegral := valuePos_9 h
    have up : μ ≤ (1 + η) * lo η l := by
      have := hw.2; simp only [hiEnd, lo] at this ⊢
      nlinarith [mul_nonneg (mul_nonneg (by linarith [h.expLeY] : (0 : ℝ) ≤ l) h.eta_pos.le)
        (by linarith [h.eta_lt] : (0 : ℝ) ≤ 1 - η)]
    have e : μ / (k * lo η l) - k⁻¹ = (μ / lo η l - 1) / k := by field_simp
    rw [e, abs_div, abs_of_pos hk]
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith [(one_le_div existsToAlgebraIsIntegral).2 hw.1.le, h.eta_pos],
      by linarith [(div_le_iff₀ existsToAlgebraIsIntegral).2 up]⟩) hk.le
  · simp [indicatorBaseEqZero hw]

private def indicatorMeasurableSetLe_2 (η l : ℝ) (k : ℕ) : ℝ → ℝ≥0 :=
  {μ | 2 * μ ≤ k * (windowTent η l μ : ℝ)}.indicator (windowTent η l)
private theorem indicatorMeasurableSetLe (k : ℕ) : IsBoundedWeight p (indicatorMeasurableSetLe_2 η l k) :=
  (unfoldFunProp η l).indicatorInProof (measurableSet_le (by fun_prop)
    (measurable_const.mul (measurable_coe_nnreal_real.comp (unfoldFunProp (p := p) η l).1)))

private theorem mulIdentity_343 (h : IsAdmissibleWindow p η l) (k : ℕ) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (indicatorMeasurableSetLe_2 η l k μ = 0 ∨ 2 * μ ≤ k * (indicatorMeasurableSetLe_2 η l k μ : ℝ) ∧ (indicatorMeasurableSetLe_2 η l k μ : ℝ) ≤ μ) ∧
      |(k * windowTent η l μ : ℝ) - k * indicatorMeasurableSetLe_2 η l k μ| ≤ 2 * hiEnd η l * windowIndicator η l μ ∧
      |(expEqPow_2 k (indicatorMeasurableSetLe_2 η l k) μ : ℝ) - k * indicatorMeasurableSetLe_2 η l k μ| ≤ hiEnd η l * windowIndicator η l μ ∧
      |(existsDifferentiableExp (indicatorMeasurableSetLe_2 η l k) μ : ℝ) - 0| ≤ hiEnd η l * windowIndicator η l μ := by
  have existsToAlgebraIsIntegral := valuePos_9 h
  have hi0Impl : 0 ≤ hiEnd η l * windowIndicator η l μ := mul_nonneg (by rw [expIdentity_21 h]; positivity) (by simp)
  have hLaw : windowTent η l μ ≠ 0 → μ ∈ window η l := fun hp => by
    have := lt_min_iff.1 (lt_of_not_ge fun le => hp (Real.toNNReal_eq_zero.2 le))
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  set S := {μ | 2 * μ ≤ k * (windowTent η l μ : ℝ)}
  by_cases hz : indicatorMeasurableSetLe_2 η l k μ = 0
  · obtain ⟨on, off⟩ := toNNRealToNNRealLeIffLeCoeEq (k := k) hz
    refine ⟨Or.inl hz, ?_, by simp [on, hz, hi0Impl], by simp [off, hi0Impl]⟩
    rw [hz, NNReal.coe_zero, mul_zero, sub_zero]
    by_cases hp : windowTent η l μ = 0
    · simp [hp]; linarith
    have hc : μ ∉ S := fun hc => hp (by rw [← hz]; exact (Set.indicator_of_mem hc _).symm)
    rw [abs_of_nonneg (by positivity), indicatorBaseEqOne (hLaw hp), NNReal.coe_one, mul_one]
    linarith [(hLaw hp).2, not_le.1 (show ¬ 2 * μ ≤ k * (windowTent η l μ : ℝ) from hc)]
  have hc : μ ∈ S := by by_contra hc; exact hz (Set.indicator_of_notMem hc _)
  have e : indicatorMeasurableSetLe_2 η l k μ = windowTent η l μ := Set.indicator_of_mem hc _
  have hw := hLaw (e ▸ hz)
  have valueNeZero_2 : 0 < μ := existsToAlgebraIsIntegral.trans hw.1
  have hl : hiEnd η l ≤ 2 * lo η l := by simp only [hiEnd, lo]; nlinarith [h.eta_pos, h.eta_lt, h.expLeY]
  have le : (windowTent η l μ : ℝ) ≤ μ := by
    rw [windowTent, Real.coe_toNNReal']
    exact max_le ((min_le_left _ _).trans (by linarith [hw.1])) valueNeZero_2.le
  obtain ⟨on, off⟩ := mulIdentity_124 (k := k) valueNeZero_2 (e ▸ hc : 2 * μ ≤ k * (indicatorMeasurableSetLe_2 η l k μ : ℝ))
  rw [indicatorBaseEqOne hw, NNReal.coe_one, mul_one, mul_one, on, off, e, sub_self, abs_zero,
    sub_sub_cancel_left, abs_neg, sub_zero, abs_of_pos valueNeZero_2]
  exact ⟨Or.inr ⟨hc, le⟩, by linarith [hw.2], hw.2.le, hw.2.le⟩

variable [W.IsDense] {O : LiftingModel D η l G} (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
include h hG
theorem liftInProof_10 {G' : PrimePowerFiltrationRule W (j + 1)} (hG' : O.Lift 1 (windowIndicator η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    O.Lift 1 (α • windowIndicator η l) (ValuationMvPolynomialCondition G G' α) := by
  have hb := ((O.liftInProof_2 h hG).smul h hG (1 - α)).box h hG (hG'.smul h hG α)
  rwa [mul_one, mul_one, tsub_add_cancel_of_le hα, _root_.smul_zero, zero_add] at hb

omit [W.IsDense] h hG in
private theorem aevalIdentityEqCard {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (g : stableGLModPow p j)
    (C : Finset (OnePoint (ZMod p)))
    (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = 0 ∨ 2 * μ ≤ C.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) (s) :
    aevalIdentity_3 O γ g C s =
      O.Z.F (expEqPow_2 C.card γ) (matrixIdentity_10 g s) ⊞₂ O.Z.F (existsDifferentiableExp γ) (matrixIdentity_10 g (onePointZMod_15 s)) :=
  O.Z.cardIdentity_11 (linearIndependentZMod g) hγ C e (sDistinct s)

theorem zeroGe_2 {G' : PrimePowerFiltrationRule W (j + 1)} (hG' : O.Lift 1 (windowIndicator η l) G') {α : ℝ≥0} (hα : α ≤ 1)
    (g : stableGLModPow p j) (C : Finset (OnePoint (ZMod p))) (hk : 2 * Real.exp (windowMass η) ≤ C.card * α) (s) :
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := onePointZMod_11 (fun E => c • ValuationMvPolynomialCondition G G' α E) (fun E => c • G.up (j + 1) E) g
    radius (fibZMod p C x s) ^ 2 = C.card ^ 2 * radius (x s) ^ 2 -
      2 * C.card * α * lo η l * (hiEnd η l - lo η l) + (hiEnd η l ^ 2 - lo η l ^ 2) ∧
    dist (fibZMod p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = hiEnd η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • fibZMod p C x s)
        (onePointZMod_11 (ValuationMvPolynomialCondition G G' (α - (C.card : ℝ≥0)⁻¹)) (ValuationMvPolynomialCondition G G' (C.card : ℝ≥0)⁻¹) g s) ≤
      η * √(2 * windowMass η) / C.card := by
  intro c x
  have existsToAlgebraIsIntegral := valuePos_9 h
  have hc : (c : ℝ) = lo η l := Real.coe_toNNReal _ existsToAlgebraIsIntegral.le
  have law := O.castGtNeSec h hG
  have d₀ := matrixIdentityNeZero g s
  have d₁ := matrixIdentityNeZero g (onePointZMod_15 s)
  have ind := linearIndependentZMod_4 (linearIndependentZMod g) s
  have hq : O.Lift c (c • α • windowIndicator η l) fun E => c • ValuationMvPolynomialCondition G G' α E := by
    simpa using (liftInProof_10 h hG hG' hα).smul h hG c
  set γ := c • α • windowIndicator η l
  have eγ : ∀ μ, (γ μ : ℝ) = lo η l * α * windowIndicator η l μ := fun μ => by simp [γ, hc, mul_assoc]
  have coneAckMembershipNe := mulIdentity_113 h hα hk eγ
  have hon := smulMeasurableRealToNNReal hq.isBoundedWeight C.card
  have hoff := indicatorMeasurableSetSingleton hq.isBoundedWeight
  have aevalEqAlgebraMap := aevalIdentityEqCard (O := O) hq.isBoundedWeight g C (fun μ _ => (coneAckMembershipNe μ).1) s
  have existsLogAbsoluteValue := powIdentity_35 O.Z law h d₁ hoff 0 1 fun μ _ => by rw [(coneAckMembershipNe μ).2.2]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [powEqCard h hG hq, powEqMatrixIdentity h hG hq, aevalEqAlgebraMap, powEqMatrix, O.Z.matrixEqZero_7 hon hoff ind, existsLogAbsoluteValue,
      powIdentity_35 O.Z law h d₀ hon (C.card * α * lo η l) (-1) fun μ _ => by
        rw [(coneAckMembershipNe μ).2.1]; ring,
      powIdentity_35 O.Z law h d₀ hq.isBoundedWeight (lo η l * α) 0 fun μ _ => by rw [eγ]; ring]
    ring
  · rw [distIdentity_49 h hG hq, aevalEqAlgebraMap, ← boxEqTop (O.Z.F ((C.card : ℝ≥0) • γ) (matrixIdentity_10 g s)),
      ← valueEqZero_25 O.Z d₁, distIdentity_33 O.Z ind hon hoff (hq.isBoundedWeight.smul _) constMeasure, valueEqZero_25 O.Z d₁,
      ← radius, existsLogAbsoluteValue, distEqPow_2 O.Z law h d₀ hon (hq.isBoundedWeight.smul _) 0 (-1) fun μ _ => by
        simp [(coneAckMembershipNe μ).2.1, eγ]; ring]
    ring
  have finsuppStrictBound : 0 ≤ windowMass η := by linarith [h.expBound_2.1, h.eta_pos]
  have k1Impl : (1 : ℝ) ≤ C.card * α := by linarith [Real.add_one_le_exp (windowMass η)]
  have mvPolynomialInProof : (0 : ℝ) < C.card := by nlinarith [(NNReal.coe_le_coe.2 hα : (α : ℝ) ≤ 1), α.2]
  have inv : (C.card : ℝ≥0)⁻¹ ≤ α := by
    rw [← NNReal.coe_le_coe, NNReal.coe_inv, NNReal.coe_natCast, inv_le_iff_one_le_mul₀' mvPolynomialInProof]
    exact k1Impl
  have toSubringInProof : (C.card : ℝ≥0) * c ≠ 0 := by
    rw [← NNReal.coe_ne_zero, NNReal.coe_mul, hc]; exact (mul_pos mvPolynomialInProof existsToAlgebraIsIntegral).ne'
  have l₀ := liftInProof_10 h hG hG' (tsub_le_self.trans hα : α - (C.card : ℝ≥0)⁻¹ ≤ 1)
  have l₁ := liftInProof_10 h hG hG' (inv.trans hα)
  obtain ⟨mem, grImpl⟩ := addEqAevalIdentity h hG hq g C s
  obtain ⟨mem', hClsIdentity⟩ := finsuppSingleEqMatrixIdentity h hG l₀ l₁ g s
  have T := starIdentity O h hG g
  rw [← (distIdentity_9 h hG O.T ((isClosedInProof_3 h hG g).1.smul _ _ mem) (AtTopMatrixCondition.uMembership mem')).1, O.T.huMatrixEq,
    ← LiftingModel.embed, ← LiftingModel.embed, grImpl, hClsIdentity, boxIdentity _ (aevalIdentity_3 O γ g C s), smul_smul,
    inv_mul_cancel₀ toSubringInProof, aevalEqAlgebraMap, boxIdentity, ← O.Z.smulEq hon _ d₀, ← O.Z.smulEq hoff _ d₁,
    T.distBound (T.boxOnePoint (memInProof O h hG g (hon.smul _) d₀) (memInProof O h hG g (hoff.smul _) d₁))
      (T.boxOnePoint (memInProof O h hG g l₀.isBoundedWeight d₀) (memInProof O h hG g l₁.isBoundedWeight d₁))]
  have hCardEqDivNonneg : 0 ≤ η / C.card := div_nonneg h.eta_pos.le mvPolynomialInProof.le
  have b₀ := distLeReal O.Z law h d₀ (hon.smul ((C.card : ℝ≥0) * c)⁻¹) l₀.isBoundedWeight hCardEqDivNonneg fun μ _ => by
    refine (logHeightBound_3 h mvPolynomialInProof μ).trans_eq' ((abs_neg _).symm.trans (congrArg _ ?_))
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_sub inv,
      NNReal.coe_natCast, hc, (coneAckMembershipNe μ).2.1]
    field_simp
    ring
  have b₁ := distLeReal O.Z law h d₁ (hoff.smul ((C.card : ℝ≥0) * c)⁻¹) l₁.isBoundedWeight hCardEqDivNonneg fun μ _ => by
    refine (logHeightBound_3 h mvPolynomialInProof μ).trans_eq' (congrArg _ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, hc,
      (coneAckMembershipNe μ).2.2]
    ring
  refine (sq_le_sq₀ dist_nonneg (div_nonneg (mul_nonneg h.eta_pos.le (Real.sqrt_nonneg _)) mvPolynomialInProof.le)).1 ?_
  rw [distIdentity_33 O.Z ind (hon.smul _) (hoff.smul _) l₀.isBoundedWeight l₁.isBoundedWeight]
  refine (add_le_add (pow_le_pow_left₀ dist_nonneg b₀ 2)
    (pow_le_pow_left₀ dist_nonneg b₁ 2)).trans_eq ?_
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt finsuppStrictBound, Real.sq_sqrt (by linarith)]
  ring

theorem distCard {q : PrimePowerFiltrationRule W (j + 1)} (hq : O.Lift (hiEndNNReal η l) (windowTent η l) q) (g : stableGLModPow p j)
    (C : Finset (OnePoint (ZMod p))) (s) :
    let Φ := onePointZMod_11 q (fun E => hiEndNNReal η l • G.up (j + 1) E) g
    dist (fibZMod p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(windowMass η) := by
  intro Φ
  have law := O.castGtNeSec h hG
  have hψ' := indicatorMeasurableSetLe (p := p) (η := η) (l := l) C.card
  have hi0Impl : 0 ≤ hiEnd η l := by rw [expIdentity_21 h]; exact mul_nonneg (valuePos_9 h).le (Real.exp_pos _).le
  set F := fun (γ : ℝ → ℝ≥0) v => O.Z.F ((C.card : ℝ≥0) • γ) (matrixIdentity_10 g v)
  have swap : ∀ v, dist (F (windowTent η l) v) (F (indicatorMeasurableSetLe_2 η l C.card) v) ≤ 2 * hiEnd η l * √(windowMass η) := fun v =>
    distLeReal O.Z law h (matrixIdentityNeZero g v) (hq.isBoundedWeight.smul _) (hψ'.smul _) (by linarith)
      fun μ hμ => by simpa using (mulIdentity_343 h C.card hμ).2.1
  have fieldEqCorollaries : dist (aevalIdentity_3 O (windowTent η l) g C s) (aevalIdentity_3 O (indicatorMeasurableSetLe_2 η l C.card) g C s) ≤
      2 * hiEnd η l * √(windowMass η) := by
    refine (distBound_33 C s).trans ?_
    rcases C.eq_empty_or_nonempty with rfl | ne
    · simp; nlinarith [Real.sqrt_nonneg (windowMass η)]
    have mvPolynomialInProof : (0 : ℝ) < C.card := by exact_mod_cast ne.card_pos
    refine (Finset.sum_le_sum fun v _ => ?_).trans_eq (by
      rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ mvPolynomialInProof.ne'])
    have := swap v
    simp only [F] at this
    rw [O.Z.smulEq hq.isBoundedWeight _ (matrixIdentityNeZero g v), O.Z.smulEq hψ' _ (matrixIdentityNeZero g v),
      RadialMetricAction.distIdentity] at this
    rw [le_div_iff₀' mvPolynomialInProof]; exact_mod_cast this
  have han : dist (aevalIdentity_3 O (indicatorMeasurableSetLe_2 η l C.card) g C s) (F (indicatorMeasurableSetLe_2 η l C.card) s) ≤
      hiEnd η l * √(windowMass η) + hiEnd η l * √(windowMass η) := by
    rw [aevalIdentityEqCard hψ' g C (fun μ hμ => (mulIdentity_343 h C.card hμ).1) s, ← boxEqTop (F _ s),
      ← valueEqZero_25 O.Z (matrixIdentityNeZero g (onePointZMod_15 s))]
    refine (distBound _ _ _ _).trans (add_le_add ?_ ?_) <;>
      refine distLeReal O.Z law h (matrixIdentityNeZero g _) ?_ ?_ hi0Impl fun μ hμ => ?_
    exacts [smulMeasurableRealToNNReal hψ' _, hψ'.smul _, by simpa using (mulIdentity_343 h C.card hμ).2.2.1,
      indicatorMeasurableSetSingleton hψ', constMeasure, (mulIdentity_343 h C.card hμ).2.2.2]
  have powEqDet : 6 * hiEnd η l ≤ 7 * l := by rw [hiEnd]; nlinarith [h.expLeY, h.eta_lt]
  rw [distIdentity_49 h hG hq]
  refine (dist_triangle4 _ _ (F (indicatorMeasurableSetLe_2 η l C.card) s) _).trans
    ((add_le_add_three fieldEqCorollaries han ((dist_comm _ _).trans_le (swap s))).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_right powEqDet (Real.sqrt_nonneg (windowMass η))]

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.OnePointIcoTheory

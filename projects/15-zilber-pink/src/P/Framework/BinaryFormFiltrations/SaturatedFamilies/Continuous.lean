module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.StepConst2

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 RealValuedLattice
namespace BinaryForms
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

namespace OfLeAddMulLipschitzWithTheory

variable (ξ η : submonoidEnd Λ M) (s : OnePoint K) (z z' : M.F) (x : submonoidEnd_2 Λ M)

section Density
@[reducible] local instance instMetricSpaceSubmonoidEnd : MetricSpace (submonoidEnd_2 Λ M) := RealValuedLattice.metricSpaceInProof

private theorem continuousInProof_37 {Y : Type*} [PseudoMetricSpace Y] {F : submonoidEnd_2 Λ M → Y} (C : ℝ)
    (h : ∀ x y, dist (F x) (F y) ≤ C * √(rankDistance x y)) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun x₀ => tendsto_iff_dist_tendsto_zero.2 ?_
  have := ((continuous_id'.dist continuous_const :
    Continuous fun y : submonoidEnd_2 Λ M => dist y x₀).sqrt.const_mul C).tendsto x₀
  simp only [dist_self, Real.sqrt_zero, mul_zero] at this
  exact squeeze_zero (fun _ => dist_nonneg) (fun y => h y x₀) this

private theorem distIdentity_174 {L : Type*} [CompleteRankLattice L] (S T : L) : dist (L2Filtration.ofLatticeElement S) (L2Filtration.ofLatticeElement T) = √(rankDistance S T) := by
  rw [← L2Filtration.distIdentity_19, Real.sqrt_sq dist_nonneg]

private theorem continuousSubmonoidEnd : Continuous (submonoidEnd_2.isIntegralToSubring s z : submonoidEnd_2 Λ M → ℝ) :=
  continuousInProof_37 (radius z) fun x y => abs_sub_le_iff.2
    ⟨submonoidEnd_2.subLeMatrix s z x y, RealValuedLattice.supCommInfCommEq x y ▸ submonoidEnd_2.subLeMatrix s z y x⟩

private theorem continuousSubmonoidEnd_2 : Continuous (L2Filtration.ofLatticeElement : submonoidEnd_2 Λ M → submonoidEnd Λ M) :=
  continuousInProof_37 1 fun x y => by rw [distIdentity_174, one_mul]

private theorem continuousGt_39 : Continuous fun x : submonoidEnd_2 Λ M => L2Filtration.ofLatticeElement (x.1 s) :=
  continuousInProof_37 1 fun x y => by
    rw [distIdentity_174, one_mul]
    exact Real.sqrt_le_sqrt ((submonoidEnd_2.iffSubBoundMonotone x y _).1 le_rfl s)

private theorem isClosedLeClosureSubsetLe {F G : submonoidEnd_2 Λ M → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ x f (c : SaturatedFiltration M), c.submonoidEnd_3 Λ f = L2Filtration.ofLatticeElement x → F x ≤ G x) (x : submonoidEnd_2 Λ M) : F x ≤ G x := by
  refine closure_minimal (s := {y | ∃ (f : ℕ) (c : SaturatedFiltration M), c.submonoidEnd_3 Λ f = L2Filtration.ofLatticeElement y})
    (fun y ⟨f, c, hc⟩ => h y f c hc) (isClosed_le hF hG) (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨f, 𝔞, _, ha, _, hx, _⟩ := submonoidEnd_2.genBound_4 (Λ := Λ) x x (half_pos hε)
  exact ⟨_, ⟨f, stepConst 𝔞 ha, stepConstEqSubmonoidEnd 𝔞 ha f⟩, hx.trans_lt (half_lt_self hε)⟩

theorem matrixLeSubmonoidEnd_3 : conePairing (L2Filtration.ofLatticeElement x) (submonoidEnd.coeffEqSupport Λ z) ≤ submonoidEnd_2.isIntegralToSubring s z x := by
  refine isClosedLeClosureSubsetLe (continuousGtMatrix.comp (continuousSubmonoidEnd_2.prodMk continuous_const)) (continuousSubmonoidEnd s z) (fun y f c hc => ?_) x
  have := piFiniteIccLe (Λ := Λ) c f s 0 z
  rwa [hc, xIdentity, submonoidEndIdentity, submonoidEndIdentity, submonoidEnd_2.isConstructibleMemAsIdeal, zero_add, matrixIdentity] at this

theorem submonoidEndLeMatrix_4 : submonoidEnd_2.isIntegralToSubring s z x ≤ conePairing (L2Filtration.ofLatticeElement (x.1 s)) z := by
  refine isClosedLeClosureSubsetLe (continuousSubmonoidEnd s z)
    (continuousGtMatrix.comp ((continuousGt_39 s).prodMk continuous_const)) (fun y f c hc => ?_) x
  have e : submonoidEnd.ringHomBound (L2Filtration.ofLatticeElement y) s = L2Filtration.ofLatticeElement (y.1 s) := L2Filtration.stepIdentityApplyIteEq _ _ _ y
  have := matrixBound_46 (Λ := Λ) c f s z
  rwa [hc, submonoidEndIdentity, e, matrixIdentity] at this

theorem submonoidEndLeDist : submonoidEnd_2.isIntegralToSubring s z x - submonoidEnd_2.isIntegralToSubring s z' x ≤ dist z z' * radius (L2Filtration.ofLatticeElement x) := by
  refine isClosedLeClosureSubsetLe ((continuousSubmonoidEnd s z).sub (continuousSubmonoidEnd s z')) (continuous_const.mul (continuousSubmonoidEnd_2.dist continuous_const))
    (fun y f c hc => ?_) x
  have := subLeDist_17 (Λ := Λ) c f s z z'
  rwa [hc, submonoidEndIdentity, submonoidEndIdentity] at this
end Density

theorem continuousGtSubmonoidEnd : Continuous fun z : M.F => submonoidEnd_2.isIntegralToSubring s z x :=
  (LipschitzWith.of_le_add_mul' (radius (L2Filtration.ofLatticeElement x)) fun z z' => by
    linarith [submonoidEndLeDist s z z' x]).continuous

theorem measurableGtStep : Measurable fun a => submonoidEnd_2.isIntegralToSubring s z (ξ.step a) := by
  have up : Monotone fun x : submonoidEnd_2 Λ M => submonoidEnd_2.isIntegralToSubring s z x - submonoidEnd_2.isIntegralToSubring s (z ⊓ 0) x := fun y x h => by
    have := submonoidEnd_2.subBound_11 s h (z := z ⊓ 0) (z' := z) fun _ => inf_le_left
    linarith
  have down : Antitone fun x : submonoidEnd_2 Λ M => submonoidEnd_2.isIntegralToSubring s (z ⊓ 0) x := fun y x h => by
    have := submonoidEnd_2.subBound_11 s h (z := z ⊓ 0) (z' := 0) fun _ => inf_le_right
    rw [submonoidEnd_2.isConstructibleMemAsIdeal, submonoidEnd_2.isConstructibleMemAsIdeal] at this
    linarith
  have := (Monotone.comp_antitone up ξ.anti).measurable.add (Antitone.comp down ξ.anti).measurable
  simpa [Function.comp_def, Pi.add_def] using this

private theorem stepSubmonoidEnd {z₁ z₂ : M.F} (h₁ : z₁ ≤ z) (h₂ : z ≤ z₂) (a : ℝ) :
    |L2Filtration.stepInProof_9 (submonoidEnd_2.isIntegralToSubring s z) ξ a| ≤ |L2Filtration.stepInProof_9 (submonoidEnd_2.isIntegralToSubring s z₁) ξ a| + |L2Filtration.stepInProof_9 (submonoidEnd_2.isIntegralToSubring s z₂) ξ a| := by
  refine le_trans ?_ (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
  rcases le_or_gt a 0 with ha | ha
  · have k₁ := submonoidEnd_2.subBound_11 s (le_top : ξ.step a ≤ ⊤) h₁
    have k₂ := submonoidEnd_2.subBound_11 s (le_top : ξ.step a ≤ ⊤) h₂
    simp only [L2Filtration.stepInProof_9, ha, ↓reduceIte] at k₁ k₂ ⊢
    rw [max_comm]
    exact abs_le_max_abs_abs (by linarith) (by linarith)
  · have k₁ := submonoidEnd_2.subBound_11 s (bot_le : ⊥ ≤ ξ.step a) h₁
    have k₂ := submonoidEnd_2.subBound_11 s (bot_le : ⊥ ≤ ξ.step a) h₂
    simp only [L2Filtration.stepInProof_9, ha.not_ge, ↓reduceIte, submonoidEndEqZero] at k₁ k₂ ⊢
    exact abs_le_max_abs_abs (by linarith) (by linarith)

theorem integrableStep_2 : Integrable (L2Filtration.stepInProof_9 (submonoidEnd_2.isIntegralToSubring s z) ξ) := by
  refine L2Filtration.integrableStep (lo := fun a => conePairing (L2Filtration.ofLatticeElement (ξ.step a)) (submonoidEnd.coeffEqSupport Λ z))
    (hi := fun a => conePairing (L2Filtration.ofLatticeElement ((ξ.ringHomBound s).step a)) z) (measurableGtStep ξ s z) ?_ ?_
    fun a => ⟨matrixLeSubmonoidEnd_3 s z _, submonoidEndLeMatrix_4 s z _⟩
  · simpa only [show (submonoidEnd.coeffEqSupport Λ z).firstMoment = z.firstMoment from L2Filtration.measurableSndEq _ _ _ _, submonoidEndIdentity_2] using L2Filtration.integrableGtStep_2 ξ (submonoidEnd.coeffEqSupport Λ z)
  · simpa only [submonoidEndIdentity_2] using L2Filtration.integrableGtStep_2 (ξ.ringHomBound s) z

theorem tendstoGtAtTop_13 : Tendsto (fun A : ℝ≥0 => submonoidEnd.isIntegralToSubring s (z.truncate A) ξ) atTop (𝓝 (submonoidEnd.isIntegralToSubring s z ξ)) := by
  have e : ∀ w : M.F, submonoidEnd.isIntegralToSubring s w ξ = ∫ a, L2Filtration.stepInProof_9 (submonoidEnd_2.isIntegralToSubring s w) ξ a :=
    fun w => L2Filtration.stepIdentity_30 (integrableStep_2 ξ s w)
  simp only [e]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun a => |L2Filtration.stepInProof_9 (submonoidEnd_2.isIntegralToSubring s (z ⊓ 0)) ξ a| + |L2Filtration.stepInProof_9 (submonoidEnd_2.isIntegralToSubring s (z ⊔ 0)) ξ a|)
    (.of_forall fun A => (integrableStep_2 ξ s _).aestronglyMeasurable)
    (.of_forall fun A => .of_forall fun a => ?_)
    ((integrableStep_2 ξ s _).abs.add (integrableStep_2 ξ s _).abs) (.of_forall fun a => ?_)
  · rw [Real.norm_eq_abs]
    exact stepSubmonoidEnd ξ s _ (L2Filtration.iccMembership_6 A z).1 (L2Filtration.iccMembership_6 A z).2 a
  · have c := fun x : submonoidEnd_2 Λ M => ((continuousGtSubmonoidEnd s x).tendsto z).comp (L2Filtration.tendstoGeAtTop z)
    unfold L2Filtration.stepInProof_9
    split_ifs
    · exact (c (ξ.step a)).sub (c ⊤)
    · simpa only [sub_zero, Function.comp_def] using c (ξ.step a)

private theorem submonoidEndConst {R : ℝ} (hz : z.LowStepFtopData R) (x y : submonoidEnd_2 Λ M) (h : y ≤ x) :
    |submonoidEnd_2.isIntegralToSubring s z x - submonoidEnd_2.isIntegralToSubring s z y| ≤ R * (val x - val y) := by
  have lo : ∀ a, (L2Filtration.const (-R) : M.F).step a ≤ z.step a := fun a => by
    rw [L2Filtration.constEqBot]; split_ifs with ha
    exacts [(hz.low a ha).ge, bot_le]
  have hi : ∀ a, z.step a ≤ (L2Filtration.const R : M.F).step a := fun a => by
    rw [L2Filtration.constEqBot]; split_ifs with ha
    exacts [le_top, (hz.high a (not_le.1 ha)).le]
  have c : ∀ c : ℝ, submonoidEnd_2.isIntegralToSubring s (L2Filtration.const c : M.F) x - submonoidEnd_2.isIntegralToSubring s (L2Filtration.const c) y = c * (val x - val y) := fun c => by
    simp only [← L2Filtration.natAbsEqConst, submonoidEnd_2.natAbsEqAdd_2, submonoidEnd_2.isConstructibleMemAsIdeal]
    ring
  have h₁ := submonoidEnd_2.subBound_11 s h lo
  have h₂ := submonoidEnd_2.subBound_11 s h hi
  rw [c] at h₁ h₂
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem continuousInProof_16 (A : ℝ≥0) : Continuous (submonoidEnd.isIntegralToSubring s (z.truncate A) : submonoidEnd Λ M → ℝ) := by
  have evalBoundInProof : ∀ S T : submonoidEnd_2 Λ M, submonoidEnd_2.isIntegralToSubring s (z.truncate A) S - submonoidEnd_2.isIntegralToSubring s (z.truncate A) T ≤ A * rankDistance S T :=
    RealValuedLattice.subLeMul_3 (submonoidEndConst s _ (L2Filtration.lowIteEqLeft z A))
  refine (LipschitzWith.of_le_add_mul' (A * √(totalRank (submonoidEnd_2 Λ M))) fun ξ η => ?_).continuous
  exact sub_le_iff_le_add'.1 (L2Filtration.subLeDist_25 A.2 evalBoundInProof (integrableStep_2 ξ s _) (integrableStep_2 η s _))

end OfLeAddMulLipschitzWithTheory
end BinaryForms
end ArithmeticProofFramework

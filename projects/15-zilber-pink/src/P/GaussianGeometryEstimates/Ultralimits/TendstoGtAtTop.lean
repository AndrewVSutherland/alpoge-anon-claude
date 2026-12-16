module
public import P.GaussianGeometryEstimates.Ultralimits.InfFin
public import P.GaussianGeometryMethod.RandomIntegerVariables.OfDiscreteIndepFun

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits

theorem valuationSubringInProof.SubringLamCondition.tendstoGtLog {R : UltrafilterFilterAtTopUniformOnData} {𝔭 : valuationSubringInProof} (h : 𝔭.SubringLamCondition R) :
    Tendsto (fun i => Real.log (𝔭.u i) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) :=
  (UltrafilterFilterAtTopUniformOnData.FilterExpCondition_2.filterGtLog h.2.1).1

theorem valuationSubringInProof.SubringLamCondition.logPos_7 {R : UltrafilterFilterAtTopUniformOnData} {𝔭 : valuationSubringInProof} (h : 𝔭.SubringLamCondition R) : ∀ᶠ i in (R.U : Filter ℕ), 0 < Real.log (𝔭.u i) :=
  h.1.mono fun i hi => Real.log_pos (by exact_mod_cast hi)

namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R)

theorem tendstoGtLam_18 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.tendstoGtLam_2.mono_left R.hU)

theorem lamBound_22 : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i ∧ 1 ≤ R.J i :=
  (S.tendstoGtLam_18.eventually_ge_atTop 1).and (R.tendstoFilter.eventually_ge_atTop 1)

theorem tendstoGtLam_14 {𝔭 : valuationSubringInProof} (h : 𝔭.SubringLamCondition R) {f : ℕ → ℝ} {b : ℝ}
    (hf : Tendsto (fun i => f i / (Real.log (𝔭.u i) * (S.lam i : ℝ) ^ 2)) (R.U : Filter ℕ) (𝓝 b)) :
    Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 (𝔭.depth R * b)) := by
  refine ((valuationSubringInProof.SubringLamCondition.tendstoGtLog h).mul hf).congr' ?_
  filter_upwards [valuationSubringInProof.SubringLamCondition.logPos_7 h, S.lamBound_22] with i hu ⟨hl, hJImpl⟩
  have : (S.lam i : ℝ) ≠ 0 := by positivity
  field_simp

theorem tendstoGtLam_17 {𝔭 : valuationSubringInProof} (h : 𝔭.SubringLamCondition R) (hd : 0 < 𝔭.depth R) {f : ℕ → ℝ} {b : ℝ}
    (hf : Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 b)) :
    Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * Real.log (𝔭.u i))) (R.U : Filter ℕ) (𝓝 (b / 𝔭.depth R)) := by
  refine (hf.div (valuationSubringInProof.SubringLamCondition.tendstoGtLog h) hd.ne').congr' ?_
  filter_upwards [valuationSubringInProof.SubringLamCondition.logPos_7 h, S.lamBound_22] with i hu ⟨hl, hJImpl⟩
  have : (S.lam i : ℝ) ≠ 0 := by positivity
  simp only [Pi.div_apply]
  field_simp

variable {S}
theorem InlCondition.tendstoGtLam_23 {x : S.X} {y} (h : S.InlCondition y x.1) :
    Tendsto (fun i => RadialMetricAction.radius (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (idealEqLog x)) :=
  (IndepCondition.InlCondition.tendstoGtLam h).1

theorem InlCondition.tendstoGtDist_5 {x z : S.X} {y y'} (h : S.InlCondition y x.1) (h' : S.InlCondition y' z.1) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x z)) :=
  IndepCondition.InlCondition.tendstoGtDist h h'

theorem inlConditionEqSupportMonomial_2 {a : ℝ≥0} {x : S.X} (hx : x ∈ S.isBoundedAtImInftyGtModularForm a) {c : ℕ} (hc : a ≤ c) :
    ∃ y, S.InlCondition y x.1 ∧ S.ht y = S.D x ∧ ∀ i, BinaryForms.IsIntegerStepWithin (y i) (c * S.lam i) := by
  obtain ⟨y, hy, hD, hl⟩ := S.inlConditionEqSupportMonomial hx
  refine ⟨y, hy, hD, fun i => ?_⟩
  have hle : ⌈(a : ℝ) * S.lam i⌉₊ ≤ c * S.lam i := Nat.ceil_le.2 (by
    push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _))
  obtain ⟨h₁, h₂, h₃⟩ := hl i
  refine ⟨h₁, top_le_iff.1 (h₂.ge.trans ((y i).anti ?_)),
    le_bot_iff.1 (((y i).anti ?_).trans h₃.le)⟩
  · exact neg_le_neg (by exact_mod_cast hle)
  · exact_mod_cast Nat.add_le_add_right hle 1

theorem mulMembership_8 (a : ℝ≥0) (x : S.X) : S.inlConditionLeDist a x ∈ S.isBoundedAtImInftyGtModularForm (2 * a) :=
  S.filterMemLam a x.1 x.2

namespace MetricSpaceBotGtMulActionRepData.ModelCondition
variable {v : S.MetricSpaceBotGtMulActionRepData} (h : v.ModelCondition)
include h

theorem valueEqZero_242 (p : v.B) : v.limUnderAtTop 0 p = 0 := by
  have h₀ := h.natAbsEqMul 0 0 p
  rwa [MetricSpaceZeroMulActionCombClass.zero_smul', NNReal.coe_zero, zero_mul] at h₀

theorem subLeDist_32 (x y : S.X) (p q : v.B) :
    v.limUnderAtTop x p - v.limUnderAtTop y q ≤ dist x y * dist p (v.ν 0) + idealEqLog y * dist p q := by
  have h₁ := h.subLeDist_3 x y p (v.ν 0)
  have h₂ := h.subLeDist_3 y 0 p q
  rw [h.valueEqZero_54, h.valueEqZero_54] at h₁
  rw [valueEqZero_242 h, valueEqZero_242 h] at h₂
  linarith

theorem tendstoGtLam_9 {α : Type*} {l : Filter α} {x : α → S.X} {p : α → v.B} {x₀ p₀} (hx : Tendsto x l (𝓝 x₀))
    (hp : Tendsto p l (𝓝 p₀)) : Tendsto (fun a => v.limUnderAtTop (x a) (p a)) l (𝓝 (v.limUnderAtTop x₀ p₀)) := by
  have hlo : Tendsto (fun a => v.limUnderAtTop x₀ p₀ -
      (dist x₀ (x a) * dist p₀ (v.ν 0) + idealEqLog (x a) * dist p₀ (p a))) l (𝓝 (v.limUnderAtTop x₀ p₀)) := by
    simpa using (tendsto_const_nhds (x := v.limUnderAtTop x₀ p₀)).sub
      ((((tendsto_const_nhds (x := x₀)).dist hx).mul tendsto_const_nhds).add
        ((hx.dist (tendsto_const_nhds (x := (0 : S.X)))).mul ((tendsto_const_nhds (x := p₀)).dist hp)))
  have hupImpl : Tendsto (fun a => v.limUnderAtTop x₀ p₀ +
      (dist (x a) x₀ * dist (p a) (v.ν 0) + idealEqLog x₀ * dist (p a) p₀)) l (𝓝 (v.limUnderAtTop x₀ p₀)) := by
    simpa using (tendsto_const_nhds (x := v.limUnderAtTop x₀ p₀)).add
      (((hx.dist (tendsto_const_nhds (x := x₀))).mul (hp.dist (tendsto_const_nhds (x := v.ν 0)))).add
        (tendsto_const_nhds.mul (hp.dist (tendsto_const_nhds (x := p₀)))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hupImpl (fun a => ?_) (fun a => ?_)
  · have := subLeDist_32 h x₀ (x a) p₀ (p a)
    dsimp only
    linarith
  · have := subLeDist_32 h (x a) x₀ (p a) p₀
    dsimp only
    linarith

theorem continuousInProof_24 : Continuous v.ν :=
  (LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul]
    exact h.hDistBound x y).continuous

theorem tendstoGtAtTop_24 (ξ : ℝ≥0) (y z : S.X) :
    Tendsto (fun a => v.limUnderAtTop (S.inlConditionLeDist a y) (v.ν (ξ • S.inlConditionLeDist a z))) atTop (𝓝 (v.limUnderAtTop y (v.ν (ξ • z)))) := by
  have hs : Continuous fun w : S.X => ξ • w :=
    (LipschitzWith.of_dist_le_mul fun a b => (MetricSpaceZeroMulActionCombClass.distIdentity ξ a b).le).continuous
  exact tendstoGtLam_9 h (S.tendstoGtAtTop_11 y)
    (((continuousInProof_24 h).comp hs).tendsto z |>.comp (S.tendstoGtAtTop_11 z))
end MetricSpaceBotGtMulActionRepData.ModelCondition
end IndepCondition

end ArithmeticProofFramework.Ultralimits

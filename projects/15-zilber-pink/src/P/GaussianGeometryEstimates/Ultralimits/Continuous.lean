module
public import P.GaussianGeometryEstimates.Ultralimits.Dense
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits
open RadialMetricAction

namespace T2SpaceCeilNatCastTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {y : M.F} {ρ ρ' : ℕ}

theorem topLeIffAnti (h : BinaryForms.IsIntegerStepWithin y ρ) (hρ : ρ ≤ ρ') : BinaryForms.IsIntegerStepWithin y ρ' := by
  have hc : (ρ : ℝ) ≤ ρ' := by exact_mod_cast hρ
  exact ⟨h.1, top_le_iff.1 (h.2.1.ge.trans (y.anti (by linarith))),
    le_bot_iff.1 ((y.anti (by linarith)).trans h.2.2.le)⟩

theorem mapTopMapBot {A : GaussianGeometry K} {y : A.M.F} (h : BinaryForms.IsIntegerStepWithin y ρ) (g : subgroupEquiv) : BinaryForms.IsIntegerStepWithin (A.actFiltration g y) ρ :=
  ⟨fun a => congrArg ((A.act.hom g).app Unit) (h.1 a), (congrArg _ h.2.1).trans (SubmoduleSystem.Hom.appEqTop _),
    (congrArg _ h.2.2).trans (SubmoduleSystem.Hom.appEqBot _)⟩

theorem lamInProof_33 {A : ArithmeticGaussianGeometry} {lam : ℕ → ℕ} {c c' : ℕ} {y : ℕ → A.M.F} (h : A.SubmoduleSubmoduleConditionCondition_2 lam c y) (hc : c ≤ c') :
    A.SubmoduleSubmoduleConditionCondition_2 lam c' y :=
  fun J => ⟨(h J).1, topLeIffAnti (h J).2 (Nat.mul_le_mul_right _ hc)⟩

theorem lamGt_11 {A : ArithmeticGaussianGeometry} {lam : ℕ → ℕ} {c : ℕ} {y : ℕ → A.M.F} (h : A.SubmoduleSubmoduleConditionCondition_2 lam c y) (g : ProjectiveVarietiesImpl) :
    A.SubmoduleSubmoduleConditionCondition_2 lam c fun i => A.toGaussianGeometry.actFiltration (g i) (y i) :=
  fun J => ⟨(h J).1.valuationStrictBound _, mapTopMapBot (h J).2 (g J)⟩
end T2SpaceCeilNatCastTheory

namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R)

theorem tendstoGtLam_3 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.tendstoGtLam_2.mono_left R.hU)

theorem lamBound_3 : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i := S.tendstoGtLam_3.eventually_ge_atTop 1

theorem lamLePow_3 : ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ R.J i ^ (1 / 10 : ℝ) ∧
    R.J i ^ (1 / 10 : ℝ) ≤ R.J i := by
  filter_upwards [R.hU S.lamLeExp, (R.hJImpl.mono_left R.hU).eventually_ge_atTop 1] with i hi hJImpl
  refine ⟨?_, by
    simpa using Real.rpow_le_rpow_of_exponent_le hJImpl (show (1 / 10 : ℝ) ≤ 1 by norm_num)⟩
  calc (S.lam i : ℝ) ^ 2 ≤ (R.J i ^ (1 / 20 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2
    _ = R.J i ^ (1 / 10 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num

variable {S}
theorem InlCondition.lamIdentity_17 {x : S.filterInProof_6} {y : ℕ → S.A.M.F} (h : S.InlCondition y x) {ρ : ℕ → ℕ} {c : ℕ}
    (hy : ∀ᶠ i in (R.U : Filter ℕ), BinaryForms.IsIntegerStepWithin (y i) (ρ i)) (hρ : ∀ i, ρ i ≤ c * S.lam i) :
    ∃ y', S.InlCondition y' x ∧ (∀ i, BinaryForms.IsIntegerStepWithin (y' i) (ρ i)) ∧ S.A.SubmoduleSubmoduleConditionCondition_2 S.lam c y' ∧
      ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := by
  have factorialBound : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
    refine .of_bound (c : ℝ) ?_
    filter_upwards [S.lamLePow_3, S.lamBound_3] with i hi h1
    rw [Real.norm_natCast, Real.norm_eq_abs]
    calc (ρ i : ℝ) ≤ c * S.lam i := by exact_mod_cast hρ i
      _ ≤ c * (S.lam i : ℝ) ^ 2 := by gcongr; nlinarith
      _ ≤ c * |R.J i ^ (1 / 10 : ℝ)| := by gcongr; exact hi.1.trans (le_abs_self _)
  obtain ⟨y', adm, lab, statement_eq_proof_type⟩ :=
    S.supportMonomialIdentity y ρ (hy.mono fun i hi => ⟨h.1.fin i, hi⟩) factorialBound h.1.mean h.1.height
  refine ⟨y', h.rootFilter adm ?_, lab,
    fun i => ⟨adm.fin i, T2SpaceCeilNatCastTheory.topLeIffAnti (lab i) (hρ i)⟩, statement_eq_proof_type⟩
  exact tendsto_const_nhds.congr' (statement_eq_proof_type.mono fun i hi => by simp only [hi, dist_self, zero_div])

theorem lamIdentity_37 {a : ℝ≥0} {x : S.X} (hx : x ∈ S.isBoundedAtImInftyGtModularForm a) :
    ∃ y, S.InlCondition y x.1 ∧ S.ht y = S.D x ∧ S.A.SubmoduleSubmoduleConditionCondition_2 S.lam ⌈(a : ℝ)⌉₊ y := by
  obtain ⟨y, rep, ht, lab⟩ := S.inlConditionEqSupportMonomial hx
  refine ⟨y, rep, ht, fun i => ⟨rep.1.fin i, T2SpaceCeilNatCastTheory.topLeIffAnti (lab i) (Nat.ceil_le.2 ?_)⟩⟩
  exact_mod_cast mul_le_mul_of_nonneg_right (Nat.le_ceil (a : ℝ)) (Nat.cast_nonneg (S.lam i))

theorem lamIdentity_18 {x z : S.X} (hx : x ∈ ⋃ a, S.isBoundedAtImInftyGtModularForm a) (hz : z ∈ ⋃ a, S.isBoundedAtImInftyGtModularForm a) :
    ∃ c y y', 1 ≤ c ∧ S.InlCondition y x.1 ∧ S.InlCondition y' z.1 ∧ S.ht y = S.D x ∧ S.ht y' = S.D z ∧
      S.A.SubmoduleSubmoduleConditionCondition_2 S.lam c y ∧ S.A.SubmoduleSubmoduleConditionCondition_2 S.lam c y' := by
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx
  obtain ⟨b, hb⟩ := Set.mem_iUnion.1 hz
  obtain ⟨y, ry, hy, subIsSymm⟩ := lamIdentity_37 ha
  obtain ⟨y', hHyLamIdentity, hy', isSymmInProof_35⟩ := lamIdentity_37 hb
  exact ⟨max 1 (max ⌈(a : ℝ)⌉₊ ⌈(b : ℝ)⌉₊), y, y', le_max_left _ _, ry, hHyLamIdentity, hy, hy',
    T2SpaceCeilNatCastTheory.lamInProof_33 subIsSymm (le_max_of_le_right (le_max_left _ _)),
    T2SpaceCeilNatCastTheory.lamInProof_33 isSymmInProof_35 (le_max_of_le_right (le_max_right _ _))⟩

theorem xMembership_15 {x : S.X} {y : ℕ → S.A.M.F} {c : ℕ} (h : S.InlCondition y x.1) (sl : S.A.SubmoduleSubmoduleConditionCondition_2 S.lam c y) :
    x ∈ ⋃ a, S.isBoundedAtImInftyGtModularForm a :=
  Set.mem_iUnion.2 ⟨c, y, h, .of_forall fun i => by
    simpa only [NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast] using (sl i).2⟩

theorem continuousExtOnEq {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : S.X → Y} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ (x : S.X) c y, S.InlCondition y x.1 → S.A.SubmoduleSubmoduleConditionCondition_2 S.lam c y → f x = g x) (x : S.X) :
    f x = g x := by
  have eq : Set.EqOn f g (⋃ a, S.isBoundedAtImInftyGtModularForm a) := fun x hx => by
    obtain ⟨y, ry, -, subIsSymm⟩ := lamIdentity_37 (Set.mem_iUnion.1 hx).choose_spec
    exact h x _ y ry subIsSymm
  exact congrFun (Continuous.ext_on S.denseInProof_11 hf hg eq) x

theorem continuousExtOnEq_2 {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : S.X × S.X → Y} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ (x z : S.X) c y y', S.InlCondition y x.1 → S.InlCondition y' z.1 → S.A.SubmoduleSubmoduleConditionCondition_2 S.lam c y →
      S.A.SubmoduleSubmoduleConditionCondition_2 S.lam c y' → f (x, z) = g (x, z)) (x z : S.X) : f (x, z) = g (x, z) := by
  have eq : Set.EqOn f g ((⋃ a, S.isBoundedAtImInftyGtModularForm a) ×ˢ (⋃ a, S.isBoundedAtImInftyGtModularForm a)) := fun p hp => by
    obtain ⟨c, y, y', -, ry, hHyLamIdentity, -, -, subIsSymm, isSymmInProof_35⟩ := lamIdentity_18 hp.1 hp.2
    exact h p.1 p.2 c y y' ry hHyLamIdentity subIsSymm isSymmInProof_35
  exact congrFun (Continuous.ext_on (S.denseInProof_11.prod S.denseInProof_11) hf hg eq) (x, z)

theorem isometryGt (g : ProjectiveVarietiesImpl) : Isometry fun x : S.X => g • x := by
  refine Isometry.of_dist_eq fun x z => ?_
  show dist (S.filterInProof_13 g x.1) (S.filterInProof_13 g z.1) = dist x.1 z.1
  refine tendsto_nhds_unique (((S.inlConditionRep x).valuationStrictBound g).1.tendstoGtDist ((S.inlConditionRep z).valuationStrictBound g).1)
    (((S.inlConditionRep x).tendstoGtDist (S.inlConditionRep z)).congr fun i => ?_)
  exact congrArg (· / (S.lam i : ℝ)) ((S.A.toGaussianGeometry.isometryInProof_2 (g i)).dist_eq _ _).symm

theorem MetricSpaceBotGtMulActionRepData.ModelCondition.continuousInProof_27 {v : S.MetricSpaceBotGtMulActionRepData} (h : v.ModelCondition) : Continuous v.ν :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x z => by simpa using h.hDistBound x z).continuous
end IndepCondition

end ArithmeticProofFramework.Ultralimits

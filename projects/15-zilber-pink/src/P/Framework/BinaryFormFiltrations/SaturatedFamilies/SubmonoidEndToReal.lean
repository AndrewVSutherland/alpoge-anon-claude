module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.OnePoint
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IoiDegBound

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 RealValuedLattice
namespace BinaryForms
namespace OfLeAddMulInfiniteTheory
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {x y : submonoidEnd_2 Λ M} {ε δ : ℝ}

def submonoidEndToReal (x : submonoidEnd_2 Λ M) : ℝ := ∑ v ∈ N, submonoidEnd_2.isIntegralToSubring v (z v) x - x.ringHomEqSupport.toReal

theorem submonoidEndEqZero (s : OnePoint K) (y : M.F) : submonoidEnd_2.isIntegralToSubring s y (⊥ : submonoidEnd_2 Λ M) = 0 := by
  rw [← submonoidEnd_2.subEqBot_7, submonoidEnd_2.matrixIdentity_50, L2Filtration.botEqZero, matrixEqZero_2]
theorem submonoidEndIdentity_2 (s : OnePoint K) (y : M.F) : submonoidEnd_2.isIntegralToSubring s y (⊤ : submonoidEnd_2 Λ M) = y.firstMoment := by
  rw [← submonoidEnd_2.subEqTop_4, submonoidEnd_2.matrixIdentity_50, L2Filtration.topIdentity_3]
theorem botIdentity_7 : submonoidEnd_2.ringHomEqSupport (⊥ : submonoidEnd_2 Λ M) = 0 := by rw [← submonoidEnd_2.subEqBot_7]; exact submonoidEnd_2.valueEqZero_43 _
theorem submonoidEndEqZero_2 : submonoidEnd_2.ringHomEqSupport (⊤ : submonoidEnd_2 Λ M) = 0 := by rw [← submonoidEnd_2.subEqTop_4]; exact submonoidEnd_2.valueEqZero_43 _
theorem submonoidEndEqZero_3 : submonoidEndToReal N z (⊥ : submonoidEnd_2 Λ M) = 0 := by simp [submonoidEndToReal, submonoidEndEqZero, botIdentity_7]
theorem submonoidEndEqSum : submonoidEndToReal N z (⊤ : submonoidEnd_2 Λ M) = ∑ v ∈ N, (z v).firstMoment := by simp [submonoidEndToReal, submonoidEndIdentity_2, submonoidEndEqZero_2]

theorem submonoidEndDistinct (f : ℕ) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) : (submonoidEnd_2.gen Λ f 𝔟 h).ringHomEqSupport ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (submonoidEnd_2.genLeENNReal f 𝔟 h)

theorem eNNRealAddNeTopNe (hx : x.ringHomEqSupport ≠ ∞) (hy : y.ringHomEqSupport ≠ ∞) : (x ⊔ y).ringHomEqSupport ≠ ∞ ∧ (x ⊓ y).ringHomEqSupport ≠ ∞ :=
  ENNReal.add_ne_top.1 (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (submonoidEnd_2.addBound_63 x y))

theorem submonoidEndBound_20 (f : ℕ) {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) : onePoint Λ N z f 𝔟 ≤ submonoidEndToReal N z (submonoidEnd_2.gen Λ f 𝔟 h) := by
  simp only [onePoint, submonoidEndToReal, submonoidEnd_2.genIdentity_4]
  linarith [ENNReal.toReal_le_of_le_ofReal (div_nonneg 𝔟.valueNonneg_33 (Λ.Q f).coe_nonneg)
    (submonoidEnd_2.genLeENNReal (Λ := Λ) f 𝔟 h)]

theorem submonoidEndBound_21 (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : submonoidEnd_2 Λ M, rankDistance x y ≤ δ → ∑ v ∈ N, submonoidEnd_2.isIntegralToSubring v (z v) x ≤ ∑ v ∈ N, submonoidEnd_2.isIntegralToSubring v (z v) y + ε := by
  set S := ∑ v ∈ N, radius (z v)
  have hS : 0 ≤ S := Finset.sum_nonneg fun v _ => valueNonneg _
  refine ⟨(ε / (S + 1)) ^ 2, by positivity, fun x y hxy => ?_⟩
  have hr : √(rankDistance x y) ≤ ε / (S + 1) := (Real.sqrt_le_sqrt hxy).trans_eq
      (Real.sqrt_sq (by positivity))
  have key := Finset.sum_le_sum fun v (_ : v ∈ N) =>
    (submonoidEnd_2.subLeMatrix v (z v) x y).trans (mul_le_mul_of_nonneg_left hr (valueNonneg _))
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mul_div_assoc', le_div_iff₀ (by positivity)] at key
  nlinarith

theorem toRealBound_4 (y : submonoidEnd_2 Λ M) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : submonoidEnd_2 Λ M, x.ringHomEqSupport ≠ ∞ → rankDistance x y ≤ δ → y.ringHomEqSupport.toReal ≤ x.ringHomEqSupport.toReal + ε := by
  by_contra hno
  push Not at hno
  choose u hu using fun n : ℕ => hno (1 / (n + 1)) Nat.one_div_pos_of_nat
  have pos : 0 ≤ y.ringHomEqSupport.toReal - ε := by linarith [(hu 0).2.2, ENNReal.toReal_nonneg (a := (u 0).ringHomEqSupport)]
  have hle := submonoidEnd_2.cBound_2 u y (ENNReal.ofReal (y.ringHomEqSupport.toReal - ε))
    (squeeze_zero (fun n => valueNonneg_8 _ _) (fun n => (hu n).2.1)
      tendsto_one_div_add_atTop_nhds_zero_nat) fun n => by
    rw [← ENNReal.ofReal_toReal (hu n).1]
    exact ENNReal.ofReal_le_ofReal (by linarith [(hu n).2.2])
  linarith [ENNReal.toReal_le_of_le_ofReal pos hle]

theorem addBound_366 (y : submonoidEnd_2 Λ M) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : submonoidEnd_2 Λ M, x.ringHomEqSupport ≠ ∞ → rankDistance x y ≤ δ → submonoidEndToReal N z x ≤ submonoidEndToReal N z y + ε := by
  obtain ⟨δ₁, h₁, H₁⟩ := submonoidEndBound_21 N z (half_pos hε)
  obtain ⟨δ₂, h₂, H₂⟩ := toRealBound_4 y (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min h₁ h₂, fun x hx hxy => ?_⟩
  simp only [submonoidEndToReal]
  linarith [H₁ x y (hxy.trans (min_le_left _ _)), H₂ x hx (hxy.trans (min_le_right _ _))]

private theorem exists_liftImpl (f n : ℕ) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) : ∃ (𝔠 : SaturatedFamily M) (hc : 𝔠.HasFiniteDegree),
    submonoidEnd_2.gen Λ (f + n) 𝔠 hc = submonoidEnd_2.gen Λ f 𝔟 h ∧ 𝔠.degree / Λ.Q (f + n) = 𝔟.degree / Λ.Q f := by
  induction n with
  | zero => exact ⟨𝔟, h, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨𝔠, hc, e, d⟩ := ih
    refine ⟨𝔠.pull Λ, (𝔠.pullIdentity_2 Λ).2.1.2 hc, (submonoidEnd_2.subfieldEqAlgebraMap (f + n) hc).trans e, ?_⟩
    rw [← d, (𝔠.pullIdentity_2 Λ).2.2, ← add_assoc, addEqMul_6, NNReal.coe_mul, NNReal.coe_natCast,
      mul_div_mul_left _ _ (Nat.cast_ne_zero.2 Λ.q_pos.ne')]

theorem submonoidEndLeToReal (hx : x.ringHomEqSupport ≠ ∞) (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree),
    rankDistance (submonoidEnd_2.gen Λ f 𝔟 h) x ≤ ε ∧ 𝔟.degree / Λ.Q f ≤ x.ringHomEqSupport.toReal + ε := by
  obtain ⟨f₀, -, 𝔟, ⟨h, isOpenMemTarget⟩, hd⟩ := submonoidEnd_2.genEqAeval x hx hε 0
  refine eventually_atTop.2 ⟨f₀, fun f hf => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hf
  obtain ⟨𝔠, hc, e, d⟩ := exists_liftImpl f₀ n 𝔟 h
  refine ⟨𝔠, hc, ?_, d.le.trans hd⟩
  rw [e, supCommInfCommEq]
  exact (submonoidEnd_2.iffSubBoundMonotone _ _ _).2 isOpenMemTarget

theorem submonoidEndLeAdd (hx : x.ringHomEqSupport ≠ ∞) (hε : 0 < ε) (hδ : 0 < δ) : ∀ᶠ f in atTop, ∃ (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree),
    rankDistance (submonoidEnd_2.gen Λ f 𝔟 h) x ≤ δ ∧ submonoidEndToReal N z x ≤ onePoint Λ N z f 𝔟 + ε := by
  obtain ⟨η, hη, H⟩ := submonoidEndBound_21 N z (half_pos hε)
  have m := min_le_right δ (min η (ε / 2))
  filter_upwards [submonoidEndLeToReal hx (lt_min hδ (lt_min hη (half_pos hε)))] with f ⟨𝔟, h, isOpenMemTarget, hd⟩
  refine ⟨𝔟, h, isOpenMemTarget.trans (min_le_left _ _), ?_⟩
  have c := H x _ ((supCommInfCommEq _ _).le.trans (isOpenMemTarget.trans (m.trans (min_le_left _ _))))
  simp only [submonoidEndToReal, onePoint, submonoidEnd_2.genIdentity_4] at c ⊢
  linarith [m.trans (min_le_right η (ε / 2))]

private theorem submonoidEndBound_24 {M' : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M M') (a b : submonoidEnd_2 Λ M) :
    rankDistance (submonoidEnd_2.valueNonnegPolynomialLe d a) (submonoidEnd_2.valueNonnegPolynomialLe d b) ≤ rankDistance a b := by
  have h₁ := RealValuedLattice.strictMonotoneLe ((submonoidEnd_2.valueNonnegPolynomialLe d).mono.le_map_sup a b)
  have h₂ := RealValuedLattice.strictMonotoneLe ((submonoidEnd_2.valueNonnegPolynomialLe d).mono.map_inf_le a b)
  rw [submonoidEnd_2.clsIdentitySubmonoidEndEq] at h₁ h₂
  simp only [RealValuedLattice.rankDistance]
  linarith

section Bounded
variable {z} {R : ℝ} (hz : ∀ v, (z v).LowStepFtopData R)
include hz

theorem addBound_420 (hx : x.ringHomEqSupport ≠ ∞) (hy : y.ringHomEqSupport ≠ ∞) :
    submonoidEndToReal N z x + submonoidEndToReal N z y ≤ submonoidEndToReal N z (x ⊔ y) + submonoidEndToReal N z (x ⊓ y) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hFabInProof : 0 < ε / 4 := by positivity
  obtain ⟨δ₁, h₁, H₁⟩ := addBound_366 N z (x ⊔ y) hFabInProof
  obtain ⟨δ₂, h₂, H₂⟩ := addBound_366 N z (x ⊓ y) hFabInProof
  have hδ : 0 < min δ₁ δ₂ / 2 := by positivity
  obtain ⟨f, ⟨𝔞, ha, sumLeMul, uniformPointsSucc⟩, ⟨𝔟, hb, nb, dbImpl⟩⟩ :=
    ((submonoidEndLeAdd N z hx hFabInProof hδ).and (submonoidEndLeAdd N z hy hFabInProof hδ)).exists
  have j := submonoidEnd_2.genIdentity_8 f ha hb ▸ submonoidEndBound_20 (Λ := Λ) N z f (ha.algebraicIndependentAlgebraic hb)
  have i := submonoidEnd_2.genIdentity_2 f ha hb ▸ submonoidEndBound_20 (Λ := Λ) N z f (ha.degreeOfLeN hb)
  set a := submonoidEnd_2.gen Λ f 𝔞 ha
  set b := submonoidEnd_2.gen Λ f 𝔟 hb
  have isOpenMemTarget := addBound_35 a x b y
  have := valueNonneg_8 (a ⊔ b) (x ⊔ y)
  have := valueNonneg_8 (a ⊓ b) (x ⊓ y)
  have := min_le_left δ₁ δ₂
  have := min_le_right δ₁ δ₂
  have fab := eNNRealAddNeTopNe (submonoidEndDistinct (Λ := Λ) f 𝔞 ha) (submonoidEndDistinct (Λ := Λ) f 𝔟 hb)
  linarith [addBound_137 Λ (N := N) hz f ha hb, H₁ _ fab.1 (by linarith),
    H₂ _ fab.2 (by linarith)]

theorem submonoidEndBound_13 {M' : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M M') (hx : x.ringHomEqSupport ≠ ∞) :
    submonoidEndToReal N z x ≤ submonoidEndToReal N (fun v => d.mapFiltration (z v)) (submonoidEnd_2.valueNonnegPolynomialLe d x) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, H⟩ := addBound_366 N (fun v => d.mapFiltration (z v)) (submonoidEnd_2.valueNonnegPolynomialLe d x) (half_pos hε)
  obtain ⟨f, 𝔟, h, isOpenMemTarget, hd⟩ := (submonoidEndLeAdd N z hx (half_pos hε) hδ).exists
  have ddImpl := matrixIdentityDivLeDivOfNonnegLe Λ (N := N) d hz f h
  have le := submonoidEnd_2.genIdentity_15 d f h ▸
    submonoidEndBound_20 (Λ := Λ) N (fun v => d.mapFiltration (z v)) f (𝔟.tendstoIdentity_2 d h).1
  linarith [H _ (ne_top_of_le_ne_top (submonoidEndDistinct f 𝔟 h) (submonoidEnd_2.finGenLe d _))
    ((submonoidEndBound_24 d _ _).trans isOpenMemTarget)]
end Bounded

theorem submonoidEndIdentity (s : OnePoint K) (y : M.F) (x : submonoidEnd_2 Λ M) : submonoidEnd.isIntegralToSubring s y (L2Filtration.ofLatticeElement x) = submonoidEnd_2.isIntegralToSubring s y x :=
  L2Filtration.stepIocEq (submonoidEndEqZero s y) x

theorem continuousInProof_8 (s : OnePoint K) (x : submonoidEnd_2 Λ M) : Continuous fun y : M.F => submonoidEnd_2.isIntegralToSubring s y x := by
  refine (LipschitzWith.of_le_add_mul' (radius (L2Filtration.ofLatticeElement x : submonoidEnd Λ M)) fun y y' => ?_).continuous
  rw [← submonoidEndIdentity, ← submonoidEndIdentity]
  linarith [submonoidEnd.subLeDist (L2Filtration.ofLatticeElement x) s y y']

theorem tendstoGeAtTop_3 (x : submonoidEnd_2 Λ M) :
    Tendsto (fun A : ℝ≥0 => submonoidEndToReal N (fun v => (z v).truncate A) x) atTop (𝓝 (submonoidEndToReal N z x)) := by
  simp only [submonoidEndToReal]
  exact (tendsto_finsetSum _ fun v _ => ((continuousInProof_8 v x).tendsto (z v)).comp
      (L2Filtration.tendstoGeAtTop (z v))).sub_const _

theorem addBound_212 (hx : x.ringHomEqSupport ≠ ∞) (hy : y.ringHomEqSupport ≠ ∞) :
    submonoidEndToReal N z x + submonoidEndToReal N z y ≤ submonoidEndToReal N z (x ⊔ y) + submonoidEndToReal N z (x ⊓ y) :=
  le_of_tendsto_of_tendsto' ((tendstoGeAtTop_3 N z x).add (tendstoGeAtTop_3 N z y))
    ((tendstoGeAtTop_3 N z _).add (tendstoGeAtTop_3 N z _))
    fun A => addBound_420 N (fun v => L2Filtration.lowIteEqLeft (z v) A) hx hy

theorem submonoidEndBound_5 {M' : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M M') (hx : x.ringHomEqSupport ≠ ∞) :
    submonoidEndToReal N z x ≤ submonoidEndToReal N (fun v => d.mapFiltration (z v)) (submonoidEnd_2.valueNonnegPolynomialLe d x) := by
  have clip (A : ℝ≥0) (y : M.F) : d.mapFiltration (y.truncate A) = (d.mapFiltration y).truncate A := L2Filtration.stepIdentityApplyIteEq_2 _ _ _ A y
  refine le_of_tendsto_of_tendsto' (tendstoGeAtTop_3 N z x) ?_
    fun A => submonoidEndBound_13 N (fun v => L2Filtration.lowIteEqLeft (z v) A) d hx
  simpa only [clip] using tendstoGeAtTop_3 N (fun v => d.mapFiltration (z v)) (submonoidEnd_2.valueNonnegPolynomialLe d x)

end OfLeAddMulInfiniteTheory
end BinaryForms
end ArithmeticProofFramework

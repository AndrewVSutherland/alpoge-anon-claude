module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.Trunc
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.MatrixIdentity
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

private theorem integralIdentity_26 {f f' : ℝ → ℝ} (hf : Integrable f) (R : ℝ) (low : ∀ a ≤ R, f' a = f a)
    (high : ∀ a > R, f' a = f (a - 1)) : ∫ a, f' a = (∫ a, f a) + ∫ a in (R - 1)..R, f a := by
  have e : f' = fun a => (Set.Iic R).indicator f a + (Set.Ioi (R - 1)).indicator f (a - 1) := by
    funext a
    rcases le_or_gt a R with h | h
    · simp [h, h.not_gt, low a h]
    · simp [h, h.not_ge, high a h]
  rw [e, integral_add (hf.indicator measurableSet_Iic) ((hf.indicator measurableSet_Ioi).comp_sub_right 1),
    integral_sub_right_eq_self (fun a => (Set.Ioi (R - 1)).indicator f a), integral_indicator measurableSet_Iic,
    integral_indicator measurableSet_Ioi, ← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn,
    ← intervalIntegral.integral_Iic_add_Ioi (b := R - 1) hf.integrableOn hf.integrableOn]
  ring

private theorem tendstoGtAtTop_71 {c : ℕ → ℝ} {N : ℕ} {m : ℝ} (h : ∀ q ≥ N, c (q + 1) = c q + m) :
    Tendsto (fun q : ℕ => c q / q) atTop (𝓝 m) := by
  have lin : ∀ q ≥ N, c q = c N + (q - N) * m := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => simp
    | succ q hq ih => rw [h q hq, ih]; push_cast; ring
  have lim := (tendsto_const_div_atTop_nhds_zero_nat (c N - N * m)).const_add m
  refine (add_zero m ▸ lim).congr' ((eventually_gt_atTop N).mono fun q hq => ?_)
  have : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  dsimp only
  rw [lin q hq.le]
  field_simp
  ring

private theorem existsTendstoAtTop_2 {c : ℕ → ℝ}
    (h : ∀ ε > 0, ∃ (c' : ℕ → ℝ) (m : ℝ), Tendsto c' atTop (𝓝 m) ∧ ∀ q, |c q - c' q| ≤ ε) :
    ∃ m, Tendsto c atTop (𝓝 m) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨c', m, hm, hc⟩ := h (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hm.cauchySeq (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := abs_le.1 (hc n)
  have h2 := abs_le.1 (hc N)
  have h3 := abs_lt.1 (Real.dist_eq _ _ ▸ hN n hn)
  rw [Real.dist_eq]
  exact abs_lt.2 ⟨by linarith, by linarith⟩

section
variable {J : Type} [Fintype J]
theorem distIdentity_61 (x y : J → M.F) : dist (subInProof_42 x) (subInProof_42 y) ^ 2 = ∑ j, dist (x j) (y j) ^ 2 := by
  simp only [integrableOnEqIoi, ← matrixEqPow, matrixIdentity_142]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

theorem stepExactsGt (S : J → M.Sub Unit) : L2Filtration.ofLatticeElement (piSubspace S) = subInProof_42 fun j => L2Filtration.ofLatticeElement (S j) := by
  ext1; funext a
  show _ = piSubspace fun j => (L2Filtration.ofLatticeElement (S j)).step a
  by_cases h0 : a ≤ 0 <;> by_cases h1 : a ≤ 1 <;> simp [L2Filtration.stepEqBot_2, h0, h1, subEqTop, subEqBot_6]
end

theorem stepIdentity_13 (z : M.F) (q : ℕ) (a : ℝ) : (subInProof_25 z q).step a = piSubspace fun i : Fin q => z.step (a - (i : ℕ)) := by
  simp only [subInProof_25, ← L2Filtration.natAbsEqStep]
  rfl

theorem distIdentity_40 (z z' : M.F) (q : ℕ) : dist (subInProof_25 z q) (subInProof_25 z' q) = √q * dist z z' := by
  rw [← Real.sqrt_sq dist_nonneg, subInProof_25, subInProof_25, distIdentity_61]
  simp only [L2Filtration.distIdentity_17, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.sqrt_mul q.cast_nonneg, Real.sqrt_sq dist_nonneg]

theorem lowTopLeIff {z : M.F} {R : ℕ} (h : IsIntegerStepWithin z R) : z.LowStepFtopData R := by
  refine ⟨fun a ha => eq_top_iff.2 (h.2.1 ▸ z.anti ha), fun a ha => ?_⟩
  have c : (R : ℝ) + 1 ≤ ⌈a⌉ := by
    exact_mod_cast (Int.add_one_le_iff.2 (Int.lt_ceil.2 (by exact_mod_cast ha)) : (R : ℤ) + 1 ≤ ⌈a⌉)
  rw [h.1 a]
  exact eq_bot_iff.2 (h.2.2 ▸ z.anti c)

namespace SaturatedFamily
variable (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K}

def matrixInProof_209 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (q : ℕ) : ℝ :=
  conePairing (subInProof_25 z q) (L2Filtration.ofLatticeElement (𝔟.supportMemIdeal g q)) - conePairing (subInProof_25 (0 : M.F) q) (L2Filtration.ofLatticeElement (𝔟.supportMemIdeal g q))

def stepInProof_5 (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (z : M.F) (a : ℝ) : ℝ := 𝔟.truncInProof g q fun i => z.step (a - i)

private theorem stepIdentity_88 (q : ℕ) (z : M.F) (a : ℝ) :
    RealValuedLattice.val (𝔟.supportMemIdeal g q ⊓ (subInProof_25 z q).step a) = 𝔟.stepInProof_5 g q z a := by
  rw [stepIdentity_13]
  rfl

theorem integrableGtStep_11 (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (z z' : M.F) :
    Integrable fun a => 𝔟.stepInProof_5 g q z a - 𝔟.stepInProof_5 g q z' a := by
  refine ((L2Filtration.integrableGtStep (𝔟.supportMemIdeal g q) (subInProof_25 z q)).sub
    (L2Filtration.integrableGtStep (𝔟.supportMemIdeal g q) (subInProof_25 z' q))).congr (.of_forall fun a => ?_)
  simp only [Pi.sub_apply, stepIdentity_88, sub_sub_sub_cancel_right]

theorem matrixEqStep (g : Matrix (Fin 2) (Fin 2) K) (z z' : M.F) (q : ℕ) :
    𝔟.matrixInProof_209 g z q - 𝔟.matrixInProof_209 g z' q = ∫ a, (𝔟.stepInProof_5 g q z a - 𝔟.stepInProof_5 g q z' a) := by
  rw [matrixInProof_209, matrixInProof_209, sub_sub_sub_cancel_right, matrixIdentity, matrixIdentity (subInProof_25 z' q), L2Filtration.stepIdentity_3,
    L2Filtration.stepIdentity_3, ← integral_sub (L2Filtration.integrableGtStep _ _) (L2Filtration.integrableGtStep _ _)]
  simp only [stepIdentity_88, sub_sub_sub_cancel_right]

theorem matrixEqZero_32 (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : 𝔟.matrixInProof_209 g 0 q = 0 := sub_self _

theorem integrableEqStep_2 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (q : ℕ) :
    𝔟.matrixInProof_209 g z q = ∫ a, (𝔟.stepInProof_5 g q z a - 𝔟.stepInProof_5 g q 0 a) := by
  rw [← matrixEqStep, matrixEqZero_32, sub_zero]

variable (hg : g.det ≠ 0)
include hg

theorem stepIdentity_78 {z : M.F} {R : ℝ} (hz : z.LowStepFtopData R) {q : ℕ} {a : ℝ} (h : a ≤ q - R) (n : ℕ) :
    𝔟.stepInProof_5 g (q + n) z a = 𝔟.stepInProof_5 g q z a + n * 𝔟.rank :=
  𝔟.addIdentity_177 hg (fun i hi => hz.low _ (by have : (q : ℝ) ≤ i := (by exact_mod_cast hi); linarith)) n

theorem stepIdentity_72 {z : M.F} {R : ℝ} (hz : z.LowStepFtopData R) (q : ℕ) {a : ℝ} (h : R < a) :
    𝔟.stepInProof_5 g (q + 1) z a = 𝔟.stepInProof_5 g q z (a - 1) := by
  rw [stepInProof_5, 𝔟.addIdentity_150 hg (X := fun i : ℕ => z.step (a - i)) (by simpa using hz.high a h)]
  simp [stepInProof_5, sub_add_eq_sub_sub_swap]

theorem stepEqMul {R : ℕ} {a : ℝ} (h : a ∈ Set.Ioc (R - 1 : ℝ) R) : 𝔟.stepInProof_5 g (2 * R) 0 a = R * 𝔟.rank := by
  have top : ∀ i ≥ R, (0 : M.F).step (a - i) = ⊤ := fun i hi => by
    rw [L2Filtration.stepEqBot, ite_eq_left (by linarith [h.2, show (R : ℝ) ≤ i by exact_mod_cast hi])]
  have bot : ∀ i < R, (0 : M.F).step (a - i) = ⊥ := fun i hi => by
    rw [L2Filtration.stepEqBot, ite_eq_right (not_le.2 (by linarith [h.1, show (i : ℝ) + 1 ≤ R by exact_mod_cast hi]))]
  rw [stepInProof_5, two_mul, 𝔟.addIdentity_246 hg R (X := fun i : ℕ => (0 : M.F).step (a - i)) bot]
  simpa [𝔟.valueEqZero_173] using 𝔟.addIdentity_177 hg (q := 0)
    (X := fun i : ℕ => (0 : M.F).step (a - ↑(i + R))) (fun i _ => top _ (by omega)) R

theorem matrixIdentity_699 {z : M.F} {R : ℕ} (hz : z.LowStepFtopData R) {q : ℕ} (hq : 2 * R ≤ q) : 𝔟.matrixInProof_209 g z (q + 1) =
    𝔟.matrixInProof_209 g z q + ∫ a in (R - 1 : ℝ)..R, (𝔟.stepInProof_5 g (2 * R) z a - R * 𝔟.rank) := by
  have h0 : (0 : M.F).LowStepFtopData R := L2Filtration.antiInProof.mono (Nat.cast_nonneg R)
  have hq' : (R : ℝ) ≤ q - R := by linarith [show (2 * R : ℝ) ≤ q by exact_mod_cast hq]
  rw [integrableEqStep_2, integrableEqStep_2]
  refine (integralIdentity_26 (𝔟.integrableGtStep_11 g q z 0) R (fun a ha => ?_) (fun a ha => ?_)).trans
    (congrArg _ (intervalIntegral.integral_congr_ae (.of_forall fun a ha => ?_)))
  · rw [𝔟.stepIdentity_78 hg hz (ha.trans hq') 1, 𝔟.stepIdentity_78 hg h0 (ha.trans hq') 1]
    ring
  · rw [𝔟.stepIdentity_72 hg hz q ha, 𝔟.stepIdentity_72 hg h0 q ha]
  rw [Set.uIoc_of_le (by linarith)] at ha
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hq
  have le : a ≤ ((2 * R : ℕ) : ℝ) - R := by push_cast; linarith [ha.2]
  rw [𝔟.stepIdentity_78 hg hz le, 𝔟.stepIdentity_78 hg h0 le, 𝔟.stepEqMul hg ha]
  ring

theorem matrixDist (z z' : M.F) (q : ℕ) :
    |𝔟.matrixInProof_209 g z q / q - 𝔟.matrixInProof_209 g z' q / q| ≤ √𝔟.rank * dist z z' := by
  rcases q.eq_zero_or_pos with rfl | hq
  · simp
    positivity
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hn : radius (L2Filtration.ofLatticeElement (𝔟.supportMemIdeal g q)) = √q * √𝔟.rank := by
    rw [← Real.sqrt_mul hq'.le, ← 𝔟.mulIdentity_17 (g := g) hg q, ← Real.sqrt_sq (valueNonneg (L2Filtration.ofLatticeElement (𝔟.supportMemIdeal g q))),
      L2Filtration.powIdentity_5]
    rfl
  rw [← sub_div, abs_div, abs_of_pos hq', div_le_iff₀ hq', matrixInProof_209, matrixInProof_209, sub_sub_sub_cancel_right,
    matrixIdentity (subInProof_25 z q), matrixIdentity (subInProof_25 z' q)]
  refine (matrixLeDist_2 _ _ _).trans (le_of_eq ?_)
  rw [hn, distIdentity_40]
  linear_combination (√𝔟.rank * dist z z') * Real.mul_self_sqrt hq'.le

theorem tendstoGtMatrix_19 {z : M.F} {R : ℕ} (hz : z.LowStepFtopData R) : Tendsto (fun q : ℕ => 𝔟.matrixInProof_209 g z q / q)
    atTop (𝓝 (∫ a in (R - 1 : ℝ)..R, (𝔟.stepInProof_5 g (2 * R) z a - R * 𝔟.rank))) :=
  tendstoGtAtTop_71 fun _ hq => 𝔟.matrixIdentity_699 hg hz hq

theorem tendstoGtMatrix_3 (z : M.F) : Tendsto (fun q : ℕ => 𝔟.matrixInProof_209 g z q / q) atTop (𝓝 (𝔟.isIntegralToSubring g z)) := by
  refine tendsto_nhds_limUnder (existsTendstoAtTop_2 fun ε hε => ?_)
  obtain ⟨n, hn⟩ := (((L2Filtration.tendstoGeAtTop z).comp tendsto_natCast_atTop_atTop).eventually
    (Metric.ball_mem_nhds z (by positivity : 0 < ε / (√𝔟.rank + 1)))).exists
  refine ⟨_, _, 𝔟.tendstoGtMatrix_19 hg (R := n) (by simpa using L2Filtration.lowIteEqLeft z n), fun q => ?_⟩
  refine (𝔟.matrixDist hg z _ q).trans
    ((mul_le_mul_of_nonneg_left (Metric.mem_ball'.1 hn).le (Real.sqrt_nonneg _)).trans ?_)
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  linarith

theorem stepIdentity_47 {z : M.F} {R : ℕ} (hz : z.LowStepFtopData R) :
    𝔟.isIntegralToSubring g z = ∫ a in (R - 1 : ℝ)..R, (𝔟.stepInProof_5 g (2 * R) z a - R * 𝔟.rank) :=
  tendsto_nhds_unique (𝔟.tendstoGtMatrix_3 hg z) (𝔟.tendstoGtMatrix_19 hg hz)

theorem subLeDist_18 (z z' : M.F) : |𝔟.isIntegralToSubring g z - 𝔟.isIntegralToSubring g z'| ≤ √𝔟.rank * dist z z' :=
  le_of_tendsto ((𝔟.tendstoGtMatrix_3 hg z).sub (𝔟.tendstoGtMatrix_3 hg z')).abs
    (.of_forall fun q => 𝔟.matrixDist hg z z' q)

end SaturatedFamily
end BinaryForms
end ArithmeticProofFramework

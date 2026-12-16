module

public import P.BinaryFormInterpolation.InterpolationDegreeBounds.NodeModLt
import P.Framework.SubmoduleSystems.L2Filtrations.MemLpGtMeasure
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction MeasureTheory

theorem rangeIdentity_322.rangeIdentity_258 (V : ℕ → ℝ) (M : ℕ) :
    ∑ j ∈ Finset.range (M + 1), (V j - V (j + 1)) * (j : ℝ) ^ 2 =
      ∑ n ∈ Finset.range M, (2 * (n : ℝ) + 1) * V (n + 1) - (M : ℝ) ^ 2 * V (M + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    push_cast
    ring

namespace NodeInjInjectiveNodeData

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInjInjectiveNodeData A k)

theorem mulIdentity_120 : F.E.sumR = k * F.intermediateFieldFrame := by
  simp [BinaryForms.Data.sumR, F.arrIdentityIdentity]

theorem natAbsEqToNat_2 {p : ℚ × ℚ} (hp : F.E.subalgebraMvPolynomial p) (a : ℝ) :
    ((F.E.ringHomBound p).shift F.E.sumR).step a =
      (F.E.sections ((2 * (F.E.sumR : ℤ) - ⌈a⌉ + 1).toNat)).map (monomialRow p _) := by
  rw [L2Filtration.natAbsEqStep, F.E.toData.stepEqComapDistinct hp]
  have h : F.E.toData.sectionCoeffCountAt (a - (F.E.sumR : ℝ)) = (2 * (F.E.sumR : ℤ) - ⌈a⌉ + 1).toNat := by
    simp only [BinaryForms.Data.sectionCoeffCountAt, Int.ceil_sub_natCast]
    congr 1
    ring
  rw [h]

theorem natAbsIdentity_42 {p : ℚ × ℚ} (hp : F.E.subalgebraMvPolynomial p) {a b : ℝ} (h : ⌈a⌉ = ⌈b⌉) :
    ((F.E.ringHomBound p).shift F.E.sumR).step a = ((F.E.ringHomBound p).shift F.E.sumR).step b := by
  rw [F.natAbsEqToNat_2 hp, F.natAbsEqToNat_2 hp, h]

theorem natAbsEqSub_2 {p : ℚ × ℚ} (hp : F.E.subalgebraMvPolynomial p) {a : ℝ} (ha : a ≤ 0) :
    val (((F.E.ringHomBound p).shift F.E.sumR).step a) = val (⊤ : A.M.Sub Unit) := by
  have hc : ⌈a⌉ ≤ 0 := Int.ceil_le.2 (by simpa using ha)
  rw [F.natAbsEqToNat_2 hp, F.E.toData.topIdentity_12 hp (by omega)]

theorem natAbsEqZero {p : ℚ × ℚ} (hp : F.E.subalgebraMvPolynomial p) {a : ℝ} (ha : 2 * (F.E.sumR : ℝ) < a) :
    val (((F.E.ringHomBound p).shift F.E.sumR).step a) = 0 := by
  have hc : 2 * (F.E.sumR : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by push_cast; exact ha)
  have h0 : (2 * (F.E.sumR : ℤ) - ⌈a⌉ + 1).toNat = 0 := by omega
  rw [F.natAbsEqToNat_2 hp, FiniteMassSubmoduleSystem.subCardEq, F.E.toData.matrixZModIdentity_5 hp, h0]
  simp [BinaryForms.Data.matrixZMod]

theorem natAbsEqMatrixZMod_2 {p : ℚ × ℚ} (hp : F.E.subalgebraMvPolynomial p) {n : ℕ} (hn : n < 2 * F.E.sumR) :
    val (((F.E.ringHomBound p).shift F.E.sumR).step ((n : ℝ) + 1)) = F.E.matrixZMod (2 * F.E.sumR - n) := by
  rw [F.natAbsEqToNat_2 hp, FiniteMassSubmoduleSystem.subCardEq, F.E.toData.matrixZModIdentity_5 hp]
  have h1 : ⌈(n : ℝ) + 1⌉ = (n : ℤ) + 1 := by rw [Int.ceil_add_one, Int.ceil_natCast]
  rw [h1]
  congr 1
  omega

theorem matrixZModNonneg {p : ℚ × ℚ} (hp : F.E.subalgebraMvPolynomial p) (e : ℕ) : 0 ≤ F.E.matrixZMod e := by
  rw [← F.E.toData.matrixZModIdentity_5 hp e, ← FiniteMassSubmoduleSystem.subCardEq]
  exact L2Filtration.padicValRatNonneg _

theorem matrixZModLeOne {p : ℚ × ℚ} (hp : F.E.subalgebraMvPolynomial p) (e : ℕ) : F.E.matrixZMod e ≤ 1 := by
  rw [← F.E.toData.matrixZModIdentity_5 hp e, ← FiniteMassSubmoduleSystem.subCardEq, ← A.mass, ← FiniteMassSubmoduleSystem.matrixEqRange]
  exact L2Filtration.leTopOrdNonnegLe _

theorem natAbsEqMatrixZMod {p : ℚ × ℚ} (hp : F.E.subalgebraMvPolynomial p) :
    radius ((F.E.ringHomBound p).shift F.E.sumR) ^ 2 =
      ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), (2 * (n : ℝ) + 1) * F.E.matrixZMod ((k * (2 * F.intermediateFieldFrame)) - n) := by
  have hN : k * (2 * F.intermediateFieldFrame) = 2 * F.E.sumR := by rw [F.mulIdentity_120]; ring
  obtain ⟨V, hV⟩ : ∃ V : ℕ → ℝ, V = fun j : ℕ => val (((F.E.ringHomBound p).shift F.E.sumR).step (j : ℝ)) := ⟨_, rfl⟩
  have hw : ∀ j : ℕ, 0 ≤ V j - V (j + 1) := fun j => by
    rw [hV]
    dsimp only
    push_cast
    exact sub_nonneg.2 (L2Filtration.strictMonotoneLe (((F.E.ringHomBound p).shift F.E.sumR).anti (by linarith)))
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure ℝ,
      μ = ∑ j ∈ Finset.range (2 * F.E.sumR + 1), ENNReal.ofReal (V j - V (j + 1)) • Measure.dirac (j : ℝ) :=
    ⟨_, rfl⟩
  haveI : IsFiniteMeasure μ := ⟨by
    rw [hμ, Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.2 fun j _ => by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hPowEqMatrix : ((F.E.ringHomBound p).shift F.E.sumR).rankMeasure = μ := by
    refine L2Filtration.measureExtOfIciEq _ fun a => ?_
    have htermImpl : ∀ j ∈ Finset.range (2 * F.E.sumR + 1),
        (ENNReal.ofReal (V j - V (j + 1)) • Measure.dirac (j : ℝ)) (Set.Ici a) =
          ENNReal.ofReal (val (((F.E.ringHomBound p).shift F.E.sumR).step (max a (j : ℝ))) -
            val (((F.E.ringHomBound p).shift F.E.sumR).step (max a ((j + 1 : ℕ) : ℝ)))) := by
      intro j _
      rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ici, hV]
      dsimp only
      push_cast
      by_cases haj : a ≤ (j : ℝ)
      · rw [Set.indicator_of_mem (show (j : ℝ) ∈ Set.Ici a from haj), Pi.one_apply, mul_one,
          max_eq_right haj, max_eq_right (by linarith)]
      · push_neg at haj
        rw [Set.indicator_of_notMem (show (j : ℝ) ∉ Set.Ici a from not_le.2 haj), mul_zero,
          max_eq_left haj.le]
        by_cases ha1Impl : a ≤ (j : ℝ) + 1
        · have h1 : ⌈a⌉ = (j : ℤ) + 1 := by
            rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
          have h2 : ⌈(j : ℝ) + 1⌉ = (j : ℤ) + 1 := by rw [Int.ceil_add_one, Int.ceil_natCast]
          rw [max_eq_right ha1Impl, F.natAbsIdentity_42 hp (h1.trans h2.symm), sub_self, ENNReal.ofReal_zero]
        · push_neg at ha1Impl
          rw [max_eq_left ha1Impl.le, sub_self, ENNReal.ofReal_zero]
    have hnn : ∀ j ∈ Finset.range (2 * F.E.sumR + 1),
        0 ≤ val (((F.E.ringHomBound p).shift F.E.sumR).step (max a (j : ℝ))) -
          val (((F.E.ringHomBound p).shift F.E.sumR).step (max a ((j + 1 : ℕ) : ℝ))) := fun j _ =>
      sub_nonneg.2 (L2Filtration.strictMonotoneLe (((F.E.ringHomBound p).shift F.E.sumR).anti
        (max_le_max le_rfl (by push_cast; linarith))))
    rw [measureReal_def, hμ, Measure.finsetSum_apply, Finset.sum_congr rfl htermImpl,
      ← ENNReal.ofReal_sum_of_nonneg hnn, ENNReal.toReal_ofReal (Finset.sum_nonneg hnn)]
    have hSeqEqRange := Finset.sum_range_sub'
      (fun j : ℕ => val (((F.E.ringHomBound p).shift F.E.sumR).step (max a (j : ℝ)))) (2 * F.E.sumR + 1)
    rw [hSeqEqRange, F.natAbsEqZero hp (a := max a ((2 * F.E.sumR + 1 : ℕ) : ℝ))
      (lt_of_lt_of_le (by push_cast; linarith) (le_max_right _ _)), sub_zero]
    by_cases ha : a ≤ 0
    · rw [Nat.cast_zero, max_eq_right ha, F.natAbsEqSub_2 hp le_rfl, F.natAbsEqSub_2 hp ha]
    · push_neg at ha
      rw [Nat.cast_zero, max_eq_left ha.le]
  rw [L2Filtration.powEqIntegral, hPowEqMatrix, hμ,
    integral_finsetSum_measure (fun j _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  rw [Finset.sum_congr rfl fun j _ => by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw j), smul_eq_mul]]
  rw [rangeIdentity_322.rangeIdentity_258 V (2 * F.E.sumR)]
  have hV0 : V (2 * F.E.sumR + 1) = 0 := by
    rw [hV]
    exact F.natAbsEqZero hp (by push_cast; linarith)
  rw [hV0, mul_zero, sub_zero,
    Fin.sum_univ_eq_sum_range (fun n => (2 * (n : ℝ) + 1) * F.E.matrixZMod (k * (2 * F.intermediateFieldFrame) - n)), hN]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_range] at hn
  rw [hV]
  dsimp only
  push_cast
  rw [F.natAbsEqMatrixZMod_2 hp hn]

theorem matrixZModLeNatAbs {p : ℚ × ℚ} (hp : F.E.subalgebraMvPolynomial p) :
    ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), (((n : ℕ) / k : ℕ) : ℝ) * F.E.matrixZMod ((k * (2 * F.intermediateFieldFrame)) - n) ≤
      radius ((F.E.ringHomBound p).shift F.E.sumR) ^ 2 / (2 * k) := by
  rw [F.natAbsEqMatrixZMod hp, Finset.sum_div]
  refine Finset.sum_le_sum fun n _ => ?_
  have hρ := F.matrixZModNonneg hp (k * (2 * F.intermediateFieldFrame) - n)
  rcases Nat.eq_zero_or_pos k with hk | hk
  · have := n.2
    simp [hk] at this
  · have hValueEqZero_15 : (0 : ℝ) < k := by exact_mod_cast hk
    have h1 : (((n : ℕ) / k : ℕ) :    ℝ) ≤ (2 * (n : ℝ) + 1) / (2 * k) :=
      calc (((n : ℕ) / k : ℕ) : ℝ)    ≤ ((n : ℕ) : ℝ) / k := Nat.cast_div_le
        _ ≤ (2 * (n : ℝ) + 1) / (2    * k) := by
          rw [div_le_div_iff₀ hValueEqZero_15 (by positivity)]
          nlinarith
    calc (((n : ℕ) / k : ℕ) : ℝ) *    F.E.matrixZMod (k * (2 * F.intermediateFieldFrame) - n)
        ≤ (2 * (n : ℝ) + 1) / (2 *    k) * F.E.matrixZMod (k * (2 * F.intermediateFieldFrame) - n) :=
          mul_le_mul_of_nonneg_right  h1 hρ
      _ = (2 * (n : ℝ) + 1) * F.E.matrixZMod (k * (2 * F.intermediateFieldFrame) - n) / (2 * k) := by ring

theorem natAbsLeMatrixZMod {p : ℚ × ℚ} (hp : F.E.subalgebraMvPolynomial p) :
    radius ((F.E.ringHomBound p).shift F.E.sumR) ^ 2 / (2 * k) - 2 * k * (2 * F.intermediateFieldFrame : ℕ) ≤
      ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), ((n : ℝ) / k - 1) * F.E.matrixZMod ((k * (2 * F.intermediateFieldFrame)) - n) := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp
  have hValueEqZero_15 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [F.natAbsEqMatrixZMod hp]
  have hS : ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), F.E.matrixZMod (k * (2 * F.intermediateFieldFrame) - n) ≤ (k : ℝ) * (2 * F.intermediateFieldFrame) := by
    calc ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), F.E.matrixZMod (k * (2 * F.intermediateFieldFrame) - n)
        ≤ ∑ _n : Fin (k * (2 * F.intermediateFieldFrame)), (1 : ℝ) := Finset.sum_le_sum fun n _ => F.matrixZModLeOne hp _
      _ = (k : ℝ) * (2 * F.intermediateFieldFrame) := by simp
  have hS0 : 0 ≤ ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), F.E.matrixZMod (k * (2 * F.intermediateFieldFrame) - n) :=
    Finset.sum_nonneg fun n _ => F.matrixZModNonneg hp _
  have heq : ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), ((n : ℝ) / k - 1) * F.E.matrixZMod (k * (2 * F.intermediateFieldFrame) - n) =
      (∑ n : Fin (k * (2 * F.intermediateFieldFrame)), (2 * (n : ℝ) + 1) * F.E.matrixZMod (k * (2 * F.intermediateFieldFrame) - n)) / (2 * k) -
        (1 + 1 / (2 * k)) * ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), F.E.matrixZMod (k * (2 * F.intermediateFieldFrame) - n) := by
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    field_simp
    ring
  rw [heq]
  have hAddLePmin : 1 / (2 * (k : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hm : 1 / (2 * (k : ℝ)) * ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), F.E.matrixZMod (k * (2 * F.intermediateFieldFrame) - n) ≤
      1 / 2 * ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), F.E.matrixZMod (k * (2 * F.intermediateFieldFrame) - n) :=
    mul_le_mul_of_nonneg_right hAddLePmin hS0
  have hR0Impl : (0 : ℝ) ≤ (k : ℝ) * (2 * F.intermediateFieldFrame) := by positivity
  push_cast
  nlinarith

end NodeInjInjectiveNodeData

end ArtinLSeries.NodeInterpolation


module

public import P.BinaryFormInterpolation.InterpolationDegreeBounds.NodeModLt
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.StepBound
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SqrtBound
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.LimUnderLeMatrix
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.PadicValIntBound
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SchemeSetting
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl
import P.Framework.SubmoduleSystems.CAT0Geometry.FilterEqLim
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound
import P.Framework.SubmoduleSystems.MeasuredSystems.FiniteMassSubmoduleSystemSub

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction MeasureTheory

private theorem rangeEqAdd_17 {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ}
    (D : BinaryForms.Data M k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ}
    (hz : IsIntegerStepWithin z R) (hCardLeR : 1 ≤ D.sumR) :
    ∑ e ∈ Finset.range (2 * D.sumR), (D.saturatedHull (e + 1)).matrixLimUnder g z R = D.saturatedFiltration.matrixLimUnder g z R + D.sumR * z.firstMoment := by
  set f : ℝ → ℝ := fun a => (D.saturatedFiltration.step a).matrixLimUnder g z R - if a < 0 then z.firstMoment else 0 with hf
  have hint : Integrable f :=
    AntiSumRangeSuccTheory.integrableGtStep_4 D.saturatedFiltration (fun b => b.matrixLimUnder g z R)
      (by
        show (SaturatedFamily.const (⊥ : M.Sub Unit)).matrixLimUnder g z R = 0
        rw [AntiSumRangeSuccTheory.constEqMatrix hg hz]; exact ValBotLintegralLiminfLeTheory.matrixEqZero_16 _)
      (by
        show (SaturatedFamily.const (⊤ : M.Sub Unit)).matrixLimUnder g z R = z.firstMoment
        rw [AntiSumRangeSuccTheory.constEqMatrix hg hz]; exact L2Filtration.topIdentity_3 _)
  have hMulIdentity_21 : (1 : ℝ) ≤ D.sumR := by exact_mod_cast hCardLeR
  set s : ℕ → Set ℝ := fun j => Set.Ioc ((D.sumR : ℝ) - j - 1) (D.sumR - j) with hs
  have hdisj : Set.Pairwise (↑(Finset.range (2 * D.sumR)) : Set ℕ) (Function.onFun Disjoint s) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hy
    simp only [hs, Set.mem_Ioc] at hx hy
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith
  have hidx : ∀ j a, a ∈ s j → D.sectionCoeffCountAt a = j + 1 := by
    intro j a ha
    simp only [hs, Set.mem_Ioc] at ha
    have hc : ⌈a⌉ = (D.sumR : ℤ) - j := by
      rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith [ha.1, ha.2]
    simp only [BinaryForms.Data.sectionCoeffCountAt, hc]; omega
  have hae : ∀ᵐ a : ℝ, a ≠ 0 := by
    rw [ae_iff]; simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]; exact measure_singleton 0
  have hvalImpl : ∀ j, ∫ a in s j, f a = (D.saturatedHull (j + 1)).matrixLimUnder g z R - if D.sumR ≤ j then z.firstMoment else 0 := by
    intro j
    rw [setIntegral_congr_ae measurableSet_Ioc
      (g := fun _ => (D.saturatedHull (j + 1)).matrixLimUnder g z R - if D.sumR ≤ j then z.firstMoment else 0) ?_]
    · simp [setIntegral_const, Real.volume_real_Ioc]
    · filter_upwards [hae] with a ha0 ha
      have ha' := ha
      simp only [hs, Set.mem_Ioc] at ha'
      simp only [hf]
      rw [show D.saturatedFiltration.step a = D.saturatedHull (D.sectionCoeffCountAt a) from rfl, hidx j a ha]
      by_cases hj : D.sumR ≤ j
      · have : (D.sumR : ℝ) ≤ j := by exact_mod_cast hj
        rw [if_pos (lt_of_le_of_ne (by    linarith [ha'.2]) ha0), if_pos hj]
      · have : (j : ℝ) + 1 ≤ D.sumR := by exact_mod_cast (Nat.lt_of_not_le hj)
        rw [if_neg (by linarith [ha'.1]),     if_neg hj]
  have hout : ∀ a, a ∉ ⋃ j ∈ Finset.range (2 * D.sumR), s j → f a = 0 := by
    intro a ha
    simp only [Set.mem_iUnion, Finset.mem_range, not_exists, not_and] at ha
    simp only [hf]
    rw [show D.saturatedFiltration.step a = D.saturatedHull (D.sectionCoeffCountAt a) from rfl]
    by_cases hlo : a ≤ -(D.sumR : ℝ)
    · have hc : ⌈a⌉ ≤ -(D.sumR : ℤ) := Int.ceil_le.2 (by push_cast; exact hlo)
      have he : 2 * D.sumR < D.sectionCoeffCountAt a := by simp only [BinaryForms.Data.sectionCoeffCountAt]; omega
      rw [AntiSumRangeSuccTheory.isSaturatedEqConst_2 D he, AntiSumRangeSuccTheory.constEqMatrix hg hz, L2Filtration.topIdentity_3,
        if_pos (by linarith), sub_self]
    · by_cases hhi : (D.sumR : ℝ) < a
      · have hc : (D.sumR : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast hhi)
        have he : D.sectionCoeffCountAt a = 0 := by simp only [BinaryForms.Data.sectionCoeffCountAt]; omega
        rw [he, AntiSumRangeSuccTheory.isSaturatedEqConst D, AntiSumRangeSuccTheory.constEqMatrix hg hz, ValBotLintegralLiminfLeTheory.matrixEqZero_16,
          if_neg (by linarith), sub_self]
      · exfalso
        rw [not_le] at hlo
        rw [not_lt] at hhi
        have hc1 : -(D.sumR : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by push_cast; exact hlo)
        have hc2Impl : ⌈a⌉ ≤ (D.sumR : ℤ) := Int.ceil_le.2 (by exact_mod_cast hhi)
        have iooCarrier_5 : (((D.sumR : ℤ) - ⌈a⌉).toNat : ℤ) = D.sumR - ⌈a⌉ := by omega
        have hJNeR : ((((D.sumR : ℤ) - ⌈a⌉).toNat : ℕ) : ℝ) = D.sumR - ⌈a⌉ := by exact_mod_cast iooCarrier_5
        apply ha (((D.sumR : ℤ) - ⌈a⌉).toNat) (by omega)
        simp only [hs, Set.mem_Ioc]
        rw [hJNeR]
        constructor
        · linarith [Int.ceil_lt_add_one a]
        · linarith [Int.le_ceil a]
  have hU : ∫ a in ⋃ j ∈ Finset.range (2 * D.sumR), s j, f a = ∫ a, f a :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hout
  have hsplit : ∫ a in ⋃ j ∈ Finset.range (2 * D.sumR), s j, f a =
      ∑ j ∈ Finset.range (2 * D.sumR), ∫ a in s j, f a :=
    integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc) hdisj fun _ _ => hint.integrableOn
  have hcnt : ∑ j ∈ Finset.range (2 * D.sumR), (if D.sumR ≤ j then z.firstMoment else 0) = D.sumR * z.firstMoment := by
    rw [two_mul, Finset.sum_range_add,
      Finset.sum_eq_zero fun j hj => if_neg (by rw [Finset.mem_range] at hj; omega)]
    simp
  have hmainImpl : D.saturatedFiltration.matrixLimUnder g z R = ∫ a, f a := rfl
  rw [hmainImpl, ← hU, hsplit, Finset.sum_congr rfl fun j _ => hvalImpl j, Finset.sum_sub_distrib, hcnt]
  ring

namespace NodeInjInjectiveNodeData

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInjInjectiveNodeData A k)

def zilberPinkHeightsIdentity (v : Fin k) (n : ℕ) : ℝ :=
  F.intermediateFieldFrame * (F.E.saturatedHull ((k * (2 * F.intermediateFieldFrame)) - n)).rank + (F.E.saturatedHull ((k * (2 * F.intermediateFieldFrame)) - n)).matrixLimUnder (F.E.g v) (F.E.z v) F.intermediateFieldFrame

private theorem mulIdentity_120 : F.E.sumR = k * F.intermediateFieldFrame := by
  simp only [BinaryForms.Data.sumR, F.arrIdentityIdentity, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private theorem intInProof (v : Fin k) : IsIntegerStepWithin (F.E.z v) F.intermediateFieldFrame := by
  have h := F.E.int v
  rwa [F.arrIdentityIdentity v] at h

private theorem subEqOne_3 : ArithmeticProofFramework.totalRank (A.M.Sub Unit) = 1 := by
  rw [FiniteMassSubmoduleSystem.matrixEqRange]; exact A.mass

private theorem nodeNeZero_6 (v : Fin k) : ((F.node v : ℚ), (1 : ℚ)) ≠ 0 :=
  fun h => one_ne_zero (congrArg Prod.snd h)

theorem valueNonneg_23 (v : Fin k) (n : ℕ) : 0 ≤ F.zilberPinkHeightsIdentity v n := by
  have h := FiniteMassSubmoduleSystem.valueNonneg_5 (M := A.M)
    ((F.E.saturatedHull ((k * (2 * F.intermediateFieldFrame)) - n)).supportMemIdeal (F.E.g v) (2 * F.intermediateFieldFrame) ⊓ mulEqPrime (F.E.z v) F.intermediateFieldFrame)
  simp only [zilberPinkHeightsIdentity, SaturatedFamily.matrixLimUnder]
  linarith

theorem sumLeMatrix_2 (v : Fin k) :
    ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), F.zilberPinkHeightsIdentity v n ≤ conePairing (F.logDetEqMax v) ((F.E.saturatedFiltration.fiber ((F.node v : ℚ), 1)).shift F.E.sumR) := by
  have hCardLeR := mulIdentity_120 F
  have flipApply : 1 ≤ F.E.sumR := by rw [hCardLeR]; have := F.two_le; have := F.hOneBound_6; nlinarith
  have hN : k * (2 * F.intermediateFieldFrame) = 2 * F.E.sumR := by rw [hCardLeR]; ring
  have hz := intInProof F v
  have hg : (F.E.g v).det ≠ 0 := F.E.det v
  set G : ℕ → ℝ := fun e => (F.intermediateFieldFrame : ℝ) * (F.E.saturatedHull e).rank + (F.E.saturatedHull e).matrixLimUnder (F.E.g v) (F.E.z v) F.intermediateFieldFrame
    with hG
  have hreImpl : ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), F.zilberPinkHeightsIdentity v n = ∑ e ∈ Finset.range (2 * F.E.sumR), G (e + 1) := by
    rw [Fin.sum_univ_eq_sum_range (F.zilberPinkHeightsIdentity v), ← hN,
      ← Finset.sum_range_reflect (fun e => G (e + 1)) (k * (2 * F.intermediateFieldFrame))]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    show F.zilberPinkHeightsIdentity v j = G (k * (2 * F.intermediateFieldFrame) - 1 - j + 1)
    rw [show k * (2 * F.intermediateFieldFrame) - 1 - j + 1 = k * (2 * F.intermediateFieldFrame) - j by omega]
    rfl
  have hrk : ∑ e ∈ Finset.range (2 * F.E.sumR), (F.E.saturatedHull (e + 1)).rank = F.E.sumR + ∑ w, (F.E.z w).firstMoment := by
    simp only [BinaryForms.Data.isSaturatedEqMatrixZMod]; exact ArithmeticProofFramework.PadicValIntPureTheory.rangeEqSum_2 F.E
  have hcon := rangeEqAdd_17 F.E.toData hg hz flipApply
  have hptImpl : (-(F.E.g v 0 1), F.E.g v 0 0) = ((F.node v : ℚ), (1 : ℚ)) := by
    rw [F.E.cast v, F.hZModIdentity_3 v]; simp [zMod_9, intMatrixCast]
  have hubImpl := (BinaryForms.limUnderLeMatrix hg F.E.saturatedFiltration (F.E.z v) F.intermediateFieldFrame hz).2
  rw [hptImpl] at hubImpl
  have spanUniv_33 := BinaryForms.Data.sumIdentity_3 F.E.toData (nodeNeZero_6 F v)
  rw [hreImpl]
  simp only [hG, Finset.sum_add_distrib, ← Finset.mul_sum, hrk, hcon]
  unfold logDetEqMax
  rw [L2Filtration.matrixIdentity_33, L2Filtration.matrixIdentity_26, L2Filtration.natAbsEqAdd, spanUniv_33, subEqOne_3]
  linarith

theorem matrixLeNatAbs (v : Fin k) {p : ℚ × ℚ} (hp : p ≠ 0) :
    conePairing (F.logDetEqMax v) ((F.E.saturatedFiltration.fiber ((F.node v : ℚ), 1)).shift F.E.sumR) ≤
             radius (F.logDetEqMax v) * radius ((F.E.saturatedFiltration.fiber p).shift F.E.sumR) ∧
      conePairing (F.logDetEqMax v) ((F.E.saturatedFiltration.fiber ((F.node v : ℚ), 1)).shift F.E.sumR) ≤ (2 * F.intermediateFieldFrame : ℕ) * ((k * (2 * F.intermediateFieldFrame)) : ℕ) := by
  have hCardLeR := mulIdentity_120 F
  have hz := intInProof F v
  have hp0 := nodeNeZero_6 F v
  have hnn : ∀ x : A.M.F, 0 ≤ radius x := fun x => dist_nonneg
  have hsq : ∀ (y : A.M.F) (c : ℝ), radius (y.shift c) ^ 2 = radius y ^ 2 + 2 * c * y.firstMoment + c ^ 2 := by
    intro y c
    rw [← RadialMetricAction.matrixEqPow, ← RadialMetricAction.matrixEqPow, L2Filtration.matrixIdentity_33, L2Filtration.matrixIdentity_26, L2Filtration.natAbsEqAdd,
      subEqOne_3]
    ring
  have hSqrtEqBy_2 : ∀ x b : ℝ, 0 ≤ x → 0 ≤ b → x ^ 2 ≤ b ^ 2 → x ≤ b := fun x b hx hb h => by nlinarith
  set pairIdentity := F.E.saturatedFiltration.fiber ((F.node v : ℚ), 1) with rEqZero
  have hn0Impl : radius pairIdentity ^ 2 = radius (F.E.saturatedFiltration.fiber p) ^ 2 := by
    rw [← F.E.saturatedFiltration.powIdentity_8 hp0, ← F.E.saturatedFiltration.powIdentity_8 hp]
  have hm0 : pairIdentity.firstMoment = (F.E.saturatedFiltration.fiber p).firstMoment := by
    rw [BinaryForms.Data.sumIdentity_3 F.E.toData hp0, BinaryForms.Data.sumIdentity_3 F.E.toData hp]
  have sqrtLog_7 : radius (pairIdentity.shift F.E.sumR) = radius ((F.E.saturatedFiltration.fiber p).shift F.E.sumR) := by
    rw [← Real.sqrt_sq (hnn (pairIdentity.shift F.E.sumR)), ← Real.sqrt_sq (hnn ((F.E.saturatedFiltration.fiber p).shift F.E.sumR)),
      hsq, hsq, hn0Impl, hm0]
  have hip : conePairing (F.logDetEqMax v) (pairIdentity.shift F.E.sumR) ≤ radius (F.logDetEqMax v) * radius (pairIdentity.shift F.E.sumR) :=
    (le_abs_self _).trans (RadialMetricAction.matrixLeMul _ _)
  refine ⟨by rw [← sqrtLog_7]; exact hip, ?_⟩
  have hR0Impl : (0 : ℝ) ≤ F.intermediateFieldFrame := Nat.cast_nonneg _
  have dirInProof_9 : (0 : ℝ) ≤ F.E.sumR := Nat.cast_nonneg _
  have hz1Impl := FromColsSubTheory.filterLeB hz
  have hz2 := abs_le.1 (FromColsSubTheory.rBound_5 hz)
  have hf := BinaryForms.Data.onePointInfty F.E.toData hp0
  rw [← rEqZero] at hf
  have hf1 := FromColsSubTheory.filterLeB hf
  have hf2 := abs_le.1 (FromColsSubTheory.rBound_5 hf)
  have hzs : radius (F.logDetEqMax v) ≤ 2 * F.intermediateFieldFrame := by
    refine hSqrtEqBy_2 _ _ (hnn _) (by positivity) ?_
    rw [show F.logDetEqMax v = (F.E.z v).shift F.intermediateFieldFrame from rfl, hsq]
    nlinarith [mul_le_mul hz1Impl hz1Impl (hnn _) hR0Impl, mul_le_mul_of_nonneg_left hz2.2 hR0Impl]
  have hfsImpl : radius (pairIdentity.shift F.E.sumR) ≤ 2 * F.E.sumR := by
    refine hSqrtEqBy_2 _ _ (hnn _) (by positivity) ?_
    rw [hsq]
    nlinarith [mul_le_mul hf1 hf1 (hnn _) dirInProof_9, mul_le_mul_of_nonneg_left hf2.2 dirInProof_9]
  calc conePairing (F.logDetEqMax v) (pairIdentity.shift F.E.sumR) ≤ radius (F.logDetEqMax v) * radius (pairIdentity.shift F.E.sumR) := hip
    _ ≤ (2 * F.intermediateFieldFrame) * (2 * F.E.sumR) := mul_le_mul hzs hfsImpl (hnn _) (by positivity)
    _ = ((2 * F.intermediateFieldFrame : ℕ) : ℝ) * ((k * (2 * F.intermediateFieldFrame) : ℕ) : ℝ) := by rw [hCardLeR]; push_cast; ring

end NodeInjInjectiveNodeData

end ArtinLSeries.NodeInterpolation

module

public import P.BinaryFormInterpolation.NodeTaylorMatrices.NodeSub
public import P.BinaryFormInterpolation.NodeTaylorMatrices.UnivLeDist
public import P.BinaryFormInterpolation.NodeTaylorMatrices.Submodule
public import P.LocalDegreesAtPrimes.WordMatrices.FullWord

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction

namespace TaylorMatrix

private def tsq (a x : ℝ) : ℝ := (max 0 (min x |a|)) ^ 2

private theorem tsqBound (a : ℝ) {x y : ℝ} (h : x ≤ y) : tsq a x ≤ tsq a y := by
  unfold tsq
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (min_le_min h le_rfl)) 2

private theorem tsqLePow (a x : ℝ) : tsq a x ≤ a ^ 2 := by
  unfold tsq
  rw [← sq_abs a]
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le (abs_nonneg a) (min_le_right _ _)) 2

private theorem tsqEqZero (a : ℝ) : tsq a 0 = 0 := by
  unfold tsq
  rw [min_eq_left (abs_nonneg a)]
  simp

private theorem coeffLeCard (a : ℝ) (t i : ℕ) (hi : 2 ^ t < i) :
    (2 : ℝ) ^ t * ((Set.Ici (i : ℝ)).indicator (1 : ℝ → ℝ) a + (Set.Iio (1 - (i : ℝ))).indicator 1 a) ≤
      tsq a ((i : ℝ) - 1) - tsq a ((i : ℝ) - 2) := by
  have h1t : (1 : ℝ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
  have h2t : (2 : ℝ) ^ t + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hi
  have hmono := tsqBound a (show (i : ℝ) - 2 ≤ (i : ℝ) - 1 by linarith)
  have factorialBound : (i : ℝ) - 1 ≤ |a| → (2 : ℝ) ^ t ≤ tsq a ((i : ℝ) - 1) - tsq a ((i : ℝ) - 2) := by
    intro ha
    unfold tsq
    rw [min_eq_left ha, min_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    nlinarith
  simp only [Set.indicator, Set.mem_Ici, Set.mem_Iio, Pi.one_apply]
  split_ifs with ha hb hb
  · linarith
  · have := factorialBound (by rw [abs_of_pos (by linarith)]; linarith)
    linarith
  · have := factorialBound (by rw [abs_of_neg (by linarith)]; linarith)
    linarith
  · linarith

private theorem iocEqSub (f : ℝ → ℝ) (m n : ℕ) (h : m ≤ n) :
    ∑ i ∈ Finset.Ioc m n, (f ((i : ℝ) - 1) - f ((i : ℝ) - 2)) = f ((n : ℝ) - 1) - f ((m : ℝ) - 1) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ioc_succ_top hmn, ih]
    push_cast
    ring_nf

private theorem iioLePow (a : ℝ) (ν : ℕ) :
    ∑ t ∈ Finset.range ν, (2 : ℝ) ^ t * ∑ i ∈ Finset.Ioc (2 ^ t : ℕ) (2 ^ (t + 1)),
      ((Set.Ici (i : ℝ)).indicator (1 : ℝ → ℝ) a + (Set.Iio (1 - (i : ℝ))).indicator 1 a) ≤ a ^ 2 := by
  calc _ ≤ ∑ t ∈ Finset.range ν, ∑ i ∈ Finset.Ioc (2 ^ t : ℕ) (2 ^ (t + 1)),
          (tsq a ((i : ℝ) - 1) - tsq a ((i : ℝ) - 2)) := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i hi => coeffLeCard a t i (Finset.mem_Ioc.1 hi).1
    _ = ∑ t ∈ Finset.range ν, (tsq a ((2 : ℝ) ^ (t + 1) - 1) - tsq a ((2 : ℝ) ^ t - 1)) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [iocEqSub _ _ _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ t))]
        push_cast
        rfl
    _ = tsq a ((2 : ℝ) ^ ν - 1) - tsq a ((2 : ℝ) ^ 0 - 1) :=
        Finset.sum_range_sub (fun t => tsq a ((2 : ℝ) ^ t - 1)) ν
    _ ≤ a ^ 2 := by
        rw [pow_zero, sub_self, tsqEqZero, sub_zero]
        exact tsqLePow a _

private theorem zModIdentity_85 (F : ℝ → ℝ) (b : ℕ) :
    ∑ m : Fin (2 * (2 * b)), (if (m : ℕ) < b then F (2 * (b : ℝ) - m) else
      if (m : ℕ) < 3 * b then 0 else 1 - F (2 * (b : ℝ) - m)) =
      ∑ i ∈ Finset.Ioc b (2 * b), (F i + 1 - F (1 - i)) := by
  have hfin := Fin.sum_univ_eq_sum_range (fun m : ℕ => if m < b then F (2 * (b : ℝ) - m) else
      if m < 3 * b then 0 else 1 - F (2 * (b : ℝ) - m)) (2 * (2 * b))
  rw [hfin, ← Finset.sum_range_add_sum_Ico _ (show b ≤ 2 * (2 * b) by omega),
    ← Finset.sum_Ico_consecutive _ (show b ≤ 3 * b by omega) (show 3 * b ≤ 2 * (2 * b) by omega)]
  have h1 : ∑ m ∈ Finset.range b, (if m < b then F (2 * (b : ℝ) - m) else
      if m < 3 * b then 0 else 1 - F (2 * (b : ℝ) - m)) = ∑ m ∈ Finset.range b, F (2 * (b : ℝ) - m) :=
    Finset.sum_congr rfl fun m hm => by simp only [Finset.mem_range.1 hm, ↓reduceIte]
  have h2 : ∑ m ∈ Finset.Ico b (3 * b), (if m < b then F (2 * (b : ℝ) - m) else
      if m < 3 * b then 0 else 1 - F (2 * (b : ℝ) - m)) = 0 :=
    Finset.sum_eq_zero fun m hm => by
      obtain ⟨h, h'⟩ := Finset.mem_Ico.1 hm
      simp only [show ¬ m < b by omega, h', ↓reduceIte]
  have h3 : ∑ m ∈ Finset.Ico (3 * b) (2 * (2 * b)), (if m < b then F (2 * (b : ℝ) - m) else
      if m < 3 * b then 0 else 1 - F (2 * (b : ℝ) - m)) =
      ∑ m ∈ Finset.Ico (3 * b) (2 * (2 * b)), (1 - F (2 * (b : ℝ) - m)) :=
    Finset.sum_congr rfl fun m hm => by
      obtain ⟨h, h'⟩ := Finset.mem_Ico.1 hm
      simp only [show ¬ m < b by omega, show ¬ m < 3 * b by omega, ↓reduceIte]
  rw [h1, h2, h3, zero_add]
  have hsplit : ∑ i ∈ Finset.Ioc b (2 * b), (F i + 1 - F (1 - i)) =
      ∑ i ∈ Finset.Ioc b (2 * b), F i + ∑ i ∈ Finset.Ioc b (2 * b), (1 - F (1 - i)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit]
  congr 1
  · refine Finset.sum_nbij' (fun m => 2 * b - m) (fun i => 2 * b - i) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_range, Finset.mem_Ioc] at ha ⊢
      omega
    · intro a ha
      simp only [Finset.mem_range, Finset.mem_Ioc] at ha ⊢
      omega
    · intro a ha
      simp only [Finset.mem_range] at ha
      omega
    · intro a ha
      simp only [Finset.mem_Ioc] at ha
      omega
    · intro a ha
      simp only [Finset.mem_range] at ha
      rw [Nat.cast_sub (by omega : a ≤ 2 * b)]
      push_cast
      ring_nf
  · refine Finset.sum_nbij' (fun m => m + 1 - 2 * b) (fun i => i + 2 * b - 1) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_Ico, Finset.mem_Ioc] at ha ⊢
      omega
    · intro a ha
      simp only [Finset.mem_Ico, Finset.mem_Ioc] at ha ⊢
      omega
    · intro a ha
      simp only [Finset.mem_Ico] at ha
      omega
    · intro a ha
      simp only [Finset.mem_Ioc] at ha
      omega
    · intro a ha
      simp only [Finset.mem_Ico] at ha
      rw [Nat.cast_sub (by omega : 2 * b ≤ a + 1)]
      push_cast
      ring_nf

theorem nodeBound_2 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (k : ℕ) (node : Fin k → ℤ) (H b : ℕ)
    (z : Fin k → A.M.F),
    Function.Injective node → 1 ≤ H → (∀ v, |node v| ≤ H) → 1 ≤ b → (∀ v, A.IsFiniteStepGenerated (z v)) →
      matrixPowerSeries node d (2 * b) (subInProof_64 z (2 * b)) ≤ matrixPowerSeries node d b (subInProof_64 z b) +
        C * k * b * Real.log (2 * H) * ∑ v, ∑ i ∈ Finset.Ioc b (2 * b),
          (FiniteMassSubmoduleSystem.rank ((z v).step (i : ℝ)) + 1 - FiniteMassSubmoduleSystem.rank ((z v).step (1 - (i : ℝ)))) +
        C * lamBinEntropy (12 * k * b) := by
  classical
  obtain ⟨C, hC⟩ := univLeDist
  refine ⟨2 * |C|, by positivity, ?_⟩
  intro A d k node H b z hinj hH elimNode hb hz
  let U2Impl : Fin k → Fin (2 * (2 * b)) → A.M.Sub Unit := fun v m => (z v).step (2 * (b : ℝ) - m)
  let U1Impl : Fin k → Fin (2 * (2 * b)) → A.M.Sub Unit := fun v m =>
    if (m : ℕ) < b then ⊥ else if (m : ℕ) < 3 * b then (z v).step (2 * (b : ℝ) - m) else ⊤
  let U0Impl : Fin k → Fin (2 * (2 * b)) → A.M.Sub Unit := fun v m => U2Impl v m ⊓ U1Impl v m
  have e2 : subInProof_64 z (2 * b) = subInProof_96 U2Impl := by
    simp only [subInProof_64, subInProof_96, U2Impl, Nat.cast_mul, Nat.cast_ofNat]
  have e1 : subInProof_156 z b = subInProof_96 U1Impl := rfl
  have hm2Impl : ∀ v, Monotone (U2Impl v) := fun v m m' h => (z v).anti (by
    have : ((m : ℕ) : ℝ) ≤ ((m' : ℕ) : ℝ) := Nat.cast_le.mpr h
    linarith)
  have hm1 : ∀ v, Monotone (U1Impl v) := by
    intro v m m' h
    have h' : (m : ℕ) ≤ m' := h
    have hr : ((m : ℕ) : ℝ) ≤ ((m' : ℕ) : ℝ) := Nat.cast_le.mpr h'
    simp only [U1Impl]
    split_ifs <;> first | exact bot_le | exact le_top | exact le_rfl | exact (z v).anti (by linarith) | omega
  have hm0 : ∀ v, Monotone (U0Impl v) := fun v => (hm2Impl v).inf (hm1 v)
  have hw2Impl : ∀ v m, A.IsStepGenerated (U2Impl v m) := fun v m => (hz v).2 _
  have hw1 : ∀ v m, A.IsStepGenerated (U1Impl v m) := by
    intro v m
    simp only [U1Impl]
    split_ifs
    exacts [subInProof_21, (hz v).2 _, subInProof_24]
  have hw0 : ∀ v m, A.IsStepGenerated (U0Impl v m) := fun v m => submoduleSystemInf (hw2Impl v m) (hw1 v m)
  have hb2 : 1 ≤ 2 * b := by omega
  have l1 := hC A d k node H (2 * b) U2Impl U0Impl hinj hH elimNode hb2 hm2Impl hm0 (fun v m => inf_le_left) hw2Impl hw0
  have l2Impl := hC A d k node H (2 * b) U1Impl U0Impl hinj hH elimNode hb2 hm1 hm0 (fun v m => inf_le_right) hw1 hw0
  obtain ⟨hDegIdentityNode, mEqZero⟩ := degIdentity_16 node d hinj hb hz
  have hNodeIdentity_2 : matrixPowerSeries node d (2 * b) (subInProof_96 U1Impl) = matrixPowerSeries node d b (subInProof_64 z b) := by
    rw [← e1]
    unfold matrixPowerSeries
    rw [hDegIdentityNode, mEqZero]
  have hlg : ∀ U : Fin k → Fin (2 * (2 * b)) → A.M.Sub Unit,
      FiniteMassSubmoduleSystem.rank (subInProof_96 U) = ∑ v, ∑ m, FiniteMassSubmoduleSystem.rank (U v m) := by
    intro U
    unfold subInProof_96
    rw [FiniteMassSubmoduleSystem.submoduleSystemEqSum]
    simp only [BinaryForms.sumIdentity_7]
  have hNode_3 : ∀ v, ∑ m, FiniteMassSubmoduleSystem.rank (U2Impl v m) - ∑ m, FiniteMassSubmoduleSystem.rank (U0Impl v m) +
      (∑ m, FiniteMassSubmoduleSystem.rank (U1Impl v m) - ∑ m, FiniteMassSubmoduleSystem.rank (U0Impl v m)) = ∑ i ∈ Finset.Ioc b (2 * b),
        (FiniteMassSubmoduleSystem.rank ((z v).step (i : ℝ)) + 1 - FiniteMassSubmoduleSystem.rank ((z v).step (1 - (i : ℝ)))) := by
    intro v
    rw [← zModIdentity_85 (fun x => FiniteMassSubmoduleSystem.rank ((z v).step x)) b, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [U0Impl, U1Impl, U2Impl]
    split_ifs
    · rw [inf_bot_eq, FiniteMassSubmoduleSystem.rank_bot]
      ring
    · rw [inf_idem]
      ring
    · rw [inf_top_eq, WordFromColsTheory.subEqCard A Unit]
      simp
  have hS : FiniteMassSubmoduleSystem.rank (subInProof_96 U2Impl) - FiniteMassSubmoduleSystem.rank (subInProof_96 U0Impl) + (FiniteMassSubmoduleSystem.rank (subInProof_96 U1Impl) - FiniteMassSubmoduleSystem.rank (subInProof_96 U0Impl)) =
      ∑ v, ∑ i ∈ Finset.Ioc b (2 * b),
        (FiniteMassSubmoduleSystem.rank ((z v).step (i : ℝ)) + 1 - FiniteMassSubmoduleSystem.rank ((z v).step (1 - (i : ℝ)))) := by
    rw [hlg, hlg, hlg, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => hNode_3 v
  have hS0 : 0 ≤ ∑ v, ∑ i ∈ Finset.Ioc b (2 * b),
      (FiniteMassSubmoduleSystem.rank ((z v).step (i : ℝ)) + 1 - FiniteMassSubmoduleSystem.rank ((z v).step (1 - (i : ℝ)))) := by
    refine Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun i _ => ?_
    have h0 := FiniteMassSubmoduleSystem.valueNonneg_5 ((z v).step (i : ℝ))
    have h1 : FiniteMassSubmoduleSystem.rank ((z v).step (1 - (i : ℝ))) ≤ 1 := by
      have := FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (le_top : (z v).step (1 - (i : ℝ)) ≤ ⊤)
      rw [WordFromColsTheory.subEqCard A Unit] at this
      simpa using this
    linarith
  rw [e2, ← hNodeIdentity_2]
  rw [show 6 * k * (2 * b) = 12 * k * b by ring] at l1 l2Impl
  push_cast at l1 l2Impl
  set S := ∑ v, ∑ i ∈ Finset.Ioc b (2 * b),
      (FiniteMassSubmoduleSystem.rank ((z v).step (i : ℝ)) + 1 - FiniteMassSubmoduleSystem.rank ((z v).step (1 - (i : ℝ)))) with hSdef
  have differentiableOnEqExp : 0 ≤ Real.log (2 * (H : ℝ)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ H := by exact_mod_cast hH
    linarith)
  have hL : 0 ≤ (k : ℝ) * b * Real.log (2 * (H : ℝ)) * S := by positivity
  have hmgImpl : 0 ≤ lamBinEntropy (12 * k * b) := valueNonneg_22 _
  have arithmeticSubmoduleMatrix_87 := le_abs_self C
  have a1 := le_trans (le_abs_self _) l1
  have a2 := le_trans (neg_le_abs _) l2Impl
  have p1 : 0 ≤ (|C| - C) * ((k : ℝ) * b * Real.log (2 * (H : ℝ)) * S) := mul_nonneg (by linarith) hL
  have p2 : 0 ≤ (|C| - C) * lamBinEntropy (12 * k * b) := mul_nonneg (by linarith) hmgImpl
  have key : (FiniteMassSubmoduleSystem.rank (subInProof_96 U2Impl) - FiniteMassSubmoduleSystem.rank (subInProof_96 U0Impl)) * (C * k * (2 * b) * Real.log (2 * H)) +
      (FiniteMassSubmoduleSystem.rank (subInProof_96 U1Impl) - FiniteMassSubmoduleSystem.rank (subInProof_96 U0Impl)) * (C * k * (2 * b) * Real.log (2 * H)) =
      2 * C * k * b * Real.log (2 * H) * S := by
    rw [← hS]
    ring
  nlinarith

theorem rangeLePow_8 {A : ArithmeticGaussianGeometry} {z : A.M.F} {R : ℕ} (hz : IsIntegerStepWithin z R) (ν : ℕ) :
    ∑ t ∈ Finset.range ν, (2 : ℝ) ^ t * ∑ i ∈ Finset.Ioc (2 ^ t : ℕ) (2 ^ (t + 1)),
      (FiniteMassSubmoduleSystem.rank (z.step (i : ℝ)) + 1 - FiniteMassSubmoduleSystem.rank (z.step (1 - (i : ℝ)))) ≤ radius z ^ 2 := by
  classical
  have hvalImpl : ∀ S : A.M.Sub Unit, ArithmeticProofFramework.val S = FiniteMassSubmoduleSystem.rank S := fun S => FiniteMassSubmoduleSystem.subCardEq S
  have hENNRealGt : ArithmeticProofFramework.totalRank (A.M.Sub Unit) = 1 := by
    rw [ArithmeticProofFramework.totalRank, hvalImpl, WordFromColsTheory.subEqCard A Unit]
    simp
  have hT : ∀ i : ℕ, FiniteMassSubmoduleSystem.rank (z.step (i : ℝ)) + 1 - FiniteMassSubmoduleSystem.rank (z.step (1 - (i : ℝ))) =
      ∫ a, ((Set.Ici (i : ℝ)).indicator (1 : ℝ → ℝ) a + (Set.Iio (1 - (i : ℝ))).indicator 1 a) ∂z.rankMeasure := by
    intro i
    have hI1 : MeasureTheory.Integrable ((Set.Ici (i : ℝ)).indicator (1 : ℝ → ℝ)) z.rankMeasure :=
      (MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Ici
    have hI2 : MeasureTheory.Integrable ((Set.Iio (1 - (i : ℝ))).indicator (1 : ℝ → ℝ)) z.rankMeasure :=
      (MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Iio
    rw [MeasureTheory.integral_add hI1 hI2, MeasureTheory.integral_indicator_one measurableSet_Ici,
      MeasureTheory.integral_indicator_one measurableSet_Iio, L2Filtration.rankMeasure_Ici_eq_val_step, L2Filtration.realEqStep_2, hENNRealGt, hvalImpl, hvalImpl]
    ring
  have hint : ∀ t i : ℕ, MeasureTheory.Integrable
      (fun a => (Set.Ici (i : ℝ)).indicator (1 : ℝ → ℝ) a + (Set.Iio (1 - (i : ℝ))).indicator 1 a) z.rankMeasure :=
    fun t i => ((MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Ici).add
      ((MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Iio)
  have hsq : MeasureTheory.Integrable (fun a : ℝ => a ^ 2) z.rankMeasure := (L2Filtration.memLpInProof z).integrable_sq
  rw [L2Filtration.powEqIntegral]
  calc _ = ∫ a, ∑ t ∈ Finset.range ν, (2 : ℝ) ^ t * ∑ i ∈ Finset.Ioc (2 ^ t : ℕ) (2 ^ (t + 1)),
          ((Set.Ici (i : ℝ)).indicator (1 : ℝ → ℝ) a + (Set.Iio (1 - (i : ℝ))).indicator 1 a) ∂z.rankMeasure := by
        rw [MeasureTheory.integral_finsetSum _ fun t _ =>
          (MeasureTheory.integrable_finsetSum _ fun i _ => hint t i).const_mul _]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ fun i _ => hint t i]
        exact congrArg _ (Finset.sum_congr rfl fun i _ => hT i)
    _ ≤ ∫ a, a ^ 2 ∂z.rankMeasure :=
        MeasureTheory.integral_mono (MeasureTheory.integrable_finsetSum _ fun t _ =>
          (MeasureTheory.integrable_finsetSum _ fun i _ => hint t i).const_mul _) hsq fun a => iioLePow a ν

end TaylorMatrix

end ArtinLSeries.NodeInterpolation

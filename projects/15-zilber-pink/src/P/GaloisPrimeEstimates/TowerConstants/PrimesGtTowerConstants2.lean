module
public import P.GaloisPrimeEstimates.TowerConstants.PowBound2
public import P.GaloisPrimeEstimates.TowerConstants.LogConditionGtIccLog2
public import P.GaloisPrimeEstimates.TowerConstants.LogConditionGtPow2
public import P.GaloisPrimeEstimates.TowerConstants.TowerConstants
public import P.GaloisPrimeEstimates.TowerConstants.RangeLePow
public import P.GaloisPrimeEstimates.TowerConstants.ToFunElim2
public import P.GaloisPrimeEstimates.TowerConstants.ToFunElim
public import P.GaloisPrimeEstimates.TowerConstants.CardBound
public import P.GaloisPrimeEstimates.TowerConstants.HstToNNReal2
public import P.GaloisPrimeEstimates.TowerConstants.MeasurableGtIccLog

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
namespace MGeRevPermApplyTheory
open ZeroFreeHalfPlane.DepTauCardDepData

section ConeClosedBallCondition
variable {w : PairMemDomUpperData} {κ : ℕ} {ω : TotalDegreeRegularCondition} {g : TendstoFinsetSumCondition} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ}
  {iA tA : ℕ → ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]



theorem powBoundInProof_264 (isLtInProof_6 : MGeLogTopLeData κ ω g L m h k Y ℓ S G wd) :
    (1 : ℝ) ≤ m ∧ ℓ ≤ m ∧ (m : ℝ) ^ 3 ≤ S ∧ (m : ℝ) ^ 3 ≤ wd ∧ ((2 : ℝ) ^ h) ^ 2 ≤ S := by
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) isLtInProof_6.m_ge
  have hκ := isLtInProof_6.hLe_18
  have hLogEqLeTrans : (1 : ℝ) ≤ 200 * ℓ := by linarith [isLtInProof_6.hLe_8]
  have hℓ : ℓ ≤ m := by
    calc ℓ ≤ 200 * ℓ := by linarith [isLtInProof_6.hLe_8]
      _ ≤ (200 * ℓ) ^ κ := le_self_pow₀ hLogEqLeTrans (by omega)
      _ ≤ m := isLtInProof_6.hPowLeM
  have frameInProof_2 : (m : ℝ) ^ 3 ≤ S := (pow_le_pow_right₀ hm (by omega)).trans isLtInProof_6.hPowLeS
  have hS1 : (1 : ℝ) ≤ S := le_trans (one_le_pow₀ hm) frameInProof_2
  have hWLeD : (m : ℝ) ^ 3 ≤ wd :=
    frameInProof_2.trans ((le_self_pow₀ hS1 (by norm_num)).trans (powLeWd isLtInProof_6))
  refine ⟨hm, hℓ, frameInProof_2, hWLeD, ?_⟩
  have hA := isLtInProof_6.powBoundInProof_5
  have hA0Impl : (0 : ℝ) ≤ 2 ^ h := by positivity
  calc ((2 : ℝ) ^ h) ^ 2 ≤ (2 * (m : ℝ) ^ 6) ^ 2 := by gcongr
    _ = 4 * (m : ℝ) ^ 12 := by ring
    _ ≤ (m : ℝ) ^ 13 := by
      have : (4 : ℝ) ≤ m := le_trans (by norm_num) isLtInProof_6.m_ge
      have h12 : (0 : ℝ) ≤ (m : ℝ) ^ 12 := by positivity
      calc 4 * (m : ℝ) ^ 12 ≤ m * (m : ℝ) ^ 12 := by gcongr
        _ = (m : ℝ) ^ 13 := by ring
    _ ≤ (m : ℝ) ^ (40 * κ) := pow_le_pow_right₀ hm (by omega)
    _ ≤ S := isLtInProof_6.hPowLeS

theorem powLeG_2 (isLtInProof_6 : MGeLogTopLeData κ ω g L m h k Y ℓ S G wd) :
    ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ κ ≤ G := by
  obtain ⟨hm, -, -, hWLeD, -⟩ := powBoundInProof_264 isLtInProof_6
  have hWdPos : 0 ≤ wd := le_trans (by positivity) hWLeD
  have hValueNonneg_25 : 0 ≤ 200 * ℓ := by linarith [isLtInProof_6.hLe_8]
  have hA0Impl : (0 : ℝ) ≤ 2 ^ h := by positivity
  have h7 : (m : ℝ) ^ 7 ≤ wd ^ 3 :=
    calc (m : ℝ) ^ 7 ≤ (m : ℝ) ^ 9 := pow_le_pow_right₀ hm (by norm_num)
      _ = ((m : ℝ) ^ 3) ^ 3 := by ring
      _ ≤ wd ^ 3 := by gcongr
  calc ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ κ
      ≤ (2 * (m : ℝ) ^ 6) ^ 2 * m * (m * wd) * m := by
        gcongr
        · exact isLtInProof_6.powBoundInProof_5
        · exact isLtInProof_6.hPowLeM
    _ = 4 * (m : ℝ) ^ 8 * wd * (m : ℝ) ^ 7 := by ring
    _ ≤ 4 * (m : ℝ) ^ 8 * wd * wd ^ 3 := by gcongr
    _ ≤ (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := by
      have : 0 ≤ (m : ℝ) ^ 8 * wd ^ 4 := by positivity
      nlinarith
    _ ≤ G := isLtInProof_6.hPowLeG_2

theorem primesInProof_11 (isLtInProof_6 : MGeLogTopLeData κ ω g L m h k Y ℓ S G wd) {ι : Type} [Fintype ι]
    {a : Nat.Primes → ι → ℕ → ℝ → ℝ≥0} (hc : (Fintype.card ι : ℝ) ≤ ((2 : ℝ) ^ h) ^ 2)
    (hst : ∀ P ∈ ω.S, ∀ x, MeasurableCondition (2 * m) (a P x)) (hle : ∀ P x i μ, (a P x i μ : ℝ) ≤ 1) :
    MeasurableConditionCardCondition ω S (2 * m) a := by
  obtain ⟨hm, hℓ, frameInProof_2, -, hASImpl⟩ := powBoundInProof_264 isLtInProof_6
  have hS1 : (1 : ℝ) ≤ S := le_trans (one_le_pow₀ hm) frameInProof_2
  refine ⟨fun P hP => ⟨hst P hP, fun x i μ => (hle P x i μ).trans hS1⟩, hc.trans hASImpl, fun P hP => ?_⟩
  have differentiableOnEqExp := isLtInProof_6.hLogLePow P hP
  have hLogNonneg : 0 ≤ Real.log (P : ℕ) := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  push_cast
  calc 2 * (m : ℝ) * Real.log (P : ℕ) ≤ 2 * m * m := by gcongr; exact differentiableOnEqExp.trans hℓ
    _ ≤ (m : ℝ) ^ 3 := by
      have : (2 : ℝ) ≤ m := le_trans (by norm_num) isLtInProof_6.m_ge
      have : (0 : ℝ) ≤ m * m := by positivity
      nlinarith
    _ ≤ S := frameInProof_2

theorem unfoldMinLeMinLe (A α : ℕ) {x y : ℝ} (hxy : x ≤ y) : matrixEqCard A α x ≤ matrixEqCard A α y := by
  unfold matrixEqCard
  exact min_le_min le_rfl (max_le_max (by gcongr) le_rfl)

theorem xIdentity_118 {x y z : ℝ≥0} (h : min 1 (x + y + z) = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have h1 : x + y + z = 0 := by
    rcases min_choice (1 : ℝ≥0) (x + y + z) with h' | h'
    · rw [h'] at h; exact absurd h one_ne_zero
    · rwa [h'] at h
  obtain ⟨hxy, hz⟩ := add_eq_zero.mp h1
  obtain ⟨hx, hy⟩ := add_eq_zero.mp hxy
  exact ⟨hx, hy, hz⟩

theorem logNonneg_48 (B₁ : ℕ) : 0 ≤ logInProof_9 B₁ := by
  unfold logInProof_9
  have : (1 : ℝ) ≤ (memIcc B₁ : ℝ) := by unfold memIcc; norm_cast; omega
  have := Real.log_nonneg this
  linarith

theorem measurableConditionGtIccLog (hT : MGeValuePosKPosMGeData g L m (2 ^ h) k wd r iA tA) (α a : Fin (2 ^ h)) :
    MeasurableCondition (2 * m) (fun i μ =>
      (matrixEqCard (2 ^ h) a (iccLog m k wd (r α) μ i / logInProof_9 (mGe m))).toNNReal) := by
  refine ⟨fun i => ?_, ⟨1, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · have hc : Continuous (matrixEqCard (2 ^ h) a) := by
      unfold matrixEqCard; fun_prop
    exact (hc.measurable.comp ((measurableGtIccLog m k wd (r α) i).div_const _)).real_toNNReal
  · have : matrixEqCard (2 ^ h) a (iccLog m k wd (r α) μ i / logInProof_9 (mGe m)) ≤ 1 := by
      unfold matrixEqCard; exact min_le_left _ _
    simpa using this
  · apply Real.toNNReal_le_toNNReal
    apply unfoldMinLeMinLe
    exact div_le_div_of_nonneg_right (antitoneIccLog m k wd (r α) μ (Nat.le_succ i))
      (logNonneg_48 _)
  · funext μ
    have hj := congrFun ((measurableConditionLogExp (ℓ := 0) hT α a).2.2.2 i hi) μ
    exact (xIdentity_118 hj).1

theorem primesGtIccLog (isLtInProof_6 : MGeLogTopLeData κ ω g L m h k Y ℓ S G wd)
    (hT : MGeValuePosKPosMGeData g L m (2 ^ h) k wd r iA tA) (hEquiv : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) {q : ℕ} [NeZero q]
    (hq : LogCondition κ ω m ℓ S wd (2 * m) q)
    (H : ∀ α : Fin (2 ^ h), w.SrcCompatAevalIffTgtData ω S (2 * m) (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
          (matrixEqCard (2 ^ h) a (iccLog m k wd (r α) μ i / logInProof_9 (mGe m))).toNNReal) (fun _ => q)
        ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) ((m : ℝ) ^ 30)⁻¹) :
    w.SrcCompatAevalIffTgtData ω S (2 * m) (fun (_ : Nat.Primes) (x : σ) i μ =>
              (matrixEqCard (2 ^ h) (hEquiv x).2 (iccLog m k wd (r (hEquiv x).1) μ i / logInProof_9 (mGe m))).toNNReal)
        (fun _ => q) ((2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) + S ^ 31)
        ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) := by
  obtain ⟨hm, -, -, hWLeD, hASImpl⟩ := powBoundInProof_264 isLtInProof_6
  have hWdPos : 0 ≤ wd := le_trans (by positivity) hWLeD
  have hValueNonneg_25 : 0 ≤ 200 * ℓ := by linarith [isLtInProof_6.hLe_8]
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have hHt := powLeG_2 isLtInProof_6
  have hB1 : (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ ≤ G := by
    refine le_trans ?_ hHt
    have : 0 ≤ (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ := by positivity
    nlinarith
  have hcast : ((2 ^ h : ℕ) : ℝ) = (2 : ℝ) ^ h := by push_cast; rfl
  have hRangeEqInfinitePlace : ∑ _a : Fin (2 ^ h), (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ =
      (2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hSumEqCard : ∑ _a : Fin (2 ^ h), ((m : ℝ) ^ 30)⁻¹ = (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hBs : ∑ _a : Fin (2 ^ h), (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ ≤ G := by
    rw [hRangeEqInfinitePlace]; refine le_trans (le_of_eq ?_) hHt; ring
  have he : ((m : ℝ) ^ 30)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm)
  have coreInProof_95 : ∀ (α : Fin (2 ^ h)) (P : Nat.Primes) (a : Fin (2 ^ h)) (i : ℕ) (μ : ℝ),
      (((matrixEqCard (2 ^ h) a (iccLog m k wd (r α) μ i / logInProof_9 (mGe m))).toNNReal : ℝ≥0) : ℝ) ≤ 1 := by
    intro α P a i μ
    have : matrixEqCard (2 ^ h) a (iccLog m k wd (r α) μ i / logInProof_9 (mGe m)) ≤ 1 := by
      unfold matrixEqCard; exact min_le_left _ _
    simpa using this
  have hPowEqHcast : (((2 ^ h : ℕ) : ℝ)) ^ 2 ≤ S := by rw [hcast]; exact hASImpl
  have hprodImpl := PairMemDomUpperData.SrcCompatAevalIffTgtData.inlMemInr (w := w) isLtInProof_6.powBoundAlgebraMap (n := 2 * m) (A := 2 ^ h) hPowEqHcast
    (s := fun α (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
      (matrixEqCard (2 ^ h) a (iccLog m k wd (r α) μ i / logInProof_9 (mGe m))).toNNReal)
    (q := fun _ _ => q) (B := fun _ => (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ)
    (e := fun _ => ((m : ℝ) ^ 30)⁻¹) (fun _ => hB1) hBs (fun _ => he)
    (fun α _ _ a => measurableConditionGtIccLog hT α a) coreInProof_95 (powLeQ isLtInProof_6 hq _).1 H
  have hst : MeasurableConditionCardCondition ω S (2 * m) (fun (_ : Nat.Primes) (x : Fin (2 ^ h) × Fin (2 ^ h)) i μ =>
      (matrixEqCard (2 ^ h) x.1 (iccLog m k wd (r x.2) μ i / logInProof_9 (mGe m))).toNNReal) := by
    refine primesInProof_11 isLtInProof_6 ?_ (fun _ _ x => measurableConditionGtIccLog hT x.2 x.1) (fun P x => coreInProof_95 x.2 P x.1)
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; rw [sq]
  have hreImpl := PiCongrLeftSymmApplyPiCongrLeftTheory.hXSubmoduleIndep (w := w) ((Equiv.prodComm _ _).trans hEquiv.symm) (q := fun _ : σ => q)
    (p := fun _ => q) (fun _ => rfl)
    (a' := fun (_ : Nat.Primes) (x : σ) i μ =>
      (matrixEqCard (2 ^ h) (hEquiv x).2 (iccLog m k wd (r (hEquiv x).1) μ i / logInProof_9 (mGe m))).toNNReal)
    hst (fun P _ y => by simp [Equiv.prodComm]) hprodImpl
  refine PairMemDomUpperData.SrcCompatAevalIffTgtData.mono' hreImpl ?_ ?_
  · rw [hRangeEqInfinitePlace]
  · rw [hSumEqCard]

theorem disjointInProof_15 (g : TendstoFinsetSumCondition) {i j : ℕ} (hij : i < j) : Disjoint (g.tendstoGtElimDistinct i) (g.tendstoGtElimDistinct j) := by
  unfold TendstoFinsetSumCondition.tendstoGtElimDistinct
  rw [Set.disjoint_left]
  rintro μ ⟨-, h1⟩ ⟨h2, -⟩
  have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  have : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * Real.exp (j * g.η) := by
    have := g.hValuePos
    have := g.hValuePos_2
    gcongr
  linarith

theorem oneBound_54 {L : ℕ} (t : TowerConstantsImpl g L) (iA d : ℕ) (μ : ℝ) :
    t.rangeCardBound iA d μ ≤ 1 := by
  unfold TowerConstantsImpl.rangeCardBound
  calc ∑ i ∈ Finset.range iA, (if d < t.cardBound_2 i then (g.tendstoGtElimDistinct i).indicator 1 μ else 0)
      ≤ ∑ i ∈ Finset.range iA, (g.tendstoGtElimDistinct i).indicator (1 : ℝ → ℝ≥0) μ :=
        Finset.sum_le_sum fun i _ => by split_ifs <;> simp
    _ ≤ 1 := by
      by_cases hμ : ∃ i ∈ Finset.range iA, μ ∈ g.tendstoGtElimDistinct i
      · obtain ⟨i₀, hi₀, hMGe⟩ := hμ
        have hNeInProof : ∀ j ∈ Finset.range iA, j ≠ i₀ → (g.tendstoGtElimDistinct j).indicator (1 : ℝ → ℝ≥0) μ = 0 := by
          intro j _ hj
          apply Set.indicator_of_notMem
          intro hFinsuppIdentity
          rcases lt_or_gt_of_ne hj with h' | h'
          · exact Set.disjoint_left.mp (disjointInProof_15 g h') hFinsuppIdentity hMGe
          · exact Set.disjoint_left.mp (disjointInProof_15 g h') hMGe hFinsuppIdentity
        rw [Finset.sum_eq_single_of_mem i₀ hi₀ hNeInProof]
        simp [Set.indicator_of_mem hMGe]
      · push Not at hμ
        rw [Finset.sum_eq_zero (fun i hi => Set.indicator_of_notMem (hμ i hi) _)]
        exact zero_le_one

theorem measurableConditionTowerConstants (hT : MGeValuePosKPosMGeData g L m (2 ^ h) k wd r iA tA) (α a : Fin (2 ^ h)) :
    MeasurableCondition (2 * m) ((towerConstants_2 hT α a α.isLt).rangeCardBound L) := by
  refine ⟨fun d => ?_, ⟨1, fun d μ => oneBound_54 _ _ _ _⟩, fun d μ => ?_, fun d hd => ?_⟩
  · unfold TowerConstantsImpl.rangeCardBound
    refine Finset.measurable_sum _ (fun i _ => ?_)
    split_ifs
    · exact measurable_one.indicator (by unfold TendstoFinsetSumCondition.tendstoGtElimDistinct; exact measurableSet_Ioc)
    · exact measurable_const
  · unfold TowerConstantsImpl.rangeCardBound
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h1 : d + 1 < (towerConstants_2 hT α a α.isLt).cardBound_2 i
    · have h2 : d < (towerConstants_2 hT α a α.isLt).cardBound_2 i := by omega
      simp [h1, h2]
    · simp [h1]
  · funext μ
    have hj := congrFun ((measurableConditionLogExp (ℓ := 0) hT α a).2.2.2 d hd) μ
    exact (xIdentity_118 hj).2.2

theorem primesGtTowerConstants (isLtInProof_6 : MGeLogTopLeData κ ω g L m h k Y ℓ S G wd)
    (hT : MGeValuePosKPosMGeData g L m (2 ^ h) k wd r iA tA) (hEquiv : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) {q : ℕ} [NeZero q]
    (hq : LogCondition κ ω m ℓ S wd (2 * m) q)
    (H : ∀ x : σ, w.SrcCompatAevalIffTgtData ω S (2 * m) (fun (_ : Nat.Primes) (_ : Unit) =>
        (towerConstants_2 hT (hEquiv x).1 (hEquiv x).2 (hEquiv x).1.isLt).rangeCardBound L) (fun _ => q) (m * wd) ((m : ℝ) ^ 38)⁻¹) :
    w.SrcCompatAevalIffTgtData ω S (2 * m) (fun (_ : Nat.Primes) (x : σ) =>
        (towerConstants_2 hT (hEquiv x).1 (hEquiv x).2 (hEquiv x).1.isLt).rangeCardBound L) (fun _ => q)
      (Fintype.card σ * (m * wd) + S ^ 31) (Fintype.card σ * ((m : ℝ) ^ 38)⁻¹ + 1 / S) := by
  obtain ⟨hm, -, -, hWLeD, hASImpl⟩ := powBoundInProof_264 isLtInProof_6
  have hWdPos : 0 ≤ wd := le_trans (by positivity) hWLeD
  have hLogEqLeTrans : (1 : ℝ) ≤ (200 * ℓ) ^ κ := one_le_pow₀ (by linarith [isLtInProof_6.hLe_8])
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have hHt := powLeG_2 isLtInProof_6
  have hcard : (Fintype.card σ : ℝ) = ((2 : ℝ) ^ h) ^ 2 := by
    rw [Fintype.card_congr hEquiv, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hsum : ∑ _x : σ, (m : ℝ) * wd = Fintype.card σ * (m * wd) := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSumEqCard : ∑ _x : σ, ((m : ℝ) ^ 38)⁻¹ = Fintype.card σ * ((m : ℝ) ^ 38)⁻¹ := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hBs : ∑ _x : σ, (m : ℝ) * wd ≤ G := by
    rw [hsum, hcard]
    refine le_trans ?_ hHt
    have h0 : 0 ≤ ((2 : ℝ) ^ h) ^ 2 * (m * wd) := by positivity
    calc ((2 : ℝ) ^ h) ^ 2 * (m * wd) = ((2 : ℝ) ^ h) ^ 2 * (m * wd) * 1 * 1 := by ring
      _ ≤ ((2 : ℝ) ^ h) ^ 2 * (m * wd) * m * (200 * ℓ) ^ κ := by gcongr
      _ = ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ κ := by ring
  have hB : (m : ℝ) * wd ≤ G := by
    refine le_trans ?_ hBs
    rw [hsum, hcard]
    have : (1 : ℝ) ≤ ((2 : ℝ) ^ h) ^ 2 := one_le_pow₀ hA1
    have h0 : 0 ≤ (m : ℝ) * wd := by positivity
    nlinarith
  have he : ((m : ℝ) ^ 38)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm)
  have hσ : (Fintype.card σ : ℝ) ≤ S := hcard ▸ hASImpl
  have hsg := PairMemDomUpperData.SrcCompatAevalIffTgtData.sumGt_4 (w := w) isLtInProof_6.powBoundAlgebraMap (n := 2 * m) hσ
    (s := fun x (_ : Nat.Primes) => (towerConstants_2 hT (hEquiv x).1 (hEquiv x).2 (hEquiv x).1.isLt).rangeCardBound L)
    (q := fun _ => q) (B := fun _ => (m : ℝ) * wd) (e := fun _ => ((m : ℝ) ^ 38)⁻¹)
    (fun _ => hB) hBs (fun _ => he) (fun x _ _ => measurableConditionTowerConstants hT (hEquiv x).1 (hEquiv x).2)
    (fun x _ d μ => by exact_mod_cast oneBound_54 _ L d μ) (powLeQ isLtInProof_6 hq σ).1 H
  refine PairMemDomUpperData.SrcCompatAevalIffTgtData.mono' hsg ?_ ?_
  · rw [hsum]
  · rw [hSumEqCard]

end ConeClosedBallCondition

end MGeRevPermApplyTheory
end ZeroFreeHalfPlane

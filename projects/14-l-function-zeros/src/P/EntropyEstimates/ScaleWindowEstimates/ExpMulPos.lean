module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.ResidueBoxFamilies.BoxPlaceSplittings.Small
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoiLeMul
public import P.GaloisPrimeEstimates.DepthProfiles.IoiLeMvPolynomial

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.RpowLeRpowRLeTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.Filter

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem matrixIdentity_729 {Γ : Type} [Fintype Γ] (u v : FamImpl w Γ) (X X' : MixedSampleSpace → Γ) (hX : IsUniformLocal X) (hX' : IsUniformLocal X') :
    conePairing (u.Y X) (v.Y X) = conePairing (u.Y X') (v.Y X') := by
  have h1 := powEqMatrix (u.Y X) (v.Y X)
  have h2 := powEqMatrix (u.Y X') (v.Y X')
  have e1 := FamilyOperations.hXEqvEq u X X' hX hX'
  have e2 := FamilyOperations.hXEqvEq v X X' hX hX'
  have e3Impl : radius (u.Y X ⊞₂ v.Y X) = radius (u.Y X' ⊞₂ v.Y X') := FamilyOperations.hXEqvEq (FamImpl.famInProof_4 u v) X X' hX hX'
  rw [e1, e2, e3Impl] at h1
  linarith

theorem icoIdentity_4 {g : TendstoFinsetSumCondition} {κ m : ℕ} (i₀ kl hMap : ℕ) (α : matrixInProof_2 κ m) (j i' : ℕ) {μ : ℝ} (hμ : μ ∈ g.tendstoGtElimDistinct i') :
    icoIndicator_2 g i₀ kl hMap α j μ = if i' ∈ Finset.Ico (i₀ - kl) (i₀ + hMap) ∧
      ((i₀ ≤ i' ∧ (α.2 : ℕ) + j < m) ∨ (i' < i₀ ∧ j < m)) then 1 else 0 := by
  unfold icoIndicator_2
  rw [Finset.sum_congr rfl (g := fun i => if i' = i then
      (if (i₀ ≤ i ∧ (α.2 : ℕ) + j < m) ∨ (i < i₀ ∧ j < m) then (1 : ℝ≥0) else 0) else 0)]
  · rw [Finset.sum_ite_eq]
    by_cases h1 : i' ∈ Finset.Ico (i₀ - kl) (i₀ + hMap) <;>
      by_cases h2 : (i₀ ≤ i' ∧ (α.2 : ℕ) + j < m) ∨ (i' < i₀ ∧ j < m) <;> simp [h1, h2]
  · intro i _
    by_cases hi : i' = i
    · subst hi
      simp [Set.indicator_of_mem hμ]
    · have hn : μ ∉ g.tendstoGtElimDistinct i := fun h => Set.disjoint_left.1 (g.disjointInProof_2 hi) hμ h
      simp [hi, Set.indicator_of_notMem hn]

theorem oneBound_103 {g : TendstoFinsetSumCondition} {κ m : ℕ} (i₀ kl hMap : ℕ) (α : matrixInProof_2 κ m) (j : ℕ) (μ : ℝ) :
    icoIndicator_2 g i₀ kl hMap α j μ ≤ 1 := by
  by_cases hμ : ∃ i', μ ∈ g.tendstoGtElimDistinct i'
  · obtain ⟨i', h⟩ := hμ
    rw [icoIdentity_4 i₀ kl hMap α j i' h]
    split_ifs <;> simp
  · push_neg at hμ
    have h0 : icoIndicator_2 g i₀ kl hMap α j μ = 0 := by
      unfold icoIndicator_2
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs
      · exact Set.indicator_of_notMem (hμ i) _
      · rfl
    rw [h0]
    exact zero_le_one

theorem valueEqZero_654 {g : TendstoFinsetSumCondition} {κ m : ℕ} (i₀ kl hMap : ℕ) (α : matrixInProof_2 κ m) {j : ℕ} (hj : m ≤ j) (μ : ℝ) :
    icoIndicator_2 g i₀ kl hMap α j μ = 0 := by
  unfold icoIndicator_2
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [if_neg]
  omega

theorem measurableInProof_18 {g : TendstoFinsetSumCondition} {κ m : ℕ} (i₀ kl hMap : ℕ) (α : matrixInProof_2 κ m) (j : ℕ) :
    Measurable (icoIndicator_2 g i₀ kl hMap α j) := by
  unfold icoIndicator_2
  refine Finset.measurable_sum _ fun i _ => ?_
  exact Measurable.ite (MeasurableSet.const _) (measurable_const.indicator measurableSet_Ioc) measurable_const

def expMulPos_2 (g : TendstoFinsetSumCondition) (i₀ kl hMap : ℕ) : TendstoFinsetSumCondition where
  β := g.β * Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η)
  η := g.η
  K := kl + hMap
  hValuePos := mul_pos g.hValuePos (Real.exp_pos _)
  hValuePos_2 := g.hValuePos_2
  hLe_3 := g.hLe_3

theorem addIdentity_434 (g : TendstoFinsetSumCondition) (i₀ kl hMap i : ℕ) :
    (expMulPos_2 g i₀ kl hMap).tendstoGtElimDistinct i = g.tendstoGtElimDistinct (i + (i₀ - kl)) := by
  unfold TendstoFinsetSumCondition.tendstoGtElimDistinct expMulPos_2
  dsimp only
  congr 1
  · rw [mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring
  · rw [mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring

theorem addIdentityIcoIdentity {g : TendstoFinsetSumCondition} {κ m : ℕ} (i₀ kl hMap : ℕ) (existsDenCast : kl ≤ i₀) (α : matrixInProof_2 κ m) :
    (expMulPos_2 g i₀ kl hMap).LamCondition (icoIndicator_2 g i₀ kl hMap α) := by
  refine ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩
  · rw [addIdentity_434] at hμ hμ'
    rw [icoIdentity_4 i₀ kl hMap α j _ hμ, icoIdentity_4 i₀ kl hMap α j _ hμ']
  · unfold icoIndicator_2
    refine Finset.sum_eq_zero fun i hi => ?_
    split_ifs
    · refine Set.indicator_of_notMem ?_ _
      have hi' := Finset.mem_Ico.1 hi
      have h := hμ (i - (i₀ - kl)) (by
        show i - (i₀ - kl) < kl + hMap
        omega)
      rwa [addIdentity_434, Nat.sub_add_cancel (by omega)] at h
    · rfl

theorem mulBoundInProof_267 {g : TendstoFinsetSumCondition} {κ m n : ℕ} {i₀ kl hMap : ℕ} {ε : ℝ} (α : matrixInProof_2 κ m) (hmn : m ≤ n)
    (existsDenCast : kl ≤ i₀) (hε : 0 < ε) (hSubMemPow : ε ≤ 1 / 10) (hLogIdentity_7 : hMap = ⌈Real.log 2 / g.η⌉₊)
    (hKlEqLog : kl = ⌈Real.log ε⁻¹ / g.η⌉₊) :
    rangeIoi n (icoIndicator_2 g i₀ kl hMap α) (icoIndicator_2 g i₀ kl hMap α) ≤ m * ε⁻¹ := by
  have htrImpl : rangeIoi n (icoIndicator_2 g i₀ kl hMap α) (icoIndicator_2 g i₀ kl hMap α) =
      rangeIoi m (icoIndicator_2 g i₀ kl hMap α) (icoIndicator_2 g i₀ kl hMap α) := by
    unfold rangeIoi
    symm
    refine Finset.sum_subset (Finset.range_mono hmn) fun j _ hj => ?_
    have hj' : m ≤ j := by simpa using hj
    simp [valueEqZero_654 i₀ kl hMap α hj']
  rw [htrImpl]
  refine (rangeIoiLeMul_2 (addIdentityIcoIdentity i₀ kl hMap existsDenCast α) (oneBound_103 i₀ kl hMap α)
    (measurableInProof_18 i₀ kl hMap α)).trans ?_
  have hη := g.hValuePos_2
  have hOneBound_22 := g.hLe_3
  have hOneDivIdentity_3 : (10 : ℝ) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε]
    linarith
  have hAlgebraMapNeZero : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (by linarith)
  have hl1Impl : Real.log ε⁻¹ ≤ ε⁻¹ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hl2Impl : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hLogEqLogNonneg_6 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hc1 : (kl : ℝ) < Real.log ε⁻¹ / g.η + 1 := by
    rw [hKlEqLog]
    exact Nat.ceil_lt_add_one (div_nonneg hAlgebraMapNeZero hη.le)
  have hc2Impl : (hMap : ℝ) < Real.log 2 / g.η + 1 := by
    rw [hLogIdentity_7]
    exact Nat.ceil_lt_add_one (div_nonneg hLogEqLogNonneg_6 hη.le)
  have hK : ((expMulPos_2 g i₀ kl hMap).K : ℝ) * (expMulPos_2 g i₀ kl hMap).η ≤ ε⁻¹ := by
    show ((kl + hMap : ℕ) : ℝ) * g.η ≤ ε⁻¹
    push_cast
    have e1 : Real.log ε⁻¹ / g.η * g.η = Real.log ε⁻¹ := div_mul_cancel₀ _ hη.ne'
    have e2 : Real.log 2 / g.η * g.η = Real.log 2 := div_mul_cancel₀ _ hη.ne'
    nlinarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  exact mul_le_mul_of_nonneg_left hK hm0

theorem famProductSubmodules_2 {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {C c : ℕ} {ε Θ : ℝ} {r κ m N : ℕ} {ϖ : ℝ≥0} {i₀ kl hMap : ℕ}
    (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) (hS : PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap) {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] (J : ∀ α : matrixInProof_2 κ m, w.AtTopMeasureCondition sc (Q α.2) (icoIndicator_2 g i₀ kl hMap α))
    (B : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q) (hB : IsUniformLocal B) :
    radius ((FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B) ≤ Θ ^ 4 := by
  classical
  obtain ⟨hPowEqBy, -, hEBound⟩ := hT
  have hsmImpl := (ResidueFamilyEstimates.InvLeInvMulLtMulTheory.small sc.T sc.e hPowEqBy hEBound).1
  have hBc := (iffCardSubmoduleIndep (E := fun α ω => B ω α)).1 hB
  have prodApply : ∀ α, (J α).Y (fun o => B o α) ∈ submoduleMatrix_14 w.A (fun o => B o α) :=
    fun α => ⟨(J α).fix _ (hBc.1 α), (J α).mean _ (hBc.1 α)⟩
  have P : radius ((FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B) ^ 2 =
      ∑ α, radius ((J α).Y fun o => B o α) ^ 2 := by
    rw [← matrixEqPow]
    simp only [← matrixEqPow]
    exact ResidueFamilyEstimates.InvLeInvMulLtMulTheory.matrixIdentity_82 hBc.2 prodApply prodApply
  have hΘ := hS.leTransLe
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.hMLeR) hS.r_le
  have hκ := hS.realInProof_6
  have hmn : m ≤ sc.n := hS.hMLeR.trans hS.r_le_n
  have powNeZero : ∀ α : matrixInProof_2 κ m, radius ((J α).Y fun o => B o α) ^ 2 ≤ Θ ^ 2 + 1 := by
    intro α
    have h1 := (abs_le.1 ((J α).rangeIoiLeMul w (hBc.1 α))).2
    have h2 := mulBoundInProof_267 (n := sc.n) α hmn hS.nBound_2 hS.ε_pos hS.cardDepLe hS.hLogIdentity hS.finCasesEq
    have h3 : (m : ℝ) * ε⁻¹ ≤ Θ ^ 2 := by
      rw [sq]
      exact mul_le_mul hm hS.hLe_36 (inv_nonneg.2 hS.ε_pos.le) (by linarith)
    linarith
  have hsum : ∑ α : matrixInProof_2 κ m, radius ((J α).Y fun o => B o α) ^ 2 ≤ (κ * (m + 1) : ℝ) * (Θ ^ 2 + 1) := by
    refine (Finset.sum_le_sum fun α _ => powNeZero α).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have realInProof_62 : (κ * (m + 1) : ℝ) ≤ Θ * (Θ + 1) :=
    mul_le_mul hκ (by linarith) (by positivity) (by linarith)
  have hbig : Θ * (Θ + 1) * (Θ ^ 2 + 1) ≤ (Θ ^ 4) ^ 2 := by
    have a1 : Θ + 1 ≤ 2 * Θ := by linarith
    have a2 : Θ ^ 2 + 1 ≤ 2 * Θ ^ 2 := by nlinarith
    have a3 : Θ * (Θ + 1) * (Θ ^ 2 + 1) ≤ Θ * (2 * Θ) * (2 * Θ ^ 2) := by
      have hFrameIdentity_4 : 0 ≤ Θ := by linarith
      gcongr
    have ackBound_2 : (100 : ℝ) ^ 4 ≤ Θ ^ 4 := pow_le_pow_left₀ (by norm_num) hΘ 4
    have ackBound_3 : 4 * Θ ^ 4 ≤ Θ ^ 4 * Θ ^ 4 := mul_le_mul_of_nonneg_right (by norm_num at ackBound_2; linarith) (by positivity)
    calc Θ * (Θ + 1) * (Θ ^ 2 + 1) ≤ Θ * (2 * Θ) * (2 * Θ ^ 2) := a3
      _ = 4 * Θ ^ 4 := by ring
      _ ≤ Θ ^ 4 * Θ ^ 4 := ackBound_3
      _ = (Θ ^ 4) ^ 2 := by ring
  have hsq : radius ((FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B) ^ 2 ≤ (Θ ^ 4) ^ 2 := by
    rw [P]
    refine hsum.trans ((mul_le_mul_of_nonneg_right realInProof_62 (by positivity)).trans hbig)
  have h0 := valueNonneg ((FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B)
  have h4 : (0 : ℝ) ≤ Θ ^ 4 := by positivity
  nlinarith

theorem mulBoundInProof_250 (sc : UltrafilterTendstoAtTopRepData) (hT : (10 : ℝ) ^ 5000 ≤ sc.T) : 2 * ResidueFamilyEstimates.oneInProof sc 4 ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have hValueEqZero_38 : (2 : ℝ) ^ (122 : ℕ) ≤ sc.T :=
    le_trans (le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 122)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 122 ≤ 5000))) hT
  have h2 : (2 : ℝ) ≤ sc.T ^ (2 / 243 : ℝ) := by
    have e : ((2 : ℝ) ^ (122 : ℕ)) ^ (2 / 243 : ℝ) = (2 : ℝ) ^ ((122 : ℝ) * (2 / 243)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h3 : (2 : ℝ) ≤ (2 : ℝ) ^ ((122 : ℝ) * (2 / 243)) := by
      have := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) (show (1 : ℝ) ≤ 122 * (2 / 243) by norm_num)
      simpa using this
    calc (2 : ℝ) ≤ (2 : ℝ) ^ ((122 : ℝ) * (2 / 243)) := h3
      _ = ((2 : ℝ) ^ (122 : ℕ)) ^ (2 / 243 : ℝ) := e.symm
      _ ≤ sc.T ^ (2 / 243 : ℝ) := Real.rpow_le_rpow (by positivity) hValueEqZero_38 (by norm_num)
  have hsplit : ResidueFamilyEstimates.oneInProof sc 5 = ResidueFamilyEstimates.oneInProof sc 4 * sc.T ^ (2 / 243 : ℝ) := by
    unfold ResidueFamilyEstimates.oneInProof
    rw [← Real.rpow_add hT0Impl]
    norm_num
  rw [hsplit]
  have hBijectiveKerEqSpanEq : 0 ≤ ResidueFamilyEstimates.oneInProof sc 4 := by
    unfold ResidueFamilyEstimates.oneInProof
    positivity
  nlinarith

end ArtinLSeries.Filter.RpowLeRpowRLeTheory

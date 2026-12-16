module

public import P.EntropyEstimates.ShiftedEntropyInequality.ScInvAnti
public import P.EntropyEstimates.ShiftedEntropyInequality.CardLeIcc
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.BoxPlaceSplittings.Small
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.RLeScTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

theorem ioiLeMul_2 {g : TendstoFinsetSumCondition} {a : ℕ → ℝ → ℝ≥0}
    (hz : ∀ m μ, μ ∉ Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) → a m μ = 0) (h1 : ∀ m μ, a m μ ≤ 1)
    (hm : ∀ m, Measurable (a m)) (m : ℕ) :
    ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ ≤ g.K * g.η := by
  set B := g.β * Real.exp (g.K * g.η) with hB
  have hβ := g.hValuePos
  have expInProof_153 : g.β ≤ B := le_mul_of_one_le_right hβ.le (Real.one_le_exp (by have := g.hValuePos_2; positivity))
  set f : ℝ → ℝ := fun μ => (a m μ : ℝ) * a m μ / μ
  set u : ℝ → ℝ := (Set.Ioc g.β B).indicator fun μ => μ⁻¹
  have hfu : ∀ μ ∈ Set.Ioi (0 : ℝ), f μ ≤ u μ := by
    intro μ hμ
    by_cases hI : μ ∈ Set.Ioc g.β B
    · simp only [f, u, Set.indicator_of_mem hI]
      have h0 : (0 : ℝ) ≤ a m μ := (a m μ).2
      have h1Impl : (a m μ : ℝ) ≤ 1 := by exact_mod_cast h1 m μ
      rw [div_eq_mul_inv]
      have : (a m μ : ℝ) * a m μ ≤ 1 := by nlinarith
      have hinv : 0 ≤ μ⁻¹ := inv_nonneg.mpr (le_of_lt hμ)
      nlinarith
    · simp only [f, u, Set.indicator_of_notMem hI, hz m μ hI]
      simp
  have hf_meas : Measurable f := by
    have := hm m
    fun_prop
  have hu_int : IntegrableOn u (Set.Ioi 0) := by
    have : IntegrableOn (fun μ : ℝ => μ⁻¹) (Set.Ioc g.β B) := by
      have hcont : ContinuousOn (fun μ : ℝ => μ⁻¹) (Set.Icc g.β B) :=
        continuousOn_inv₀.mono fun x hx => ne_of_gt (lt_of_lt_of_le hβ hx.1)
      exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    exact (this.integrable_indicator measurableSet_Ioc).integrableOn
  have hf_int : IntegrableOn f (Set.Ioi 0) := by
    refine Integrable.mono' hu_int hf_meas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun μ hμ => ?_)
    have rEqZero : 0 ≤ f μ := by
      simp only [f]
      have : (0 : ℝ) ≤ μ := le_of_lt hμ
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg rEqZero]
    exact hfu μ hμ
  calc ∫ μ in Set.Ioi (0 : ℝ), f μ ≤ ∫ μ in Set.Ioi (0 : ℝ), u μ :=
        setIntegral_mono_on hf_int hu_int measurableSet_Ioi hfu
    _ = ∫ μ in Set.Ioc g.β B, μ⁻¹ := by
        rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
        congr 1
        rw [Set.inter_eq_left.mpr]
        exact fun x hx => lt_trans hβ hx.1
    _ = Real.log (B / g.β) := by
        rw [← intervalIntegral.integral_of_le expInProof_153, integral_inv_of_pos hβ (lt_of_lt_of_le hβ expInProof_153)]
    _ = g.K * g.η := by
        rw [hB, mul_div_cancel_left₀ _ (ne_of_gt hβ), Real.log_exp]


def expMulPos_3 (g : TendstoFinsetSumCondition) (i₀ kl hMap : ℕ) : TendstoFinsetSumCondition where
  β := g.β * Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η)
  η := g.η
  K := kl + hMap
  hValuePos := mul_pos g.hValuePos (Real.exp_pos _)
  hValuePos_2 := g.hValuePos_2
  hLe_3 := g.hLe_3

theorem iocEqIocExp {g : TendstoFinsetSumCondition} {i₀ kl hMap : ℕ} (existsDenCast : kl ≤ i₀) :
    Set.Ioc (expMulPos_3 g i₀ kl hMap).β ((expMulPos_3 g i₀ kl hMap).β *
      Real.exp ((expMulPos_3 g i₀ kl hMap).K * (expMulPos_3 g i₀ kl hMap).η)) = iocExp g i₀ kl hMap := by
  unfold iocExp expMulPos_3
  dsimp only
  congr 1
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  push_cast [Nat.cast_sub existsDenCast]
  ring

theorem coneLeMul {g : TendstoFinsetSumCondition} {n i₀ kl hMap : ℕ} {ε : ℝ} (existsDenCast : kl ≤ i₀) (hε : 0 < ε) (hSubMemPow : ε ≤ 1 / 10)
    (hLogIdentity_7 : hMap = ⌈Real.log 2 / g.η⌉₊) (hKlEqLog : kl = ⌈Real.log ε⁻¹ / g.η⌉₊) :
    rangeIoi n (Cone.coneInProof_2 n ((iocExp g i₀ kl hMap).indicator fun _ => (1 : ℝ≥0))) (Cone.coneInProof_2 n ((iocExp g i₀ kl hMap).indicator fun _ => (1 : ℝ≥0))) ≤ n * ε⁻¹ := by
  have hz : ∀ j μ, μ ∉ Set.Ioc (expMulPos_3 g i₀ kl hMap).β ((expMulPos_3 g i₀ kl hMap).β *
      Real.exp ((expMulPos_3 g i₀ kl hMap).K * (expMulPos_3 g i₀ kl hMap).η)) → Cone.coneInProof_2 n ((iocExp g i₀ kl hMap).indicator fun _ => (1 : ℝ≥0)) j μ = 0 := by
    intro j μ hμ
    rw [iocEqIocExp existsDenCast] at hμ
    simp only [Cone.coneInProof_2]
    split_ifs
    · exact Set.indicator_of_notMem hμ _
    · rfl
  have h1 : ∀ j μ, Cone.coneInProof_2 n ((iocExp g i₀ kl hMap).indicator fun _ => (1 : ℝ≥0)) j μ ≤ 1 := by
    intro j μ
    simp only [Cone.coneInProof_2]
    split_ifs
    · by_cases h : μ ∈ iocExp g i₀ kl hMap <;> simp [Set.indicator, h]
    · exact zero_le_one
  have hm : ∀ j, Measurable (Cone.coneInProof_2 n ((iocExp g i₀ kl hMap).indicator fun _ => (1 : ℝ≥0)) j) := by
    intro j
    simp only [Cone.coneInProof_2]
    split_ifs
    · exact measurable_const.indicator (by unfold iocExp; exact measurableSet_Ioc)
    · exact measurable_const
  have hK : ((expMulPos_3 g i₀ kl hMap).K : ℝ) * (expMulPos_3 g i₀ kl hMap).η ≤ ε⁻¹ := by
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
    show ((kl + hMap : ℕ) : ℝ) * g.η ≤ ε⁻¹
    push_cast
    have e1 : Real.log ε⁻¹ / g.η * g.η = Real.log ε⁻¹ := div_mul_cancel₀ _ hη.ne'
    have e2 : Real.log 2 / g.η * g.η = Real.log 2 := div_mul_cancel₀ _ hη.ne'
    nlinarith
  unfold rangeIoi
  calc ∑ j ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (Cone.coneInProof_2 n ((iocExp g i₀ kl hMap).indicator fun _ => (1 : ℝ≥0)) j μ : ℝ) * Cone.coneInProof_2 n ((iocExp g i₀ kl hMap).indicator fun _ => (1 : ℝ≥0)) j μ / μ
      ≤ ∑ _j ∈ Finset.range n, ε⁻¹ :=
        Finset.sum_le_sum fun j _ => (ioiLeMul_2 hz h1 hm j).trans hK
    _ = n * ε⁻¹ := by simp

theorem mulBoundInProof_378 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc sc' : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {C c : ℕ} {ε Θ : ℝ} {r κ m N : ℕ}
    {ϖ : ℝ≥0} {i₀ kl hMap : ℕ} (hS : PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap) (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc')
    (hn : sc'.n = m) {q : ℕ} [NeZero q] (J : w.AtTopMeasureCondition sc' q (Cone.coneInProof_2 sc'.n ((iocExp g i₀ kl hMap).indicator fun _ => (1 : ℝ≥0))))
    {Z : MixedSampleSpace → ZMod q} (hZImpl : IsUniformLocal Z) : radius (J.Y Z) ≤ 2 * Θ := by
  obtain ⟨hPowEqBy, -, hEBound⟩ := hT
  have hsmImpl := (ResidueFamilyEstimates.InvLeInvMulLtMulTheory.small sc'.T sc'.e hPowEqBy hEBound).1
  have h1 := (abs_le.1 (J.rangeIoiLeMul w hZImpl)).2
  have h2 := coneLeMul (n := sc'.n) hS.nBound_2 hS.ε_pos hS.cardDepLe hS.hLogIdentity hS.finCasesEq
  have hΘ := hS.leTransLe
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.hMLeR) hS.r_le
  have h3 : (sc'.n : ℝ) * ε⁻¹ ≤ Θ ^ 2 := by
    rw [hn, sq]
    exact mul_le_mul hm hS.hLe_36 (inv_nonneg.2 hS.ε_pos.le) (by linarith)
  have h4 : radius (J.Y Z) ^ 2 ≤ (2 * Θ) ^ 2 := by nlinarith
  have h0 := valueNonneg (J.Y Z)
  nlinarith

theorem spanLePow_2 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc sc' : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {C c : ℕ} {ε Θ : ℝ} {r κ m N : ℕ}
    {ϖ : ℝ≥0} {i₀ kl hMap : ℕ} (hS : PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap) (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc')
    (hn : sc'.n = m) {Q' : Fin (m + 1) → ℕ} [∀ i, NeZero (Q' i)]
    (K : ∀ i, w.AtTopMeasureCondition sc' (Q' i) (Cone.coneInProof_2 sc'.n ((iocExp g i₀ kl hMap).indicator fun _ => (1 : ℝ≥0))))
    (j : matrixInProof_2 κ m → Fin (m + 1)) (Z : MixedSampleSpace → ∀ α : matrixInProof_2 κ m, ZMod (Q' (j α))) (hZImpl : ∀ α, IsUniformLocal fun o => Z o α) :
    radius (boxSum Finset.univ fun α : matrixInProof_2 κ m => ((m : ℝ≥0) - (α.2 : ℕ)) • (K (j α)).Y fun o => Z o α) ≤ Θ ^ 5 := by
  refine (ArtinLSeries.FloorNonnegCardIccTheory_2.spanLeSum _ _).trans ?_
  have hΘ := hS.leTransLe
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.hMLeR) hS.r_le
  have hκ := hS.realInProof_6
  have powNeZero : ∀ α : matrixInProof_2 κ m, radius (((m : ℝ≥0) - (α.2 : ℕ)) • (K (j α)).Y fun o => Z o α) ≤ Θ * (2 * Θ) := by
    intro α
    rw [valuationIdentity_3]
    have hc : (((m : ℝ≥0) - (α.2 : ℕ) : ℝ≥0) : ℝ) ≤ Θ :=
      le_trans (by exact_mod_cast (tsub_le_self : (m : ℝ≥0) - (α.2 : ℕ) ≤ m)) hm
    exact mul_le_mul hc (mulBoundInProof_378 hS hT hn (K (j α)) (hZImpl α)) (valueNonneg _) (by linarith)
  have realInProof_62 : (κ * (m + 1) : ℝ) ≤ Θ * (Θ + 1) := mul_le_mul hκ (by linarith) (by positivity) (by linarith)
  have hbig : Θ * (Θ + 1) * (Θ * (2 * Θ)) ≤ Θ ^ 5 := by
    have b1Impl : Θ + 1 ≤ 2 * Θ := by linarith
    have hFrameIdentity_4 : 0 ≤ Θ := by linarith
    calc Θ * (Θ + 1) * (Θ * (2 * Θ)) ≤ Θ * (2 * Θ) * (Θ * (2 * Θ)) := by gcongr
      _ = 4 * Θ ^ 4 := by ring
      _ ≤ Θ * Θ ^ 4 := by gcongr; linarith
      _ = Θ ^ 5 := by ring
  calc ∑ α : matrixInProof_2 κ m, radius (((m : ℝ≥0) - (α.2 : ℕ)) • (K (j α)).Y fun o => Z o α)
      ≤ ∑ _α : matrixInProof_2 κ m, Θ * (2 * Θ) := Finset.sum_le_sum fun α _ => powNeZero α
    _ = (κ * (m + 1) : ℝ) * (Θ * (2 * Θ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring
    _ ≤ Θ * (Θ + 1) * (Θ * (2 * Θ)) := mul_le_mul_of_nonneg_right realInProof_62 (by positivity)
    _ ≤ Θ ^ 5 := hbig

theorem famBijective {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc sc' : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {C c : ℕ} {ε Θ : ℝ} {r κ m N : ℕ}
    {ϖ : ℝ≥0} {i₀ kl hMap : ℕ} (hS : PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap) (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc')
    (hn : sc'.n = m) {Q' : Fin (m + 1) → ℕ} [∀ i, NeZero (Q' i)]
    (K : ∀ i, w.AtTopMeasureCondition sc' (Q' i) (Cone.coneInProof_2 sc'.n ((iocExp g i₀ kl hMap).indicator fun _ => (1 : ℝ≥0))))
    (v : SpecAlgebraicClosureCarrier) (X : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q') (hX : IsUniformLocal X) :
    radius ((famInProof_7 (κ := κ) K v).Y X) ≤ Θ ^ 5 := by
  cases v with
  | some b =>
    exact spanLePow_2 hS hT hn K (fun α => α.2) (fun o => existsEquivPerm b (X o))
      ((iffCardSubmoduleIndep (E := fun α o => existsEquivPerm (κ := κ) b (X o) α)).1
        (FamilyOperations.comapGt (cardOfBijectiveCardCongrGt (bijectiveInProof b)) X hX)).1
  | none =>
    exact spanLePow_2 hS hT hn K (fun α => Fin.rev α.2) (fun o => matrixZMod_12 (X o))
      ((iffCardSubmoduleIndep (E := fun α o => matrixZMod_12 (X o) α)).1
        (FamilyOperations.comapGt (cardOfBijectiveCardCongrGt bijectiveMatrixZMod) X hX)).1

end ArtinLSeries.Filter.RLeScTheory_2

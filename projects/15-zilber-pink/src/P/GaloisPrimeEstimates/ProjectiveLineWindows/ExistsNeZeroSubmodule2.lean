module
public import P.GaloisPrimeEstimates.BumpProfiles.NeZeroAlgebraMapCondition
public import P.GaloisPrimeEstimates.ProjectiveLineWindows.TowerConstants
public import P.GaloisPrimeEstimates.ProjectiveLineWindows.DistLeSum2
public import P.GaloisPrimeEstimates.ProjectiveLineWindows.InlConditionLeDist
public import P.RationalPointApproximation.RationalPointSteps.SupportMonomialLeDist2
public import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

attribute [-instance] ArithmeticProofFramework.Ultralimits.instFactPrimeValNat_p

set_option maxHeartbeats 800000

theorem PairMemDomUpperData.existsNeZeroSubmodule (c₀ : ℕ) : ∃ c : ℕ, ∀ (w : PairMemDomUpperData) (ω : TotalDegreeRegularCondition) (S G L l η : ℝ) (q₁ qYImpl : ℕ)
    [NeZero q₁] [NeZero qYImpl] (U : ℝ → ℝ≥0) (X : MixedSampleSpace → ZMod q₁) (Y : MixedSampleSpace → ZMod qYImpl)
    (f g : Nat.Primes → ℝ → ℝ≥0),
    UltrafilterFilterAtTopUniformOnData ω S G → 2 ≤ L → Real.log S ≤ L → (∀ P ∈ ω.S, Real.log P ≤ L) →
    L ^ c ≤ S → 100 * L ≤ √S → S ^ 60 ≤ l → l ^ 2 ≤ G → l ^ 4 ≤ G → Real.log q₁ ≤ S →
    0 < η → η ≤ 1 / 5 → 2 ≤ l → (∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P) →
    (∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 60 ≤ q₁) → (∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ qYImpl) →
    (qYImpl : ℝ) * S ^ 40 ≤ q₁ → IsUniformLocal (pairVariables X Y) →
    Measurable U → (∀ μ, U μ ≤ 1) →
    (∀ P ∈ ω.S, Measurable (f P) ∧ Measurable (g P) ∧ (∀ μ, (f P μ : ℝ) ≤ 3) ∧ (∀ μ, (g P μ : ℝ) ≤ 3) ∧
      ∀ e₁ e₂ : MixedSampleSpace → ZMod (P : ℕ), IsUniformLocal (pairVariables e₁ e₂) →
        hZImpl (P : ℕ) (fun i => ((toNNRealSubmodule i : ℕ) : ℤ))
                 (fun v => l.toNNReal • w.indicatorIdentity P U fun ω => e₁ ω + ((toNNRealSubmodule v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
          l.toNNReal • (w.indicatorIdentity P (f P) (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.indicatorIdentity P (g P) (fun ω => e₁ ω + 2 * e₂ ω))) →
    w.SrcCompatAevalIffTgtData ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof U) (fun _ => q₁) (l * L ^ c₀) (200 / S) →
    w.FamilyCondition ω S 1 (fun P => Sum.elim (fun (_ : Unit) => digitsInProof (f P)) (fun (_ : Unit) => digitsInProof (g P)))
      (Sum.elim (fun _ => lieLeNorm (mvPolynomialPolynomial_2 X fun ω => 6 * lieLeNorm Y ω)) (fun _ => lieLeNorm (mvPolynomialPolynomial_2 X fun ω => 2 * lieLeNorm Y ω)))
      (l * L ^ c) (650 / S) := by
  refine ⟨c₀ + 40, ?_⟩
  intro w ω S G L l η q₁ qYImpl _ _ U X Y f g hreg hL2 hLogBound_40 hLogLeS hLc hBallMembership toBlocksInProof_2 hPowLeG_3 toNNRealInProof_30 hPInProof_4 hValueNonneg_21 hLe_61 hl2Impl errInProof_14
    hq₁ hPowBound_79 toNNRealInProof_31 hXY measurableSetInProof_34 extInProof hfg unitInProof_2
  obtain ⟨hSBound_3, hSLeSubmoduleCompletion, hLogLeS_2, hPowEqPowLePowRight⟩ := id hreg
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hAlgebraMapNeZero : 0 < l := by linarith
  have hL1Impl : 1 ≤ L := by linarith
  have hSqrtEqMulSelfSqrt_2 : √S ≤ S := Real.sqrt_le_iff.mpr ⟨hS0.le, by nlinarith⟩
  have hLipschitzOnWithIdentity : L ≤ S := by linarith
  have mvPolynomialInProof_11 : 40000 ≤ S := by
    have h1 : 200 ≤ √S := by linarith
    have h2 := Real.sq_sqrt hS0.le
    nlinarith
  have hPowEqLeSelfPow_19 : S ≤ S ^ 60 := le_self_pow₀ hS1 (by norm_num)
  have hLogBound_44 : S ≤ l := hPowEqLeSelfPow_19.trans toBlocksInProof_2
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have h1 := ω.expLeAdd
    rw [h, Finset.sum_empty] at h1
    norm_num at h1
  have hLogLeL_2 : Real.log l ≤ L := by
    have h1 : l ≤ (P₀ : ℝ) := by linarith [(errInProof_14 P₀ hP₀).2]
    exact (Real.log_le_log hAlgebraMapNeZero h1).trans (hLogLeS P₀ hP₀)
  have hLogIdentity_30 : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP => (hLogLeS P hP).trans hLipschitzOnWithIdentity
  have hn3 : ∀ v : Fin 3, toNNRealSubmodule v ≤ 6 := by
    intro v; fin_cases v <;> simp [toNNRealSubmodule]
  have submoduleZMod_7 : ∀ P : Nat.Primes, ∃ E₆ E' : MixedSampleSpace → ZMod ((P : ℕ) ^ 1), P ∈ ω.S → IsUniformLocal (pairVariables E₆ E') ∧
      Indep E' (pairVariables (lieLeNorm (mvPolynomialPolynomial_2 X fun ω => 6 * lieLeNorm Y ω)) E₆) ∧
      eventProbability (fun ω => E₆ ω ≠ submoduleInProof_2 ((P : ℕ) ^ 1) (lieLeNorm (mvPolynomialPolynomial_2 X fun ω => 6 * lieLeNorm Y ω)) ω) +
        eventProbability (fun ω => E' ω ≠ submoduleInProof_2 ((P : ℕ) ^ 1) (lieLeNorm Y) ω) + 12 * (qYImpl : ℝ) / q₁ ≤ rankLeMinpoly S := by
    intro P
    by_cases hP : P ∈ ω.S
    · have naturalInProof_35 := (errInProof_14 P hP).1
      have hp0 : (0 : ℝ) ≤ ((P : ℕ) ^ 1 : ℕ) := by positivity
      have hpP : (((P : ℕ) ^ 1 : ℕ) : ℝ) = (P : ℝ) := by push_cast; ring
      have relIndexInProof_2 : 1 ≤ S ^ 60 := one_le_pow₀ hS1
      have memComplSingletonIff : 1 ≤ S ^ 20 := one_le_pow₀ hS1
      have hPosOfMulPosRightIdentity : (0 : ℝ) ≤ (P : ℝ) := by positivity
      have hPowEqBy_65 : (P : ℕ) ^ 1 ≤ q₁ := by
        have h1 := hq₁ P hP
        have h2 : (P : ℝ) ≤ q₁ := by nlinarith
        rw [pow_one]; exact_mod_cast h2
      have hPowEqBy_42 : (P : ℕ) ^ 1 ≤ qYImpl := by
        have h1 := hPowBound_79 P hP
        have h2 : (P : ℝ) ≤ qYImpl := by nlinarith
        rw [pow_one]; exact_mod_cast h2
      obtain ⟨univImage_39, A', hu, hi, h6Impl, h'⟩ := zModLeSubmodule_2 hXY ((P : ℕ) ^ 1) hPowEqBy_65 hPowEqBy_42
      have hValuePos_41 : (0 : ℝ) < qYImpl := by
        have : (0 : ℕ) < qYImpl := Nat.pos_of_ne_zero (NeZero.ne qYImpl)
        exact_mod_cast this
      refine ⟨univImage_39, A', fun _ => ⟨hu, hi, ?_⟩⟩
      rw [hpP] at h6Impl h'
      exact ToNNRealInvRingEquivCongrTheory.addBound_172 hSBound_3 hPosOfMulPosRightIdentity hValuePos_41 h6Impl h' (hq₁ P hP) (hPowBound_79 P hP) toNNRealInProof_31
    · exact ⟨0, 0, fun h => absurd h hP⟩
  choose E₆ E' hE using submoduleZMod_7
  have hMonoIdentity_11 : MeasurableConditionCardCondition ω S 1 fun (_ : Nat.Primes) (_ : Unit) => digitsInProof U :=
    PrimesRightInvTheory.primesGt (γ := fun _ => U) hS1 hS1 hLogIdentity_30 fun _ _ => ⟨measurableSetInProof_34, fun μ => by exact_mod_cast extInProof μ⟩
  have hlab : ∀ v : Fin 3, ∃ (y : w.A.M.F) (stepSub : Nat.Primes → ℝ),
      IsRat w.d y (20 * √L * √(1 + Real.log (√L * S)) + 2) (l * L ^ c₀) ∧ (∀ P, 0 ≤ stepSub P) ∧
      ∑ P ∈ ω.S, ω.w P * stepSub P ≤ 200 / S + 1 / S ∧
      ∀ P ∈ ω.S, ∀ E : Unit → MixedSampleSpace → ZMod ((P : ℕ) ^ 1),
        SubmoduleCondition_2 (rankLeMinpoly S) E (fun _ => lieLeNorm (mvPolynomialPolynomial_2 X fun ω => ((toNNRealSubmodule v : ℕ) : ℤ) * lieLeNorm Y ω)) →
        dist (w.A.reduceFiltration P y) (w.lNeCard P 1 (fun (_ : Unit) => digitsInProof U) E) ≤ stepSub P := by
    intro v
    have hV := unitInProof_2 (fun _ => mvPolynomialPolynomial_2 X fun ω => ((toNNRealSubmodule v : ℕ) : ℤ) * lieLeNorm Y ω)
      (PrimesRightInvTheory.singleSumEqSingleGt (PrimesRightInvTheory.zModInfty hXY _))
    have ht : lamInProof ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof U)
        (fun _ => lieLeNorm (mvPolynomialPolynomial_2 X fun ω => ((toNNRealSubmodule v : ℕ) : ℤ) * lieLeNorm Y ω)) :=
      PrimesRightInvTheory.lamInProof_22 hMonoIdentity_11 (fun _ => PrimesRightInvTheory.locGtMul hXY.1 _) fun P hP =>
        ⟨_, PrimesRightInvTheory.submoduleConditionGtZMod hXY (hE P hP).1 (hE P hP).2.2 (toNNRealSubmodule v) (hn3 v)⟩
    have sqrtLog_7 : ∀ P ∈ ω.S, ∀ E : Unit → MixedSampleSpace → ZMod ((P : ℕ) ^ 1), (IsUniformLocal fun o α => E α o) →
        radius (w.lNeCard P 1 ((fun (_ : Nat.Primes) (_ : Unit) => digitsInProof U) P) E) ≤ √L := by
      intro P hP E squarefreeInProof_10
      have h := w.sqrtBound_2 P (errInProof_14 P hP).1 (fun _ => measurableCondition measurableSetInProof_34 ⟨1, extInProof⟩) (ϱ := 1)
        (fun _ μ _ => by simp [digitsInProof, extInProof μ]) squarefreeInProof_10
      refine h.trans ?_
      simp only [NNReal.coe_one, one_mul, Fintype.card_unit, Nat.cast_one]
      exact Real.sqrt_le_sqrt (hLogLeS P hP)
    have hν : 1 ≤ √L := Real.one_le_sqrt.mpr hL1Impl
    have hPowBound_82 : √L ≤ S ^ 2 := by
      have h1 : √L ≤ L := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
      nlinarith
    have he : 200 / S ≤ 3 / 2 := by
      rw [div_le_iff₀ hS0]; linarith
    exact hV.inlConditionLeDist hreg ht he hν hPowBound_82 sqrtLog_7
  choose y stepSub hyR rEqZero hfe hfd using hlab
  obtain ⟨hMapInjectiveDistinct, hR'⟩ := ToNNRealInvRingEquivCongrTheory.sqrtLePow (S := S) hL2 hS1 hLogBound_40
  set R' : ℝ := 20 * √L * √(1 + Real.log (√L * S)) + 2 with resCoeff
  have uniformPoints_2 : ∀ v, IsRat w.d (l.toNNReal • y v) (l * R') (l * (l * L ^ c₀)) := by
    intro v
    have h := IsRat.isRatInProof (hyR v) l.toNNReal
    rwa [Real.coe_toNNReal _ hAlgebraMapNeZero.le] at h
  obtain ⟨hdetImpl, hap, hH, hp, hoff, hFinrankIdentity⟩ := PrimesRightInvTheory.matrixLeLog
  have hZeroLocusDistinct : S ≤ G := (le_self_pow₀ hS1 (by norm_num : (50 : ℕ) ≠ 0)).trans hSLeSubmoduleCompletion
  have hScEqLeTrans : 100 ≤ G := by linarith
  have hδ : 1 / G ≤ S⁻¹ ^ 9 := by
    rw [inv_pow, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) ((pow_le_pow_right₀ hS1 (by norm_num)).trans hSLeSubmoduleCompletion)
  have hδ1 : S⁻¹ ^ 9 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hS0.le) (inv_le_one_of_one_le₀ hS1)
  have hLogLePow_17 : Real.log ((6 : ℕ) : ℝ) ≤ G := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((6 : ℕ) : ℝ) by norm_num)
    norm_num at this ⊢; linarith
  have hltInProof : l ^ 4 = (l * l) * (l * l) := by ring
  have hll : 10000 ≤ l * l := by nlinarith
  have hρ : ((3 : ℕ) : ℝ) * (l * R' + 3) ≤ G := by
    have h1 : l * R' ≤ l * (41 * l) := mul_le_mul_of_nonneg_left (by linarith) hAlgebraMapNeZero.le
    push_cast
    nlinarith
  have hLogEqBy_20 : L ^ c₀ ≤ l := (pow_le_pow_right₀ hL1Impl (by omega : c₀ ≤ c₀ + 40)).trans (hLc.trans hLogBound_44)
  have hB : ∑ _v : Fin 3, l * (l * L ^ c₀) ≤ G := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    have h1 : l * (l * L ^ c₀) ≤ l * (l * l) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLogEqBy_20 hAlgebraMapNeZero.le) hAlgebraMapNeZero.le
    have h3 : 0 ≤ l * (l * l) := by positivity
    have h2 : 3 * (l * (l * l)) ≤ l ^ 4 :=
      calc 3 * (l * (l * l)) ≤ l * (l * (l * l)) := mul_le_mul_of_nonneg_right (by linarith) h3
        _ = l ^ 4 := by ring
    linarith
  have hG1Impl : 1 ≤ G := by linarith
  have hΛ : G ^ 20 ≤ ω.Λ := (pow_le_pow_right₀ hG1Impl (by norm_num)).trans hPowEqPowLePowRight
  obtain ⟨w₀, hw₀, hM⟩ := resLeSum w.bGt ω hScEqLeTrans hδ hδ1 (fun v => PrimesRightInvTheory.matrixInProof_196 (toNNRealSubmodule v))
    hdetImpl hap hH hp hoff (by norm_num) hLogLePow_17 hFinrankIdentity uniformPoints_2 hρ hB hΛ
  have hyw : IsRat w.d (l⁻¹.toNNReal • w₀)
      ((l⁻¹.toNNReal : ℝ) * (((3 : ℕ) : ℝ) * (l * R' + 3) + 2 * ((3 : ℕ) : ℝ))) (l * L ^ (c₀ + 40)) := by
    have h := IsRat.isRatInProof hw₀ l⁻¹.toNNReal
    exact ⟨h.fin, h.mean, h.range, h.ht.trans (ToNNRealInvRingEquivCongrTheory.topBound_4 hL2 hl2Impl hLogLeL_2 hMapInjectiveDistinct hR')⟩
  have nonnegativeInProof_9 := ToNNRealInvRingEquivCongrTheory.toNNRealLePow_4 (l := l) hSBound_3 hLipschitzOnWithIdentity (by linarith) hR'
  have hToNNReal_7 : ∀ τ, rankLeMinpoly S ≤ τ → ∀ P ∈ ω.S,
      SubmoduleCondition_2 τ (Sum.elim (fun (_ : Unit) => E₆ P) (fun (_ : Unit) ω => E₆ P ω - 4 * E' P ω))
        (Sum.elim (fun (_ : Unit) => lieLeNorm (mvPolynomialPolynomial_2 X fun ω => 6 * lieLeNorm Y ω))
          (fun (_ : Unit) => lieLeNorm (mvPolynomialPolynomial_2 X fun ω => 2 * lieLeNorm Y ω))) := by
    intro τ hτ P hP
    have h := (PrimesRightInvTheory.submoduleConditionGtMul hXY (errInProof_14 P hP).1 (hE P hP).1 (hE P hP).2.1 ((hE P hP).2.2.trans hτ)).1
    simp only [Nat.cast_ofNat] at h
    exact h
  have hst : MeasurableConditionCardCondition ω S 1 fun P =>
      Sum.elim (fun (_ : Unit) => digitsInProof (f P)) (fun (_ : Unit) => digitsInProof (g P)) := by
    refine ⟨fun P hP => ⟨fun α => ?_, fun α m μ => ?_⟩, by simp; linarith, fun P hP => by
      simpa using hLogIdentity_30 P hP⟩
    · rcases α with ⟨⟩ | ⟨⟩
      · exact measurableCondition (hfg P hP).1 ⟨3, fun μ => by exact_mod_cast (hfg P hP).2.2.1 μ⟩
      · exact measurableCondition (hfg P hP).2.1 ⟨3, fun μ => by exact_mod_cast (hfg P hP).2.2.2.1 μ⟩
    · rcases α with ⟨⟩ | ⟨⟩ <;> simp only [Sum.elim_inl, Sum.elim_inr, digitsInProof] <;> split_ifs
      · linarith [(hfg P hP).2.2.1 μ]
      · simp; linarith
      · linarith [(hfg P hP).2.2.2.1 μ]
      · simp; linarith
  have ht : lamInProof ω S 1 (fun P =>
      Sum.elim (fun (_ : Unit) => digitsInProof (f P)) (fun (_ : Unit) => digitsInProof (g P)))
      (Sum.elim (fun (_ : Unit) => lieLeNorm (mvPolynomialPolynomial_2 X fun ω => 6 * lieLeNorm Y ω))
        (fun (_ : Unit) => lieLeNorm (mvPolynomialPolynomial_2 X fun ω => 2 * lieLeNorm Y ω))) :=
    PrimesRightInvTheory.lamInProof_22 hst (fun α => by
      rcases α with ⟨⟩ | ⟨⟩
      · exact PrimesRightInvTheory.locGtMul hXY.1 6
      · exact PrimesRightInvTheory.locGtMul hXY.1 2) fun P hP => ⟨_, hToNNReal_7 _ le_rfl P hP⟩
  have hLe_55 : rankLeMinpoly S ≤ 4 * rankLeMinpoly S := by
    have : 0 ≤ rankLeMinpoly S := by unfold rankLeMinpoly; positivity
    linarith
  have hgeImpl : ∑ P ∈ ω.S, ω.w P * ∑ v, stepSub v P ≤ 649 / S := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ v : Fin 3, ∑ P ∈ ω.S, ω.w P * stepSub v P ≤ ∑ _v : Fin 3, (200 / S + 1 / S) :=
          Finset.sum_le_sum fun v _ => hfe v
      _ = 603 / S := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ ≤ 649 / S := by rw [div_le_div_iff_of_pos_right hS0]; norm_num
  have he : 649 / S ≤ S + 1 := by
    have : 649 / S ≤ 1 := (div_le_one hS0).mpr (by linarith)
    linarith
  have finsuppSingle_53 : (6 + S⁻¹ ^ 9) / l ≤ S⁻¹ ^ 2 := by
    have hu : S⁻¹ ^ 2 * S ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hS0.ne', one_pow]
    have h7 : 7 * S ^ 2 ≤ l := by
      have h1 : S ^ 60 = S ^ 2 * S ^ 58 := by ring
      have h2 : 7 ≤ S ^ 58 := by
        have : S ≤ S ^ 58 := le_self_pow₀ hS1 (by norm_num)
        linarith
      have h3 : 0 ≤ S ^ 2 := by positivity
      calc 7 * S ^ 2 = S ^ 2 * 7 := by ring
        _ ≤ S ^ 2 * S ^ 58 := mul_le_mul_of_nonneg_left h2 h3
        _ = S ^ 60 := by ring
        _ ≤ l := toBlocksInProof_2
    have hu0 : 0 ≤ S⁻¹ ^ 2 := by positivity
    rw [div_le_iff₀ hAlgebraMapNeZero]
    have h8Impl : S⁻¹ ^ 2 * (7 * S ^ 2) ≤ S⁻¹ ^ 2 * l := mul_le_mul_of_nonneg_left h7 hu0
    have h9Impl : S⁻¹ ^ 2 * (7 * S ^ 2) = 7 := by
      rw [show S⁻¹ ^ 2 * (7 * S ^ 2) = 7 * (S⁻¹ ^ 2 * S ^ 2) by ring, hu, mul_one]
    linarith
  have aevalInProof_80 : ω.EvalGtNcardCondition (S⁻¹ ^ 9) fun P => dist (w.A.reduceFiltration P (l⁻¹.toNNReal • w₀))
      (w.lNeCard P 1 (Sum.elim (fun (_ : Unit) => digitsInProof (f P)) (fun (_ : Unit) => digitsInProof (g P)))
        (Sum.elim (fun (_ : Unit) => E₆ P) (fun (_ : Unit) ω => E₆ P ω - 4 * E' P ω))) ≤
        ∑ v, stepSub v P + S⁻¹ ^ 2 := by
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hM le_rfl fun P hP hQ => ?_
    have h := ToNNRealInvRingEquivCongrTheory.distLeSum_2 w (errInProof_14 P hP).1 hl2Impl measurableSetInProof_34 extInProof (hfg P hP).1 (hfg P hP).2.1 (hfg P hP).2.2.1
      (hfg P hP).2.2.2.1 (hfg P hP).2.2.2.2 (hE P hP).1 (y := y) (d := fun v => stepSub v P)
      (fun v => hfd v P hP _ (PrimesRightInvTheory.submoduleConditionGtZMod hXY (hE P hP).1 (hE P hP).2.2 (toNNRealSubmodule v) (hn3 v))) hQ
    linarith
  have hfin := w.oneDivLeOneDivOfLeSqrtLog hreg ht hyw nonnegativeInProof_9
    (fun P => Sum.elim (fun (_ : Unit) => E₆ P) (fun (_ : Unit) ω => E₆ P ω - 4 * E' P ω))
    (fun P hP => hToNNReal_7 _ hLe_55 P hP) (g := fun P => ∑ v, stepSub v P)
    (fun P => Finset.sum_nonneg fun v _ => rEqZero v P) he hgeImpl aevalInProof_80
  rwa [show (649 : ℝ) / S + 1 / S = 650 / S by ring] at hfin

end ZeroFreeHalfPlane

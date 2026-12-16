module
public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.EntropyEstimates.ScaleWindowEstimates.ExistsNeZeroSubmodule
public import P.EntropyEstimates.ScaleWindowEstimates.DistGtCone
public import P.EntropyEstimates.ShiftedEntropyInequality.ExistsNeZeroLog2
public import P.EntropyEstimates.ShiftedEntropyInequality.PadicAlgClMono
public import P.GaloisPrimeEstimates.ScaleParameters.DistHS
public import P.ResidueBoxProfiles.RationalPointProperty.DistEqCone

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones

theorem leTransSumLeSum_3 {m : ℕ} {K K' : ℝ} {Q : Fin (m + 1) → ℕ} (h : UnivFilterCondition_2 K Q) (hK : K' ≤ K) :
    UnivFilterCondition_2 K' Q := by
  intro i
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (h i)
  exact mul_le_mul_of_nonneg_left hK (by positivity)

theorem leTransPowLePowRightLe_3 {sc : UltrafilterTendstoAtTopRepData} {x ϖ : ℝ} (hx : x ≤ sc.T ^ (1 / 2 : ℝ)) (hϖ : sc.T ≤ ϖ) :
    x / ϖ ≤ ResidueFamilyEstimates.oneInProof sc 3 := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hT0Impl : 0 < sc.T := by linarith
  have h1 : x / ϖ ≤ sc.T ^ (1 / 2 : ℝ) / sc.T := by
    rcases le_or_gt x 0 with h0 | h0
    · have : x / ϖ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h0 (by linarith)
      exact this.trans (by positivity)
    · calc x / ϖ ≤ x / sc.T := div_le_div_of_nonneg_left h0.le hT0Impl hϖ
        _ ≤ sc.T ^ (1 / 2 : ℝ) / sc.T := by gcongr
  have h2 : sc.T ^ (1 / 2 : ℝ) / sc.T = sc.T ^ ((1 / 2 : ℝ) - 1) := by
    rw [Real.rpow_sub_one hT0Impl.ne']
  rw [h2] at h1
  refine h1.trans ?_
  unfold ResidueFamilyEstimates.oneInProof
  exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

theorem mulBoundInProof_270 {sc : UltrafilterTendstoAtTopRepData} (hT : (10 : ℝ) ^ 41 ≤ sc.T) : 10 * ResidueFamilyEstimates.oneInProof sc 3 ≤ ResidueFamilyEstimates.oneInProof sc 4 := by
  have hT0Impl : 0 < sc.T := by linarith [sc.tEqLeSelfPowLe]
  have h10Impl : (10 : ℝ) ≤ sc.T ^ (2 / 81 : ℝ) := by
    have e1 : ((10 : ℝ) ^ (41 : ℕ)) ^ (2 / 81 : ℝ) = (10 : ℝ) ^ ((41 : ℝ) * (2 / 81)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have e2 : (10 : ℝ) ≤ (10 : ℝ) ^ ((41 : ℝ) * (2 / 81)) := by
      calc (10 : ℝ) = (10 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 10).symm
        _ ≤ (10 : ℝ) ^ ((41 : ℝ) * (2 / 81)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    calc (10 : ℝ) ≤ ((10 : ℝ) ^ (41 : ℕ)) ^ (2 / 81 : ℝ) := e1 ▸ e2
      _ ≤ sc.T ^ (2 / 81 : ℝ) := Real.rpow_le_rpow (by positivity) hT (by norm_num)
  unfold ResidueFamilyEstimates.oneInProof
  have hsplit : sc.T ^ (-((1 / 3 : ℝ) ^ 4)) = sc.T ^ (-((1 / 3 : ℝ) ^ 3)) * sc.T ^ (2 / 81 : ℝ) := by
    rw [← Real.rpow_add hT0Impl]
    norm_num
  rw [hsplit, mul_comm]
  exact mul_le_mul_of_nonneg_left h10Impl (by positivity)

theorem iciInclusion (hH : NeZeroMeasurableConditionCondition) : ∃ C c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ (Θ : ℝ), 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (κ m : ℕ), 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (ϖ : ℝ≥0) (R : ℕ), sc.T ≤ ϖ → (ϖ : ℝ) ≤ g.β * sc.T → (ϖ : ℝ) * sc.G ^ 2 ≤ R →
      (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], UnivFilterCondition_2 ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ (𝒥 : Set ℝ), MeasurableSet 𝒥 → 𝒥 ⊆ Set.Ici (10 * (ϖ : ℝ)) →
    ∀ J : ∀ i, w.AtTopMeasureCondition sc (Q i) (ZeroFreeHalfPlane.Cone.coneInProof_2 sc.n (𝒥.indicator fun _ => (1 : ℝ≥0))),
      FamilyOperations.CondSuccCondition (famInProof_3 ϖ R fun v => famInProof_7 (κ := κ) J v)
        (FamImpl.smul ((5 * m : ℕ) : ℝ≥0) (FamImpl.productSubmodules fun α : matrixInProof_2 κ m => (J α.2).toNeZeroSubmoduleZModDigitsData.toFamImpl))
        (ResidueFamilyEstimates.oneInProof sc 4) := by
  obtain ⟨-, c₁, hsh⟩ := existsNeZeroLog_5
  obtain ⟨c₂, htu⟩ := MeasureTheoryBigOperatorsTheory_2.existsNeZeroSubmodule_5
  obtain ⟨c₃, hra⟩ := MeasureTheoryBigOperatorsTheory_2.existsNeZeroLog_3
  refine ⟨0, max (max c₁ c₂) (max c₃ 40), ?_⟩
  intro w sc g hMaxEqBy_2 Θ hΘ hPowBound_3 κ m hm hMBound_6 hLe_51 ϖ R hLe_57 hScEqBy_2 realInProof_107 realInProof_110 Q _ hQ hLogEqMulLeMulOfNonnegLeft 𝒥 measurableSetInProof_35 hIciInclusion J
  unfold FamilyOperations.CondSuccCondition
  intro X hX
  have hc₁ : c₁ ≤ max (max c₁ c₂) (max c₃ 40) := le_trans (le_max_left _ _) (le_max_left _ _)
  have hc₂ : c₂ ≤ max (max c₁ c₂) (max c₃ 40) := le_trans (le_max_right _ _) (le_max_left _ _)
  have hc₃ : c₃ ≤ max (max c₁ c₂) (max c₃ 40) := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCBound_7 : 40 ≤ max (max c₁ c₂) (max c₃ 40) := le_trans (le_max_right _ _) (le_max_right _ _)
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hPowIdentity_163 : ∀ c', c' ≤ max (max c₁ c₂) (max c₃ 40) → Θ ^ c' ≤ sc.T :=
    fun c' h => (pow_le_pow_right₀ hOneStrictBound_2 h).trans hPowBound_3
  have logInProof_149 : sc.T ^ (max (max c₁ c₂) (max c₃ 40)) ≤ g.β := hMaxEqBy_2.logBound.2.2.2.1
  have hLeTransIdentity_39 : (100 : ℝ) ≤ g.β := le_trans hTBound_2 (le_trans (le_self_pow₀ coefficientNormInProof (by omega)) logInProof_149)
  have hBaseIdentity_4 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have dirInProof_10 : ∀ c', c' ≤ max (max c₁ c₂) (max c₃ 40) → UnivFilterCondition_2 ((g.β * sc.T) ^ c') Q :=
    fun c' h => leTransSumLeSum_3 hQ (pow_le_pow_right₀ hBaseIdentity_4 h)
  have hEnvIdentity := hMaxEqBy_2.subfieldIdentity_2
  have hlo : (g.β * sc.T) ^ (max (max c₁ c₂) (max c₃ 40)) ≤ sc.lo := hMaxEqBy_2.logBound.2.2.2.2.1
  have hOneStrictBound_5 : (1 : ℝ≥0) ≤ ϖ := by
    have : (1 : ℝ) ≤ ϖ := by linarith
    exact_mod_cast this
  have hS := hsh w sc g (padicAlgCl.mono hMaxEqBy_2 hc₁) Θ hΘ (hPowIdentity_163 c₁ hc₁) κ m hm hMBound_6 hLe_51 ϖ R hLe_57 hScEqBy_2 realInProof_107 realInProof_110 Q
    (dirInProof_10 c₁ hc₁) hLogEqMulLeMulOfNonnegLeft _ J X hX
  have hU := htu w sc g (padicAlgCl.mono hMaxEqBy_2 hc₂) Θ hΘ (hPowIdentity_163 c₂ hc₂) κ m hMBound_6 hLe_51 Q _ J X hX
  obtain ⟨hA, hA'⟩ := hra w sc g (padicAlgCl.mono hMaxEqBy_2 hc₃) Θ hΘ (hPowIdentity_163 c₃ hc₃) κ m hm hMBound_6 hLe_51 ϖ R hLe_57 hScEqBy_2
    realInProof_107 realInProof_110 Q (dirInProof_10 c₃ hc₃) hLogEqMulLeMulOfNonnegLeft _ J X hX
  have hprime : ∀ P ∈ sc.ω.S, (m : ℝ) < ((P : ℕ) : ℝ) ∧
      (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧ ((P : ℕ) : ℝ) ≤ sc.Y := by
    intro P hP
    obtain ⟨hScInProof, hPY⟩ := sc.existsComputableEffectiveCase P hP
    have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
    refine ⟨?_, ?_, hPY⟩
    · have h1 : (m : ℝ) ≤ sc.T := hMBound_6.trans ((le_self_pow₀ hOneStrictBound_2 (by omega)).trans hPowBound_3)
      have h2 : sc.T < g.β * sc.T := by nlinarith
      have h3 : g.β * sc.T ≤ (g.β * sc.T) ^ (max (max c₁ c₂) (max c₃ 40)) := le_self_pow₀ hBaseIdentity_4 (by omega)
      have h4 : sc.lo ≤ ((P : ℕ) : ℝ) := by exact_mod_cast hScInProof
      linarith
    · calc (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.n * Real.log sc.Y := by
            gcongr
            all_goals exact_mod_cast hPY
        _ ≤ sc.T ^ (1 / 1000 : ℝ) := hEnvIdentity.2.1
  have hτ1 : sc.τ ≤ 1 := by
    have he : sc.e / sc.T ≤ 1 := by
      rw [div_le_one hT0Impl]
      linarith [sc.addLeLog, (div_le_one hT0Impl).mpr coefficientNormInProof, show 1 / sc.T ≤ 1 from (div_le_one hT0Impl).mpr coefficientNormInProof]
    exact sc.hPowBound_2.trans (pow_le_one₀ (div_nonneg sc.valuePos.le hT0Impl.le) he)
  have submoduleZMod_7 : ∀ P ∈ sc.ω.S, ∃ E : matrixInProof_2 κ m → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n),
      SubmoduleCondition_2 sc.τ E (fun α o => ((X o α).val : ℤ)) := by
    intro P hP
    have hPY := (hprime P hP).2.2
    have hQP : ∀ α : matrixInProof_2 κ m, (((P : ℕ) : ℝ) ^ sc.n) ≤ sc.τ / 10 * Q α.2 := by
      intro α
      have hh := (J α.2).hat
      have : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) hPY _
      linarith
    have hQPos : ∀ α : matrixInProof_2 κ m, (0 : ℝ) < Q α.2 := fun α => by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    obtain ⟨E, squarefreeInProof_10, hOneLeMul_5⟩ := zModLePow_2 (q := fun α : matrixInProof_2 κ m => Q α.2)
      (X := fun α o => X o α) hX (m := (P : ℕ) ^ sc.n) (fun α => by
        have h1 := hQP α
        have h2 : ((P : ℕ) : ℝ) ^ sc.n ≤ Q α.2 := by nlinarith [hQPos α, sc.valuePos_2]
        exact_mod_cast h2)
    refine ⟨E, squarefreeInProof_10, fun α => (hOneLeMul_5 α).trans ?_⟩
    rw [div_le_iff₀ (hQPos α)]
    push_cast
    nlinarith [hQP α, hQPos α, sc.valuePos_2]
  have parInProof_21 : sc.ω.EvalGtNcardCondition (1 / 8 + 1 / 8) fun P =>
      dist (w.A.reduceFiltration P ((famInProof_3 ϖ R fun v => famInProof_7 (κ := κ) J v).Y X))
        (w.A.reduceFiltration P ((FamImpl.smul ((5 * m : ℕ) : ℝ≥0)
          (FamImpl.productSubmodules fun α : matrixInProof_2 κ m => (J α.2).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y X)) ≤ 3 * ResidueFamilyEstimates.oneInProof sc 3 := by
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω hS hU) le_rfl ?_
    rintro P hP ⟨hPs, hAsIdealIff⟩
    obtain ⟨hMStrictBound_2, naturalInProof_40, -⟩ := hprime P hP
    have h7 : 7 ≤ (P : ℕ) := sc.ω.naturalInProof P hP
    obtain ⟨E, hE⟩ := submoduleZMod_7 P hP
    have h1 := hPs h7 E hE
    have h2 := hAsIdealIff h7 E hE
    have hResIdentity_2 : m < (P : ℕ) := by exact_mod_cast hMStrictBound_2
    have hLogLeS : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast P.2.pos)
    have h3 := (MeasureTheoryBigOperatorsTheory_2.distGtCone w sc h7 hResIdentity_2 hOneStrictBound_5 measurableSetInProof_35 hIciInclusion E hE.1).trans
      (leTransPowLePowRightLe_3 ?_ hLe_57)
    · have h13 := (dist_triangle _ _ _).trans (add_le_add h1 h3)
      have := (dist_triangle_right _ _ _).trans (add_le_add h13 h2)
      linarith
    · rw [← Real.sqrt_eq_rpow]
      apply Real.sqrt_le_sqrt
      have hPowEqInvAnti : Θ ^ 10 ≤ sc.T := hPowIdentity_163 10 (by omega)
      have hSqrtBound_4 : Θ ^ 5 ≤ sc.T ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        calc Θ ^ 5 = Real.sqrt ((Θ ^ 5) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt sc.T := Real.sqrt_le_sqrt (by rw [← pow_mul]; exact hPowEqInvAnti)
      have hL : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) :=
        naturalInProof_40.trans (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num))
      have hL0Impl : 0 ≤ (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) := by positivity
      have hk : (κ : ℝ) * ((m : ℝ) + 1) * (m : ℝ) ^ 2 ≤ Θ * (2 * Θ) * Θ ^ 2 := by
        have h1 : (m : ℝ) + 1 ≤ 2 * Θ := by linarith
        have h2 : (m : ℝ) ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ (by positivity) hMBound_6 2
        gcongr
      have hMulEqMulLeMul : Θ * (2 * Θ) * Θ ^ 2 ≤ Θ ^ 5 := by
        have : 0 ≤ Θ ^ 4 := by positivity
        nlinarith
      have hTT : sc.T ^ (1 / 2 : ℝ) * sc.T ^ (1 / 2 : ℝ) = sc.T := by
        rw [← Real.rpow_add hT0Impl]
        norm_num
      calc (κ : ℝ) * (((m : ℝ) + 1) * (m : ℝ) ^ 2 * sc.n * Real.log ((P : ℕ) : ℝ))
          = ((κ : ℝ) * ((m : ℝ) + 1) * (m : ℝ) ^ 2) * ((sc.n : ℝ) * Real.log ((P : ℕ) : ℝ)) := by ring
        _ ≤ Θ ^ 5 * sc.T ^ (1 / 2 : ℝ) := by
            apply mul_le_mul (hk.trans hMulEqMulLeMul) hL hL0Impl (by positivity)
        _ ≤ sc.T ^ (1 / 2 : ℝ) * sc.T ^ (1 / 2 : ℝ) := by gcongr
        _ = sc.T := hTT
  have hG : (100 : ℝ) ≤ sc.G := hTBound_2.trans sc.maxBound
  have hG1Impl : (1 : ℝ) ≤ sc.G := by linarith
  have hValueNonneg_23 : 0 < sc.ω.Λ := sc.ω.hValuePos_5
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = sc.G ^ 10 + 2 := ⟨_, rfl⟩
  obtain ⟨N, hXIdentity_2⟩ : ∃ N : ℝ, N = sc.G ^ 10 + sc.G ^ 10 + 2000 * S * (2 * S / (1 / sc.T)) := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [hSdef]; positivity
  have inlInr : 0 < N := by rw [hXIdentity_2]; positivity
  have frameInProof_2 : S ≤ 3 * sc.G ^ 10 := by
    have : (1 : ℝ) ≤ sc.G ^ 10 := one_le_pow₀ hG1Impl
    linarith
  have hN' : N ≤ 36002 * sc.G ^ 21 := by
    have e : N = 2 * sc.G ^ 10 + 4000 * S ^ 2 * sc.T := by
      rw [hXIdentity_2]
      field_simp
      ring
    have hPowEqPowLePowRight_58 : sc.G ^ 10 ≤ sc.G ^ 21 := pow_le_pow_right₀ hG1Impl (by norm_num)
    have hS2 : S ^ 2 ≤ (3 * sc.G ^ 10) ^ 2 := pow_le_pow_left₀ hS0.le frameInProof_2 2
    have h1 : 4000 * S ^ 2 * sc.T ≤ 4000 * (3 * sc.G ^ 10) ^ 2 * sc.G := by
      gcongr
      exact sc.maxBound
    have h2 : 4000 * (3 * sc.G ^ 10) ^ 2 * sc.G = 36000 * sc.G ^ 21 := by ring
    rw [e]
    linarith
  have hbig : 32 * S * N * sc.T ^ 2 ≤ sc.ω.Λ := by
    have h1 : 32 * S * N * sc.T ^ 2 ≤ 32 * (3 * sc.G ^ 10) * (36002 * sc.G ^ 21) * sc.G ^ 2 := by
      gcongr
      exact sc.maxBound
    have h2 : 32 * (3 * sc.G ^ 10) * (36002 * sc.G ^ 21) * sc.G ^ 2 = 3456192 * sc.G ^ 33 := by ring
    have h3 : (3456192 : ℝ) * sc.G ^ 33 ≤ sc.G ^ 40 := by
      have h7 : (3456192 : ℝ) ≤ sc.G ^ 7 :=
        calc (3456192 : ℝ) ≤ 100 ^ 7 := by norm_num
          _ ≤ sc.G ^ 7 := pow_le_pow_left₀ (by norm_num) hG 7
      calc (3456192 : ℝ) * sc.G ^ 33 ≤ sc.G ^ 7 * sc.G ^ 33 := by gcongr
        _ = sc.G ^ 40 := by ring
    have h4 : sc.G ^ 40 ≤ sc.G ^ (max (max c₁ c₂) (max c₃ 40)) := pow_le_pow_right₀ hG1Impl hCBound_7
    have h5 := hMaxEqBy_2.hPowBound
    linarith
  have hK0 : 0 < 4 * N / sc.ω.Λ := by positivity
  have hSBound_5 : sc.G ^ 10 + 2 * (1 / sc.T) ≤ S := by
    have : 1 / sc.T ≤ 1 := (div_le_one hT0Impl).mpr coefficientNormInProof
    rw [hSdef]
    linarith
  have hε : 1 / 8 + 1 / 8 + (sc.G ^ 10 + sc.G ^ 10 + 2000 * S * (2 * S / (1 / sc.T))) /
      (4 * N / sc.ω.Λ * sc.ω.Λ) < 1 := by
    rw [← hXIdentity_2]
    have e : N / (4 * N / sc.ω.Λ * sc.ω.Λ) = 1 / 4 := by
      field_simp
    rw [e]
    norm_num
  have hfin := ZeroFreeHalfPlane.PairMemDomUpperData.distLeSqrt w hA hA' (δ := 1 / sc.T) (S := S) (K := 4 * N / sc.ω.Λ)
    (by positivity) hSBound_5 hSBound_5 hK0 sc.ω parInProof_21 hε
  have hsq : Real.sqrt (8 * S * (4 * N / sc.ω.Λ)) ≤ 1 / sc.T := by
    have h1 : 8 * S * (4 * N / sc.ω.Λ) ≤ (1 / sc.T) ^ 2 := by
      calc 8 * S * (4 * N / sc.ω.Λ) = 32 * S * N / sc.ω.Λ := by ring
        _ ≤ 32 * S * N / (32 * S * N * sc.T ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hbig
        _ = (1 / sc.T) ^ 2 := by
            field_simp
    calc Real.sqrt (8 * S * (4 * N / sc.ω.Λ)) ≤ Real.sqrt ((1 / sc.T) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 1 / sc.T := Real.sqrt_sq (by positivity)
  have idealInProof_67 : (10 : ℝ) ^ 41 ≤ sc.T := (pow_le_pow_right₀ (by norm_num) (by norm_num)).trans hEnvIdentity.1
  have hByIdentity_743 : (409 : ℝ) / sc.T ≤ ResidueFamilyEstimates.oneInProof sc 3 := by
    refine leTransPowLePowRightLe_3 ?_ le_rfl
    rw [← Real.sqrt_eq_rpow]
    calc (409 : ℝ) = Real.sqrt (409 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt sc.T := Real.sqrt_le_sqrt (by
          have : (409 : ℝ) ^ 2 ≤ 10 ^ 41 := by norm_num
          linarith)
  have h10Impl := mulBoundInProof_270 idealInProof_67
  have hUnfoldIdentity_2 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 3 := by unfold ResidueFamilyEstimates.oneInProof; positivity
  have hAddIdentity_231 : 2 * (100 / sc.T + 100 / sc.T + 4 * (1 / sc.T)) + 1 / sc.T = 409 / sc.T := by
    field_simp
    ring
  linarith

end ArtinLSeries.Filter

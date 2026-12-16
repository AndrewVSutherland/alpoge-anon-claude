module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.EntropyEstimates.ScaleWindowEstimates.NeZeroLeLog5

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.RpowLeRpowRLeTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

private def leSelfPow_5 (sc : UltrafilterTendstoAtTopRepData) (hIndepGt : sc.T ^ 3 ≤ sc.G) (he : sc.e ≤ (sc.T ^ 5)⁻¹) : UltrafilterTendstoAtTopRepData where
  ω := sc.ω
  n := sc.n
  T := sc.T ^ 3
  e := sc.e * sc.T ^ 2
  τ := sc.τ
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  existsComputableEffectiveCase := sc.existsComputableEffectiveCase
  nBound := sc.nBound
  hLogLeT := by
    have h1 : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
    have h3 : sc.T ≤ sc.T ^ 3 := le_self_pow₀ h1 (by norm_num)
    linarith [sc.hLogLeT]
  tEqLeSelfPowLe := by
    have h1 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
    exact h1.trans (le_self_pow₀ (by linarith) (by norm_num))
  maxBound := hIndepGt
  valuePos := mul_pos sc.valuePos (by have := sc.tEqLeSelfPowLe; positivity)
  addLeLog := by
    have hT0Impl : 0 < sc.T := by linarith [sc.tEqLeSelfPowLe]
    rw [show sc.T ^ 5 = sc.T ^ 3 * sc.T ^ 2 by ring, mul_inv] at he
    have h2 : 0 < sc.T ^ 2 := by positivity
    calc sc.e * sc.T ^ 2 ≤ (sc.T ^ 3)⁻¹ * (sc.T ^ 2)⁻¹ * sc.T ^ 2 := mul_le_mul_of_nonneg_right he h2.le
      _ = 1 / sc.T ^ 3 := by field_simp
  valuePos_2 := sc.valuePos_2
  hPowBound_2 := by
    have hT0Impl : 0 < sc.T := by linarith [sc.tEqLeSelfPowLe]
    have e1 : sc.e * sc.T ^ 2 / sc.T ^ 3 = sc.e / sc.T := by field_simp
    rw [e1]
    exact sc.hPowBound_2
  hPowBound := by
    have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
    have hG0Impl : 0 ≤ sc.G := by linarith [sc.maxBound, sc.tEqLeSelfPowLe]
    have h2 : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ coefficientNormInProof
    have hd : sc.G / (sc.e * sc.T ^ 2) ≤ sc.G / sc.e := by
      apply div_le_div_of_nonneg_left hG0Impl sc.valuePos
      nlinarith [sc.valuePos]
    exact le_trans (pow_le_pow_left₀ (div_nonneg hG0Impl (mul_pos sc.valuePos (by positivity)).le) hd 20) sc.hPowBound

private theorem unfoldEqInProof_19 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc sc' : UltrafilterTendstoAtTopRepData} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.AtTopMeasureCondition sc q a) (J' : w.AtTopMeasureCondition sc' q a) (h : J'.Y = J.Y) :
    J'.toNeZeroSubmoduleZModDigitsData.toFamImpl = J.toNeZeroSubmoduleZModDigitsData.toFamImpl := by
  unfold ZeroFreeHalfPlane.PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.toFamImpl
  congr 1

private theorem scIdentity_9 (sc sc' : UltrafilterTendstoAtTopRepData) (h : sc'.T = sc.T ^ 3) : ResidueFamilyEstimates.oneInProof sc' 5 = ResidueFamilyEstimates.oneInProof sc 4 := by
  have hT0Impl : 0 ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  unfold ResidueFamilyEstimates.oneInProof
  rw [h, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl]
  norm_num

theorem neZeroLeLog_14 (hH : NeZeroMeasurableConditionCondition) : ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl hMap : ℕ),
      PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap →
    ∀ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), Function.Injective (matrixInProof_47 𝓔 N) →
    ∀ qInProof : ℝ, (∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) → Real.log qInProof ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, qInProof * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : matrixInProof_2 κ m, w.AtTopMeasureCondition sc (Q α.2) (icoIndicator_2 g i₀ kl hMap α),
    ∀ (B : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q) (X : MixedSampleSpace → CoeffEvalCondition 𝓔 N), IsUniformLocal (pairVariables B X) →
      dist ((FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y (fun o => zMod_19 1 (B o) (X o)) ⊞₂
          entropyFiltration w.A.toGaussianGeometry B)
        ((arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y X ⊞₂ entropyFiltration w.A.toGaussianGeometry B) ≤ ResidueFamilyEstimates.oneInProof sc 4 := by
  obtain ⟨C₁, c₁, hS⟩ := neZeroLeLog_3 hH
  refine ⟨C₁, 3 * c₁ + 62, ?_⟩
  intro C c hC hc w sc g hE ε Θ r κ m N _ ϖ i₀ kl hMap hLogLeZ 𝓔 hinj qInProof matrixInProof_955 hLogLePow_15 Q _ hQ hLogLePow_11 J B X hBX
  obtain ⟨⟨he, hArithmeticActionMemSubmodule⟩, hK, expInProof_150, hPowBound_72, hLoBound_3, hLatticeEqBy_2, hlo, consValFinOne, hY⟩ := hE.logBound
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hAddBound_15 : (1 : ℝ) ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hPowBound_72
  have hBaseIdentity_4 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hMaxIdentity : ∀ k, k ≤ c → sc.T ^ k ≤ sc.T ^ c := fun k hk => pow_le_pow_right₀ coefficientNormInProof hk
  have hELeK : ∀ k, k ≤ c → sc.e ≤ (sc.T ^ k)⁻¹ := fun k hk =>
    he.trans (inv_anti₀ (by positivity) (hMaxIdentity k hk))
  have toIntegerInProof : ∀ x : ℝ, 1 ≤ x → ∀ k, 3 * k ≤ c → (x ^ 3) ^ k ≤ x ^ c := by
    intro x hx k hk
    rw [← pow_mul]
    exact pow_le_pow_right₀ hx (by omega)
  have hPowEqBy_789 : (g.β * sc.T ^ 3) ^ c₁ ≤ (g.β * sc.T) ^ c := by
    have h1 : g.β * sc.T ^ 3 ≤ (g.β * sc.T) ^ 3 := by
      rw [mul_pow]
      have : g.β ≤ g.β ^ 3 := le_self_pow₀ hAddBound_15 (by norm_num)
      exact mul_le_mul_of_nonneg_right this (by positivity)
    exact (pow_le_pow_left₀ (by positivity) h1 c₁).trans (toIntegerInProof _ hBaseIdentity_4 c₁ (by omega))
  have hIndepGt : sc.T ^ 3 ≤ sc.G := by
    have h1 : sc.T ^ 3 ≤ (g.β * sc.T) ^ 3 :=
      pow_le_pow_left₀ hT0Impl.le (by nlinarith) 3
    exact h1.trans ((pow_le_pow_right₀ hBaseIdentity_4 (by omega : 3 ≤ c)).trans hE.factorialBound)
  have hExpIdentity_6 : sc.e ≤ (sc.T ^ 5)⁻¹ := hELeK 5 (by omega)
  set sc' := leSelfPow_5 sc hIndepGt hExpIdentity_6 with hScIdentity_6
  have hT' : sc'.T = sc.T ^ 3 := rfl
  have heImpl : sc'.e = sc.e * sc.T ^ 2 := rfl
  have hEBound : ∀ k, 3 * k + 2 ≤ c → sc.e * sc.T ^ 2 ≤ ((sc.T ^ 3) ^ k)⁻¹ := by
    intro k hk
    have h1 := hELeK (3 * k + 2) (by omega)
    have h2 : (0 : ℝ) < sc.T ^ 2 := by positivity
    calc sc.e * sc.T ^ 2 ≤ (sc.T ^ (3 * k + 2))⁻¹ * sc.T ^ 2 := mul_le_mul_of_nonneg_right h1 h2.le
      _ = ((sc.T ^ 3) ^ k)⁻¹ := by
        rw [pow_add, ← pow_mul, mul_inv]
        field_simp
  have hScEqBy_9 : padicAlgCl c₁ sc' g := by
    refine ⟨⟨⟨?_, hArithmeticActionMemSubmodule⟩, ?_, ?_, ?_, ?_, ?_, hlo, ?_, hY⟩, ?_, ?_, ?_⟩
    · exact hEBound c₁ (by omega)
    · show (g.K : ℝ) ≤ sc.T ^ 3
      exact hK.trans (le_self_pow₀ coefficientNormInProof (by norm_num))
    · show Real.exp (g.K * g.η) ≤ sc.T ^ 3
      exact expInProof_150.trans (le_self_pow₀ coefficientNormInProof (by norm_num))
    · show (sc.T ^ 3) ^ c₁ ≤ g.β
      exact (toIntegerInProof _ coefficientNormInProof c₁ (by omega)).trans hPowBound_72
    · exact hPowEqBy_789.trans hLoBound_3
    · exact hPowEqBy_789.trans hLatticeEqBy_2
    · show sc.ω.ValFrameCondition ⌊sc.lo⌋₊ ((sc.T ^ 3) ^ c₁)⁻¹
      intro P hP
      obtain ⟨h1, h2⟩ := consValFinOne P hP
      refine ⟨h1, h2.trans ?_⟩
      have hl : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
      have hi : (sc.T ^ c)⁻¹ ≤ ((sc.T ^ 3) ^ c₁)⁻¹ :=
        inv_anti₀ (by positivity) (toIntegerInProof _ coefficientNormInProof c₁ (by omega))
      nlinarith
    · exact hPowEqBy_789.trans hE.factorialBound
    · show sc.G ^ c₁ ≤ sc.ω.Λ
      have hG1Impl : (1 : ℝ) ≤ sc.G := by linarith [sc.maxBound]
      exact (pow_le_pow_right₀ hG1Impl (by omega : c₁ ≤ c)).trans hE.hPowBound
    · obtain ⟨h1, h2, h3⟩ := hE.subfieldIdentity_2
      refine ⟨?_, ?_, ?_⟩
      · show (10 : ℝ) ^ 5000 ≤ sc.T ^ 3
        exact h1.trans (le_self_pow₀ coefficientNormInProof (by norm_num))
      · show (sc.n : ℝ) * Real.log sc.Y ≤ (sc.T ^ 3) ^ (1 / 1000 : ℝ)
        exact h2.trans (Real.rpow_le_rpow hT0Impl.le (le_self_pow₀ coefficientNormInProof (by norm_num)) (by norm_num))
      · show sc.e * sc.T ^ 2 ≤ (sc.T ^ 3) ^ (-20 : ℝ)
        rw [Real.rpow_neg (by positivity), show ((20 : ℝ)) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact hEBound 20 (by omega)
  have hEvalDistinct_2 : PairFilterLogUpdateCommData C₁ c₁ sc' g ε Θ r κ m N ϖ i₀ kl hMap := by
    refine { hLogLeZ with sizeLePow_2 := ?_, hPowBound_7 := ?_, posCardLe := ?_ }
    · exact le_trans (by exact_mod_cast hC) hLogLeZ.sizeLePow_2
    · show Θ ^ c₁ ≤ sc.T ^ 3
      have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith [hLogLeZ.leTransLe]
      exact ((pow_le_pow_right₀ hOneStrictBound_2 (by omega : c₁ ≤ c)).trans hLogLeZ.hPowBound_7).trans (le_self_pow₀ coefficientNormInProof (by norm_num))
    · show ((C₁ : ℝ) / ε) ^ r * (sc.T ^ 3) ^ c₁ ≤ N
      have hε := hLogLeZ.ε_pos
      have h1 : ((C₁ : ℝ) / ε) ^ r ≤ ((C : ℝ) / ε) ^ r :=
        pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast hC) hε.le) r
      have h2 := toIntegerInProof _ coefficientNormInProof c₁ (by omega)
      exact le_trans (mul_le_mul h1 h2 (by positivity) (by positivity)) hLogLeZ.posCardLe
  have hQ' : ∀ i, qInProof * sc'.T ^ c₁ ≤ Q i := by
    intro i
    show qInProof * (sc.T ^ 3) ^ c₁ ≤ Q i
    rcases le_or_gt 0 qInProof with h0 | h0
    · exact (mul_le_mul_of_nonneg_left (toIntegerInProof _ coefficientNormInProof c₁ (by omega)) h0).trans (hQ i)
    · have : qInProof * (sc.T ^ 3) ^ c₁ < 0 := mul_neg_of_neg_of_pos h0 (by positivity)
      exact this.le.trans (Nat.cast_nonneg _)
  have hLogLePow_19 : ∀ i, Real.log (Q i) ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := by
    intro i
    show Real.log (Q i) ≤ (sc.T ^ 3) ^ (1 / 1000 : ℝ) / 2
    have h := Real.rpow_le_rpow hT0Impl.le (le_self_pow₀ coefficientNormInProof (by norm_num) : sc.T ≤ sc.T ^ 3)
      (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    linarith [hLogLePow_11 i]
  have hJImpl : ∀ α : matrixInProof_2 κ m, ∃ J' : w.AtTopMeasureCondition sc' (Q α.2) (icoIndicator_2 g i₀ kl hMap α), J'.Y = (J α).Y := by
    intro α
    refine ZeroFreeHalfPlane.PairMemDomUpperData.AtTopMeasureCondition.tendstoDistinct w (J α) rfl rfl rfl rfl ?_ ?_ le_rfl le_rfl (J α).hat
    · show sc.T ≤ sc.T ^ 3
      exact le_self_pow₀ coefficientNormInProof (by norm_num)
    · show sc.e ≤ sc.e * sc.T ^ 2
      exact le_mul_of_one_le_right sc.valuePos.le (one_le_pow₀ coefficientNormInProof)
  choose J' hJ' using hJImpl
  have hfam : (fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl) = (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) :=
    funext fun α => unfoldEqInProof_19 (J α) (J' α) (hJ' α)
  have key := hS w sc' g hScEqBy_9 ε Θ r κ m N ϖ i₀ kl hMap hEvalDistinct_2 𝓔 hinj qInProof matrixInProof_955 hLogLePow_15 Q hQ' hLogLePow_19 J' B X hBX
  rw [hfam, scIdentity_9 sc sc' hT'] at key
  rw [dist_comm]
  exact key

end ArtinLSeries.Filter.RpowLeRpowRLeTheory

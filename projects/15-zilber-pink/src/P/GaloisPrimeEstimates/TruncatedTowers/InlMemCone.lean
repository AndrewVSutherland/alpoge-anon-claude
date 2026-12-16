module
public import P.GaloisPrimeEstimates.TruncatedTowers.TowerConstantsLeMul
public import P.GaloisPrimeEstimates.ScaleParameters.TruncIdentity
public import P.GaloisPrimeEstimates.TruncatedTowers.MatrixLeToNNReal2
public import P.GaloisPrimeEstimates.TruncatedTowers.MulLeDist
public import P.BoxTileEstimates.PrimePowerDigitExpansions.AddEqLog
public import P.GaloisPrimeEstimates.TruncatedTowers.ExistsScTowerConstants2
public import P.GaloisPrimeEstimates.TruncatedTowers.MatrixBound
public import P.GaloisPrimeEstimates.TruncatedTowers.PowLeExp
public import P.GaloisPrimeEstimates.ParameterInequalities.ParWidthFactorialBoundTestDataMono
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod
public import P.GaloisPrimeEstimates.WitnessContexts.LogBound
public import P.BoxTileEstimates.PrimePowerDigitExpansions.SmallBound
public import P.BoxTileEstimates.PrimePowerDigitExpansions.AddMulEdivLeftRhs
public import P.BoxTileEstimates.PrimePowerDigitExpansions.LocIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem locPowIdentityLe {K : Type} [Field K] (W : GaussianGeometry K) {q : ℕ} [NeZero q] {X : MixedSampleSpace → ZMod q} (hX : IsUniformLocal X)
    {Γ : Type} (f : ZMod q → Γ) {T : ℝ} (hT : Real.log q ≤ T) : radius (entropyFiltration W fun ω => f (X ω)) ≤ √T := by
  have hL : Loc X := hX.1
  have hLogDerivIdealSheafIterateLePow : Loc fun ω => f (X ω) := by
    obtain ⟨I, hI⟩ := hL
    refine ⟨I, ?_⟩
    intro x y h
    exact congrArg f (hI h)
  have hfunImpl : IsDeterminedBy (fun ω => f (X ω)) X := fun ω ω' h => by simp only [h]
  have h1 := radius_sq_entropyFiltration_eq_entropy (W := W) hLogDerivIdealSheafIterateLePow
  have h2 := conePairing_eq_entropy_of_isDeterminedBy (W := W) hL hfunImpl
  have h3 := radius_sq_entropyFiltration_eq_entropy (W := W) hL
  have h4 : H X = Real.log q := by rw [hX.H, ZMod.card]
  have hcs := matrixLeMul (entropyFiltration W X) (entropyFiltration W fun ω => f (X ω))
  have hZModDistinct : radius (entropyFiltration W fun ω => f (X ω)) ≤ radius (entropyFiltration W X) := by
    rcases (valueNonneg (entropyFiltration W fun ω => f (X ω))).eq_or_lt with h | h
    · rw [← h]; exact valueNonneg _
    · nlinarith [le_abs_self (conePairing (entropyFiltration W X) (entropyFiltration W fun ω => f (X ω))), valueNonneg (entropyFiltration W X)]
  calc radius (entropyFiltration W fun ω => f (X ω)) ≤ radius (entropyFiltration W X) := hZModDistinct
    _ = √(H X) := by rw [← h3, Real.sqrt_sq (valueNonneg _)]
    _ ≤ √T := Real.sqrt_le_sqrt (by rw [h4]; exact hT)

theorem powStrictBound_12 {p a n' : ℕ} [NeZero p] (hn : n' ≤ a) (x : ZMod (p ^ a)) : x.val / p ^ n' < p ^ (a - n') :=
  Nat.div_lt_of_lt_mul (by rw [← pow_add, Nat.add_sub_cancel' hn]; exact ZMod.val_lt x)

theorem powEqZMod_3 {K : Type} [Field K] (W : GaussianGeometry K) {p a n' : ℕ} [NeZero p] (hn : n' ≤ a)
    (X : MixedSampleSpace → ZMod (p ^ a)) : entropyFiltration W (fun ω => (X ω).val / p ^ n') =
      entropyFiltration W (fun ω => (((X ω).val / p ^ n' : ℕ) : ZMod (p ^ (a - n')))) := by
  refine leAntisymmSetoidBoundEq (fun ω ω' h => ?_) (fun ω ω' h => by simp only [h])
  have h' := congrArg ZMod.val h
  simp only [ZMod.val_natCast_of_lt (powStrictBound_12 hn _)] at h'
  exact h'

theorem PairMemDomUpperData.AtTopMeasureCondition.truncEq (w : PairMemDomUpperData) {sc : UltrafilterTendstoAtTopRepData} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0} (h : a = b)
    (J : w.AtTopMeasureCondition sc q a) : (h ▸ J).Y = J.Y := by
  subst h; rfl

theorem inlMemCone (hH : NeZeroMeasurableConditionCondition) (hR : PrimesCardCondition) : ∃ c : ℕ, ∀ (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g →
    ∀ (q₀ : Nat.Primes), ((q₀ : ℕ) : ℝ) ≤ sc.T → ∀ (Lp : ℕ) (t : TowerConstantsImpl g Lp), t.n ≤ sc.n →
    Real.exp (Lp * g.η) ≤ ((q₀ : ℕ) : ℝ) * (1 - 1 / sc.T) →
    ∀ (k n' : ℕ), t.n ≤ n' → n' ≤ k →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ ((q₀ : ℕ) : ℝ) ^ k →
      ((q₀ : ℕ) : ℝ) ^ k ≤ Real.exp sc.T →
    ∀ (J : w.AtTopMeasureCondition sc ((q₀ : ℕ) ^ k) (t.trunc t.n).of_applyInProof) (X : MixedSampleSpace → ZMod ((q₀ : ℕ) ^ k)), IsUniformLocal X →
      conePairing (J.Y X) (entropyFiltration w.A.toGaussianGeometry fun ω => (X ω).val / (q₀ : ℕ) ^ n') ≤ 1 / sc.T := by
  obtain ⟨matrixInProof_11, hCoeffMemL⟩ := PrimesSubmoduleZModTopData.existsScTowerConstants hR
  obtain ⟨cS, hS⟩ := powLeExp_7 hH matrixInProof_11
  refine ⟨max cS 6, ?_⟩
  intro w sc g hAddLeFoldl q₀ hq₀ Lp t subIff_4 hIcoInclusion k n' hn' subIffHn hlowImpl hupImpl J X hX
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hLtOfLtOfLeIdentity : 0 < sc.T := by linarith
  have hMonoIdentity_21 : ParWidthFactorialBoundTestData 6 sc g := ParWidthFactorialBoundTestData.mono (le_max_right _ _) hAddLeFoldl
  have logInProof_150 : Real.log (((q₀ : ℕ) ^ k : ℕ) : ℝ) ≤ sc.T := by
    rw [Nat.cast_pow, Real.log_le_iff_le_exp (pow_pos (by exact_mod_cast q₀.2.pos) k)]; exact hupImpl
  have hAddBound_16 : radius (entropyFiltration w.A.toGaussianGeometry fun ω => (X ω).val / (q₀ : ℕ) ^ n') ≤ √sc.T :=
    locPowIdentityLe _ hX (fun x => x.val / (q₀ : ℕ) ^ n') logInProof_150
  rcases Nat.eq_zero_or_pos t.n with h0 | hpos
  · have he : sc.e ≤ (sc.T ^ 6)⁻¹ := hMonoIdentity_21.1.1
    have he0 : 0 ≤ sc.e := sc.valuePos.le
    have hz : (t.trunc t.n).of_applyInProof = 0 := by
      funext m μ
      simp [DepTauCardDepData.of_applyInProof, TowerConstantsImpl.trunc, h0]
    have hg := PairMemDomUpperData.AtTopMeasureCondition.rangeIoiLeMul w J hX
    have h00Impl : rangeIoi sc.n (t.trunc t.n).of_applyInProof (t.trunc t.n).of_applyInProof = 0 := by
      rw [hz]; simp [rangeIoi]
    rw [h00Impl, sub_zero] at hg
    have hn2 : radius (J.Y X) ^ 2 ≤ 100 * sc.e * sc.T := le_trans (le_abs_self _) hg
    have hEBound : sc.e * sc.T ^ 6 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ sc.T ^ 6)
      rwa [inv_mul_cancel₀ (by positivity)] at this
    have realInProof_56 : radius (J.Y X) ≤ √(100 * sc.e * sc.T) := by
      rw [← Real.sqrt_sq (valueNonneg (J.Y X))]; exact Real.sqrt_le_sqrt hn2
    have hT2Impl : (100 : ℝ) ≤ sc.T ^ 2 := by nlinarith
    have key : 100 * sc.e * sc.T * sc.T * sc.T ^ 2 ≤ 1 := by
      calc 100 * sc.e * sc.T * sc.T * sc.T ^ 2 = 100 * (sc.e * sc.T ^ 4) := by ring
        _ ≤ sc.T ^ 2 * (sc.e * sc.T ^ 4) := mul_le_mul_of_nonneg_right hT2Impl (by positivity)
        _ = sc.e * sc.T ^ 6 := by ring
        _ ≤ 1 := hEBound
    calc conePairing (J.Y X) (entropyFiltration w.A.toGaussianGeometry fun ω => (X ω).val / (q₀ : ℕ) ^ n')
        ≤ |conePairing (J.Y X) (entropyFiltration w.A.toGaussianGeometry fun ω => (X ω).val / (q₀ : ℕ) ^ n')| := le_abs_self _
      _ ≤ radius (J.Y X) * radius (entropyFiltration w.A.toGaussianGeometry fun ω => (X ω).val / (q₀ : ℕ) ^ n') := matrixLeMul _ _
      _ ≤ √(100 * sc.e * sc.T) * √sc.T := mul_le_mul realInProof_56 hAddBound_16 (valueNonneg _) (Real.sqrt_nonneg _)
      _ = √(100 * sc.e * sc.T * sc.T) := (Real.sqrt_mul (mul_nonneg (mul_nonneg (by norm_num) he0) hLtOfLtOfLeIdentity.le) _).symm
      _ ≤ √((1 / sc.T) ^ 2) := Real.sqrt_le_sqrt (by
          rw [div_pow, one_pow, le_div_iff₀ (by positivity)]; exact key)
      _ = 1 / sc.T := Real.sqrt_sq (by positivity)
  · have hMonoIdentity_17 : ParWidthFactorialBoundTestData cS sc g := ParWidthFactorialBoundTestData.mono (le_max_left _ _) hAddLeFoldl
    have hPowEqLeSelfPow_8 : sc.T ^ 6 ≤ g.β := hMonoIdentity_21.2.2.2.1
    have logInProof_149 : 1 ≤ g.β * sc.T := by
      have h1 : (1 : ℝ) ≤ sc.T ^ 6 := one_le_pow₀ (by linarith)
      nlinarith
    have hY0Impl : 0 ≤ sc.Y := by linarith [sc.logLe]
    have hPowIdentity_211 : sc.Y ^ sc.n * (g.β * sc.T) ^ (cS * (sc.n + 1)) ≤ ((q₀ : ℕ) : ℝ) ^ k :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ logInProof_149
        (Nat.mul_le_mul_right _ (le_max_left _ _))) (pow_nonneg hY0Impl _)) hlowImpl
    obtain ⟨sc', L, G₀, e₀, ε₀, κ, submoduleSubmoduleZMod, Jm, hElimIdentity_2, hq, hOneLeLog_2, hk, hT', hN1, hN2, hβ, heImpl, hValueNonneg_22, hκ, hUnfoldIdentity_12, hω, hn, hlo,
      hY, hTT, hee, liftInProof_38, hdiagInProof, prodMulDistribHprod, hnorm, hnormHJ, J', hJ'⟩ :=
      hS w sc g hMonoIdentity_17 q₀ hq₀ Lp t subIff_4 hpos hIcoInclusion k hPowIdentity_211 hupImpl
    subst hk
    subst hq
    have hAddSubgroupEqLog : 0 < L.n := hOneLeLog_2 ▸ hpos
    have hltImpl : L.n ≤ n' := hOneLeLog_2 ▸ hn'
    have hFinrankIdentity_3 : Real.log (((L.q₀ : ℕ) : ℝ) ^ (2 * L.b * L.n + L.b₀)) ≤ sc.T := by
      simpa [Nat.cast_pow] using logInProof_150
    have hClosedBallMembership : IsUniformLocal (submoduleInProof_2 (L.M 0) (L.factorialBound 0)) := L.factorialBoundGt (Nat.zero_le _)
    have hq0Impl : 0 < (L.q₀ : ℕ) := L.q₀.2.pos
    have hCardIdentity_30 : Real.log (Fintype.card (ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ≤ sc.T := by
      rw [ZMod.card]
      refine le_trans (Real.log_le_log (by positivity) ?_) hFinrankIdentity_3
      exact_mod_cast Nat.pow_le_pow_right hq0Impl (Nat.sub_le _ _)
    have locInProof_65 : Loc fun ω =>
        (((submoduleInProof_2 (L.M 0) (L.factorialBound 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))) := by
      obtain ⟨I, hI⟩ := hClosedBallMembership.1
      refine ⟨I, ?_⟩
      intro x y h
      simp only [hI h]
    have hInfLeLeftIdentity := le_trans (logBound_3 locInProof_65) hCardIdentity_30
    have isIntegralInProof_181 := hCoeffMemL w sc sc' g Lp t L G₀ e₀ ε₀ hElimIdentity_2 hT' hN1 hN2 hβ heImpl hAddSubgroupEqLog hFinrankIdentity_3 submoduleSubmoduleZMod Jm hnorm n' hltImpl subIffHn κ hValueNonneg_22
      hκ (fun k _ hknImpl => hnormHJ _ _ locInProof_65 hInfLeLeftIdentity _ _ _ (L.factorialBoundGt hknImpl.le))
    obtain ⟨J₁, hJ₁⟩ := PairMemDomUpperData.AtTopMeasureCondition.tendstoDistinct w J hω hn hlo hY hTT hee liftInProof_38 hdiagInProof prodMulDistribHprod
    have hst : (t.trunc t.n).of_applyInProof = (t.trunc L.n).of_applyInProof := by rw [hOneLeLog_2]
    have htrImpl := matrixBound_91 w (hst ▸ J₁) J' hX hClosedBallMembership
      (fun x => ((x.val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      (le_trans hCardIdentity_30 hTT)
    rw [PairMemDomUpperData.AtTopMeasureCondition.truncEq, hJ₁, hJ'] at htrImpl
    rw [powEqZMod_3 _ subIffHn X]
    calc _ ≤ _ := htrImpl
      _ ≤ 1 / (2 * sc.T) + 1 / (2 * sc.T) := add_le_add (by rw [matrixIdentity]; exact isIntegralInProof_181) hUnfoldIdentity_12
      _ = 1 / sc.T := by field_simp; ring

end ZeroFreeHalfPlane

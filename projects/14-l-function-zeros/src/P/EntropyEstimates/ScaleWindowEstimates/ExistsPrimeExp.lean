module

public import P.BoxTileEstimates.PrimePowerDigitExpansions.ExistsNeZeroPrime
public import P.BoxTileEstimates.TiledBoxFamilies.ZModBound
public import P.EntropyEstimates.ScaleWindowEstimates.SqrtLePow
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.GaloisPrimeEstimates.TruncatedTowers.InlMemCone
public import P.GaloisPrimeEstimates.ScaleParameters.LtOfLtOfLePowPosLe
public import P.GaloisPrimeEstimates.ParameterInequalities.ParWidthFactorialBoundTestDataMono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.MatrixDimDimData

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

set_option maxHeartbeats 800000 in
theorem existsPrimeExp (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ q₀ : ℕ, q₀.Prime → (q₀ : ℝ) ≤ sc.T →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → MeasurableCondition m a → (∀ j μ, a j μ ≤ 1) → g.LamCondition a →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.tendstoGtElimDistinct i) →
    ∀ (q : ℕ) [NeZero q], (q₀ : ℝ) ^ m * sc.T ^ c ≤ q →
    ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ sc.T / 2 →
    ∀ (J : w.AtTopMeasureCondition sc Q a) (B : MixedSampleSpace → ZMod Q) (X : MixedSampleSpace → ZMod q), IsUniformLocal (pairVariables B X) →
      conePairing (J.Y (mvPolynomialPolynomial_2 B (lieLeNorm X))) (entropyFiltration w.A.toGaussianGeometry B) ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨subalgebraMatrixOfReal, hE⟩ := HTTHe'0Theory.existsNeZeroPrime_3 hS (c₁ + 1)
  refine ⟨subalgebraMatrixOfReal + 4 * (c₁ + 5) + 2, ?_⟩
  intro w sc g hR hG q₀ hq₀ hMulLeMulOfNonnegLeftIdentity_3 l L hAlgebraMapEqLL hIcoInclusion a m hm hst hle1 hon hsupp q _ hq Q _ hQ hLogLePow_12 J B X hBX
  haveI : NeZero q₀ := ⟨hq₀.ne_zero⟩
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hc : 4 * (c₁ + 5) + 1 ≤ subalgebraMatrixOfReal + 4 * (c₁ + 5) + 2 := by omega
  have hScEqHT_2 : (1 : ℝ) ≤ sc.T ^ (subalgebraMatrixOfReal + 4 * (c₁ + 5) + 2) := one_le_pow₀ coefficientNormInProof
  have hCastPosIdentity : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hDifferentiableAtIdentity_7 : (q₀ : ℝ) ^ m ≤ q := le_trans (le_mul_of_one_le_right (by positivity) hScEqHT_2) hq
  have hDLtQ : q₀ ^ m ≤ q := by exact_mod_cast hDifferentiableAtIdentity_7
  have hs0 : 0 < q / q₀ ^ m := Nat.div_pos hDLtQ (pow_pos hq₀.pos m)
  haveI : NeZero (q / q₀ ^ m) := ⟨hs0.ne'⟩
  obtain ⟨X', hHBXIdentity, hFinrankBoundIdentity⟩ := CoeIcoValNatCastOfLtTheory.zModBound_15 (d := q₀ ^ m) (s := q / q₀ ^ m) hDLtQ rfl hBX
  have hqQ : (q : ℝ) ≤ Q := le_trans (le_mul_of_one_le_right hCastPosIdentity.le (one_le_pow₀ coefficientNormInProof)) hQ
  have hSMemQ : q₀ ^ m * (q / q₀ ^ m) ≤ Q := by
    have : q₀ ^ m * (q / q₀ ^ m) ≤ q := Nat.mul_div_le q (q₀ ^ m)
    have hq' : q ≤ Q := by exact_mod_cast hqQ
    omega
  have hQc : ((q₀ ^ m : ℕ) : ℝ) * sc.T ^ subalgebraMatrixOfReal ≤ Q := by
    rw [Nat.cast_pow]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof (by omega)) (by positivity)) (hq.trans hqQ)
  have logHeightLeFinrank := hE w sc g (ParWidthFactorialBoundTestData.mono (by omega) hR)
    (le_trans (pow_le_pow_right₀ (by
      obtain ⟨⟨-, -⟩, -, -, hPowBound_72, -⟩ := hR
      have hAddBound_15 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) hPowBound_72
      exact one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof) (by omega)) hG)
    q₀ hq₀ hMulLeMulOfNonnegLeftIdentity_3 l L hAlgebraMapEqLL hIcoInclusion a m hm hst hle1 hon hsupp (q / q₀ ^ m) Q (by rw [← Nat.cast_pow]; exact hQc) hSMemQ
    hLogLePow_12 J B X' hHBXIdentity
  obtain ⟨hBuImpl, hXLeExp, hIndepEqIndepIff_4⟩ := indepIff.1 hBX
  obtain ⟨-, hCircleMapIdentity_3, hIndepIff_70⟩ := indepIff.1 hHBXIdentity
  have hY := (Indep.mvPolynomialDvdAeval hBuImpl hIndepEqIndepIff_4 fun x : ZMod q => Equiv.addRight (((x.val : ℤ)) : ZMod Q)).1
  have hY' := (Indep.mvPolynomialDvdAeval hBuImpl hIndepIff_70 fun x : ZMod (q₀ ^ m * (q / q₀ ^ m)) =>
    Equiv.addRight (((x.val : ℤ)) : ZMod Q)).1
  have he := hR.1.1
  have hPowEqPowLePowRight_204 : (sc.T ^ (4 * (c₁ + 5) + 1)) ≤ sc.T ^ (subalgebraMatrixOfReal + 4 * (c₁ + 5) + 2) := pow_le_pow_right₀ coefficientNormInProof (by omega)
  have hMvPolynomialX : (sc.T ^ (subalgebraMatrixOfReal + 4 * (c₁ + 5) + 2))⁻¹ ≤ (sc.T ^ (4 * (c₁ + 5) + 1))⁻¹ :=
    inv_anti₀ (by positivity) hPowEqPowLePowRight_204
  have isSymmInProof_32 : ((q₀ ^ m : ℕ) : ℝ) / q ≤ (sc.T ^ (4 * (c₁ + 5) + 1))⁻¹ := by
    refine le_trans ?_ hMvPolynomialX
    rw [Nat.cast_pow, div_le_iff₀ hCastPosIdentity, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hq
  have hK1 : (1 : ℝ) ≤ sc.T ^ (4 * (c₁ + 5) + 1) := one_le_pow₀ coefficientNormInProof
  have hPowEqBy_195 : ((q₀ ^ m : ℕ) : ℝ) / q ≤ 1 / 4 := by
    refine isSymmInProof_32.trans ?_
    rw [one_div]
    exact inv_anti₀ (by norm_num) (le_trans (by norm_num) (le_trans hTBound_2 (le_self_pow₀ coefficientNormInProof (by omega))))
  have hpr' : eventProbability (fun ω => lieLeNorm (mvPolynomialPolynomial_2 B (lieLeNorm X)) ω ≠ lieLeNorm (mvPolynomialPolynomial_2 B (lieLeNorm X')) ω) ≤ ((q₀ ^ m : ℕ) : ℝ) / q := by
    refine le_trans (ZeroFreeHalfPlane.unfoldMeasureRealMonoLe fun ω h => ?_) hFinrankBoundIdentity
    intro hc
    apply h
    simp only [lieLeNorm, mvPolynomialPolynomial_2] at hc ⊢
    rw [hc]
  have hdist := PairMemDomUpperData.AtTopMeasureCondition.distLeAdd_3 w J J hY hY' hPowEqBy_195 hpr'
  have hAddBound_16 : radius (entropyFiltration w.A.toGaussianGeometry B) ≤ Real.sqrt sc.T := by
    have := ZeroFreeHalfPlane.locPowIdentityLe w.A.toGaussianGeometry hBuImpl (fun x => x) (T := sc.T) (by linarith)
    simpa using this
  have hab := matrixLeDist_2 (entropyFiltration w.A.toGaussianGeometry B) (J.Y (mvPolynomialPolynomial_2 B (lieLeNorm X))) (J.Y (mvPolynomialPolynomial_2 B (lieLeNorm X')))
  rw [matrixIdentity (entropyFiltration _ _) (J.Y _), matrixIdentity (entropyFiltration _ _) (J.Y _)] at hab
  have hd0Impl : 0 ≤ dist (J.Y (mvPolynomialPolynomial_2 B (lieLeNorm X))) (J.Y (mvPolynomialPolynomial_2 B (lieLeNorm X'))) := dist_nonneg
  have hmul := mul_le_mul hAddBound_16 hdist hd0Impl (Real.sqrt_nonneg _)
  have homogeneousComponentMemMove := (le_abs_self _).trans hab
  have hELeK : sc.e ≤ (sc.T ^ (4 * (c₁ + 5)))⁻¹ :=
    he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by omega)))
  have he0 : 0 ≤ sc.e := sc.valuePos.le
  have hLe_54 : sc.τ ≤ sc.e := by
    have h1 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith [sc.addLeLog, one_div_le_one_div_of_le (by norm_num) coefficientNormInProof]
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.hPowBound_2
      _ ≤ sc.e / sc.T := pow_le_of_le_one h0 h1 (by norm_num)
      _ ≤ sc.e := div_le_self he0 coefficientNormInProof
  have hx0 : 0 ≤ 2 * (((q₀ ^ m : ℕ) : ℝ) / q) + 2 * sc.τ := by
    have := sc.valuePos_2; positivity
  have hxK : 2 * (((q₀ ^ m : ℕ) : ℝ) / q) + 2 * sc.τ ≤ (sc.T ^ (4 * (c₁ + 5)))⁻¹ := by
    have h1 : sc.e ≤ (sc.T ^ (4 * (c₁ + 5) + 1))⁻¹ := he.trans hMvPolynomialX
    have h2 : (sc.T ^ (4 * (c₁ + 5) + 1))⁻¹ = (sc.T ^ (4 * (c₁ + 5)))⁻¹ * sc.T⁻¹ := by
      rw [pow_succ, mul_inv]
    have h3 : sc.T⁻¹ ≤ 1 / 100 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hTBound_2
    have h4 : 0 ≤ (sc.T ^ (4 * (c₁ + 5)))⁻¹ := by positivity
    have h5 : (sc.T ^ (4 * (c₁ + 5)))⁻¹ * sc.T⁻¹ ≤ (sc.T ^ (4 * (c₁ + 5)))⁻¹ * (1 / 100) :=
      mul_le_mul_of_nonneg_left h3 h4
    linarith
  have hnum := SqrtInvNegMulLogDefTheory.sqrtLePow_9 hTBound_2 he0 hELeK hx0 hxK
  calc conePairing (J.Y (mvPolynomialPolynomial_2 B (lieLeNorm X))) (entropyFiltration w.A.toGaussianGeometry B)
      ≤ conePairing (J.Y (mvPolynomialPolynomial_2 B (lieLeNorm X'))) (entropyFiltration w.A.toGaussianGeometry B) +
        radius (entropyFiltration w.A.toGaussianGeometry B) * dist (J.Y (mvPolynomialPolynomial_2 B (lieLeNorm X))) (J.Y (mvPolynomialPolynomial_2 B (lieLeNorm X'))) := by linarith [homogeneousComponentMemMove]
    _ ≤ (sc.T ^ (c₁ + 1))⁻¹ + Real.sqrt sc.T * (20 * sc.e + 20 * binEntropyBound (2 * (((q₀ ^ m : ℕ) : ℝ) / q) + 2 * sc.τ) sc.T) :=
        add_le_add logHeightLeFinrank hmul
    _ ≤ (sc.T ^ c₁)⁻¹ := hnum

end ArtinLSeries.MatrixDimDimData

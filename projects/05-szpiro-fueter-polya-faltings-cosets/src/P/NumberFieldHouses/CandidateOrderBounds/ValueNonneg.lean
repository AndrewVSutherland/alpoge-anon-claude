module
public import P.NumberFieldHouses.CandidateOrderBounds.MaxCandidateOrder
public import P.NumberFieldHouses.IdealNormBounds.PolyCanonicalEmbedding

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.BinaryForms
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Arithmetic.modularFormCard

private theorem betaBound {r q : ℕ} (hr : 1 ≤ r) {h o A J : ℝ} {ℓ : IhCases r → ℝ} (ho : 0 ≤ o)
    (hOLeH : o ≤ h) (hA : 0 ≤ A) (hALeAdd : A ≤ q * h + o) (hJImpl : 10 * (q + 2) * h ≤ J) (hJ0Impl : 0 < J)
    (hℓ : ∀ x, 0 ≤ ℓ x) (hallImpl : ∀ x, 5 * ℓ x ≤ J) (ha : ℓ IhCases.polynomialMvPolynomial_4 ≤ h + o) (hb : ℓ IhCases.valuationEqSubring ≤ h + o)
    (hβ : ℓ IhCases.beta ≤ (q * h - A + o) / r) (hc : ℓ IhCases.sMemEval ≤ A + o) (x : IhCases r) :
    ℓ x ≤ betaInProof q r h o A J (fun y => ℓ y / J) x * J ∧ betaInProof q r h o A J (fun y => ℓ y / J) x ≤ 1 / 5 ∧
      0 ≤ betaInProof q r h o A J (fun y => ℓ y / J) x := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hh : 0 ≤ h := ho.trans hOLeH
  have coeffInProof_59 : 0 ≤ q * h := mul_nonneg hq hh
  unfold betaInProof
  split_ifs with h1 h2 h3
  · refine ⟨?_, ?_, by positivity⟩
    · rw [div_mul_cancel₀ _ hJ0Impl.ne']
      rcases h1 with rfl | rfl <;> assumption
    · rw [div_le_iff₀ hJ0Impl]
      linarith
  · subst h2
    refine ⟨?_, ?_, div_nonneg (by linarith) (by positivity)⟩
    · have e : (q * h - A + o) / (r * J) * J = (q * h - A + o) / r := by field_simp
      rw [e]
      exact hβ
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 hr') hJ0Impl.le]
  · subst h3
    refine ⟨?_, ?_, by positivity⟩
    · rw [div_mul_cancel₀ _ hJ0Impl.ne']
      exact hc
    · rw [div_le_iff₀ hJ0Impl]
      linarith
  · refine ⟨by rw [div_mul_cancel₀ _ hJ0Impl.ne'], ?_, div_nonneg (hℓ x) hJ0Impl.le⟩
    rw [div_le_iff₀ hJ0Impl]
    linarith [hallImpl x]

theorem valueNonneg_273 : ArithmeticCondition_37 := by
  intro logMax_19 betaInProof_6 modMonomialInProof hRD injectiveAlgebraMap_27 betaInProof_5 betaInProof_7 coeApply cF hF hA hR s m κ d q t J₀ Q hd hq hc hO F _ _ finiteDimensionalInProof_43 G hG hsq B hB a b
    hb hy hA0Impl
  by_contra hcon
  obtain ⟨hgk, -, hMulEqMulLeMul, -, -, hdegImpl, hr2Impl, hl, -⟩ := modMonomialInProof s m κ d q t hd hq
  have hB0 : 0 ≤ B := (valueNonneg_7 _).trans (hB 0)
  have hL := oneBound_5 F
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hk' : (5 : ℝ) ≤ arithmeticAbelianHeights_8 s m κ d q t := by exact_mod_cast hMulEqMulLeMul
  have ht0Impl : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  obtain ⟨o, ho⟩ : ∃ o : ℝ, o = cF d q (maxCandidateOrder q t) * (logDiscr F + B) := ⟨_, rfl⟩
  have hONonneg_2 : 0 ≤ o := by rw [ho]; positivity
  have hK0 : (0 : ℝ) ≤ submoduleMaxBeta q s (cardMaxCandidateOrder s q t) m * o := mul_nonneg (Nat.cast_nonneg _) hONonneg_2
  have hAevalGtElim : (0 : ℝ) ≤ Q * o := mul_nonneg (Nat.cast_nonneg _) hONonneg_2
  have hd0Impl : (0 : ℝ) ≤ d * o := mul_nonneg (by linarith) hONonneg_2
  have intermediateFieldAdjoin_53 : (3 * submoduleMaxBeta q s (cardMaxCandidateOrder s q t) m + 8 * d + 2 * Q + 1 : ℝ) * o + J₀ + Q + 1 ≤
      AbcStatement.ht ((a : F) / b) := by
    have e : (sizeMvPolynomial cF s m d q t J₀ Q : ℝ) * (logDiscr F + B) =
        (3 * submoduleMaxBeta q s (cardMaxCandidateOrder s q t) m + 8 * d + 2 * Q + 1 : ℝ) * o + (J₀ + Q + 1) * (logDiscr F + B) := by
      rw [ho, sizeMvPolynomial]
      push_cast
      ring
    have := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ J₀ + Q + 1) (by linarith : 1 ≤ logDiscr F + B)
    linarith
  have hLogLeJ : (Q : ℝ) * logDiscr F ≤ AbcStatement.ht ((a : F) / b) := by
    have e : (sizeMvPolynomial cF s m d q t J₀ Q : ℝ) * (logDiscr F + B) =
        (3 * submoduleMaxBeta q s (cardMaxCandidateOrder s q t) m + 8 * d + 2 * Q + 1 : ℝ) * o + (J₀ + Q + 1) * (logDiscr F + B) := by
      rw [ho, sizeMvPolynomial]
      push_cast
      ring
    have h1 : (Q : ℝ) * logDiscr F ≤ Q * (logDiscr F + B) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg Q)
    have h2 : (0 : ℝ) ≤ (J₀ + 1) * (logDiscr F + B) := mul_nonneg (by positivity) (by linarith)
    have h3 : (0 : ℝ) ≤ (3 * submoduleMaxBeta q s (cardMaxCandidateOrder s q t) m + 8 * d + 2 * Q + 1 : ℝ) * o :=
      mul_nonneg (by positivity) hONonneg_2
    linarith
  obtain ⟨h, G', s₀, n₀, M, Δ, A, z, hh, fd⟩ := hF F d q (maxCandidateOrder q t) (submoduleMaxBeta_2 q m) finiteDimensionalInProof_43 hq hr2Impl G hG hsq B hB0
    hB a b hb hy (by rw [← ho]; linarith)
  rw [← ho] at fd
  have hOLeH := fd.small.2
  have hh1Impl : 1 ≤ h := by linarith
  have hExpEqExpLeExp_4 : (3 * submoduleMaxBeta q s (cardMaxCandidateOrder s q t) m + 8 * d : ℝ) * o ≤ h := by linarith
  have h8Impl : 8 * d * o ≤ h := by linarith
  have hIsOpenEqErase : Q * (2 * o) ≤ h := by linarith
  have hN : heightOneSpectrumIntValuation q G a b ≤ ((q : ℝ) - 2 - 1 / (t + 1)) * h := by
    have hδ : 1 / ((t : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have := mul_le_mul_of_nonneg_left hh (by linarith : (0 : ℝ) ≤ q - 2 - 1 / (t + 1))
    linarith [not_le.1 hcon]
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 2 * (submoduleMaxBeta_2 q m : ℝ) + 9 * d * q := ⟨_, rfl⟩
  have hMvPolynomialEqCoeff : arithmeticInProof_25 d q m h = 10 * d * P * h := by rw [hP, arithmeticInProof_25]
  have listHeightLog : (0 : ℝ) ≤ h := by linarith
  have hP1 : q + 2 ≤ P := by
    have : (0 : ℝ) ≤ submoduleMaxBeta_2 q m := Nat.cast_nonneg _
    have : (q : ℝ) ≤ d * q := le_mul_of_one_le_left (by linarith) hd'
    rw [hP]
    linarith
  have houseInProof_7 : 0 ≤ P * h := mul_nonneg (by linarith) listHeightLog
  have hdP : 10 * P * h ≤ arithmeticInProof_25 d q m h := by
    rw [hMvPolynomialEqCoeff]
    linarith [mul_nonneg (sub_nonneg.2 hd') houseInProof_7]
  have hDenLeH : 6 * d * h ≤ arithmeticInProof_25 d q m h := by
    rw [hMvPolynomialEqCoeff]
    have : (0 : ℝ) ≤ d * h := mul_nonneg (by linarith) listHeightLog
    linarith [mul_nonneg this (by linarith : (0 : ℝ) ≤ P - 1)]
  have hJ0Impl : 0 < arithmeticInProof_25 d q m h := by
    have : (0 : ℝ) < d * h := mul_pos (by linarith) (by linarith)
    linarith
  have hallImpl : ∀ x, varLocalHeight (z x) ≤ P * h := fun x => by rw [hP]; exact fd.all x
  have normLeHouse : ∀ x, intLogHeight (Algebra.norm ℤ (z x)) ≤ d * varLocalHeight (z x) := fun x => by
    have := normLeFinrank (z x)
    rwa [finiteDimensionalInProof_43] at this
  have realInProof_60 : 10 * ((q : ℝ) + 2) * h ≤ arithmeticInProof_25 d q m h := by
    linarith [mul_le_mul_of_nonneg_right hP1 listHeightLog]
  have hwt := betaBound (q := q) (J := arithmeticInProof_25 d q m h) (ℓ := fun x => varLocalHeight (z x)) (by omega) hONonneg_2 hOLeH
    fd.mean.1 fd.mean.2 realInProof_60 hJ0Impl (fun x => valueNonneg_7 _) (fun x => by linarith [hallImpl x])
    fd.point.1 fd.point.2 fd.beta fd.core
  have hDifferentiableAtEqConstSmul : h ≤ d * h := le_mul_of_one_le_left listHeightLog hd'
  beta_reduce at hwt
  obtain ⟨τ, hτ⟩ : ∃ τ : IhCases (maxCandidateOrder q t) → ℝ, τ = betaInProof q (maxCandidateOrder q t) h o A (arithmeticInProof_25 d q m h)
      (fun y => varLocalHeight (z y) / arithmeticInProof_25 d q m h) := ⟨_, rfl⟩
  rw [← hτ] at hwt
  have hLogIdentity_50 : ∀ x, Real.log (max 1 (house ((z x : 𝓞 F) : F))) ≤ τ x * arithmeticInProof_25 d q m h ∧ τ x ≤ 1 / 5 :=
    fun x => ⟨(hwt x).1, (hwt x).2.1⟩
  have hNormIdentity_53 : ∀ x, intLogHeight (Algebra.norm ℤ (z x)) ≤ arithmeticInProof_25 d q m h / 5 := fun x => by
    have h1 := mul_le_mul_of_nonneg_left (hallImpl x) (by linarith : (0 : ℝ) ≤ d)
    have h2 := normLeHouse x
    have h3 : (0 : ℝ) ≤ d * (P * h) := mul_nonneg (by linarith) houseInProof_7
    rw [hMvPolynomialEqCoeff]
    linarith
  have hrel : ∀ i, (hNeBoundedDegree (𝓞 F) (maxCandidateOrder q t) (submoduleMaxBeta_2 q m) G' s₀ n₀ M i).totalDegree ≤
        arithmeticAbelianHeights_8 s m κ d q t ∧
      (∀ c, (Q : ℝ) * Real.log (max 1 (house
        ((((hNeBoundedDegree (𝓞 F) (maxCandidateOrder q t) (submoduleMaxBeta_2 q m) G' s₀ n₀ M i).coeff c : 𝓞 F) : F)))) ≤
          arithmeticInProof_25 d q m h) ∧
      eval z (hNeBoundedDegree (𝓞 F) (maxCandidateOrder q t) (submoduleMaxBeta_2 q m) G' s₀ n₀ M i) = 0 := fun i =>
    ⟨(hRD (𝓞 F) q (maxCandidateOrder q t) (submoduleMaxBeta_2 q m) G' s₀ n₀ M hr2Impl fd.evalDistinct_2 i).trans hdegImpl, fun c => by
      have h1 := injectiveAlgebraMap_27 F (maxCandidateOrder q t) (submoduleMaxBeta_2 q m) G' s₀ n₀ M o hr2Impl hONonneg_2 fd.coeff fd.const.1 fd.const.2.1
        fd.const.2.2.1 i c
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)
      change (Q : ℝ) * varLocalHeight _ ≤ _
      linarith, fd.rel i⟩
  have hst : ∀ j < d + 1, submoduleMaxBeta_3 d q s (cardMaxCandidateOrder s q t) m κ j ≤ arithmeticAbelianHeights_8 s m κ d q t ∧
      intLogHeight (Algebra.norm ℤ (z (surjectiveIffValuation (maxCandidateOrder q t) j))) ≤ arithmeticInProof_25 d q m h / 5 ∧
      0 ≤ inlInProof_4 d q (maxCandidateOrder q t) s (cardMaxCandidateOrder s q t) m κ τ j ∧
      inlInProof_4 d q (maxCandidateOrder q t) s (cardMaxCandidateOrder s q t) m κ τ j + 1 / (arithmeticAbelianHeights_8 s m κ d q t : ℝ) ≤
        submoduleMaxBeta_3 d q s (cardMaxCandidateOrder s q t) m κ j *
          (intLogHeight (Algebra.norm ℤ (z (surjectiveIffValuation (maxCandidateOrder q t) j))) / arithmeticInProof_25 d q m h) := by
    intro j hj
    refine ⟨hgk j (by omega), hNormIdentity_53 _, ?_⟩
    cases j with
    | zero =>
      obtain ⟨g0Impl, g1⟩ := logMax_19 d q t s m κ h o A (heightOneSpectrumIntValuation q G a b) (fun y => varLocalHeight (z y) / arithmeticInProof_25 d q m h)
        hd hq (by linarith) hONonneg_2 hExpEqExpLeExp_4 fd.mean.1 fd.mean.2 hN
      rw [← hτ] at g0Impl g1
      exact ⟨g0Impl, g1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right fd.lead hJ0Impl.le)
        (Nat.cast_nonneg _))⟩
    | succ j =>
      obtain ⟨g0Impl, g1⟩ := betaInProof_6 d q t s m κ h o A (fun y => varLocalHeight (z y) / arithmeticInProof_25 d q m h) hd hq (by linarith) hONonneg_2 h8Impl
        fd.mean.1 fd.mean.2 (j + 1) (by omega) (by omega)
      rw [← hτ] at g0Impl g1
      exact ⟨g0Impl, g1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right fd.norm_a hJ0Impl.le)
        (Nat.cast_nonneg _))⟩
  obtain ⟨hs₀, hn₀, hM, hΔ, hz0Impl⟩ := fd.ne
  have hMc : s₀ * n₀ * M * Algebra.norm ℤ Δ * Algebra.norm ℤ (z IhCases.polynomialMvPolynomial_4) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hs₀ hn₀) hM) (Algebra.norm_ne_zero_iff.2 hΔ))
      (Algebra.norm_ne_zero_iff.2 hz0Impl)
  have hNormBound_4 : intLogHeight (s₀ * n₀ * M * Algebra.norm ℤ Δ * Algebra.norm ℤ (z IhCases.polynomialMvPolynomial_4)) ≤
      arithmeticAbelianHeights_8 s m κ d q t * arithmeticInProof_25 d q m h := by
    have e1 := arithmeticBound (s₀ * n₀ * M * Algebra.norm ℤ Δ) (Algebra.norm ℤ (z IhCases.polynomialMvPolynomial_4))
    have e2 := arithmeticBound (s₀ * n₀ * M) (Algebra.norm ℤ Δ)
    have e3Impl := arithmeticBound (s₀ * n₀) M
    have e4 := arithmeticBound s₀ n₀
    obtain ⟨c1, c2, c3Impl, ofNatCond⟩ := fd.const
    have hDimEqSizeDim : (1 : ℝ) ≤ maxCandidateOrder q t := by exact_mod_cast (by omega : 1 ≤ maxCandidateOrder q t)
    have hCardEqGcongr : intLogHeight s₀ ≤ maxCandidateOrder q t * intLogHeight s₀ := le_mul_of_one_le_left (valueNonneg_15 _) hDimEqSizeDim
    have hValuationEqOne_5 : intLogHeight (Algebra.norm ℤ Δ) ≤ d * varLocalHeight Δ := by
      have := normLeFinrank Δ
      rwa [finiteDimensionalInProof_43] at this
    have hMulEqMulLeMulOfNonnegLeft_17 : d * varLocalHeight Δ ≤ d * o := mul_le_mul_of_nonneg_left ofNatCond (by linarith)
    have ofNatCond_2 : d * varLocalHeight (z IhCases.polynomialMvPolynomial_4) ≤ d * (h + o) := mul_le_mul_of_nonneg_left fd.point.1 (by linarith)
    have hsMem : d * o ≤ d * h := mul_le_mul_of_nonneg_left hOLeH (by linarith)
    have hKLeJ : arithmeticInProof_25 d q m h ≤ arithmeticAbelianHeights_8 s m κ d q t * arithmeticInProof_25 d q m h :=
      le_mul_of_one_le_left hJ0Impl.le (by linarith)
    linarith [normLeHouse IhCases.polynomialMvPolynomial_4]
  obtain ⟨p, hp, σ, hPDvdM, hkp, hσ, hkill⟩ := hO F finiteDimensionalInProof_43 (arithmeticInProof_25 d q m h) z
    (hNeBoundedDegree (𝓞 F) (maxCandidateOrder q t) (submoduleMaxBeta_2 q m) G' s₀ n₀ M) (surjectiveIffValuation (maxCandidateOrder q t))
    (submoduleMaxBeta_3 d q s (cardMaxCandidateOrder s q t) m κ) τ (inlInProof_4 d q (maxCandidateOrder q t) s (cardMaxCandidateOrder s q t) m κ τ) _
    (by linarith) (by change (Q : ℝ) * logDiscr F ≤ _; linarith) hLogIdentity_50 hrel hst hMc hNormBound_4
  obtain ⟨wittVectorSubfield_16, u, w, hNatAbsIdentity, hrootsInProof_8⟩ := fd.metricStrictBound
  obtain ⟨IsOpenIsConnectedCondition, hform, hconst⟩ := betaInProof_7 hR F p d q σ hσ G' s₀ n₀ M Δ wittVectorSubfield_16 u w (by omega) fd.evalDistinct_2 hNatAbsIdentity hrootsInProof_8
    (fun hdvd => hPDvdM (hdvd.mul_right _))
  obtain ⟨e, he⟩ := hA q s (cardMaxCandidateOrder s q t) m κ d (maxCandidateOrder q t) (arithmeticAbelianHeights_8 s m κ d q t) hc hd hq hr2Impl hl le_rfl p
    hkp IsOpenIsConnectedCondition τ (fun x => (hwt x).2.2)
  have hRP := betaInProof_5 F p (ResidueGeometry.PrimeFieldClosure p) d q (maxCandidateOrder q t) m (submoduleMaxBeta_2 q m) σ G' s₀ n₀ M IsOpenIsConnectedCondition hform hconst
  rw [submoduleInProof_225, ← hRP] at he
  exact coeApply F p d (maxCandidateOrder q t) m σ z e hσ (fun hdvd => hPDvdM (hdvd.mul_left _)) (hkill _ he)

end Arithmetic.BinaryForms

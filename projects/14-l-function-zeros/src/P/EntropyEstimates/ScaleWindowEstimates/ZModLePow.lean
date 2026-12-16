module

public import P.EntropyEstimates.ScaleWindowEstimates.RpowOneZMod
public import P.EntropyEstimates.ScaleWindowEstimates.ExistsTop
public import P.GaloisReductionEstimates.EquivariantFamilies.DistLeSqrt
public import P.EntropyEstimates.ScaleWindowEstimates.ExistsPrimeExp
public import P.EntropyEstimates.ScaleWindowEstimates.DistLeMul
public import P.EntropyEstimates.ScaleWindowEstimates.AddLePow
public import P.GaloisPrimeEstimates.ResidueCoordinates.ZModBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.InvAntiPowLeOfLeOneTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem zModLePow_6 (hS : NeZeroMeasurableConditionCondition) (k c₁ : ℕ) :
    ∃ c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (s : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      UltrafilterTendstoTendstoCharZero c s g q₀ l L m a q →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * s.T ^ 10 ≤ Q → Real.log Q ≤ s.T / 2 →
      ∀ (J : w.AtTopMeasureCondition s Q a) (B : MixedSampleSpace → ZMod Q) (X : MixedSampleSpace → ZMod q), IsUniformLocal (pairVariables B X) →
        dist (J.Y (mvPolynomialPolynomial_2 B (lieLeNorm X)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B)
          (projFixedByStabilizer X (J.Y (mvPolynomialPolynomial_2 B (lieLeNorm X)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B) ⊞₂ entropyFiltration w.A.toGaussianGeometry B) ≤
          2 * ((50 * ((4 * s.T) ^ (k + 1))⁻¹ + (20 * ((4 * s.T) ^ (k + 1))⁻¹ +
              20 * binEntropyBound (2 * ((q : ℝ) / Q) + 2 * s.τ) (4 * s.T))) +
            √(2 * (s.T ^ c₁)⁻¹ + 2 * (50 * ((4 * s.T) ^ (k + 1))⁻¹ + (20 * ((4 * s.T) ^ (k + 1))⁻¹ +
              20 * binEntropyBound (2 * ((q : ℝ) / Q) + 2 * s.τ) (4 * s.T))) * √(Real.log Q))) := by
  obtain ⟨subringInProof_20, hJImpl⟩ := ScLeOneTheory.zModEqComb hS k
  obtain ⟨cF, hF⟩ := MatrixDimDimData.existsPrimeExp hS c₁
  refine ⟨subringInProof_20 + cF + 2, ?_⟩
  intro w s g q₀ l L m a q _ hsetImpl Q _ hQ hLogLePow_12 J B X hBX
  obtain ⟨hG', heImpl, ⟨J', hJ'⟩, Q₂, hQ₂, matrixInProof_965, hLogIdentity_22, ⟨J₂⟩⟩ :=
    hJImpl w s g q₀ l L m a q (hsetImpl.mono (by omega)) Q hQ hLogLePow_12 J
  haveI := hQ₂
  obtain ⟨injectiveAlgebraMap_26, errInProof_15, hq₀, hMulLeMulOfNonnegLeftIdentity_3, hAlgebraMapEqLL, hL, hm, hst, hle, hon, hIcoInclusion, hCardIdentity_5, -⟩ :=
    hsetImpl.mono (show cF ≤ subringInProof_20 + cF + 2 by omega)
  have hip := hF w s g injectiveAlgebraMap_26 errInProof_15 q₀ hq₀ hMulLeMulOfNonnegLeftIdentity_3 l L hAlgebraMapEqLL hL a m hm hst hle hon hIcoInclusion q hCardIdentity_5 Q hQ hLogLePow_12 J B X hBX
  obtain ⟨⟨⟨he2Impl, -⟩, -⟩, -⟩ := hsetImpl.mono (show 2 ≤ subringInProof_20 + cF + 2 by omega)
  have hT := s.tEqLeSelfPowLe
  have hT0Impl : 0 < s.T := by linarith
  have hAevalGtElim : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hCastPosIdentity_3 : (0 : ℝ) < Q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₂)
  have hq1Impl : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hqQ : q ≤ Q := by
    have h1 : (q : ℝ) ≤ q * s.T ^ 10 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith))
    exact_mod_cast h1.trans hQ
  have hPowEqBy_322 : s.τ ≤ (s.T ^ 12)⁻¹ := by
    have h1 : s.e / s.T ≤ (s.T ^ 3)⁻¹ := by
      rw [div_le_iff₀ hT0Impl]
      have h3 : s.T ^ 3 = s.T ^ 2 * s.T := by ring
      calc s.e ≤ (s.T ^ 2)⁻¹ := he2Impl
        _ = (s.T ^ 3)⁻¹ * s.T := by rw [h3, mul_inv, mul_assoc, inv_mul_cancel₀ hT0Impl.ne', mul_one]
    calc s.τ ≤ (s.e / s.T) ^ 4 := s.hPowBound_2
      _ ≤ ((s.T ^ 3)⁻¹) ^ 4 := pow_le_pow_left₀ (div_nonneg s.valuePos.le hT0Impl.le) h1 4
      _ = (s.T ^ 12)⁻¹ := by rw [inv_pow, ← pow_mul]
  have hτ1 : s.τ ≤ 1 := hPowEqBy_322.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))
  have hLeTransIdentity_31 : Q ≤ Q₂ := by
    have : (Q : ℝ) ≤ Q₂ := by nlinarith [s.valuePos_2]
    exact_mod_cast this
  obtain ⟨D, hValuationEqOne, hDi⟩ := isRatLeSqrt (ZMod Q₂) hBX.1
  have hIndepEqIndepIff_4 : Indep B X := (indepIff.1 hBX).2.2
  have hBuImpl : IsUniformLocal B := ExportDependsOnTheory.submoduleSubmoduleHA hBX
  have hXLeExp : IsUniformLocal X := ExportDependsOnTheory.submoduleHASubmodule hBX
  have hXD : Indep X D := hDi.symm.mono (ExportDependsOnTheory.submoduleInjective_2 B X) (ExportDependsOnTheory.submoduleInjectiveSubmodule D)
  have hIndepIdentity_40 : Indep B (pairVariables X D) := (Indep.elimInProof hDi hIndepEqIndepIff_4).2.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule B) (fun ω ω' h => by
      simp only [pairVariables, Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩)
  have hNormLeExp : IsUniformLocal fun ω => (B ω, X ω, D ω) :=
    indepIff.2 ⟨hBuImpl, indepIff.2 ⟨hXLeExp, hValuationEqOne, hXD⟩, hIndepIdentity_40⟩
  set V : MixedSampleSpace → ZMod Q := mvPolynomialPolynomial_2 B (lieLeNorm X) with hVdef
  have hHcone_2 : IsDeterminedBy V (pairVariables B X) :=
    ExportDependsOnTheory.dependsOnGt (pairVariables B X) (fun p : ZMod Q × ZMod q => p.1 + ((p.2.val : ℤ) : ZMod Q))
  have hOneIdentity_15 : IsUniformLocal V := ExportDependsOnTheory.submoduleSubmoduleHA (hBX.addGt (fun x : ZMod q => ((x.val : ℤ) : ZMod Q)))
  have hVD : Indep V D := hDi.symm.mono hHcone_2 (ExportDependsOnTheory.submoduleInjectiveSubmodule D)
  set ι : ZMod Q → ZMod Q₂ := fun b => ((b.val : ℕ) : ZMod Q₂) with hι
  set V₃ : MixedSampleSpace → ZMod Q₂ := fun ω => D ω + ι (V ω) with hV₃
  have hIndepIdentity_120 : IsUniformLocal V₃ := (Indep.mvPolynomialDvdAeval hValuationEqOne hVD.symm (fun v => Equiv.addRight (ι v))).1
  set B'' : MixedSampleSpace → ZMod Q₂ := fun ω => D ω + ι (B ω) with locB
  set V₂ : MixedSampleSpace → ZMod Q₂ := mvPolynomialPolynomial_2 B'' (lieLeNorm X) with hV₂
  have hByIdentity_313 : IsUniformLocal V₂ := by
    have h := (Indep.mvPolynomialDvdAeval hValuationEqOne hDi
      (fun p : ZMod Q × ZMod q => Equiv.addRight (ι p.1 + ((p.2.val : ℤ) : ZMod Q₂)))).1
    have heq : V₂ = fun ω => (Equiv.addRight (ι (B ω) + (((X ω).val : ℤ) : ZMod Q₂))) (D ω) := by
      funext ω
      simp only [hV₂, locB, mvPolynomialPolynomial_2, lieLeNorm, Equiv.coe_addRight]
      ring
    rw [heq]
    exact h
  have hcast : ∀ n : ℕ, n < Q₂ → ((n : ZMod Q₂)).val = n := fun n hn => by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn]
  have hunit := MatrixDimDimData.distLeMul_10 w J₂ J' (submoduleInProof_35 := 1) le_rfl (fun P _ => Nat.coprime_one_left P) hValuationEqOne.1
    (by
      show (Fintype.card (ZMod Q₂) : ℝ) ≤ Real.exp (4 * s.T)
      rw [ZMod.card]
      calc (Q₂ : ℝ) = Real.exp (Real.log Q₂) := (Real.exp_log hCastPosIdentity_3).symm
        _ ≤ Real.exp (4 * s.T) := Real.exp_le_exp.2 (by linarith))
    hOneIdentity_15 hVD (fun d : ZMod Q₂ => ((d.val : ℕ) : ℤ)) hIndepIdentity_120 (by
      refine (ZeroFreeHalfPlane.MulModMulRightOfPredOrTheory.unfoldMeasureRealMonoLe_4 (B := fun ω => Q₂ - Q ≤ (D ω).val) fun ω h => ?_).trans ?_
      · by_contra hlt
        push_neg at hlt
        apply h
        have hVl : (V ω).val < Q := ZMod.val_lt _
        have hHcastIdentity : (ι (V ω)).val = (V ω).val := hcast _ (by omega)
        have haddImpl : (D ω + ι (V ω)).val = (D ω).val + (V ω).val := by
          rw [ZMod.val_add_of_lt (by rw [hHcastIdentity]; omega), hHcastIdentity]
        have key : (((D ω + ι (V ω)).val : ℕ) : ℤ) = (((D ω).val : ℕ) : ℤ) + ((1 : ℕ) : ℤ) * (((V ω).val : ℕ) : ℤ) := by
          rw [haddImpl]; push_cast; ring
        exact key
      · refine (ZeroFreeHalfPlane.MulModMulRightOfPredOrTheory.subBound_8 hValuationEqOne (Q₂ - Q)).trans ?_
        rw [Nat.sub_sub_self hLeTransIdentity_31]
        show (Q : ℝ) / Q₂ ≤ s.τ / 4
        rw [div_le_div_iff₀ hCastPosIdentity_3 (by norm_num)]
        linarith)
  rw [hJ'] at hunit
  have hInrGt_2 : eventProbability (fun ω => lieLeNorm V₃ ω ≠ lieLeNorm V₂ ω) ≤ (q : ℝ) / Q := by
    refine (ZeroFreeHalfPlane.MulModMulRightOfPredOrTheory.unfoldMeasureRealMonoLe_4 (B := fun ω => Q - q ≤ (B ω).val) fun ω h => ?_).trans ?_
    · by_contra hlt
      push_neg at hlt
      apply h
      have hExpLeMul_4 : (X ω).val < q := ZMod.val_lt _
      have hx : ((((X ω).val : ℤ) : ZMod Q)).val = (X ω).val := by
        rw [Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hV : (V ω).val = (B ω).val + (X ω).val := by
        show (B ω + (((X ω).val : ℤ) : ZMod Q)).val = _
        rw [ZMod.val_add_of_lt (by rw [hx]; omega), hx]
      have h32 : V₃ ω = V₂ ω := by
        show D ω + ι (V ω) = D ω + ι (B ω) + (((X ω).val : ℤ) : ZMod Q₂)
        simp only [hι, hV, Nat.cast_add, Int.cast_natCast]
        ring
      show (((V₃ ω).val : ℕ) : ℤ) = (((V₂ ω).val : ℕ) : ℤ)
      rw [h32]
    · refine (ZeroFreeHalfPlane.MulModMulRightOfPredOrTheory.subBound_8 hBuImpl (Q - q)).trans ?_
      rw [Nat.sub_sub_self hqQ]
  have hPowEqTransEq : (q : ℝ) / Q ≤ (s.T ^ 10)⁻¹ := by
    rw [div_le_iff₀ hAevalGtElim]
    have hExpBound_10 : 0 < s.T ^ 10 := by positivity
    calc (q : ℝ) = (s.T ^ 10)⁻¹ * (q * s.T ^ 10) := by
          rw [mul_comm (q : ℝ), ← mul_assoc, inv_mul_cancel₀ hExpBound_10.ne', one_mul]
      _ ≤ (s.T ^ 10)⁻¹ * Q := mul_le_mul_of_nonneg_left hQ (by positivity)
  have hPowEqBy_195 : (q : ℝ) / Q ≤ 1 / 4 := by
    have h4 : (4 : ℝ) ≤ s.T ^ 10 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    exact hPowEqTransEq.trans (by rw [one_div]; exact inv_anti₀ (by norm_num) h4)
  have hCardEqBy := ZeroFreeHalfPlane.PairMemDomUpperData.AtTopMeasureCondition.distLeAdd_3 w J₂ J₂ hIndepIdentity_120 hByIdentity_313 hPowEqBy_195 hInrGt_2
  have hd : dist (J.Y V ⊞₂ entropyFiltration w.A.toGaussianGeometry D) (J₂.Y V₂ ⊞₂ entropyFiltration w.A.toGaussianGeometry D) ≤
      50 * ((4 * s.T) ^ (k + 1))⁻¹ + (20 * ((4 * s.T) ^ (k + 1))⁻¹ +
        20 * binEntropyBound (2 * ((q : ℝ) / Q) + 2 * s.τ) (4 * s.T)) := by
    have h2 : dist (J₂.Y V₃ ⊞₂ entropyFiltration w.A.toGaussianGeometry D) (J₂.Y V₂ ⊞₂ entropyFiltration w.A.toGaussianGeometry D) ≤
        dist (J₂.Y V₃) (J₂.Y V₂) := by
      have := distBound (J₂.Y V₃) (entropyFiltration w.A.toGaussianGeometry D) (J₂.Y V₂) (entropyFiltration w.A.toGaussianGeometry D)
      simpa using this
    calc dist (J.Y V ⊞₂ entropyFiltration w.A.toGaussianGeometry D) (J₂.Y V₂ ⊞₂ entropyFiltration w.A.toGaussianGeometry D)
        ≤ dist (J.Y V ⊞₂ entropyFiltration w.A.toGaussianGeometry D) (J₂.Y V₃ ⊞₂ entropyFiltration w.A.toGaussianGeometry D) +
          dist (J₂.Y V₃ ⊞₂ entropyFiltration w.A.toGaussianGeometry D) (J₂.Y V₂ ⊞₂ entropyFiltration w.A.toGaussianGeometry D) := dist_triangle _ _ _
      _ ≤ _ := add_le_add (by rw [dist_comm]; exact hunit) (h2.trans hCardEqBy)
  have ha0 : (J.Y V).firstMoment = 0 := J.mean V hOneIdentity_15
  have hfaImpl : IsFixedByStabilizer (pairVariables B X) (J.Y V) := IsFixedByStabilizer.mono (J.fix V hOneIdentity_15) hHcone_2
  have hLeTransIdentity_85 : (J₂.Y V₂).firstMoment = 0 := J₂.mean V₂ hByIdentity_313
  have hSubmoduleMatrixGtAdd : IsFixedByStabilizer (pairVariables (fun ω => D ω + ι (B ω)) X) (J₂.Y V₂) :=
    IsFixedByStabilizer.mono (J₂.fix V₂ hByIdentity_313)
      (ExportDependsOnTheory.dependsOnGt (pairVariables B'' X) (fun p : ZMod Q₂ × ZMod q => p.1 + ((p.2.val : ℤ) : ZMod Q₂)))
  have hBInProof_6 := (MatrixDimDimData.distLeSqrt_3 w.A hNormLeExp ι ha0 hfaImpl hLeTransIdentity_85 hSubmoduleMatrixGtAdd hd hip).2.2
  have hH : H B = Real.log Q := by rw [hBuImpl.H, ZMod.card]
  rw [hH] at hBInProof_6
  exact hBInProof_6

theorem zModLeMul_4 (hS : NeZeroMeasurableConditionCondition) :
    ∃ c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (s : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      UltrafilterTendstoTendstoCharZero c s g q₀ l L m a q →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * s.T ^ 10 ≤ Q → Real.log Q ≤ s.T / 2 →
      ∀ (J : w.AtTopMeasureCondition s Q a) (B : MixedSampleSpace → ZMod Q) (X : MixedSampleSpace → ZMod q), IsUniformLocal (pairVariables B X) →
        dist (J.Y (mvPolynomialPolynomial_2 B (lieLeNorm X)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B)
          (projFixedByStabilizer X (J.Y (mvPolynomialPolynomial_2 B (lieLeNorm X)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B) ⊞₂ entropyFiltration w.A.toGaussianGeometry B) ≤ (4 * s.T)⁻¹ := by
  obtain ⟨c, hc⟩ := zModLePow_6 hS 4 5
  refine ⟨c + 2, ?_⟩
  intro w s g q₀ l L m a q _ hsetImpl Q _ hQ hLogLePow_12 J B X hBX
  refine (hc w s g q₀ l L m a q (hsetImpl.mono (by omega)) Q hQ hLogLePow_12 J B X hBX).trans ?_
  obtain ⟨⟨⟨he2Impl, -⟩, -⟩, -⟩ := hsetImpl.mono (show 2 ≤ c + 2 by omega)
  have hT := s.tEqLeSelfPowLe
  have hT0Impl : 0 < s.T := by linarith
  have hAevalGtElim : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hPowEqBy_322 : s.τ ≤ (s.T ^ 12)⁻¹ := by
    have h1 : s.e / s.T ≤ (s.T ^ 3)⁻¹ := by
      rw [div_le_iff₀ hT0Impl]
      have h3 : s.T ^ 3 = s.T ^ 2 * s.T := by ring
      calc s.e ≤ (s.T ^ 2)⁻¹ := he2Impl
        _ = (s.T ^ 3)⁻¹ * s.T := by rw [h3, mul_inv, mul_assoc, inv_mul_cancel₀ hT0Impl.ne', mul_one]
    calc s.τ ≤ (s.e / s.T) ^ 4 := s.hPowBound_2
      _ ≤ ((s.T ^ 3)⁻¹) ^ 4 := pow_le_pow_left₀ (div_nonneg s.valuePos.le hT0Impl.le) h1 4
      _ = (s.T ^ 12)⁻¹ := by rw [inv_pow, ← pow_mul]
  have hPowEqTransEq : (q : ℝ) / Q ≤ (s.T ^ 10)⁻¹ := by
    rw [div_le_iff₀ hAevalGtElim]
    have hExpBound_10 : 0 < s.T ^ 10 := by positivity
    calc (q : ℝ) = (s.T ^ 10)⁻¹ * (q * s.T ^ 10) := by
          rw [mul_comm (q : ℝ), ← mul_assoc, inv_mul_cancel₀ hExpBound_10.ne', one_mul]
      _ ≤ (s.T ^ 10)⁻¹ * Q := mul_le_mul_of_nonneg_left hQ (by positivity)
  have hQ1Impl : (1 : ℝ) ≤ Q := by exact_mod_cast NeZero.one_le
  exact NegMulLogDefHe'0Theory.addLeMul_23 hT (by positivity) hPowEqTransEq s.valuePos_2.le hPowEqBy_322 (by positivity) le_rfl le_rfl
    (Real.log_nonneg hQ1Impl) (by linarith)

theorem zModLePow_9 (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (s : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      UltrafilterTendstoTendstoCharZero c s g q₀ l L m a q →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * s.T ^ c ≤ Q → Real.log Q ≤ s.T / 2 →
      ∀ (J : w.AtTopMeasureCondition s Q a) (B : MixedSampleSpace → ZMod Q) (X : MixedSampleSpace → ZMod q), IsUniformLocal (pairVariables B X) →
        dist (J.Y (mvPolynomialPolynomial_2 B (lieLeNorm X)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B)
          (projFixedByStabilizer X (J.Y (mvPolynomialPolynomial_2 B (lieLeNorm X)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B) ⊞₂ entropyFiltration w.A.toGaussianGeometry B) ≤ (s.T ^ c₁)⁻¹ := by
  obtain ⟨c, hc⟩ := zModLePow_6 hS (2 * c₁ + 2) (2 * c₁ + 2)
  refine ⟨c + 8 * c₁ + 10, ?_⟩
  intro w s g q₀ l L m a q _ hsetImpl Q _ hQ hLogLePow_12 J B X hBX
  have hT := s.tEqLeSelfPowLe
  have hT0Impl : 0 < s.T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ s.T := by linarith
  have hAevalGtElim : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hQj : (q : ℝ) * s.T ^ (8 * c₁ + 10) ≤ Q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof (by omega)) (by positivity)) hQ
  have hAevalNeZero_4 : (q : ℝ) * s.T ^ 10 ≤ Q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof (by omega)) (by positivity)) hQ
  refine (hc w s g q₀ l L m a q (hsetImpl.mono (by omega)) Q hAevalNeZero_4 hLogLePow_12 J B X hBX).trans ?_
  obtain ⟨⟨⟨heC, -⟩, -⟩, -⟩ := hsetImpl.mono (show 8 * c₁ + 10 ≤ c + 8 * c₁ + 10 by omega)
  have hτ : s.τ ≤ (s.T ^ (8 * c₁ + 10))⁻¹ := by
    have he0 := s.valuePos
    have h1 : s.e / s.T ≤ s.e := div_le_self he0.le coefficientNormInProof
    have he1 : s.e ≤ 1 := s.addLeLog.trans (by rw [div_le_one hT0Impl]; exact coefficientNormInProof)
    have h2 : (s.e / s.T) ^ 4 ≤ s.e / s.T :=
      pow_le_of_le_one (by positivity) (h1.trans he1) (by norm_num)
    exact s.hPowBound_2.trans (h2.trans (h1.trans heC))
  have hPowEqTransEq : (q : ℝ) / Q ≤ (s.T ^ (8 * c₁ + 10))⁻¹ := by
    rw [div_le_iff₀ hAevalGtElim]
    have hTj : 0 < s.T ^ (8 * c₁ + 10) := by positivity
    calc (q : ℝ) = (s.T ^ (8 * c₁ + 10))⁻¹ * (q * s.T ^ (8 * c₁ + 10)) := by
          rw [mul_comm (q : ℝ), ← mul_assoc, inv_mul_cancel₀ hTj.ne', one_mul]
      _ ≤ (s.T ^ (8 * c₁ + 10))⁻¹ * Q := mul_le_mul_of_nonneg_left hQj (by positivity)
  have hQ1Impl : (1 : ℝ) ≤ Q := by exact_mod_cast NeZero.one_le
  exact NegMulLogDefHe'0Theory.addLePow_63 c₁ hT (by positivity) hPowEqTransEq s.valuePos_2.le hτ (by positivity) le_rfl le_rfl
    (Real.log_nonneg hQ1Impl) (by linarith)

end ArtinLSeries.InvAntiPowLeOfLeOneTheory

module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.UniformVariables.DistLeAdd
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.MatrixMaxBound
public import P.GaloisPrimeEstimates.TruncatedTowers.MulBound2
public import P.GaloisPrimeEstimates.ResidueCoordinates.ZModBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData}

theorem existsOneDivInvAnti (hT : TendstoNhdsCondition sc) {q : ℕ} [NeZero q] (hLogLePow_13 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ)) {a : ℕ → ℝ → ℝ≥0}
    (J : w.AtTopMeasureCondition sc q a) : ∃ ζ : NeZeroFamZModCellData w sc q a, ζ.toFamImpl = J.toNeZeroSubmoduleZModDigitsData.toFamImpl ∧ NeZeroSubmoduleZModData ζ := by
  obtain ⟨-, -, hE2Nonneg⟩ := hT
  have hTBound_2 := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = sc.T⁻¹ := ⟨_, rfl⟩
  have ht0Impl : 0 < t := by rw [ht]; positivity
  have ht1Impl : t ≤ 1 / 100 := by rw [ht, one_div]; exact inv_anti₀ (by norm_num) hTBound_2
  have htT : t * sc.T = 1 := by rw [ht, inv_mul_cancel₀ hT0Impl.ne']
  have honeImpl : 1 / sc.T = t := by rw [ht, one_div]
  have he : sc.e ≤ t ^ 20 := by
    have h : sc.T ^ (-20 : ℝ) = t ^ 20 := by
      rw [Real.rpow_neg hT0Impl.le, ht, inv_pow, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [← h]; exact hE2Nonneg
  have memComplSingletonIff : t ^ 20 ≤ t ^ 2 := pow_le_pow_of_le_one ht0Impl.le (by linarith) (by norm_num)
  have memComplSingletonIff_6 : t ^ 19 ≤ t ^ 2 := pow_le_pow_of_le_one ht0Impl.le (by linarith) (by norm_num)
  have hEBound : 100 * sc.e * sc.T ≤ 1 / sc.T := by
    have h1 : 100 * sc.e * sc.T ≤ 100 * t ^ 20 * sc.T :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) hT0Impl.le
    have h2 : 100 * t ^ 20 * sc.T = 100 * t ^ 19 := by
      rw [show 100 * t ^ 20 * sc.T = 100 * t ^ 19 * (t * sc.T) by ring, htT, mul_one]
    rw [honeImpl]
    nlinarith
  refine ⟨{ toFamImpl := J.toNeZeroSubmoduleZModDigitsData.toFamImpl, cell := ?_ }, rfl, ⟨fun X hX => ?_, fun X hX => ?_, fun X hX => ?_⟩⟩
  · intro Q _ hQ hLogLePow_12 J' B X hBX
    have hHBXIdentity : IsUniformLocal (pairVariables B X) := hBX
    obtain ⟨hBuImpl, hXLeExp, hIndepEqIndepIff_4⟩ := indepIff.1 hHBXIdentity
    have hOneIdentity_15 : IsUniformLocal (mvPolynomialPolynomial_2 B (lieLeNorm X)) :=
      ExportDependsOnTheory.submoduleSubmoduleHA (hHBXIdentity.addGt (fun x : ZMod q => ((x.val : ℤ) : ZMod Q)))
    have hAevalGtElim : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    have hPowEqBy_434 : (q : ℝ) / Q ≤ t ^ 10 := by
      rw [div_le_iff₀ hAevalGtElim]
      have h10Impl : t ^ 10 * sc.T ^ 10 = 1 := by rw [← mul_pow, htT, one_pow]
      calc (q : ℝ) = t ^ 10 * ((q : ℝ) * sc.T ^ 10) := by rw [mul_left_comm, h10Impl, mul_one]
        _ ≤ t ^ 10 * Q := mul_le_mul_of_nonneg_left hQ (by positivity)
    have hqQ : q ≤ Q := by
      have h1 : (q : ℝ) ≤ q * sc.T ^ 10 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
      exact_mod_cast h1.trans hQ
    have hInrGt_2 : eventProbability (fun o => lieLeNorm (mvPolynomialPolynomial_2 B (lieLeNorm X)) o ≠ (fun b : ZMod Q => ((b.val : ℕ) : ℤ)) (B o) + lieLeNorm X o) ≤
        (q : ℝ) / Q := by
      refine (ZeroFreeHalfPlane.MulModMulRightOfPredOrTheory.unfoldMeasureRealMonoLe_4 (B := fun ω => Q - q ≤ (B ω).val) fun ω h => ?_).trans ?_
      · by_contra hlt
        push_neg at hlt
        apply h
        have hExpLeMul_4 : (X ω).val < q := ZMod.val_lt _
        have hx : ((((X ω).val : ℤ) : ZMod Q)).val = (X ω).val := by
          rw [Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        have hV : (mvPolynomialPolynomial_2 B (lieLeNorm X) ω).val = (B ω).val + (X ω).val := by
          show (B ω + (((X ω).val : ℤ) : ZMod Q)).val = _
          rw [ZMod.val_add_of_lt (by rw [hx]; omega), hx]
        show (((mvPolynomialPolynomial_2 B (lieLeNorm X) ω).val : ℕ) : ℤ) = (((B ω).val : ℕ) : ℤ) + (((X ω).val : ℕ) : ℤ)
        rw [hV]
        push_cast
        ring
      · refine (ZeroFreeHalfPlane.MulModMulRightOfPredOrTheory.subBound_8 hBuImpl (Q - q)).trans ?_
        rw [Nat.sub_sub_self hqQ]
    have hcard : (Fintype.card (ZMod Q) : ℝ) ≤ Real.exp sc.T := by
      rw [ZMod.card]
      calc (Q : ℝ) = Real.exp (Real.log Q) := (Real.exp_log hAevalGtElim).symm
        _ ≤ Real.exp sc.T := Real.exp_le_exp.2 (by linarith)
    have het : sc.e / sc.T ≤ t ^ 2 := by
      rw [div_eq_mul_inv, ← ht, sq]
      exact mul_le_mul_of_nonneg_right (he.trans (pow_le_of_le_one ht0Impl.le (by linarith) (by norm_num))) ht0Impl.le
    have hPowEqBy_26 : sc.τ ≤ t ^ 8 := by
      refine sc.hPowBound_2.trans ?_
      calc (sc.e / sc.T) ^ 4 ≤ (t ^ 2) ^ 4 := pow_le_pow_left₀ (div_nonneg sc.valuePos.le hT0Impl.le) het 4
        _ = t ^ 8 := by ring
    have h10Impl : t ^ 10 ≤ t ^ 8 := pow_le_pow_of_le_one ht0Impl.le (by linarith) (by norm_num)
    have h8Impl : t ^ 8 ≤ t ^ 2 := pow_le_pow_of_le_one ht0Impl.le (by linarith) (by norm_num)
    have hx0 : 0 ≤ (q : ℝ) / Q + sc.τ := add_nonneg (by positivity) sc.valuePos_2.le
    have hSubalgebraEqPowNonneg : (q : ℝ) / Q + sc.τ ≤ 2 * t ^ 8 := by linarith
    have ht2Impl : t ^ 2 ≤ t := by nlinarith
    have isSymmInProof_32 : (q : ℝ) / Q + sc.τ ≤ 1 / 2 := by linarith
    have hd := HconeLeOneTheory.distLeAdd_26 w J' J hBuImpl.1 hcard hXLeExp hIndepEqIndepIff_4.symm
      (fun b : ZMod Q => ((b.val : ℕ) : ℤ)) hOneIdentity_15 isSymmInProof_32 hInrGt_2
    have hsx : √((q : ℝ) / Q + sc.τ) ≤ t := by
      have hByIdentity_183 : 2 * t ^ 8 ≤ t ^ 2 := by
        have h6Impl : t ^ 6 ≤ 1 / 100 := (pow_le_of_le_one ht0Impl.le (by linarith) (by norm_num)).trans ht1Impl
        have hLamEqMulNonneg_4 : t ^ 8 = t ^ 2 * t ^ 6 := by ring
        rw [hLamEqMulNonneg_4]
        nlinarith [sq_nonneg t]
      rw [← Real.sqrt_sq ht0Impl.le]
      exact Real.sqrt_le_sqrt (by linarith)
    have hxTImpl : ((q : ℝ) / Q + sc.τ) * sc.T ≤ √((q : ℝ) / Q + sc.τ) := by
      have hs : √((q : ℝ) / Q + sc.τ) * sc.T ≤ 1 := by
        rw [← htT]; exact mul_le_mul_of_nonneg_right hsx hT0Impl.le
      calc ((q : ℝ) / Q + sc.τ) * sc.T = √((q : ℝ) / Q + sc.τ) * (√((q : ℝ) / Q + sc.τ) * sc.T) := by
            rw [← mul_assoc, Real.mul_self_sqrt hx0]
        _ ≤ √((q : ℝ) / Q + sc.τ) * 1 := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
        _ = √((q : ℝ) / Q + sc.τ) := mul_one _
    have hf := mulBoundInProof_9 hx0 (sq_nonneg t) isSymmInProof_32 (by rw [← pow_mul]; exact hSubalgebraEqPowNonneg) hxTImpl
    have hfin : dist (J'.Y (mvPolynomialPolynomial_2 B (lieLeNorm X)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B) (J.Y X ⊞₂ entropyFiltration w.A.toGaussianGeometry B) ≤ 1 / sc.T := by
      rw [honeImpl]
      nlinarith
    exact hfin
  · exact (J.rangeIoiLeMul w hX).trans hEBound
  · exact (J.matrixMaxBound w hX).trans hEBound
  · obtain ⟨y, hy, hd⟩ := J.approx X hX
    exact ⟨y, hy, hd.trans sc.addLeLog⟩

end ArtinLSeries.ResidueFamilyEstimates

module

public import P.ResidueBoxProfiles.ShiftedFamilyCores.CorePrimes

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ShiftedCoefficientFamilies.DivLeDivIffNeZeroTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations ArtinLSeries.ShiftedCoefficientFamilies ArtinLSeries.ShiftedCoefficientFamilies.SysCoreTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

set_option maxHeartbeats 800000 in
theorem distGt_10 {sc : UltrafilterTendstoAtTopRepData} (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) {x x' : w.A.M.F}
    (hx : w.IsHomogeneousSubalgebraCondition x (2 * sc.T ^ (1 / 100 : ℝ) * sc.G) ((2 * sc.T ^ (1 / 100 : ℝ) * sc.G) ^ 9 / 10 ^ 9) (2 / sc.T))
    (hx' : w.IsHomogeneousSubalgebraCondition x' (2 * sc.T ^ (1 / 100 : ℝ) * sc.G) ((2 * sc.T ^ (1 / 100 : ℝ) * sc.G) ^ 9 / 10 ^ 9) (2 / sc.T)) :
    sc.ω.EvalGtNcardCondition (ResidueFamilyEstimates.oneInProof sc 5 / 4) fun P => dist x x' ≤ dist (w.A.reduceFiltration P x) (w.A.reduceFiltration P x') + 2 * ResidueFamilyEstimates.oneInProof sc 3 := by
  classical
  set T := sc.T with hTdef
  set G := sc.G with hGdef
  set u : ℝ := T ^ (1 / 100 : ℝ) with hu
  set R : ℝ := 2 * u * G with hR
  set B : ℝ := R ^ 9 / 10 ^ 9 with hB
  set e3Impl := ResidueFamilyEstimates.oneInProof sc 3 with rpowDefOfPos_2
  set e5 := ResidueFamilyEstimates.oneInProof sc 5 with rpowDefOfPos_3
  have hTBound_2 : (100 : ℝ) ≤ T := sc.tEqLeSelfPowLe
  have hIndepGt : T ≤ G := sc.maxBound
  have hT0Impl : 0 < T := by linarith
  have hTne : T ≠ 0 := hT0Impl.ne'
  have coefficientNormInProof : 1 ≤ T := by linarith
  have hG0Impl : 0 < G := by linarith
  have hG1Impl : 1 ≤ G := by linarith
  have hu1 : 1 ≤ u := Real.one_le_rpow coefficientNormInProof (by norm_num)
  have logNumberField_3 : u ≤ T := by
    calc u ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = T := Real.rpow_one T
  have hR0Impl : 0 ≤ R := mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hG0Impl.le
  have factorialInProof_189 : R ≤ 2 * G ^ 2 := by
    have h := mul_le_mul_of_nonneg_right (logNumberField_3.trans hIndepGt) hG0Impl.le
    rw [hR]; nlinarith
  set S : ℝ := R + 1 with hS
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have hSneImpl : S ≠ 0 := hS0.ne'
  have hSLeMul : S ≤ 3 * G ^ 2 := by nlinarith
  set δ : ℝ := 1 / T ^ 2 with hδ
  have hValueNonneg : 0 < δ := div_pos one_pos (pow_pos hT0Impl 2)
  have hTBound_4 : δ ≤ 1 / T := by
    rw [hδ, div_le_div_iff₀ (pow_pos hT0Impl 2) hT0Impl]; nlinarith
  have hRS : R + 2 * δ ≤ S := by
    have : 1 / T ≤ 1 / 100 := by
      rw [div_le_div_iff₀ hT0Impl (by norm_num)]; linarith
    linarith
  set L := Real.log T with hL
  have hExpEqAddOneLeExp : T = Real.exp L := (Real.exp_log hT0Impl).symm
  have frameInProof_10 : 5000 ≤ L := by
    have coefficientNormInProof_3 : (10 : ℝ) ^ 5000 ≤ T := hscImpl.1
    have h10Impl : (1 : ℝ) ≤ Real.log 10 := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log 10 := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have h := Real.log_le_log (by positivity) coefficientNormInProof_3
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have hExpIdentity_2 : e3Impl = Real.exp (L * (-(1 / 27))) := by
    rw [rpowDefOfPos_2]
    show sc.T ^ (-((1 / 3 : ℝ) ^ 3)) = _
    rw [Real.rpow_def_of_pos hT0Impl]
    norm_num
    all_goals exact hL.symm
  have hExpIdentity_6 : e5 = Real.exp (L * (-(1 / 243))) := by
    rw [rpowDefOfPos_3]
    show sc.T ^ (-((1 / 3 : ℝ) ^ 5)) = _
    rw [Real.rpow_def_of_pos hT0Impl]
    norm_num
    all_goals exact hL.symm
  have hExpPosIdentity_7 : 0 < e3Impl := by rw [hExpIdentity_2]; exact Real.exp_pos _
  have hBlockTriangularEqMatrix : 1 / T = Real.exp (-L) := by
    rw [Real.exp_neg, ← hExpEqAddOneLeExp, one_div]
  have hByIdentity_796 : 1 / T ≤ e3Impl := by
    rw [hBlockTriangularEqMatrix, hExpIdentity_2]; exact Real.exp_le_exp.2 (by linarith)
  have hDivPosIdentity : 0 < 1 / T := div_pos one_pos hT0Impl
  have hByIdentity_631 : 1 / T ≤ e5 := by
    rw [hBlockTriangularEqMatrix, hExpIdentity_6]; exact Real.exp_le_exp.2 (by linarith)
  have expInProof_148 : 16 / T ≤ e3Impl := by
    have hsplit : Real.exp (L * (-(1 / 27))) = Real.exp (-L) * Real.exp (L * (26 / 27)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hbig : (16 : ℝ) ≤ Real.exp (L * (26 / 27)) := by
      linarith [Real.add_one_le_exp (L * (26 / 27))]
    have h' : 16 / T = Real.exp (-L) * 16 := by rw [div_eq_mul_one_div, hBlockTriangularEqMatrix]; ring
    rw [h', hExpIdentity_2, hsplit]
    exact mul_le_mul_of_nonneg_left hbig (Real.exp_pos _).le
  set K : ℝ := e3Impl ^ 2 / (32 * S) with hK
  have hK0 : 0 < K := div_pos (pow_pos hExpPosIdentity_7 2) (by linarith)
  have logSc : G * T ≤ G / sc.e := by
    rw [le_div_iff₀ sc.valuePos]
    have h1 : sc.e * T ≤ 1 := by
      have := sc.addLeLog
      rw [le_div_iff₀ hT0Impl] at this
      linarith
    nlinarith
  have hPowBound_91 : (G * T) ^ 20 ≤ sc.ω.Λ :=
    (pow_le_pow_left₀ (by positivity) logSc 20).trans sc.hPowBound
  have hValueNonneg_23 : 0 < sc.ω.Λ := lt_of_lt_of_le (by positivity) hPowBound_91
  have hSmoothHypersurfacesEqIdx : (B + B + 2000 * S * (2 * S / δ)) / (K * sc.ω.Λ) ≤ e5 / 4 := by
    rw [div_le_iff₀ (mul_pos hK0 hValueNonneg_23)]
    have hB' : B ≤ 512 * G ^ 18 := by
      have h1 : B ≤ R ^ 9 := div_le_self (pow_nonneg hR0Impl 9) (by norm_num)
      have h2 : R ^ 9 ≤ (2 * G ^ 2) ^ 9 := pow_le_pow_left₀ hR0Impl factorialInProof_189 9
      calc B ≤ _ := h1.trans h2
        _ = 512 * G ^ 18 := by ring
    have hMulEqFieldSimp : 2 * S / δ = 2 * S * T ^ 2 := by rw [hδ]; field_simp
    have hT2Impl : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ hT0Impl.le hIndepGt 2
    have hS2 : S ^ 2 ≤ 9 * G ^ 4 :=
      (pow_le_pow_left₀ hS0.le hSLeMul 2).trans (le_of_eq (by ring))
    have hMap_14 : G ^ 6 ≤ G ^ 18 := pow_le_pow_right₀ hG1Impl (by norm_num)
    have hmid : 2000 * S * (2 * S / δ) ≤ 36000 * G ^ 18 := by
      rw [hMulEqFieldSimp]
      calc 2000 * S * (2 * S * T ^ 2) = 4000 * S ^ 2 * T ^ 2 := by ring
        _ ≤ 4000 * (9 * G ^ 4) * G ^ 2 := by gcongr
        _ = 36000 * G ^ 6 := by ring
        _ ≤ 36000 * G ^ 18 := by gcongr
    have hlowImpl : 10 ^ 5 * G ^ 18 ≤ e5 / 4 * (K * sc.ω.Λ) := by
      have heq : e5 / 4 * (K * sc.ω.Λ) = e5 * e3Impl ^ 2 * sc.ω.Λ / (128 * S) := by
        rw [hK]; field_simp; ring
      rw [heq, le_div_iff₀ (by linarith)]
      have hPowEqPowLePowLeft_7 : (384 * 10 ^ 5 : ℝ) ≤ T ^ 17 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hTBound_2 17)
      have hPowEqPowLePowLeft_2 : 0 ≤ G ^ 20 := by positivity
      calc 10 ^ 5 * G ^ 18 * (128 * S) ≤ 10 ^ 5 * G ^ 18 * (128 * (3 * G ^ 2)) := by gcongr
        _ = (384 * 10 ^ 5) * G ^ 20 := by ring
        _ ≤ T ^ 17 * G ^ 20 := mul_le_mul_of_nonneg_right hPowEqPowLePowLeft_7 hPowEqPowLePowLeft_2
        _ = (1 / T) * (1 / T) ^ 2 * (G * T) ^ 20 := by field_simp
        _ ≤ e5 * e3Impl ^ 2 * sc.ω.Λ := by
          have h1 : (1 / T) * (1 / T) ^ 2 ≤ e5 * e3Impl ^ 2 :=
            mul_le_mul hByIdentity_631 (pow_le_pow_left₀ hDivPosIdentity.le hByIdentity_796 2) (by positivity)
              (hDivPosIdentity.le.trans hByIdentity_631)
          exact mul_le_mul h1 hPowBound_91 (by positivity) (mul_nonneg (hDivPosIdentity.le.trans hByIdentity_631) (sq_nonneg _))
    have hPowIdentity_570 : 0 ≤ G ^ 18 := by positivity
    linarith
  obtain ⟨y, z, hy, hz, -, -, -, hDepGtIdentity⟩ := w.cardPos_3 hx hx' hValueNonneg hRS hRS
  refine (hDepGtIdentity sc.ω K hK0).mono sc.ω hSmoothHypersurfacesEqIdx fun P _ hP => ?_
  obtain ⟨-, hP2⟩ := hP
  have hMulEqFieldSimp_13 : 8 * S * K = (e3Impl / 2) ^ 2 := by rw [hK]; field_simp; ring
  rw [hMulEqFieldSimp_13] at hP2
  have hd0Impl : 0 ≤ dist y z := dist_nonneg
  have ha0 : 0 ≤ dist (w.A.reduceFiltration P y) (w.A.reduceFiltration P z) := dist_nonneg
  have hc0 : 0 ≤ e3Impl / 2 := by linarith
  have hsq : dist y z ^ 2 ≤ (dist (w.A.reduceFiltration P y) (w.A.reduceFiltration P z) + e3Impl / 2) ^ 2 := by
    nlinarith [mul_nonneg ha0 hc0]
  have hyz : dist y z ≤ dist (w.A.reduceFiltration P y) (w.A.reduceFiltration P z) + e3Impl / 2 := by
    by_contra hcon
    push_neg at hcon
    have h := mul_self_lt_mul_self (add_nonneg ha0 hc0) hcon
    rw [← sq, ← sq] at h
    linarith
  have hr1 := w.distBound_9 P y x
  have hr2Impl := w.distBound_9 P z x'
  have h4 := dist_triangle4 x y z x'
  have hMulEqHsize := dist_triangle4 (w.A.reduceFiltration P y) (w.A.reduceFiltration P x) (w.A.reduceFiltration P x') (w.A.reduceFiltration P z)
  have c1 : dist x y = dist y x := dist_comm _ _
  have c2 : dist (w.A.reduceFiltration P x') (w.A.reduceFiltration P z) = dist (w.A.reduceFiltration P z) (w.A.reduceFiltration P x') := dist_comm _ _
  have i2Impl : 2 / T = 2 * (1 / T) := by ring
  have powBoundInProof_98 : 16 / T = 16 * (1 / T) := by ring
  linarith

end ArtinLSeries.ShiftedCoefficientFamilies.DivLeDivIffNeZeroTheory

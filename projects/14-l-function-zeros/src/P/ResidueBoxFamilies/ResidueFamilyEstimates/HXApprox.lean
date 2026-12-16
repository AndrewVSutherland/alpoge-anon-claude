module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.LogBound
public import P.GaloisPrimeEstimates.ScaleParameters.DistLeAdd2
public import P.GaloisPrimeEstimates.ScaleParameters.NegLeNegTransLt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates.AddLeftHconeTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData}

theorem leTransPowLePowRightLe (hT : TendstoNhdsCondition sc) : 32 / sc.T ≤ oneInProof sc 1 := by
  have hPowEqLeTrans_2 : (10 : ℝ) ^ 3 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have hLtOfLtOfLeIdentity : 0 < sc.T := lt_of_lt_of_le (by positivity) hPowEqLeTrans_2
  obtain ⟨u, hu⟩ : ∃ u, u = sc.T ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := hu ▸ Real.rpow_pos_of_pos hLtOfLtOfLeIdentity _
  have hValueEqZero_27 : u ≠ 0 := hu0.ne'
  have hTuImpl : sc.T = u ^ 3 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hLtOfLtOfLeIdentity.le]; norm_num
  have hErrBound : oneInProof sc 1 = u⁻¹ := by
    unfold oneInProof; rw [pow_one, Real.rpow_neg hLtOfLtOfLeIdentity.le, ← hu]
  have hCoeffIdentity_3 : 10 ≤ u := by
    by_contra h
    push_neg at h
    have hlt : u ^ 3 < 10 ^ 3 := pow_lt_pow_left₀ h hu0.le (by norm_num)
    rw [hTuImpl] at hPowEqLeTrans_2
    exact (not_le.2 hlt) hPowEqLeTrans_2
  rw [hErrBound, hTuImpl, div_le_iff₀ (by positivity)]
  have h3 : u⁻¹ * u ^ 3 = u ^ 2 := by field_simp
  rw [h3]
  nlinarith

theorem binEntropyLePow_3 {π L x : ℝ} (h0 : 0 ≤ π) (hx : 0 < x) (hx1 : x ≤ 1 / 100) (hπ : π ≤ x ^ 4)
    (hL : π * L ≤ x ^ 2) : Real.binEntropy π + π * L ≤ (2 * x) ^ 2 := by
  have hPowLeX_3 : x ^ 4 ≤ 1 := pow_le_one₀ hx.le (by linarith)
  have hb := binEntropyLePow h0 (by linarith)
  have hr : π ^ ((3 : ℝ) / 4) ≤ x ^ 3 := by
    calc π ^ ((3 : ℝ) / 4) ≤ (x ^ 4) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h0 hπ (by norm_num)
      _ = x ^ 3 := by rw [← Real.rpow_natCast x 4, ← Real.rpow_mul hx.le]; norm_num
  have hx3 : x ^ 3 ≤ x ^ 2 := by
    have := mul_le_mul_of_nonneg_left (by linarith : x ≤ 1) (sq_nonneg x)
    nlinarith
  nlinarith

theorem distBound_302 (hT : TendstoNhdsCondition sc) {q q' : ℕ} [NeZero q] [NeZero q'] {a a' : ℕ → ℝ → ℝ≥0}
    (J : w.AtTopMeasureCondition sc q a) (J' : w.AtTopMeasureCondition sc q' a') (ha : ∀ m μ, a m μ ≤ a' m μ) {X : MixedSampleSpace → ZMod q}
    {Y' : MixedSampleSpace → ZMod q'} (hXY : IsUniformLocal (pairVariables X Y')) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q) :
    dist (J.Y (mvPolynomialPolynomial_2 X (lieLeNorm Y')) ⊞₂ J'.Y Y') (J.Y X ⊞₂ J'.Y Y') ≤ oneInProof sc 1 := by
  obtain ⟨hX, hY, hIndepIff⟩ := indepIff.1 hXY
  have hX' : IsUniformLocal (mvPolynomialPolynomial_2 X (lieLeNorm Y')) :=
    (Indep.mvPolynomialDvdAeval hX hIndepIff fun c => Equiv.addRight (((c.val : ℕ) : ℤ) : ZMod q)).1
  have hτ : 0 < sc.τ := sc.valuePos_2
  have hPowEqLeTrans_2 : (10 : ℝ) ^ 3 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have he : 0 < sc.e := sc.valuePos
  have he1 : sc.e ≤ 1 / 100 := sc.oneDivLeOneDivOfLeLe
  have hq0Impl : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hConstantCoeffEqZero_2 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have hcoordEach_2 : (0 : ℝ) < sc.T ^ 4 := by positivity
  have hqqImpl : (q' : ℝ) / q ≤ (sc.T ^ 4)⁻¹ := by
    rw [div_le_iff₀ hq0Impl, inv_mul_eq_div, le_div_iff₀ hcoordEach_2]; exact hq
  have hPowEqBy_311 : sc.τ ≤ (sc.T ^ 4)⁻¹ := by
    have h1 : sc.τ ≤ sc.e ^ 4 / sc.T ^ 4 := by rw [← div_pow]; exact sc.hPowBound_2
    have h2 : sc.e ^ 4 ≤ 1 := pow_le_one₀ he.le (by linarith)
    calc sc.τ ≤ sc.e ^ 4 / sc.T ^ 4 := h1
      _ ≤ 1 / sc.T ^ 4 := by gcongr
      _ = (sc.T ^ 4)⁻¹ := one_div _
  have hDivPosIdentity : 0 ≤ (sc.T ^ 4)⁻¹ := inv_nonneg.2 hcoordEach_2.le
  obtain ⟨τ₀, isSymmInProof_32⟩ : ∃ τ₀ : ℝ, τ₀ = sc.τ / 10 + (sc.τ / 10 + sc.τ / 10 + (sc.T ^ 4)⁻¹) := ⟨_, rfl⟩
  have hValueNonneg_50 : 0 ≤ τ₀ := by rw [isSymmInProof_32]; positivity
  have hPowBound_128 : τ₀ ≤ 2 * (sc.T ^ 4)⁻¹ := by rw [isSymmInProof_32]; linarith
  have hBlockTriangularEqMatrix : (sc.T ^ 4)⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (le_trans hTBound_2 (le_self_pow₀ (by linarith) (by norm_num)))
  have hHX_2 : τ₀ ≤ 1 / 2 := by linarith
  have hCardEqBy : binEntropyBound τ₀ sc.T ≤ 4 / sc.T := by
    have hx : (0 : ℝ) < 2 / sc.T := by positivity
    have hx1 : 2 / sc.T ≤ 1 / 100 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hPowLeX_3 : (2 / sc.T) ^ 4 = 16 * (sc.T ^ 4)⁻¹ := by rw [div_pow, div_eq_mul_inv]; norm_num
    have h4 : τ₀ * sc.T ^ 4 ≤ 2 := by
      have := mul_le_mul_of_nonneg_right hPowBound_128 hcoordEach_2.le
      rwa [mul_assoc, inv_mul_cancel₀ hcoordEach_2.ne', mul_one] at this
    have hL : τ₀ * sc.T ≤ (2 / sc.T) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      have h5 : τ₀ * sc.T ^ 3 ≤ τ₀ * sc.T ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) hValueNonneg_50
      have e1 : τ₀ * sc.T * sc.T ^ 2 = τ₀ * sc.T ^ 3 := by ring
      rw [e1]; linarith
    have hb := binEntropyLePow_3 hValueNonneg_50 hx hx1 (by rw [hPowLeX_3]; linarith) hL
    unfold binEntropyBound
    rw [show 4 / sc.T = √((2 * (2 / sc.T)) ^ 2) by rw [Real.sqrt_sq (by positivity)]; ring]
    exact Real.sqrt_le_sqrt hb
  have hDepGtIdentity : sc.ω.EvalGtNcardCondition (1 / 2) fun P =>
      dist (w.A.reduceFiltration P (J.Y (mvPolynomialPolynomial_2 X (lieLeNorm Y'))) ⊞₂ w.A.reduceFiltration P (J'.Y Y'))
        (w.A.reduceFiltration P (J.Y X) ⊞₂ w.A.reduceFiltration P (J'.Y Y')) ≤ 4 * sc.e + 4 * binEntropyBound τ₀ sc.T := by
    have n₁ : sc.ω.EvalGtNcardCondition sc.e _ := J.names _ hX'
    have n₂ : sc.ω.EvalGtNcardCondition sc.e _ := J.names X hX
    have n₃ : sc.ω.EvalGtNcardCondition sc.e _ := J'.names Y' hY
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω n₁ n₂) n₃)
      (by linarith) ?_
    rintro P hP ⟨⟨h₁, h₂⟩, h₃⟩
    have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.naturalInProof P hP
    have hSumMemRange : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) hPY _
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have hnPImpl : sc.n * Real.log P ≤ sc.T :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 hPY) (Nat.cast_nonneg _)).trans sc.hLogLeT
    obtain ⟨E, hEInProof_18, hEE, hE, hSubmoduleDistinct, hsum⟩ := zModLeSubmodule hXY ((P : ℕ) ^ sc.n)
    obtain ⟨squarefreeInProof_10, hIndepIff_2, hEi⟩ := indepIff.1 hEE
    have hmqImpl : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ hq0Impl]; push_cast; linarith only [hSumMemRange, J.hat]
    have hPowEqBy_2 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q' ≤ sc.τ / 10 := by
      rw [div_le_iff₀ hConstantCoeffEqZero_2]; push_cast; linarith only [hSumMemRange, J'.hat]
    have hAddEqIndep : IsUniformLocal fun ω => E ω + hEInProof_18 ω := (Indep.mvPolynomialDvdAeval hIndepIff_2 hEi.symm fun c => Equiv.addLeft c).1
    obtain ⟨E₁, hCoeffMemExpBound⟩ := J.existsSubmoduleZMod_2 w hX' P hP
    have hpr := ZModCondition_2.integralBoundEqZero hCoeffMemExpBound (⟨hAddEqIndep, hsum⟩ : ZModCondition_2 _ (fun ω => E ω + hEInProof_18 ω) (lieLeNorm (mvPolynomialPolynomial_2 X (lieLeNorm Y'))))
    have hc := w.distLeMul_7 P J.of_applyInProof J.le_one hCoeffMemExpBound.valuationIdentity_2 hAddEqIndep (τ₀ := τ₀)
      (hpr.trans (by rw [isSymmInProof_32]; linarith)) hHX_2 hnPImpl
    have d₁ := h₁ E₁ (ZModCondition_2.mono hCoeffMemExpBound (by linarith))
    have d₂ := h₂ E ⟨squarefreeInProof_10, by linarith⟩
    have d₃ := h₃ hEInProof_18 ⟨hIndepIff_2, by linarith⟩
    have hcone : w.coneImpl P sc.n a (fun ω => E ω + hEInProof_18 ω) ⊞₂ w.coneImpl P sc.n a' hEInProof_18 =
        w.coneImpl P sc.n a E ⊞₂ w.coneImpl P sc.n a' hEInProof_18 := by
      simp only [PairMemDomUpperData.coneImpl, dif_pos h7]
      rw [← (w.core P).coneIdentityMatrixEq, ← (w.core P).coneIdentityMatrixEq]
      congr 1
      have := ZeroFreeHalfPlane.Cone.spanRangeIdentity_4 (w.sys P h7) J.of_applyInProof J'.of_applyInProof 0 (fun m μ _ => by simpa using ha m μ) 1 1 hEE
      simpa using this
    have d₁' : dist (w.A.reduceFiltration P (J.Y (mvPolynomialPolynomial_2 X (lieLeNorm Y')))) (w.coneImpl P sc.n a fun ω => E ω + hEInProof_18 ω) ≤
        sc.e + 4 * binEntropyBound τ₀ sc.T := (dist_triangle _ _ _).trans (add_le_add d₁ hc)
    calc dist (w.A.reduceFiltration P (J.Y (mvPolynomialPolynomial_2 X (lieLeNorm Y'))) ⊞₂ w.A.reduceFiltration P (J'.Y Y'))
          (w.A.reduceFiltration P (J.Y X) ⊞₂ w.A.reduceFiltration P (J'.Y Y'))
        ≤ dist (w.A.reduceFiltration P (J.Y (mvPolynomialPolynomial_2 X (lieLeNorm Y'))) ⊞₂ w.A.reduceFiltration P (J'.Y Y'))
            (w.coneImpl P sc.n a (fun ω => E ω + hEInProof_18 ω) ⊞₂ w.coneImpl P sc.n a' hEInProof_18) +
          dist (w.coneImpl P sc.n a (fun ω => E ω + hEInProof_18 ω) ⊞₂ w.coneImpl P sc.n a' hEInProof_18)
            (w.A.reduceFiltration P (J.Y X) ⊞₂ w.A.reduceFiltration P (J'.Y Y')) := dist_triangle _ _ _
      _ ≤ ((sc.e + 4 * binEntropyBound τ₀ sc.T) + sc.e) + (sc.e + sc.e) := by
          refine add_le_add (le_trans (distBound _ _ _ _) (add_le_add d₁' d₃)) ?_
          rw [hcone]
          refine le_trans (distBound _ _ _ _) ?_
          rw [dist_comm (w.coneImpl P sc.n a E), dist_comm (w.coneImpl P sc.n a' hEInProof_18)]
          exact add_le_add d₂ d₃
      _ = 4 * sc.e + 4 * binEntropyBound τ₀ sc.T := by ring
  have hG : 100 ≤ sc.G := le_trans sc.tEqLeSelfPowLe sc.maxBound
  have hE1Bound : sc.e ≤ 1 := by linarith
  have logSc : sc.G ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]; nlinarith only [hE1Bound, hG, he]
  have key := w.distLeAdd_2 sc (J.approx _ hX') (J.approx X hX) (J'.mean Y' hY) (J'.approx Y' hY)
    (by linarith) (by linarith) (by linarith) (by linarith) hDepGtIdentity
  have h32 := leTransPowLePowRightLe hT
  have hMulBoundIdentity := HinnerInvEqOneDivTheory.mulBoundInProof_42 hT
  have hTe : 48 * sc.e ≤ 1000 * sc.T * sc.e := by nlinarith
  have expInProof_148 : 16 / sc.T = (32 / sc.T) / 2 := by ring
  have hMulEqBy_114 : 4 * binEntropyBound τ₀ sc.T ≤ 16 / sc.T := by
    have : 4 * (4 / sc.T) = 16 / sc.T := by ring
    linarith
  linarith

theorem zMod_152 {a b : ℕ → ℝ → ℝ≥0} (hab : ∀ m μ, a m μ ≤ b m μ) {Q Q' : ℕ} [NeZero Q]
    [NeZero Q'] (J : w.AtTopMeasureCondition sc Q a) (J' : w.AtTopMeasureCondition sc Q' b) (hQ : (Q' : ℝ) * sc.T ^ 4 ≤ Q) (hT : TendstoNhdsCondition sc) :
    Le (zMod_29 Q Q') J.toNeZeroSubmoduleZModDigitsData.toFamImpl J'.toNeZeroSubmoduleZModDigitsData.toFamImpl (oneInProof sc 1) := by
  refine ⟨fun d => (Equiv.addRight (((d.val : ℕ) : ZMod Q))).bijective, fun A X modInProof => ?_⟩
  have hsh : (fun o => zMod_29 Q Q' (A o) (X o)) = mvPolynomialPolynomial_2 A (lieLeNorm X) := by
    funext o; simp [zMod_29, mvPolynomialPolynomial_2, lieLeNorm]
  show dist (J.Y A ⊞₂ J'.Y X) (J.Y (fun o => zMod_29 Q Q' (A o) (X o)) ⊞₂ J'.Y X) ≤ oneInProof sc 1
  rw [hsh, dist_comm]
  exact distBound_302 hT J J' hab modInProof hQ

end ArtinLSeries.ResidueFamilyEstimates.AddLeftHconeTheory

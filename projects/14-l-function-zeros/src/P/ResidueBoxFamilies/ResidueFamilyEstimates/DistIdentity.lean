module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.HXApprox
public import P.ResidueBoxFamilies.FamilyClosenessBounds.LogBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.InvLeInvAddLeftTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ResidueFamilyEstimates

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {a b : ℕ → ℝ → ℝ≥0}

theorem leTransPowLePowRightLe_5 (hT : TendstoNhdsCondition sc) : 1000 / sc.T ≤ oneInProof sc 1 := by
  have h6Impl : (10 : ℝ) ^ 6 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have hLtOfLtOfLeIdentity : 0 < sc.T := lt_of_lt_of_le (by positivity) h6Impl
  obtain ⟨u, hu⟩ : ∃ u, u = sc.T ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := hu ▸ Real.rpow_pos_of_pos hLtOfLtOfLeIdentity _
  have hTuImpl : sc.T = u ^ 3 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hLtOfLtOfLeIdentity.le]; norm_num
  have hErrBound : oneInProof sc 1 = u⁻¹ := by
    unfold oneInProof; rw [pow_one, Real.rpow_neg hLtOfLtOfLeIdentity.le, ← hu]
  have hOneDivIdentity_2 : 100 ≤ u := by
    by_contra h
    rw [not_le] at h
    have hlt : u ^ 3 < 100 ^ 3 := pow_lt_pow_left₀ h hu0.le (by norm_num)
    rw [hTuImpl] at h6Impl
    norm_num at hlt h6Impl
    linarith
  rw [hErrBound, hTuImpl, div_le_iff₀ (by positivity)]
  have h3 : u⁻¹ * u ^ 3 = u ^ 2 := by field_simp
  rw [h3]
  nlinarith

theorem leTransPowLePowRightLe_2 (hT : TendstoNhdsCondition sc) {τ₀ : ℝ} (hValueNonneg_50 : 0 ≤ τ₀) (hPowBound_128 : τ₀ ≤ 2 * (sc.T ^ 4)⁻¹) :
    binEntropyBound τ₀ sc.T ≤ 4 / sc.T := by
  have hPowEqLeTrans_2 : (10 : ℝ) ^ 3 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have hcoordEach_2 : (0 : ℝ) < sc.T ^ 4 := by positivity
  have hx : (0 : ℝ) < 2 / sc.T := by positivity
  have hx1 : 2 / sc.T ≤ 1 / 100 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hPowLeX_3 : (2 / sc.T) ^ 4 = 16 * (sc.T ^ 4)⁻¹ := by rw [div_pow, div_eq_mul_inv]; norm_num
  have hDivPosIdentity : 0 ≤ (sc.T ^ 4)⁻¹ := inv_nonneg.2 hcoordEach_2.le
  have h4 : τ₀ * sc.T ^ 4 ≤ 2 := by
    have := mul_le_mul_of_nonneg_right hPowBound_128 hcoordEach_2.le
    rwa [mul_assoc, inv_mul_cancel₀ hcoordEach_2.ne', mul_one] at this
  have hL : τ₀ * sc.T ≤ (2 / sc.T) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    have h5 : τ₀ * sc.T ^ 3 ≤ τ₀ * sc.T ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) hValueNonneg_50
    have e1 : τ₀ * sc.T * sc.T ^ 2 = τ₀ * sc.T ^ 3 := by ring
    rw [e1]; linarith
  have hb := AddLeftHconeTheory.binEntropyLePow_3 hValueNonneg_50 hx hx1 (by rw [hPowLeX_3]; linarith) hL
  unfold binEntropyBound
  rw [show 4 / sc.T = √((2 * (2 / sc.T)) ^ 2) by rw [Real.sqrt_sq (by positivity)]; ring]
  exact Real.sqrt_le_sqrt hb

theorem distLeAdd_45 (hT : TendstoNhdsCondition sc) {q q' : ℕ} [NeZero q] [NeZero q'] {a a' : ℕ → ℝ → ℝ≥0}
    (J : w.AtTopMeasureCondition sc q a) (J' : w.AtTopMeasureCondition sc q' a') (ha : ∀ m μ, a m μ ≤ a' m μ) {X : MixedSampleSpace → ZMod q}
    {Y' : MixedSampleSpace → ZMod q'} (hXY : IsUniformLocal (pairVariables X Y')) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q) :
    dist (J.Y (mvPolynomialPolynomial_2 X (lieLeNorm Y')) ⊞₂ J'.Y Y') (J.Y X ⊞₂ J'.Y Y') ≤ 24 * sc.e + 16 / sc.T := by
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
    have hb := AddLeftHconeTheory.binEntropyLePow_3 hValueNonneg_50 hx hx1 (by rw [hPowLeX_3]; linarith) hL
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
  have hMulEqBy_114 : 4 * binEntropyBound τ₀ sc.T ≤ 16 / sc.T := by
    have : 4 * (4 / sc.T) = 16 / sc.T := by ring
    linarith
  linarith


theorem expLePow {q Q : ℕ} [NeZero q] [NeZero Q] (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) :
    (q : ℝ) / Q ≤ 1 / 4 ∧ 0 ≤ 2 * ((q : ℝ) / Q) + 2 * sc.τ ∧
      2 * ((q : ℝ) / Q) + 2 * sc.τ ≤ 2 * (sc.T ^ 4)⁻¹ := by
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hq0Impl : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hAevalGtElim : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hcoordEach_2 : (0 : ℝ) < sc.T ^ 4 := by positivity
  have subgroupInProof_18 : (0 : ℝ) < sc.T ^ 6 := by positivity
  have hExpBound_10 : (0 : ℝ) < sc.T ^ 10 := by positivity
  have infinitePlaceInProof_41 : (q : ℝ) / Q ≤ (sc.T ^ 10)⁻¹ := by
    rw [div_le_iff₀ hAevalGtElim, inv_mul_eq_div, le_div_iff₀ hExpBound_10]; exact hQ
  have h6Impl : (4 : ℝ) ≤ sc.T ^ 6 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hTBound_2 6)
  have h4 : (1 : ℝ) ≤ sc.T ^ 4 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hTBound_2 4)
  have hsplit : (sc.T ^ 10)⁻¹ = (sc.T ^ 4)⁻¹ * (sc.T ^ 6)⁻¹ := by
    rw [← mul_inv, ← pow_add]
  have hRangeFilterIdentity : (sc.T ^ 6)⁻¹ ≤ 1 / 4 := by
    rw [one_div]; exact (inv_le_inv₀ subgroupInProof_18 (by norm_num)).2 h6Impl
  have hMemIccIdentity : (sc.T ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h4
  have hPowEqInvNonneg_3 : 0 ≤ (sc.T ^ 4)⁻¹ := inv_nonneg.2 hcoordEach_2.le
  have hprodImpl : (sc.T ^ 4)⁻¹ * (sc.T ^ 6)⁻¹ ≤ (sc.T ^ 4)⁻¹ * (1 / 4) :=
    mul_le_mul_of_nonneg_left hRangeFilterIdentity hPowEqInvNonneg_3
  have inlInProof_57 : 0 < sc.τ := sc.valuePos_2
  have he0 : 0 < sc.e := sc.valuePos
  have he1 : sc.e ≤ 1 / 100 := sc.oneDivLeOneDivOfLeLe
  have hτ : sc.τ ≤ sc.e ^ 4 / sc.T ^ 4 := by rw [← div_pow]; exact sc.hPowBound_2
  have hBijectiveKerEqSpanEq : sc.e ^ 4 ≤ 1 / 4 := by
    have : sc.e ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ he0.le he1 4
    linarith [show ((1 : ℝ) / 100) ^ 4 ≤ 1 / 4 by norm_num]
  have hτ' : sc.τ ≤ (sc.T ^ 4)⁻¹ * (1 / 4) := by
    calc sc.τ ≤ sc.e ^ 4 / sc.T ^ 4 := hτ
      _ = sc.e ^ 4 * (sc.T ^ 4)⁻¹ := div_eq_mul_inv _ _
      _ ≤ (1 / 4) * (sc.T ^ 4)⁻¹ := mul_le_mul_of_nonneg_right hBijectiveKerEqSpanEq hPowEqInvNonneg_3
      _ = (sc.T ^ 4)⁻¹ * (1 / 4) := mul_comm _ _
  have hr0 : 0 ≤ (q : ℝ) / Q := by positivity
  refine ⟨by linarith, by linarith, by linarith⟩

theorem matrixConditionMatrixConditionEq {Γ Δ : Type} {L : MixedSampleSpace → Γ} {L' : MixedSampleSpace → Δ} (hCardinalIdentity_2 : Indep L L')
    {x y y' : w.A.M.F} (hx : x.firstMoment = 0) (hxL : IsFixedByStabilizer L x) (hy : IsFixedByStabilizer L' y) (hy' : IsFixedByStabilizer L' y') :
    (x ⊞₂ y) ⊞₂ y' = x ⊞₂ (y ⊞₂ y') := by
  have i0 : IsPolarToInvariants (0 : w.A.M.F) := matrixCondition_2 (by rw [L2Filtration.valueEqZero_6])
  have hMatrixConditionIdentity_12 : IsPolarToInvariants (x ⊞₂ 0) := by rw [boxEqTop]; exact matrixCondition_2 hx
  have h := (distIdentity_2 (W := w.A.toGaussianGeometry) hCardinalIdentity_2 (matrixCondition_2 hx) i0 hMatrixConditionIdentity_12 hxL (MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 L) hy hy').2.2
  simpa only [xIdentity, boxEqTop] using h

theorem matrixConditionMatrixConditionEq_3 {Γ Δ : Type} {L : MixedSampleSpace → Γ} {L' : MixedSampleSpace → Δ} (hCardinalIdentity_2 : Indep L L')
    {x x' y : w.A.M.F} (hx : x.firstMoment = 0) (hx' : x'.firstMoment = 0) (hxL : IsFixedByStabilizer L x) (submoduleMatrix_226 : IsFixedByStabilizer L x') (hy : IsFixedByStabilizer L' y) :
    (x ⊞₂ y) ⊞₂ x' = (x ⊞₂ x') ⊞₂ y := by
  have hMatrixConditionIdentity_20 : IsPolarToInvariants (x ⊞₂ x') := matrixCondition_2 (by rw [L2Filtration.addIdentity, hx, hx']; ring)
  have h := (distIdentity_2 (W := w.A.toGaussianGeometry) hCardinalIdentity_2 (matrixCondition_2 hx) (matrixCondition_2 hx') hMatrixConditionIdentity_20 hxL submoduleMatrix_226 hy
    (MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 L')).2.2
  simpa only [boxEqTop] using h

theorem distIdentity_89 {Γ Δ : Type} {L : MixedSampleSpace → Γ} {L' : MixedSampleSpace → Δ} (hCardinalIdentity_2 : Indep L L')
    {x x' y : w.A.M.F} (hx : x.firstMoment = 0) (hx' : x'.firstMoment = 0) (hxL : IsFixedByStabilizer L x) (submoduleMatrix_226 : IsFixedByStabilizer L x') (hy : IsFixedByStabilizer L' y) :
    dist (x ⊞₂ y) (x' ⊞₂ y) = dist x x' := by
  have hMatrixConditionIdentity_20 : IsPolarToInvariants (x ⊞₂ x') := matrixCondition_2 (by rw [L2Filtration.addIdentity, hx, hx']; ring)
  have h := (distIdentity_2 (W := w.A.toGaussianGeometry) hCardinalIdentity_2 (matrixCondition_2 hx) (matrixCondition_2 hx') hMatrixConditionIdentity_20 hxL submoduleMatrix_226 hy hy).1
  rw [dist_self] at h
  have h2 : dist (x ⊞₂ y) (x' ⊞₂ y) ^ 2 = dist x x' ^ 2 := by rw [h]; ring
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h2

end ArtinLSeries.InvLeInvAddLeftTheory

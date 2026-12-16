import P.ResidueGeometry.ResidueApproximation.NameIsRat
import P.ResidueGeometry.DenseGeometryEstimates.PrimeNeZeroCondition

section

open scoped NNReal
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry
open Arithmetic.ScaleRegime (subringInProof sumIffAeval subringMembership)

private theorem lamInProof_9 {s : Sc} {p : ℕ} {η : ℝ} (h0 : 0 < η) (h4 : η < 1 / 4) (hl : 2 ≤ s.lam)
    (hJImpl : 768 * s.lam ^ 2 ≤ s.J) (hp : s.J ^ 10 ≤ p) : IsAdmissibleWindow p η s.lam := by
  have hJ1 : 1 ≤ s.J := by nlinarith
  have hPolynomialMemJ : s.J ≤ p := (le_self_pow₀ hJ1 (by norm_num)).trans hp
  refine ⟨?_, h0, h4, hl, by nlinarith⟩
  exact_mod_cast (show (7 : ℝ) ≤ p by nlinarith)

private theorem lamIdentityLeOne {s : Sc} (hl : 2 ≤ s.lam) (hJImpl : 768 * s.lam ^ 2 ≤ s.J) :
    16 * (s.lamIdentity : ℝ) * √(Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J) ≤ 1 := by
  have hJ0Impl : 0 < s.J := by nlinarith
  have hx0 : 0 ≤ s.J⁻¹ := inv_nonneg.2 hJ0Impl.le
  have hx : 2 * s.J⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hJ0Impl]; nlinarith
  have hH := AbsSubLeExpectEqSumDivCardTheory.binEntropyLeMul (q := 2 * s.J⁻¹ ^ 3) (by positivity)
      (by nlinarith [pow_two_nonneg s.J⁻¹])
  have hsq : √(2 * s.J⁻¹ ^ 3) ≤ s.J⁻¹ :=
      Real.sqrt_le_iff.2 ⟨hx0, by nlinarith [pow_two_nonneg s.J⁻¹]⟩
  have hxJ : s.J⁻¹ * s.J = 1 := inv_mul_cancel₀ hJ0Impl.ne'
  have hy : Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J ≤ 3 * s.J⁻¹ := by
    have : 2 * s.J⁻¹ ^ 3 * s.J = 2 * s.J⁻¹ ^ 2 := by
      rw [pow_succ, mul_assoc, mul_assoc, hxJ, mul_one]
    nlinarith
  have hy0 : 0 ≤ Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J :=
    add_nonneg (Real.binEntropy_nonneg (by positivity) (by nlinarith [pow_two_nonneg s.J⁻¹]))
        (by positivity)
  have hLamEqDivEqMulInv : 768 * s.lam ^ 2 * s.J⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hJ0Impl]; exact hJImpl
  rw [Sc.lamIdentity, Real.coe_toNNReal _ (by linarith)]
  refine (pow_le_one_iff_of_nonneg (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hy0]
  nlinarith

section Bounds
variable [K : subringInProof] {n a : ℕ} {s : Sc}

private theorem addLeLam_2 [hn : ScaleRegime.Bd (n : ℝ)] (h : NatAbsMinCondition n a s) :
    11 * (n : ℝ) + 4 ≤ sumIffAeval s ∧ sumIffAeval s ^ 2 ≤ s.lam ∧ 768 * s.lam ^ 2 ≤ s.J ∧
      (2 * s.J ^ 10) ^ (n + 3) * s.J ^ 20 ≤ s.algebraMapIdentity n 10 := by
  have ev {q : Sc → Prop} (hq : ∀ᶠ s' in ScaleRegime.subIff_2, q s') : q s :=
      ScaleRegime.iffSubIffSubring.1 hq s h.ok
  refine ⟨ev (ScaleRegime.evalEqDep _ (ScaleRegime.xLeSubring_3 (by linarith [hn.le, K.m.cast_nonneg (α := ℝ)]))), ?_,
    ev (ScaleRegime.lamBound 768 2 (ScaleRegime.xLeSubring (by norm_num)) (ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))),
    (ev (ScaleRegime.mulLePow_2 n (C₀ := 10) (by norm_num))).2.2⟩
  simpa using ev (ScaleRegime.aevalIdentity_9 1 2 (ScaleRegime.xLeSubring (by norm_num)) (ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)))

private theorem valuePos_88 (h : NatAbsMinCondition n a s) (ht : 4 ≤ sumIffAeval s) :
    0 < subringMembershipBMembership n a s ∧ subringMembershipBMembership n a s < 1 / 4 := by
  have ht1Impl : 1 ≤ sumIffAeval s := by linarith
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast h.order
  have hpowImpl : sumIffAeval s ^ 2 ≤ sumIffAeval s ^ (2 * a) := pow_le_pow_right₀ ht1Impl (by linarith [h.accuracy])
  have hbEq : (bMembership n a s : ℝ) = 8 * n * sumIffAeval s ^ (2 * a) := Real.coe_toNNReal _ (by positivity)
  have ht2Impl : 16 ≤ sumIffAeval s ^ 2 := by nlinarith
  have hA : 8 * sumIffAeval s ^ 2 ≤ (bMembership n a s : ℝ) := by rw [hbEq]; nlinarith
  have hq : 2 / (bMembership n a s : ℝ) ≤ 1 / 64 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have he : subringMembership s = (sumIffAeval s ^ 2)⁻¹ := by rw [ScaleRegime.subringMembership, inv_pow]
  have heImpl : subringMembership s ≤ 1 / 16 := by rw [he]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  refine ⟨add_pos (by rw [he]; positivity) (div_pos two_pos (by linarith)), ?_⟩
  rw [subringMembershipBMembership]; linarith

end Bounds

theorem hbaseOrder : SubringSubmoduleCondition := by
  intro _ n a s _ _ h p
  obtain ⟨ht, htlImpl, hJImpl, hbase⟩ := addLeLam_2 h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h.order
  have idealMembershipAddBound : 4 ≤ sumIffAeval s := by linarith
  have hl : 2 ≤ s.lam := by nlinarith
  have hJ1 : 1 ≤ s.J := by nlinarith
  obtain ⟨hp1, hp2⟩ : s.J ^ 10 ≤ ((p.1 : ℕ) : ℝ) ∧ ((p.1 : ℕ) : ℝ) ≤ 2 * s.J ^ 10 := p.2
  obtain ⟨hu0, hPowIdentity_10⟩ := valuePos_88 h idealMembershipAddBound
  have he : subringMembership s = (sumIffAeval s ^ 2)⁻¹ := by rw [ScaleRegime.subringMembership, inv_pow]
  have he0 : 0 < subringMembership s := by rw [he]; positivity
  have hBijectiveKerEqSpanEq : subringMembership s < 1 / 4 := by rw [he]; exact inv_lt_of_inv_lt₀ (by norm_num) (by nlinarith)
  have hP := lamInProof_9 hu0 hPowIdentity_10 hl hJImpl hp1
  have hGLeLamIdentity : (s.lamIdentity : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have hθ : (toNNRealSubmodule_3 (subringMembershipBMembership n a s) s.lam : ℝ) = s.lam * (2 - subringMembershipBMembership n a s / 2) :=
    Real.coe_toNNReal _ (mul_nonneg (by linarith) (by linarith))
  have hR : (hiN (subringMembershipBMembership n a s) s.lam : ℝ) = s.lam * (1 + subringMembershipBMembership n a s / 2) :=
    Real.coe_toNNReal _ (mul_nonneg (by linarith) (by linarith))
  rw [hGLeLamIdentity]
  refine ⟨⟨hP.seven_le, ?_, ?_, ⟨?_, idealMembershipAddBound, ?_⟩, lamIdentityLeOne hl hJImpl⟩, lamInProof_9 he0 hBijectiveKerEqSpanEq hl hJImpl hp1, hP, ?_⟩
  · apply NNReal.eq
    rw [NNReal.coe_add, NNReal.coe_mul, hθ, hR, hGLeLamIdentity]
    push_cast; ring
  · rw [← NNReal.coe_le_coe, ← NNReal.coe_le_coe, ← NNReal.coe_le_coe]
    push_cast
    rw [hθ, hR, hGLeLamIdentity]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · have hp0 : 0 < ((p.1 : ℕ) : ℝ) := by nlinarith [one_le_pow₀ (n := 10) hJ1]
    have differentiableOnEqExp : Real.log ((p.1 : ℕ) : ℝ) ≤ 1 + 10 * sumIffAeval s :=
      calc Real.log ((p.1 : ℕ) : ℝ) ≤ Real.log (2 * s.J ^ 10) := Real.log_le_log hp0 hp2
        _ = Real.log 2 + 10 * Real.log s.J := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
        _ ≤ 1 + 10 * sumIffAeval s := by linarith [Real.log_two_lt_d9, h.ok.2.2.2]
    calc (n : ℝ) * Real.log ((p.1 : ℕ) : ℝ) ≤ n * (1 + 10 * sumIffAeval s) := by gcongr
      _ ≤ sumIffAeval s ^ 2 := by nlinarith
  · nlinarith
  · have hZModIdentity_9 : 1 ≤ 2 * s.J ^ 10 := by nlinarith [one_le_pow₀ (n := 10) hJ1]
    rw [Sc.logHeightLeFinrank_2, pow_one]
    push_cast
    calc ((p.1 : ℕ) : ℝ) ^ n ≤ (2 * s.J    ^ 10) ^ n := pow_le_pow_left₀ (by positivity) hp2 n
      _ ≤ (2 * s.J ^ 10) ^ (n + 3) * s.J   ^ 20 :=
        (pow_le_pow_right₀ hZModIdentity_9 (by omega)).trans
            (le_mul_of_one_le_right (by    positivity) (one_le_pow₀ hJ1))
      _ ≤ s.algebraMapIdentity n 10 := hbase
      _ ≤ (s.algebraMapIdentity n 10 : ℝ) + 2 := by linarith

end Arithmetic.E.DenseGeometryEstimates

end

end

section

open scoped NNReal
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry
open Arithmetic.ScaleRegime (subringInProof sumIffAeval subringMembership erImpl)

private theorem subBound_39 {η η' : ℝ} (h0 : 0 ≤ η) (hle : η ≤ η') (h1 : η' ≤ 1) :
    windowMass η' - windowMass η ≤ η' - η := by
  have hA : 0 < 1 + η / 2 := by linarith
  have hB : 0 < 1 - η / 4 := by linarith
  have hA' : 0 < 1 + η' / 2 := by linarith
  have hB' : 0 < 1 - η' / 4 := by linarith
  unfold windowMass
  rw [← Real.log_div (div_pos hA' hB').ne' (div_pos hA hB).ne']
  refine (Real.log_le_sub_one_of_pos (div_pos (div_pos hA' hB') (div_pos hA hB))).trans ?_
  rw [div_div_div_eq, sub_le_iff_le_add, div_le_iff₀ (mul_pos hB' hA)]
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hle) h0) (by linarith : (0 : ℝ) ≤ 4 - η'),
    mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 h1)]

private theorem expBound_2 {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) : windowMass η ≤ η := by
  have h := subBound_39 le_rfl h0 h1
  simpa [windowMass] using h

section Bounds
variable [K : subringInProof] {n a : ℕ} {s : Sc}

private theorem powBoundInProof_869 [hn : ScaleRegime.Bd (n : ℝ)] (h : NatAbsMinCondition n a s) : 10 ^ 6 * ((n : ℝ) + 1) ^ 3 ≤
    sumIffAeval s := by
  refine le_trans ?_ h.ok.1
  have := hn.le
  unfold subringInProof.T
  gcongr

private theorem powBoundInProof_888 [ScaleRegime.Bd (n : ℝ)] (h : NatAbsMinCondition n a s) : 10 ^ 6 * ((n : ℝ) + 1) ≤
    sumIffAeval s := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 3 := le_self_pow₀ h1 (by norm_num)
  linarith [powBoundInProof_869 h]

private theorem powBoundCastNonnegLe [ScaleRegime.Bd (n : ℝ)] (h : NatAbsMinCondition n a s) : sumIffAeval s ≤ s.J := by
  have ht : 1 ≤ sumIffAeval s := by linarith [powBoundInProof_888 h, (n.cast_nonneg : (0 : ℝ) ≤ n)]
  have halImpl : K.al ≠ 0 := by have := h.exponent; omega
  have hl : sumIffAeval s ≤ s.lam := (le_self_pow₀ ht halImpl).trans h.ok.2.1
  have hbe : K.be ≠ 0 := by have := K.hBeBound; omega
  exact hl.trans ((le_self_pow₀ (ht.trans hl) hbe).trans h.ok.2.2.1)

private theorem bMembershipEqPow (h : 0 ≤ sumIffAeval s) : (bMembership n a s : ℝ) = 8 * n * sumIffAeval s ^ (2 * a) :=
  Real.coe_toNNReal _ (by positivity)

omit K in
private theorem powLeAdd_14 (hJImpl : 6 ≤ s.J) (k : ℕ) : 2 * (s.logHeightLeFinrank_2 n 10 k : ℝ) * s.J ^ 45 ≤
    s.logHeightLeFinrank_2 n 10 (k + 1) := by
  simp only [Sc.logHeightLeFinrank_2]
  push_cast
  have hJ1 : 1 ≤ s.J := by linarith
  have hB : s.J ^ 60 ≤ (s.algebraMapIdentity n 10 : ℝ) := by
    refine (pow_le_pow_right₀ hJ1 (show 60 ≤ (n + 4) * 10 + 20 by omega)).trans ?_
    simp only [Sc.algebraMapIdentity]
    exact Nat.le_ceil _
  have hX : 1 ≤ (s.algebraMapIdentity n 10 : ℝ) ^ k := one_le_pow₀ ((one_le_pow₀ hJ1).trans hB)
  have hY : 0 ≤ s.J ^ 45 := by positivity
  have memComplSingletonIff_5 : 6 ≤ s.J ^ 15 := hJImpl.trans (le_self_pow₀ hJ1 (by norm_num))
  have h1 : 6 * ((s.algebraMapIdentity n 10 : ℝ) ^ k * s.J ^ 45) ≤ (s.algebraMapIdentity n 10 : ℝ) ^ k * s.algebraMapIdentity n 10 := by
    have : s.J ^ 60 = s.J ^ 45 * s.J ^ 15 := by rw [← pow_add]
    nlinarith [mul_le_mul_of_nonneg_left hB (by linarith : (0 : ℝ) ≤ (s.algebraMapIdentity n 10 : ℝ) ^ k),
      mul_le_mul_of_nonneg_left memComplSingletonIff_5 (mul_nonneg (by linarith : (0 : ℝ) ≤ (s.algebraMapIdentity n 10 : ℝ) ^ k) hY)]
  have h2 : s.J ^ 45 ≤ (s.algebraMapIdentity n 10 : ℝ) ^ k * s.J ^ 45 := by nlinarith
  calc 2 * ((s.algebraMapIdentity n 10 : ℝ) ^ k + 2) * s.J ^ 45 =
        2 * ((s.algebraMapIdentity n 10 : ℝ) ^ k * s.J ^ 45) + 4 * s.J ^ 45 := by ring
    _ ≤ (s.algebraMapIdentity n 10 : ℝ) ^ k * s.algebraMapIdentity n 10 := by linarith
    _ ≤ (s.algebraMapIdentity n 10 : ℝ) ^ (k + 1) + 2 := by rw [pow_succ]; linarith

omit K in
private theorem cardLePow (hJImpl : 3 ≤ s.J) :
    (size n s 0 : ℝ) ≤ s.J ^ ((10 * n + 61) * (3 * n + 51) + 1) := by
  have hJ1 : 1 ≤ s.J := by linarith
  simp only [size, Sc.logHeightLeFinrank_2, Nat.sub_zero]
  push_cast
  have hb : (s.algebraMapIdentity n 10 : ℝ) ≤ s.J ^ (10 * n + 61) := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ s.J ^ ((n + 4) * 10 + 20))
    have h2 : (1 : ℝ) ≤ s.J ^ ((n + 4) * 10 + 20) := one_le_pow₀ hJ1
    have h3 : s.J ^ (10 * n + 61) = s.J ^ ((n + 4) * 10 + 20) * s.J := by
      rw [← pow_succ]; ring_nf
    simp only [Sc.algebraMapIdentity] at *
    nlinarith
  have hb0Impl : (0 : ℝ) ≤ s.algebraMapIdentity n 10 := Nat.cast_nonneg _
  have hp : (s.algebraMapIdentity n 10 : ℝ) ^ (3 * n + 51) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51) :=
      pow_le_pow_left₀ hb0Impl hb _
  have hq : (1 : ℝ) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51) := one_le_pow₀ (one_le_pow₀ hJ1)
  rw [pow_succ s.J, pow_mul]
  nlinarith [mul_le_mul_of_nonneg_left hJImpl
      (by linarith : (0 : ℝ) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51))]

end Bounds

theorem orderPowBound : SubringBMembershipCondition := by
  intro K n a s hn _ h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h.order
  have htlImpl := powBoundInProof_888 h
  have ht1Impl : 1 ≤ sumIffAeval s := by linarith
  have ht0Impl : 0 < sumIffAeval s := by linarith
  have hJImpl := powBoundCastNonnegLe h
  have hbEq := bMembershipEqPow (n := n) (a := a) (s := s) ht0Impl.le
  have hpa : 1 ≤ sumIffAeval s ^ (2 * a) := one_le_pow₀ ht1Impl
  have ht2Impl : sumIffAeval s ≤ sumIffAeval s ^ 2 := le_self_pow₀ ht1Impl (by norm_num)
  have hEtaNeLeftNeZeroOfMul : 0 ≤ subringMembership s := by unfold Arithmetic.ScaleRegime.subringMembership; positivity
  have hinv : (sumIffAeval s)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ ht0Impl (by norm_num)]; linarith
  have hLe_65 : subringMembership s ≤ 1 / 4 := by
    unfold Arithmetic.ScaleRegime.subringMembership
    calc (sumIffAeval s)⁻¹ ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 ht0Impl.le) hinv 2
      _ = 1 / 4 := by norm_num
  have hupImpl : n * (subringMembershipBMembership n a s - subringMembership s) = erImpl s a ^ 2 / 4 := by
    rw [subringMembershipBMembership, hbEq]; unfold Arithmetic.ScaleRegime.erImpl; simp only [inv_pow]; field_simp; ring
  have hga : 0 ≤ subringMembershipBMembership n a s - subringMembership s := by
    rw [subringMembershipBMembership, hbEq]; simp only [add_sub_cancel_left]; positivity
  have torsionPoints_2 : erImpl s a ^ 2 ≤ 1 := by
    unfold Arithmetic.ScaleRegime.erImpl
    exact pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity) (by linarith))
  have hupd : subringMembershipBMembership n a s - subringMembership s ≤ 1 / 4 := by
    have : n * (subringMembershipBMembership n a s - subringMembership s) ≤ 1 / 4 := by rw [hupImpl]; linarith
    nlinarith
  have hn0Impl : (n : ℝ) * subringMembership s ≤ 1 / 2 := by
    unfold Arithmetic.ScaleRegime.subringMembership
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith
  have hP : (4 * a + 4) * (n + 1) + 1 = 2 * ((2 * a + 2) * (n + 1)) + 1 := by ring
  have hWittVectorIdentity_2 : sumIffAeval s * inlEqOne n a s = ((sumIffAeval s)⁻¹ ^ ((2 * a + 2) * (n + 1))) ^ 2 := by
    rw [inlEqOne]; unfold Arithmetic.ScaleRegime.erImpl; rw [hP]; simp only [inv_pow]; field_simp; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun k => powLeAdd_14 (by linarith) k, ?_⟩
  · rw [← NNReal.coe_le_coe, NNReal.coe_one, hbEq]; nlinarith
  · rw [hbEq, mvPolynomialInProof_4, pow_add]
    nlinarith [mul_le_mul_of_nonneg_right (show 1616 * (n : ℝ) ≤ sumIffAeval s ^ 2 by linarith)
      (show (0 : ℝ) ≤ sumIffAeval s ^ (2 * a) by positivity)]
  · have hl : sumIffAeval s ^ ((12 * a + 12) * (n + 1) + 9) ≤ s.lam :=
      (pow_le_pow_right₀ ht1Impl h.exponent).trans h.ok.2.1
    have he : sumIffAeval s ^ 6 = inlEqOne n a s ^ 3 * sumIffAeval s ^ ((12 * a + 12) * (n + 1) + 9) := by
      rw [inlEqOne]; unfold Arithmetic.ScaleRegime.erImpl; simp only [inv_pow]; field_simp; ring
    rw [he]
    exact mul_le_mul_of_nonneg_left hl (by rw [inlEqOne]; unfold Arithmetic.ScaleRegime.erImpl; positivity)
  · rw [hWittVectorIdentity_2, Real.sqrt_sq (by positivity), mvPolynomialInProof_4, ← pow_mul, ← mul_pow, mul_inv_cancel₀ ht0Impl.ne',
        one_pow]
  · rw [← hupImpl]
    exact mul_le_mul_of_nonneg_left (subBound_39 hEtaNeLeftNeZeroOfMul (by linarith) (by linarith)) (by linarith)
  · have h1 := expBound_2 (η := subringMembershipBMembership n a s) (by linarith) (by linarith)
    nlinarith
  · have hs := cardLePow (n := n) (s := s) (by linarith)
    have hpos : (0 : ℝ) < size n s 0 := by
      have := Sc.leAddLeftLamIdentityLe s n 10 (3 * n + 51 - 0); simp only [size]; positivity
    have differentiableOnEqExp := (Real.log_le_log hpos hs).trans_eq (Real.log_pow _ _)
    have hM : (((10 * n + 61) * (3 * n + 51) + 1 : ℕ) : ℝ) * Real.log s.J ≤
        (((10 * n + 61) * (3 * n + 51) + 1 : ℕ) : ℝ) * sumIffAeval s :=
      mul_le_mul_of_nonneg_left h.ok.2.2.2 (Nat.cast_nonneg _)
    push_cast at hM differentiableOnEqExp
    have aevalEqEvalEval : 400 * (n : ℝ) * ((10 * n + 61) * (3 * n + 51) + 1) ≤ sumIffAeval s := by
      have := powBoundInProof_869 h
      nlinarith [mul_nonneg (mul_nonneg (n.cast_nonneg : (0 : ℝ) ≤ n) n.cast_nonneg) n.cast_nonneg,
        mul_nonneg (n.cast_nonneg : (0 : ℝ) ≤ n) n.cast_nonneg]
    calc 400 * (n : ℝ) * Real.log (size n s 0 : ℝ)
        ≤ 400 * n * (((10 * n + 61) * (3 * n + 51) + 1) * sumIffAeval s) := by
          gcongr; linarith
      _ = 400 * n * ((10 * n + 61) * (3 * n + 51) + 1) * sumIffAeval s := by ring
      _ ≤ sumIffAeval s * sumIffAeval s := by gcongr
      _ = sumIffAeval s ^ 2 := by ring

end Arithmetic.E.DenseGeometryEstimates

end

end

noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

theorem dependsOnInProof_7 : SubmoduleIndepCondition_2 := by
  intro Γ Δ Θ T Z E h hE
  obtain ⟨I, hI⟩ := (h.1.evalEqZero h.2.1).evalEqZero hE
  have natDegreeLeIffCoeffEqZeroCoeffEq : DependsOn T (I : Set MixedAlphabetIndex) := fun _ _ e => congrArg (fun x => x.1.1) (hI e)
  have derivationInProof_3 : DependsOn Z (I : Set MixedAlphabetIndex) := fun _ _ e => congrArg (fun x => x.1.2) (hI e)
  have hDependsOnIdentity_7 : DependsOn (pairVariables E T) (I : Set MixedAlphabetIndex) := fun _ _ e =>
    Prod.ext (congrArg Prod.snd (hI e)) (congrArg (fun x => x.1.1) (hI e))
  obtain ⟨σ, I', indepFunGt, hσ⟩ := existsDisjoint I ∅
  have hDependsOnEqBy_3 : DependsOn (moveVar σ Z) (I' : Set MixedAlphabetIndex) := by
    simpa using hσ.dependsOnInProof_4 (Finset.disjoint_empty_left _) (Z := Z) (by simpa using derivationInProof_3)
  have disjointSpan : Disjoint I I' := (indepFunGt.mono_right Finset.subset_union_left).symm
  have law : SameLaw (pairVariables T (moveVar σ Z)) (pairVariables T Z) :=
    ExportDependsOnTheory.extIffHE (indepInProof natDegreeLeIffCoeffEqZeroCoeffEq hDependsOnEqBy_3 disjointSpan) h (fun _ => rfl)
      (ExportDependsOnTheory.locInProof_6 h.2.1 σ)
  obtain ⟨g, hg⟩ := conj' (h.1.evalEqZero (h.2.1.locInProof σ)) (h.1.evalEqZero h.2.1) law
  have hT : moveVar g T = T := congrArg (fun W ω => (W ω).1) hg
  have hZImpl : moveVar g (moveVar σ Z) = Z := congrArg (fun W ω => (W ω).2) hg
  refine ⟨g, hT, ?_⟩
  have key := (indepInProof hDependsOnIdentity_7 hDependsOnEqBy_3 disjointSpan).locInProof g
  rwa [show moveVar g (pairVariables E T) = pairVariables (moveVar g E) (moveVar g T) from rfl, hT, hZImpl] at key

end Arithmetic.E.DenseGeometryEstimates

end

section

open scoped NNReal
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0

namespace PrimeNeZeroCondition_25

variable {p : ℕ} [Fact p.Prime] [NeZero p] {submoduleInProof_29 : ResidueGaussianGeometry p} {n : ℕ} {lam η : ℝ}

theorem distBound_168 (S : LamDenseIsDenseLamData submoduleInProof_29 n lam η) (r : submoduleInProof_29.M.F) {e : ℝ} {y : S.W.M.F}
    (hy : dist r (S.evalEqZero_2 y) ≤ e) : IsClosedConvexNonempty {v : S.W.M.F | dist r (S.evalEqZero_2 v) ≤ e} := by
  have iso : Isometry S.evalEqZero_2 := FiniteMassSubmoduleSystem.isometryCone S.φ S.logLeNatAbs
  refine ⟨isClosed_le (continuous_const.dist iso.continuous) continuous_const, ?_, y, hy⟩
  intro a ha b hb t ht
  simp only [Set.mem_ofPred_eq] at ha hb ⊢
  rw [lipschitzDistEqEq iso a b ht]
  have cn := dist_sq_geodesicPoint_le (S.evalEqZero_2 a) (S.evalEqZero_2 b) r ht
  have e0 : 0 ≤ e := dist_nonneg.trans ha
  have sq : dist r (geodesicPoint (S.evalEqZero_2 a) (S.evalEqZero_2 b) t) ^ 2 ≤ e ^ 2 := by
    have mulBoundInProof := pow_le_pow_left₀ dist_nonneg ha 2
    have constantCoeffEqAdd := pow_le_pow_left₀ dist_nonneg hb 2
    have cross : 0 ≤ t * (1 - t) * dist (S.evalEqZero_2 a) (S.evalEqZero_2 b) ^ 2 :=
      mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg _)
    nlinarith [ht.1, ht.2]
  exact (pow_le_pow_iff_left₀ dist_nonneg e0 two_ne_zero).1 sq

end PrimeNeZeroCondition_25

theorem submoduleLam : PrimeNeZeroCondition_25 := by
  intro p _ _ submoduleInProof_29 n lam η e Γ Δ S Z T y r hZImpl hT hy h
  obtain ⟨I, hI⟩ := hZImpl
  obtain ⟨J, hJImpl⟩ := hT
  have one : dist r (S.evalEqZero_2 y) ≤ e := by simpa using h 1 rfl
  exact DependsOnIndATheory.aMembership_9 (I₀ := ∅) (Finset.disjoint_empty_right (I ∪ J))
    (hI.mono (by simp)) ((hy.renamingZIdentity hJImpl).mono Finset.subset_union_right)
    (PrimeNeZeroCondition_25.distBound_168 S r one) fun g _ hg _ _ => h g hg

end Arithmetic.E.DenseGeometryEstimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory ArithmeticProofFramework.ResidueGeometry.DependsOnIndATheory RadialMetricAction

private theorem monoSubmoduleInjectiveEq {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {Γ Δ : Type}
    [Fintype Γ]
    {x y : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) (hy : IsCenteredEquivariant y) {A D : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ}
    {z : W.M.F} (hz : IsFixedByStabilizer Z z) (t : LeadInlCarrier A D Z) :
    y D ⊞₂ (x A ⊞₂ z) = (x A ⊞₂ y D) ⊞₂ z ∧ y D ⊞₂ (x A ⊞₂ z) = (y D ⊞₂ z) ⊞₂ x A := by
  have fx := (hx.aevalEqU t.indAInProof).mono (submoduleInjective A Z)
  have subringInProof_8 := hz.mono (submoduleInjective_2 A Z)
  have n := hy.isCentered D t.indAInProof_2
  have xEqZero := hy.eqv.aevalEqU t.indAInProof_2
  exact ⟨by rw [(distIdentity_3 t.indepInProof_8 n xEqZero fx subringInProof_8).2, boxMidIdentityEq (y D)],
    by rw [boxMidIdentityEq (x A), (distIdentity_3 t.indepInProof_8 n xEqZero subringInProof_8 fx).2]⟩

private theorem distLeA {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {Γ Δ : Type}
    [Fintype Γ]
    [AddCommGroup Γ] {x y : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) (hy : IsCenteredEquivariant y) {A D : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ}
    {z : W.M.F} {a : ℝ} (hz : IsFixedByStabilizer Z z) (h : DistSubmoduleCondition a x y) (t : LeadInlCarrier A D Z) :
    dist (y D ⊞₂ (x (fun ω => A ω + D ω) ⊞₂ z)) (y D ⊞₂ (x A ⊞₂ z)) ≤ a := by
  rw [(monoSubmoduleInjectiveEq hx hy hz (t.left Prod.fst)).1, (monoSubmoduleInjectiveEq hx hy hz t).1]
  exact (distBound_17 _ _ _).trans (h _ _ t.valuationIdentity_2)

private theorem distLeB {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense]
    {Γ Δ : Type} [Fintype Γ]
    [AddCommGroup Γ] {x y : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) (hy : IsCenteredEquivariant y) {A D : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ}
    {f : Δ → Γ} {z : W.M.F} {b : ℝ} (hz : IsFixedByStabilizer Z z) (h : IndepDistCondition b y Z f z) (t : LeadInlCarrier A D Z) :
    dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x A ⊞₂ z)) (y D ⊞₂ (x A ⊞₂ z)) ≤ b := by
  rw [(monoSubmoduleInjectiveEq hx hy hz (t.right f)).2, (monoSubmoduleInjectiveEq hx hy hz t).2]
  exact (distBound_17 _ _ _).trans (h _ t.indAInProof_2 t.valueEqZero_69)

theorem zModAbel : PrimeNeZeroCondition_26 := by
  intro p _ _ W _ Γ Δ _ _ x y Z f z a b hx hy hz h h' E hE hi
  obtain ⟨D, t⟩ := qEqZero hE hi
  have zMod_8 : (fun ω => E ω + f (Z ω) + D ω) = fun ω => E ω + (D ω + f (Z ω)) :=
      funext fun _ => by abel
  have f₁ : IsFixedByStabilizer (pairVariables E Z) (x fun ω => E ω + f (Z ω)) :=
    (hx.aevalEqU (shift hE hi f).1).mono (dependsOnGt (fun q : Γ × Δ => q.1 + f q.2) (pairVariables E Z))
  have subringInProof_8 := hz.mono (submoduleInjective_2 E Z)
  rw [← (distIdentity_3 t.indepInProof_8 (hy.isCentered D t.indAInProof_2) (hy.eqv.aevalEqU t.indAInProof_2) ((submoduleMatrixIsClosed _).1.box _ f₁ _ subringInProof_8)
    ((submoduleMatrixIsClosed _).1.box _ ((hx.aevalEqU hE).mono (submoduleInjective E Z)) _ subringInProof_8)).1]
  have s₁ : dist (y D ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z))
      (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z)) ≤ a :=
    distLeA hx hy hz h (t.left fun q => f q.2)
  have s₂ : dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z))
      (y D ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z)) ≤ b :=
    distLeB hx hy hz h' ((t.left fun q => f q.2).left Prod.fst)
  have s₃ : dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
      (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z)) ≤ a :=
    distLeA hx hy hz h (t.right f)
  have s₄ := distLeB hx hy hz h' t (x := x) (A := E)
  rw [zMod_8] at s₁ s₂
  rw [dist_comm] at s₁ s₂
  linarith [dist_triangle4 (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z))
    (y D ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
    (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
    (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z)),
    dist_triangle (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z))
        (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z))
      (y D ⊞₂ (x E ⊞₂ z))]

end Arithmetic.E.DenseGeometryEstimates

end

end

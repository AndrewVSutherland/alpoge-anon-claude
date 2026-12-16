module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.GaloisPrimeEstimates.ScaleParameters.DistLeAdd2
public import P.GaloisPrimeEstimates.TruncatedTowers.MulBound2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates.LeOneAddRightTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {q Q Q' : ℕ} [NeZero q] [NeZero Q] [NeZero Q'] {a g : ℕ → ℝ → ℝ≥0}

theorem distLeAdd_59 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] {a₁ a₂ : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc q₁ a₁)
    (J' : w.AtTopMeasureCondition sc q₂ a₂) (ha : ∀ m μ, a₁ m μ ≤ a₂ m μ) {X : MixedSampleSpace → ZMod q₁} {Y' : MixedSampleSpace → ZMod q₂}
    (hXY : IsUniformLocal (pairVariables X Y')) {τ₀ : ℝ} (isSymmInProof_32 : τ₀ ≤ 1 / 8) (hq : (q₂ : ℝ) ≤ τ₀ * q₁) :
    dist (J.Y (mvPolynomialPolynomial_2 X (lieLeNorm Y')) ⊞₂ J'.Y Y') (J.Y X ⊞₂ J'.Y Y') ≤
      24 * sc.e + 4 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T := by
  obtain ⟨hX, hY, hIndepIff⟩ := indepIff.1 hXY
  have hX' : IsUniformLocal (mvPolynomialPolynomial_2 X (lieLeNorm Y')) :=
    (Indep.mvPolynomialDvdAeval hX hIndepIff fun c => Equiv.addRight (((c.val : ℕ) : ℤ) : ZMod q₁)).1
  have hτ : 0 < sc.τ := sc.valuePos_2
  have hq0Impl : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
  have hConstantCoeffEqZero_2 : (0 : ℝ) < q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₂)
  have hT : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have he : 0 < sc.e := sc.valuePos
  have he1 : sc.e ≤ 1 / 100 := sc.oneDivLeOneDivOfLeLe
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    have h1 : sc.e / sc.T ≤ 1 / 100 := (div_le_self he.le (by linarith)).trans he1
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.hPowBound_2
      _ ≤ (sc.e / sc.T) ^ 1 := pow_le_pow_of_le_one h0 (by linarith) (by norm_num)
      _ ≤ 1 / 100 := by simpa using h1
  have hValueNonneg_50 : 0 ≤ τ₀ := by
    by_contra hn
    push_neg at hn
    nlinarith only [hn, hq0Impl, hConstantCoeffEqZero_2, hq]
  have rEqZero : 0 ≤ binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  have hDepGtIdentity : sc.ω.EvalGtNcardCondition (1 / 2) fun P =>
      dist (w.A.reduceFiltration P (J.Y (mvPolynomialPolynomial_2 X (lieLeNorm Y'))) ⊞₂ w.A.reduceFiltration P (J'.Y Y'))
        (w.A.reduceFiltration P (J.Y X) ⊞₂ w.A.reduceFiltration P (J'.Y Y')) ≤ 4 * sc.e + 4 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T := by
    have n₁ : sc.ω.EvalGtNcardCondition sc.e _ := J.names _ hX'
    have n₂ : sc.ω.EvalGtNcardCondition sc.e _ := J.names X hX
    have n₃ : sc.ω.EvalGtNcardCondition sc.e _ := J'.names Y' hY
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω n₁ n₂) n₃)
      (by linarith [le_trans sc.addLeLog (one_div_le_one_div_of_le (by norm_num) sc.tEqLeSelfPowLe)]) ?_
    rintro P hP ⟨⟨h₁, h₂⟩, h₃⟩
    have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.naturalInProof P hP
    have hSumMemRange : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) hPY _
    obtain ⟨E, hEInProof_18, hEE, hE, hSubmoduleDistinct, hsum⟩ := zModLeSubmodule hXY ((P : ℕ) ^ sc.n)
    obtain ⟨squarefreeInProof_10, hIndepIff_2, hEi⟩ := indepIff.1 hEE
    obtain ⟨E'', hE''⟩ := zModLePow (m := ((P : ℕ) ^ sc.n)) hX'
    have hmqImpl : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q₁ ≤ sc.τ / 10 := by
      rw [div_le_iff₀ hq0Impl]; push_cast; linarith only [hSumMemRange, J.hat]
    have hPowEqBy_2 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q₂ ≤ sc.τ / 10 := by
      rw [div_le_iff₀ hConstantCoeffEqZero_2]; push_cast; linarith only [hSumMemRange, J'.hat]
    have hqqImpl : (q₂ : ℝ) / q₁ ≤ τ₀ := by rw [div_le_iff₀ hq0Impl]; linarith
    have factInProof_2 : IsUniformLocal (fun ω => E ω + hEInProof_18 ω) := (Indep.mvPolynomialDvdAeval hIndepIff_2 hEi.symm fun c => Equiv.addLeft c).1
    have d₁ := h₁ E'' ⟨hE''.1, by linarith [hE''.2]⟩
    have d₂ := h₂ E ⟨squarefreeInProof_10, by linarith⟩
    have d₃ := h₃ hEInProof_18 ⟨hIndepIff_2, by linarith⟩
    have hcone : w.coneImpl P sc.n a₁ (fun ω => E ω + hEInProof_18 ω) ⊞₂ w.coneImpl P sc.n a₂ hEInProof_18 =
        w.coneImpl P sc.n a₁ E ⊞₂ w.coneImpl P sc.n a₂ hEInProof_18 := by
      simp only [PairMemDomUpperData.coneImpl, dif_pos h7]
      rw [← (w.core P).coneIdentityMatrixEq, ← (w.core P).coneIdentityMatrixEq]
      congr 1
      have := ZeroFreeHalfPlane.Cone.spanRangeIdentity_4 (w.sys P h7) J.of_applyInProof J'.of_applyInProof 0 (fun m μ _ => by simpa using ha m μ) 1 1 hEE
      simpa using this
    have hp : eventProbability (fun ω => E'' ω - (E ω + hEInProof_18 ω) ≠ 0) ≤ 2 * τ₀ + 2 * sc.τ := by
      have : eventProbability (fun ω => E'' ω - (E ω + hEInProof_18 ω) ≠ 0) ≤
          eventProbability (fun ω => E'' ω ≠ submoduleInProof_2 ((P : ℕ) ^ sc.n) (lieLeNorm (mvPolynomialPolynomial_2 X (lieLeNorm Y'))) ω) +
            eventProbability (fun ω => E ω + hEInProof_18 ω ≠ submoduleInProof_2 ((P : ℕ) ^ sc.n) (lieLeNorm (mvPolynomialPolynomial_2 X (lieLeNorm Y'))) ω) :=
        AbsSubLeExpectEqSumDivCardTheory.addBound_5 (fun ω h1 h2 h3 => h3 (by push_neg at h1 h2; rw [h1, h2, sub_self]))
      linarith [hE''.2]
    have logInProof_153 : Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) ≤ sc.T := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have hLogLeS : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by positivity) hPY
      have hn0Impl : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
      linarith only [sc.hLogLeT, mul_le_mul_of_nonneg_left hLogLeS hn0Impl]
    have hLogIdentity_28 : 0 ≤ Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hH : H (fun ω => E'' ω - (E ω + hEInProof_18 ω)) ≤
        Real.binEntropy (eventProbability fun ω => E'' ω - (E ω + hEInProof_18 ω) ≠ 0) +
          (eventProbability fun ω => E'' ω - (E ω + hEInProof_18 ω) ≠ 0) * Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      binEntropyBound_2 (AbsSubLeExpectEqSumDivCardTheory.locGt hE''.1.1 factInProof_2.1 (fun a b => a - b)) 0
    have hp0 := AbsSubLeExpectEqSumDivCardTheory.valueNonneg_6 (fun ω => E'' ω - (E ω + hEInProof_18 ω) ≠ 0)
    have submoduleDep_17 : Real.binEntropy (eventProbability fun ω => E'' ω - (E ω + hEInProof_18 ω) ≠ 0) ≤
        Real.binEntropy (2 * τ₀ + 2 * sc.τ) :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, by linarith⟩ ⟨by linarith, by linarith⟩ hp
    have hmul := mul_le_mul hp logInProof_153 hLogIdentity_28 (by linarith)
    have hmodImpl : dist (w.coneImpl P sc.n a₁ E'') (w.coneImpl P sc.n a₁ (fun ω => E ω + hEInProof_18 ω)) ≤
        4 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T := by
      simp only [PairMemDomUpperData.coneImpl, dif_pos h7]
      rw [(w.core P).isometryInProof.dist_eq]
      refine le_trans (ZeroFreeHalfPlane.Cone.distLeMul_5 (w.sys P h7) J.of_applyInProof (ϱ := 1) (fun μ _ => J.le_one 0 μ) hE''.1 factInProof_2) ?_
      simp only [NNReal.coe_one, mul_one]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num)
    calc dist (w.A.reduceFiltration P (J.Y (mvPolynomialPolynomial_2 X (lieLeNorm Y'))) ⊞₂ w.A.reduceFiltration P (J'.Y Y'))
          (w.A.reduceFiltration P (J.Y X) ⊞₂ w.A.reduceFiltration P (J'.Y Y'))
        ≤ dist (w.A.reduceFiltration P (J.Y (mvPolynomialPolynomial_2 X (lieLeNorm Y'))) ⊞₂ w.A.reduceFiltration P (J'.Y Y'))
            (w.coneImpl P sc.n a₁ E'' ⊞₂ w.coneImpl P sc.n a₂ hEInProof_18) +
          dist (w.coneImpl P sc.n a₁ E'' ⊞₂ w.coneImpl P sc.n a₂ hEInProof_18)
            (w.coneImpl P sc.n a₁ (fun ω => E ω + hEInProof_18 ω) ⊞₂ w.coneImpl P sc.n a₂ hEInProof_18) +
          dist (w.coneImpl P sc.n a₁ (fun ω => E ω + hEInProof_18 ω) ⊞₂ w.coneImpl P sc.n a₂ hEInProof_18)
            (w.A.reduceFiltration P (J.Y X) ⊞₂ w.A.reduceFiltration P (J'.Y Y')) := dist_triangle4 _ _ _ _
      _ ≤ (sc.e + sc.e) + (4 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T + 0) + (sc.e + sc.e) := by
          refine add_le_add (add_le_add (le_trans (distBound _ _ _ _) (add_le_add d₁ d₃))
            (le_trans (distBound _ _ _ _) ?_)) ?_
          · rw [dist_self]; exact add_le_add hmodImpl le_rfl
          · rw [hcone]
            refine le_trans (distBound _ _ _ _) ?_
            rw [dist_comm (w.coneImpl P sc.n a₁ E), dist_comm (w.coneImpl P sc.n a₂ hEInProof_18)]
            exact add_le_add d₂ d₃
      _ = 4 * sc.e + 4 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T := by ring
  have hG : 100 ≤ sc.G := le_trans sc.tEqLeSelfPowLe sc.maxBound
  have hE1Bound : sc.e ≤ 1 := by linarith
  have logSc : sc.G ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]; nlinarith only [hE1Bound, hG, he]
  have key := w.distLeAdd_2 sc (J.approx _ hX') (J.approx X hX) (J'.mean Y' hY) (J'.approx Y' hY)
    (by linarith) (by linarith) (by linarith) (by linarith) hDepGtIdentity
  linarith

theorem powBoundInProof_972 {T e τ : ℝ} (hT : 100 ≤ T) (he0 : 0 ≤ e) (he1 : e ≤ 1 / T) (inlInProof_57 : 0 ≤ τ)
    (hτ : τ ≤ (e / T) ^ 4) : 24 * e + 4 * binEntropyBound (2 * ((T ^ 4)⁻¹ / 2) + 2 * τ) T ≤ 100 / T := by
  have hT0Impl : 0 < T := by linarith
  have hu0 : 0 < T⁻¹ := inv_pos.2 hT0Impl
  have logNumberField_3 : T⁻¹ * T = 1 := inv_mul_cancel₀ hT0Impl.ne'
  have hu1 : T⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hT
  have he : e ≤ T⁻¹ := by rw [inv_eq_one_div]; exact he1
  have h4 : (T ^ 4)⁻¹ = T⁻¹ ^ 4 := by rw [inv_pow]
  have hEBound : e / T = e * T⁻¹ := div_eq_mul_inv e T
  rw [hEBound] at hτ
  rw [h4, div_eq_mul_inv 100 T]
  have hτ' : τ ≤ T⁻¹ ^ 8 :=
    calc τ ≤ (e * T⁻¹) ^ 4 := hτ
      _ ≤ (T⁻¹ * T⁻¹) ^ 4 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right he hu0.le) 4
      _ = T⁻¹ ^ 8 := by ring
  have hPowIdentity_10 : T⁻¹ ^ 4 ≤ 1 / 100 := by
    have : T⁻¹ ^ 4 ≤ T⁻¹ := pow_le_of_le_one hu0.le (by linarith) (by norm_num)
    linarith
  have hu2 : 2 * T⁻¹ ^ 2 ≤ 1 := by
    have : T⁻¹ ^ 2 ≤ T⁻¹ := pow_le_of_le_one hu0.le (by linarith) (by norm_num)
    linarith
  have hPrimrecSuccEqTotalDegree : T⁻¹ ^ 8 = T⁻¹ ^ 4 * T⁻¹ ^ 4 := by ring
  have hLogFinrankIdentity : 0 ≤ T⁻¹ ^ 4 := by positivity
  have hx0 : 0 ≤ 2 * (T⁻¹ ^ 4 / 2) + 2 * τ := by positivity
  have hx1 : 2 * (T⁻¹ ^ 4 / 2) + 2 * τ ≤ 2 * T⁻¹ ^ 4 := by nlinarith only [hτ', hPrimrecSuccEqTotalDegree, hPowIdentity_10, hLogFinrankIdentity]
  have hx12 : 2 * (T⁻¹ ^ 4 / 2) + 2 * τ ≤ 1 / 2 := by nlinarith only [hx1, hPowIdentity_10]
  have hxTImpl : (2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * T ≤ √(2 * (T⁻¹ ^ 4 / 2) + 2 * τ) := by
    refine (Real.le_sqrt (by positivity) hx0).2 ?_
    have hPowEqBy_433 : (2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * T ^ 2 ≤ 1 := by
      calc (2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * T ^ 2 ≤ 2 * T⁻¹ ^ 4 * T ^ 2 :=
            mul_le_mul_of_nonneg_right hx1 (by positivity)
        _ = 2 * T⁻¹ ^ 2 * (T⁻¹ * T) ^ 2 := by ring
        _ ≤ 1 := by rw [logNumberField_3, one_pow, mul_one]; exact hu2
    calc ((2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * T) ^ 2
        = (2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * ((2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * T ^ 2) := by ring
      _ ≤ (2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * 1 := mul_le_mul_of_nonneg_left hPowEqBy_433 hx0
      _ = 2 * (T⁻¹ ^ 4 / 2) + 2 * τ := mul_one _
  have hf := mulBoundInProof_9 hx0 hu0.le hx12 hx1 hxTImpl
  linarith

theorem distBound_234 (hagImpl : ∀ m μ, a m μ ≤ g m μ) (hQ' : (Q : ℝ) * sc.T ^ 10 ≤ Q')
    (hT : TendstoNhdsCondition sc) (eInProof_4 : w.AtTopMeasureCondition sc Q' a) (CoprimeSupportSupMatrixToEData : w.AtTopMeasureCondition sc Q g) {W : MixedSampleSpace → ZMod Q'}
    {B : MixedSampleSpace → ZMod Q} {X : MixedSampleSpace → ZMod q} (hGt_26 : IsUniformLocal fun o => (W o, (B o, X o))) :
    dist (eInProof_4.Y (fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q')) ⊞₂ CoprimeSupportSupMatrixToEData.Y B)
      (eInProof_4.Y (fun o => W o + ((X o).val : ZMod Q')) ⊞₂ CoprimeSupportSupMatrixToEData.Y B) ≤ 100 / sc.T := by
  have coefficientNormInProof : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have hp : IsUniformLocal (pairVariables W (pairVariables B X)) := hGt_26
  obtain ⟨hW, hBX, coeffReverse⟩ := indepIff.1 hp
  have hs := Indep.mvPolynomialDvdAeval hW coeffReverse fun r : ZMod Q × ZMod q => Equiv.addRight ((r.2.val : ZMod Q'))
  have hA : IsUniformLocal fun o => W o + ((X o).val : ZMod Q') := hs.1
  have coeffInProof_62 : Indep (fun o => W o + ((X o).val : ZMod Q')) B :=
    AbsSubLeExpectEqSumDivCardTheory.indepInProof_2 (Y := B) hs.2 (fun ω ω' h => congrArg Prod.fst h)
  have hAB : IsUniformLocal (pairVariables (fun o => W o + ((X o).val : ZMod Q')) B) :=
    indepIff.2 ⟨hA, (indepIff.1 hBX).1, coeffInProof_62⟩
  have hcoordEach_2 : 0 < sc.T ^ 4 := by positivity
  have isSymmInProof_32 : (sc.T ^ 4)⁻¹ / 2 ≤ 1 / 8 := by
    have hPowEqLeTrans_23 : 4 ≤ sc.T ^ 4 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num) : sc.T ≤ sc.T ^ 4)
    have : (sc.T ^ 4)⁻¹ ≤ 1 / 4 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hPowEqLeTrans_23
    linarith
  have hq : (Q : ℝ) ≤ (sc.T ^ 4)⁻¹ / 2 * Q' := by
    have hAevalGtElim : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    have subgroupInProof_18 : sc.T ≤ sc.T ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
    have h10Impl : (sc.T ^ 4)⁻¹ / 2 * ((Q : ℝ) * sc.T ^ 10) = Q * sc.T ^ 6 / 2 := by
      field_simp
    calc (Q : ℝ) ≤ Q * sc.T ^ 6 / 2 := by nlinarith only [hAevalGtElim, subgroupInProof_18, coefficientNormInProof]
      _ = (sc.T ^ 4)⁻¹ / 2 * ((Q : ℝ) * sc.T ^ 10) := h10Impl.symm
      _ ≤ (sc.T ^ 4)⁻¹ / 2 * Q' := mul_le_mul_of_nonneg_left hQ' (by positivity)
  have key := distLeAdd_59 eInProof_4 CoprimeSupportSupMatrixToEData hagImpl hAB isSymmInProof_32 hq
  have hsh : mvPolynomialPolynomial_2 (fun o => W o + ((X o).val : ZMod Q')) (lieLeNorm B) =
      fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q') := by
    funext o
    simp only [mvPolynomialPolynomial_2, lieLeNorm, Int.cast_natCast]
  rw [hsh] at key
  exact key.trans (powBoundInProof_972 coefficientNormInProof sc.valuePos.le sc.addLeLog sc.valuePos_2.le sc.hPowBound_2)

end ArtinLSeries.ResidueFamilyEstimates.LeOneAddRightTheory

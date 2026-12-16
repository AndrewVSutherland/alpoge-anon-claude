module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.GaloisPrimeEstimates.ScaleParameters.DistLeAdd2
public import P.GaloisPrimeEstimates.ScaleParameters.NegLeNegTransLt
public import P.GaloisPrimeEstimates.TruncatedTowers.MulBound2
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod
public import P.GaloisPrimeEstimates.ResidueCoordinates.ZModBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates.LeOneAddRightTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {q Q Q' : ℕ} [NeZero q] [NeZero Q] [NeZero Q'] {a g : ℕ → ℝ → ℝ≥0}

theorem distLeAdd_66 {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (J : w.AtTopMeasureCondition sc m₁ a) (J' : w.AtTopMeasureCondition sc m₂ a)
    {Δ : Type} [Fintype Δ] {c : MixedSampleSpace → Δ} (hc : Loc c) (hcard : (Fintype.card Δ : ℝ) ≤ Real.exp sc.T)
    {X' : MixedSampleSpace → ZMod m₂} (hX' : IsUniformLocal X') (indepInProof_47 : Indep X' c) (κ : Δ → ℤ) {X : MixedSampleSpace → ZMod m₁} (hX : IsUniformLocal X)
    {τ₀ : ℝ} (isSymmInProof_32 : 2 * τ₀ + 2 * sc.τ ≤ 1 / 2) (hpr : eventProbability (fun o => lieLeNorm X o ≠ κ (c o) + lieLeNorm X' o) ≤ τ₀) :
    dist (J.Y X ⊞₂ entropyFiltration w.A.toGaussianGeometry c) (J'.Y X' ⊞₂ entropyFiltration w.A.toGaussianGeometry c) ≤
      22 * sc.e + 4 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T := by
  have hτ : 0 < sc.τ := sc.valuePos_2
  have hLeTransIdentity_56 : 0 ≤ τ₀ := le_trans (AbsSubLeExpectEqSumDivCardTheory.valueNonneg_6 _) hpr
  have hq0Impl : (0 : ℝ) < m₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m₁)
  have hConstantCoeffEqZero_2 : (0 : ℝ) < m₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m₂)
  have hDepGtIdentity : sc.ω.EvalGtNcardCondition (1 / 2) fun P =>
      dist (w.A.reduceFiltration P (J.Y X) ⊞₂ w.A.reduceFiltration P (entropyFiltration w.A.toGaussianGeometry c))
        (w.A.reduceFiltration P (J'.Y X') ⊞₂ w.A.reduceFiltration P (entropyFiltration w.A.toGaussianGeometry c)) ≤
          2 * sc.e + 4 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T := by
    have n₁ : sc.ω.EvalGtNcardCondition sc.e _ := J.names X hX
    have n₂ : sc.ω.EvalGtNcardCondition sc.e _ := J'.names X' hX'
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω n₁ n₂)
      (by linarith [le_trans sc.addLeLog (one_div_le_one_div_of_le (by norm_num) sc.tEqLeSelfPowLe)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.naturalInProof P hP
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have hnPImpl : sc.n * Real.log P ≤ sc.T :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 hPY) (Nat.cast_nonneg _)).trans sc.hLogLeT
    have hSumMemRange : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
      push_cast
      exact pow_le_pow_left₀ (by positivity) hPY _
    have hmqImpl : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / m₁ ≤ sc.τ / 10 := by
      rw [div_le_iff₀ hq0Impl]
      linarith only [hSumMemRange, J.hat]
    have hPowEqBy_2 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / m₂ ≤ sc.τ / 10 := by
      rw [div_le_iff₀ hConstantCoeffEqZero_2]
      linarith only [hSumMemRange, J'.hat]
    obtain ⟨E', hInfinitePlaceIdentity, hAlgebraMapToAlgebra, hEImpl, -⟩ := zModLeDist hX' indepInProof_47 (fun _ => (0 : ℤ)) (b := 0)
      (fun _ => by simp) ((P : ℕ) ^ sc.n)
    obtain ⟨E'', hE''⟩ := zModLePow (m := (P : ℕ) ^ sc.n) hX
    obtain ⟨E, hBallIdentity_2⟩ : ∃ E : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n),
        E = fun ω => E' ω + ((κ (c ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) := ⟨_, rfl⟩
    have squarefreeInProof_10 : IsUniformLocal E := by
      rw [hBallIdentity_2]
      exact (Indep.mvPolynomialDvdAeval hInfinitePlaceIdentity hAlgebraMapToAlgebra fun d => Equiv.addRight ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n))).1
    have idealSpan_49 : eventProbability (fun ω => E ω ≠ submoduleInProof_2 ((P : ℕ) ^ sc.n) (lieLeNorm X) ω) ≤ sc.τ / 10 + τ₀ := by
      have hsum := AbsSubLeExpectEqSumDivCardTheory.addBound_5 (B := fun ω => E' ω ≠ submoduleInProof_2 ((P : ℕ) ^ sc.n) (lieLeNorm X') ω)
        (C := fun ω => lieLeNorm X ω ≠ κ (c ω) + lieLeNorm X' ω)
        (A := fun ω => E ω ≠ submoduleInProof_2 ((P : ℕ) ^ sc.n) (lieLeNorm X) ω) ?_
      · linarith
      · intro ω hB hC hA
        apply hA
        push_neg at hB hC
        simp only [submoduleInProof_2] at hB ⊢
        rw [hBallIdentity_2]
        beta_reduce
        rw [hC, hB]
        push_cast
        ring
    have hFinrankEqBy : eventProbability (fun ω => E'' ω ≠ E ω) ≤ 2 * τ₀ + 2 * sc.τ := by
      have := ZModCondition_2.integralBoundEqZero hE'' (⟨squarefreeInProof_10, idealSpan_49⟩ : ZModCondition_2 (sc.τ / 10 + τ₀) E (lieLeNorm X))
      linarith
    have d₁ := h₁ E'' ⟨hE''.1, by linarith [hE''.2]⟩
    have d₂ := h₂ E' ⟨hInfinitePlaceIdentity, by linarith⟩
    have supportEqUpdate := w.distLeMul_7 P J.of_applyInProof J.le_one hE''.1 squarefreeInProof_10 hFinrankEqBy isSymmInProof_32 hnPImpl
    have hcone : w.coneImpl P sc.n a E ⊞₂ entropyFiltration (w.A.res P) c = w.coneImpl P sc.n a E' ⊞₂ entropyFiltration (w.A.res P) c := by
      simp only [PairMemDomUpperData.coneImpl, dif_pos h7]
      rw [← (w.core P).rangeStepEq hc, ← (w.core P).coneIdentityMatrixEq, ← (w.core P).coneIdentityMatrixEq]
      congr 1
      rw [hBallIdentity_2]
      have := ZeroFreeHalfPlane.Cone.spanRangeIdentity_3 (w.sys P h7) (fun d => ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n))) J.of_applyInProof
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) hInfinitePlaceIdentity hAlgebraMapToAlgebra
      simpa only [one_smul] using this
    rw [resIdentity_4 P hc]
    have t₁ : dist (w.A.reduceFiltration P (J.Y X) ⊞₂ entropyFiltration (w.A.res P) c) (w.coneImpl P sc.n a E'' ⊞₂ entropyFiltration (w.A.res P) c) ≤
        sc.e + 0 := by
      refine le_trans (distBound _ _ _ _) ?_
      rw [dist_self]
      exact add_le_add d₁ le_rfl
    have t₂ : dist (w.coneImpl P sc.n a E'' ⊞₂ entropyFiltration (w.A.res P) c) (w.coneImpl P sc.n a E ⊞₂ entropyFiltration (w.A.res P) c) ≤
        4 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T + 0 := by
      refine le_trans (distBound _ _ _ _) ?_
      rw [dist_self]
      exact add_le_add supportEqUpdate le_rfl
    have t₃ : dist (w.coneImpl P sc.n a E ⊞₂ entropyFiltration (w.A.res P) c) (w.A.reduceFiltration P (J'.Y X') ⊞₂ entropyFiltration (w.A.res P) c) ≤
        sc.e + 0 := by
      rw [hcone]
      refine le_trans (distBound _ _ _ _) ?_
      rw [dist_self, dist_comm]
      exact add_le_add d₂ le_rfl
    have t := dist_triangle4 (w.A.reduceFiltration P (J.Y X) ⊞₂ entropyFiltration (w.A.res P) c) (w.coneImpl P sc.n a E'' ⊞₂ entropyFiltration (w.A.res P) c)
      (w.coneImpl P sc.n a E ⊞₂ entropyFiltration (w.A.res P) c) (w.A.reduceFiltration P (J'.Y X') ⊞₂ entropyFiltration (w.A.res P) c)
    linarith
  have hH : H c ≤ sc.G := by
    have h1 := logBound_3 hc
    have h2 : Real.log (Fintype.card Δ) ≤ sc.T := by
      rcases Nat.eq_zero_or_pos (Fintype.card Δ) with h0 | h0
      · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]; linarith [sc.tEqLeSelfPowLe]
      · calc Real.log (Fintype.card Δ) ≤ Real.log (Real.exp sc.T) :=
              Real.log_le_log (by exact_mod_cast h0) hcard
          _ = sc.T := Real.log_exp _
    linarith [sc.maxBound]
  have hG : 100 ≤ sc.G := le_trans sc.tEqLeSelfPowLe sc.maxBound
  have he : 0 < sc.e := sc.valuePos
  have he1 : sc.e ≤ 1 := le_trans sc.addLeLog (by rw [div_le_one (by linarith [sc.tEqLeSelfPowLe])]; linarith [sc.tEqLeSelfPowLe])
  have hF0 : (entropyFiltration w.A.toGaussianGeometry c).firstMoment = 0 := (w.A.toGaussianGeometry.normIdentity (setoidKer hc)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have hSquarefreeIdentity : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := algebraMapInProof_9 w hc hsq he he1 (by rw [hSquarefreeIdentity]; exact hH)
  rw [hSquarefreeIdentity] at hFa
  have hsG : √sc.G ≤ sc.G :=
    calc √sc.G = √sc.G * 1 := by ring
      _ ≤ √sc.G * √sc.G := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = sc.G := Real.mul_self_sqrt (by linarith)
  have key := w.distLeAdd_2 sc (J.approx X hX) (J'.approx X' hX') hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _)) (by positivity)
    (by linarith only [hsG, hG]) hDepGtIdentity
  linarith

theorem distBound_226 (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hQ' : (Q : ℝ) * sc.T ^ 10 ≤ Q') (hLogLePow_19 : Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ))
    (hT : TendstoNhdsCondition sc) (lab_2 : w.AtTopMeasureCondition sc Q a) (eInProof_4 : w.AtTopMeasureCondition sc Q' a) {W : MixedSampleSpace → ZMod Q'}
    {B : MixedSampleSpace → ZMod Q} {X : MixedSampleSpace → ZMod q} (hGt_26 : IsUniformLocal fun o => (W o, (B o, X o))) :
    dist (eInProof_4.Y (fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q')) ⊞₂ entropyFiltration w.A.toGaussianGeometry W)
      (lab_2.Y (fun o => B o + ((X o).val : ZMod Q)) ⊞₂ entropyFiltration w.A.toGaussianGeometry W) ≤ 2 / sc.T := by
  classical
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have hAevalGtElim : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hAevalAevalDistinct : (0 : ℝ) < Q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q')
  have hExpBound_10 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (by linarith)
  have hqQ : q ≤ Q := by
    have : (q : ℝ) ≤ Q := (le_mul_of_one_le_right (Nat.cast_nonneg q) hExpBound_10).trans hQ
    exact_mod_cast this
  have hAddBound_19 : Q ≤ Q' := by
    have : (Q : ℝ) ≤ Q' := (le_mul_of_one_le_right (Nat.cast_nonneg Q) hExpBound_10).trans hQ'
    exact_mod_cast this
  have hp : IsUniformLocal (pairVariables W (fun o => (B o, X o))) := hGt_26
  obtain ⟨hIsUnitEqBy, hIndepIffIdentity_6, coeffReverse⟩ := indepIff.1 hp
  have hp₂ : IsUniformLocal (pairVariables B X) := hIndepIffIdentity_6
  obtain ⟨hBuImpl, -, hIndepEqIndepIff_4⟩ := indepIff.1 hp₂
  have hOneIdentity_15 : IsUniformLocal fun o => B o + ((X o).val : ZMod Q) := by
    have := (Indep.mvPolynomialDvdAeval hBuImpl hIndepEqIndepIff_4 fun x : ZMod q => Equiv.addRight ((x.val : ℕ) : ZMod Q)).1
    simpa using this
  have hZModEqBy_8 : IsUniformLocal fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q') := by
    have := (Indep.mvPolynomialDvdAeval hIsUnitEqBy coeffReverse fun r : ZMod Q × ZMod q =>
      Equiv.addRight (((r.2.val : ℕ) : ZMod Q') + ((r.1.val : ℕ) : ZMod Q'))).1
    simpa [add_assoc] using this
  have hVW : Indep (fun o => B o + ((X o).val : ZMod Q)) W := by
    refine (Indep.mono coeffReverse (fun ω ω' e => e) ?_).symm
    intro ω ω' e
    simp only [Prod.mk.injEq] at e
    simp only [e.1, e.2]
  have hcard : (Fintype.card (ZMod Q') : ℝ) ≤ Real.exp sc.T := by
    rw [ZMod.card]
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = sc.T := Real.rpow_one _
    calc (Q' : ℝ) = Real.exp (Real.log Q') := (Real.exp_log hAevalAevalDistinct).symm
      _ ≤ Real.exp sc.T := Real.exp_le_exp.2 (hLogLePow_19.trans h1)
  have hpr : eventProbability (fun o => lieLeNorm (fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q')) o ≠
      ((W o).val : ℤ) + lieLeNorm (fun o => B o + ((X o).val : ZMod Q)) o) ≤ (q : ℝ) / Q + (Q : ℝ) / Q' := by
    have h₁ := MulModMulRightOfPredOrTheory.addBound_112 hBuImpl q
    have h₂ := MulModMulRightOfPredOrTheory.addBound_112 hIsUnitEqBy Q
    refine le_trans (AbsSubLeExpectEqSumDivCardTheory.addBound_5 (B := fun o => Q ≤ (B o).val + q) (C := fun o => Q' ≤ (W o).val + Q) ?_)
      (add_le_add h₁ h₂)
    intro o hB hC hA
    apply hA
    push_neg at hB hC
    have hx := (X o).val_lt
    have e₁ : (((X o).val : ℕ) : ZMod Q).val = (X o).val := ZMod.val_natCast_of_lt (by omega)
    have e₂ : (B o + (((X o).val : ℕ) : ZMod Q)).val = (B o).val + (X o).val := by
      rw [ZMod.val_add_of_lt (by rw [e₁]; omega), e₁]
    have e₃ : (((X o).val : ℕ) : ZMod Q').val = (X o).val := ZMod.val_natCast_of_lt (by omega)
    have e₄ : (((B o).val : ℕ) : ZMod Q').val = (B o).val := ZMod.val_natCast_of_lt (by omega)
    have e₅ : (W o + (((X o).val : ℕ) : ZMod Q')).val = (W o).val + (X o).val := by
      rw [ZMod.val_add_of_lt (by rw [e₃]; omega), e₃]
    have e₆ : (W o + (((X o).val : ℕ) : ZMod Q') + (((B o).val : ℕ) : ZMod Q')).val =
        (W o).val + (X o).val + (B o).val := by
      rw [ZMod.val_add_of_lt (by rw [e₅, e₄]; omega), e₅, e₄]
    simp only [lieLeNorm]
    rw [e₆, e₂]
    push_cast
    ring
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / sc.T := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r ≤ 1 / 100 := by rw [hr]; exact one_div_le_one_div_of_le (by norm_num) hTBound_2
  have realInProof_70 : r * sc.T = 1 := by rw [hr]; field_simp
  have hpowImpl : ∀ k : ℕ, (sc.T ^ k)⁻¹ = r ^ k := fun k => by rw [hr, one_div, inv_pow]
  have valuationInProof_89 : (q : ℝ) / Q ≤ r ^ 10 := by
    rw [← hpowImpl, div_le_iff₀ hAevalGtElim]
    calc (q : ℝ) = q * sc.T ^ 10 * (sc.T ^ 10)⁻¹ := by field_simp
      _ ≤ Q * (sc.T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right hQ (by positivity)
      _ = (sc.T ^ 10)⁻¹ * Q := mul_comm _ _
  have hInjectiveEqRingHom : (Q : ℝ) / Q' ≤ r ^ 10 := by
    rw [← hpowImpl, div_le_iff₀ hAevalAevalDistinct]
    calc (Q : ℝ) = Q * sc.T ^ 10 * (sc.T ^ 10)⁻¹ := by field_simp
      _ ≤ Q' * (sc.T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right hQ' (by positivity)
      _ = (sc.T ^ 10)⁻¹ * Q' := mul_comm _ _
  have hPowEqPowLePowOfLeOne_12 : r ^ 10 ≤ r ^ 8 := pow_le_pow_of_le_one hr0.le (by linarith) (by norm_num)
  have hPowEqBy_683 : r ^ 8 ≤ r ^ 2 / 6 := by
    have h6Impl : r ^ 6 ≤ r := pow_le_of_le_one hr0.le (by linarith) (by norm_num)
    have : r ^ 8 = r ^ 6 * r ^ 2 := by ring
    rw [this]
    nlinarith [pow_pos hr0 2]
  have he : sc.e ≤ r := by rw [hr]; exact sc.addLeLog
  have hEBound : sc.e / sc.T ≤ r ^ 2 := by
    rw [div_eq_mul_one_div, ← hr, sq]
    exact mul_le_mul_of_nonneg_right he hr0.le
  have tendstoAtTop_25 : sc.τ ≤ r ^ 8 := by
    have h1 := sc.hPowBound_2
    have h2 : (sc.e / sc.T) ^ 4 ≤ (r ^ 2) ^ 4 := pow_le_pow_left₀ (div_nonneg sc.valuePos.le hT0Impl.le) hEBound 4
    have h3 : (r ^ 2) ^ 4 = r ^ 8 := by ring
    linarith
  have hLtOfLtOfLeIdentity_13 : 0 < sc.τ := sc.valuePos_2
  set x := 2 * ((q : ℝ) / Q + (Q : ℝ) / Q') + 2 * sc.τ with hx
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hSubalgebraEqPowNonneg : x ≤ 6 * r ^ 8 := by rw [hx]; linarith
  have hx2 : x ≤ r ^ 2 := by linarith
  have hxh : x ≤ 1 / 2 := by nlinarith [pow_pos hr0 2]
  have hsx : √x ≤ r := by
    calc √x ≤ √(r ^ 2) := Real.sqrt_le_sqrt hx2
      _ = r := Real.sqrt_sq hr0.le
  have hxTImpl : x * sc.T ≤ √x := by
    have hSqrtEqSqrtPos_2 := Real.sqrt_nonneg x
    calc x * sc.T = √x * (√x * sc.T) := by rw [← mul_assoc, Real.mul_self_sqrt hx0]
      _ ≤ √x * (r * sc.T) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsx hT0Impl.le) hSqrtEqSqrtPos_2
      _ = √x := by rw [realInProof_70, mul_one]
  have hf := mulBoundInProof_9 hx0 (u := 2 * r ^ 2) (by positivity) hxh
    (by nlinarith [pow_pos hr0 8]) hxTImpl
  have hE2Nonneg : sc.e ≤ r ^ 20 := by
    have h := hT.2.2
    rw [show (-20 : ℝ) = ((-20 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg,
      show (20 : ℤ) = ((20 : ℕ) : ℤ) by norm_num, zpow_natCast, hpowImpl] at h
    exact h
  have he2Impl : sc.e ≤ r ^ 2 := hE2Nonneg.trans (pow_le_pow_of_le_one hr0.le (by linarith) (by norm_num))
  have key := distLeAdd_66 eInProof_4 lab_2 hIsUnitEqBy.1 hcard hOneIdentity_15 hVW (fun d : ZMod Q' => (d.val : ℤ)) hZModEqBy_8
    (τ₀ := (q : ℝ) / Q + (Q : ℝ) / Q') (by rw [← hx]; linarith) hpr
  rw [← hx] at key
  have hPowEqLeTrans_3 : 2 / sc.T = 2 * r := by rw [hr]; ring
  rw [hPowEqLeTrans_3]
  nlinarith [pow_pos hr0 2]

end ArtinLSeries.ResidueFamilyEstimates.LeOneAddRightTheory


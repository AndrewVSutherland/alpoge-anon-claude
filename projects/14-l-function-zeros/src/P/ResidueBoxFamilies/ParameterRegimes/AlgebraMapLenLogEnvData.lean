module
public import P.ResidueBoxFamilies.ParameterRegimes.AlgebraMapMatrixSqrtData
public import P.GaloisPrimeEstimates.WitnessContexts.LogBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FilterExpCondition.NSideTheory_2
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory ArtinLSeries.FilterExpCondition

def maxNonneg (algebraMapInProof matrixInProof_11 cS : ℕ) (c₁ : ℝ) : ℕ := 10 ^ 6 * (algebraMapInProof + matrixInProof_11 + cS + ⌈c₁⌉₊ + 1)

structure AlgebraMapLenLogEnvData (algebraMapInProof c : ℕ) (Θ : ℝ) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (m : ℕ) (M : ℝ) (e e' : ℕ → ℕ) (G : ℕ)
    (N len : ℝ) : Prop where
  leTransLe : 10 ^ 9 ≤ Θ
  tEqLeSelfPowLe : 10 ^ 5000 ≤ sc.T
  hPowBound_7 : ∀ n ≤ c, Θ ^ n ≤ sc.T
  hLogLeMul : (c : ℝ) * Real.log sc.T ≤ 3 * Θ
  T_pow : ∀ n ≤ c, sc.T ^ n ≤ h
  hValuePos_2 : 0 < η
  hLe_3 : η ≤ Θ ^ (-(c : ℝ))
  hPowBound_68 : o₁ sc ≤ Θ ^ (-((c : ℝ) / 243))
  hMBound_5 : 2 ≤ M
  hCardLePow : M * (4 * Θ) ≤ sc.T ^ (1 / 1000 : ℝ)
  addBound_122 : (m : ℝ) ^ 2 ≤ Θ
  expBound_3 : N ≤ 2 * Θ
  expNonneg : 0 ≤ len
  finBound : len ≤ N
  hOneBound_17 : 1 ≤ e 0
  eqvInProof_4 : ∀ s ≤ m, e 0 ≤ e s ∧ e s ≤ e' s
  realInProof_25 : ∀ s ≤ m, (e' s : ℝ) ≤ Θ
  powLeCur : (Θ ^ 4) ^ algebraMapInProof * Θ ^ 20 ≤ (matrixValuationSubring algebraMapInProof Θ : ℝ)
  submoduleMatrixBound : (matrixValuationSubring algebraMapInProof Θ : ℝ) ≤ 2 * ((Θ ^ 4) ^ algebraMapInProof * Θ ^ 20)
  powBoundInProof_9 : Θ ^ ((c : ℝ) / 2) ≤ minSqrt sc G (matrixValuationSubring algebraMapInProof Θ)
  mulBoundInProof_18 : minSqrt sc G (matrixValuationSubring algebraMapInProof Θ) ≤ sc.T
  hValueNonneg_7 : 0 ≤ sqrtLog_4 (minSqrt sc G (matrixValuationSubring algebraMapInProof Θ))
  hMinSqrtLePow : sqrtLog_4 (minSqrt sc G (matrixValuationSubring algebraMapInProof Θ)) ≤ Θ ^ (-((c : ℝ) / 10))
  t_eq : (generalTypeAdjoin algebraMapInProof h Θ : ℝ) = algebraMapToNNReal h Θ / matrixValuationSubring algebraMapInProof Θ
  hLe_6 : h / Θ ^ (4 * algebraMapInProof + 10) ≤ (generalTypeAdjoin algebraMapInProof h Θ : ℝ)
  wLeV : (generalTypeAdjoin algebraMapInProof h Θ : ℝ) ≤ 2 * h / Θ ^ (4 * algebraMapInProof + 10)

theorem algebraMapCard (algebraMapInProof c : ℕ) (hc : 10 ^ 6 * (algebraMapInProof + 1) ≤ c) {Θ : ℝ} {w : PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ}
    (hm : 1 ≤ m) (H : SqrtData (c : ℝ) c Θ w sc h η m f e e' G E ρ o ε lo U δ zc)
    (hL : ∀ S ∈ L, 1 ≤ S ∧ S ≤ m) (hN : L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), (e' s - e s)) :
    AlgebraMapLenLogEnvData algebraMapInProof c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length := by
  classical
  have env := H.env
  have hΘ : (10 : ℝ) ^ 9 ≤ Θ := H.leTransLe
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := le_trans (one_le_pow₀ (by norm_num)) hΘ
  have hFrameIdentity_4 : (0 : ℝ) < Θ := lt_of_lt_of_le one_pos hOneStrictBound_2
  have hValueNonneg_67 : (20 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have coefficientNormInProof_3 : (10 : ℝ) ^ 5000 ≤ sc.T := env.subfieldIdentity_2.1
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) coefficientNormInProof_3
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have hLogBound_37 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hPowLeT : Θ ^ c ≤ sc.T := env.hPowBound_10
  have isPreconnectedInProof_12 : sc.T ^ c ≤ h := env.maxBound
  have listHeightLog : 0 ≤ h := le_trans (pow_nonneg hT0Impl.le _) isPreconnectedInProof_12
  have hPc : Θ ^ (c : ℝ) ≤ sc.T := by rw [Real.rpow_natCast]; exact hPowLeT
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hAlgebraMapLeT : ((4 * algebraMapInProof + 21 : ℕ) : ℝ) ≤ (c : ℝ) / 2 := by
    have h1 : ((10 ^ 6 * (algebraMapInProof + 1) : ℕ) : ℝ) ≤ c := by exact_mod_cast hc
    have h2 : (0 : ℝ) ≤ algebraMapInProof := Nat.cast_nonneg algebraMapInProof
    push_cast at h1 ⊢
    linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have he0 : 1 ≤ e 0 := by
    have hf := H.floor
    have h5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hDvdIdentity : 0 < ((m : ℝ) + 1) * Real.log 5 := mul_pos (by positivity) h5
    have hcTImpl : 0 ≤ (c : ℝ) * Real.log sc.T := mul_nonneg hc0 hLogBound_37
    rcases Nat.eq_zero_or_pos (e 0) with h0 | h0
    · rw [h0] at hf
      push_cast at hf
      linarith
    · exact h0
  have he'0 : (1 : ℝ) ≤ e' 0 := by rw [H.aevalIffSumAlgEquiv]; exact_mod_cast he0
  have hm2Impl : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
  have hPowIdentity_76 : (m : ℝ) ^ 2 ≤ Θ :=
    le_trans (le_mul_of_one_le_right (by positivity) he'0) (H.realInProof_25 0 (Nat.zero_le _))
  have hLogEqHmono : ∀ s ≤ m, (e' s : ℝ) ≤ Θ := fun s hs =>
    le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hm2Impl) (H.realInProof_25 s hs)
  have hmono : ∀ s ≤ m, e 0 ≤ e s := by
    intro s hs
    induction s with
    | zero => exact le_rfl
    | succ k ih =>
      have hg := H.completionIdentity k (by omega)
      exact le_trans (ih (by omega)) (by omega)
  have hS : (L.sum : ℝ) ≤ (m : ℝ) * ∑ s ∈ Finset.range (m + 1), (e' s : ℝ) := by
    have h1 : L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), e' s :=
      hN.trans (Nat.mul_le_mul_left _ (Finset.sum_le_sum fun s _ => Nat.sub_le _ _))
    exact_mod_cast h1
  have hsum : (m : ℝ) * ((m : ℝ) * ∑ s ∈ Finset.range (m + 1), (e' s : ℝ)) ≤ ((m : ℝ) + 1) * Θ := by
    rw [← mul_assoc, Finset.mul_sum]
    calc ∑ s ∈ Finset.range (m + 1), (m : ℝ) * m * e' s
        ≤ ∑ _s ∈ Finset.range (m + 1), Θ := Finset.sum_le_sum fun s hs => by
          have h1 := H.realInProof_25 s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
          nlinarith
      _ = ((m : ℝ) + 1) * Θ := by simp
  have hX : (m : ℝ) * ∑ s ∈ Finset.range (m + 1), (e' s : ℝ) ≤ 2 * Θ := by
    refine le_of_mul_le_mul_left (hsum.trans ?_) (by linarith : (0 : ℝ) < m)
    nlinarith [mul_nonneg (sub_nonneg.2 hm1) hFrameIdentity_4.le]
  have realInProof_47 : (1 : ℝ) ≤ Fintype.card Λ := by exact_mod_cast Fintype.card_pos
  have hcard : (Fintype.card (Λ × Fin (m + 1)) : ℝ) = (Fintype.card Λ : ℝ) * ((m : ℝ) + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hLogEqBy_172 : (c : ℝ) * Real.log sc.T ≤ 3 * Θ := by
    have h1 := H.mulBoundInProof_2
    have h2 := H.lo_le
    have h3 : 0 ≤ (sc.n : ℝ) * Real.log sc.Y :=
      mul_nonneg (Nat.cast_nonneg _) (le_trans zero_le_one sc.oneLeLog_8)
    linarith
  have ho₁ : o₁ sc ≤ Θ ^ (-((c : ℝ) / 243)) := by
    have e1 : o₁ sc = sc.T ^ (-(1 / 243 : ℝ)) := by
      unfold o₁ ResidueFamilyEstimates.oneInProof; norm_num
    have e2 : Θ ^ (-((c : ℝ) / 243)) = (Θ ^ (c : ℝ)) ^ (-(1 / 243 : ℝ)) := by
      rw [← Real.rpow_mul hFrameIdentity_4.le]; congr 1; ring
    rw [e1, e2]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hPc (by norm_num)
  have hxe : (Θ ^ 4) ^ algebraMapInProof * Θ ^ 20 = Θ ^ (4 * algebraMapInProof + 20) := by rw [← pow_mul, ← pow_add]
  have hx1 : (1 : ℝ) ≤ (Θ ^ 4) ^ algebraMapInProof * Θ ^ 20 := by rw [hxe]; exact one_le_pow₀ hOneStrictBound_2
  have hAlgebraMapEqUnfold : (Θ ^ 4) ^ algebraMapInProof * Θ ^ 20 ≤ (matrixValuationSubring algebraMapInProof Θ : ℝ) := by unfold matrixValuationSubring; exact Nat.le_ceil _
  have hkle : (matrixValuationSubring algebraMapInProof Θ : ℝ) ≤ 2 * ((Θ ^ 4) ^ algebraMapInProof * Θ ^ 20) := by
    unfold matrixValuationSubring; exact (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have hk0Impl : (0 : ℝ) < matrixValuationSubring algebraMapInProof Θ := lt_of_lt_of_le one_pos (hx1.trans hAlgebraMapEqUnfold)
  have hA2 : Θ ^ ((c : ℝ) / 2) * Θ ^ ((c : ℝ) / 2) = Θ ^ (c : ℝ) := by
    rw [← Real.rpow_add hFrameIdentity_4]; congr 1; ring
  have hCoefEqSumNonneg : 2 * (matrixValuationSubring algebraMapInProof Θ : ℝ) ≤ Θ ^ ((c : ℝ) / 2) := by
    calc 2 * (matrixValuationSubring algebraMapInProof Θ : ℝ) ≤ 4 * Θ ^ (4 * algebraMapInProof + 20) := by rw [← hxe]; linarith
      _ ≤ Θ * Θ ^ (4 * algebraMapInProof + 20) := by gcongr; linarith
      _ = Θ ^ ((4 * algebraMapInProof + 21 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast, show 4 * algebraMapInProof + 21 = (4 * algebraMapInProof      + 20) + 1 by ring, pow_succ]; ring
      _ ≤ Θ ^ ((c : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le          hOneStrictBound_2 hAlgebraMapLeT
  have hJImpl : Θ ^ ((c : ℝ) / 2) ≤ minSqrt sc G (matrixValuationSubring algebraMapInProof Θ) := by
    unfold minSqrt
    refine le_min ?_ ?_
    · rw [le_div_iff₀ (by linarith)]
      calc Θ ^ ((c : ℝ) / 2) * (2 * (matrixValuationSubring algebraMapInProof Θ : ℝ)) ≤ Θ ^ ((c : ℝ) / 2) * Θ ^ ((c : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hCoefEqSumNonneg (by positivity)
        _ = Θ ^ (c : ℝ) := hA2
        _ ≤ 2 ^ G := H.hPowBound_5
    · exact (Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2 (by linarith)).trans hPc
  have hJ0Impl : 0 < minSqrt sc G (matrixValuationSubring algebraMapInProof Θ) := lt_of_lt_of_le (by positivity) hJImpl
  have hϖ : sqrtLog_4 (minSqrt sc G (matrixValuationSubring algebraMapInProof Θ)) ≤ Θ ^ (-((c : ℝ) / 10)) := by
    generalize minSqrt sc G (matrixValuationSubring algebraMapInProof Θ) = J at hJImpl hJ0Impl ⊢
    unfold sqrtLog_4
    have hs : Real.sqrt J * Real.sqrt J = J := Real.mul_self_sqrt hJ0Impl.le
    have hs0 : 0 ≤ Real.sqrt J := Real.sqrt_nonneg J
    have differentiableOnEqExp : Real.log J ≤ 2 * Real.sqrt J := by
      have h1 := Real.log_le_rpow_div hJ0Impl.le (by norm_num : (0 : ℝ) < 1 / 2)
      rw [← Real.sqrt_eq_rpow] at h1
      linarith [show Real.sqrt J / (1 / 2) = 2 * Real.sqrt J by ring]
    have hsA : Θ ^ ((c : ℝ) / 4) ≤ Real.sqrt J := by
      have h1 := Real.sqrt_le_sqrt hJImpl
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hFrameIdentity_4.le] at h1
      have e4 : (c : ℝ) / 4 = (c : ℝ) / 2 * (1 / 2) := by ring
      rw [e4]; exact h1
    have hu0 : 0 ≤ Θ ^ (-((c : ℝ) / 10)) := by positivity
    have hu : (Θ ^ (-((c : ℝ) / 10))) ^ 2 * Θ ^ ((c : ℝ) / 4) = Θ ^ ((c : ℝ) / 20) := by
      rw [sq, ← Real.rpow_add hFrameIdentity_4, ← Real.rpow_add hFrameIdentity_4]; congr 1; ring
    have memComplSingletonIff : (20 : ℝ) ≤ Θ ^ ((c : ℝ) / 20) := by
      have h1 : (1 : ℝ) ≤ (c : ℝ) / 20 := by
        have := hAlgebraMapLeT; push_cast at this; linarith
      calc (20 : ℝ) ≤ Θ := hValueNonneg_67
        _ = Θ ^ (1 : ℝ) := (Real.rpow_one Θ).symm
        _ ≤ Θ ^ ((c : ℝ) / 20) := Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2 h1
    have hmainImpl : 10 * Real.log J ≤ (Θ ^ (-((c : ℝ) / 10))) ^ 2 * J := by
      calc 10 * Real.log J ≤ 20 * Real.sqrt J := by linarith
        _ ≤ ((Θ ^ (-((c : ℝ) / 10))) ^ 2 * Θ ^ ((c : ℝ) / 4)) * Real.sqrt J := by
          rw [hu]; exact mul_le_mul_of_nonneg_right memComplSingletonIff hs0
        _ ≤ ((Θ ^ (-((c : ℝ) / 10))) ^ 2 * Real.sqrt J) * Real.sqrt J := by gcongr
        _ = (Θ ^ (-((c : ℝ) / 10))) ^ 2 * J := by rw [mul_assoc, hs]
    rw [Real.sqrt_le_left hu0, div_le_iff₀ hJ0Impl]
    exact hmainImpl
  have hLamNonneg_2 : 0 ≤ algebraMapToNNReal h Θ := by unfold algebraMapToNNReal; positivity
  have ht : (generalTypeAdjoin algebraMapInProof h Θ : ℝ) = algebraMapToNNReal h Θ / matrixValuationSubring algebraMapInProof Θ := by
    show (((algebraMapToNNReal h Θ / matrixValuationSubring algebraMapInProof Θ).toNNReal : ℝ≥0) : ℝ) = _
    exact Real.coe_toNNReal _ (div_nonneg hLamNonneg_2 (Nat.cast_nonneg _))
  have hP : (0 : ℝ) < Θ ^ (4 * algebraMapInProof + 10) := by positivity
  have hsplit : Θ ^ (4 * algebraMapInProof + 20) = Θ ^ (4 * algebraMapInProof + 10) * Θ ^ 10 := by ring
  have hPlace_2 : h / Θ ^ (4 * algebraMapInProof + 10) ≤ (generalTypeAdjoin algebraMapInProof h Θ : ℝ) := by
    rw [ht, div_le_div_iff₀ hP hk0Impl]
    unfold algebraMapToNNReal
    calc h * (matrixValuationSubring algebraMapInProof Θ : ℝ) ≤ h * (2 * Θ ^ (4 * algebraMapInProof + 20)) := by
          rw [← hxe]; exact mul_le_mul_of_nonneg_left hkle listHeightLog
      _ = 2 * h * Θ ^ 10 * Θ ^ (4 * algebraMapInProof + 10) := by rw [hsplit]; ring
  have htle : (generalTypeAdjoin algebraMapInProof h Θ : ℝ) ≤ 2 * h / Θ ^ (4 * algebraMapInProof + 10) := by
    rw [ht, div_le_div_iff₀ hk0Impl hP]
    unfold algebraMapToNNReal
    calc 2 * h * Θ ^ 10 * Θ ^ (4 * algebraMapInProof + 10) = 2 * h * Θ ^ (4 * algebraMapInProof + 20) := by rw [hsplit]; ring
      _ ≤ 2 * h * (matrixValuationSubring algebraMapInProof Θ : ℝ) := by
          rw [← hxe]; exact mul_le_mul_of_nonneg_left hAlgebraMapEqUnfold (by positivity)
  exact
    { leTransLe := hΘ
      tEqLeSelfPowLe := coefficientNormInProof_3
      hPowBound_7 := fun n hn => (pow_le_pow_right₀ hOneStrictBound_2 hn).trans hPowLeT
      hLogLeMul := hLogEqBy_172
      T_pow := fun n hn => (pow_le_pow_right₀ coefficientNormInProof hn).trans isPreconnectedInProof_12
      hValuePos_2 := env.hValuePos_2
      hLe_3 := env.hLe_3
      hPowBound_68 := ho₁
      hMBound_5 := by
        rw [hcard]
        nlinarith [mul_nonneg (sub_nonneg.2 realInProof_47) (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
      hCardLePow := by
        rw [hcard]
        have h1 := H.hCardLePow
        push_cast at h1
        linarith
      addBound_122 := hPowIdentity_76
      expBound_3 := hS.trans hX
      expNonneg := Nat.cast_nonneg _
      finBound := by exact_mod_cast List.length_le_sum_of_one_le L fun i hi => (hL i hi).1
      hOneBound_17 := he0
      eqvInProof_4 := fun s hs => ⟨hmono s hs, H.addLeLog s hs⟩
      realInProof_25 := hLogEqHmono
      powLeCur := hAlgebraMapEqUnfold
      submoduleMatrixBound := hkle
      powBoundInProof_9 := hJImpl
      mulBoundInProof_18 := by unfold minSqrt; exact min_le_right _ _
      hValueNonneg_7 := by unfold sqrtLog_4; exact Real.sqrt_nonneg _
      hMinSqrtLePow := hϖ
      t_eq := ht
      hLe_6 := hPlace_2
      wLeV := htle }

end ArtinLSeries.FilterExpCondition.NSideTheory_2

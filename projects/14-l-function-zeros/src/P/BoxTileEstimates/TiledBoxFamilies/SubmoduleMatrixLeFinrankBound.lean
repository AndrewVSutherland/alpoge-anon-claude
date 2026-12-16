module
public import P.BoxTileEstimates.TiledBoxFamilies.SubmoduleZMod2
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData
public import P.RationalPointApproximation.BoxShearEstimates.PowBound3
public import P.RationalPointApproximation.BoxShearEstimates.ResEqDist

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.FamilyOperations

theorem powLeL_6 {s G T R₁ D₁ L : ℝ} {c₁ c : ℕ} (hs1 : 1 ≤ s) (hG : 100 ≤ G) (coefficientNormInProof : 1 ≤ T)
    (hPowBound_127 : R₁ ≤ G ^ 7) (hPowBound_73 : D₁ = 10 ^ 6 * (((c₁ + 2 : ℕ) : ℝ) + 3) * G ^ 2) (hValueNonneg_120 : 0 ≤ R₁)
    (hc : 100 * (c₁ + 15) ≤ c) (hΛ : (s * G * T) ^ c ≤ L) : (s * (R₁ + D₁ + 1) * T) ^ 100 ≤ L := by
  have hG1Impl : (1 : ℝ) ≤ G := by linarith
  obtain ⟨Y, hKAlgebraMap⟩ : ∃ Y : ℝ, Y = s * G * T := ⟨_, rfl⟩
  rw [← hKAlgebraMap] at hΛ
  have hsG : G ≤ s * G := le_mul_of_one_le_left (by positivity) hs1
  have hMulEqLeMulOfOneLeRight_13 : s * G ≤ s * G * T := le_mul_of_one_le_right (by positivity) coefficientNormInProof
  have hHahnSeriesIdentity : (100 : ℝ) ≤ Y := by rw [hKAlgebraMap]; linarith
  have hY0Impl : (1 : ℝ) ≤ Y := by linarith
  obtain ⟨M, infinitePlaceMult_12⟩ : ∃ M : ℝ, M = 10 ^ 6 * (((c₁ + 2 : ℕ) : ℝ) + 3) + 2 := ⟨_, rfl⟩
  have hPowEqPowLePowRight_113 : G ^ 2 ≤ G ^ 7 := pow_le_pow_right₀ hG1Impl (by norm_num)
  have hPowEqMulLeMulOfNonnegRight_2 : (1 : ℝ) ≤ G ^ 7 := one_le_pow₀ hG1Impl
  have hc0 : (0 : ℝ) ≤ ((c₁ + 2 : ℕ) : ℝ) + 3 := by positivity
  have hM0Impl : 0 ≤ M := by rw [infinitePlaceMult_12]; positivity
  have h1 : R₁ + D₁ + 1 ≤ M * G ^ 7 := by
    have hD : D₁ ≤ 10 ^ 6 * (((c₁ + 2 : ℕ) : ℝ) + 3) * G ^ 7 := by
      rw [hPowBound_73]; gcongr
    have e1 : M * G ^ 7 = 10 ^ 6 * (((c₁ + 2 : ℕ) : ℝ) + 3) * G ^ 7 + 2 * G ^ 7 := by rw [infinitePlaceMult_12]; ring
    rw [e1]; linarith
  have hPowEqLeSelfPow_33 : s ≤ s ^ 7 := le_self_pow₀ hs1 (by norm_num)
  have hLe_56 : T ≤ T ^ 7 := le_self_pow₀ coefficientNormInProof (by norm_num)
  have h2 : s * (R₁ + D₁ + 1) * T ≤ M * Y ^ 7 := by
    have e1 : Y ^ 7 = s ^ 7 * G ^ 7 * T ^ 7 := by rw [hKAlgebraMap]; ring
    rw [e1]
    have hs0 : 0 ≤ s := by linarith
    have hT0Impl : 0 ≤ T := by linarith
    calc s * (R₁ + D₁ + 1) * T ≤ s * (M * G ^ 7) * T := by gcongr
      _ = M * (s * G ^ 7 * T) := by ring
      _ ≤ M * (s ^ 7 * G ^ 7 * T ^ 7) := by gcongr
  have h3 : M ≤ Y ^ (c₁ + 8) := by
    have hb := one_add_mul_le_pow (a := (99 : ℝ)) (by norm_num) (c₁ + 5)
    have e2 : (1 + 99 : ℝ) = 100 := by norm_num
    rw [e2] at hb
    have hmarkedImpl : (100 : ℝ) ^ (c₁ + 8) = 100 ^ 3 * 100 ^ (c₁ + 5) := by ring
    have hPowEqPowLePowLeft_16 : (100 : ℝ) ^ (c₁ + 8) ≤ Y ^ (c₁ + 8) := pow_le_pow_left₀ (by norm_num) hHahnSeriesIdentity _
    have h4 : M ≤ (100 : ℝ) ^ (c₁ + 8) := by
      rw [hmarkedImpl, infinitePlaceMult_12]; push_cast at hb ⊢; linarith
    linarith
  have hClosedBallMembership : 0 ≤ s * (R₁ + D₁ + 1) * T := by
    have : 0 ≤ D₁ := by rw [hPowBound_73]; positivity
    have hs0 : 0 ≤ s := by linarith
    have hT0Impl : 0 ≤ T := by linarith
    positivity
  have h4 : s * (R₁ + D₁ + 1) * T ≤ Y ^ (c₁ + 15) := by
    have hPowEqPowLtOne : (0 : ℝ) ≤ Y ^ 7 := by positivity
    calc s * (R₁ + D₁ + 1) * T ≤ M * Y ^ 7 := h2
      _ ≤ Y ^ (c₁ + 8) * Y ^ 7 := by gcongr
      _ = Y ^ (c₁ + 15) := by rw [← pow_add]
  calc (s * (R₁ + D₁ + 1) * T) ^ 100 ≤ (Y ^ (c₁ + 15)) ^ 100 := by gcongr
    _ = Y ^ (100 * (c₁ + 15)) := by rw [← pow_mul, mul_comm]
    _ ≤ Y ^ c := pow_le_pow_right₀ hY0Impl hc
    _ ≤ L := hΛ

open Classical in
theorem submoduleMatrixLeFinrankBound (c₁ : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} (e : InjectiveElimCondition Unit Empty σ) {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α))
    {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν), 3 ≤ k → (k : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) →
    ∀ {H : ℝ}, 1 ≤ H → (∀ v, (|ν v| : ℝ) ≤ H) → Real.log H ≤ sc.T ^ (1 / 100 : ℝ) →
    H * sc.T ^ c * Q (e.lo ()) ≤ Q (e.up ()) →
    ∀ σ' : ℝ≥0, 1 ≤ σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, GcdCondition ν (s, 1) → (|s| : ℝ) ≤ H → sc.e ≤ (sc.T ^ c)⁻¹ →
    ∀ B : MixedSampleSpace → Box Q, IsUniformLocal B →
      sc.ω.EvalGtNcardCondition (1 / 8) (fun P =>
        ∀ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), SubmoduleCondition_2 sc.τ E (fun α => lieLeNorm fun o => B o α) →
          (Function.Injective fun v => ((ν v : ℤ) : AlgebraicClosureZMod P)) → (∀ v, (((s - ν v : ℤ)) : AlgebraicClosureZMod P) ≠ 0) →
          ∀ z : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F,
            (∀ v, z (((ν v : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) =
              σ' • (w.coneImpl P sc.n (st (e.up ())) (fun ω => E (e.up ()) ω +
                  ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E (e.lo ()) ω) ⊞₂
                w.coneImpl P sc.n (st (e.lo ())) (E (e.lo ())))) →
            dist (w.A.reduceFiltration P ((aevalEqAlgebraMap hν (s, 1) σ' R fun v =>
                famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v)).Y B))
              (((k : ℝ≥0) * σ')⁻¹ • frobeniusLimit (P : ℕ)
                (Finset.univ.image fun v => (((ν v : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) z
                (((s : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) ≤
              (sc.T ^ c₁)⁻¹ + 20 / σ') := by
  classical
  obtain ⟨isAdicCompleteIdeal_2, hA⟩ := TsubTsubLeInvRpowTheory.powBoundInProof_172 (c₁ + 2)
  refine ⟨max isAdicCompleteIdeal_2 (100 * (c₁ + 30)), ?_⟩
  intro c hc σ _ _ w sc e Q _ st J k ν hν hk3 hkT H hH realInProof_57 logInProof_157 hQ σ' hσ' hΛ R hR1 hR2Impl s hs realInProof_43 he B hB
  have hCNotMemAdjoin : isAdicCompleteIdeal_2 ≤ c := le_trans (le_max_left _ _) hc
  have hLeTransIdentity_13 : 100 * (c₁ + 30) ≤ c := le_trans (le_max_right _ _) hc
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hIndepGt : sc.T ≤ sc.G := sc.maxBound
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hG1Impl : (1 : ℝ) ≤ sc.G := by linarith
  have hs1 : (1 : ℝ) ≤ (σ' : ℝ) := by exact_mod_cast hσ'
  have hs0 : (0 : ℝ) < (σ' : ℝ) := by linarith
  have hTr : sc.T ^ (1 / 100 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 100 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  set o : ℝ := (sc.T ^ (c₁ + 2))⁻¹ with heightOneSpectrumValuationIdentity
  have hT2Impl : (10000 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have hPowEqPowLePowLeft_19 : sc.T ^ 2 ≤ sc.T ^ (c₁ + 2) := pow_le_pow_right₀ coefficientNormInProof (by omega)
  have hScEqHT_2 : (1 : ℝ) ≤ sc.T ^ c₁ := one_le_pow₀ coefficientNormInProof
  have hONonneg_2 : 0 ≤ o := by positivity
  have hPowEqInvAnti_4 : o ≤ (sc.T ^ 2)⁻¹ := inv_anti₀ (by positivity) hPowEqPowLePowLeft_19
  have hPowEqOneDiv : (sc.T ^ 2)⁻¹ ≤ 1 / 10000 := by rw [one_div]; exact inv_anti₀ (by norm_num) hT2Impl
  have hPrimrecSuccIdentity : o ≤ 1 := by linarith
  have resInProof_23 : 4 * o ≤ (sc.T ^ c₁)⁻¹ := by
    have h1 : o = (sc.T ^ c₁)⁻¹ * (sc.T ^ 2)⁻¹ := by rw [heightOneSpectrumValuationIdentity, pow_add, mul_inv]
    have h2 : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
    rw [h1]; nlinarith
  have hA' := fun v => hA c hCNotMemAdjoin e J (u := ν v) hH (realInProof_57 v) hQ he B hB
  set R₁ : ℝ := ((R : ℝ) - 4) / σ' - o with invAnti_3
  set D₁ : ℝ := 10 ^ 6 * (((c₁ + 2 : ℕ) : ℝ) + 3) * sc.G ^ 2 with invAnti_4
  have hIcoInclusion : (σ' : ℝ) * (R₁ + o) = R - 4 := by
    rw [show R₁ + o = ((R : ℝ) - 4) / σ' by rw [invAnti_3]; ring]; field_simp
  have subgroupInProof_13 : sc.G ≤ sc.G ^ 4 := le_self_pow₀ hG1Impl (by norm_num)
  have mvPolynomialInProof_45 : sc.G ^ 5 = sc.G * sc.G ^ 4 := by ring
  have ofComplexInProof_7 : sc.G ^ 5 - 2 ≤ ((R : ℝ) - 4) / σ' := by
    rw [le_div_iff₀ hs0]; nlinarith
  have hAddEqBy_219 : 2 * sc.G + 1 ≤ R₁ := by
    have : 100 * sc.G ≤ sc.G ^ 5 := by nlinarith
    rw [invAnti_3]; nlinarith
  have hOneLeIffNeZeroIdentity_4 : 1 ≤ R₁ := by linarith
  have hLeTransIdentity_24 : 0 ≤ D₁ := by positivity
  have matroidInProof_2 : (0 : ℝ) ≤ (R : ℝ) - 4 := by
    have hsG : sc.G ^ 5 ≤ (σ' : ℝ) * sc.G ^ 5 := le_mul_of_one_le_left (by positivity) hs1
    have h5 : sc.G ≤ sc.G ^ 5 := le_self_pow₀ hG1Impl (by norm_num)
    linarith
  have hPowBound_127 : R₁ ≤ sc.G ^ 7 := by
    have : ((R : ℝ) - 4) / σ' ≤ (R : ℝ) - 4 := div_le_self matroidInProof_2 hs1
    rw [invAnti_3]; linarith
  have hExpEqBy_9 : (k : ℝ) ≤ sc.T := hkT.trans hTr
  have hLogIdentity_376 : Real.log H ≤ sc.T := logInProof_157.trans hTr
  have hAddIdentity_289 : (σ' : ℝ) * (R₁ + o) + 4 ≤ R := by linarith
  have hAddIdentity_332 : (R : ℝ) ≤ σ' * (R₁ + o) + 5 := by linarith
  have hValueNonneg_120 : 0 ≤ R₁ := by linarith
  obtain ⟨r, -, hr1, hr2Impl⟩ := ArtinLSeries.BoxShearEstimates.MeasureTheoryBigOperatorsTheory_2.resEqDist (w := w) (sc := sc) (Γ := Box Q)
    (by omega : 0 < k) hExpEqBy_9 hν hH realInProof_57 hLogIdentity_376 hs ⟨by simpa using realInProof_43, by simpa using hH⟩ hσ' hOneLeIffNeZeroIdentity_4 hLeTransIdentity_24 hONonneg_2 hPrimrecSuccIdentity
    hAddIdentity_289 hAddIdentity_332 (powLeL_6 hs1 (hT.trans hIndepGt) coefficientNormInProof hPowBound_127 invAnti_4 hValueNonneg_120 (by omega) hΛ) (fun v => famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v)) B hB
    (fun v => (hA' v).1 R₁ D₁ hAddEqBy_219 (by rw [invAnti_4]))
  have hM := sc.ω.inductionOnEmptyMem Finset.univ (fun _ => o) _ (fun v _ => (hA' v).2)
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω hr2Impl hM) ?_ ?_
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hToSubringEqOne : (k : ℝ) * o ≤ 1 / 100 := by
      have h1 : (k : ℝ) * o ≤ sc.T * (sc.T ^ 2)⁻¹ := by
        have : (0 : ℝ) ≤ k := by positivity
        calc (k : ℝ) * o ≤ sc.T * o := by gcongr
          _ ≤ sc.T * (sc.T ^ 2)⁻¹ := by gcongr
      have h2 : sc.T * (sc.T ^ 2)⁻¹ = sc.T⁻¹ := by
        field_simp
      have h3 : sc.T⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hT
      linarith
    have hEncardEqLtOfLeOfLt : 1 / sc.T ≤ 1 / 100 := by
      rw [one_div, one_div]; exact inv_anti₀ (by norm_num) hT
    linarith
  · intro P _ hP E hE hinj zMod_271 z hz
    obtain ⟨hP1, hP2⟩ := hP
    have hsn : ∀ v, ((s : ℤ) : AlgebraicClosureZMod P) ≠ ((ν v : ℤ) : AlgebraicClosureZMod P) := by
      intro v h
      apply zMod_271 v
      push_cast
      rw [h, sub_self]
    have hmainImpl := hP1 hinj ((s : ℤ) : AlgebraicClosureZMod P) hsn (by simp) _ z hz
    have hvImpl : ∀ v, dist (w.A.reduceFiltration P ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v)).Y B))
          (w.coneImpl P sc.n (st (e.up ())) (fun ω => E (e.up ()) ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
            E (e.lo ()) ω) ⊞₂ w.coneImpl P sc.n (st (e.lo ())) (E (e.lo ()))) +
          |(w.coneImpl P sc.n (st (e.up ())) (fun ω => E (e.up ()) ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
            E (e.lo ()) ω) ⊞₂ w.coneImpl P sc.n (st (e.lo ())) (E (e.lo ()))).firstMoment| ≤ 2 * o := by
      intro v
      obtain ⟨h1, h2⟩ := hP2 v (Finset.mem_univ _) E hE
      linarith
    have hk0Impl : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have realInProof_78 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hvImpl v
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at realInProof_78
    have hDivLeDivOfNonnegRightIdentity_5 := div_le_div_of_nonneg_right realInProof_78 hk0Impl.le
    rw [mul_div_cancel_left₀ _ hk0Impl.ne'] at hDivLeDivOfNonnegRightIdentity_5
    have hlip : dist (w.A.reduceFiltration P ((aevalEqAlgebraMap hν (s, 1) σ' R fun v =>
        famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v)).Y B)) (w.A.reduceFiltration P r) ≤ o + 10 / σ' := by
      have := (ArithmeticGaussianGeometry.distBound_3 P).dist_le_mul ((aevalEqAlgebraMap hν (s, 1) σ' R fun v =>
        famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v)).Y B) r
      rw [NNReal.coe_one, one_mul] at this
      exact this.trans ((dist_comm _ _).le.trans hr1)
    calc _ ≤ _ := dist_triangle _ (w.A.reduceFiltration P r) _
      _ ≤ (o + 10 / σ') + ((2 * o) + o + 10 / σ') := by gcongr; exact hmainImpl.trans (by gcongr)
      _ ≤ (sc.T ^ c₁)⁻¹ + 20 / σ' := by
        have : (20 : ℝ) / σ' = 10 / σ' + 10 / σ' := by ring
        linarith

end ArtinLSeries.BoxTileEstimates

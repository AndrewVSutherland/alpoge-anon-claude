module
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.LocalResolutionDataLabAlgebraMapData
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.PowLeCard

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.IsGaloisIndicatorBiUnionApplyTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.ResidueInvariance

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem algebraMapEqTop_2 : ∀ c : ℕ, ∃ c' : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c' →
    ∀ (m r : ℕ) (lab : ℕ → (L ≃ₐ[ℚ] L)), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r → (r : ℝ) ≤ E.Z ^ 3 →
      ∃ G : BasisPrimesNeZeroData (E.w.linearIndependentMemSubmodule 1) E.w.algebraMapInProof, (G.q₀ : ℕ) = E.P ∧ G.n = r ∧ G.N = 2 ∧
        (∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) ∧ G.M 0 = E.top ∧
        AlgebraMapValuationSubringLabSize E.w G c (UltrafilterTendstoAtTopRepData.depth E.sc m) E.g E.p lab ∧
        ∀ k < G.n, IntegralIdentityLogCondition E.w E.sc m (G.submoduleInProof_18 k) ∧ IntegralIdentityLogCondition E.w E.sc m (G.M k) := by
  intro c
  refine ⟨c + 12, ?_⟩
  intro E epInProof_3 m r lab hm1 realInProof_34 hmn hr1 realInProof_42
  obtain ⟨hcR, hZT, -⟩ := epInProof_3
  have hMatrixEqLeTrans : 1 ≤ E.matrixInProof_11 := by omega
  have hcc : c ≤ E.matrixInProof_11 := by omega
  obtain ⟨hZImpl, ncardInProof_6, hAddLeZ, hd1Impl, cardinalInProof_2, hAlgebraMapEqBy_14⟩ := PowLeLeInvMulIffTheory.logEqExp E
  obtain ⟨hByIdentity_268, hLeInvMulIff_2, hPropDecidable, hByIdentity_108⟩ := PowLeLeInvMulIffTheory.oneLePow_21 E hMatrixEqLeTrans
  obtain ⟨hLtOfMulLtMulLeft, hY⟩ := PowLeLeInvMulIffTheory.powBoundInProof_17 E hMatrixEqLeTrans
  obtain ⟨hN1, hN2⟩ := PowLeLeInvMulIffTheory.addSubmonoidIffCoeff E hMatrixEqLeTrans realInProof_34 realInProof_42
  have hT : E.Z ^ 12 ≤ E.sc.T := le_trans (pow_le_pow_right₀ (by linarith) (by omega)) hZT
  obtain ⟨logNumberField_3, hCardEqDivLeIff, hu⟩ := PowLeLeInvMulIffTheory.powLeCard_8 E hMatrixEqLeTrans hcc realInProof_42 hT
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by linarith
  have hPNeBot : E.P ≠ 0 := (E.p.1.P).2.ne_zero
  have hMulIdentity_382 : 4 * E.υ * r = 4 * (E.υ * r) := by ring
  rw [hMulIdentity_382] at hN1
  have hMulIdentity_492 : 2 * E.υ * r = 2 * (E.υ * r) := by ring
  have hPowEqCeilLtAddOne_5 : (⌈E.Z ^ 5⌉₊ : ℝ) < E.Z ^ 5 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hPowEqBy_748 : E.Z ^ 5 + 1 ≤ E.Z ^ 5 * 3 / 2 := by
    have : (100 : ℝ) ≤ E.Z ^ 5 := le_trans hZImpl (le_self_pow₀ (by linarith) (by norm_num))
    linarith
  have hB0 : NeZero (E.P ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r)) := ⟨pow_ne_zero _ hPNeBot⟩
  have hR' : NeZero (E.P ^ ⌈E.Z ^ 2⌉₊) := ⟨pow_ne_zero _ hPNeBot⟩
  have logMax_18 : ∀ k, NumberField.house ((((fun _ : ℕ => ((E.P : ℕ) : 𝓞 L)) k : 𝓞 L)) : L) ≤ (E.P : ℝ) := by
    intro k
    have : ((((E.P : ℕ) : 𝓞 L)) : L) = (((E.P : ℕ) : ℤ) : L) := by push_cast; rfl
    simp only [this, NumberField.house_intCast]
    simp
  have hAlgebraMapEqBy_58 : E.w.algebraMapInProof ^ 4 * (E.P : ℝ) ≤ ((((E.p.1.P : ℕ)) ^ E.υ : ℕ) : ℝ) := by
    push_cast
    exact hu
  have hAlgebraMapBound_12 : E.w.algebraMapInProof ^ 4 * (E.P : ℝ) * ((((E.p.1.P : ℕ)) ^ (2 * E.υ * r) * E.P ^ ⌈E.Z ^ 2⌉₊ : ℕ) : ℝ) ≤
      ((E.P ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) : ℕ) : ℝ) := by
    push_cast
    calc E.w.algebraMapInProof ^ 4 * (E.P : ℝ) * ((E.P : ℝ) ^ (2 * E.υ * r) * (E.P : ℝ) ^ ⌈E.Z ^ 2⌉₊)
        ≤ (E.P : ℝ) ^ E.υ * ((E.P : ℝ) ^ (2 * E.υ * r) * (E.P : ℝ) ^ ⌈E.Z ^ 2⌉₊) := by gcongr
      _ = (E.P : ℝ) ^ (E.υ + 2 * E.υ * r + ⌈E.Z ^ 2⌉₊) := by ring
      _ ≤ _ := pow_le_pow_right₀ hP1 (by rw [hMulIdentity_492]; omega)
  have hdvd : (E.p.1.P : ℕ) ^ E.υ ∣ E.P ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) :=
    pow_dvd_pow _ (by rw [hMulIdentity_492]; omega)
  obtain ⟨G, hq, he, hn, hN, hB, hR, hπ, -, -⟩ := BasisPrimesNeZeroData.isRatLeSqrt (b := E.w.linearIndependentMemSubmodule 1) (c := E.w.algebraMapInProof)
    E.p.1.P E.υ r 2 (E.P ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r)) (E.P ^ ⌈E.Z ^ 2⌉₊)
    (fun _ => ((E.P : ℕ) : 𝓞 L)) (E.P : ℝ) (E.w.algebraMapInProof_5.algebraMapInProof_12 1) hByIdentity_268 (by linarith) logMax_18 hAlgebraMapEqBy_58 hAlgebraMapBound_12 hdvd
    (fun _ : MixedSampleSpace => ()) ⟨∅, fun _ _ _ => rfl⟩
  have hDepthIdentity_3 : (UltrafilterTendstoAtTopRepData.depth E.sc m).n = m := by
    simp [UltrafilterTendstoAtTopRepData.depth, min_eq_left hmn, max_eq_right hm1]
  have hQ : (E.P : ℝ) ^ ⌈E.Z ^ 2⌉₊ ≤ ((G.MatrixTraceCondition : ℕ) : ℝ) := by
    simp only [BasisPrimesNeZeroData.MatrixTraceCondition, hq, he, hn, hR]
    push_cast
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hP1)
  have hadm : ∀ a ≤ 2 * (E.υ * r), IntegralIdentityLogCondition E.w E.sc m (E.P ^ a * E.P ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r)) := by
    intro a ha
    refine ⟨?_, ?_⟩
    · push_cast
      calc E.sc.Y ^ m * E.sc.lo ≤ (E.P : ℝ) ^ ((E.υ + 1) * m) * (E.P : ℝ) ^ E.υ := by
            have hSubgroupZModEqSubmodule : E.sc.Y ^ m ≤ (E.P : ℝ) ^ ((E.υ + 1) * m) := by
              rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) hY m
            exact mul_le_mul hSubgroupZModEqSubmodule hPropDecidable (by linarith) (by positivity)
        _ = (E.P : ℝ) ^ ((E.υ + 1) * m + E.υ) := by ring
        _ ≤ (E.P : ℝ) ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) := pow_le_pow_right₀ hP1 (by rw [hMulIdentity_492]; omega)
        _ ≤ (E.P : ℝ) ^ a * (E.P : ℝ) ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) :=
            le_mul_of_one_le_left (by positivity) (one_le_pow₀ hP1)
    · have h1 := PowLeLeInvMulIffTheory.cardLePow_17 E (a := 1) (by norm_num) (by nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ E.Z) 3])
        (k := ⌈E.Z ^ 5⌉₊) (q := E.P ^ a * E.P ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r)) (by linarith)
        (Nat.pos_of_ne_zero (by simp [hPNeBot])) (by
          push_cast
          rw [← pow_add]
          exact pow_le_pow_right₀ hP1 (by rw [hMulIdentity_492] at *; omega))
      linarith
  refine ⟨G, by rw [hq], hn, hN, fun k => by rw [hπ, hq], ?_, ?_, ?_⟩
  · simp only [BasisPrimesNeZeroData.M, hq, he, hn, hB, Nat.sub_zero]
    show _ = E.P ^ ⌈E.Z ^ 5⌉₊
    rw [← pow_add]
    congr 1
    rw [hMulIdentity_492]
    omega
  · refine
      { logBound := ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.RpowNonnegCondition.unfoldInProof E.w (ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.RpowNonnegCondition.mono E.w hcc E.logBound)
          rfl rfl rfl rfl rfl rfl
        naturalInProof_6 := hq.symm
        hLabEqZero := ?_
        hSubalgebraBound := ?_
        card_le := ?_
        hCardBound_2 := ?_
        hCardBound_4 := ?_
        expIdentityBound := ?_
        hPowBound_12 := ?_
        size_le := ?_ }
    · intro k _
      rw [hπ]
      have hs : lab (G.n - 1 - k) • ((E.P : ℕ) : 𝓞 L) = ((E.P : ℕ) : 𝓞 L) :=
        map_natCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) (lab (G.n - 1 - k))) E.P
      rw [hs, map_natCast]
      exact CharP.cast_eq_zero _ _
    · rw [hq]
      show (E.P : ℝ) ≤ E.sc.T
      have : E.Z ≤ E.Z ^ 12 := le_self_pow₀ (by linarith) (by norm_num)
      linarith
    · rw [hn]
      show ((r : ℝ) + 2) * (Fintype.card E.w.D : ℝ) ≤ E.sc.T
      have hPowEqLeTrans_7 : 2 ≤ E.Z ^ 3 := le_trans (by norm_num) (le_trans hZImpl (le_self_pow₀ (by linarith) (by norm_num)))
      have h1 : ((r : ℝ) + 2) * (Fintype.card E.w.D : ℝ) ≤ (2 * E.Z ^ 3) * E.Z := by
        gcongr
        linarith
      have h2 : (2 * E.Z ^ 3) * E.Z ≤ E.Z ^ 12 := by
        have h8Impl : 2 ≤ E.Z ^ 8 := le_trans (by norm_num) (le_trans hZImpl (le_self_pow₀ (by linarith) (by norm_num)))
        calc (2 * E.Z ^ 3) * E.Z ≤ E.Z ^ 8 * E.Z ^ 4 := by
              rw [show (2 * E.Z ^ 3) * E.Z = 2 * E.Z ^ 4 by ring]
              gcongr
          _ = E.Z ^ 12 := by ring
      linarith
    · simp only [BasisPrimesNeZeroData.u, hq, he]
      push_cast
      exact logNumberField_3
    · simp only [BasisPrimesNeZeroData.u, hq, he, hn]
      push_cast
      exact hCardEqDivLeIff
    · intro P' hP'
      rw [hDepthIdentity_3, hn]
      exact PowLeLeInvMulIffTheory.cardBound_196 E hMatrixEqLeTrans realInProof_34 realInProof_42 hQ (by positivity) (E.sc.existsComputableEffectiveCase P' hP').2
    · rw [hDepthIdentity_3]
      exact PowLeLeInvMulIffTheory.powLeQ_3 E hMatrixEqLeTrans hcc realInProof_34 realInProof_42 hQ
    · simp only [BasisPrimesNeZeroData.S, BasisPrimesNeZeroData.u, BasisPrimesNeZeroData.MatrixTraceCondition, hq, he, hn, hB, hR]
      show ((r : ℝ) + 2) * (Fintype.card E.w.D : ℝ) * Real.log
        (((E.P ^ (2 * E.υ * r) * E.P ^ E.υ * E.P ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) *
          (E.P ^ (2 * E.υ * r) * E.P ^ ⌈E.Z ^ 2⌉₊) : ℕ) : ℝ)) ≤ E.sc.T
      have hk : 2 * E.υ * r + E.υ + (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) + (2 * E.υ * r + ⌈E.Z ^ 2⌉₊) ≤
          2 * ⌈E.Z ^ 5⌉₊ := by rw [hMulIdentity_492]; omega
      have hMulNonneg : ((2 * E.υ * r + E.υ + (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) + (2 * E.υ * r + ⌈E.Z ^ 2⌉₊) : ℕ) : ℝ) ≤
          3 * E.Z ^ 5 := by
        have : ((2 * E.υ * r + E.υ + (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) + (2 * E.υ * r + ⌈E.Z ^ 2⌉₊) : ℕ) : ℝ) ≤
            2 * (⌈E.Z ^ 5⌉₊ : ℝ) := by exact_mod_cast hk
        linarith
      have h1 := PowLeLeInvMulIffTheory.cardLePow_17 E (a := (r : ℝ) + 2) (by positivity) (by linarith) hMulNonneg
        (q := E.P ^ (2 * E.υ * r) * E.P ^ E.υ * E.P ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) *
          (E.P ^ (2 * E.υ * r) * E.P ^ ⌈E.Z ^ 2⌉₊))
        (Nat.pos_of_ne_zero (by simp [hPNeBot])) (by push_cast; apply le_of_eq; ring)
      linarith
  · intro k hk
    rw [hn] at hk
    refine ⟨?_, ?_⟩
    · simp only [BasisPrimesNeZeroData.submoduleInProof_18, hq, he, hn, hB]
      apply hadm
      have : 1 + 2 * (r - k - 1) ≤ 2 * r := by omega
      calc E.υ + 2 * E.υ * (r - k - 1) = E.υ * (1 + 2 * (r - k - 1)) := by ring
        _ ≤ E.υ * (2 * r) := Nat.mul_le_mul_left _ this
        _ = 2 * (E.υ * r) := by ring
    · simp only [BasisPrimesNeZeroData.M, hq, he, hn, hB]
      apply hadm
      calc 2 * E.υ * (r - k) ≤ 2 * E.υ * r := Nat.mul_le_mul_left _ (Nat.sub_le r k)
        _ = 2 * (E.υ * r) := by ring

end ArtinLSeries.IsGaloisIndicatorBiUnionApplyTheory

end

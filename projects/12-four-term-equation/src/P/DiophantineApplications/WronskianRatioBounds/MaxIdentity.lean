import P.DiophantineApplications.WronskianRatioBounds.ValuationNeZeroIffEq

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)

theorem mulStrictBound_15 [CharZero F] {c : Fin 4 → F} (hNeInProof : ∀ i, c i ≠ 0) (e : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (algebraMapInProof_147 : ∀ i j, i ≠ j → coordinateWronskian D c i j ≠ 0) (hR : FourTermEighthPowers.ToMultisetCondition D v δ c) {i j : Fin 4} (hi : i = 0 ∨ i = 1)
    (hj : j = 2 ∨ j = 3) (hmi : v (c i) = max (v (c 0)) (v (c 1))) (hmjImpl : v (c j) = max (v (c 2)) (v (c 3))) :
    (∀ l, v (c l) * v (coordinateWronskian D c 0 1) < v (c i) * univSup_11 D v c) ∧
      v (c i) * v (coordinateWronskian D c 2 3) < v (c j) * univSup_11 D v c := by
  set E := univSup_11 D v c with hBallIdentity_2
  set N := maxCoordinateValuation v c with hXIdentity_2
  have hvImpl : ∀ k, v (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff v).2 (hNeInProof k)
  have hle := leSupMemUnivLe_2 v c
  have hN : N ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hvImpl 0)) (hle 0))
  have inlInr : (0 : Γ) < N := zero_lt_iff.2 hN
  have hE : E ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (algebraMapInProof_147 0 1 (by decide))))
    (univSupBound D v c 0 1))
  have hNmax : N = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := maxIdentity_26 v c
  have e2 : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination -e
  have U : (∀ l, v (c l) * v (coordinateWronskian D c 0 1) < v (c i) * E) ∧ v (c i) * v (coordinateWronskian D c 2 3) < v (c j) * E ∧
      v (coordinateWronskian D c 0 1) < E ∧ v (coordinateWronskian D c 2 3) < E := by
    unfold FourTermEighthPowers.ToMultisetCondition at hR
    split_ifs at hR with hem
    · have hMaxEqDivLtOne : max (v (c 0)) (v (c 1)) < N := (div_lt_one₀ inlInr).1 (by simpa [FourTermEighthPowers.firstPairValuationRatio] using hem)
      have hMaxEqDivEqOneIffEq : max (v (c 2)) (v (c 3)) = N := by
        rw [hNmax] at hMaxEqDivLtOne ⊢
        rcases max_choice (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) with h | h
        · rw [h] at hMaxEqDivLtOne; exact absurd hMaxEqDivLtOne (lt_irrefl _)
        · rw [h]
      have hbe : v (c 2 ^ 8 - c 3 ^ 8) < N ^ 8 := by
        rw [e2]
        refine lt_of_le_of_lt (v.map_sub _ _) (max_lt ?_ ?_) <;> rw [map_pow] <;>
          exact pow_lt_pow_left₀ (lt_of_le_of_lt (by simp) hMaxEqDivLtOne) zero_le (by norm_num)
      obtain ⟨p2, p3Impl⟩ := leMaxLeftLeMaxRightEq v hN hMaxEqDivEqOneIffEq hbe
      have hp := hR.1
      simp only [FourTermEighthPowers.firstWronskianRatio, FourTermEighthPowers.firstPairValuationRatio, maxWronskianRatio, ← hBallIdentity_2, ← hXIdentity_2] at hp
      have hp' : v (coordinateWronskian D c 0 1) < max (v (c 0)) (v (c 1)) / N * E := by
        have := (div_lt_iff₀ (pow_pos inlInr 2)).1 hp
        rw [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hN)] at this
        exact this
      have hMatrixBound_9 : N * (max (v (c 0)) (v (c 1)) / N * E) = max (v (c 0)) (v (c 1)) * E := by
        rw [div_eq_mul_inv]
        calc N * (max (v (c 0)) (v (c 1)) * N⁻¹ * E) = (N * N⁻¹) * (max (v (c 0)) (v (c 1)) * E) := by ac_rfl
          _ = _ := by rw [mul_inv_cancel₀ hN, one_mul]
      have hLtOfLtOfLeIdentity_7 : v (coordinateWronskian D c 0 1) < E := lt_of_lt_of_le hp'
        (mul_le_of_le_one_left zero_le ((div_le_one₀ inlInr).2 hMaxEqDivLtOne.le))
      have h23 : N ^ 7 * v (coordinateWronskian D c 2 3) ≤ max (v (c 0)) (v (c 1)) ^ 7 * E := by
        have hq := congrArg v (powIdentity_185 D c e)
        rw [map_mul, map_pow, p2] at hq
        rw [hq]
        refine (v.map_sub _ _).trans (max_le ?_ ?_) <;> rw [map_mul, map_pow] <;>
          exact mul_le_mul' (pow_le_pow_left₀ zero_le (by simp) 7) (univSupBound D v c _ _)
      have h8Impl : max (v (c 0)) (v (c 1)) ^ 8 * E < N ^ 8 * E :=
        mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hMaxEqDivLtOne zero_le (by norm_num)) (zero_lt_iff.2 hE)
      refine ⟨fun l => ?_, ?_, hLtOfLtOfLeIdentity_7, ?_⟩
      · rw [hmi]
        calc v (c l) * v (coordinateWronskian D c 0 1) ≤ N * v (coordinateWronskian D c 0 1) := mul_le_mul_of_nonneg_right (hle l) zero_le
          _ < N * (max (v (c 0)) (v (c 1)) / N * E) := mulStrictBound_7 hN hp'
          _ = _ := hMatrixBound_9
      · rw [hmi, hmjImpl, hMaxEqDivEqOneIffEq]
        apply bLtC (a := N ^ 7)
        calc N ^ 7 * (max (v (c 0)) (v (c 1)) * v (coordinateWronskian D c 2 3))
            = max (v (c 0)) (v (c 1)) * (N ^ 7 * v (coordinateWronskian D c 2 3)) := mul_left_comm _ _ _
          _ ≤ max (v (c 0)) (v (c 1)) * (max (v (c 0)) (v (c 1)) ^ 7 * E) := mulBoundInProof_197 h23
          _ = max (v (c 0)) (v (c 1)) ^ 8 * E := by rw [← mul_assoc, ← pow_succ']
          _ < N ^ 8 * E := h8Impl
          _ = N ^ 7 * (N * E) := by rw [pow_succ, mul_assoc]
      · apply bLtC (a := N ^ 7)
        calc N ^ 7 * v (coordinateWronskian D c 2 3) ≤ max (v (c 0)) (v (c 1)) ^ 7 * E := h23
          _ < N ^ 7 * E := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hMaxEqDivLtOne zero_le (by norm_num))
              (zero_lt_iff.2 hE)
    · obtain ⟨hac, hnb, hnn, -⟩ := hR
      have hMaxEqLeAntisymm : max (v (c 0)) (v (c 1)) = N := le_antisymm (max_le (hle 0) (hle 1))
        ((one_le_div₀ inlInr).1 (not_lt.1 (by simpa [FourTermEighthPowers.firstPairValuationRatio] using hem)))
      have hA := leAntisymmFinCasesEq v c
      have hMaxEqLeAntisymm_2 : max (v (c 2)) (v (c 3)) = N := by
        have := hac
        simp only [FourTermEighthPowers.firstPairValuationRatio, hA] at this
        have h' := (div_eq_one_iff_eq hN).1 this
        simpa [existsFrameFlat] using h'
      have hbe : v (c 0 ^ 8 - c 1 ^ 8) < N ^ 8 := by
        simp only [FourTermEighthPowers.eighthPowerGapRatio, FourTermEighthPowers.eighthPowerDifference] at hnb
        exact (div_lt_one₀ (pow_pos inlInr 8)).1 hnb
      obtain ⟨p0, p1⟩ := leMaxLeftLeMaxRightEq v hN hMaxEqLeAntisymm hbe
      obtain ⟨p2, p3Impl⟩ := leMaxLeftLeMaxRightEq v hN hMaxEqLeAntisymm_2 (by rw [e2]; exact hbe)
      simp only [pairedWronskianRatio, maxWronskianRatio, ← hBallIdentity_2, ← hXIdentity_2] at hnn
      have hlt := (div_lt_div_iff_of_pos_right (pow_pos inlInr 2)).1 hnn
      have hAlgebraMapAlgebraicClosure : v (coordinateWronskian D c 0 1) < E := lt_of_le_of_lt (le_max_left _ _) hlt
      have hLtOfLeOfLtIdentity_3 : v (coordinateWronskian D c 2 3) < E := lt_of_le_of_lt (le_max_right _ _) hlt
      have hci : v (c i) = N := by rw [hmi, hMaxEqLeAntisymm]
      have hcj : v (c j) = N := by rw [hmjImpl, hMaxEqLeAntisymm_2]
      have hallImpl : ∀ l, v (c l) = N := fun l => by fin_cases l <;> assumption
      refine ⟨fun l => ?_, ?_, hAlgebraMapAlgebraicClosure, hLtOfLeOfLtIdentity_3⟩
      · rw [hallImpl l, hci]; exact mulStrictBound_7 hN hAlgebraMapAlgebraicClosure
      · rw [hci, hcj]; exact mulStrictBound_7 hN hLtOfLeOfLtIdentity_3
  exact ⟨U.1, U.2.1⟩

theorem finCasesEq_17 (b : Fin 4 → F) (k l : Fin 4) :
    coordinateWronskian D (existsFrameFlat b) k l = coordinateWronskian D b (![2, 3, 0, 1] k) (![2, 3, 0, 1] l) := by
  fin_cases k <;> fin_cases l <;> rfl

theorem leAntisymmFinCasesEq_2 (b : Fin 4 → F) : univSup_11 D v (existsFrameFlat b) = univSup_11 D v b := by
  apply le_antisymm
  · obtain ⟨k, l, h⟩ := univSupIdentity_3 D v (existsFrameFlat b)
    rw [← h, finCasesEq_17]; exact univSupBound D v b _ _
  · obtain ⟨k, l, h⟩ := univSupIdentity_3 D v b
    rw [← h]
    have e : ∀ m : Fin 4, ![2, 3, 0, 1] (![2, 3, 0, 1] m) = m := fun m => by fin_cases m <;> rfl
    have := univSupBound D v (existsFrameFlat b) (![2, 3, 0, 1] k) (![2, 3, 0, 1] l)
    rwa [finCasesEq_17, e, e] at this

theorem maxIdentity_50 [CharZero F] {b : Fin 4 → F} (s : FourTermEighthPowers.SubMatrixRelEqCases D b) (side : Bool)
    (hR : FourTermEighthPowers.ToMultisetCondition D v δ (FourTermEighthPowers.resultantIffRoots side b)) :
    (∀ i j, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) → v (b i) = max (v (b 0)) (v (b 1)) →
      v (b j) = max (v (b 2)) (v (b 3)) → v (coordinateWronskian D b i j) = univSup_11 D v b) ∧
    max (v (b 2)) (v (b 3)) * v (coordinateWronskian D b 0 1) < max (v (b 0)) (v (b 1)) * univSup_11 D v b ∧
    max (v (b 0)) (v (b 1)) * v (coordinateWronskian D b 2 3) < max (v (b 2)) (v (b 3)) * univSup_11 D v b := by
  obtain ⟨e, hNeInProof, -, algebraMapInProof_147⟩ := s
  have expBound_6 : ∃ i, (i = 0 ∨ i = 1) ∧ v (b i) = max (v (b 0)) (v (b 1)) := by
    rcases max_choice (v (b 0)) (v (b 1)) with h | h
    · exact ⟨0, Or.inl rfl, h.symm⟩
    · exact ⟨1, Or.inr rfl, h.symm⟩
  have expBound_7 : ∃ j, (j = 2 ∨ j = 3) ∧ v (b j) = max (v (b 2)) (v (b 3)) := by
    rcases max_choice (v (b 2)) (v (b 3)) with h | h
    · exact ⟨2, Or.inl rfl, h.symm⟩
    · exact ⟨3, Or.inr rfl, h.symm⟩
  obtain ⟨i0, hi0Impl, hCoeffNeMemSupportIff⟩ := expBound_6
  obtain ⟨j0Impl, hj0, hExpBound_24⟩ := expBound_7
  cases side
  · have hs : FourTermEighthPowers.resultantIffRoots false b = b := by simp [FourTermEighthPowers.resultantIffRoots]
    rw [hs] at hR
    obtain ⟨U1Impl, U2Impl⟩ := mulStrictBound_15 D v δ hNeInProof e algebraMapInProof_147 hR hi0Impl hj0 hCoeffNeMemSupportIff hExpBound_24
    refine ⟨fun i j hi hj hmi hmjImpl => valuationNeZeroIffEq D v δ hNeInProof e algebraMapInProof_147 hR hi hj hmi hmjImpl, ?_, ?_⟩
    · have := U1Impl j0Impl; rwa [hExpBound_24, hCoeffNeMemSupportIff] at this
    · rwa [hCoeffNeMemSupportIff, hExpBound_24] at U2Impl
  · have hs : FourTermEighthPowers.resultantIffRoots true b = existsFrameFlat b := by simp [FourTermEighthPowers.resultantIffRoots]
    rw [hs] at hR
    have hne' : ∀ i, existsFrameFlat b i ≠ 0 := fun i => by fin_cases i <;> simp [existsFrameFlat, hNeInProof]
    have e' : existsFrameFlat b 0 ^ 8 + existsFrameFlat b 3 ^ 8 = existsFrameFlat b 1 ^ 8 + existsFrameFlat b 2 ^ 8 := by
      simp [existsFrameFlat]; linear_combination -e
    have hOfReal : ∀ i j, i ≠ j → coordinateWronskian D (existsFrameFlat b) i j ≠ 0 := fun i j hij => by
      rw [finCasesEq_17]; apply algebraMapInProof_147
      fin_cases i <;> fin_cases j <;> simp_all
    have hA0Impl : existsFrameFlat b 0 = b 2 := rfl
    have hA1 : existsFrameFlat b 1 = b 3 := rfl
    have hA2 : existsFrameFlat b 2 = b 0 := rfl
    have hA3 : existsFrameFlat b 3 = b 1 := rfl
    have tr : ∀ i j, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) → v (b i) = max (v (b 0)) (v (b 1)) →
        v (b j) = max (v (b 2)) (v (b 3)) → v (coordinateWronskian D b i j) = univSup_11 D v b := by
      intro i j hi hj hmi hmjImpl
      have key : ∀ i' j', (i' = 0 ∨ i' = 1) → (j' = 2 ∨ j' = 3) → existsFrameFlat b i' = b j → existsFrameFlat b j' = b i →
          coordinateWronskian D (existsFrameFlat b) i' j' = -coordinateWronskian D b i j := by
        intro i' j' hi' hj' h1 h2
        simp only [coordinateWronskian, h1, h2]; ring
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      all_goals first
        | (have h := valuationNeZeroIffEq D v δ hne' e' hOfReal hR (i := 0) (j := 2) (Or.inl rfl) (Or.inl rfl)
              (by simpa [hA0Impl, hA1] using hmjImpl) (by simpa [hA2, hA3] using hmi)
           rw [key 0 2 (Or.inl rfl) (Or.inl rfl) rfl rfl, Valuation.map_neg, leAntisymmFinCasesEq_2] at h; exact h)
        | (have h := valuationNeZeroIffEq D v δ hne' e' hOfReal hR (i := 0) (j := 3) (Or.inl rfl) (Or.inr rfl)
              (by simpa [hA0Impl, hA1] using hmjImpl) (by simpa [hA2, hA3] using hmi)
           rw [key 0 3 (Or.inl rfl) (Or.inr rfl) rfl rfl, Valuation.map_neg, leAntisymmFinCasesEq_2] at h; exact h)
        | (have h := valuationNeZeroIffEq D v δ hne' e' hOfReal hR (i := 1) (j := 2) (Or.inr rfl) (Or.inl rfl)
              (by simpa [hA0Impl, hA1] using hmjImpl) (by simpa [hA2, hA3] using hmi)
           rw [key 1 2 (Or.inr rfl) (Or.inl rfl) rfl rfl, Valuation.map_neg, leAntisymmFinCasesEq_2] at h; exact h)
        | (have h := valuationNeZeroIffEq D v δ hne' e' hOfReal hR (i := 1) (j := 3) (Or.inr rfl) (Or.inr rfl)
              (by simpa [hA0Impl, hA1] using hmjImpl) (by simpa [hA2, hA3] using hmi)
           rw [key 1 3 (Or.inr rfl) (Or.inr rfl) rfl rfl, Valuation.map_neg, leAntisymmFinCasesEq_2] at h; exact h)
    refine ⟨tr, ?_, ?_⟩
    ·
      have sideInProof_7 : ∃ i', (i' = 0 ∨ i' = 1) ∧ v (existsFrameFlat b i') = max (v (existsFrameFlat b 0)) (v (existsFrameFlat b 1)) := by
        rcases max_choice (v (b 2)) (v (b 3)) with h | h
        · exact ⟨0, Or.inl rfl, by simpa [hA0Impl, hA1] using h.symm⟩
        · exact ⟨1, Or.inr rfl, by simpa [hA0Impl, hA1] using h.symm⟩
      have sideInProof_8 : ∃ j', (j' = 2 ∨ j' = 3) ∧ v (existsFrameFlat b j') = max (v (existsFrameFlat b 2)) (v (existsFrameFlat b 3)) := by
        rcases max_choice (v (b 0)) (v (b 1)) with h | h
        · exact ⟨2, Or.inl rfl, by simpa [hA2, hA3] using h.symm⟩
        · exact ⟨3, Or.inr rfl, by simpa [hA2, hA3] using h.symm⟩
      obtain ⟨i', hi', h1⟩ := sideInProof_7
      obtain ⟨j', hj', h2⟩ := sideInProof_8
      have U2Impl := (mulStrictBound_15 D v δ hne' e' hOfReal hR hi' hj' h1 h2).2
      rw [h1, h2, leAntisymmFinCasesEq_2, finCasesEq_17] at U2Impl
      simpa [hA0Impl, hA1, hA2, hA3] using U2Impl
    · have sideInProof_7 : ∃ i', (i' = 0 ∨ i' = 1) ∧ v (existsFrameFlat b i') = max (v (existsFrameFlat b 0)) (v (existsFrameFlat b 1)) := by
        rcases max_choice (v (b 2)) (v (b 3)) with h | h
        · exact ⟨0, Or.inl rfl, by simpa [hA0Impl, hA1] using h.symm⟩
        · exact ⟨1, Or.inr rfl, by simpa [hA0Impl, hA1] using h.symm⟩
      have sideInProof_8 : ∃ j', (j' = 2 ∨ j' = 3) ∧ v (existsFrameFlat b j') = max (v (existsFrameFlat b 2)) (v (existsFrameFlat b 3)) := by
        rcases max_choice (v (b 0)) (v (b 1)) with h | h
        · exact ⟨2, Or.inl rfl, by simpa [hA2, hA3] using h.symm⟩
        · exact ⟨3, Or.inr rfl, by simpa [hA2, hA3] using h.symm⟩
      obtain ⟨i', hi', h1⟩ := sideInProof_7
      obtain ⟨j', hj', h2⟩ := sideInProof_8
      have U1Impl := (mulStrictBound_15 D v δ hne' e' hOfReal hR hi' hj' h1 h2).1 j'
      rw [h1, h2, leAntisymmFinCasesEq_2, finCasesEq_17] at U1Impl
      simpa [hA0Impl, hA1, hA2, hA3] using U1Impl

end
end Arithmetic.TwoAdicEighthPowers

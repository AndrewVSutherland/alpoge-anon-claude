import P.DiophantineApplications.WronskianRatioBounds.UnivSup

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

theorem bLeC {a b c : Γ} (ha : a ≠ 0) (h : a * b ≤ a * c) : b ≤ c := by
  have := mul_le_mul_of_nonneg_left h (zero_le : (0 : Γ) ≤ a⁻¹)
  rwa [inv_mul_cancel_left₀ ha, inv_mul_cancel_left₀ ha] at this

theorem mulStrictBound_7 {a b c : Γ} (ha : a ≠ 0) (h : b < c) : a * b < a * c :=
  mul_lt_mul_of_pos_left h (zero_lt_iff.2 ha)

theorem mulBoundInProof_197 {a b c : Γ} (h : b ≤ c) : a * b ≤ a * c := mul_le_mul_of_nonneg_left h (zero_le : (0 : Γ) ≤ a)

section
variable {F : Type} [Field F] (v : Valuation F Γ)

theorem maxIdentity_26 (c : Fin 4 → F) : maxCoordinateValuation v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := existsExistsMemEqSupUniv v c
    rw [← hi]
    fin_cases i <;> simp
  · exact max_le (max_le (leSupMemUnivLe_2 v c 0) (leSupMemUnivLe_2 v c 1)) (max_le (leSupMemUnivLe_2 v c 2) (leSupMemUnivLe_2 v c 3))

theorem tBound_23 {x y : F} {T : Γ} (h : T ≤ v (x + y)) (hy : v y < T) : T ≤ v x := by
  rcases le_max_iff.1 (h.trans (v.map_add x y)) with h1 | h1
  · exact h1
  · exact absurd h1 (not_le.2 hy)

end


section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)

theorem tBound_17 {x y : F} {T : Γ} (h : T ≤ v (x + y)) (hx : v x < T) : T ≤ v y := by
  rw [add_comm] at h; exact tBound_23 v h hx

theorem bLtC {a b c : Γ} (h : a * b < a * c) : b < c :=
  not_le.1 fun h' => absurd h (not_lt.2 (mulBoundInProof_197 h'))

theorem valuationNeZeroIffEq [CharZero F] {c : Fin 4 → F} (hNeInProof : ∀ i, c i ≠ 0) (e : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (algebraMapInProof_147 : ∀ i j, i ≠ j → coordinateWronskian D c i j ≠ 0) (hR : FourTermEighthPowers.ToMultisetCondition D v δ c) {i j : Fin 4} (hi : i = 0 ∨ i = 1)
    (hj : j = 2 ∨ j = 3) (hmi : v (c i) = max (v (c 0)) (v (c 1))) (hmjImpl : v (c j) = max (v (c 2)) (v (c 3))) :
    v (coordinateWronskian D c i j) = univSup_11 D v c := by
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
  obtain ⟨U1Impl, U2Impl, hAlgebraMapAlgebraicClosure, hLtOfLeOfLtIdentity_3⟩ := U
  have hE1 : ∀ k l, v (coordinateWronskian D c k l) ≤ E := fun k l => univSupBound D v c k l
  have hki : ∀ k, (k = 0 ∨ k = 1) → v (c k) ≤ v (c i) := fun k hk => by
    rw [hmi]; rcases hk with rfl | rfl; exacts [le_max_left _ _, le_max_right _ _]
  have hlj : ∀ l, (l = 2 ∨ l = 3) → v (c l) ≤ v (c j) := fun l hl => by
    rw [hmjImpl]; rcases hl with rfl | rfl; exacts [le_max_left _ _, le_max_right _ _]
  have S1 : ∀ k l, (k = 0 ∨ k = 1) → v (coordinateWronskian D c k l) = E → v (coordinateWronskian D c i l) = E := by
    intro k l hk existsDenCast
    by_cases hki' : k = i
    · rw [← hki']; exact existsDenCast
    have hp : v (coordinateWronskian D c k i) = v (coordinateWronskian D c 0 1) := by
      rcases hk with rfl | rfl <;> rcases hi with rfl | rfl
      · exact absurd rfl hki'
      · rfl
      · exact valuationMapNegEq D v c 1 0
      · exact absurd rfl hki'
    have h1 : v (c i) * E ≤ v (c k * coordinateWronskian D c i l + c l * coordinateWronskian D c k i) := by
      rw [← mulEqAdd_64 D c k l i, map_mul, existsDenCast]
    have h2 : v (c l * coordinateWronskian D c k i) < v (c i) * E := by rw [map_mul, hp]; exact U1Impl l
    have h3 := tBound_23 v h1 h2
    rw [map_mul] at h3
    have h4 : v (c i) * E ≤ v (c i) * v (coordinateWronskian D c i l) :=
      h3.trans (mul_le_mul_of_nonneg_right (hki k hk) zero_le)
    exact le_antisymm (hE1 _ _) (bLeC (hvImpl i) h4)
  have S2Impl : ∀ l, (l = 2 ∨ l = 3) → v (coordinateWronskian D c i l) = E → v (coordinateWronskian D c i j) = E := by
    intro l hl hilImpl
    by_cases hLEqJ : l = j
    · rw [← hLEqJ]; exact hilImpl
    have hp : v (coordinateWronskian D c j l) = v (coordinateWronskian D c 2 3) := by
      rcases hl with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd rfl hLEqJ
      · exact valuationMapNegEq D v c 3 2
      · rfl
      · exact absurd rfl hLEqJ
    have h1 : v (c j) * E ≤ v (c i * coordinateWronskian D c j l + c l * coordinateWronskian D c i j) := by
      rw [← mulEqAdd_64 D c i l j, map_mul, hilImpl]
    have h2 : v (c i * coordinateWronskian D c j l) < v (c j) * E := by rw [map_mul, hp]; exact U2Impl
    have h3 := tBound_17 v h1 h2
    rw [map_mul] at h3
    have h4 : v (c j) * E ≤ v (c j) * v (coordinateWronskian D c i j) :=
      h3.trans (mul_le_mul_of_nonneg_right (hlj l hl) zero_le)
    exact le_antisymm (hE1 _ _) (bLeC (hvImpl j) h4)
  have key : ∀ k l, (k = 0 ∨ k = 1) → (l = 2 ∨ l = 3) → v (coordinateWronskian D c k l) = E → v (coordinateWronskian D c i j) = E :=
    fun k l hk hl h => S2Impl l hl (S1 k l hk h)
  have hdiag : ∀ k, v (coordinateWronskian D c k k) = 0 := fun k => by simp [coordinateWronskian]
  obtain ⟨k, l, existsDenCast⟩ := univSupIdentity_3 D v c
  have hPowLeT_2 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  have hltInProof : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by fin_cases l <;> simp
  rcases hPowLeT_2 with rfl | rfl | rfl | rfl <;> rcases hltInProof with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd (existsDenCast.symm.trans (hdiag _)) hE
    | exact key _ _ (by decide) (by decide) existsDenCast
    | exact key _ _ (by decide) (by decide) ((valuationMapNegEq D v c _ _).symm.trans existsDenCast)
    | exact absurd existsDenCast (ne_of_lt hAlgebraMapAlgebraicClosure)
    | exact absurd existsDenCast (ne_of_lt hLtOfLeOfLtIdentity_3)
    | exact absurd ((valuationMapNegEq D v c _ _).symm.trans existsDenCast) (ne_of_lt hAlgebraMapAlgebraicClosure)
    | exact absurd ((valuationMapNegEq D v c _ _).symm.trans existsDenCast) (ne_of_lt hLtOfLeOfLtIdentity_3)

end
end Arithmetic.TwoAdicEighthPowers

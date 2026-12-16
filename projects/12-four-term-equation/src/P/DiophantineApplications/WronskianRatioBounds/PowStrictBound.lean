import P.DiophantineApplications.WronskianRatioBounds.Arithmetic

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

theorem powStrictBound_29 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {D : Derivation K F F} {w : Valuation F Γ}
    {δ : F → F} {b : Fin 4 → F} {X : Γ} (h2 : w 2 < 1) (s : FourTermEighthPowers.SubMatrixRelEqCases D b) (h01Impl : w (b 0) < w (b 1))
    (hAddNeZero_2 : w (b 0) < w (b 3)) (hZImpl : FourTermEighthPowers.MaxNonnegativeFullCondition D w δ b X) (hL : w 2 * FourTermEighthPowers.inlIdentityInr D w b ^ 2 ≤ X) :
    w (b 1) < w (b 3) ∧ w 2 * w (b 3) ^ 4 ≤ w (b 1) ^ 4 := by
  obtain ⟨σ, hR, hz, hn⟩ := hZImpl
  have inlInr_2 : 0 < maxCoordinateValuation w b := zero_lt_iff.2 (valueNeZero_309 w s.ne)
  have hbe : w (b 0 ^ 8 - b 1 ^ 8) = w (b 1) ^ 8 := by
    rw [← map_pow]
    exact w.map_sub_eq_of_lt_right (by rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h01Impl zero_le' (by norm_num))
  have e' : b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8 := by linear_combination -s.eq
  have hem : FourTermEighthPowers.firstPairValuationRatio w b = w (b 1) / maxCoordinateValuation w b := by rw [FourTermEighthPowers.firstPairValuationRatio, max_eq_right h01Impl.le]
  have hnb : FourTermEighthPowers.eighthPowerGapRatio w b = FourTermEighthPowers.firstPairValuationRatio w b ^ 8 := by rw [FourTermEighthPowers.eighthPowerGapRatio, FourTermEighthPowers.eighthPowerDifference, hbe, hem, div_pow]
  have top : ∀ {M : Γ}, w (b 1) < M → w (b 2) < M → w (b 3) < M → maxCoordinateValuation w b < M := fun a1 a2 a3 => by
    obtain ⟨k, hk⟩ := existsExistsMemEqSupUniv w b
    rw [← hk]
    fin_cases k
    exacts [h01Impl.trans a1, a1, a2, a3]
  obtain ⟨rfl, M1Impl⟩ : σ = false ∧ FourTermEighthPowers.firstPairValuationRatio w b < 1 := by
    cases σ
    · refine ⟨rfl, by_contra fun z => ?_⟩
      have hR' : FourTermEighthPowers.ToMultisetCondition D w δ b := hR
      rw [FourTermEighthPowers.ToMultisetCondition, if_neg z, hnb] at hR'
      exact z ((pow_lt_one_iff_of_nonneg zero_le' (by norm_num)).1 hR'.2.1)
    · exfalso
      have hR' : FourTermEighthPowers.ToMultisetCondition D w δ (existsFrameFlat b) := hR
      by_cases z : FourTermEighthPowers.firstPairValuationRatio w (existsFrameFlat b) < 1
      · have z' : max (w (b 2)) (w (b 3)) / maxCoordinateValuation w (existsFrameFlat b) < 1 := z
        rw [leAntisymmFinCasesEq, div_lt_one₀ inlInr_2, max_lt_iff] at z'
        have := powStrictBound_30 w (hAddNeZero_2.trans z'.2) z'.2 z'.1
        rw [show b 0 ^ 8 + b 3 ^ 8 - b 2 ^ 8 = b 1 ^ 8 by linear_combination s.eq] at this
        exact (top (mStrictBound w this) z'.1 z'.2).false
      · rw [FourTermEighthPowers.ToMultisetCondition, if_neg z] at hR'
        have a1 : max (w (b 0)) (w (b 1)) / maxCoordinateValuation w (existsFrameFlat (existsFrameFlat b)) = 1 := hR'.1
        have a2 : w (b 2 ^ 8 - b 3 ^ 8) / maxCoordinateValuation w (existsFrameFlat b) ^ 8 < 1 := hR'.2.1
        rw [leAntisymmFinCasesEq, leAntisymmFinCasesEq, max_eq_right h01Impl.le] at a1
        rw [leAntisymmFinCasesEq, e', hbe, ← div_pow, a1, one_pow] at a2
        exact a2.false
  replace hz : FourTermEighthPowers.maxNonnegative_3 D w δ b = X ^ 2 := hz
  replace hn : FourTermEighthPowers.maxNonnegativeNonnegative D w δ b ≤ w 2 * X := hn
  have b1Impl : w (b 1) < maxCoordinateValuation w b := by rwa [hem, div_lt_one₀ inlInr_2] at M1Impl
  have matrixInProof_157 : max (w (b 2)) (w (b 3)) = maxCoordinateValuation w b := le_antisymm (max_le (leSupMemUnivLe_2 _ _ _) (leSupMemUnivLe_2 _ _ _))
    (le_of_not_gt fun z => (top b1Impl ((le_max_left _ _).trans_lt z) ((le_max_right _ _).trans_lt z)).false)
  obtain ⟨b2Impl, b3Impl⟩ := leMaxLeftLeMaxRightEq w inlInr_2.ne' matrixInProof_157 (by rw [e', hbe]; exact pow_lt_pow_left₀ b1Impl zero_le' (by norm_num))
  have M0 : 0 < FourTermEighthPowers.firstPairValuationRatio w b := by
    rw [hem]; exact zero_lt_iff.2 (div_ne_zero (w.ne_zero_iff.2 (s.ne 1)) inlInr_2.ne')
  have subalgebraInProof_4 : 0 < maxWronskianRatio D w b := zero_lt_iff.2 (valueNeZero_282 w s)
  have hspImpl : FourTermEighthPowers.inlIdentityInr D w b = maxWronskianRatio D w b / FourTermEighthPowers.firstPairValuationRatio w b := by
    rw [FourTermEighthPowers.inlIdentityInr, smallerPairValuationRatio, matrixInProof_157, max_eq_right h01Impl.le, min_eq_left b1Impl.le, hem]
  have h23 : w (coordinateWronskian D b 2 3) / maxCoordinateValuation w b ^ 2 ≤ FourTermEighthPowers.firstPairValuationRatio w b ^ 7 * maxWronskianRatio D w b := by
    have l : ∀ i, w (b i) ≤ w (b 1) → w (b i ^ 7 * coordinateWronskian D b i 3) ≤
        w (b 1) ^ 7 * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2) := fun i h => by
      rw [map_mul, map_pow]
      exact mul_le_mul' (pow_le_pow_left' h 7)
        (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) (Finset.mem_univ (i, 3)))
    have := w.map_sub_le (l 0 h01Impl.le) (l 1 le_rfl)
    rw [← powIdentity_340 D b s.eq, map_mul, map_pow, b2Impl, ← le_div_iff₀' (pow_pos inlInr_2 7)] at this
    rw [hem, maxWronskianRatio, div_pow, ← mul_div_assoc, div_mul_eq_mul_div, div_eq_mul_inv _ (maxCoordinateValuation w b ^ 2),
      div_eq_mul_inv _ (maxCoordinateValuation w b ^ 2)]
    exact mul_le_mul' this le_rfl
  have hnn : FourTermSeventhPowers.pairedWronskianRatio D w b = max (FourTermEighthPowers.firstWronskianRatio D w b) (w (coordinateWronskian D b 2 3) / maxCoordinateValuation w b ^ 2) := by
    rw [FourTermSeventhPowers.pairedWronskianRatio, FourTermEighthPowers.firstWronskianRatio, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, max_mul]
  have p0 := subgroupEquiv_20 K F D w δ b X h2 s M1Impl
  have submoduleInProof_20 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  rw [FourTermEighthPowers.maxNonnegativeNonnegative, hz] at hn
  rw [FourTermEighthPowers.maxNonnegative_3, FourTermEighthPowers.weightedWronskianRatio, hnb, if_neg (lt_irrefl _), max_eq_left zero_le',
    max_eq_left (mul_le_of_le_one_left' submoduleInProof_20)] at hz
  rw [hspImpl] at hL
  rw [b3Impl, ← le_div_iff₀ (pow_pos inlInr_2 4), ← div_pow, ← hem]
  refine ⟨b1Impl, ?_⟩
  generalize FourTermEighthPowers.firstPairValuationRatio w b = M at *
  generalize maxWronskianRatio D w b = E at *
  have q0 : 0 < (M * E) ^ 2 := pow_pos (mul_pos M0 subalgebraInProof_4) 2
  rw [show E ^ 4 * (M ^ 8) ^ 2 / (M ^ 4 * M ^ 8) = ((M * E) ^ 2) ^ 2 by
    rw [div_eq_iff (mul_pos (pow_pos M0 4) (pow_pos M0 8)).ne']
    simp only [← pow_mul, mul_pow, ← pow_add]
    rw [mul_comm (M ^ _) (E ^ _), mul_assoc, ← pow_add]] at hz
  have sq : ∀ {x y : Γ}, x ^ 2 ≤ y ^ 2 ↔ x ≤ y := pow_le_pow_iff_left₀ zero_le' zero_le' two_ne_zero
  have c1 := sq.1 ((le_max_right _ _).trans hz.le)
  have c3Impl := sq.1 ((le_max_left _ _).trans hz.le)
  rw [if_neg fun z => (c1.trans (sq.1 z)).not_gt (mul_lt_of_lt_one_left q0 h2)] at hn
  rw [hnn, max_mul, max_le_iff] at c3Impl
  have ofNatCond := (p0 c1 c3Impl.1 (hn.trans_lt (mul_lt_of_lt_one_left (q0.trans_le c1) h2))).2
  have ofNatCond_2 : w (coordinateWronskian D b 2 3) / maxCoordinateValuation w b ^ 2 * E < X := ((mul_le_mul' h23 le_rfl).trans_lt (by
    rw [show M ^ 7 * E * E = M ^ 5 * (M * E) ^ 2 by
      rw [mul_pow, ← mul_assoc, ← pow_add, mul_assoc, ← pow_two]]
    exact mul_lt_of_lt_one_left q0 (pow_lt_one₀ zero_le' M1Impl (by norm_num)))).trans_le c1
  have dvdRflAlg : X ≤ (M * E) ^ 2 := by
    rcases le_max_iff.1 hz.ge with z | z
    · rw [sq, hnn, max_mul] at z; exact (z.not_gt (max_lt ofNatCond ofNatCond_2)).elim
    · exact sq.1 z
  have dvdRflMk := hL.trans dvdRflAlg
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos M0 2), mul_pow, mul_right_comm, ← pow_add] at dvdRflMk
  exact le_of_mul_le_mul_right dvdRflMk (pow_pos subalgebraInProof_4 2)

end Arithmetic.TwoAdicEighthPowers

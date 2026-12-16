import P.DiophantineApplications.DirectionalValuations.Local

noncomputable section

namespace Arithmetic.FourTermEighthPowers

open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField

namespace haveIComapIdentity

def mk (r : ℝ) (n : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem multiplicativeIdentity {x : Γ} (hx : x ≠ 0) : x = mk (logLeNatAbs x) (-primrecSucc x) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp only [mk, logLeNatAbs, primrecSucc, hx, dite_false, WithZero.unzero_coe, neg_neg]
  rfl

theorem multiplicativeEqR (r : ℝ) (n : ℤ) : logLeNatAbs (mk r n) = r := by
  simp [logLeNatAbs, mk]

theorem primrecSuccIdentity_3 (r : ℝ) (n : ℤ) : primrecSucc (mk r n) = -n := by
  simp [primrecSucc, mk]

theorem iffWithZeroCoeLeCoe {r r' : ℝ} {n n' : ℤ} : mk r n ≤ mk r' n' ↔ r < r' ∨ (r = r' ∧ n ≤ n') := by
  simp only [mk, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  exact Prod.Lex.toLex_le_toLex

theorem toLexIff {r r' : ℝ} {n n' : ℤ} : mk r n < mk r' n' ↔ r < r' ∨ (r = r' ∧ n < n') := by
  simp only [mk, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  exact Prod.Lex.toLex_lt_toLex

theorem iIdentity_13 (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

theorem valueEqZero_810 {ι : Type} (f : ι → ℤ) (hfin : {d | f d ≠ 0}.Finite) (hsum : ∑ᶠ d, f d = 0)
    (hpos : ∀ d, 0 ≤ f d) (d0 : ι) : f d0 = 0 := by
  classical
  set s : Finset ι := hfin.toFinset ∪ {d0} with hs
  have hsub : Function.support f ⊆ ↑s := by
    intro d hd
    exact Finset.mem_union_left _ (hfin.mem_toFinset.mpr hd)
  rw [finsum_eq_sum_of_support_subset f hsub] at hsum
  have h1 := Finset.single_le_sum (fun i _ => hpos i) (show d0 ∈ s by simp [hs])
  have h2 := hpos d0
  have h3 := Finset.sum_nonneg (fun i (_ : i ∈ s) => hpos i)
  omega

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem normLtOne_7 (S : DualNumberInProof 2 K F D) {x y : F} (h : S.finsuppStrictBound x < S.finsuppStrictBound y) (d : S.Dir) :
    S.w d x < S.w d y := by
  have hy : y ≠ 0 := by rintro rfl; simp at h
  by_cases hx : x = 0
  · subst hx
    simp only [map_zero]
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy)
  have e1 := multiplicativeIdentity ((Valuation.ne_zero_iff S.finsuppStrictBound).mpr hx)
  have e2 := multiplicativeIdentity ((Valuation.ne_zero_iff S.finsuppStrictBound).mpr hy)
  rw [S.hPrimrecSuccEqZero] at e1 e2
  rw [e1, e2, toLexIff] at h
  have e3Impl := multiplicativeIdentity ((Valuation.ne_zero_iff (S.w d)).mpr hx)
  have e4 := multiplicativeIdentity ((Valuation.ne_zero_iff (S.w d)).mpr hy)
  rw [S.size] at e3Impl e4
  rw [e3Impl, e4, toLexIff]
  rcases h with h | ⟨_, h⟩
  · exact Or.inl h
  · simp at h

theorem primrecSuccNonneg_32 (S : DualNumberInProof 2 K F D) {g : F} (hg : g ≠ 0) (d : S.Dir)
    (h : S.w d g ≤ S.finsuppStrictBound g) : 0 ≤ primrecSucc (S.w d g) := by
  have e1 := multiplicativeIdentity ((Valuation.ne_zero_iff S.finsuppStrictBound).mpr hg)
  rw [S.hPrimrecSuccEqZero] at e1
  have e3Impl := multiplicativeIdentity ((Valuation.ne_zero_iff (S.w d)).mpr hg)
  rw [S.size] at e3Impl
  rw [e3Impl, e1, iffWithZeroCoeLeCoe] at h
  rcases h with h | ⟨_, h⟩
  · exact absurd h (lt_irrefl _)
  · omega

theorem derivEqFderiv (S : DualNumberInProof 2 K F D) {g : F} (hg : g ≠ 0) (d : S.Dir) (h : primrecSucc (S.w d g) = 0) :
    S.w d g = S.finsuppStrictBound g := by
  have e1 := multiplicativeIdentity ((Valuation.ne_zero_iff S.finsuppStrictBound).mpr hg)
  rw [S.hPrimrecSuccEqZero] at e1
  have e3Impl := multiplicativeIdentity ((Valuation.ne_zero_iff (S.w d)).mpr hg)
  rw [S.size] at e3Impl
  rw [e3Impl, h]
  exact e1.symm

def matrixEqOne_4 (w : Valuation F Γ) (a : Fin 4 → F) : Γ := max (w (a 0)) (w (a 1))

def prodEqMul (w : Valuation F Γ) (a : Fin 4 → F) : Γ := max (w (a 2)) (w (a 3))

def evalEqSuccAbove (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) : Γ :=
  Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2)

def mulMemToSubmodule (D : Derivation K F F) (a : Fin 4 → F) (i j : Fin 4) : F := coordinateWronskian D a i j / (a i * a j)

theorem maxIdentity_3 (w : Valuation F Γ) (a : Fin 4 → F) : maxCoordinateValuation w a = max (matrixEqOne_4 w a) (prodEqMul w a) := by
  unfold maxCoordinateValuation matrixEqOne_4 prodEqMul
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    rcases iIdentity_13 i with rfl | rfl | rfl | rfl <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)

theorem matrixIdentity_550 (w : Valuation F Γ) (a : Fin 4 → F) (h : ∀ i, a i ≠ 0) :
    inlIdentityInr D w a = evalEqSuccAbove D w a / (matrixEqOne_4 w a * prodEqMul w a) := by
  have h1 : matrixEqOne_4 w a ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff w).mpr (h 0)) (le_max_left _ _))
  have h2 : prodEqMul w a ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff w).mpr (h 2)) (le_max_left _ _))
  have hN : max (matrixEqOne_4 w a) (prodEqMul w a) ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.mpr h1) (le_max_left _ _))
  have hn : min (matrixEqOne_4 w a) (prodEqMul w a) ≠ 0 := by
    rcases min_choice (matrixEqOne_4 w a) (prodEqMul w a) with e | e <;> rw [e] <;> assumption
  show evalEqSuccAbove D w a / maxCoordinateValuation w a ^ 2 / (min (matrixEqOne_4 w a) (prodEqMul w a) / maxCoordinateValuation w a) = _
  rw [maxIdentity_3, ← max_mul_min (matrixEqOne_4 w a) (prodEqMul w a)]
  field_simp

theorem valuePos_203 (w : Valuation F Γ) {a : Fin 4 → F} (hs : SubMatrixRelEqCases D a) : 0 < evalEqSuccAbove D w a :=
  lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hs.atTopAlgebraMap 0 1 (by decide)))
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2)) (Finset.mem_univ (0, 1)))

theorem leSupMemUnivLe_12 (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) : w (coordinateWronskian D a i j) ≤ evalEqSuccAbove D w a :=
  Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2)) (Finset.mem_univ (i, j))

theorem valueEqZero_588 (a : Fin 4 → F) (i : Fin 4) : coordinateWronskian D a i i = 0 := by
  simp only [coordinateWronskian]; ring

theorem mulLtMulIffOfPosLeftEq (a : Fin 4 → F) (i j : Fin 4) : coordinateWronskian D a j i = -coordinateWronskian D a i j := by
  simp only [coordinateWronskian]; ring

theorem inlInProof_3 (a : Fin 4 → F) (i j k : Fin 4) :
    a k * coordinateWronskian D a i j = a i * coordinateWronskian D a k j - a j * coordinateWronskian D a k i := by
  simp only [coordinateWronskian]; ring

theorem subIdentity_231 (a : Fin 4 → F) (h : ∀ i, a i ≠ 0) (i j k l : Fin 4) :
    mulMemToSubmodule D a k l - mulMemToSubmodule D a i j = mulMemToSubmodule D a j l - mulMemToSubmodule D a i k := by
  unfold mulMemToSubmodule coordinateWronskian
  have := h i; have := h j; have := h k; have := h l
  field_simp
  ring

theorem powIdentity_599 [CharZero F] {b : Fin 4 → F} (he : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
  have h := congrArg D he
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat] at h
  have h8Impl : (8 : F) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h8Impl
  linear_combination h

theorem powEqMul_8 {b : Fin 4 → F} (he : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2)) :
    b 2 ^ 7 * b 1 * coordinateWronskian D b 2 3 - b 0 ^ 7 * b 3 * coordinateWronskian D b 0 1 = eighthPowerDifference b * coordinateWronskian D b 1 3 := by
  unfold eighthPowerDifference coordinateWronskian
  linear_combination (-(b 1 * D (b 3))) * he + (b 1 * b 3) * hD

theorem powEqEquivPerm {b : Fin 4 → F} (he : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2)) :
    b 3 ^ 7 * b 0 * coordinateWronskian D b 2 3 - b 1 ^ 7 * b 2 * coordinateWronskian D b 0 1 = eighthPowerDifference b * coordinateWronskian D b 0 2 := by
  unfold eighthPowerDifference coordinateWronskian
  linear_combination (-(b 0 * D (b 2))) * he + (b 0 * b 2) * hD

end haveIComapIdentity

namespace haveIComapIdentity

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem powIffMul_3 {x m T N : Γ} (hN : 0 < N) : x / N ^ 2 < m / N * (T / N ^ 2) ↔ N * x < m * T := by
  rw [div_mul_div_comm, div_lt_div_iff₀ (pow_pos hN 2) (mul_pos hN (pow_pos hN 2))]
  rw [show x * (N * N ^ 2) = (N * x) * N ^ 2 by ac_rfl]
  exact mul_lt_mul_iff_of_pos_right (pow_pos hN 2)

theorem leMaxLeftLeMaxRightEq_4 (w : Valuation F Γ) {x y : F} {N : Γ} (hmax : max (w x) (w y) = N)
    (h : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  have hx : w x ≤ N := hmax ▸ le_max_left _ _
  have hy : w y ≤ N := hmax ▸ le_max_right _ _
  rcases max_choice (w x) (w y) with e | e
  · have hxNImpl : w x = N := e ▸ hmax
    refine ⟨hxNImpl, ?_⟩
    by_contra hNeInProof
    have hlt : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow, hxNImpl]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hy hNeInProof) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w hlt, map_pow, hxNImpl] at h
    exact lt_irrefl _ h
  · have minpolyInProof_4 : w y = N := e ▸ hmax
    refine ⟨?_, minpolyInProof_4⟩
    by_contra hNeInProof
    have hlt : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow, minpolyInProof_4]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hx hNeInProof) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right w hlt, map_pow, minpolyInProof_4] at h
    exact lt_irrefl _ h

theorem unfoldLeAntisymmEq (w : Valuation F Γ) (a : Fin 4 → F) : maxCoordinateValuation w (existsFrameFlat a) = maxCoordinateValuation w a := by
  rw [maxIdentity_3, maxIdentity_3, max_comm]
  rfl

theorem equivIdentity_13 (a : Fin 4 → F) : existsFrameFlat a = fun i => a (i + 2) := by
  funext i
  rcases iIdentity_13 i with rfl | rfl | rfl | rfl <;> rfl

theorem unfoldEquivIdentityEq (w : Valuation F Γ) (a : Fin 4 → F) : evalEqSuccAbove D w (existsFrameFlat a) = evalEqSuccAbove D w a := by
  have e : ∀ i : Fin 4, i + 2 + 2 = i := by decide
  unfold evalEqSuccAbove
  rw [equivIdentity_13]
  apply le_antisymm
  · apply Finset.sup_le
    intro q _
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
  · apply Finset.sup_le
    intro q _
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D (fun i => a (i + 2)) q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
    have h2 : coordinateWronskian D (fun i => a (i + 2)) (q.1 + 2) (q.2 + 2) = coordinateWronskian D a q.1 q.2 := by
      simp only [coordinateWronskian, e]
    rw [h2] at this
    exact this

theorem mulMemOfReal [CharZero F] (w : Valuation F Γ) (δ : F → F) {b : Fin 4 → F}
    (he : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hNeInProof : ∀ i, b i ≠ 0) (hT : 0 < evalEqSuccAbove D w b)
    (hR : ToMultisetCondition D w δ b) :
    prodEqMul w b * w (coordinateWronskian D b 0 1) < matrixEqOne_4 w b * evalEqSuccAbove D w b ∧ matrixEqOne_4 w b * w (coordinateWronskian D b 2 3) < prodEqMul w b * evalEqSuccAbove D w b ∧
    w (coordinateWronskian D b 0 1) < evalEqSuccAbove D w b ∧ w (coordinateWronskian D b 2 3) < evalEqSuccAbove D w b := by
  have hx : ∀ i, 0 < w (b i) := fun i => (Valuation.pos_iff w).mpr (hNeInProof i)
  have hm1 : 0 < matrixEqOne_4 w b := lt_of_lt_of_le (hx 0) (le_max_left _ _)
  have hNe : maxCoordinateValuation w b = max (matrixEqOne_4 w b) (prodEqMul w b) := maxIdentity_3 w b
  have hN : 0 < maxCoordinateValuation w b := by rw [hNe]; exact lt_of_lt_of_le hm1 (le_max_left _ _)
  have hZModIdentity_20 : matrixEqOne_4 w b ≤ maxCoordinateValuation w b := hNe ▸ le_max_left _ _
  have hLeMaxRightIdentity_34 : prodEqMul w b ≤ maxCoordinateValuation w b := hNe ▸ le_max_right _ _
  unfold ToMultisetCondition at hR
  split_ifs at hR with hem
  · have symbolInProof_4 : matrixEqOne_4 w b < maxCoordinateValuation w b := by
      have h := hem
      unfold firstPairValuationRatio at h
      rw [div_lt_iff₀ hN, one_mul] at h
      exact h
    have h1 : maxCoordinateValuation w b * w (coordinateWronskian D b 0 1) < matrixEqOne_4 w b * evalEqSuccAbove D w b := by
      have h := hR.1
      unfold firstWronskianRatio firstPairValuationRatio maxWronskianRatio at h
      exact (powIffMul_3 hN).mp h
    have hm2Impl : prodEqMul w b = maxCoordinateValuation w b := by
      rcases lt_max_iff.mp (hNe ▸ symbolInProof_4) with h | h
      · exact absurd h (lt_irrefl _)
      · rw [hNe, max_eq_right h.le]
    have colIdentityMemValuationSubring : w (coordinateWronskian D b 0 1) < evalEqSuccAbove D w b :=
      (mul_lt_mul_iff_of_pos_left hN).mp (h1.trans_le (mul_le_mul' hZModIdentity_20 le_rfl))
    have hbe : w (eighthPowerDifference b) ≤ matrixEqOne_4 w b ^ 8 := by
      unfold eighthPowerDifference
      refine (w.map_sub _ _).trans (max_le ?_ ?_) <;> rw [map_pow]
      · exact pow_le_pow_left' (le_max_left _ _) 8
      · exact pow_le_pow_left' (le_max_right _ _) 8
    have hMaxEqPowLePowLeft : matrixEqOne_4 w b ^ 8 < maxCoordinateValuation w b ^ 8 := pow_lt_pow_left₀ symbolInProof_4 zero_le (by norm_num)
    have valuationInProof_93 := leMaxLeftLeMaxRightEq_4 w (x := b 2) (y := b 3) (N := maxCoordinateValuation w b) hm2Impl (by
      rw [show b 2 ^ 8 - b 3 ^ 8 = eighthPowerDifference b by unfold eighthPowerDifference; linear_combination -he]
      exact hbe.trans_lt hMaxEqPowLePowLeft)
    have hD := powIdentity_599 (D := D) he
    have hB : maxCoordinateValuation w b ^ 7 * (matrixEqOne_4 w b * w (coordinateWronskian D b 2 3)) ≤ matrixEqOne_4 w b ^ 8 * evalEqSuccAbove D w b := by
      have hsmImpl : matrixEqOne_4 w b ^ 7 * (maxCoordinateValuation w b * w (coordinateWronskian D b 0 1)) < matrixEqOne_4 w b ^ 8 * evalEqSuccAbove D w b := by
        rw [show matrixEqOne_4 w b ^ 8 * evalEqSuccAbove D w b = matrixEqOne_4 w b ^ 7 * (matrixEqOne_4 w b * evalEqSuccAbove D w b) by
          rw [pow_succ, mul_assoc]]
        exact mul_lt_mul_of_pos_left h1 (pow_pos hm1 7)
      by_cases hk : w (b 0) ≤ w (b 1)
      · have hx1 : w (b 1) = matrixEqOne_4 w b := (max_eq_right hk).symm
        have e := powEqMul_8 he hD
        have hvImpl := w.map_add (b 0 ^ 7 * b 3 * coordinateWronskian D b 0 1) (eighthPowerDifference b * coordinateWronskian D b 1 3)
        rw [← eq_add_of_sub_eq' e] at hvImpl
        simp only [map_mul, map_pow, valuationInProof_93.1, valuationInProof_93.2, hx1] at hvImpl
        rw [show maxCoordinateValuation w b ^ 7 * (matrixEqOne_4 w b * w (coordinateWronskian D b 2 3)) =
          maxCoordinateValuation w b ^ 7 * matrixEqOne_4 w b * w (coordinateWronskian D b 2 3) from (mul_assoc _ _ _).symm]
        refine hvImpl.trans (max_le ?_ ?_)
        · refine le_trans ?_ hsmImpl.le
          rw [show matrixEqOne_4 w b ^ 7 * (maxCoordinateValuation w b * w (coordinateWronskian D b 0 1)) =
            matrixEqOne_4 w b ^ 7 * maxCoordinateValuation w b * w (coordinateWronskian D b 0 1) from (mul_assoc _ _ _).symm]
          exact mul_le_mul' (mul_le_mul' (pow_le_pow_left' (le_max_left _ _) 7) le_rfl) le_rfl
        · exact mul_le_mul' hbe (leSupMemUnivLe_12 w b 1 3)
      · have hx0 : w (b 0) = matrixEqOne_4 w b := (max_eq_left (le_of_not_ge hk)).symm
        have e := powEqEquivPerm he hD
        have hvImpl := w.map_add (b 1 ^ 7 * b 2 * coordinateWronskian D b 0 1) (eighthPowerDifference b * coordinateWronskian D b 0 2)
        rw [← eq_add_of_sub_eq' e] at hvImpl
        simp only [map_mul, map_pow, valuationInProof_93.1, valuationInProof_93.2, hx0] at hvImpl
        rw [show maxCoordinateValuation w b ^ 7 * (matrixEqOne_4 w b * w (coordinateWronskian D b 2 3)) =
          maxCoordinateValuation w b ^ 7 * matrixEqOne_4 w b * w (coordinateWronskian D b 2 3) from (mul_assoc _ _ _).symm]
        refine hvImpl.trans (max_le ?_ ?_)
        · refine le_trans ?_ hsmImpl.le
          rw [show matrixEqOne_4 w b ^ 7 * (maxCoordinateValuation w b * w (coordinateWronskian D b 0 1)) =
            matrixEqOne_4 w b ^ 7 * maxCoordinateValuation w b * w (coordinateWronskian D b 0 1) from (mul_assoc _ _ _).symm]
          exact mul_le_mul' (mul_le_mul' (pow_le_pow_left' (le_max_right _ _) 7) le_rfl) le_rfl
        · exact mul_le_mul' hbe (leSupMemUnivLe_12 w b 0 2)
    have extInProof_21 : 0 < maxCoordinateValuation w b ^ 7 := pow_pos hN 7
    have hPowEqPowLtPowLeft : matrixEqOne_4 w b ^ 7 < maxCoordinateValuation w b ^ 7 := pow_lt_pow_left₀ symbolInProof_4 zero_le (by norm_num)
    have BinaryPolynomialImpl : w (coordinateWronskian D b 2 3) < evalEqSuccAbove D w b := by
      have h2 : maxCoordinateValuation w b ^ 7 * (matrixEqOne_4 w b * w (coordinateWronskian D b 2 3)) < maxCoordinateValuation w b ^ 7 * (matrixEqOne_4 w b * evalEqSuccAbove D w b) := by
        refine hB.trans_lt ?_
        rw [show matrixEqOne_4 w b ^ 8 * evalEqSuccAbove D w b = matrixEqOne_4 w b ^ 7 * (matrixEqOne_4 w b * evalEqSuccAbove D w b) by
          rw [pow_succ, mul_assoc]]
        exact mul_lt_mul_of_pos_right hPowEqPowLtPowLeft (mul_pos hm1 hT)
      exact (mul_lt_mul_iff_of_pos_left hm1).mp ((mul_lt_mul_iff_of_pos_left extInProof_21).mp h2)
    have A2 : matrixEqOne_4 w b * w (coordinateWronskian D b 2 3) < prodEqMul w b * evalEqSuccAbove D w b := by
      rw [hm2Impl]
      have h2 : maxCoordinateValuation w b ^ 7 * (matrixEqOne_4 w b * w (coordinateWronskian D b 2 3)) < maxCoordinateValuation w b ^ 7 * (maxCoordinateValuation w b * evalEqSuccAbove D w b) := by
        refine hB.trans_lt ?_
        rw [show maxCoordinateValuation w b ^ 7 * (maxCoordinateValuation w b * evalEqSuccAbove D w b) = maxCoordinateValuation w b ^ 8 * evalEqSuccAbove D w b by
          rw [pow_succ (maxCoordinateValuation w b) 7, mul_assoc]]
        exact mul_lt_mul_of_pos_right hMaxEqPowLePowLeft hT
      exact (mul_lt_mul_iff_of_pos_left extInProof_21).mp h2
    exact ⟨by rw [hm2Impl]; exact h1, A2, colIdentityMemValuationSubring, BinaryPolynomialImpl⟩
  · have hMulLtMulIffOfPosLeft : matrixEqOne_4 w b = maxCoordinateValuation w b := by
      refine le_antisymm hZModIdentity_20 ?_
      have h := not_lt.mp hem
      unfold firstPairValuationRatio at h
      rw [le_div_iff₀ hN, one_mul] at h
      exact h
    have hMulLtMulIffOfPosLeft_2 : prodEqMul w b = maxCoordinateValuation w b := by
      have h := hR.1
      unfold firstPairValuationRatio at h
      rw [unfoldLeAntisymmEq] at h
      exact (div_eq_one_iff_eq hN.ne').mp h
    have hnn : max (w (coordinateWronskian D b 0 1)) (w (coordinateWronskian D b 2 3)) < evalEqSuccAbove D w b := by
      have h := hR.2.2.1
      unfold pairedWronskianRatio maxWronskianRatio at h
      exact (div_lt_div_iff_of_pos_right (pow_pos hN 2)).mp h
    have colIdentityMemValuationSubring := lt_of_le_of_lt (le_max_left _ _) hnn
    have BinaryPolynomialImpl := lt_of_le_of_lt (le_max_right _ _) hnn
    rw [hMulLtMulIffOfPosLeft, hMulLtMulIffOfPosLeft_2]
    exact ⟨mul_lt_mul_of_pos_left colIdentityMemValuationSubring hN, mul_lt_mul_of_pos_left BinaryPolynomialImpl hN, colIdentityMemValuationSubring, BinaryPolynomialImpl⟩

theorem maxNonnegative_2 [CharZero F] (w : Valuation F Γ) (δ : F → F) {a : Fin 4 → F} (hs : SubMatrixRelEqCases D a)
    (s : Bool) (hR : ToMultisetCondition D w δ (resultantIffRoots s a)) :
    prodEqMul w a * w (coordinateWronskian D a 0 1) < matrixEqOne_4 w a * evalEqSuccAbove D w a ∧ matrixEqOne_4 w a * w (coordinateWronskian D a 2 3) < prodEqMul w a * evalEqSuccAbove D w a ∧
    w (coordinateWronskian D a 0 1) < evalEqSuccAbove D w a ∧ w (coordinateWronskian D a 2 3) < evalEqSuccAbove D w a := by
  cases s
  · exact mulMemOfReal w δ hs.eq hs.ne (valuePos_203 w hs) hR
  · have he : existsFrameFlat a 0 ^ 8 + existsFrameFlat a 3 ^ 8 = existsFrameFlat a 1 ^ 8 + existsFrameFlat a 2 ^ 8 := by
      show a 2 ^ 8 + a 1 ^ 8 = a 3 ^ 8 + a 0 ^ 8
      linear_combination -hs.eq
    have hNeInProof : ∀ i, existsFrameFlat a i ≠ 0 := by
      intro i
      rcases iIdentity_13 i with rfl | rfl | rfl | rfl <;> exact hs.ne _
    have hT : 0 < evalEqSuccAbove D w (existsFrameFlat a) := by rw [unfoldEquivIdentityEq]; exact valuePos_203 w hs
    have h := mulMemOfReal w δ he hNeInProof hT hR
    rw [unfoldEquivIdentityEq] at h
    exact ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

end haveIComapIdentity

namespace haveIComapIdentity

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem leMaxLeftLeMaxRightLe (w : Valuation F Γ) (a : Fin 4 → F) {i : Fin 4} (hi : i = 0 ∨ i = 1) :
    w (a i) ≤ matrixEqOne_4 w a := by
  rcases hi with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem leMaxLeftLeMaxRightLe_3 (w : Valuation F Γ) (a : Fin 4 → F) {i : Fin 4} (hi : i = 2 ∨ i = 3) :
    w (a i) ≤ prodEqMul w a := by
  rcases hi with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem valuationMapNegEq_7 (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) :
    w (coordinateWronskian D a j i) = w (coordinateWronskian D a i j) := by
  rw [mulLtMulIffOfPosLeftEq a i j, Valuation.map_neg]

theorem ltOfLtOfLeValuationEq (w : Valuation F Γ) {a : Fin 4 → F} (hNeInProof : ∀ i, a i ≠ 0) (hT : 0 < evalEqSuccAbove D w a)
    (A1 : prodEqMul w a * w (coordinateWronskian D a 0 1) < matrixEqOne_4 w a * evalEqSuccAbove D w a)
    (A2 : matrixEqOne_4 w a * w (coordinateWronskian D a 2 3) < prodEqMul w a * evalEqSuccAbove D w a)
    (colIdentityMemValuationSubring : w (coordinateWronskian D a 0 1) < evalEqSuccAbove D w a) (BinaryPolynomialImpl : w (coordinateWronskian D a 2 3) < evalEqSuccAbove D w a)
    (k l : Fin 4) (hk : k = 0 ∨ k = 1) (hl : l = 2 ∨ l = 3) (hxk : w (a k) = matrixEqOne_4 w a)
    (hxl : w (a l) = prodEqMul w a) : evalEqSuccAbove D w a = w (coordinateWronskian D a k l) := by
  have hm1 : 0 < matrixEqOne_4 w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hNeInProof 0)) (le_max_left _ _)
  have hm2Impl : 0 < prodEqMul w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hNeInProof 2)) (le_max_left _ _)
  have hp1 : ∀ i j : Fin 4, (i = 0 ∨ i = 1) → (j = 0 ∨ j = 1) →
      w (coordinateWronskian D a i j) ≤ w (coordinateWronskian D a 0 1) := by
    rintro i j (rfl | rfl) (rfl | rfl)
    · simp [valueEqZero_588]
    · exact le_rfl
    · rw [valuationMapNegEq_7 w a 0 1]
    · simp [valueEqZero_588]
  have hp2 : ∀ i j : Fin 4, (i = 2 ∨ i = 3) → (j = 2 ∨ j = 3) →
      w (coordinateWronskian D a i j) ≤ w (coordinateWronskian D a 2 3) := by
    rintro i j (rfl | rfl) (rfl | rfl)
    · simp [valueEqZero_588]
    · exact le_rfl
    · rw [valuationMapNegEq_7 w a 2 3]
    · simp [valueEqZero_588]
  have hc : ∀ i j : Fin 4, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) →
      w (coordinateWronskian D a i j) ≤ w (coordinateWronskian D a k l) ∨ w (coordinateWronskian D a i j) < evalEqSuccAbove D w a := by
    intro i j hi hj
    have s1 : matrixEqOne_4 w a * w (coordinateWronskian D a i j) ≤ matrixEqOne_4 w a * w (coordinateWronskian D a k j) ∨
        matrixEqOne_4 w a * w (coordinateWronskian D a i j) ≤ prodEqMul w a * w (coordinateWronskian D a 0 1) := by
      have hvImpl := w.map_sub (a i * coordinateWronskian D a k j) (a j * coordinateWronskian D a k i)
      rw [← inlInProof_3 a i j k, map_mul, map_mul, map_mul, hxk] at hvImpl
      rcases le_max_iff.mp hvImpl with h | h
      · exact Or.inl (h.trans (mul_le_mul' (leMaxLeftLeMaxRightLe w a hi) le_rfl))
      · exact Or.inr (h.trans (mul_le_mul' (leMaxLeftLeMaxRightLe_3 w a hj) (hp1 k i hk hi)))
    have s2 : prodEqMul w a * w (coordinateWronskian D a k j) ≤ matrixEqOne_4 w a * w (coordinateWronskian D a 2 3) ∨
        prodEqMul w a * w (coordinateWronskian D a k j) ≤ prodEqMul w a * w (coordinateWronskian D a k l) := by
      have hvImpl := w.map_sub (a k * coordinateWronskian D a l j) (a j * coordinateWronskian D a l k)
      rw [← inlInProof_3 a k j l, map_mul, map_mul, map_mul, hxl, hxk] at hvImpl
      rcases le_max_iff.mp hvImpl with h | h
      · exact Or.inl (h.trans (mul_le_mul' le_rfl (hp2 l j hl hj)))
      · refine Or.inr (h.trans (mul_le_mul' (leMaxLeftLeMaxRightLe_3 w a hj) ?_))
        rw [valuationMapNegEq_7 w a k l]
    rcases s1 with s1 | s1
    · rcases s2 with s2 | s2
      · right
        have h3 : w (coordinateWronskian D a k j) < evalEqSuccAbove D w a :=
          (mul_lt_mul_iff_of_pos_left hm2Impl).mp (s2.trans_lt A2)
        exact (mul_lt_mul_iff_of_pos_left hm1).mp
          (s1.trans_lt (mul_lt_mul_of_pos_left h3 hm1))
      · left
        have h3 : w (coordinateWronskian D a k j) ≤ w (coordinateWronskian D a k l) := le_of_mul_le_mul_left s2 hm2Impl
        exact le_of_mul_le_mul_left (s1.trans (mul_le_mul' le_rfl h3)) hm1
    · right
      exact (mul_lt_mul_iff_of_pos_left hm1).mp (s1.trans_lt A1)
  have hc' : ∀ i j : Fin 4, (j = 0 ∨ j = 1) → (i = 2 ∨ i = 3) →
      w (coordinateWronskian D a i j) ≤ w (coordinateWronskian D a k l) ∨ w (coordinateWronskian D a i j) < evalEqSuccAbove D w a := by
    intro i j hj hi
    rw [valuationMapNegEq_7 w a j i]
    exact hc j i hj hi
  have hallImpl : ∀ i j : Fin 4, w (coordinateWronskian D a i j) ≤ w (coordinateWronskian D a k l) ∨ w (coordinateWronskian D a i j) < evalEqSuccAbove D w a := by
    intro i j
    rcases iIdentity_13 i with rfl | rfl | rfl | rfl <;> rcases iIdentity_13 j with rfl | rfl | rfl | rfl
    all_goals first
      | exact Or.inl (by rw [valueEqZero_588, map_zero]; exact zero_le)
      | exact Or.inr colIdentityMemValuationSubring
      | exact Or.inr (by rw [valuationMapNegEq_7 w a 0 1]; exact colIdentityMemValuationSubring)
      | exact Or.inr BinaryPolynomialImpl
      | exact Or.inr (by rw [valuationMapNegEq_7 w a 2 3]; exact BinaryPolynomialImpl)
      | exact hc _ _ (by decide) (by decide)
      | exact hc' _ _ (by decide) (by decide)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2))
  have hq' : evalEqSuccAbove D w a = w (coordinateWronskian D a q.1 q.2) := hq
  refine le_antisymm ?_ (leSupMemUnivLe_12 w a k l)
  rcases hallImpl q.1 q.2 with h | h
  · rw [hq']; exact h
  · rw [← hq'] at h; exact absurd h (lt_irrefl _)

theorem matrixIdentityValuationEq (w : Valuation F Γ) {a : Fin 4 → F} (hs : SubMatrixRelEqCases D a)
    (A1 : prodEqMul w a * w (coordinateWronskian D a 0 1) < matrixEqOne_4 w a * evalEqSuccAbove D w a)
    (A2 : matrixEqOne_4 w a * w (coordinateWronskian D a 2 3) < prodEqMul w a * evalEqSuccAbove D w a)
    (colIdentityMemValuationSubring : w (coordinateWronskian D a 0 1) < evalEqSuccAbove D w a) (BinaryPolynomialImpl : w (coordinateWronskian D a 2 3) < evalEqSuccAbove D w a)
    (k l : Fin 4) (hk : k = 0 ∨ k = 1) (hl : l = 2 ∨ l = 3) (hxk : w (a k) = matrixEqOne_4 w a)
    (hxl : w (a l) = prodEqMul w a) : inlIdentityInr D w a = w (mulMemToSubmodule D a k l) := by
  rw [matrixIdentity_550 w a hs.ne, mulMemToSubmodule, Valuation.map_div, map_mul, hxk, hxl,
    ltOfLtOfLeValuationEq w hs.ne (valuePos_203 w hs) A1 A2 colIdentityMemValuationSubring BinaryPolynomialImpl k l hk hl hxk hxl]

def kkImpl (w : Valuation F Γ) (a : Fin 4 → F) : Fin 4 := if w (a 0) ≤ w (a 1) then 1 else 0

def instNoIndexOfNat (w : Valuation F Γ) (a : Fin 4 → F) : Fin 4 := if w (a 2) ≤ w (a 3) then 3 else 2

theorem unfoldInrEq_2 (w : Valuation F Γ) (a : Fin 4 → F) :
    (kkImpl w a = 0 ∨ kkImpl w a = 1) ∧ w (a (kkImpl w a)) = matrixEqOne_4 w a := by
  unfold kkImpl matrixEqOne_4
  split_ifs with h
  · exact ⟨Or.inr rfl, (max_eq_right h).symm⟩
  · exact ⟨Or.inl rfl, (max_eq_left (le_of_not_ge h)).symm⟩

theorem unfoldInrEq_3 (w : Valuation F Γ) (a : Fin 4 → F) :
    (instNoIndexOfNat w a = 2 ∨ instNoIndexOfNat w a = 3) ∧ w (a (instNoIndexOfNat w a)) = prodEqMul w a := by
  unfold instNoIndexOfNat prodEqMul
  split_ifs with h
  · exact ⟨Or.inr rfl, (max_eq_right h).symm⟩
  · exact ⟨Or.inl rfl, (max_eq_left (le_of_not_ge h)).symm⟩

theorem valueNeZero_544 {a : Fin 4 → F} (hs : SubMatrixRelEqCases D a) {k l : Fin 4} (hk : k = 0 ∨ k = 1)
    (hl : l = 2 ∨ l = 3) : mulMemToSubmodule D a k l ≠ 0 := by
  have existsDenCast : k ≠ l := by
    rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> decide
  exact div_ne_zero (hs.atTopAlgebraMap k l existsDenCast) (mul_ne_zero (hs.ne k) (hs.ne l))

theorem mvPolynomialStrictBound (w : Valuation F Γ) {a : Fin 4 → F} (hs : SubMatrixRelEqCases D a)
    (A1 : prodEqMul w a * w (coordinateWronskian D a 0 1) < matrixEqOne_4 w a * evalEqSuccAbove D w a)
    (A2 : matrixEqOne_4 w a * w (coordinateWronskian D a 2 3) < prodEqMul w a * evalEqSuccAbove D w a)
    (colIdentityMemValuationSubring : w (coordinateWronskian D a 0 1) < evalEqSuccAbove D w a) (BinaryPolynomialImpl : w (coordinateWronskian D a 2 3) < evalEqSuccAbove D w a)
    (mvPolynomialInProof k1Impl analyticAtInProof : Fin 4) (hk0Impl : mvPolynomialInProof = 0 ∨ mvPolynomialInProof = 1) (hk1Impl : k1Impl = 0 ∨ k1Impl = 1) (hAlgebraMapNeZero : analyticAtInProof = 2 ∨ analyticAtInProof = 3)
    (hx0 : w (a mvPolynomialInProof) = matrixEqOne_4 w a) (hx1 : w (a k1Impl) = matrixEqOne_4 w a) (hxl : w (a analyticAtInProof) = prodEqMul w a) :
    w (mulMemToSubmodule D a mvPolynomialInProof k1Impl) < w (mulMemToSubmodule D a mvPolynomialInProof analyticAtInProof) := by
  have hpos : 0 < w (mulMemToSubmodule D a mvPolynomialInProof analyticAtInProof) := (Valuation.pos_iff w).mpr (valueNeZero_544 hs hk0Impl hAlgebraMapNeZero)
  have hm1 : 0 < matrixEqOne_4 w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hs.ne 0)) (le_max_left _ _)
  have hm2Impl : 0 < prodEqMul w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hs.ne 2)) (le_max_left _ _)
  have hr : w (mulMemToSubmodule D a mvPolynomialInProof analyticAtInProof) = evalEqSuccAbove D w a / (matrixEqOne_4 w a * prodEqMul w a) := by
    rw [← matrixIdentityValuationEq w hs A1 A2 colIdentityMemValuationSubring BinaryPolynomialImpl mvPolynomialInProof analyticAtInProof hk0Impl hAlgebraMapNeZero hx0 hxl, matrixIdentity_550 w a hs.ne]
  have hmainImpl : w (coordinateWronskian D a 0 1) / (matrixEqOne_4 w a * matrixEqOne_4 w a) < evalEqSuccAbove D w a / (matrixEqOne_4 w a * prodEqMul w a) := by
    rw [div_lt_div_iff₀ (mul_pos hm1 hm1) (mul_pos hm1 hm2Impl)]
    have h := mul_lt_mul_of_pos_left A1 hm1
    calc w (coordinateWronskian D a 0 1) * (matrixEqOne_4 w a * prodEqMul w a) = matrixEqOne_4 w a * (prodEqMul w a * w (coordinateWronskian D a 0 1)) := by ac_rfl
      _ < matrixEqOne_4 w a * (matrixEqOne_4 w a * evalEqSuccAbove D w a) := h
      _ = evalEqSuccAbove D w a * (matrixEqOne_4 w a * matrixEqOne_4 w a) := by ac_rfl
  rcases hk0Impl with rfl | rfl <;> rcases hk1Impl with rfl | rfl
  · simp only [mulMemToSubmodule, valueEqZero_588, zero_div, map_zero]; exact hpos
  · rw [mulMemToSubmodule, Valuation.map_div, map_mul, hx0, hx1, hr]; exact hmainImpl
  · rw [mulMemToSubmodule, Valuation.map_div, map_mul, hx0, hx1, hr, valuationMapNegEq_7 w a 0 1]; exact hmainImpl
  · simp only [mulMemToSubmodule, valueEqZero_588, zero_div, map_zero]; exact hpos

theorem analyticAtLtMvPolynomial (w : Valuation F Γ) {a : Fin 4 → F} (hs : SubMatrixRelEqCases D a)
    (A1 : prodEqMul w a * w (coordinateWronskian D a 0 1) < matrixEqOne_4 w a * evalEqSuccAbove D w a)
    (A2 : matrixEqOne_4 w a * w (coordinateWronskian D a 2 3) < prodEqMul w a * evalEqSuccAbove D w a)
    (colIdentityMemValuationSubring : w (coordinateWronskian D a 0 1) < evalEqSuccAbove D w a) (BinaryPolynomialImpl : w (coordinateWronskian D a 2 3) < evalEqSuccAbove D w a)
    (mvPolynomialInProof analyticAtInProof l1 : Fin 4) (hk0Impl : mvPolynomialInProof = 0 ∨ mvPolynomialInProof = 1) (hAlgebraMapNeZero : analyticAtInProof = 2 ∨ analyticAtInProof = 3) (hl1Impl : l1 = 2 ∨ l1 = 3)
    (hx0 : w (a mvPolynomialInProof) = matrixEqOne_4 w a) (hy0 : w (a analyticAtInProof) = prodEqMul w a) (hy1 : w (a l1) = prodEqMul w a) :
    w (mulMemToSubmodule D a analyticAtInProof l1) < w (mulMemToSubmodule D a mvPolynomialInProof analyticAtInProof) := by
  have hpos : 0 < w (mulMemToSubmodule D a mvPolynomialInProof analyticAtInProof) := (Valuation.pos_iff w).mpr (valueNeZero_544 hs hk0Impl hAlgebraMapNeZero)
  have hm1 : 0 < matrixEqOne_4 w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hs.ne 0)) (le_max_left _ _)
  have hm2Impl : 0 < prodEqMul w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hs.ne 2)) (le_max_left _ _)
  have hr : w (mulMemToSubmodule D a mvPolynomialInProof analyticAtInProof) = evalEqSuccAbove D w a / (matrixEqOne_4 w a * prodEqMul w a) := by
    rw [← matrixIdentityValuationEq w hs A1 A2 colIdentityMemValuationSubring BinaryPolynomialImpl mvPolynomialInProof analyticAtInProof hk0Impl hAlgebraMapNeZero hx0 hy0, matrixIdentity_550 w a hs.ne]
  have hmainImpl : w (coordinateWronskian D a 2 3) / (prodEqMul w a * prodEqMul w a) < evalEqSuccAbove D w a / (matrixEqOne_4 w a * prodEqMul w a) := by
    rw [div_lt_div_iff₀ (mul_pos hm2Impl hm2Impl) (mul_pos hm1 hm2Impl)]
    have h := mul_lt_mul_of_pos_left A2 hm2Impl
    calc w (coordinateWronskian D a 2 3) * (matrixEqOne_4 w a * prodEqMul w a) = prodEqMul w a * (matrixEqOne_4 w a * w (coordinateWronskian D a 2 3)) := by ac_rfl
      _ < prodEqMul w a * (prodEqMul w a * evalEqSuccAbove D w a) := h
      _ = evalEqSuccAbove D w a * (prodEqMul w a * prodEqMul w a) := by ac_rfl
  rcases hAlgebraMapNeZero with rfl | rfl <;> rcases hl1Impl with rfl | rfl
  · simp only [mulMemToSubmodule, valueEqZero_588, zero_div, map_zero]; exact hpos
  · rw [mulMemToSubmodule, Valuation.map_div, map_mul, hy0, hy1, hr]; exact hmainImpl
  · rw [mulMemToSubmodule, Valuation.map_div, map_mul, hy0, hy1, hr, valuationMapNegEq_7 w a 2 3]; exact hmainImpl
  · simp only [mulMemToSubmodule, valueEqZero_588, zero_div, map_zero]; exact hpos

end haveIComapIdentity

namespace haveIComapIdentity

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem hkLeAntisymmEq (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (d : S.Dir) :
    S.finsuppStrictBound (a (kkImpl (S.w d) a)) = matrixEqOne_4 S.finsuppStrictBound a := by
  obtain ⟨hk, hxk⟩ := unfoldInrEq_2 S.finsuppStrictBound a
  obtain ⟨hk', hPowEqIdeal⟩ := unfoldInrEq_2 (S.w d) a
  refine le_antisymm (leMaxLeftLeMaxRightLe S.finsuppStrictBound a hk') (not_lt.mp fun hlt => ?_)
  rw [← hxk] at hlt
  have h := normLtOne_7 S hlt d
  rw [hPowEqIdeal] at h
  exact absurd (leMaxLeftLeMaxRightLe (S.w d) a hk) (not_le.mpr h)

theorem hlLeAntisymmEq (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (d : S.Dir) :
    S.finsuppStrictBound (a (instNoIndexOfNat (S.w d) a)) = prodEqMul S.finsuppStrictBound a := by
  obtain ⟨hl, hxl⟩ := unfoldInrEq_3 S.finsuppStrictBound a
  obtain ⟨hl', hLogEqBy_50⟩ := unfoldInrEq_3 (S.w d) a
  refine le_antisymm (leMaxLeftLeMaxRightLe_3 S.finsuppStrictBound a hl') (not_lt.mp fun hlt => ?_)
  rw [← hxl] at hlt
  have h := normLtOne_7 S hlt d
  rw [hLogEqBy_50] at h
  exact absurd (leMaxLeftLeMaxRightLe_3 (S.w d) a hl) (not_le.mpr h)

end haveIComapIdentity

theorem haveIComapIdentity : submoduleInProof_22 ForAllDataFlatCondition := by
  intro _ _ _ K F _ _ _ _ _ D S a z X _ hs hF hmax
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨_, _, ⟨⟨s, hR, _⟩, _⟩, _⟩ := hF
  obtain ⟨A1, A2, colIdentityMemValuationSubring, BinaryPolynomialImpl⟩ := haveIComapIdentity.maxNonnegative_2 S.finsuppStrictBound S.δ0 hs s hR
  obtain ⟨hk, hxk⟩ := haveIComapIdentity.unfoldInrEq_2 S.finsuppStrictBound a
  obtain ⟨hl, hxl⟩ := haveIComapIdentity.unfoldInrEq_3 S.finsuppStrictBound a
  have hg0 := haveIComapIdentity.valueNeZero_544 hs hk hl
  have hw0 : inlIdentityInr D S.finsuppStrictBound a =
      S.finsuppStrictBound (haveIComapIdentity.mulMemToSubmodule D a (haveIComapIdentity.kkImpl S.finsuppStrictBound a) (haveIComapIdentity.instNoIndexOfNat S.finsuppStrictBound a)) :=
    haveIComapIdentity.matrixIdentityValuationEq S.finsuppStrictBound hs A1 A2 colIdentityMemValuationSubring BinaryPolynomialImpl _ _ hk hl hxk hxl
  have hkeyImpl : ∀ d, S.w d (haveIComapIdentity.mulMemToSubmodule D a (haveIComapIdentity.kkImpl S.finsuppStrictBound a) (haveIComapIdentity.instNoIndexOfNat S.finsuppStrictBound a)) ≤
      inlIdentityInr D (S.w d) a := by
    intro d
    obtain ⟨hk', hPowEqIdeal⟩ := haveIComapIdentity.unfoldInrEq_2 (S.w d) a
    obtain ⟨hl', hLogEqBy_50⟩ := haveIComapIdentity.unfoldInrEq_3 (S.w d) a
    have hm1 : 0 < haveIComapIdentity.matrixEqOne_4 (S.w d) a :=
      lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hs.ne 0)) (le_max_left _ _)
    have hm2Impl : 0 < haveIComapIdentity.prodEqMul (S.w d) a :=
      lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hs.ne 2)) (le_max_left _ _)
    have h1 : S.w d (haveIComapIdentity.mulMemToSubmodule D a (haveIComapIdentity.kkImpl (S.w d) a) (haveIComapIdentity.instNoIndexOfNat (S.w d) a)) ≤
        inlIdentityInr D (S.w d) a := by
      rw [haveIComapIdentity.matrixIdentity_550 _ _ hs.ne, haveIComapIdentity.mulMemToSubmodule, Valuation.map_div, map_mul, hPowEqIdeal, hLogEqBy_50]
      exact (div_le_div_iff_of_pos_right (mul_pos hm1 hm2Impl)).mpr (haveIComapIdentity.leSupMemUnivLe_12 _ _ _ _)
    refine le_of_eq_of_le ?_ h1
    apply Valuation.map_eq_of_sub_lt
    rw [haveIComapIdentity.subIdentity_231 a hs.ne]
    refine lt_of_le_of_lt ((S.w d).map_sub _ _) (max_lt ?_ ?_)
    · exact haveIComapIdentity.normLtOne_7 S (haveIComapIdentity.analyticAtLtMvPolynomial S.finsuppStrictBound hs A1 A2 colIdentityMemValuationSubring BinaryPolynomialImpl _ _ _ hk' hl' hl
        (haveIComapIdentity.hkLeAntisymmEq S a d) (haveIComapIdentity.hlLeAntisymmEq S a d) hxl) d
    · exact haveIComapIdentity.normLtOne_7 S (haveIComapIdentity.mvPolynomialStrictBound S.finsuppStrictBound hs A1 A2 colIdentityMemValuationSubring BinaryPolynomialImpl _ _ _ hk' hk hl'
        (haveIComapIdentity.hkLeAntisymmEq S a d) hxk (haveIComapIdentity.hlLeAntisymmEq S a d)) d
  have subgroupZMod_3 : ∀ d, primrecSucc (S.w d (haveIComapIdentity.mulMemToSubmodule D a (haveIComapIdentity.kkImpl S.finsuppStrictBound a)
      (haveIComapIdentity.instNoIndexOfNat S.finsuppStrictBound a))) = 0 := by
    have hnn : ∀ d, 0 ≤ primrecSucc (S.w d (haveIComapIdentity.mulMemToSubmodule D a (haveIComapIdentity.kkImpl S.finsuppStrictBound a)
        (haveIComapIdentity.instNoIndexOfNat S.finsuppStrictBound a))) :=
      fun d => haveIComapIdentity.primrecSuccNonneg_32 S hg0 d ((hkeyImpl d).trans ((hmax d).trans hw0.le))
    intro d
    exact haveIComapIdentity.valueEqZero_810 _ (S.fin _) (S.sum _) hnn d
  have heq : ∀ d, S.w d (haveIComapIdentity.mulMemToSubmodule D a (haveIComapIdentity.kkImpl S.finsuppStrictBound a) (haveIComapIdentity.instNoIndexOfNat S.finsuppStrictBound a)) =
      S.finsuppStrictBound (haveIComapIdentity.mulMemToSubmodule D a (haveIComapIdentity.kkImpl S.finsuppStrictBound a) (haveIComapIdentity.instNoIndexOfNat S.finsuppStrictBound a)) :=
    fun d => haveIComapIdentity.derivEqFderiv S hg0 d (subgroupZMod_3 d)
  refine ⟨rfl, fun d => le_antisymm (hmax d) ?_, ?_⟩
  · rw [hw0, ← heq d]
    exact hkeyImpl d
  intro h01Impl h23
  have algebraMapIdentity_6 : haveIComapIdentity.kkImpl S.finsuppStrictBound a = 1 := by
    unfold haveIComapIdentity.kkImpl
    rw [if_pos h01Impl.le]
  have el : haveIComapIdentity.instNoIndexOfNat S.finsuppStrictBound a = 3 := by
    unfold haveIComapIdentity.instNoIndexOfNat
    rw [if_pos h23.le]
  rw [algebraMapIdentity_6, el] at heq hg0
  obtain ⟨c, hc⟩ := S.scale (haveIComapIdentity.mulMemToSubmodule D a 1 3)
  have hc0 : algebraMap K F c ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hc
    exact hg0 ((Valuation.zero_iff _).mp hc)
  have hAlgebraMapNeValuation_2 : S.finsuppStrictBound (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0
  have hcd : ∀ d, S.w d (algebraMap K F c) = S.finsuppStrictBound (algebraMap K F c) :=
    fun d => haveIComapIdentity.derivEqFderiv S hc0 d (S.const d c)
  have hreg : ∀ d, S.w d (haveIComapIdentity.mulMemToSubmodule D a 1 3 / algebraMap K F c) ≤ 1 := by
    intro d
    rw [Valuation.map_div, heq d, hcd d, hc, div_self hAlgebraMapNeValuation_2]
  obtain ⟨c', hc'⟩ := S.regular _ hreg
  have hh1Impl : S.finsuppStrictBound (haveIComapIdentity.mulMemToSubmodule D a 1 3 / algebraMap K F c) = 1 := by
    rw [Valuation.map_div, hc, div_self hAlgebraMapNeValuation_2]
  have hOneBound_45 : S.finsuppStrictBound (algebraMap K F c') = 1 := by
    rw [← hh1Impl]
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, hh1Impl]
    exact hc'
  refine ⟨-(c * c'), ?_⟩
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have e : lam D a - algebraMap K F (-(c * c')) =
      -(algebraMap K F c * (haveIComapIdentity.mulMemToSubmodule D a 1 3 / algebraMap K F c - algebraMap K F c')) := by
    unfold lam haveIComapIdentity.mulMemToSubmodule
    rw [haveIComapIdentity.mulLtMulIffOfPosLeftEq a 1 3, map_neg, map_mul]
    field_simp
    ring
  rw [e]
  simp only [Valuation.map_neg, map_neg, map_mul, hOneBound_45, mul_one]
  calc S.finsuppStrictBound (algebraMap K F c) * S.finsuppStrictBound (haveIComapIdentity.mulMemToSubmodule D a 1 3 / algebraMap K F c -
        algebraMap K F c') < S.finsuppStrictBound (algebraMap K F c) * 1 :=
        mul_lt_mul_of_pos_left hc' (zero_lt_iff.mpr hAlgebraMapNeValuation_2)
    _ = S.finsuppStrictBound (algebraMap K F c) := mul_one _

end Arithmetic.FourTermEighthPowers

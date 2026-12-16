import P.DiophantineApplications.WronskianRatioBounds.BinaryPolynomial2

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

section
theorem mulStrictBound_3 {a b c : Γ} (h : a < b) (hc : c ≠ 0) : a * c < b * c := by
  by_contra h'
  push_neg at h'
  have h2 := mul_le_mul' h' (le_refl c⁻¹)
  rw [mul_inv_cancel_right₀ hc, mul_inv_cancel_right₀ hc] at h2
  exact absurd h (not_lt.2 h2)

theorem mulStrictBound_47 {a b c : Γ} (h : a < b) (hc : c ≠ 0) : c * a < c * b := by
  rw [mul_comm c a, mul_comm c b]; exact mulStrictBound_3 h hc

theorem aLtB_2 {a b c : Γ} (h : a * c < b * c) : a < b := by
  by_contra h'
  push_neg at h'
  exact absurd h (not_lt.2 (mul_le_mul' h' le_rfl))

theorem aLtB_19 {a b c : Γ} (h : c * a < c * b) : a < b :=
  aLtB_2 (by rwa [mul_comm c a, mul_comm c b] at h)

theorem aLeB_25 {a b c : Γ} (h : c * a ≤ c * b) (hc : c ≠ 0) : a ≤ b := by
  rw [mul_comm c a, mul_comm c b] at h
  have h2 := mul_le_mul' h (le_refl c⁻¹)
  rwa [mul_inv_cancel_right₀ hc, mul_inv_cancel_right₀ hc] at h2

theorem yLtPow {N y X : Γ} (hN : N ≠ 0) (n : ℕ) (h : N * (y / N ^ (n + 1)) < X) : y < X * N ^ n := by
  have e : N * (y / N ^ (n + 1)) = y / N ^ n := by
    first
    | (rw [pow_succ, mul_comm (N ^ n) N, mul_div_assoc', mul_div_mul_left y (N ^ n) hN])
    | field_simp
  rw [e] at h
  exact (div_lt_iff₀ (zero_lt_iff.2 (pow_ne_zero n hN))).1 h

theorem powIdentity_1222 (M E N : Γ) : (M / N * (E / N ^ 2)) ^ 2 = (M * E) ^ 2 / N ^ 6 := by
  first
  | (rw [div_mul_div_comm, div_pow, ← pow_succ', ← pow_mul])
  | field_simp
theorem powIdentity_659 (P E N : Γ) : P / N ^ 2 * (E / N ^ 2) = P * E / N ^ 4 := by
  first
  | (rw [div_mul_div_comm, ← pow_add])
  | field_simp
theorem powIdentity_552 (m N : Γ) : (m / N ^ 3) ^ 2 = m ^ 2 / N ^ 6 := by
  first
  | (rw [div_pow, ← pow_mul])
  | field_simp
theorem powIdentity_717 (X N : Γ) : N * N * (X * N ^ 4) = X * N ^ 6 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
theorem powIdentity_1038 (X N : Γ) : N ^ 7 * (X * N ^ 6) = X * N ^ 13 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
theorem powIdentity_1098 (M E : Γ) : E * (M ^ 8 * M * E) = M ^ 7 * (M * E) ^ 2 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
theorem powIdentity_688 (P Q N : Γ) : P * (N ^ 8 * N * Q) = P * Q * N ^ 9 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
theorem powIdentity_528 (X N : Γ) : X * N ^ 13 = X * N ^ 4 * N ^ 9 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)

theorem arithmeticEq_21 (a : Fin 4 → F) (i j : Fin 4) : coordinateWronskian D a j i = -coordinateWronskian D a i j := by
  simp only [coordinateWronskian]; ring

theorem valueEqZero_1477 (a : Fin 4 → F) (i : Fin 4) : coordinateWronskian D a i i = 0 := by
  simp only [coordinateWronskian]; ring

theorem mulIdentity_1329 (a : Fin 4 → F) (i j k : Fin 4) :
    a k * coordinateWronskian D a i j = a j * coordinateWronskian D a i k - a i * coordinateWronskian D a j k := by
  simp only [coordinateWronskian]; ring

theorem powIdentity_362 (x : F) : D (x ^ 8) = 8 * x ^ 7 * D x := by
  first
  | (rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]; norm_num <;> ring)
  | (rw [Derivation.leibniz_pow]; simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]; ring)
  | (simp [Derivation.leibniz_pow]; ring)

theorem powIdentity_340 [CharZero F] (b : Fin 4 → F) (e : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    b 2 ^ 7 * coordinateWronskian D b 2 3 = b 0 ^ 7 * coordinateWronskian D b 0 3 - b 1 ^ 7 * coordinateWronskian D b 1 3 := by
  have hQ : 8 * b 0 ^ 7 * D (b 0) + 8 * b 3 ^ 7 * D (b 3) = 8 * b 1 ^ 7 * D (b 1) + 8 * b 2 ^ 7 * D (b 2) := by
    have h := congrArg D e
    rw [map_add, map_add, powIdentity_362 D, powIdentity_362 D, powIdentity_362 D, powIdentity_362 D] at h
    exact h
  have h8Impl : (8 : F) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h8Impl
  simp only [coordinateWronskian]
  linear_combination (-8 * D (b 3)) * e + b 3 * hQ

theorem matrixIdentity_741 (a c : Fin 4 → F) :
    deletedCoordinateMinor D a c 0 = Matrix.det !![a 1, D (a 1), c 1; a 2, D (a 2), c 2; a 3, D (a 3), c 3] := by
  unfold deletedCoordinateMinor; congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem matrixIdentity_710 (a c : Fin 4 → F) :
    deletedCoordinateMinor D a c 2 = Matrix.det !![a 0, D (a 0), c 0; a 1, D (a 1), c 1; a 3, D (a 3), c 3] := by
  unfold deletedCoordinateMinor; congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem matrixIdentity_703 (a c : Fin 4 → F) :
    deletedCoordinateMinor D a c 3 = Matrix.det !![a 0, D (a 0), c 0; a 1, D (a 1), c 1; a 2, D (a 2), c 2] := by
  unfold deletedCoordinateMinor; congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem matrixIdentityMatrixEq_9 (x y : Fin 4 → F) :
    deletedCoordinateMinor D ![x 2, x 3, x 0, x 1] ![y 2, y 3, y 0, y 1] 0 = deletedCoordinateMinor D x y 2 := by
  rw [matrixIdentity_741, matrixIdentity_710]; simp [Matrix.det_fin_three] <;> ring
theorem matrixIdentityMatrixEq_7 (x y : Fin 4 → F) :
    deletedCoordinateMinor D ![x 3, x 2, x 1, x 0] ![y 3, y 2, y 1, y 0] 0 = -deletedCoordinateMinor D x y 3 := by
  rw [matrixIdentity_741, matrixIdentity_703]; simp [Matrix.det_fin_three] <;> ring
theorem matrixIdentityMatrixEq_8 (x y : Fin 4 → F) :
    deletedCoordinateMinor D ![x 1, x 0, x 3, x 2] ![y 1, y 0, y 3, y 2] 2 = -deletedCoordinateMinor D x y 3 := by
  rw [matrixIdentity_710, matrixIdentity_703]; simp [Matrix.det_fin_three] <;> ring

theorem finCasesEq_15 (δ : F → F) (b : Fin 4 → F) (i j k l : Fin 4) :
    δ ∘ ![b i, b j, b k, b l] = ![(δ ∘ b) i, (δ ∘ b) j, (δ ∘ b) k, (δ ∘ b) l] := by
  funext x; fin_cases x <;> rfl

theorem arithmeticEq_19 (δ : F → F) (b : Fin 4 → F) : FourTermEighthPowers.scaledDifferentialMinor D δ (FourTermEighthPowers.equivPermLam 2 b) 0 = FourTermEighthPowers.scaledDifferentialMinor D δ b 2 := by
  show 4 * deletedCoordinateMinor D ![b 2, b 3, b 0, b 1] (δ ∘ ![b 2, b 3, b 0, b 1]) 0 = 4 * deletedCoordinateMinor D b (δ ∘ b) 2
  rw [finCasesEq_15 δ b 2 3 0 1, matrixIdentityMatrixEq_9]
theorem arithmeticEq_15 (δ : F → F) (b : Fin 4 → F) : FourTermEighthPowers.scaledDifferentialMinor D δ (FourTermEighthPowers.equivPermLam 3 b) 0 = -FourTermEighthPowers.scaledDifferentialMinor D δ b 3 := by
  show 4 * deletedCoordinateMinor D ![b 3, b 2, b 1, b 0] (δ ∘ ![b 3, b 2, b 1, b 0]) 0 = -(4 * deletedCoordinateMinor D b (δ ∘ b) 3)
  rw [finCasesEq_15 δ b 3 2 1 0, matrixIdentityMatrixEq_7]; ring
theorem arithmeticEq_25 (δ : F → F) (b : Fin 4 → F) : FourTermEighthPowers.scaledDifferentialMinor D δ (FourTermEighthPowers.equivPermLam 1 b) 2 = -FourTermEighthPowers.scaledDifferentialMinor D δ b 3 := by
  show 4 * deletedCoordinateMinor D ![b 1, b 0, b 3, b 2] (δ ∘ ![b 1, b 0, b 3, b 2]) 2 = -(4 * deletedCoordinateMinor D b (δ ∘ b) 3)
  rw [finCasesEq_15 δ b 1 0 3 2, matrixIdentityMatrixEq_8]; ring

theorem leAntisymmUnivEq_2 (w : Valuation F Γ) (x c : Fin 4 → F) (h1 : ∀ i, ∃ j, c i = x j)
    (h2 : ∀ j, ∃ i, c i = x j) : maxCoordinateValuation w c = maxCoordinateValuation w x := by
  apply le_antisymm
  · show (Finset.univ.sup fun i => w (c i)) ≤ _
    apply Finset.sup_le; intro i _; obtain ⟨j, hj⟩ := h1 i; rw [hj]; exact leSupMemUnivLe_2 w x j
  · show (Finset.univ.sup fun i => w (x i)) ≤ _
    apply Finset.sup_le; intro j _; obtain ⟨i, hi⟩ := h2 j; rw [← hi]; exact leSupMemUnivLe_2 w c i
end

end Arithmetic.TwoAdicEighthPowers

namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem powLtMul [CharZero F] (w : Valuation F Γ) (δ : F → F) {b : Fin 4 → F} (s : FourTermEighthPowers.SubMatrixRelEqCases D b)
    {X : Γ} (hem : FourTermEighthPowers.firstPairValuationRatio w b < 1) (h1 : (FourTermEighthPowers.firstPairValuationRatio w b * maxWronskianRatio D w b) ^ 2 ≤ X)
    (h2 : FourTermEighthPowers.firstWronskianRatio D w b * maxWronskianRatio D w b ≤ X) (h3 : FourTermEighthPowers.univSup_4 D w δ b < X) :
    FourTermEighthPowers.scaledMinorValuationRatio D w δ b 2 ^ 2 < X ∧ FourTermEighthPowers.firstWronskianRatio D w b * maxWronskianRatio D w b < X := by
  have hb : ∀ i, w (b i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (s.ne i)
  obtain ⟨N, hNe⟩ : ∃ N, maxCoordinateValuation w b = N := ⟨_, rfl⟩
  obtain ⟨E, hOneLeMul_5⟩ : ∃ E, (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) = E := ⟨_, rfl⟩
  obtain ⟨M, hMatrixDistinct⟩ : ∃ M, max (w (b 0)) (w (b 1)) = M := ⟨_, rfl⟩
  have hle : ∀ i, w (b i) ≤ N := fun i => by rw [← hNe]; exact leSupMemUnivLe_2 w b i
  have hN : N ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hb 0)) (hle 0))
  have hNLeP : ∀ n : ℕ, 0 < N ^ n := fun n => zero_lt_iff.2 (pow_ne_zero n hN)
  have hpreimageSub : ∀ i j, w (coordinateWronskian D b i j) ≤ E := fun i j => by
    rw [← hOneLeMul_5]; exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) (Finset.mem_univ (i, j))
  have hPowBound_94 : w (coordinateWronskian D b 0 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (s.atTopAlgebraMap 0 1 (by decide))
  have hE : E ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hPowBound_94) (hpreimageSub 0 1))
  have hX : X ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' h3)
  have hb0Impl : w (b 0) ≤ M := by rw [← hMatrixDistinct]; exact le_max_left _ _
  have hb1 : w (b 1) ≤ M := by rw [← hMatrixDistinct]; exact le_max_right _ _
  have hMN : M < N := by
    have h := hem
    unfold FourTermEighthPowers.firstPairValuationRatio at h
    rw [hNe, hMatrixDistinct] at h
    exact (div_lt_one₀ (zero_lt_iff.2 hN)).1 h
  have hMulLeMulLeftIdentity : X * N ^ 4 ≠ 0 := mul_ne_zero hX (pow_ne_zero 4 hN)
  have hPowEqPowMul : X * N ^ 6 ≠ 0 := mul_ne_zero hX (pow_ne_zero 6 hN)
  have h1Impl : (M * E) ^ 2 ≤ X * N ^ 6 := by
    have h := h1
    unfold FourTermEighthPowers.firstPairValuationRatio maxWronskianRatio at h
    rw [hNe, hMatrixDistinct, hOneLeMul_5, powIdentity_1222] at h
    exact (div_le_iff₀ (hNLeP 6)).1 h
  have h2' : w (coordinateWronskian D b 0 1) * E ≤ X * N ^ 4 := by
    have h := h2
    unfold FourTermEighthPowers.firstWronskianRatio maxWronskianRatio at h
    rw [hNe, hOneLeMul_5, powIdentity_659] at h
    exact (div_le_iff₀ (hNLeP 4)).1 h
  have hbe : w (b 0 ^ 8 - b 1 ^ 8) ≤ M ^ 8 := by
    apply Valuation.map_sub_le <;> rw [map_pow]
    · exact pow_le_pow_left₀ zero_le' hb0Impl 8
    · exact pow_le_pow_left₀ zero_le' hb1 8
  have hSubEqMvPolynomial : w (b 1 ^ 8 - b 0 ^ 8) ≤ M ^ 8 := by
    apply Valuation.map_sub_le <;> rw [map_pow]
    · exact pow_le_pow_left₀ zero_le' hb1 8
    · exact pow_le_pow_left₀ zero_le' hb0Impl 8
  have hPowEqPowSucc_4 : M ^ 8 < N ^ 8 := pow_lt_pow_left₀ hMN zero_le' (by norm_num)
  have hPowEqPowLtPowLeft_2 : M ^ 7 < N ^ 7 := pow_lt_pow_left₀ hMN zero_le' (by norm_num)
  have h23 : w (b 2) = N ∧ w (b 3) = N := by
    have hmax : max (w (b 2)) (w (b 3)) = N := by
      apply le_antisymm (max_le (hle 2) (hle 3))
      obtain ⟨i, hi⟩ := existsExistsMemEqSupUniv w b
      rw [hNe] at hi
      fin_cases i
      · exact absurd ((le_of_eq hi.symm).trans hb0Impl) (not_le.2 hMN)
      · exact absurd ((le_of_eq hi.symm).trans hb1) (not_le.2 hMN)
      · exact (le_of_eq hi.symm).trans (le_max_left _ _)
      · exact (le_of_eq hi.symm).trans (le_max_right _ _)
    apply leMaxLeftLeMaxRightEq w hN hmax
    have e2 : b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8 := by linear_combination -s.eq
    rw [e2]; exact lt_of_le_of_lt hbe hPowEqPowSucc_4
  obtain ⟨hw2Impl, hPowIdentity_11⟩ := h23
  have equivPerm : ∀ i j, w (coordinateWronskian D b j i) = w (coordinateWronskian D b i j) := fun i j => by
    rw [arithmeticEq_21 D, Valuation.map_neg]
  have hMulEqBy_202 : N * w (coordinateWronskian D b 0 1) ≤ M * E := by
    have h := congrArg w (mulIdentity_1329 D b 0 1 3)
    rw [map_mul, hPowIdentity_11] at h
    rw [h]
    apply Valuation.map_sub_le <;> rw [map_mul]
    · exact mul_le_mul' hb1 (hpreimageSub 0 3)
    · exact mul_le_mul' hb0Impl (hpreimageSub 1 3)
  have hPowEqBy_599 : N ^ 7 * w (coordinateWronskian D b 2 3) ≤ M ^ 7 * E := by
    have h := congrArg w (powIdentity_340 D b s.eq)
    rw [map_mul, map_pow, hw2Impl] at h
    rw [h]
    apply Valuation.map_sub_le <;> rw [map_mul, map_pow]
    · exact mul_le_mul' (pow_le_pow_left₀ zero_le' hb0Impl 7) (hpreimageSub 0 3)
    · exact mul_le_mul' (pow_le_pow_left₀ zero_le' hb1 7) (hpreimageSub 1 3)
  have hMaxEqBy_38 : N * w (coordinateWronskian D b 0 3) ≤ max (N * w (coordinateWronskian D b 0 2)) (M * w (coordinateWronskian D b 2 3)) := by
    have h := congrArg w (mulIdentity_1329 D b 0 3 2)
    rw [map_mul, hw2Impl] at h
    rw [h]
    refine (Valuation.map_sub w _ _).trans (max_le_max ?_ ?_) <;> rw [map_mul]
    · exact mul_le_mul' hPowIdentity_11.le le_rfl
    · exact mul_le_mul' hb0Impl (equivPerm 2 3).le
  have hMaxEqBy_4 : N * w (coordinateWronskian D b 1 2) ≤ max (N * w (coordinateWronskian D b 1 3)) (M * w (coordinateWronskian D b 2 3)) := by
    have h := congrArg w (mulIdentity_1329 D b 1 2 3)
    rw [map_mul, hPowIdentity_11] at h
    rw [h]
    refine (Valuation.map_sub w _ _).trans (max_le_max ?_ ?_) <;> rw [map_mul]
    · exact mul_le_mul' hw2Impl.le le_rfl
    · exact mul_le_mul' hb1 le_rfl
  have aIdentity_77 : w (coordinateWronskian D b 0 1) < E :=
    aLtB_19 (lt_of_le_of_lt hMulEqBy_202 (mulStrictBound_3 hMN hE))
  have hMulLeMul_2 : w (coordinateWronskian D b 2 3) < E :=
    aLtB_19 (lt_of_le_of_lt hPowEqBy_599 (mulStrictBound_3 hPowEqPowLtPowLeft_2 hE))
  have hMaxIdentity_45 : w (coordinateWronskian D b 0 3) ≤ max (w (coordinateWronskian D b 0 2)) (w (coordinateWronskian D b 2 3)) :=
    aLeB_25 (hMaxEqBy_38.trans (max_le (mul_le_mul' le_rfl (le_max_left _ _))
      (mul_le_mul' hMN.le (le_max_right _ _)))) hN
  have hMaxIdentity_28 : w (coordinateWronskian D b 1 2) ≤ max (w (coordinateWronskian D b 1 3)) (w (coordinateWronskian D b 2 3)) :=
    aLeB_25 (hMaxEqBy_4.trans (max_le (mul_le_mul' le_rfl (le_max_left _ _))
      (mul_le_mul' hMN.le (le_max_right _ _)))) hN
  have hnuImpl : ∀ k, FourTermEighthPowers.derivativeInProof_2 D w δ (FourTermEighthPowers.equivPermLam k b) < X := fun k =>
    lt_of_le_of_lt (Finset.le_sup (f := fun k => FourTermEighthPowers.derivativeInProof_2 D w δ (FourTermEighthPowers.equivPermLam k b)) (Finset.mem_univ k)) h3
  have hm2Impl : w (FourTermEighthPowers.scaledDifferentialMinor D δ b 2) ^ 2 < X * N ^ 6 := by
    have h := hnuImpl 2
    have hA : maxCoordinateValuation w (FourTermEighthPowers.equivPermLam 2 b) = N := by rw [← hNe]; exact leAntisymmFinCasesEq w b
    have h0 : w (FourTermEighthPowers.equivPermLam 2 b 0) = maxCoordinateValuation w (FourTermEighthPowers.equivPermLam 2 b) := by rw [hA]; exact hw2Impl
    unfold FourTermEighthPowers.derivativeInProof_2 at h
    rw [if_pos h0, hA] at h
    have e : FourTermEighthPowers.equivPerm_6 D δ (FourTermEighthPowers.equivPermLam 2 b) = (FourTermEighthPowers.scaledDifferentialMinor D δ (FourTermEighthPowers.equivPermLam 2 b) 0 ^ 2 +
        b 3 * b 0 * coordinateWronskian D b 3 1 * coordinateWronskian D b 0 1) / b 2 ^ 7 := rfl
    rw [e, map_div₀, map_pow, hw2Impl] at h
    have h' := yLtPow hN 6 h
    have hT : w (b 3 * b 0 * coordinateWronskian D b 3 1 * coordinateWronskian D b 0 1) < X * N ^ 6 := by
      rw [map_mul, map_mul, map_mul, hPowIdentity_11, equivPerm 1 3]
      calc N * w (b 0) * w (coordinateWronskian D b 1 3) * w (coordinateWronskian D b 0 1)
          ≤ N * M * (w (coordinateWronskian D b 0 1) * E) := by
            rw [mul_assoc (N * w (b 0))]
            exact mul_le_mul' (mul_le_mul' le_rfl hb0Impl) (by rw [mul_comm]; exact mul_le_mul' le_rfl (hpreimageSub 1 3))
        _ ≤ N * M * (X * N ^ 4) := mul_le_mul' le_rfl h2'
        _ < N * N * (X * N ^ 4) := mulStrictBound_3 (mulStrictBound_47 hMN hN) hMulLeMulLeftIdentity
        _ = X * N ^ 6 := powIdentity_717 X N
    rw [← arithmeticEq_19 D δ b, ← map_pow]
    have e2 : FourTermEighthPowers.scaledDifferentialMinor D δ (FourTermEighthPowers.equivPermLam 2 b) 0 ^ 2 = (FourTermEighthPowers.scaledDifferentialMinor D δ (FourTermEighthPowers.equivPermLam 2 b) 0 ^ 2 +
        b 3 * b 0 * coordinateWronskian D b 3 1 * coordinateWronskian D b 0 1) - b 3 * b 0 * coordinateWronskian D b 3 1 * coordinateWronskian D b 0 1 := by ring
    rw [e2]
    exact lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt h' hT)
  have hMBound : w (FourTermEighthPowers.scaledDifferentialMinor D δ b 3) ^ 2 < X * N ^ 6 := by
    have h := hnuImpl 3
    have hA : maxCoordinateValuation w (FourTermEighthPowers.equivPermLam 3 b) = N := by
      rw [← hNe]
      refine leAntisymmUnivEq_2 w b _ (fun i => ?_) (fun j => ?_)
      · fin_cases i
        exacts [⟨3, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩]
      · fin_cases j
        exacts [⟨3, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩]
    have h0 : w (FourTermEighthPowers.equivPermLam 3 b 0) = maxCoordinateValuation w (FourTermEighthPowers.equivPermLam 3 b) := by rw [hA]; exact hPowIdentity_11
    unfold FourTermEighthPowers.derivativeInProof_2 at h
    rw [if_pos h0, hA] at h
    have e : FourTermEighthPowers.equivPerm_6 D δ (FourTermEighthPowers.equivPermLam 3 b) = (FourTermEighthPowers.scaledDifferentialMinor D δ (FourTermEighthPowers.equivPermLam 3 b) 0 ^ 2 +
        b 2 * b 1 * coordinateWronskian D b 2 0 * coordinateWronskian D b 1 0) / b 3 ^ 7 := rfl
    rw [e, map_div₀, map_pow, hPowIdentity_11] at h
    have h' := yLtPow hN 6 h
    have hT : w (b 2 * b 1 * coordinateWronskian D b 2 0 * coordinateWronskian D b 1 0) < X * N ^ 6 := by
      rw [map_mul, map_mul, map_mul, hw2Impl, equivPerm 0 2, equivPerm 0 1]
      calc N * w (b 1) * w (coordinateWronskian D b 0 2) * w (coordinateWronskian D b 0 1)
          ≤ N * M * (w (coordinateWronskian D b 0 1) * E) := by
            rw [mul_assoc (N * w (b 1))]
            exact mul_le_mul' (mul_le_mul' le_rfl hb1) (by rw [mul_comm]; exact mul_le_mul' le_rfl (hpreimageSub 0 2))
        _ ≤ N * M * (X * N ^ 4) := mul_le_mul' le_rfl h2'
        _ < N * N * (X * N ^ 4) := mulStrictBound_3 (mulStrictBound_47 hMN hN) hMulLeMulLeftIdentity
        _ = X * N ^ 6 := powIdentity_717 X N
    have e3Impl : FourTermEighthPowers.scaledDifferentialMinor D δ b 3 = -FourTermEighthPowers.scaledDifferentialMinor D δ (FourTermEighthPowers.equivPermLam 3 b) 0 := by rw [arithmeticEq_15 D δ b]; ring
    rw [e3Impl, Valuation.map_neg, ← map_pow]
    have e2 : FourTermEighthPowers.scaledDifferentialMinor D δ (FourTermEighthPowers.equivPermLam 3 b) 0 ^ 2 = (FourTermEighthPowers.scaledDifferentialMinor D δ (FourTermEighthPowers.equivPermLam 3 b) 0 ^ 2 +
        b 2 * b 1 * coordinateWronskian D b 2 0 * coordinateWronskian D b 1 0) - b 2 * b 1 * coordinateWronskian D b 2 0 * coordinateWronskian D b 1 0 := by ring
    rw [e2]
    exact lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt h' hT)
  have h13 : w (coordinateWronskian D b 1 3) * w (coordinateWronskian D b 0 1) < X * N ^ 4 := by
    have h := hnuImpl 0
    have hA : maxCoordinateValuation w (FourTermEighthPowers.equivPermLam 0 b) = N := hNe
    have hn0Impl : ¬ w (FourTermEighthPowers.equivPermLam 0 b 0) = maxCoordinateValuation w (FourTermEighthPowers.equivPermLam 0 b) := by
      rw [hA]; exact ne_of_lt (lt_of_le_of_lt hb0Impl hMN)
    have hc2Impl : w (FourTermEighthPowers.equivPermLam 0 b 2) = maxCoordinateValuation w (FourTermEighthPowers.equivPermLam 0 b) := by rw [hA]; exact hw2Impl
    unfold FourTermEighthPowers.derivativeInProof_2 at h
    rw [if_neg hn0Impl, if_pos hc2Impl, hA] at h
    have e : FourTermEighthPowers.equivPerm_8 D δ (FourTermEighthPowers.equivPermLam 0 b) = (b 0 ^ 7 * FourTermEighthPowers.scaledDifferentialMinor D δ b 2 ^ 2 + coordinateWronskian D b 1 3 *
        (b 2 ^ 8 * b 3 * coordinateWronskian D b 0 1 + (b 0 ^ 8 - b 1 ^ 8) * b 0 * coordinateWronskian D b 1 3)) / b 2 ^ 14 := rfl
    rw [e, map_div₀, map_pow, hw2Impl] at h
    have h' := yLtPow hN 13 h
    have hA1 : w (b 0 ^ 7 * FourTermEighthPowers.scaledDifferentialMinor D δ b 2 ^ 2) < X * N ^ 13 := by
      rw [map_mul, map_pow, map_pow]
      calc w (b 0) ^ 7 * w (FourTermEighthPowers.scaledDifferentialMinor D δ b 2) ^ 2 ≤ N ^ 7 * w (FourTermEighthPowers.scaledDifferentialMinor D δ b 2) ^ 2 :=
            mul_le_mul' (pow_le_pow_left₀ zero_le' (hle 0) 7) le_rfl
        _ < N ^ 7 * (X * N ^ 6) := mulStrictBound_47 hm2Impl (pow_ne_zero 7 hN)
        _ = X * N ^ 13 := powIdentity_1038 X N
    have hA2 : w (coordinateWronskian D b 1 3 * ((b 0 ^ 8 - b 1 ^ 8) * b 0 * coordinateWronskian D b 1 3)) < X * N ^ 13 := by
      rw [map_mul, map_mul, map_mul]
      calc w (coordinateWronskian D b 1 3) * (w (b 0 ^ 8 - b 1 ^ 8) * w (b 0) * w (coordinateWronskian D b 1 3))
          ≤ E * (M ^ 8 * M * E) := mul_le_mul' (hpreimageSub 1 3) (mul_le_mul' (mul_le_mul' hbe hb0Impl) (hpreimageSub 1 3))
        _ = M ^ 7 * (M * E) ^ 2 := powIdentity_1098 M E
        _ ≤ M ^ 7 * (X * N ^ 6) := mul_le_mul' le_rfl h1Impl
        _ < N ^ 7 * (X * N ^ 6) := mulStrictBound_3 hPowEqPowLtPowLeft_2 hPowEqPowMul
        _ = X * N ^ 13 := powIdentity_1038 X N
    have e3Impl : coordinateWronskian D b 1 3 * (b 2 ^ 8 * b 3 * coordinateWronskian D b 0 1) = (b 0 ^ 7 * FourTermEighthPowers.scaledDifferentialMinor D δ b 2 ^ 2 + coordinateWronskian D b 1 3 *
        (b 2 ^ 8 * b 3 * coordinateWronskian D b 0 1 + (b 0 ^ 8 - b 1 ^ 8) * b 0 * coordinateWronskian D b 1 3)) -
        b 0 ^ 7 * FourTermEighthPowers.scaledDifferentialMinor D δ b 2 ^ 2 - coordinateWronskian D b 1 3 * ((b 0 ^ 8 - b 1 ^ 8) * b 0 * coordinateWronskian D b 1 3) := by ring
    have hmainImpl : w (coordinateWronskian D b 1 3 * (b 2 ^ 8 * b 3 * coordinateWronskian D b 0 1)) < X * N ^ 13 := by
      rw [e3Impl]
      exact lt_of_le_of_lt ((Valuation.map_sub w _ _).trans (max_le_max (Valuation.map_sub w _ _) le_rfl))
        (max_lt (max_lt h' hA1) hA2)
    rw [map_mul, map_mul, map_mul, map_pow, hw2Impl, hPowIdentity_11, powIdentity_688, powIdentity_528] at hmainImpl
    exact aLtB_2 hmainImpl
  have hAddSubgroupBound : w (coordinateWronskian D b 0 2) * w (coordinateWronskian D b 0 1) < X * N ^ 4 := by
    have h := hnuImpl 1
    have hA : maxCoordinateValuation w (FourTermEighthPowers.equivPermLam 1 b) = N := by
      rw [← hNe]
      refine leAntisymmUnivEq_2 w b _ (fun i => ?_) (fun j => ?_)
      · fin_cases i
        exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩]
      · fin_cases j
        exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩]
    have hn0Impl : ¬ w (FourTermEighthPowers.equivPermLam 1 b 0) = maxCoordinateValuation w (FourTermEighthPowers.equivPermLam 1 b) := by
      rw [hA]; exact ne_of_lt (lt_of_le_of_lt hb1 hMN)
    have hc2Impl : w (FourTermEighthPowers.equivPermLam 1 b 2) = maxCoordinateValuation w (FourTermEighthPowers.equivPermLam 1 b) := by rw [hA]; exact hPowIdentity_11
    unfold FourTermEighthPowers.derivativeInProof_2 at h
    rw [if_neg hn0Impl, if_pos hc2Impl, hA] at h
    have e : FourTermEighthPowers.equivPerm_8 D δ (FourTermEighthPowers.equivPermLam 1 b) = (b 1 ^ 7 * FourTermEighthPowers.scaledDifferentialMinor D δ (FourTermEighthPowers.equivPermLam 1 b) 2 ^ 2 + coordinateWronskian D b 0 2 *
        (b 3 ^ 8 * b 2 * coordinateWronskian D b 1 0 + (b 1 ^ 8 - b 0 ^ 8) * b 1 * coordinateWronskian D b 0 2)) / b 3 ^ 14 := rfl
    rw [e, arithmeticEq_25 D δ b, map_div₀, map_pow, hPowIdentity_11] at h
    have h' := yLtPow hN 13 h
    have hA1 : w (b 1 ^ 7 * (-FourTermEighthPowers.scaledDifferentialMinor D δ b 3) ^ 2) < X * N ^ 13 := by
      rw [map_mul, map_pow, map_pow, Valuation.map_neg]
      calc w (b 1) ^ 7 * w (FourTermEighthPowers.scaledDifferentialMinor D δ b 3) ^ 2 ≤ N ^ 7 * w (FourTermEighthPowers.scaledDifferentialMinor D δ b 3) ^ 2 :=
            mul_le_mul' (pow_le_pow_left₀ zero_le' (hle 1) 7) le_rfl
        _ < N ^ 7 * (X * N ^ 6) := mulStrictBound_47 hMBound (pow_ne_zero 7 hN)
        _ = X * N ^ 13 := powIdentity_1038 X N
    have hA2 : w (coordinateWronskian D b 0 2 * ((b 1 ^ 8 - b 0 ^ 8) * b 1 * coordinateWronskian D b 0 2)) < X * N ^ 13 := by
      rw [map_mul, map_mul, map_mul]
      calc w (coordinateWronskian D b 0 2) * (w (b 1 ^ 8 - b 0 ^ 8) * w (b 1) * w (coordinateWronskian D b 0 2))
          ≤ E * (M ^ 8 * M * E) := mul_le_mul' (hpreimageSub 0 2) (mul_le_mul' (mul_le_mul' hSubEqMvPolynomial hb1) (hpreimageSub 0 2))
        _ = M ^ 7 * (M * E) ^ 2 := powIdentity_1098 M E
        _ ≤ M ^ 7 * (X * N ^ 6) := mul_le_mul' le_rfl h1Impl
        _ < N ^ 7 * (X * N ^ 6) := mulStrictBound_3 hPowEqPowLtPowLeft_2 hPowEqPowMul
        _ = X * N ^ 13 := powIdentity_1038 X N
    have e3Impl : coordinateWronskian D b 0 2 * (b 3 ^ 8 * b 2 * coordinateWronskian D b 1 0) = (b 1 ^ 7 * (-FourTermEighthPowers.scaledDifferentialMinor D δ b 3) ^ 2 + coordinateWronskian D b 0 2 *
        (b 3 ^ 8 * b 2 * coordinateWronskian D b 1 0 + (b 1 ^ 8 - b 0 ^ 8) * b 1 * coordinateWronskian D b 0 2)) -
        b 1 ^ 7 * (-FourTermEighthPowers.scaledDifferentialMinor D δ b 3) ^ 2 - coordinateWronskian D b 0 2 * ((b 1 ^ 8 - b 0 ^ 8) * b 1 * coordinateWronskian D b 0 2) := by ring
    have hmainImpl : w (coordinateWronskian D b 0 2 * (b 3 ^ 8 * b 2 * coordinateWronskian D b 1 0)) < X * N ^ 13 := by
      rw [e3Impl]
      exact lt_of_le_of_lt ((Valuation.map_sub w _ _).trans (max_le_max (Valuation.map_sub w _ _) le_rfl))
        (max_lt (max_lt h' hA1) hA2)
    rw [map_mul, map_mul, map_mul, map_pow, hPowIdentity_11, hw2Impl, equivPerm 0 1, powIdentity_688, powIdentity_528] at hmainImpl
    exact aLtB_2 hmainImpl
  have hPowEqLtOfLtOfLe_5 : w (coordinateWronskian D b 0 1) * w (coordinateWronskian D b 0 1) < X * N ^ 4 := lt_of_lt_of_le (mulStrictBound_47 aIdentity_77 hPowBound_94) h2'
  have hPowEqLtOfLtOfLe : w (coordinateWronskian D b 0 1) * w (coordinateWronskian D b 2 3) < X * N ^ 4 := lt_of_lt_of_le (mulStrictBound_47 hMulLeMul_2 hPowBound_94) h2'
  have hPowEqMulComm_2 : w (coordinateWronskian D b 0 1) * w (coordinateWronskian D b 0 2) < X * N ^ 4 := by rw [mul_comm]; exact hAddSubgroupBound
  have hPowEqMulComm : w (coordinateWronskian D b 0 1) * w (coordinateWronskian D b 1 3) < X * N ^ 4 := by rw [mul_comm]; exact h13
  have sf : ∀ i, w (coordinateWronskian D b i i) = 0 := fun i => by rw [valueEqZero_1477 D, map_zero]
  have key : ∀ i j, w (coordinateWronskian D b i j) ≤ w (coordinateWronskian D b 0 2) ∨ w (coordinateWronskian D b i j) ≤ w (coordinateWronskian D b 1 3) ∨
      w (coordinateWronskian D b i j) ≤ w (coordinateWronskian D b 0 1) ∨ w (coordinateWronskian D b i j) ≤ w (coordinateWronskian D b 2 3) := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact Or.inl (by rw [sf]; exact zero_le')
      | exact Or.inl le_rfl
      | exact Or.inr (Or.inl le_rfl)
      | exact Or.inr (Or.inr (Or.inl le_rfl))
      | exact Or.inr (Or.inr (Or.inr le_rfl))
      | exact Or.inl (le_of_eq (equivPerm _ _))
      | exact Or.inr (Or.inl (le_of_eq (equivPerm _ _)))
      | exact Or.inr (Or.inr (Or.inl (le_of_eq (equivPerm _ _))))
      | exact Or.inr (Or.inr (Or.inr (le_of_eq (equivPerm _ _))))
      | exact (le_max_iff.1 hMaxIdentity_45).elim Or.inl (fun h => Or.inr (Or.inr (Or.inr h)))
      | exact (le_max_iff.1 ((equivPerm _ _).trans_le hMaxIdentity_45)).elim Or.inl (fun h => Or.inr (Or.inr (Or.inr h)))
      | exact (le_max_iff.1 hMaxIdentity_28).elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inr h)))
      | exact (le_max_iff.1 ((equivPerm _ _).trans_le hMaxIdentity_28)).elim (fun h => Or.inr (Or.inl h))
          (fun h => Or.inr (Or.inr (Or.inr h)))
  have base : ∀ i j, w (coordinateWronskian D b 0 1) * w (coordinateWronskian D b i j) < X * N ^ 4 := fun i j => by
    rcases key i j with h | h | h | h
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) hPowEqMulComm_2
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) hPowEqMulComm
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) hPowEqLtOfLtOfLe_5
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) hPowEqLtOfLtOfLe
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
  rw [hOneLeMul_5] at hq
  have hPowEqBase : w (coordinateWronskian D b 0 1) * E < X * N ^ 4 := by rw [hq]; exact base q.1 q.2
  unfold FourTermEighthPowers.scaledMinorValuationRatio FourTermEighthPowers.firstWronskianRatio maxWronskianRatio
  rw [hNe, hOneLeMul_5, powIdentity_659, powIdentity_552]
  exact ⟨(div_lt_iff₀ (hNLeP 6)).2 hm2Impl, (div_lt_iff₀ (hNLeP 4)).2 hPowEqBase⟩

theorem subgroupEquiv_20 : binaryPolynomialBinaryPolynomial_4.subgroupEquiv_4 := by
  intro K F _ _ _ _ D w δ b X _ s hem h1 h2 h3
  exact powLtMul w δ s hem h1 h2 h3

end
end Arithmetic.TwoAdicEighthPowers

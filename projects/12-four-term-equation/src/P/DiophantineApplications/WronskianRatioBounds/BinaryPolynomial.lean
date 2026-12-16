import P.DiophantineApplications.WronskianRatioBounds.Arithmetic

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

theorem powIdentity_1001 (y N : Γ) : y * N ^ 9 = N * y * (N * N * N * N) ^ 2 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
theorem mulEqPow_44 (N : Γ) : N * N * N * N = N * N ^ 3 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
theorem aLeB_30 {a b c : Γ} (h : a * c ≤ b * c) (hc : c ≠ 0) : a ≤ b := by
  have h2 := mul_le_mul' h (le_refl c⁻¹)
  rwa [mul_inv_cancel_right₀ hc, mul_inv_cancel_right₀ hc] at h2

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)

theorem matrixIdentity_935 (a c : Fin 4 → F) :
    deletedCoordinateMinor D a c 1 = Matrix.det !![a 0, D (a 0), c 0; a 2, D (a 2), c 2; a 3, D (a 3), c 3] := by
  unfold deletedCoordinateMinor; congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem matrixIdentityMatrixEq_6 (x y : Fin 4 → F) :
    deletedCoordinateMinor D ![x 1, x 0, x 3, x 2] ![y 1, y 0, y 3, y 2] 0 = -deletedCoordinateMinor D x y 1 := by
  rw [matrixIdentity_741, matrixIdentity_935]; simp [Matrix.det_fin_three] <;> ring
theorem arithmeticEq_20 (δ : F → F) (b : Fin 4 → F) : FourTermEighthPowers.scaledDifferentialMinor D δ (FourTermEighthPowers.equivPermLam 1 b) 0 = -FourTermEighthPowers.scaledDifferentialMinor D δ b 1 := by
  show 4 * deletedCoordinateMinor D ![b 1, b 0, b 3, b 2] (δ ∘ ![b 1, b 0, b 3, b 2]) 0 = -(4 * deletedCoordinateMinor D b (δ ∘ b) 1)
  rw [finCasesEq_15 δ b 1 0 3 2, matrixIdentityMatrixEq_6]; ring

theorem addEqZero_19 (δ : F → F) (a : Fin 4 → F) :
    a 0 * FourTermEighthPowers.scaledDifferentialMinor D δ a 0 - a 1 * FourTermEighthPowers.scaledDifferentialMinor D δ a 1 + a 2 * FourTermEighthPowers.scaledDifferentialMinor D δ a 2 - a 3 * FourTermEighthPowers.scaledDifferentialMinor D δ a 3 = 0 := by
  simp only [FourTermEighthPowers.scaledDifferentialMinor]
  rw [matrixIdentity_741, matrixIdentity_935, matrixIdentity_710, matrixIdentity_703]
  simp [Matrix.det_fin_three] <;> ring

theorem subIdentity_317 (a : Fin 4 → F) {i j : Fin 4} (hi : a i ≠ 0) (hj : a j ≠ 0) :
    la D a i j = D (a j) / a j - D (a i) / a i := by
  unfold la coordinateWronskian
  first
  | (field_simp; ring)
  | field_simp
  | (rw [div_sub_div _ _ hj hi]; congr 1 <;> ring)

theorem nIdentity_63 (w : Valuation F Γ) (c : Fin 4 → F) (N : Γ) (h : ∀ i, w (c i) = N) : maxCoordinateValuation w c = N := by
  apply le_antisymm
  · show (Finset.univ.sup fun i => w (c i)) ≤ N
    exact Finset.sup_le fun i _ => (h i).le
  · calc N = w (c 0) := (h 0).symm
      _ ≤ maxCoordinateValuation w c := leSupMemUnivLe_2 w c 0
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem powIdentity_1047 [CharZero F] (w : Valuation F Γ) (δ : F → F) {a : Fin 4 → F} {ζ : F} {X : Γ}
    (h2 : w 2 < 1) (hz : ζ ^ 8 = -1) (s : FourTermEighthPowers.SubMatrixRelEqCases D a) (hO : FourTermEighthPowers.PostCarrier D w δ a ζ X)
    (hu' : ∀ i, w (a i) = maxCoordinateValuation w a) :
    FourTermEighthPowers.maxScaledMinorRatio D w δ a ≤ maxWronskianRatio D w a ∧ maxWronskianRatio D w a ^ 2 = X ∧ w ((la D a 0 1 + la D a 2 3) ^ 2) ≤ w 2 * X := by
  obtain ⟨hc, -⟩ := powLeX_2 w δ h2 hz s hO
  obtain ⟨hnR, hxi, residueEqZero_2⟩ := hO
  have hnc : ¬ ∃ q, FourTermEighthPowers.firstPairValuationRatio w (FourTermEighthPowers.subMemSubmodule a ζ q) < 1 := fun ⟨q, h⟩ => hc q h
  unfold FourTermEighthPowers.xi2 at hxi
  rw [dif_neg hnR, dif_neg hnc] at hxi
  unfold FourTermEighthPowers.padicIntIffValuation at residueEqZero_2
  rw [dif_neg hnR, dif_neg hnc] at residueEqZero_2
  have hX2 : max (maxWronskianRatio D w a) (FourTermEighthPowers.maxScaledMinorRatio D w δ a) ^ 2 = X :=
    xEqY_51 two_ne_zero (by rw [← pow_mul]; exact hxi)
  obtain ⟨N, hNe⟩ : ∃ N, maxCoordinateValuation w a = N := ⟨_, rfl⟩
  have hu : ∀ i, w (a i) = N := fun i => (hu' i).trans hNe
  have hN : N ≠ 0 := by rw [← hu 0]; exact (Valuation.ne_zero_iff w).2 (s.ne 0)
  have h0 := s.ne 0
  have h1 := s.ne 1
  have h2' := s.ne 2
  have h3 := s.ne 3
  have hwP : w (a 0 * a 1 * a 2 * a 3) = N * N * N * N := by simp only [map_mul, hu]
  have extInProof_11 : N * N * N * N ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hN hN) hN) hN
  have hEquivPermIdentity : ∀ k, N * w (FourTermEighthPowers.equivPerm_6 D δ (FourTermEighthPowers.equivPermLam k a)) ≤ w 2 * X := by
    intro k
    have hallImpl : ∀ i, w (FourTermEighthPowers.equivPermLam k a i) = N := by
      fin_cases k <;> intro i <;> fin_cases i <;> first | exact hu _ | simp [FourTermEighthPowers.equivPermLam, existsFrameFlat, hu]
    have hA := nIdentity_63 w _ N hallImpl
    have h := (Finset.le_sup (f := fun k => FourTermEighthPowers.derivativeInProof_2 D w δ (FourTermEighthPowers.equivPermLam k a)) (Finset.mem_univ k)).trans residueEqZero_2
    unfold FourTermEighthPowers.derivativeInProof_2 at h
    rw [if_pos (by rw [hA]; exact hallImpl 0), hA] at h
    exact h
  obtain ⟨E, hOneLeMul_5⟩ : ∃ E, (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2)) = E := ⟨_, rfl⟩
  have hep : maxWronskianRatio D w a = E / N ^ 2 := by unfold maxWronskianRatio; rw [hOneLeMul_5, hNe]
  have hla : ∀ i j, w (la D a i j) ≤ maxWronskianRatio D w a := by
    intro i j
    have hpreimageSub : w (coordinateWronskian D a i j) ≤ E := by
      rw [← hOneLeMul_5]; exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2)) (Finset.mem_univ (i, j))
    unfold la
    rw [map_div₀, map_mul, hu, hu, ← pow_two, hep]
    exact (div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 hN))).2 (by rw [div_mul_cancel₀ E (pow_ne_zero 2 hN)]; exact hpreimageSub)
  have hj : ∀ k, w (a k * FourTermEighthPowers.scaledDifferentialMinor D δ a k / (a 0 * a 1 * a 2 * a 3)) = FourTermEighthPowers.scaledMinorValuationRatio D w δ a k := by
    intro k
    unfold FourTermEighthPowers.scaledMinorValuationRatio
    rw [map_div₀, map_mul, hu, hwP, hNe, mulEqPow_44, mul_div_mul_left _ _ hN]
  have hjle : ∀ k, w (a k * FourTermEighthPowers.scaledDifferentialMinor D δ a k / (a 0 * a 1 * a 2 * a 3)) ≤ FourTermEighthPowers.maxScaledMinorRatio D w δ a := fun k => by
    rw [hj]; exact Finset.le_sup (f := FourTermEighthPowers.scaledMinorValuationRatio D w δ a) (Finset.mem_univ k)
  have hS : ∀ (k : Fin 4) (T : F), (a k * FourTermEighthPowers.scaledDifferentialMinor D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 + T =
      FourTermEighthPowers.equivPerm_6 D δ (FourTermEighthPowers.equivPermLam k a) * a k ^ 9 / (a 0 * a 1 * a 2 * a 3) ^ 2 →
      w ((a k * FourTermEighthPowers.scaledDifferentialMinor D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 + T) ≤ w 2 * X := by
    intro k T e
    rw [e, map_div₀, map_mul, map_pow, map_pow, hu, hwP]
    refine (div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 extInProof_11))).2 ?_
    rw [powIdentity_1001]
    exact mul_le_mul' (hEquivPermIdentity k) le_rfl
  have e0 : (a 0 * FourTermEighthPowers.scaledDifferentialMinor D δ a 0 / (a 0 * a 1 * a 2 * a 3)) ^ 2 + la D a 1 3 * la D a 2 3 =
      FourTermEighthPowers.equivPerm_6 D δ (FourTermEighthPowers.equivPermLam 0 a) * a 0 ^ 9 / (a 0 * a 1 * a 2 * a 3) ^ 2 := by
    rw [show FourTermEighthPowers.equivPerm_6 D δ (FourTermEighthPowers.equivPermLam 0 a) = (FourTermEighthPowers.scaledDifferentialMinor D δ a 0 ^ 2 + a 1 * a 2 * coordinateWronskian D a 1 3 * coordinateWronskian D a 2 3) /
      a 0 ^ 7 from rfl]
    unfold la
    first | (field_simp; ring) | field_simp
  have e1 : (a 1 * FourTermEighthPowers.scaledDifferentialMinor D δ a 1 / (a 0 * a 1 * a 2 * a 3)) ^ 2 + la D a 0 2 * la D a 3 2 =
      FourTermEighthPowers.equivPerm_6 D δ (FourTermEighthPowers.equivPermLam 1 a) * a 1 ^ 9 / (a 0 * a 1 * a 2 * a 3) ^ 2 := by
    rw [show FourTermEighthPowers.equivPerm_6 D δ (FourTermEighthPowers.equivPermLam 1 a) = (FourTermEighthPowers.scaledDifferentialMinor D δ (FourTermEighthPowers.equivPermLam 1 a) 0 ^ 2 +
      a 0 * a 3 * coordinateWronskian D a 0 2 * coordinateWronskian D a 3 2) / a 1 ^ 7 from rfl, arithmeticEq_20 D δ a]
    unfold la
    first | (field_simp; ring) | field_simp
  have e2 : (a 2 * FourTermEighthPowers.scaledDifferentialMinor D δ a 2 / (a 0 * a 1 * a 2 * a 3)) ^ 2 + la D a 3 1 * la D a 0 1 =
      FourTermEighthPowers.equivPerm_6 D δ (FourTermEighthPowers.equivPermLam 2 a) * a 2 ^ 9 / (a 0 * a 1 * a 2 * a 3) ^ 2 := by
    rw [show FourTermEighthPowers.equivPerm_6 D δ (FourTermEighthPowers.equivPermLam 2 a) = (FourTermEighthPowers.scaledDifferentialMinor D δ (FourTermEighthPowers.equivPermLam 2 a) 0 ^ 2 +
      a 3 * a 0 * coordinateWronskian D a 3 1 * coordinateWronskian D a 0 1) / a 2 ^ 7 from rfl, arithmeticEq_19 D δ a]
    unfold la
    first | (field_simp; ring) | field_simp
  have e3Impl : (a 3 * FourTermEighthPowers.scaledDifferentialMinor D δ a 3 / (a 0 * a 1 * a 2 * a 3)) ^ 2 + la D a 2 0 * la D a 1 0 =
      FourTermEighthPowers.equivPerm_6 D δ (FourTermEighthPowers.equivPermLam 3 a) * a 3 ^ 9 / (a 0 * a 1 * a 2 * a 3) ^ 2 := by
    rw [show FourTermEighthPowers.equivPerm_6 D δ (FourTermEighthPowers.equivPermLam 3 a) = (FourTermEighthPowers.scaledDifferentialMinor D δ (FourTermEighthPowers.equivPermLam 3 a) 0 ^ 2 +
      a 2 * a 1 * coordinateWronskian D a 2 0 * coordinateWronskian D a 1 0) / a 3 ^ 7 from rfl, arithmeticEq_15 D δ a]
    unfold la
    first | (field_simp; ring) | field_simp
  have s0 := hS 0 _ e0
  have s1 := hS 1 _ e1
  have s2 := hS 2 _ e2
  have s3Impl := hS 3 _ e3Impl
  have hjs : ∀ k, w (a k * FourTermEighthPowers.scaledDifferentialMinor D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 ≤ max (w 2 * X) (maxWronskianRatio D w a ^ 2) := by
    have g : ∀ (k : Fin 4) (T : F) (i j i' j' : Fin 4), T = la D a i j * la D a i' j' →
        w ((a k * FourTermEighthPowers.scaledDifferentialMinor D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 + T) ≤ w 2 * X →
        w (a k * FourTermEighthPowers.scaledDifferentialMinor D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 ≤ max (w 2 * X) (maxWronskianRatio D w a ^ 2) := by
      intro k T i j i' j' hT hs
      rw [← map_pow]
      have e : (a k * FourTermEighthPowers.scaledDifferentialMinor D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 =
          ((a k * FourTermEighthPowers.scaledDifferentialMinor D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 + T) - T := by ring
      rw [e]
      refine (w.map_sub _ _).trans (max_le_max hs ?_)
      rw [hT, map_mul, pow_two]
      exact mul_le_mul' (hla i j) (hla i' j')
    intro k
    fin_cases k
    · exact g 0 _ 1 3 2 3 rfl s0
    · exact g 1 _ 0 2 3 2 rfl s1
    · exact g 2 _ 3 1 0 1 rfl s2
    · exact g 3 _ 2 0 1 0 rfl s3Impl
  have hjm : FourTermEighthPowers.maxScaledMinorRatio D w δ a ≤ maxWronskianRatio D w a := by
    by_contra hlt
    push_neg at hlt
    have hEvalAddMonoidHomIdentity : X = FourTermEighthPowers.maxScaledMinorRatio D w δ a ^ 2 := by rw [← hX2, max_eq_right hlt.le]
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (FourTermEighthPowers.scaledMinorValuationRatio D w δ a)
    have hk' : w (a k * FourTermEighthPowers.scaledDifferentialMinor D δ a k / (a 0 * a 1 * a 2 * a 3)) = FourTermEighthPowers.maxScaledMinorRatio D w δ a := by
      rw [hj]; exact hk.symm
    have hLeAntisymmIdentity := hjs k
    rw [hk', ← hEvalAddMonoidHomIdentity] at hLeAntisymmIdentity
    have hClosedBallMembership : X ≠ 0 := by
      rw [hEvalAddMonoidHomIdentity]; exact pow_ne_zero 2 (ne_of_gt (lt_of_le_of_lt zero_le' hlt))
    have hlt1 : w 2 * X < X := by simpa using mulStrictBound_3 h2 hClosedBallMembership
    have hlt2 : maxWronskianRatio D w a ^ 2 < X := by rw [hEvalAddMonoidHomIdentity]; exact pow_lt_pow_left₀ hlt zero_le' two_ne_zero
    exact absurd hLeAntisymmIdentity (not_le.2 (max_lt hlt1 hlt2))
  have hEqInProof_61 : maxWronskianRatio D w a ^ 2 = X := by rw [← hX2, max_eq_left hjm]
  refine ⟨hjm, hEqInProof_61, ?_⟩
  have hx : ∀ i j, la D a i j = D (a j) / a j - D (a i) / a i := fun i j => subIdentity_317 D a (s.ne i) (s.ne j)
  have hMulIdentity_446 : ∀ k, w (a k * FourTermEighthPowers.scaledDifferentialMinor D δ a k / (a 0 * a 1 * a 2 * a 3)) ≤ maxWronskianRatio D w a := fun k => (hjle k).trans hjm
  have hee : maxWronskianRatio D w a * maxWronskianRatio D w a = X := by rw [← pow_two]; exact hEqInProof_61
  set P := a 0 * a 1 * a 2 * a 3 with hP
  set j0Impl := a 0 * FourTermEighthPowers.scaledDifferentialMinor D δ a 0 / P with hj0
  set j1Impl := a 1 * FourTermEighthPowers.scaledDifferentialMinor D δ a 1 / P with hj1
  set j2Impl := a 2 * FourTermEighthPowers.scaledDifferentialMinor D δ a 2 / P with hj2
  set hValuationSubringGtPowerSeries := a 3 * FourTermEighthPowers.scaledDifferentialMinor D δ a 3 / P with hj3Impl
  have hrel : j0Impl - j1Impl + j2Impl - hValuationSubringGtPowerSeries = 0 := by
    rw [hj0, hj1, hj2, hj3Impl]
    linear_combination (1 / P) * addEqZero_19 D δ a
  have hmainImpl : (la D a 0 1 + la D a 2 3) ^ 2 =
      (j0Impl ^ 2 + la D a 1 3 * la D a 2 3) + (j1Impl ^ 2 + la D a 0 2 * la D a 3 2) -
      (j2Impl ^ 2 + la D a 3 1 * la D a 0 1) - (hValuationSubringGtPowerSeries ^ 2 + la D a 2 0 * la D a 1 0) -
      2 * (j0Impl * j1Impl - j2Impl * hValuationSubringGtPowerSeries) + 2 * (la D a 0 1 * (la D a 0 1 - la D a 0 2 + la D a 0 3)) := by
    simp only [hx]
    linear_combination (-(j0Impl - j1Impl - j2Impl + hValuationSubringGtPowerSeries)) * hrel
  rw [hmainImpl]
  refine w.map_add_le (w.map_sub_le (w.map_sub_le (w.map_sub_le (w.map_add_le s0 s1) s2) s3Impl) ?_) ?_
  · rw [map_mul]
    refine mul_le_mul' le_rfl ((w.map_sub_le ?_ ?_).trans hee.le)
    · rw [map_mul]; exact mul_le_mul' (hMulIdentity_446 0) (hMulIdentity_446 1)
    · rw [map_mul]; exact mul_le_mul' (hMulIdentity_446 2) (hMulIdentity_446 3)
  · rw [map_mul]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul, ← hee]
    exact mul_le_mul' (hla 0 1) (w.map_add_le (w.map_sub_le (hla 0 1) (hla 0 2)) (hla 0 3))

theorem binaryPolynomial_12 : binaryPolynomialBinaryPolynomial_4.BinaryPolynomialImpl := by
  intro K F _ _ _ _ D w δ a ζ X h2 hz s hO hu
  exact powIdentity_1047 w δ h2 hz s hO hu

end
end Arithmetic.TwoAdicEighthPowers

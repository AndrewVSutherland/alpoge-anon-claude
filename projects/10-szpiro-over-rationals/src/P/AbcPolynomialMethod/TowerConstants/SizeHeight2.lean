import P.AbcPolynomialMethod.AbcOverRationals.TripleLogb

namespace Arithmetic.RationalAbc
open E

section ContainsSpecialLinearTopCondition
variable {x y a b : ℕ}
private theorem eNNRealBound_2 (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add 2 a b).symm
private theorem powBoundInProof_45 (h : x ≤ 2 ^ a) (k : ℕ) : x ^ k ≤ 2 ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul 2 a k).symm
private theorem xLePow_3 (h : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b := h.trans (Nat.pow_le_pow_right two_pos hab)
private theorem eNNRealBound (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) (hab : b ≤ a) : x + y ≤ 2 ^ (a + 1) := by
  have := xLePow_3 h' hab
  rw [pow_succ]
  omega
private theorem addLePow_9 (h : x ≤ 2 ^ a) : x + 1 ≤ 2 ^ (a + 1) := eNNRealBound h (b := 0) le_rfl (Nat.zero_le a)
end ContainsSpecialLinearTopCondition

theorem constantFamilyLePow {b n k B κ ε : ℕ} (hB : b + 3 ≤ B) (hn : 4 ≤ n) (hnb : n ≤ b) (hk : k ≤ 2 ^ κ)
    (hε : 2 * κ + b * b + 3 * b + 60 ≤ ε) : ConstantFamily.comparisonConstant b n k ≤ 2 ^ (19 * (n ^ 2 * B * ε * B)) := by
  have b2Impl : 2 * b ≤ 2 ^ b := by
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    have : c < 2 ^ c := Nat.lt_two_pow_self
    rw [pow_succ]
    omega
  have hPowIdentity_388 : 2 * b ≤ 2 ^ ε := xLePow_3 b2Impl (by omega)
  have hE : 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1) ≤ 2 ^ ε :=
    xLePow_3 (eNNRealBound_2 (eNNRealBound_2 (eNNRealBound_2 (show 100 ≤ 2 ^ 7 by norm_num) (show b + 1 ≤ 2 ^ b by omega)) hk)
      (addLePow_9 (eNNRealBound_2 (eNNRealBound_2 (eNNRealBound_2 (show 10 ^ 4 ≤ 2 ^ 14 by norm_num) (powBoundInProof_45 (show b ≤ 2 ^ b by omega) 2))
        (powBoundInProof_45 b2Impl b)) hk))) (by omega)
  simp only [ConstantFamily.comparisonConstant]
  generalize 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1) = E at hE
  have hPowIdentity_276 : n ≤ 2 ^ ε := by omega
  have hA : 4 * n * (5 + (b + 2) * E + 2 * b) ≤ 2 ^ (4 * ε) := by
    have h₁ : (b + 2) * E ≤ 2 ^ (ε + ε) := eNNRealBound_2 (by omega) hE
    have h₂ : 5 + (b + 2) * E ≤ 2 ^ (ε + ε + 1) :=
      (add_comm _ _).trans_le (eNNRealBound h₁ (show 5 ≤ 2 ^ 3 by norm_num) (by omega))
    exact xLePow_3 (eNNRealBound_2 (eNNRealBound_2 (show 4 ≤ 2 ^ 2 by norm_num) hPowIdentity_276) (eNNRealBound h₂ hPowIdentity_388 (by omega))) (by omega)
  generalize 4 * n * (5 + (b + 2) * E + 2 * b) = A at hA
  have factorialBound : 16 * ε ≤ n ^ 2 * B * ε :=
    Nat.mul_le_mul_right ε ((Nat.pow_le_pow_left hn 2).trans (Nat.le_mul_of_pos_right _ (by omega)))
  have hH : (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2) ≤ 2 ^ (8 * (n ^ 2 * B * ε)) := by
    refine xLePow_3 (powBoundInProof_45 (eNNRealBound_2 (powBoundInProof_45 (show 3 ≤ 2 ^ 2 by norm_num) _) (powBoundInProof_45 hE _)) _) ?_
    have h₁ : 2 * (25 + b) + ε * (b + 2) ≤ ε * B :=
      le_trans (by rw [show b + 3 = b + 2 + 1 from rfl, mul_add_one]; omega) (Nat.mul_le_mul_left ε hB)
    exact (Nat.mul_le_mul_right _ h₁).trans_eq (by ring)
  generalize (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2) = H at hH
  generalize n ^ 2 * B * ε = W at factorialBound hH
  have hY : 7 * n * H * b * E ^ 3 * A ^ 2 ≤ 2 ^ (9 * W) :=
    xLePow_3 (eNNRealBound_2 (eNNRealBound_2 (eNNRealBound_2 (eNNRealBound_2 (eNNRealBound_2 (show 7 ≤ 2 ^ 3 by norm_num) hPowIdentity_276) hH) (show b ≤ 2 ^ ε by omega))
      (powBoundInProof_45 hE 3)) (powBoundInProof_45 hA 2)) (by omega)
  have h₁ : 9 * W * (2 * b) ≤ 18 * (W * B) := (Nat.mul_le_mul_left _ (show 2 * b ≤ 2 * B by omega)).trans_eq (by ring)
  have h₂ : W ≤ W * B := Nat.le_mul_of_pos_right _ (by omega)
  exact xLePow_3 (eNNRealBound (eNNRealBound_2 (eNNRealBound_2 (eNNRealBound_2 (eNNRealBound_2 (eNNRealBound_2 (show 100 ≤ 2 ^ 7 by norm_num)
    (show b ≤ 2 ^ ε by omega)) hPowIdentity_276) (powBoundInProof_45 hE 3)) hA) (powBoundInProof_45 hY (2 * b))) (show 100 ≤ 2 ^ 7 by norm_num) (by omega))
    (by omega)

theorem maxLePow_30 {n : ℕ} (hn : 65 ≤ n) : 200 * DenseGeometryEstimates.maxInProof_36 n ≤ 2 ^ 24 * (n * n * n) := by
  have q : 65 * n ≤ n * n := Nat.mul_le_mul_right n hn
  have hb : DenseGeometryEstimates.maxInProof_24 n ≤ 112 * (n * n) := by
    have h₁ : (108 * n + 72) * (n + 1) = 108 * (n * n) + 180 * n + 72 := by ring
    have h₂ : maxInProof_2 2000 n ≤ n + 2000 := by unfold maxInProof_2; omega
    unfold DenseGeometryEstimates.maxInProof_24
    omega
  have hc : DenseGeometryEstimates.maxInProof_23 n ≤ 233 * n := by unfold DenseGeometryEstimates.maxInProof_23; omega
  have h₁ : DenseGeometryEstimates.maxInProof_24 n * DenseGeometryEstimates.maxInProof_23 n ≤ 26096 * (n * n * n) := (Nat.mul_le_mul hb hc).trans_eq (by ring)
  have h₂ : n * n ≤ n * n * n := Nat.le_mul_of_pos_right _ (by omega)
  unfold DenseGeometryEstimates.maxInProof_36
  omega

theorem arithmeticBound_10 {a n k u : ℕ} (hn : 65 ≤ n) (ha : 0 < a) (hu : n ≤ u) (han : a * n ≤ 1803 * u)
    (hk : k ≤ 2 ^ (48 * u)) : towerConstantsSize a 2 n k + 2 ≤ 2 ^ (2 ^ 103 * (u ^ 4 * n ^ 5)) := by
  have mvPolynomialEqDet : 65 * u ≤ u * u := Nat.mul_le_mul_right u (hn.trans hu)
  have frameInProof_7 := powBoundInProof_45 hk 8
  simp only [towerConstantsSize, arithmeticInProof_16, towerConstantsSize_3, constantFamilyComparisonConstant_2, SubIffFamCondition_2.constantFamilyComparisonConstant_4]
  have hR : towerConstantsSize_2 ((4 * 2 + 2) * a) 2 n (1000 * k ^ 8) ≤ 2 ^ (1160642560 * (u * u)) := by
    have h₁ : 2 * (1000 * k ^ 8) + 2 ≤ 2 ^ (385 * u) :=
      xLePow_3 (eNNRealBound (eNNRealBound_2 (show 2 ≤ 2 ^ 1 by norm_num) (eNNRealBound_2 (show 1000 ≤ 2 ^ 10 by norm_num) frameInProof_7))
        (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) (by omega)
    have h₂ : (4 * 2 + 14) * ((2 * 2 + 3) * ((4 * 2 + 2) * a) * n) + 10 * (2 + 2) ≤ 3014656 * u := by
      have : (2 * 2 + 3) * ((4 * 2 + 2) * a) * n = 70 * (a * n) := by ring
      omega
    exact xLePow_3 (powBoundInProof_45 h₁ _) ((Nat.mul_le_mul_left _ h₂).trans_eq (by ring))
  generalize towerConstantsSize_2 ((4 * 2 + 2) * a) 2 n (1000 * k ^ 8) = R at hR
  obtain ⟨b, hb, b₁, b₂⟩ : ∃ b, (2 * 2 + 3) * ((4 * 2 + 2) * a) * n = b ∧ n ≤ b ∧ b + 3 ≤ 2 ^ 17 * u := by
    have : n ≤ a * n := Nat.le_mul_of_pos_left n ha
    exact ⟨70 * (a * n), by ring, by omega, by omega⟩
  rw [hb]
  have bbImpl : b * b ≤ 2 ^ 34 * (u * u) :=
    (Nat.mul_le_mul (show b ≤ 2 ^ 17 * u by omega) (show b ≤ 2 ^ 17 * u by omega)).trans_eq (by ring)
  have hF := constantFamilyLePow (κ := 2 ^ 33 * (u * u)) (ε := 2 ^ 36 * (u * u)) (k := 20 * R ^ 4) b₂ (by omega) b₁
    (xLePow_3 (eNNRealBound_2 (show 20 ≤ 2 ^ 5 by norm_num) (powBoundInProof_45 hR 4)) (by omega)) (by omega)
  generalize ConstantFamily.comparisonConstant b n (20 * R ^ 4) = F at hF
  rw [show n ^ 2 * (2 ^ 17 * u) * (2 ^ 36 * (u * u)) * (2 ^ 17 * u) = 2 ^ 70 * (u * u * (u * u * n ^ 2)) by ring] at hF
  have w₁ : u * u ≤ u * u * (u * u * n ^ 2) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by positivity))
  have w₂ : u * u * (u * u * n ^ 2) * (n * n * n) = u ^ 4 * n ^ 5 := by ring
  generalize u * u * (u * u * n ^ 2) = W at hF w₁ w₂
  have hQ : 100 * (2 * R * F) ^ 3 ≤ 2 ^ (2 ^ 76 * W) :=
    xLePow_3 (eNNRealBound_2 (show 100 ≤ 2 ^ 7 by norm_num) (powBoundInProof_45 (eNNRealBound_2 (eNNRealBound_2 (show 2 ≤ 2 ^ 1 by norm_num) hR) hF) 3))
      (by omega)
  have w₃ : W ≤ u ^ 4 * n ^ 5 := w₂ ▸ Nat.le_mul_of_pos_right _ (by positivity)
  have hL : (100 * (2 * R * F) ^ 3) ^ (200 * DenseGeometryEstimates.maxInProof_36 n) ≤ 2 ^ (2 ^ 100 * (u ^ 4 * n ^ 5)) :=
    xLePow_3 (powBoundInProof_45 hQ _) ((Nat.mul_le_mul_left _ (maxLePow_30 hn)).trans_eq (by rw [← w₂]; ring))
  generalize u ^ 4 * n ^ 5 = V at w₃ hL
  exact xLePow_3 (eNNRealBound (powBoundInProof_45 (eNNRealBound_2 (eNNRealBound_2 (show 10 ^ 4 ≤ 2 ^ 14 by norm_num) frameInProof_7)
    (addLePow_9 (eNNRealBound_2 (addLePow_9 hL) hR))) 2) (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) (by omega)

theorem sizeHeight : AbcStatementTowerCondition := by
  intro hS j hj
  have hk := hS j hj
  have hDepthEqTransLe : 64 ≤ depth j := (show 64 = 2 ^ 6 from rfl).trans_le
    (Nat.pow_le_pow_right two_pos (show 6 ≤ depthSize j by unfold depthSize; omega))
  have modelInProof_5 : depth j ^ 9 ≤ 2 ^ (depthSize j * 9) := powBoundInProof_45 le_rfl 9
  have hDepthEqBy : (depth j + 1) ^ 9 ≤ 2 ^ (1 + depthSize j * 9) := by
    have h := Nat.pow_le_pow_left (show 64 * (depth j + 1) ≤ 65 * depth j by omega) 9
    rw [mul_pow, mul_pow] at h
    refine le_trans ?_ (eNNRealBound_2 (show 2 ≤ 2 ^ 1 by norm_num) modelInProof_5)
    omega
  have hPowerSeriesGt : j ^ 4 ≤ 2 ^ (14 + j / 11 * 4) := by
    have h₁ : j / 11 < 2 ^ (j / 11) := Nat.lt_two_pow_self
    refine (Nat.pow_le_pow_left (show j ≤ 11 * 2 ^ (j / 11) by omega) 4).trans ?_
    rw [mul_pow]
    exact eNNRealBound_2 (by norm_num) (powBoundInProof_45 le_rfl 4)
  have main := arithmeticBound_10 (a := 3 * injOnDistinct j + 5) (n := depth j + 1) (u := j * (depth j + 1)) (k := size j)
    (by omega) (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    ((Nat.mul_le_mul_right _ (show 3 * injOnDistinct j + 5 ≤ 1803 * j by unfold injOnDistinct; omega)).trans_eq (mul_assoc _ _ _))
    (hk.trans_eq (by rw [mul_assoc]))
  refine xLePow_3 main ?_
  rw [show (j * (depth j + 1)) ^ 4 * (depth j + 1) ^ 5 = j ^ 4 * (depth j + 1) ^ 9 by ring]
  exact xLePow_3 (b := 36 * j + 107) (eNNRealBound_2 (le_refl (2 ^ 103)) (eNNRealBound_2 hPowerSeriesGt hDepthEqBy)) (by unfold depthSize; omega)

end Arithmetic.RationalAbc

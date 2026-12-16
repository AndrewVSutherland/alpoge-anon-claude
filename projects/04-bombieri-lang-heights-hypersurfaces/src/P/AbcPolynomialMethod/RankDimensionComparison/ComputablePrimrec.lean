import P.AbcPolynomialMethod.RankDimensionComparison.ComputableComparisonConstant

open scoped BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
namespace UnpairedMulOneDivCancelTheory

theorem oneLePow_17 (a : ℝ) (ha : 1 ≤ a) : ∀ n : ℕ, 1 ≤ a ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ]
    have := oneLePow_17 a ha n
    nlinarith

theorem powBoundInProof_1589 (b : ℕ) (hb : 1 ≤ b) : (2 : ℝ) ≤ (2 * (b : ℝ)) ^ b := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  rw [pow_succ]
  have hc : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have h1 : (2 : ℝ) ≤ 2 * ((c + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h2 : (1 : ℝ) ≤ (2 * ((c + 1 : ℕ) : ℝ)) ^ c := oneLePow_17 _ (by linarith) c
  nlinarith

theorem maxNonneg_7 (b : ℕ) : 0 ≤ maxInProof_15 b := by
  have h : 0 ≤ maxInProof_30 b (coeffEqF b) := by unfold maxInProof_30 isAdicCompleteIdeal_2 cVImpl; positivity
  unfold maxInProof_15
  have := le_max_right (max (max (maxInProof_22 b (coeffEqF b)) (maxInProof_37 b (coeffEqF b))) (maxInProof_28 b (coeffEqF b))) (maxInProof_30 b (coeffEqF b))
  linarith

theorem maxLePow_25 (b : ℕ) (hb : 1 ≤ b) : maxInProof_15 b ≤ 10 ^ 4 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
  have hB : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hX := powBoundInProof_1589 b hb
  have hc0 : |coeffEqF b| = 65 * (b : ℝ) + 5 := by
    unfold coeffEqF
    rw [abs_of_nonneg (by positivity)]
    ring
  have hB2 : (b : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
  have f1 : (b : ℝ) * (2 * (b : ℝ)) ^ b ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b :=
    mul_le_mul_of_nonneg_right hB2 (by linarith)
  have pairIdentity : (b : ℝ) ^ 2 * 2 ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b :=
    mul_le_mul_of_nonneg_left hX (by positivity)
  have f2 : 2 * (b : ℝ) ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by linarith
  have f3Impl : (2 : ℝ) ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by linarith
  have hT : maxInProof_30 b (coeffEqF b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [maxInProof_30, isAdicCompleteIdeal_2, cVImpl, hc0]; nlinarith
  have indepInProof_40 : maxInProof_28 b (coeffEqF b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [maxInProof_28, maxInProof_30, maxInProof_45, isAdicCompleteIdeal_2, maxInProof_40, cVImpl, hc0]; nlinarith
  have hLogBound_47 : maxInProof_22 b (coeffEqF b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [maxInProof_22, maxInProof_28, maxInProof_30, maxInProof_45, maxInProof_35, maxInProof_26, isAdicCompleteIdeal_2, maxInProof_40, cVImpl, hc0]; nlinarith
  have locInProof_62 : maxInProof_37 b (coeffEqF b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [maxInProof_37, maxInProof_28, maxInProof_30, maxInProof_45, maxInProof_35, maxInProof_26, isAdicCompleteIdeal_2, maxInProof_40, cVImpl, hc0]; nlinarith
  have hmax := max_le (max_le (max_le hLogBound_47 locInProof_62) indepInProof_40) hT
  unfold maxInProof_15
  nlinarith

theorem minMaxPos (b k : ℕ) (hk : 1 ≤ k) : 0 < minMax_2 b k ∧ minMax_2 b k ≤ 1 ∧
    100 * ((b : ℝ) + 1) * minMax_2 b k ≤ 1 ∧ maxInProof_15 b * k * minMax_2 b k ≤ 1 / k := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hc := maxNonneg_7 b
  have hTotalDegreeLePow : 0 ≤ maxInProof_15 b * k := mul_nonneg hc (by linarith)
  have hc1 : 0 < maxInProof_15 b * k + 1 := by linarith
  have hp : (0 : ℝ) < 100 * ((b : ℝ) + 1) := by positivity
  have h1 : 0 < 1 / (100 * ((b : ℝ) + 1)) := by positivity
  have h2 : 0 < (1 / (k : ℝ)) / (maxInProof_15 b * k + 1) := div_pos (by positivity) hc1
  have e0 : 0 < minMax_2 b k := by unfold minMax_2; exact lt_min one_pos (lt_min h1 h2)
  have e1 : minMax_2 b k ≤ 1 := by unfold minMax_2; exact min_le_left _ _
  have e2 : minMax_2 b k ≤ 1 / (100 * ((b : ℝ) + 1)) := by
    unfold minMax_2; exact (min_le_right _ _).trans (min_le_left _ _)
  have e3Impl : minMax_2 b k ≤ (1 / (k : ℝ)) / (maxInProof_15 b * k + 1) := by
    unfold minMax_2; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨e0, e1, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left e2 hp.le
    rwa [mul_one_div_cancel hp.ne'] at this
  · have h3 := mul_le_mul_of_nonneg_left e3Impl hTotalDegreeLePow
    have h4 : maxInProof_15 b * k * ((1 / (k : ℝ)) / (maxInProof_15 b * k + 1)) ≤ 1 / k := by
      rw [← mul_div_assoc, div_le_iff₀ hc1]
      have : (0 : ℝ) ≤ 1 / k := by positivity
      nlinarith
    linarith

def matrixInProof_52 (b k : ℕ) : ℕ := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
def matrixInProof_63 (b n k : ℕ) : ℕ := 4 * n * (5 + (b + 2) * matrixInProof_52 b k + 2 * b)
def computableGt_20 (b n k : ℕ) : ℕ := (3 ^ (25 + b) * matrixInProof_52 b k ^ (b + 2)) ^ (8 * n ^ 2)
def computableGtMatrix (b n k : ℕ) : ℕ := 7 * n * computableGt_20 b n k * b * matrixInProof_52 b k ^ 3 * matrixInProof_63 b n k ^ 2

theorem comparisonConstantEqMatrix (b n k : ℕ) :
    comparisonConstant b n k = 100 * b * n * matrixInProof_52 b k ^ 3 * matrixInProof_63 b n k * computableGtMatrix b n k ^ (2 * b) + 100 := rfl

theorem pm {a a' m m' : ℕ} (ha : 1 ≤ a) (h : a ≤ a') (hm : m ≤ m') : a ^ m ≤ a' ^ m' :=
  le_trans (Nat.pow_le_pow_left h m) (Nat.pow_le_pow_right (by omega) hm)

section mono
variable {b b' n n' k k' : ℕ} (hb : 1 ≤ b) (hn : 1 ≤ n) (hk : 1 ≤ k) (hbbImpl : b ≤ b') (hnn : n ≤ n') (hkkImpl : k ≤ k')
include hb hk in
theorem matrixPos_14 : 0 < matrixInProof_52 b k := by
  unfold matrixInProof_52
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos b)) (by omega)) (Nat.succ_pos _)
include hb hbbImpl hkkImpl in
theorem matrixBound_254 : matrixInProof_52 b k ≤ matrixInProof_52 b' k' := by
  unfold matrixInProof_52
  have hx : (2 * b) ^ b ≤ (2 * b') ^ b' := pm (by omega) (by omega) hbbImpl
  gcongr
include hb hk hbbImpl hnn hkkImpl in
theorem matrixBound_232 : matrixInProof_63 b n k ≤ matrixInProof_63 b' n' k' := by
  unfold matrixInProof_63
  have := matrixBound_254 hb hbbImpl hkkImpl
  gcongr
include hb hn hk in
theorem matrixPos_15 : 0 < matrixInProof_63 b n k := by
  unfold matrixInProof_63
  exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by positivity)
include hb hk in
theorem computableGtPos : 0 < computableGt_20 b n k := by
  unfold computableGt_20
  exact pow_pos (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (matrixPos_14 hb hk) _)) _
include hb hk hbbImpl hnn hkkImpl in
theorem computableGtBound_2 : computableGt_20 b n k ≤ computableGt_20 b' n' k' := by
  unfold computableGt_20
  have h1 : 3 ^ (25 + b) ≤ 3 ^ (25 + b') := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : matrixInProof_52 b k ^ (b + 2) ≤ matrixInProof_52 b' k' ^ (b' + 2) := pm (matrixPos_14 hb hk) (matrixBound_254 hb hbbImpl hkkImpl) (by omega)
  have h3 : 3 ^ (25 + b) * matrixInProof_52 b k ^ (b + 2) ≤ 3 ^ (25 + b') * matrixInProof_52 b' k' ^ (b' + 2) := Nat.mul_le_mul h1 h2
  have h4 : 8 * n ^ 2 ≤ 8 * n' ^ 2 := by gcongr
  exact pm (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (matrixPos_14 hb hk) _)) h3 h4
include hb hn hk in
theorem valuePos_172 : 0 < computableGtMatrix b n k := by
  unfold computableGtMatrix
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega))
    (computableGtPos hb hk)) (by omega)) (pow_pos (matrixPos_14 hb hk) _)) (pow_pos (matrixPos_15 hb hn hk) _)
include hb hn hk hbbImpl hnn hkkImpl in
theorem unfoldMatrixBoundLe : computableGtMatrix b n k ≤ computableGtMatrix b' n' k' := by
  unfold computableGtMatrix
  have h1 := computableGtBound_2 (n := n) (n' := n') hb hk hbbImpl hnn hkkImpl
  have h2 := matrixBound_254 hb hbbImpl hkkImpl
  have h3 := matrixBound_232 hb hk hbbImpl hnn hkkImpl
  gcongr
include hb hn hk hbbImpl hnn hkkImpl in
theorem comparisonConstantBound : comparisonConstant b n k ≤ comparisonConstant b' n' k' := by
  rw [comparisonConstantEqMatrix, comparisonConstantEqMatrix]
  have h2 := matrixBound_254 hb hbbImpl hkkImpl
  have h3 := matrixBound_232 hb hk hbbImpl hnn hkkImpl
  have h4 : computableGtMatrix b n k ^ (2 * b) ≤ computableGtMatrix b' n' k' ^ (2 * b') :=
    pm (valuePos_172 hb hn hk) (unfoldMatrixBoundLe hb hn hk hbbImpl hnn hkkImpl) (by omega)
  gcongr
end mono

theorem comparisonConstantIdentity (b n k : ℕ) (h : b * n * k = 0) : comparisonConstant b n k = 100 := by
  rw [comparisonConstantEqMatrix]
  rcases Nat.mul_eq_zero.1 h with h | h
  · rcases Nat.mul_eq_zero.1 h with h | h <;> simp [h]
  · simp [h, matrixInProof_52]

theorem coeffIdentity {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => f x + g x :=
  Primrec.nat_add.to_comp.comp hf hg
theorem coeffMemW {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => f x * g x :=
  Primrec.nat_mul.to_comp.comp hf hg
theorem computableGtPow {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => f x ^ g x :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
theorem computableGtC (c : ℕ) : Computable fun _ : ℕ => c := Computable.const c

end UnpairedMulOneDivCancelTheory

open UnpairedMulOneDivCancelTheory in
theorem maxNonneg : MaxMinMaxCondition :=
  ⟨fun b hb => ⟨maxNonneg_7 b, maxLePow_25 b hb⟩, fun b k hk => minMaxPos b k hk⟩

open UnpairedMulOneDivCancelTheory in
theorem leAddLeftPosOfNeZero : ComparisonConstantComputable := by
  intro b b' n n' k k' hbbImpl hnn hkkImpl
  by_cases h : b * n * k = 0
  · rw [comparisonConstantIdentity b n k h, comparisonConstantEqMatrix]
    exact Nat.le_add_left _ _
  · have hb : 1 ≤ b := Nat.pos_of_ne_zero (fun h0 => h (by simp [h0]))
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (fun h0 => h (by simp [h0]))
    have hk : 1 ≤ k := Nat.pos_of_ne_zero (fun h0 => h (by simp [h0]))
    exact comparisonConstantBound hb hn hk hbbImpl hnn hkkImpl

open UnpairedMulOneDivCancelTheory in
theorem ncardCard_2 : ComputableComparisonConstant := by
  have hidImpl : Computable fun k : ℕ => k := Computable.id
  have hb : Computable fun k : ℕ => k ^ 2 := computableGtPow hidImpl (computableGtC 2)
  have hE : Computable fun k : ℕ => matrixInProof_52 (k ^ 2) k := by
    have h := coeffMemW (coeffMemW (coeffMemW (computableGtC 100) (coeffIdentity hb (computableGtC 1))) hidImpl)
      (coeffIdentity (coeffMemW (coeffMemW (coeffMemW (computableGtC (10 ^ 4)) (computableGtPow hb (computableGtC 2))) (computableGtPow (coeffMemW (computableGtC 2) hb) hb)) hidImpl) (computableGtC 1))
    exact h
  have hA : Computable fun k : ℕ => matrixInProof_63 (k ^ 2) k k := by
    have h := coeffMemW (coeffMemW (computableGtC 4) hidImpl) (coeffIdentity (coeffIdentity (computableGtC 5) (coeffMemW (coeffIdentity hb (computableGtC 2)) hE)) (coeffMemW (computableGtC 2) hb))
    exact h
  have hH : Computable fun k : ℕ => computableGt_20 (k ^ 2) k k := by
    have h := computableGtPow (coeffMemW (computableGtPow (computableGtC 3) (coeffIdentity (computableGtC 25) hb)) (computableGtPow hE (coeffIdentity hb (computableGtC 2))))
      (coeffMemW (computableGtC 8) (computableGtPow hidImpl (computableGtC 2)))
    exact h
  have hY : Computable fun k : ℕ => computableGtMatrix (k ^ 2) k k := by
    have h := coeffMemW (coeffMemW (coeffMemW (coeffMemW (coeffMemW (computableGtC 7) hidImpl) hH) hb) (computableGtPow hE (computableGtC 3))) (computableGtPow hA (computableGtC 2))
    exact h
  have h := coeffIdentity (coeffMemW (coeffMemW (coeffMemW (coeffMemW (computableGtC 100) hb) hidImpl) (computableGtPow hE (computableGtC 3))) hA)
    (computableGtC 100)
  have h' : Computable fun k : ℕ =>
      100 * k ^ 2 * k * matrixInProof_52 (k ^ 2) k ^ 3 * matrixInProof_63 (k ^ 2) k k * computableGtMatrix (k ^ 2) k k ^ (2 * k ^ 2) + 100 := by
    have h2 := coeffIdentity (coeffMemW (coeffMemW (coeffMemW (coeffMemW (coeffMemW (computableGtC 100) hb) hidImpl) (computableGtPow hE (computableGtC 3))) hA)
      (computableGtPow hY (coeffMemW (computableGtC 2) hb))) (computableGtC 100)
    exact h2
  have heq : comparisonConstantDiagonal = fun k : ℕ =>
      100 * k ^ 2 * k * matrixInProof_52 (k ^ 2) k ^ 3 * matrixInProof_63 (k ^ 2) k k * computableGtMatrix (k ^ 2) k k ^ (2 * k ^ 2) + 100 := by
    funext k; exact comparisonConstantEqMatrix (k ^ 2) k k
  unfold ComputableComparisonConstant
  rw [heq]
  exact h'

end Arithmetic.E.ConstantFamily

import P.NumberFieldHouses.IntegralPointsAllDegrees.FlatIrreducible
import P.NumberFieldHouses.PlaneModels.AbcStatementBound
import P.NumberFieldHouses.IntegralPointsAllDegrees.AbcStatementLeAdd
import P.NumberFieldHouses.IntegralPointsAllDegrees.SupportHouse

noncomputable section
namespace Arithmetic.IntegralPoints.SiegelCondition_2
open NumberField Polynomial Module PlaneModel
open D.PairFilterLogUpdateCommData (abcStatementNonneg_3)

section HyperbolicUniformPointsCondition
variable {K : Type} [Field K] [NumberField K]

theorem mulLeAdd_2 (x y : K) : AbcStatement.ht (x * y) ≤ AbcStatement.ht x + AbcStatement.ht y := by
  unfold AbcStatement.ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) (Nat.cast_nonneg _)

theorem sumLeCard_2 {ι : Type} (s : Finset ι) (x : ι → K) :
    AbcStatement.ht (∑ i ∈ s, x i) ≤ s.card + ∑ i ∈ s, AbcStatement.ht (x i) := by
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  have h := Height.logHeight₁_sum_le s x
  rw [NumberField.totalWeight_eq_finrank] at h
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg s.card)) hd.le
  unfold AbcStatement.ht
  rw [← Finset.sum_div, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

theorem logBound_220 {a : 𝓞 K} {Λ : ℝ} (h : Real.log (max 1 (house (a : K))) ≤ Λ) : AbcStatement.ht (a : K) ≤ Λ + 1 := by
  have h0 : 0 ≤ Λ := le_trans (Real.log_nonneg (le_max_left 1 _)) h
  have h1 := abcStatementLeAdd (P := X + C a) (Λ := Λ) (t₀ := -(a : K)) (X_add_C_ne_zero a) (fun k => by
    rcases k with _ | _ | k
    · simpa using h
    · simpa [D.PairFilterLogUpdateCommData.houseEqOne] using h0
    · simpa [coeff_X, D.PairFilterLogUpdateCommData.houseEqZero] using h0) (by simp)
  simpa only [AbcStatement.ht, Height.logHeight₁_neg] using h1

theorem logBound_39 {g : (𝓞 K)[X][X]} (hg : g.Monic) {n : ℕ} {Λ : ℝ} (hs : PlaneModel.SizedImpl g n Λ) {t y : K}
    (h : valueImpl (RingHom.id K) t y g = 0) :
    AbcStatement.ht y ≤ (n + 1) * ((n + 1) * (Λ + 2 + n * AbcStatement.ht t)) + 1 := by
  have h0 : 0 ≤ Λ := le_trans (Real.log_nonneg (le_max_left 1 _)) ((hs.2 0).2 0)
  have ht := abcStatementNonneg_3 t
  rw [valueImpl, ← eval_map] at h
  refine (abcStatementLeSupport (hg.map _).ne_zero h).trans (add_le_add ?_ (by
    linarith [Real.log_le_sub_one_of_pos (two_pos (α := ℝ))]))
  refine (Finset.sum_le_card_nsmul _ _ ((n + 1) * (Λ + 2 + n * AbcStatement.ht t)) fun i _ => ?_).trans ?_
  · rw [coeff_map, coe_eval₂RingHom, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (hs.2 i).1)]
    refine (sumLeCard_2 _ _).trans ((add_le_add le_rfl
      (Finset.sum_le_card_nsmul _ _ (Λ + 1 + n * AbcStatement.ht t) fun j hj => ?_)).trans (le_of_eq ?_))
    · refine (mulLeAdd_2 _ _).trans (add_le_add (logBound_220 ((hs.2 i).2 j)) ?_)
      rw [AbcStatement.ht, Height.logHeight₁_pow, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) ht
    · rw [Finset.card_range, nsmul_eq_mul]
      push_cast
      ring
  · rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (card_supp_le_succ_natDegree _).trans (Nat.succ_le_succ (natDegree_map_le.trans hs.1))

theorem abcStatementBound_2 {a₀ : 𝓞 K} (ha : a₀ ≠ 0) {Λ : ℝ} (hΛ : Real.log (max 1 (house (a₀ : K))) ≤ Λ) (κ : ℕ)
    (P : Fin 2 → K) (j : Fin 2) :
    AbcStatement.ht (P j) ≤ AbcStatement.ht (a₀ * P 1) + Λ + 3 + AbcStatement.ht (P 0 - κ * P 1) + κ := by
  have ha' : (a₀ : K) ≠ 0 := by exact_mod_cast ha
  have h1 := mulLeAdd_2 (a₀ : K)⁻¹ (a₀ * P 1)
  rw [inv_mul_cancel_left₀ ha', show AbcStatement.ht (a₀ : K)⁻¹ = AbcStatement.ht (a₀ : K) by
    rw [AbcStatement.ht, Height.logHeight₁_inv]; rfl] at h1
  have h2 := logBound_220 hΛ
  have h3 := sumLeCard_2 Finset.univ ![P 0 - κ * P 1, κ * P 1]
  have h4 := mulLeAdd_2 (κ : K) (P 1)
  have h5 := sumLeCard_2 (Finset.range κ) fun _ => (1 : K)
  have h6Impl := abcStatementNonneg_3 (P 0 - κ * P 1)
  have h7 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have h8Impl : AbcStatement.ht (1 : K) = 0 := by simp [AbcStatement.ht]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_add_cancel, Finset.card_univ,
    Fintype.card_fin, Nat.cast_succ, Nat.cast_zero] at h3
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, h8Impl, mul_zero, add_zero] at h5
  fin_cases j
  · show AbcStatement.ht (P 0) ≤ _
    linarith
  · show AbcStatement.ht (P 1) ≤ _
    linarith

theorem valuationLeOne_14 (i : K →+* AlgebraicNumbers) {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω] (v : Place Ω) {t y : Ω}
    {g : (𝓞 K)[X][X]} (hg : g.Monic) (h : valueImpl ((algebraMap AlgebraicNumbers Ω).comp i) t y g = 0) (ht : v.1 t ≤ 1) : v.1 y ≤ 1 := by
  have hc : ∀ a : AlgebraicNumbers, v.1 (algebraMap AlgebraicNumbers Ω a) ≤ 1 := fun a => by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · exact (v.2.2 a ha).le
  let φ : (𝓞 K)[X] →+* v.1.integer := eval₂RingHom
    ((((algebraMap AlgebraicNumbers Ω).comp i).comp (algebraMap (𝓞 K) K)).codRestrict v.1.integer fun a => hc _) ⟨t, ht⟩
  refine (Valuation.integer.integers v.1).mem_of_integral ⟨g.map φ, hg.map φ, ?_⟩
  rw [eval₂_map, ← h, valueImpl]
  congr 1
  exact Polynomial.ringHom_ext (fun a => by simp [φ]; rfl) (by simp [φ]; rfl)

end HyperbolicUniformPointsCondition

theorem hLePow {X n T H Λ κ h : ℝ} (hX : 30 ≤ X) (hn0Impl : 0 ≤ n) (hn : n + 1 ≤ X ^ 3) (hκ : κ ≤ X) (hT : 0 ≤ T)
    (hH : 0 ≤ H) (hValueNonneg_23 : 0 ≤ Λ) (hΛ : Λ ≤ X ^ 20 * (H + 1))
    (hh : h ≤ (n + 1) * ((n + 1) * (Λ + 2 + n * T)) + 1 + Λ + 3 + T + κ) : h ≤ X ^ 200 * (1 + H + T) := by
  have h1 : 1 ≤ X := by linarith
  have a1 : X ≤ X ^ 20 := le_self_pow₀ h1 (by norm_num)
  have a2 : X ^ 3 ≤ X ^ 20 := pow_le_pow_right₀ h1 (by norm_num)
  have a3 : X ^ 27 ≤ X ^ 200 := pow_le_pow_right₀ h1 (by norm_num)
  have a4Impl : 1 ≤ X ^ 3 * X ^ 3 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) (one_le_pow₀ h1)
  have e : X ^ 27 * (1 + H + T) = X * (X ^ 3 * X ^ 3 * (X ^ 20 * (1 + H + T))) := by ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_right a3 (by linarith))
  rw [e]
  generalize X ^ 20 = c at *
  generalize X ^ 3 = b at *
  have u1 : c ≤ c * (1 + H + T) := le_mul_of_one_le_right (by linarith) (by linarith)
  have primrecGtUnpair : Λ ≤ c * (1 + H + T) := hΛ.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have wittVector : (n + 1) * T ≤ c * (1 + H + T) := mul_le_mul (by linarith) (by linarith) hT (by linarith)
  have u0 : 0 ≤ n * T := mul_nonneg hn0Impl hT
  generalize c * (1 + H + T) = U at *
  have u4 : (n + 1) * ((n + 1) * (Λ + 2 + n * T)) ≤ b * (b * (3 * U)) :=
    mul_le_mul hn (mul_le_mul hn (by linarith) (by positivity) (by linarith)) (by positivity) (by linarith)
  have hNLeT_2 : U ≤ b * b * U := le_mul_of_one_le_left (by linarith) a4Impl
  have hSupportEqSumLeCardNsmul : 30 * (b * b * U) ≤ X * (b * b * U) := mul_le_mul_of_nonneg_right hX (by linarith)
  nlinarith

theorem addLePow_54 {X δ H Λ g l : ℝ} (hδ : 2 ≤ δ) (hX : 15 * δ ≤ X) (hH : 0 ≤ H) (hValueNonneg_23 : 0 ≤ Λ)
    (hΛ : Λ ≤ X ^ 20 * (H + 1)) (hg : g ≤ (14 * δ ^ 8 + δ + 2) ^ 14 * ((δ + 2) ^ 12 * (Λ + 1) + Λ + 1))
    (hl : l ≤ 2 * δ ^ 4) : g + l ≤ X ^ 200 * (1 + H) := by
  have h1 : 1 ≤ X := by linarith
  have b1Impl : δ ≤ δ ^ 8 := le_self_pow₀ (by linarith) (by norm_num)
  have b2Impl : δ ^ 4 ≤ δ ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have b3Impl : (15 * δ) ^ 8 ≤ X ^ 8 := pow_le_pow_left₀ (by linarith) hX 8
  rw [mul_pow] at b3Impl
  have b4Impl : (14 * δ ^ 8 + δ + 2) ^ 14 ≤ (X ^ 8) ^ 14 := pow_le_pow_left₀ (by positivity) (by linarith) 14
  have pointSubmoduleLePow : (δ + 2) ^ 12 ≤ X ^ 12 := pow_le_pow_left₀ (by linarith) (by linarith) 12
  have phiInProof : X ^ 8 ≤ X ^ 20 := pow_le_pow_right₀ h1 (by norm_num)
  have phiInProof_2 : X ^ 145 ≤ X ^ 200 := pow_le_pow_right₀ h1 (by norm_num)
  have aclInProof : 1 ≤ X ^ 12 := one_le_pow₀ h1
  have reindexFromBlocks : 1 ≤ (X ^ 8) ^ 14 := one_le_pow₀ (one_le_pow₀ h1)
  have e : X ^ 145 * (1 + H) = X * ((X ^ 8) ^ 14 * (X ^ 12 * (X ^ 20 * (H + 1)))) := by ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_right phiInProof_2 (by linarith))
  rw [e]
  have u1 : X ^ 20 ≤ X ^ 20 * (H + 1) := le_mul_of_one_le_right (by positivity) (by linarith)
  generalize X ^ 20 * (H + 1) = V at *
  have primrecGtUnpair : V ≤ X ^ 12 * V := le_mul_of_one_le_left (by linarith) aclInProof
  have wittVector : (δ + 2) ^ 12 * (Λ + 1) ≤ X ^ 12 * (2 * V) := mul_le_mul pointSubmoduleLePow (by linarith) (by linarith) (by linarith)
  have u4 := hg.trans (mul_le_mul b4Impl (show _ ≤ 4 * (X ^ 12 * V) by linarith) (by positivity) (by linarith))
  have hNLeT_2 : X ^ 12 * V ≤ (X ^ 8) ^ 14 * (X ^ 12 * V) := le_mul_of_one_le_left (by linarith) reindexFromBlocks
  have hSupportEqSumLeCardNsmul := mul_le_mul_of_nonneg_right (show 30 ≤ X by linarith) (show 0 ≤ (X ^ 8) ^ 14 * (X ^ 12 * V) by linarith)
  rw [mul_left_comm] at u4
  generalize (X ^ 8) ^ 14 * (X ^ 12 * V) = Z at *
  generalize X ^ 12 * V = Y at *
  linarith

end Arithmetic.IntegralPoints.SiegelCondition_2

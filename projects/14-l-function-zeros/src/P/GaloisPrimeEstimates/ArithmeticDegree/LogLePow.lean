module
public import Mathlib
public import P.GaloisPrimeEstimates.ArithmeticDegree.MonotoneLePow

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.NegLeNegIffLeInvMulIffTheory

theorem powBoundInProof_477 {T : ℝ} (coefficientNormInProof : 1 ≤ T) {hDepthLe_9 matrixIdentityToLieHom realInProof_150 : ℕ} (hd : 1 ≤ matrixIdentityToLieHom) (h : hDepthLe_9 * (3 * matrixIdentityToLieHom) ≤ realInProof_150) :
    T ^ (-((realInProof_150 : ℝ) / (3 * (matrixIdentityToLieHom : ℝ)))) ≤ (T ^ hDepthLe_9)⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_neg (by linarith)]
  apply Real.rpow_le_rpow_of_exponent_le coefficientNormInProof
  have hFinrankIdentity_9 : (1 : ℝ) ≤ matrixIdentityToLieHom := by exact_mod_cast hd
  rw [neg_le_neg_iff, le_div_iff₀ (by linarith)]
  have h' : ((hDepthLe_9 * (3 * matrixIdentityToLieHom) : ℕ) : ℝ) ≤ (realInProof_150 : ℝ) := by exact_mod_cast h
  push_cast at h'
  linarith

theorem addLeRes {T C Y Λ : ℝ} {a z A : ℕ} (coefficientNormInProof : 1 ≤ T) (hC0Impl : 0 < C) (evalEvalInProof_14 : C ≤ T)
    (hA : a + z + 1 ≤ A) (hY : T ^ A ≤ Y) (hΛ : (T ^ z)⁻¹ * Y / C ≤ Λ) : T ^ a ≤ Λ := by
  have hT0Impl : 0 < T := by linarith
  have hb : 0 < T ^ z := pow_pos hT0Impl z
  have h1 : T ^ a * T ^ z * T ≤ Y := by
    rw [← pow_add, ← pow_succ]; exact (pow_le_pow_right₀ coefficientNormInProof hA).trans hY
  have h2 : T ^ a * T ≤ (T ^ z)⁻¹ * Y := by
    rw [le_inv_mul_iff₀ hb]
    calc T ^ z * (T ^ a * T) = T ^ a * T ^ z * T := by ring
      _ ≤ Y := h1
  have h3 : T ^ a * C ≤ T ^ a * T := mul_le_mul_of_nonneg_left evalEvalInProof_14 (pow_pos hT0Impl a).le
  have h4 : T ^ a ≤ (T ^ z)⁻¹ * Y / C := by rw [le_div_iff₀ hC0Impl]; linarith
  exact h4.trans hΛ

theorem expLeN {T Y N : ℝ} {W m : ℕ} (coefficientNormInProof : 1 ≤ T) (hY : 1 ≤ Y)
    (hN : (2 * Y * T ^ W) ^ (2 * m + 2) ≤ N) :
    (∀ V : ℝ, 0 ≤ V → V ≤ (T ^ W) ^ (2 * m + 2) → (2 * Y) ^ (2 * m) * V ≤ N) ∧
    (∀ V : ℝ, 0 ≤ V → V ≤ T ^ W → (2 * Y) ^ (2 * m) * V ≤ N) ∧
    (∀ V : ℝ, 0 ≤ V → V ≤ T ^ W → 2 * Y * V ≤ N) ∧ ∀ x : ℝ, x ≤ m → Real.exp x ≤ N := by
  have hPowEqOneLePow_19 : 1 ≤ T ^ W := one_le_pow₀ coefficientNormInProof
  have hMulIdentity_82 : (1 : ℝ) ≤ 2 * Y := by linarith
  have hsplit : (2 * Y * T ^ W) ^ (2 * m + 2) = (2 * Y) ^ (2 * m + 2) * (T ^ W) ^ (2 * m + 2) :=
    mul_pow _ _ _
  have hbig : ∀ V : ℝ, 0 ≤ V → V ≤ (T ^ W) ^ (2 * m + 2) → (2 * Y) ^ (2 * m) * V ≤ N :=
    fun V hV0 hV => le_trans (by
      rw [hsplit]; exact mul_le_mul (pow_le_pow_right₀ hMulIdentity_82 (by omega)) hV hV0 (by positivity)) hN
  refine ⟨hbig, fun V hV0 hV => hbig V hV0 (hV.trans (le_self_pow₀ hPowEqOneLePow_19 (by omega))),
    fun V hV0 hV => ?_, fun x hx => ?_⟩
  · refine le_trans ?_ hN
    rw [hsplit]
    exact mul_le_mul (le_self_pow₀ hMulIdentity_82 (by omega)) (hV.trans (le_self_pow₀ hPowEqOneLePow_19 (by omega))) hV0
      (by positivity)
  · have h2 : (2 : ℝ) ≤ 2 * Y * T ^ W := by nlinarith
    refine le_trans ?_ hN
    calc Real.exp x ≤ Real.exp m := Real.exp_le_exp.2 hx
      _ = Real.exp 1 ^ m := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ (4 : ℝ) ^ m := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) m
      _ = (2 : ℝ) ^ (2 * m) := by rw [pow_mul]; norm_num
      _ ≤ (2 : ℝ) ^ (2 * m + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) h2 _

theorem logBound_586 {m0 v q T r ℓ : ℝ} {k a : ℕ} (hm0 : 1 ≤ m0) (hv0Impl : 0 < v) (hvImpl : v ≤ 2 * T ^ a)
    (hk : (2 : ℝ) ^ k ≤ 4 * (T ^ a * q ^ r)) (hq : 0 < q) (hT0Impl : 0 < T)
    (h8Impl : Real.log (8 * m0) ≤ ℓ) (hT : Real.log T ≤ ℓ) :
    Real.log (m0 * 2 ^ k * v) ≤ r * Real.log q + (2 * a + 3) * ℓ := by
  have hrp : 0 < q ^ r := Real.rpow_pos_of_pos hq r
  have hpos : 0 < m0 * 2 ^ k * v := mul_pos (mul_pos (by linarith) (by positivity)) hv0Impl
  have hPowEqOnePow : (8 * m0 : ℝ) ≠ 0 := (mul_pos (by norm_num) (by linarith)).ne'
  have hle : m0 * 2 ^ k * v ≤ 8 * m0 * T ^ (2 * a) * q ^ r := by
    calc m0 * 2 ^ k * v ≤ m0 * (4 * (T ^ a * q ^ r)) * (2 * T ^ a) := by
          have hAlgebraMapDistinct_4 : 0 ≤ m0 := by linarith
          gcongr
      _ = _ := by ring
  have hR : Real.log (8 * m0 * T ^ (2 * a) * q ^ r) =
      Real.log (8 * m0) + (2 * a) * Real.log T + r * Real.log q := by
    rw [Real.log_mul (mul_ne_zero hPowEqOnePow (pow_pos hT0Impl _).ne') hrp.ne', Real.log_mul hPowEqOnePow (pow_pos hT0Impl _).ne',
      Real.log_pow, Real.log_rpow hq]
    push_cast; ring
  have differentiableOnEqExp := (Real.log_le_log hpos hle).trans_eq hR
  have hValueNonneg_25 : 0 ≤ ℓ := (Real.log_nonneg (by linarith)).trans h8Impl
  have hcTImpl : (2 * a : ℝ) * Real.log T ≤ (2 * a) * ℓ := mul_le_mul_of_nonneg_left hT (by positivity)
  linarith

theorem logLePow_4 {N A Z X ℓ m : ℝ} {a : ℕ} (hN : 0 < N) (hA : 0 < A) (hZImpl : 0 < Z) (hX : 1 ≤ X)
    (hNX : N ≤ 4 * Z * X) (logInProof_178 : Real.log (4 * Z) ≤ ℓ) (hLogLeAdd_6 : Real.log X ≤ (2 * m + 2) * ℓ)
    (hLogLeAdd_5 : Real.log A ≤ (2 * m + 1) * ℓ + (2 * a + 3) * ℓ) (hℓ : (2 * a + 11 : ℝ) ≤ ℓ) (hm : 1 ≤ m) :
    Real.log (N * A) ≤ m * ℓ ^ 2 := by
  rw [Real.log_mul hN.ne' hA.ne']
  have h1 : Real.log N ≤ Real.log (4 * Z) + Real.log X := by
    rw [← Real.log_mul (mul_pos (by norm_num) hZImpl).ne' (by linarith : (0 : ℝ) < X).ne']
    exact Real.log_le_log hN hNX
  have h5 : 4 * m + 2 * a + 7 ≤ m * ℓ := by
    have := mul_le_mul_of_nonneg_left hℓ (by linarith : (0 : ℝ) ≤ m)
    have ha : (0 : ℝ) ≤ a := by positivity
    nlinarith
  have h6Impl := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ ℓ)
  nlinarith

theorem powBoundInProof_463 {m q : ℝ} {B : ℕ} (hm : 4 ≤ m) (hq1Impl : 1 ≤ q) (hq : q ≤ m ^ (2 * B)) :
    m ^ 4 ≤ (q * m ^ 2) ^ 2 ∧ 4 * (q * m ^ 2) ^ 2 ≤ m ^ (4 * B + 5) := by
  have hm0 : 0 ≤ m := by linarith
  have hqm : 0 ≤ q * m ^ 2 := mul_nonneg (by linarith) (by positivity)
  constructor
  · have h1 : m ^ 2 ≤ q * m ^ 2 := le_mul_of_one_le_left (by positivity) hq1Impl
    calc m ^ 4 = (m ^ 2) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h1 2
  · have h1 : q * m ^ 2 ≤ m ^ (2 * B + 2) := by
      rw [pow_add]; exact mul_le_mul_of_nonneg_right hq (by positivity)
    have h2 := pow_le_pow_left₀ hqm h1 2
    have h3 : (m ^ (2 * B + 2)) ^ 2 * m = m ^ (4 * B + 5) := by ring
    have h4 := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ (m ^ (2 * B + 2)) ^ 2)
    nlinarith

theorem eBound_6 {m T q E K : ℝ} {B c c' : ℕ} (hm : 200 ≤ m) (hq0Impl : 0 < q) (hq : q ≤ m ^ (2 * B))
    (coefficientNormInProof : m ^ (c + 2 * B + 3) ≤ T) (hT2Impl : m ^ (c' + 2 * B + 2) ≤ T)
    (hE : E ≤ 8 * m ^ (c + 2) * q) (hK : K ≤ 100 * m ^ (c' + 1) * Real.log q) : E ≤ T ∧ K ≤ T := by
  have hm0 : 0 < m := by linarith
  constructor
  · have h1 : 8 * m ^ (c + 2) * q ≤ 8 * m ^ (c + 2) * m ^ (2 * B) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    have h2 := mul_le_mul_of_nonneg_right (by linarith : (8 : ℝ) ≤ m) (pow_pos hm0 (c + 2 + 2 * B)).le
    have h3 : 8 * m ^ (c + 2) * m ^ (2 * B) = 8 * m ^ (c + 2 + 2 * B) := by ring
    have h4 : m * m ^ (c + 2 + 2 * B) = m ^ (c + 2 * B + 3) := by ring
    linarith
  · have hl : Real.log q ≤ q := by linarith [Real.log_le_sub_one_of_pos hq0Impl]
    have h1 : 100 * m ^ (c' + 1) * Real.log q ≤ 100 * m ^ (c' + 1) * m ^ (2 * B) :=
      mul_le_mul_of_nonneg_left (hl.trans hq) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right (by linarith : (100 : ℝ) ≤ m) (pow_pos hm0 (c' + 1 + 2 * B)).le
    have h3 : 100 * m ^ (c' + 1) * m ^ (2 * B) = 100 * m ^ (c' + 1 + 2 * B) := by ring
    have h4 : m * m ^ (c' + 1 + 2 * B) = m ^ (c' + 2 * B + 2) := by ring
    linarith

theorem mulLePow_41 {m : ℝ} (hm : 4 ≤ m) : 4 * m * m ≤ m ^ 4 := by
  have h1 : (4 : ℝ) ≤ m * m := by nlinarith
  nlinarith

theorem powBoundInProof_481 {m ℓ : ℝ} (hValueNonneg_25 : 0 ≤ ℓ) (hℓ : ℓ ≤ m) : m * ℓ ^ 2 ≤ m ^ 3 := by
  have := pow_le_pow_left₀ hValueNonneg_25 hℓ 2
  nlinarith

theorem xLePow_16 {m ℓ x Z : ℝ} (hm : 4 ≤ m) (hℓ : ℓ ≤ m) (hx : x ≤ (2 * m + 2) * ℓ)
    (hZImpl : m ^ 4 ≤ Z) : x ≤ Z := by
  have h1 := mul_le_mul_of_nonneg_left hℓ (by linarith : (0 : ℝ) ≤ 2 * m + 2)
  have h2 : (2 * m + 2) * m ≤ 4 * m * m := by nlinarith
  linarith [mulLePow_41 hm]

theorem cardBound_9 {m β E T : ℝ} {B c : ℕ} (hm : 4 ≤ m) (hβ : 0 ≤ β) (hE0 : 0 ≤ E)
    (hE : E ≤ 2 * m ^ (2 * B)) (hT : m ^ (2 * B + c + 3) ≤ T) :
    2 * (m ^ 2 * (β * E * m ^ c)) ≤ β * T := by
  have hm0 : 0 ≤ m := by linarith
  have h1 : m ^ 2 * (E * m ^ c) ≤ m ^ 2 * (2 * m ^ (2 * B) * m ^ c) := by gcongr
  have h2 : 2 * (m ^ 2 * (2 * m ^ (2 * B) * m ^ c)) = 4 * m ^ (2 * B + c + 2) := by ring
  have h3 := mul_le_mul_of_nonneg_right hm (pow_nonneg hm0 (2 * B + c + 2))
  have h4 : m * m ^ (2 * B + c + 2) = m ^ (2 * B + c + 3) := by ring
  have h5 : 2 * (m ^ 2 * (E * m ^ c)) ≤ T := by linarith
  calc 2 * (m ^ 2 * (β * E * m ^ c)) = β * (2 * (m ^ 2 * (E * m ^ c))) := by ring
    _ ≤ β * T := mul_le_mul_of_nonneg_left h5 hβ

theorem adjoinMembershipIdentity_2 {T q ℓ d : ℝ} {a N₀ m₀ : ℕ} (hd : 1 ≤ d) (coefficientNormInProof : 1 ≤ T) (hq1Impl : 1 ≤ q) (hm₀ : 1 ≤ m₀)
    (hN₀ : 0 < N₀) (h8Impl : Real.log (8 * (m₀ : ℝ)) ≤ ℓ) (hT : Real.log T ≤ ℓ) :
    ∃ (e : ℕ → ℕ) (v₁ : ℕ) (adjoinMembership : ℕ → ℕ), v₁ = ⌈T ^ a⌉₊ ∧ (∀ n : ℕ, adjoinMembership n = m₀ * N₀ * 2 ^ e n * v₁) ∧
      (∀ n : ℕ, 0 < adjoinMembership n) ∧ (∀ n : ℕ, T ^ a * q ^ (((n : ℝ) + 1) / d) ≤ 2 ^ e n) ∧ Monotone e ∧
      (∀ n : ℕ, Real.log ((m₀ : ℝ) * 2 ^ e n * v₁) ≤ ((n : ℝ) + 1) * Real.log q / d + (2 * a + 3) * ℓ) ∧
      (∀ n : ℕ, (N₀ : ℝ) ≤ adjoinMembership n) ∧ ∀ n : ℕ, (adjoinMembership n : ℝ) = N₀ * ((m₀ : ℝ) * 2 ^ e n * v₁) := by
  have hT0Impl : 0 < T := by linarith
  have hq0Impl : 0 < q := by linarith
  obtain ⟨e, hAdjoinMembership_5, he⟩ := ClogOfRightLeOneClogMonoRightTheory.monotoneLePow (fun n => T ^ a * q ^ (((n : ℝ) + 1) / d))
    (fun n => one_le_mul_of_one_le_of_one_le (one_le_pow₀ coefficientNormInProof) (Real.one_le_rpow hq1Impl (by positivity)))
    (fun i j h => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1Impl (by gcongr))
      (pow_pos hT0Impl a).le)
  have hv1 : 1 ≤ ⌈T ^ a⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (pow_pos hT0Impl a)).ne'
  have hPowEqBy_239 : (⌈T ^ a⌉₊ : ℝ) ≤ 2 * T ^ a := by
    have := Nat.ceil_lt_add_one (pow_pos hT0Impl a).le; linarith [one_le_pow₀ (n := a) coefficientNormInProof]
  have hAlgebraMapIdentity_71 : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
  have hN : ∀ n, N₀ ≤ m₀ * N₀ * 2 ^ e n * ⌈T ^ a⌉₊ := fun n =>
    calc N₀ = 1 * N₀ * 1 * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm₀ le_rfl) Nat.one_le_two_pow) hv1
  refine ⟨e, _, fun n => m₀ * N₀ * 2 ^ e n * ⌈T ^ a⌉₊, rfl, fun n => rfl,
    fun n => lt_of_lt_of_le hN₀ (hN n), fun n => (he n).1, hAdjoinMembership_5, fun n => ?_,
    fun n => by exact_mod_cast hN n, fun n => by push_cast; ring⟩
  have h := logBound_586 hAlgebraMapIdentity_71 (by exact_mod_cast hv1) hPowEqBy_239 (he n).2 hq0Impl hT0Impl h8Impl hT
  rw [div_mul_eq_mul_div] at h
  exact h

theorem powPos_7 {T Y hDepthLe_13 : ℝ} {W BtImpl : ℕ} (hT : 2 ≤ T) (hHahnSeriesIdentity : 1 ≤ Y) (hY : Y ≤ T ^ hDepthLe_13)
    (hBt : hDepthLe_13 ≤ BtImpl) : 0 < 2 * Y * T ^ W ∧ 2 * Y * T ^ W ≤ T ^ (BtImpl + 1 + W) ∧ 2 * Y ≤ 2 * Y * T ^ W := by
  have coefficientNormInProof : 1 ≤ T := by linarith
  have hTSubsetIcc : 1 ≤ T ^ W := one_le_pow₀ coefficientNormInProof
  have hSubmoduleDepMembership : Y ≤ T ^ BtImpl := by
    have h := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof hBt
    rw [Real.rpow_natCast] at h
    exact hY.trans h
  refine ⟨mul_pos (by linarith) (by positivity), ?_, le_mul_of_one_le_right (by linarith) hTSubsetIcc⟩
  calc 2 * Y * T ^ W ≤ T * T ^ BtImpl * T ^ W := by gcongr
    _ = T ^ (BtImpl + 1 + W) := by ring

theorem mulLeT {m x T : ℝ} (hm : 2 ≤ m) (hx : x ≤ m) (hT : m ^ 3 ≤ T) : 2 * m * x ≤ T := by
  have h1 := mul_le_mul_of_nonneg_left hx (by linarith : (0 : ℝ) ≤ 2 * m)
  have h2 := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ m * m)
  have h3 : m * m * m = m ^ 3 := by ring
  linarith

theorem logLePow_42 {N A Z X ℓ m d lq M : ℝ} {a : ℕ} (hN : 0 < N) (hA : 0 < A) (hZImpl : 0 < Z) (hX : 1 ≤ X)
    (hd : 1 ≤ d) (hNX : N ≤ 4 * Z * X) (hZM : 4 * Z ≤ M) (hM : Real.log M ≤ ℓ)
    (hLogLeAdd_6 : Real.log X ≤ (2 * m + 2) * ℓ) (hLqNonneg : 0 ≤ lq) (hlq : lq ≤ ℓ) (hm : 1 ≤ m)
    (hLogLeAdd_5 : Real.log A ≤ (2 * m + 1) * lq / d + (2 * a + 3) * ℓ) (hℓ : (2 * a + 11 : ℝ) ≤ ℓ) :
    Real.log (N * A) ≤ m * ℓ ^ 2 := by
  have h2 : Real.log (4 * Z) ≤ ℓ := (Real.log_le_log (by linarith) hZM).trans hM
  have h4 : (2 * m + 1) * lq / d ≤ (2 * m + 1) * ℓ :=
    (div_le_self (mul_nonneg (by linarith) hLqNonneg) hd).trans (mul_le_mul_of_nonneg_left hlq (by linarith))
  exact logLePow_4 hN hA hZImpl hX hNX h2 hLogLeAdd_6 (by linarith) hℓ hm

end ZeroFreeHalfPlane.Field.QuantitativeImpl.NegLeNegIffLeInvMulIffTheory

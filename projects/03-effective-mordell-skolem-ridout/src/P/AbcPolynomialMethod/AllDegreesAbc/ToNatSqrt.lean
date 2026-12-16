import P.AbcPolynomialMethod.AllDegreesAbc.CardMvPolynomialCondition

open scoped BigOperators
noncomputable section
namespace Arithmetic.E.ConstantHAbcStatementCondition
open ArithmeticProofFramework MvPolynomial

theorem logLeSqrt_5 {x : ℝ} (hx : 0 ≤ x) : Real.log x ≤ 2 * Real.sqrt x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]; simp
  · have h1 := Real.log_sqrt hx
    have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 h)
    linarith

theorem logBound_85 {k Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k)
    (hJImpl : (((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) : ℝ) ≤ J) (hq : 1 < q)
    (realInProof_60 : (q : ℝ) ≤ 2 * (mvPolynomialSupport_2 k * J) ^ 10) :
    0 < Real.log q ∧ Real.log q ≤ mvPolynomialSupport_3 k * J ∧ Q' * Real.log q ≤ J ∧ (Q' : ℝ) * k ^ 2 ≤ J ∧ 0 < J := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 10 ^ 4 * (k : ℝ) ^ 8 * (Q' + 1) := ⟨_, rfl⟩
  have hJ' : m ^ 2 ≤ J := by rw [hm]; push_cast at hJImpl; norm_num at hJImpl ⊢; linarith
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hKBound_2 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk1Impl
  have hPowEqPowLePowRight_85 : (k : ℝ) ^ 6 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hk1Impl (by norm_num)
  have hPowEqPowLePowRight_88 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hk1Impl (by norm_num)
  have hPowEqPowLePowRight_181 : (k : ℝ) ≤ (k : ℝ) ^ 8 := by simpa using pow_le_pow_right₀ hk1Impl (show 1 ≤ 8 by norm_num)
  have hAevalGtElim : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  have hm1 : 10 ^ 4 * (k : ℝ) ^ 8 ≤ m := by rw [hm]; nlinarith
  have hMLeIntermediateField : 10 ^ 4 * ((Q' : ℝ) + 1) ≤ m := by rw [hm]; nlinarith
  have hmkImpl : (Q' : ℝ) * k ^ 2 ≤ m := by rw [hm]; nlinarith [mul_le_mul_of_nonneg_left hPowEqPowLePowRight_88 hAevalGtElim]
  have hm0 : 1 ≤ m := by linarith
  have hJLeIsLocalRing : m ≤ J := by nlinarith
  have hS : m ≤ Real.sqrt J := by
    have h := Real.sqrt_le_sqrt hJ'
    rwa [Real.sqrt_sq (by linarith)] at h
  have extInProof_4 : Real.sqrt J * Real.sqrt J = J := Real.mul_self_sqrt (by linarith)
  have hS1 : 1 ≤ Real.sqrt J := by linarith
  have hscImpl : (mvPolynomialSupport_2 k : ℝ) = 4 * k := by unfold mvPolynomialSupport_2; push_cast; ring
  have hPolynomialGtAlgebraMap : 0 < (mvPolynomialSupport_2 k : ℝ) * J := by rw [hscImpl]; exact mul_pos (by linarith) (by linarith)
  have hW : (mvPolynomialSupport_2 k : ℝ) * J ≤ J * J := by
    rw [hscImpl]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hq0Impl : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hL : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have h1 : Real.log q ≤ Real.log 2 + 10 * Real.log ((mvPolynomialSupport_2 k : ℝ) * J) := by
    calc Real.log q ≤ Real.log (2 * ((mvPolynomialSupport_2 k : ℝ) * J) ^ 10) := Real.log_le_log hq0Impl realInProof_60
      _ = Real.log 2 + 10 * Real.log ((mvPolynomialSupport_2 k : ℝ) * J) := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero _ hPolynomialGtAlgebraMap.ne'), Real.log_pow]; push_cast; ring
  have h2 : Real.log ((mvPolynomialSupport_2 k : ℝ) * J) ≤ 2 * Real.log J := by
    calc Real.log ((mvPolynomialSupport_2 k : ℝ) * J) ≤ Real.log (J * J) := Real.log_le_log hPolynomialGtAlgebraMap hW
      _ = 2 * Real.log J := by rw [Real.log_mul (by linarith) (by linarith)]; ring
  have h3 : Real.log J ≤ 2 * Real.sqrt J := logLeSqrt_5 (by linarith)
  have h4 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h5 : Real.log q ≤ 41 * Real.sqrt J := by linarith
  have h6Impl : m * Real.log q ≤ 41 * J := by
    calc m * Real.log q ≤ Real.sqrt J * (41 * Real.sqrt J) := mul_le_mul hS h5 hL.le (by linarith)
      _ = 41 * (Real.sqrt J * Real.sqrt J) := by ring
      _ = 41 * J := by rw [extInProof_4]
  refine ⟨hL, ?_, ?_, by linarith, by linarith⟩
  · have h7 : 1640 * (k : ℝ) ^ 6 ≤ m := by nlinarith
    have h8Impl := mul_le_mul_of_nonneg_right h7 hL.le
    unfold mvPolynomialSupport_3
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    nlinarith
  · have h8Impl := mul_le_mul_of_nonneg_right (show 41 * (Q' : ℝ) ≤ m by linarith) hL.le
    nlinarith

theorem logBound_595 {n k q : ℕ} {J : ℝ} (hL : 0 < Real.log q) (hJImpl : 0 ≤ J)
    (hr : (0 : ℝ) < mvPolynomialSupport n k) :
    J / mvPolynomialSupport n k ≤ logMvPolynomial n k q J * Real.log q ∧ (logMvPolynomial n k q J : ℝ) * Real.log q ≤ J / mvPolynomialSupport n k + Real.log q := by
  have h0 : 0 ≤ J / ((mvPolynomialSupport n k : ℝ) * Real.log q) := div_nonneg hJImpl (mul_pos hr hL).le
  have h1 := Nat.le_ceil (J / ((mvPolynomialSupport n k : ℝ) * Real.log q))
  have h2 := Nat.ceil_lt_add_one h0
  have he : J / ((mvPolynomialSupport n k : ℝ) * Real.log q) * Real.log q = J / mvPolynomialSupport n k := by
    field_simp
  unfold logMvPolynomial
  constructor
  · calc J / mvPolynomialSupport n k = J / ((mvPolynomialSupport n k : ℝ) * Real.log q) * Real.log q := he.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hL.le
  · calc (⌈J / ((mvPolynomialSupport n k : ℝ) * Real.log q)⌉₊ : ℝ) * Real.log q
        ≤ (J / ((mvPolynomialSupport n k : ℝ) * Real.log q) + 1) * Real.log q := mul_le_mul_of_nonneg_right h2.le hL.le
      _ = J / mvPolynomialSupport n k + Real.log q := by rw [add_mul, he, one_mul]

theorem mulIdentity_1376 {k : ℕ} (hk : 1 ≤ k) (x J : ℝ) : x / mvPolynomialSupport_2 k * (mvPolynomialSupport_2 k * J) = x * J := by
  have : (0 : ℝ) < mvPolynomialSupport_2 k := by unfold mvPolynomialSupport_2; exact_mod_cast (show 0 < 4 * k by omega)
  field_simp

theorem mulIdentity_1163 {k : ℕ} (hk : 1 ≤ k) (J : ℝ) : 1 / (4 * (mvPolynomialSupport_2 k : ℝ)) * (mvPolynomialSupport_2 k * J) = J / 4 := by
  have : (0 : ℝ) < mvPolynomialSupport_2 k := by unfold mvPolynomialSupport_2; exact_mod_cast (show 0 < 4 * k by omega)
  field_simp

theorem jLeMul_3 {k : ℕ} (hk : 1 ≤ k) {J : ℝ} (hJImpl : 0 ≤ J) : J ≤ mvPolynomialSupport_2 k * J :=
  le_mul_of_one_le_left hJImpl (by unfold mvPolynomialSupport_2; exact_mod_cast (show 1 ≤ 4 * k by omega))

theorem arithmeticEqLog_3 {U : ℤ} (h : 0 < U) : intLogHeight U = Real.log U := by
  have h1 : (1 : ℝ) ≤ U := by exact_mod_cast h
  rw [intLogHeight, abs_of_pos (by linarith), max_eq_right h1]

theorem logBound_306 {q i : ℕ} (hq : 0 < q) {U : ℤ} (h : (q : ℤ) ^ i ≤ U) :
    (i : ℝ) * Real.log q ≤ intLogHeight U := by
  have h1 : ((q : ℝ) ^ i) ≤ max 1 |(U : ℝ)| :=
    le_max_of_le_right ((show ((q : ℝ) ^ i) ≤ U by exact_mod_cast h).trans (le_abs_self _))
  rw [intLogHeight, ← Real.log_pow]
  exact Real.log_le_log (pow_pos (by exact_mod_cast hq) _) h1

theorem arithmeticLeLog_4 {q i : ℕ} (hq : 0 < q) {y : ℤ} (h : |y| ≤ (q : ℤ) ^ i) :
    intLogHeight y ≤ i * Real.log q := by
  have hq1Impl : (1 : ℝ) ≤ (q : ℝ) ^ i := one_le_pow₀ (by exact_mod_cast hq)
  have h1 : max 1 |(y : ℝ)| ≤ (q : ℝ) ^ i :=
    max_le hq1Impl (by exact_mod_cast h)
  rw [intLogHeight, ← Real.log_pow]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) h1

theorem maxExp_5 {q m : ℕ} (hq : 0 < q) {x : ℤ} (h : intLogHeight x ≤ m * Real.log q) :
    |(x : ℝ)| ≤ (q : ℝ) ^ m := by
  have hq0Impl : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : max 1 |(x : ℝ)| = Real.exp (intLogHeight x) := by
    rw [intLogHeight, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  have h2 : Real.exp ((m : ℝ) * Real.log q) = (q : ℝ) ^ m := by
    rw [← Real.log_pow, Real.exp_log (pow_pos hq0Impl _)]
  calc |(x : ℝ)| ≤ max 1 |(x : ℝ)| := le_max_right _ _
    _ = Real.exp (intLogHeight x) := h1
    _ ≤ Real.exp ((m : ℝ) * Real.log q) := Real.exp_le_exp.2 h
    _ = (q : ℝ) ^ m := h2

theorem expBound_17 {c : ℤ} {AevalIdentitySubmoduleSystem : ℕ} {J : ℝ} (hQc : 0 < AevalIdentitySubmoduleSystem) (h : (AevalIdentitySubmoduleSystem : ℝ) * intLogHeight c ≤ J) :
    |(c : ℝ)| ≤ Real.exp (J / AevalIdentitySubmoduleSystem) := by
  have h1 : intLogHeight c ≤ J / AevalIdentitySubmoduleSystem := by
    rw [le_div_iff₀ (by exact_mod_cast hQc)]; linarith
  have h2 : max 1 |(c : ℝ)| = Real.exp (intLogHeight c) := by
    rw [intLogHeight, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  calc |(c : ℝ)| ≤ max 1 |(c : ℝ)| := le_max_right _ _
    _ = Real.exp (intLogHeight c) := h2
    _ ≤ Real.exp (J / AevalIdentitySubmoduleSystem) := Real.exp_le_exp.2 h1

theorem supportLeCard_7 {ι : Type} [Fintype ι] (U : MvPolynomial ι ℤ) {k : ℕ}
    (h : U.totalDegree ≤ k) : U.support.card ≤ (k + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ a ∈ U.support, ∀ i, a i ≤ k := by
    intro a ha i
    refine le_trans ?_ ((MvPolynomial.le_totalDegree ha).trans h)
    by_cases hi : a i = 0
    · rw [hi]; exact Nat.zero_le _
    · exact Finset.single_le_sum (f := fun j => a j) (fun j _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.2 hi)
  have h1 : U.support.card ≤ (Finset.univ : Finset (ι → Fin (k + 1))).card := by
    refine Finset.card_le_card_of_injOn (fun a i => ⟨min (a i) k, by omega⟩) ?_ ?_
    · intro a _; exact Finset.mem_univ _
    · intro a ha b hb hab
      ext i
      have h2 := congrArg Fin.val (congrFun hab i)
      have h3 := key a ha i
      have h4 := key b hb i
      simp only at h2
      omega
  simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using h1

theorem evalSupport {ι : Type} (U : MvPolynomial ι ℤ) (z : ι → ℤ) (w : ι → ℕ) {B : ℝ}
    (hB : 1 ≤ B) (hz : ∀ l, |(z l : ℝ)| ≤ B ^ w l) {AevalIdentitySubmoduleSystem : ℕ} {J : ℝ} (hQc : 0 < AevalIdentitySubmoduleSystem)
    (hc : ∀ a, (AevalIdentitySubmoduleSystem : ℝ) * intLogHeight (U.coeff a) ≤ J) :
    |((eval z U : ℤ) : ℝ)| ≤ U.support.card * (Real.exp (J / AevalIdentitySubmoduleSystem) * B ^ supportSup w U) := by
  rw [MvPolynomial.eval_eq]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ ?_).trans (le_of_eq (nsmul_eq_mul _ _)))
  intro d hd
  rw [abs_mul, Finset.abs_prod]
  refine mul_le_mul (expBound_17 hQc (hc d)) ?_ (Finset.prod_nonneg fun i _ => abs_nonneg _)
    (Real.exp_pos _).le
  calc ∏ i ∈ d.support, |(z i : ℝ) ^ d i| ≤ ∏ i ∈ d.support, (B ^ w i) ^ d i :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
          (fun i _ => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hz i) _)
    _ = B ^ Finsupp.weight w d := by
        rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_mul, smul_eq_mul, mul_comm]
    _ ≤ B ^ supportSup w U := pow_le_pow_right₀ hB (Finset.le_sup (f := fun a => Finsupp.weight w a) hd)

theorem logBound_293 {q : ℕ} (hq : 1 < q) {U : ℤ} (hU : 0 < U) :
    (q : ℤ) ^ Nat.log q U.toNat ≤ U ∧ U < (q : ℤ) ^ (Nat.log q U.toNat + 1) := by
  have h3 : ((U.toNat : ℕ) : ℤ) = U := Int.toNat_of_nonneg hU.le
  have h0 : U.toNat ≠ 0 := by omega
  have h1 := (Nat.cast_le (α := ℤ)).2 (Nat.pow_log_le_self q h0)
  have h2 := (Nat.cast_lt (α := ℤ)).2 (Nat.lt_pow_succ_log_self hq U.toNat)
  rw [Nat.cast_pow, h3] at h1 h2
  exact ⟨h1, h2⟩

theorem mulBoundInProof_301 {Q' k : ℕ} (hk : 1 ≤ k) {J a b : ℝ} (hJImpl : 0 ≤ J) (h : a ≤ b) :
    (Q' : ℝ) * (a - b) ≤ mvPolynomialSupport_2 k * J :=
  (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)).trans (hJImpl.trans (jLeMul_3 hk hJImpl))

theorem mulBoundInProof_184 {a b : ℕ} {L T W : ℝ} (h : (a : ℝ) * L ≤ T * W) :
    ((a * b : ℕ) : ℝ) * L ≤ (b : ℝ) * T * W := by
  have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg b : (0 : ℝ) ≤ b)
  push_cast
  linarith

theorem logLeAdd_12 {n k q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hL : 0 < Real.log q) (hJImpl : 0 ≤ J)
    (hr : (0 : ℝ) < mvPolynomialSupport n k) (hη : Real.log q ≤ mvPolynomialSupport_3 k * J) :
    (logMvPolynomial n k q J : ℝ) * Real.log q ≤ subgroupInProof_14 n k * (mvPolynomialSupport_2 k * J) := by
  have h := (logBound_595 (n := n) (k := k) (q := q) hL hJImpl hr).2
  rw [subgroupInProof_14, mulIdentity_1376 hk]
  have : (1 / (mvPolynomialSupport n k : ℝ) + mvPolynomialSupport_3 k) * J = J / mvPolynomialSupport n k + mvPolynomialSupport_3 k * J := by ring
  linarith

theorem logBound_588 {n k q : ℕ} {J : ℝ} (hL : 0 < Real.log q) (hJImpl : 0 ≤ J)
    (hr : (0 : ℝ) < mvPolynomialSupport n k) {x : ℤ} {t : ℝ} (h : intLogHeight x ≤ t * J) :
    intLogHeight x ≤ ((logMvPolynomial n k q J * ⌈(mvPolynomialSupport n k : ℝ) * t⌉₊ : ℕ) : ℝ) * Real.log q := by
  have h1 : (mvPolynomialSupport n k : ℝ) * t ≤ ⌈(mvPolynomialSupport n k : ℝ) * t⌉₊ := Nat.le_ceil _
  have h2 := (logBound_595 (n := n) (k := k) (q := q) hL hJImpl hr).1
  have h3 : t * J = ((mvPolynomialSupport n k : ℝ) * t) * (J / mvPolynomialSupport n k) := by field_simp
  calc intLogHeight x ≤ t * J := h
    _ = ((mvPolynomialSupport n k : ℝ) * t) * (J / mvPolynomialSupport n k) := h3
    _ ≤ (⌈(mvPolynomialSupport n k : ℝ) * t⌉₊ : ℝ) * (J / mvPolynomialSupport n k) :=
        mul_le_mul_of_nonneg_right h1 (div_nonneg hJImpl hr.le)
    _ ≤ (⌈(mvPolynomialSupport n k : ℝ) * t⌉₊ : ℝ) * (logMvPolynomial n k q J * Real.log q) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ = ((logMvPolynomial n k q J * ⌈(mvPolynomialSupport n k : ℝ) * t⌉₊ : ℕ) : ℝ) * Real.log q := by push_cast; ring

theorem logBound_573 {k Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ} (hU : 0 < U)
    (hLe_75 : intLogHeight U ≤ J / 4) (hLogLeJ : Q' * Real.log q ≤ J) (hJImpl : 0 ≤ J) :
    ((Nat.log q U.toNat : ℕ) : ℝ) * Real.log q ≤ 1 / (4 * (mvPolynomialSupport_2 k : ℝ)) * (mvPolynomialSupport_2 k * J) ∧
    (Q' : ℝ) * (intLogHeight U - (Nat.log q U.toNat : ℕ) * Real.log q) ≤ mvPolynomialSupport_2 k * J := by
  obtain ⟨h1, h2⟩ := logBound_293 hq hU
  have a1 := logBound_306 (by omega) h1
  have a2 := arithmeticLeLog_4 (q := q) (i := Nat.log q U.toNat + 1) (by omega) (y := U)
    (by rw [abs_of_pos hU]; exact h2.le)
  push_cast at a2
  refine ⟨by rw [mulIdentity_1163 hk]; linarith, ?_⟩
  calc (Q' : ℝ) * (intLogHeight U - (Nat.log q U.toNat : ℕ) * Real.log q) ≤ Q' * Real.log q :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ ≤ J := hLogLeJ
    _ ≤ mvPolynomialSupport_2 k * J := jLeMul_3 hk hJImpl

theorem logBound_632 {k Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ} (hU : 0 < U)
    (hLe_75 : intLogHeight U ≤ J / 4) (hη : Real.log q ≤ mvPolynomialSupport_3 k * J) (hJImpl : 0 ≤ J) (a : ℕ) :
    ((Nat.log q U.toNat + 1 : ℕ) : ℝ) * Real.log q ≤ (1 / 4 + mvPolynomialSupport_3 k) / mvPolynomialSupport_2 k * (mvPolynomialSupport_2 k * J) ∧
    (Q' : ℝ) * (intLogHeight (((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U) -
        ((Nat.log q U.toNat + 1 : ℕ) : ℝ) * Real.log q) ≤ mvPolynomialSupport_2 k * J := by
  obtain ⟨h1, h2⟩ := logBound_293 hq hU
  have a1 := logBound_306 (by omega) h1
  have h3 : 0 ≤ ((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U := Int.emod_nonneg _ hU.ne'
  have h4 := Int.emod_lt_of_pos ((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) hU
  refine ⟨?_, mulBoundInProof_301 hk hJImpl
    (arithmeticLeLog_4 (by omega) (by rw [abs_of_nonneg h3]; exact (h4.trans h2).le))⟩
  rw [mulIdentity_1376 hk]
  push_cast
  have : (1 / 4 + mvPolynomialSupport_3 k) * J = J / 4 + mvPolynomialSupport_3 k * J := by ring
  linarith

theorem inlInrEmodDe {q : ℕ} (hq : 0 < q) {U : ℤ} (hU : 0 < U) (a i : ℕ) (hi : (q : ℤ) ^ i ≤ U) :
    |((q : ℤ) ^ a * (q : ℤ) ^ (i + 1) - ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1)) % U) / U| ≤ (q : ℤ) ^ (a + 1) := by
  have inlInr : 0 ≤ (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) := by positivity
  have h1 : (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) - ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1)) % U =
      U * ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1) / U) := by rw [Int.emod_def]; ring
  rw [h1, Int.mul_ediv_cancel_left _ hU.ne']
  have h2 : 0 ≤ (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) / U := Int.ediv_nonneg inlInr hU.le
  have h3 := Int.ediv_mul_le ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1)) hU.ne'
  have h4 : (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) = (q : ℤ) ^ (a + 1) * (q : ℤ) ^ i := by ring
  have h5 : (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) ≤ (q : ℤ) ^ (a + 1) * U := by
    rw [h4]; exact mul_le_mul_of_nonneg_left hi (by positivity)
  rw [abs_of_nonneg h2]
  exact le_of_mul_le_mul_right (h3.trans h5) hU

theorem logBound_558 {n k Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ} (hU : 0 < U)
    (hJImpl : 0 ≤ J) (hL : 0 < Real.log q) (hr : (0 : ℝ) < mvPolynomialSupport n k) (hη : Real.log q ≤ mvPolynomialSupport_3 k * J) :
    ((logMvPolynomial n k q J + 1 : ℕ) : ℝ) * Real.log q ≤ (1 / (mvPolynomialSupport n k : ℝ) + 2 * mvPolynomialSupport_3 k) / mvPolynomialSupport_2 k * (mvPolynomialSupport_2 k * J) ∧
    (Q' : ℝ) * (intLogHeight (((q : ℤ) ^ logMvPolynomial n k q J * (q : ℤ) ^ (Nat.log q U.toNat + 1) -
        ((q : ℤ) ^ logMvPolynomial n k q J * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U) / U) -
        ((logMvPolynomial n k q J + 1 : ℕ) : ℝ) * Real.log q) ≤ mvPolynomialSupport_2 k * J := by
  obtain ⟨h1, -⟩ := logBound_293 hq hU
  have h2 := (logBound_595 (n := n) (k := k) (q := q) hL hJImpl hr).2
  refine ⟨?_, mulBoundInProof_301 hk hJImpl
    (arithmeticLeLog_4 (by omega) (inlInrEmodDe (by omega) hU _ _ h1))⟩
  rw [mulIdentity_1376 hk]
  push_cast
  have : (1 / (mvPolynomialSupport n k : ℝ) + 2 * mvPolynomialSupport_3 k) * J = J / mvPolynomialSupport n k + 2 * (mvPolynomialSupport_3 k * J) := by ring
  linarith

theorem supportSupBound_5 {ι : Type} [Fintype ι] {n k Q' AevalIdentitySubmoduleSystem q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q)
    (hι : Fintype.card ι ≤ k) (hL : 0 < Real.log q) (hJImpl : 0 ≤ J) (hr : (0 : ℝ) < mvPolynomialSupport n k)
    (hIQ : (logMvPolynomial n k q J : ℝ) * Real.log q ≤ subgroupInProof_14 n k * (mvPolynomialSupport_2 k * J))
    (realInProof_53 : (Q' : ℝ) * k ^ 2 ≤ J) (hAddBound_19 : Q' + 1 ≤ AevalIdentitySubmoduleSystem) {τ : ι → ℝ} {z : ι → ℤ}
    (hz : ∀ l, intLogHeight (z l) ≤ τ l * J) {U : MvPolynomial ι ℤ} (toNatInProof_17 : CharZeroCondition k AevalIdentitySubmoduleSystem J U) (hU : 0 < eval z U) :
    ((logMvPolynomial n k q J * supportSup (zilberPinkHeightsIdentity n k τ) U : ℕ) : ℝ) * Real.log q ≤
        (supportSup (zilberPinkHeightsIdentity n k τ) U : ℝ) * subgroupInProof_14 n k * (mvPolynomialSupport_2 k * J) ∧
    (Q' : ℝ) * (intLogHeight ((q : ℤ) ^ Nat.log q (eval z U).toNat) -
        ((logMvPolynomial n k q J * supportSup (zilberPinkHeightsIdentity n k τ) U : ℕ) : ℝ) * Real.log q) ≤ mvPolynomialSupport_2 k * J := by
  refine ⟨mulBoundInProof_184 hIQ, ?_⟩
  have hq0Impl : 0 < q := by omega
  have hMulLeM : (0 : ℝ) < q := by exact_mod_cast hq0Impl
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQc : 0 < AevalIdentitySubmoduleSystem := by omega
  have hB : (1 : ℝ) ≤ (q : ℝ) ^ logMvPolynomial n k q J := one_le_pow₀ (by exact_mod_cast hq0Impl)
  have hBBound_8 : ∀ l, |(z l : ℝ)| ≤ ((q : ℝ) ^ logMvPolynomial n k q J) ^ zilberPinkHeightsIdentity n k τ l := by
    intro l
    rw [← pow_mul]
    exact maxExp_5 hq0Impl (logBound_588 hL hJImpl hr (hz l))
  have h1 := evalSupport U z (zilberPinkHeightsIdentity n k τ) hB hBBound_8 hQc toNatInProof_17.2
  have hcard : (U.support.card : ℝ) ≤ ((k : ℝ) + 1) ^ k := by
    have := (supportLeCard_7 U toNatInProof_17.1).trans
      (Nat.pow_le_pow_right (Nat.succ_pos k) hι)
    exact_mod_cast this
  have hUInclusion : (0 : ℝ) < ((eval z U : ℤ) : ℝ) := by exact_mod_cast hU
  have hpos : (0 : ℝ) < Real.exp (J / AevalIdentitySubmoduleSystem) * ((q : ℝ) ^ logMvPolynomial n k q J) ^ supportSup (zilberPinkHeightsIdentity n k τ) U :=
    mul_pos (Real.exp_pos _) (pow_pos (pow_pos hMulLeM _) _)
  have h2 : ((eval z U : ℤ) : ℝ) ≤
      ((k : ℝ) + 1) ^ k * (Real.exp (J / AevalIdentitySubmoduleSystem) * ((q : ℝ) ^ logMvPolynomial n k q J) ^ supportSup (zilberPinkHeightsIdentity n k τ) U) :=
    (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_right hcard hpos.le))
  have h3 : Real.log ((eval z U : ℤ) : ℝ) ≤ k * Real.log ((k : ℝ) + 1) +
      (J / AevalIdentitySubmoduleSystem + ((logMvPolynomial n k q J * supportSup (zilberPinkHeightsIdentity n k τ) U : ℕ) : ℝ) * Real.log q) := by
    calc Real.log ((eval z U : ℤ) : ℝ) ≤ Real.log (((k : ℝ) + 1) ^ k *
          (Real.exp (J / AevalIdentitySubmoduleSystem) * ((q : ℝ) ^ logMvPolynomial n k q J) ^ supportSup (zilberPinkHeightsIdentity n k τ) U)) := Real.log_le_log hUInclusion h2
      _ = k * Real.log ((k : ℝ) + 1) +
          (J / AevalIdentitySubmoduleSystem + ((logMvPolynomial n k q J * supportSup (zilberPinkHeightsIdentity n k τ) U : ℕ) : ℝ) * Real.log q) := by
        rw [Real.log_mul (by positivity) hpos.ne', Real.log_mul (Real.exp_pos _).ne'
          (pow_pos (pow_pos hMulLeM _) _).ne', Real.log_pow, Real.log_exp, ← pow_mul, Real.log_pow]
  obtain ⟨h4, -⟩ := logBound_293 hq hU
  have h5 := logBound_306 hq0Impl h4
  rw [arithmeticEqLog_3 hU] at h5
  have h6Impl : intLogHeight ((q : ℤ) ^ Nat.log q (eval z U).toNat) ≤ (Nat.log q (eval z U).toNat : ℕ) * Real.log q :=
    arithmeticLeLog_4 hq0Impl (abs_of_nonneg (by positivity)).le
  have h7 : Real.log ((k : ℝ) + 1) ≤ k := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 1 by positivity); linarith
  have hMulLeMulOfNonnegLeftIdentity := mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have h8Impl : (Q' : ℝ) * (J / AevalIdentitySubmoduleSystem) ≤ J := by
    have hToNat : (0 : ℝ) < AevalIdentitySubmoduleSystem := by exact_mod_cast hQc
    have : (Q' : ℝ) ≤ AevalIdentitySubmoduleSystem := by exact_mod_cast (show Q' ≤ AevalIdentitySubmoduleSystem by omega)
    calc (Q' : ℝ) * (J / AevalIdentitySubmoduleSystem) ≤ AevalIdentitySubmoduleSystem * (J / AevalIdentitySubmoduleSystem) := mul_le_mul_of_nonneg_right this (div_nonneg hJImpl hToNat.le)
      _ = J := by field_simp
  have h9Impl : intLogHeight ((q : ℤ) ^ Nat.log q (eval z U).toNat) -
      ((logMvPolynomial n k q J * supportSup (zilberPinkHeightsIdentity n k τ) U : ℕ) : ℝ) * Real.log q ≤ k ^ 2 + J / AevalIdentitySubmoduleSystem := by
    rw [sq]; linarith
  calc (Q' : ℝ) * (intLogHeight ((q : ℤ) ^ Nat.log q (eval z U).toNat) -
        ((logMvPolynomial n k q J * supportSup (zilberPinkHeightsIdentity n k τ) U : ℕ) : ℝ) * Real.log q) ≤ Q' * (k ^ 2 + J / AevalIdentitySubmoduleSystem) :=
        mul_le_mul_of_nonneg_left h9Impl (Nat.cast_nonneg _)
    _ = Q' * k ^ 2 + Q' * (J / AevalIdentitySubmoduleSystem) := by ring
    _ ≤ J + J := add_le_add realInProof_53 h8Impl
    _ ≤ mvPolynomialSupport_2 k * J := by unfold mvPolynomialSupport_2; push_cast; nlinarith

theorem hVa : CardMvPolynomialCondition_17 := by
  intro ι κ φ _ _ _ n s k hι _ _ hn hnk _ AevalIdentitySubmoduleSystem Q' J z ρ u g τ γ q hJImpl hQ hC hq realInProof_60 l
  have hk : 1 ≤ k := by omega
  have hq1Impl := hq.one_lt
  obtain ⟨hL, hη, hLogLeJ, realInProof_53, hJ0Impl⟩ := logBound_85 hk hJImpl hq1Impl realInProof_60
  have hr : (0 : ℝ) < mvPolynomialSupport n k := by
    unfold mvPolynomialSupport; exact_mod_cast Nat.mul_pos (by positivity : 0 < 4 * (n + 1)) (pow_pos (by omega : 0 < k) 2)
  have hIQ := logLeAdd_12 (n := n) hk hL hJ0Impl.le hr hη
  obtain ⟨hz, -, hu⟩ := hC
  rcases l with l | (⟨⟩ | ⟨⟨j, f⟩, a⟩)
  · exact ⟨mulBoundInProof_184 (a := logMvPolynomial n k q J) (b := zilberPinkHeightsIdentity n k τ l) hIQ,
      mulBoundInProof_301 hk hJ0Impl.le (logBound_588 hL hJ0Impl.le hr (hz l).1)⟩
  · refine ⟨hIQ, mulBoundInProof_301 hk hJ0Impl.le ?_⟩
    show intLogHeight 1 ≤ (logMvPolynomial n k q J : ℝ) * Real.log q
    have : intLogHeight 1 = 0 := by simp [intLogHeight]
    rw [this]; positivity
  · obtain ⟨hU, -⟩ := hu j j.2
    obtain ⟨toNatInProof_17, -, hpos, hLe_75⟩ := hU f
    fin_cases a
    · exact logBound_573 (U := eval z (u j f)) hk hq1Impl hpos hLe_75 hLogLeJ hJ0Impl.le
    · exact supportSupBound_5 (U := u j f) hk hq1Impl hι hL hJ0Impl.le hr hIQ realInProof_53 hQ (fun l => (hz l).1) toNatInProof_17 hpos
    · exact logBound_632 (U := eval z (u j f)) hk hq1Impl hpos hLe_75 hη hJ0Impl.le (logMvPolynomial n k q J)
    · exact logBound_558 (U := eval z (u j f)) hk hq1Impl hpos hJ0Impl.le hL hr hη

end Arithmetic.E.ConstantHAbcStatementCondition

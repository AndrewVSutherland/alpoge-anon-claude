import P.AbcPolynomialMethod.FinalStage.AbcStatementTowerCondition

section

open scoped BigOperators
noncomputable section
namespace ExplicitBounds.NumberFieldAbc.FinalStage
open Arithmetic MvPolynomial NumberField

private lemma unfoldFactorialLe (d : ℕ) : 6 ≤ factorialInProof_3 d := by
  unfold factorialInProof_3
  have h : 6 ≤ (d + 3).factorial :=
    calc 6 = (3 : ℕ).factorial := rfl
      _ ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  exact h.trans (Nat.le_self_pow (by norm_num) _)

private lemma powBoundInProof_191 (d : ℕ) : 16 * d ^ 2 ≤ factorialInProof_3 d := by
  unfold factorialInProof_3
  have h1 : d ≤ (d + 3).factorial := le_trans (by omega) (Nat.self_le_factorial _)
  have h2 : 6 ≤ (d + 3).factorial :=
    calc 6 = (3 : ℕ).factorial := rfl
      _ ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  have h3 : 16 ≤ (d + 3).factorial ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h2 4)
  calc 16 * d ^ 2 ≤ (d + 3).factorial ^ 4 * (d + 3).factorial ^ 2 :=
        Nat.mul_le_mul h3 (Nat.pow_le_pow_left h1 2)
    _ = (d + 3).factorial ^ 6 := by ring

private lemma powBoundInProof_334 (d : ℕ) : factorialInProof_3 d ≤ 2 ^ (6 * ((d + 3) * (d + 3))) := by
  unfold factorialInProof_3
  have h : (d + 3).factorial ≤ 2 ^ ((d + 3) * (d + 3)) :=
    calc (d + 3).factorial ≤ (d + 3) ^ (d + 3) := Nat.factorial_le_pow _
      _ ≤ (2 ^ (d + 3)) ^ (d + 3) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ ((d + 3) * (d + 3)) := by rw [← pow_mul]
  calc (d + 3).factorial ^ 6 ≤ (2 ^ ((d + 3) * (d + 3))) ^ 6 := Nat.pow_le_pow_left h 6
    _ = 2 ^ (6 * ((d + 3) * (d + 3))) := by rw [← pow_mul, mul_comm]

private lemma powBoundInProof_799 (d L : ℕ) :
    4 * (factorialInProof_3 d + 1) * ((2 ^ 2 ^ L + 2) ^ 3 + 1) ≤
        2 ^ (6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7) := by
  have hC : factorialInProof_3 d + 1 ≤ 2 ^ (6 * ((d + 3) * (d + 3)) + 1) := by
    have := powBoundInProof_334 d
    have h1 : 1 ≤ 2 ^ (6 * ((d + 3) * (d + 3))) := Nat.one_le_two_pow
    have h2 : 2 ^ (6 * ((d + 3) * (d + 3)) + 1) = 2 ^ (6 * ((d + 3) * (d + 3))) * 2 := pow_succ _ _
    omega
  have hP : 2 ≤ 2 ^ 2 ^ L := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  have hb : (2 ^ 2 ^ L + 2) ^ 3 + 1 ≤ 2 ^ (3 * 2 ^ L + 4) := by
    have h1 : 2 ^ 2 ^ L + 2 ≤ 2 ^ (2 ^ L + 1) := by
      have h5 : 2 ^ (2 ^ L + 1) = 2 ^ 2 ^ L * 2 := pow_succ _ _
      omega
    have h2 : (2 ^ 2 ^ L + 2) ^ 3 ≤ 2 ^ (3 * 2 ^ L + 3) := by
      calc (2 ^ 2 ^ L + 2) ^ 3 ≤ (2 ^ (2 ^ L + 1)) ^ 3 := Nat.pow_le_pow_left h1 3
        _ = 2 ^ (3 * 2 ^ L + 3) := by rw [← pow_mul]; ring_nf
    have h3 : 1 ≤ 2 ^ (3 * 2 ^ L + 3) := Nat.one_le_two_pow
    have h4 : 2 ^ (3 * 2 ^ L + 4) = 2 ^ (3 * 2 ^ L + 3) * 2 := pow_succ _ _
    omega
  calc 4 * (factorialInProof_3 d + 1) * ((2 ^ 2 ^ L + 2) ^ 3 + 1)
      ≤ 2 ^ 2 * 2 ^ (6 * ((d + 3) * (d + 3)) + 1) * 2 ^ (3 * 2 ^ L + 4) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hC) hb
    _ = 2 ^ (6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7) := by rw [← pow_add, ← pow_add]; ring_nf

private lemma powBoundInProof_297 (d L : ℕ) : 6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7 ≤
    2 ^ (L + 8 * (d + 3)) := by
  have hu : d + 3 < 2 ^ (d + 3) := Nat.lt_two_pow_self
  have hsq : (d + 3) * (d + 3) ≤ 2 ^ (2 * (d + 3)) := by
    rw [two_mul, pow_add]; exact Nat.mul_le_mul hu.le hu.le
  have h8Impl : 2 ^ (2 * (d + 3) + 4) ≤ 2 ^ (8 * (d + 3)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
  have expInProof_148 : 6 * ((d + 3) * (d + 3)) + 10 ≤ 2 ^ (8 * (d + 3)) := by
    have h1 : 1 ≤ 2 ^ (2 * (d + 3)) := Nat.one_le_two_pow
    rw [pow_add] at h8Impl; omega
  have hL : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  rw [pow_add]; nlinarith

private lemma addBound_61 (d n L : ℕ) :
    L + 8 * (d + 3) + 4 * d + 4 ≤ factorialInProof_18 d n L ∧ 4 * (n + 2) * factorialInProof_3 d ≤ factorialInProof_18 d n L := by
  have hC := unfoldFactorialLe d
  unfold factorialInProof_18 arithmeticOne_2
  have hA : factorialInProof_3 d ≤ (factorialInProof_3 d ^ 3 + 1) ^ 3 :=
    calc factorialInProof_3 d ≤ factorialInProof_3 d ^ 3 := Nat.le_self_pow (by norm_num) _
      _ ≤ factorialInProof_3 d ^ 3 + 1 := Nat.le_succ _
      _ ≤ (factorialInProof_3 d ^ 3 + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hA1 : 1 ≤ (factorialInProof_3 d ^ 3 + 1) ^ 3 := le_trans (by omega) hA
  constructor
  · calc L + 8 * (d + 3) + 4 * d + 4 ≤ 10 ^ 12 * 1 * 1 * (L + 8 * (d + 3) + 1) := by omega
      _ ≤ 10 ^ 12 * (factorialInProof_3 d ^ 3 + 1) ^ 3 * (2 * (n + 2)) * (L + 8 * (d + 3) + 1)   := by
        gcongr; omega
  · calc 4 * (n + 2) * factorialInProof_3 d ≤ 10 ^ 12 * factorialInProof_3 d * (2 * (n + 2)) * 1 := by
          nlinarith [Nat.zero_le ((n + 2) * factorialInProof_3 d)]
      _ ≤ 10 ^ 12 * (factorialInProof_3 d ^ 3 + 1) ^ 3 * (2 * (n + 2)) * (L + 8 * (d + 3) + 1) := by
        gcongr; omega

private lemma addLePow_18 (m j : ℕ) : (m + 2) * (j + 1) ≤ (m + 2) ^ (j + 1) := by
  have h1 : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
  have h2 : 2 ^ j ≤ (m + 2) ^ j := Nat.pow_le_pow_left (by omega) j
  calc (m + 2) * (j + 1) ≤ (m + 2) * (m + 2) ^ j := Nat.mul_le_mul_left _ (h1.trans h2)
    _ = (m + 2) ^ (j + 1) := by rw [pow_succ, mul_comm]

private lemma addBound_308 {C b : ℕ} (hC : 2 ≤ C) : 4 * (C + 3 * b + 1) ≤
    4 * (C + 1) * (b + 1) := by
  have : 2 * b ≤ C * b := Nat.mul_le_mul_right b hC
  nlinarith

private lemma mulLePow_51 {C : ℕ} (hC : 2 ≤ C) : 2 * C ≤ C ^ 3 := by
  have : 2 * 1 ≤ C * C := Nat.mul_le_mul hC (by omega)
  nlinarith

private lemma sizeInProof_2 {σ : Type} {X b c : ℕ} (hX : 1 ≤ X) (hb : b ≤ c) {P : MvPolynomial σ ℤ}
    (h : SharpInequalityReduction.MatrixDerivationCondition X b P) : SharpInequalityReduction.MatrixDerivationCondition X c P :=
  ⟨h.1.trans hb, h.2.trans (Nat.pow_le_pow_right hX hb)⟩

private lemma coeffLeLog {σ : Type} (H : MvPolynomial σ ℤ) (a : σ →₀ ℕ) {X κ : ℕ} (hX : 1 ≤ X)
    (h : ExplicitBounds.supportCoeff H ≤ X ^ κ) : Arithmetic.intLogHeight (H.coeff a) ≤ κ * Real.log X := by
  have h1 : (H.coeff a).natAbs ≤ ExplicitBounds.supportCoeff H := by
    by_cases ha : a ∈ H.support
    · exact Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) ha
    · simp [notMem_support_iff.mp ha]
  have h2 : |((H.coeff a : ℤ) : ℝ)| ≤ (X : ℝ) ^ κ := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast h1.trans h
  have hX1 : (1 : ℝ) ≤ (X : ℝ) ^ κ := one_le_pow₀ (by exact_mod_cast hX)
  unfold Arithmetic.intLogHeight
  rw [← Real.log_pow]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hX1 h2)

private lemma mulLeJ_5 {a T : ℕ} {l J : ℝ} (h : a ≤ T) (hl : 0 ≤ l) (hT : (T : ℝ) * l ≤ J) :
    (a : ℝ) * l ≤ J :=
  le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hl) hT

private lemma addLePow_38 {C D B J l : ℝ} (hC : 1 ≤ C) (hD0 : 0 ≤ D) (hD : 16 * D ≤ C)
    (hJImpl : 1 ≤ J)
    (hB : 4 * B * l ≤ J) : 2 * C * ((C + 1) * D * (J + 1) + B * l) ≤ C ^ 3 * J := by
  have hMulEqMulLeMulOfNonnegRight : (C + 1) * (J + 1) ≤ 4 * C * J := by nlinarith
  have h1 : (C + 1) * D * (J + 1) ≤ C * C * J / 4 :=
    calc (C + 1) * D * (J + 1) = D * ((C + 1) * (J + 1)) := by ring
      _ ≤ D * (4 * C * J) := mul_le_mul_of_nonneg_left hMulEqMulLeMulOfNonnegRight hD0
      _ = (16 * D) * (C * J) / 4 := by ring
      _ ≤ C * (C * J) / 4 := by gcongr
      _ = C * C * J / 4 := by ring
  have h2 : B * l ≤ J / 4 := by linarith
  have hC3 : C * J ≤ C ^ 3 * J := by
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    nlinarith
  calc 2 * C * ((C + 1) * D * (J + 1) + B * l) ≤ 2 * C * (C * C * J / 4 + J / 4) := by
        gcongr
    _ = C ^ 3 * J / 2 + C * J / 2 := by ring
    _ ≤ C ^ 3 * J := by linarith

private lemma addBound_345 {J l : ℝ} {T n C : ℕ} (hC : 6 ≤ C) (hT : 4 * (n + 2) * C ≤ T)
    (hl : Real.log 2 ≤ l) (hJImpl : (T : ℝ) * l ≤ J) : 2 * (n + 2) * (C : ℝ) ≤ J ∧ 1 ≤ J := by
  have hLogIdentity_3 := Real.log_two_gt_d9
  have h1 : (4 * (n + 2) * C : ℝ) ≤ T := by exact_mod_cast hT
  have h2 : (T : ℝ) * (1 / 2) ≤ T * l := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hC' : (6 : ℝ) ≤ C := by exact_mod_cast hC
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have zModCastHom_3 : (2 : ℝ) * 2 * 6 ≤ 2 * (n + 2) * C :=
      mul_le_mul (by linarith) hC' (by norm_num) (by positivity)
  constructor <;> linarith

private lemma subBound_2 {J A C : ℝ} {n s : ℕ} (hs : 0 < s) (hJ0Impl : 0 ≤ J) (hvImpl : J / (n + 2) ≤ A)
    (hC : 2 * (n + 2) * C ≤ J) : J / ((2 * (n + 2) : ℕ) : ℝ) ≤ s * A - C := by
  have hA0Impl : 0 ≤ A := le_trans (div_nonneg hJ0Impl (by positivity)) hvImpl
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsA : A ≤ s * A := le_mul_of_one_le_left hA0Impl hs1
  have hExpBound_9 : J / (n + 2) = J / (2 * (n + 2)) + J / (2 * (n + 2)) := by
    field_simp; ring
  have hCLeSetoidSmul : C ≤ J / (2 * (n + 2)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  push_cast
  linarith

private lemma sumLePow_13 {ι : Type} [Fintype ι] (h : ι → ℝ) {C B T d : ℕ} {J l : ℝ}
    (htermImpl : ∀ i, h i ≤ ((C + 1 : ℕ) : ℝ) * (d : ℝ) ^ 2 * (J + 1) + (B : ℝ) * l)
    (hcard : Fintype.card ι ≤ 2 * C) (hC : 1 ≤ C) (hD : 16 * d ^ 2 ≤ C) (hJImpl : 1 ≤ J) (hl : 0 ≤ l)
    (hMulLeT_2 : 4 * B ≤ T) (hT : (T : ℝ) * l ≤ J) : ∑ i, h i ≤ ((C ^ 3 : ℕ) : ℝ) * J := by
  have hM0Impl : 0 ≤ ((C + 1 : ℕ) : ℝ) * (d : ℝ) ^ 2 * (J + 1) + (B : ℝ) * l := by
    have : (0 : ℝ) ≤ J + 1 := by linarith
    positivity
  have hcardImpl : (Fintype.card ι : ℝ) ≤ 2 * (C : ℝ) := by exact_mod_cast hcard
  have hD' : 16 * (d : ℝ) ^ 2 ≤ C := by exact_mod_cast hD
  have hC' : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hB : ((4 * B : ℕ) : ℝ) * l ≤ J := mulLeJ_5 hMulLeT_2 hl hT
  push_cast at hB ⊢
  calc ∑ i, h i ≤ ∑ _i : ι, (((C : ℝ) + 1) * (d : ℝ) ^ 2 * (J + 1) + (B : ℝ) * l) :=
        Finset.sum_le_sum fun i _ => by have := htermImpl i; push_cast at this; exact this
    _ = (Fintype.card ι : ℝ) * (((C : ℝ) + 1) * (d : ℝ) ^ 2 * (J + 1) + (B : ℝ) * l) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 2 * (C : ℝ) * (((C : ℝ) + 1) * (d : ℝ) ^ 2 * (J + 1) + (B : ℝ) * l) := by
        push_cast at hM0Impl
        exact mul_le_mul_of_nonneg_right hcardImpl hM0Impl
    _ ≤ (C : ℝ) ^ 3 * J := addLePow_38 hC' (by positivity) hD' hJImpl (by linarith)

private lemma mulLeJ_4 {m κ T : ℕ} {c l J : ℝ} (h1 : c ≤ κ * l) (hMulLeT : m * κ ≤ T) (hl : 0 ≤ l)
    (hT : (T : ℝ) * l ≤ J) : (m : ℝ) * c ≤ J :=
  calc (m : ℝ) * c ≤ m * (κ * l) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = ((m * κ : ℕ) : ℝ) * l := by push_cast; ring
    _ ≤ J := mulLeJ_5 hMulLeT hl hT

private lemma sumIdentity_324 {X b s r d : ℕ} {a : Fin d → ℚ} (S : SharpInequalityReduction.MvPolynomialSmallAevalIsLeftData X b s r a)
    (p q : Fin s ⊕ Fin r) :
    ∑ l, (S.left p l : ℚ) * S.right l q = if p = q then 1 else 0 := by
  have := congrFun (congrFun S.inv.1 p) q
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  split_ifs at this ⊢ <;> exact_mod_cast this

private lemma inlIdentity_68 {X b s r d : ℕ} {a : Fin d → ℚ} (S : SharpInequalityReduction.MvPolynomialSmallAevalIsLeftData X b s r a)
    (w : Fin s → Fin r → ℚ) (c j : Fin s) :
    ∑ l, inlInr_33 S w c l * (S.left (.inl j) l : ℚ) = if c = j then 1 else 0 := by
  have e : ∀ l, inlInr_33 S w c l * (S.left (.inl j) l : ℚ) =
      (S.left (.inl j) l : ℚ) * S.right l (.inl c) +
        ∑ i, w c i / S.scale * ((S.left (.inl j) l : ℚ) * S.right l (.inr i)) := by
    intro l
    unfold inlInr_33
    rw [add_mul, Finset.sum_mul]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [e, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sumIdentity_324]
  simp only [reduceCtorEq, ite_false, mul_zero, Finset.sum_const_zero, add_zero, Sum.inl.injEq]
  exact if_congr eq_comm rfl rfl

private lemma linearIndependentMatrix {X b s r d : ℕ} {a : Fin d → ℚ} (S : SharpInequalityReduction.MvPolynomialSmallAevalIsLeftData X
    b s r a)
    (w : Fin s → Fin r → ℚ) : LinearIndependent ℚ (Matrix.of (inlInr_33 S w)).row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h0 : ∀ l, ∑ c, g c * inlInr_33 S w c l = 0 := by
    intro l
    have := congrFun hg l
    simpa [Matrix.row, Finset.sum_apply] using this
  calc g j = ∑ c, g c * (if c = j then 1 else 0) := by simp
    _ = ∑ c, g c * ∑ l, inlInr_33 S w c l * (S.left (.inl j) l : ℚ) := by
        simp_rw [inlIdentity_68]
    _ = ∑ l, (∑ c, g c * inlInr_33 S w c l) * (S.left (.inl j) l : ℚ) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]; simp_rw [mul_assoc]
    _ = 0 := by simp [h0]

theorem subInProof_40 : LiftCondition := by
  intro extInProof_4 supportCoeff_37 factorialInProof_190 hInfLeLeftIdentity hGLeMul withTopInProof_4 htraceInProof d n L m X s r F _ _ x₀ S hd hx0 hx1 hsr hs hX hL hContradiction hLogLeAbcStatement
  have toAffineInProof_5 := unfoldFactorialLe d
  have carrierInProof_16 := powBoundInProof_191 d
  have hbase := powBoundInProof_799 d L
  have hexpImpl := powBoundInProof_297 d L
  obtain ⟨hAddBound_54, hHsl⟩ := addBound_61 d n L
  have hX1 : 1 ≤ X := by omega
  have algebraMapInProof_150 : d ≤ 2 ^ 2 ^ L :=
    calc d ≤ L := by omega
      _ ≤ 2 ^ L := Nat.lt_two_pow_self.le
      _ ≤ 2 ^ 2 ^ L := Nat.lt_two_pow_self.le
  have hdb : d ≤ (2 ^ 2 ^ L + 2) ^ 3 := algebraMapInProof_150.trans
      (le_trans (Nat.le_add_right _ 2) (Nat.le_self_pow (by norm_num) _))
  have hOneStrictBound_3 : 1 ≤ 2 ^ 2 ^ factorialInProof_18 d n L := Nat.one_le_two_pow
  have hValueNonneg_22 : (4 * (factorialInProof_3 d + 1) * ((2 ^ 2 ^ L + 2) ^ 3 + 1)) ^ 16 ^ (d + 1) ≤
      2 ^ 2 ^ factorialInProof_18 d n L :=
    calc (4 * (factorialInProof_3 d + 1) * ((2 ^ 2 ^ L + 2) ^ 3 + 1)) ^ 16 ^ (d + 1)
        ≤ (2 ^ (6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7)) ^ 16 ^ (d + 1) :=
            Nat.pow_le_pow_left hbase _
      _ = 2 ^ ((6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7) * 2 ^ (4 * (d + 1))) := by
        rw [← pow_mul, pow_mul 2 4]; norm_num
      _ ≤ 2 ^ (2 ^ (L + 8 * (d + 3)) * 2 ^ (4 * (d + 1))) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hexpImpl)
      _ = 2 ^ 2 ^ (L + 8 * (d + 3) + 4 * (d + 1)) := by rw [← pow_add]
      _ ≤ 2 ^ 2 ^ factorialInProof_18 d n L :=
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hAlgebraicIndependentEqRestrict_2 : (m + 2) * 2 ^ 2 ^ factorialInProof_18 d n L ≤ (m + 2) ^ 2 ^ 2 ^ factorialInProof_18 d n L := by
    have := addLePow_18 m (2 ^ 2 ^ factorialInProof_18 d n L - 1)
    rwa [Nat.sub_add_cancel hOneStrictBound_3] at this
  have coefficientNormInProof : m * (4 * (factorialInProof_3 d + 1) * ((2 ^ 2 ^ L + 2) ^ 3 + 1)) ^ 16 ^ (d + 1) ≤
      (m + 2) ^ 2 ^ 2 ^ factorialInProof_18 d n L :=
    le_trans (Nat.mul_le_mul (Nat.le_add_right m 2) hValueNonneg_22) hAlgebraicIndependentEqRestrict_2
  have hMulLeOne_3 : 2 ^ 2 ^ factorialInProof_18 d n L ≤ (m + 2) ^ 2 ^ 2 ^ factorialInProof_18 d n L :=
    le_trans (Nat.le_mul_of_pos_left _ (by omega)) hAlgebraicIndependentEqRestrict_2
  have hT2Impl : 4 * (n + 2) * factorialInProof_3 d ≤ (m + 2) ^ 2 ^ 2 ^ factorialInProof_18 d n L :=
    le_trans (le_trans hHsl (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)) hMulLeOne_3
  have coefficientNormMvPolynomial : 4 * (factorialInProof_3 d + 3 * (2 ^ 2 ^ L + 2) ^ 3 + 1) ≤
      (m + 2) ^ 2 ^ 2 ^ factorialInProof_18 d n L := by
    refine le_trans ?_ (le_trans (Nat.le_self_pow (by positivity) _) (hValueNonneg_22.trans hMulLeOne_3))
    exact addBound_308 (by omega)
  have hSumNeZero : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX1)
  have hLogEqLogLeLog_10 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have hJ0Impl : 0 ≤ AbcStatement.ht x₀ := le_trans (mul_nonneg (Nat.cast_nonneg _) hSumNeZero) hLogLeAbcStatement
  obtain ⟨hJC, hJ1⟩ := addBound_345 toAffineInProof_5 hT2Impl hLogEqLogLeLog_10 hLogLeAbcStatement
  by_cases hz : ∃ i, S.imLmEqReLm i = 0
  · obtain ⟨i, hi⟩ := hz
    refine ⟨MvPolynomial.X i, X_ne_zero i,
        ⟨by rw [totalDegree_X]; exact hOneStrictBound_3, fun a => ?_⟩, by simp [hi]⟩
    rw [coeff_X]
    split_ifs <;> simp [Arithmetic.intLogHeight, hJ0Impl]
  simp only [not_exists] at hz
  obtain ⟨S', hcoords, hAevalGtElim_2⟩ := extInProof_4 X (2 ^ 2 ^ L) s r d (SharpInequalityReduction.lmulCharpoly d x₀) S hX
      (by omega)
  set w : Fin s → Fin r → ℚ := fun c i =>
    -((S'.eqn i).sum fun k P => aeval S'.imLmEqReLm (pderiv c P) * mvPolynomialIteratedPreimage S' i ^ k) /
      (S'.eqn i).derivative.eval₂ (aeval S'.imLmEqReLm).toRingHom (mvPolynomialIteratedPreimage S' i) with hw
  have pullInProof_25 : LocLocalTensorTensorData S' w := fun i => ⟨hAevalGtElim_2 i, fun c => by
    simp only [hw]
    rw [mul_div_assoc', mul_neg, neg_div, mul_div_cancel_left₀ _ (hAevalGtElim_2 i), neg_add_cancel]⟩
  obtain ⟨N, ξ, hN, hξ, hSphereMembership⟩ := withTopInProof_4 d
  rcases supportCoeff_37 X _ (factorialInProof_3 d) s r d N (SharpInequalityReduction.lmulCharpoly d x₀) S' w ξ hX hsr hdb pullInProof_25 hξ with
      hrel | hHeightOneSpectrumAsIdeal
  ·
    obtain ⟨H, hH0, ⟨coeffInProof_60, hOneLeTwoPow⟩, hHt⟩ := hrel
    rw [← hcoords]
    refine ⟨H, hH0, ⟨coeffInProof_60.trans hValueNonneg_22, fun a => ?_⟩, hHt⟩
    exact mulLeJ_4 (coeffLeLog H a hX1 hOneLeTwoPow) coefficientNormInProof hSumNeZero hLogLeAbcStatement
  ·
    have hG := hSphereMembership F x₀ s (Matrix.of (inlInr_33 S' w)) hd hx0 hx1
      (linearIndependentMatrix S' w) hHeightOneSpectrumAsIdeal
    have hnz : ∀ i, S'.imLmEqReLm i ≠ 0 := by rw [hcoords]; exact hz
    obtain ⟨r', ρ, x, V, f, hr', hSqrtEqSqrtNonneg_5, hρ, hjacImpl, hx, htan, hHr_2, hxf, hxP⟩ :=
      factorialInProof_190 X _ (factorialInProof_3 d) s r d N (SharpInequalityReduction.lmulCharpoly d x₀) S' w ξ hX hsr hdb pullInProof_25 hξ hnz
    have hle : AbcStatement.ht x₀ / ((2 * (n + 2) : ℕ) : ℝ) ≤
        s * (AbcStatement.ht x₀ - AbcStatement.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| / d) - factorialInProof_3 d :=
      subBound_2 hs hJ0Impl hContradiction hJC
    have hG' : FinitePlaceInfinitePlaceCondition x V (AbcStatement.ht x₀ / ((2 * (n + 2) : ℕ) : ℝ)) := by
      refine hGLeMul (Fin s) _ (Fin s ⊕ Fin r') f x V _ _ hle ?_
      have e1 : x ∘ f = fun i : {i // aeval (SharpInequalityReduction.lmulCharpoly d x₀) (ξ i) ≠ 0} =>
          aeval (SharpInequalityReduction.lmulCharpoly d x₀) (ξ i) :=
        funext fun i => (hxf i).1
      have e2 : V.submatrix id f = Matrix.of
          fun b (i : {i // aeval (SharpInequalityReduction.lmulCharpoly d x₀) (ξ i) ≠ 0}) =>
          ∑ l, aeval (SharpInequalityReduction.lmulCharpoly d x₀) (pderiv l (ξ i)) * Matrix.of (inlInr_33 S' w) b
              l := by
        ext b i
        simp [Matrix.submatrix_apply, (hxf i).2 b]
      rw [e1, e2]
      exact hG
    have htermImpl : ∀ l, Height.logHeight₁ (x l) ≤
        ((factorialInProof_3 d + 1 : ℕ) : ℝ) * (d : ℝ) ^ 2 * (AbcStatement.ht x₀ + 1) +
          ((factorialInProof_3 d + 3 * (2 ^ 2 ^ L + 2) ^ 3 + 1 : ℕ) : ℝ) * Real.log X := by
      intro l
      obtain ⟨P, hNatDegreeLeN, hPl, hPx⟩ := hxP l
      rw [hPx]
      exact hInfLeLeftIdentity X _ _ d F x₀ P hd hX hNatDegreeLeN hPl
    have hcard : Fintype.card (Fin s ⊕ Fin r') ≤ 2 * factorialInProof_3 d := by
      have : 16 * d ≤ 16 * d ^ 2 := Nat.mul_le_mul_left 16 (Nat.le_self_pow two_ne_zero d)
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    have hsum := sumLePow_13 (fun l => Height.logHeight₁ (x l)) htermImpl hcard
        (by omega) carrierInProof_16 hJ1 hSumNeZero coefficientNormMvPolynomial hLogLeAbcStatement
    have hk : 2 * (n + 2) ≤ 2 ^ (L + 8 * (d + 3)) :=
      calc 2 * (n + 2) ≤ 2 * 2 ^ (n + 2) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
        _ = 2 ^ (n + 3) := by rw [pow_succ]; ring
        _ ≤ 2 ^ (L + 8 * (d + 3)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsK : s + r' ≤ factorialInProof_3 d ^ 3 := by
      have : 2 * factorialInProof_3 d ≤ factorialInProof_3 d ^ 3 := mulLePow_51 (by omega)
      have h2 : s + r' ≤ 2 * factorialInProof_3 d := by simpa using hcard
      omega
    have hLamBound_4 : ∀ i, SharpInequalityReduction.MatrixDerivationCondition X (2 ^ 2 ^ (L + 8 * (d + 3))) (ρ i) ∧ aeval x (ρ i) = 0 :=
        fun i =>
      ⟨sizeInProof_2 hX1 (hbase.trans (Nat.pow_le_pow_right (by norm_num) hexpImpl)) (hρ i).1, (hρ i).2⟩
    have hrel := htraceInProof (factorialInProof_3 d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) m
        (by omega) hk s r' X ρ x V
      (AbcStatement.ht x₀) hs hr' hsK hX hLamBound_4 hjacImpl hx htan hLogLeAbcStatement hsum hG'
    have e : (fun i => x (.inl i)) = S.imLmEqReLm := funext fun i => (hHr_2 i).trans (congrFun hcoords i)
    rw [e] at hrel
    exact hrel

end ExplicitBounds.NumberFieldAbc.FinalStage

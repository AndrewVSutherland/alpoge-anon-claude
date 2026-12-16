module
public import P.EllipticGaloisImages.WithoutComplexMultiplication.Count
public import P.EllipticGaloisImages.WithoutComplexMultiplication.StatementEqProofType

@[expose] public section

open Corollaries UpperHalfPlane Matrix Finset Real Module
open scoped MatrixGroups Classical

namespace LargeGaloisImage.I
open H
noncomputable section
variable {p : ℕ} [Fact p.Prime] {φ A B : matrixZMod_2 p}

theorem matrixInProof_260 (a : matrixInProof_2 φ A) (b : matrixInProof_2 φ B) : matrixInProof_2 φ (A * B) := by
  obtain ⟨c, a⟩ := a
  obtain ⟨d, b⟩ := b
  exact ⟨d * c, by rw [Matrix.mul_assoc, b, Matrix.mul_smul, ← Matrix.mul_assoc, a, Matrix.smul_mul, smul_smul,
    Matrix.mul_assoc]⟩
theorem matrixInProof_628 (n : φ ≠ 0) (d : IsUnit A.det) (a : matrixInProof_2 φ A) : matrixInProof_2 φ A⁻¹ := by
  obtain ⟨c, a⟩ := a
  have e : φ * A⁻¹ = c • (A⁻¹ * φ) := by
    rw [← nonsing_inv_mul_cancel_left A φ d, a, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
      mul_nonsing_inv_cancel_right _ _ d, ← Matrix.mul_smul _ c (φ * A), ← a, nonsing_inv_mul_cancel_left _ _ d]
  have c0 : c ≠ 0 := fun z => n (by rw [← nonsing_inv_mul_cancel_left A φ d, a, z]; simp)
  exact ⟨c⁻¹, by rw [e, inv_smul_smul₀ c0]⟩
theorem unfoldSupportNegEq_2 (a : matrixInProof_2 φ A) : matrixInProof_2 φ (-A) := a.imp fun c h => by simp [h]
theorem matrixInProof_334 (t : φ.trace = 0) (d : A.det ≠ 0) {k : ZMod p} (h : A * φ = k • φ) : matrixInProof_2 φ A := by
  have e : φ.adjugate = -φ := by
    rw [trace_fin_two] at t
    simp [adjugate_fin_two, existsNeZeroInjective, eq_neg_of_add_eq_zero_left t]
  have := congrArg (fun X => adjugate X * A) h
  simp only [adjugate_mul_distrib, adjugate_smul, e, Matrix.mul_assoc, adjugate_mul, Fintype.card_fin, Matrix.neg_mul,
    smul_neg, neg_inj, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Nat.add_one_sub_one, pow_one] at this
  exact ⟨k / A.det * k, by rw [h, mul_smul, ← this, smul_smul, div_mul_cancel₀ _ d]⟩

theorem sumLeCard_29 (s : Finset ℕ) : ∑ m ∈ s, 1 / √m ≤ 1 + 2 * √s.card := by
  suffices h : ∀ s : Finset ℕ, 0 ∉ s → ∑ m ∈ s, 1 / √m ≤ 2 * √s.card by
    rw [← sum_erase s (a := 0) (by simp)]
    refine (h _ (by simp)).trans (le_add_of_nonneg_of_le zero_le_one ?_)
    gcongr; exact erase_subset _ _
  intro s
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s h ih =>
    intro z
    have n : a ∉ s := fun c => (h a c).false
    have c : (insert a s).card ≤ a := (card_le_card fun x hx => mem_Icc.2 ⟨Nat.pos_of_ne_zero fun e => z (e ▸ hx),
      (mem_insert.1 hx).elim le_of_eq fun e => (h x e).le⟩).trans (by simp)
    have := ih fun e => z (mem_insert_of_mem e)
    rw [card_insert_of_notMem n] at c ⊢
    rw [sum_insert n]
    have r : 0 < √(s.card + 1 : ℕ) := by positivity
    have k : 1 / √a ≤ 1 / √(s.card + 1 : ℕ) := by gcongr
    refine (add_le_add (k.trans ((div_le_iff₀ r).2 ?_)) this).trans_eq (sub_add_cancel _ _)
    have e1 : √(s.card + 1 : ℕ) ^ 2 = s.card + 1 := by rw [sq_sqrt (by positivity)]; simp
    nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) s.card), sq_nonneg (√(s.card + 1 : ℕ) - √s.card)]

def submoduleAddSubmonoid (φ M : matrixZMod_2 p) (b : Bool) (X : subringInProof_33) (m : ℕ) : Prop := ¬p ∣ m ∧
  if b then X.det = m ∧ matrixInProof_2 φ (M⁻¹ * polynomialIdentity p X) else X.det = p * m ∧ φ.det = 0 ∧ ∃ c : ZMod p, M⁻¹ * polynomialIdentity p X = c • φ

theorem mulIdentityIdentity_2 (φ : matrixZMod_2 p) : 1 ≤ mulIdentity_5 φ ∧ √(p ^ (4 - if φ.det = 0 then 3 else 2) : ℕ) = mulIdentity_5 φ ^ 2 ∧
    (p : ℝ) = mulIdentity_5 φ ^ (if φ.det = 0 then 4 else 2) := by
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have e : (p : ℝ) = mulIdentity_5 φ ^ (if φ.det = 0 then 4 else 2) := by
    rw [mulIdentity_5, ← rpow_natCast, ← rpow_mul (by positivity)]
    split_ifs <;> norm_num
  refine ⟨one_le_rpow p1 (by split_ifs <;> norm_num), ?_, e⟩
  rw [sqrt_eq_iff_eq_sq (by positivity) (by positivity), Nat.cast_pow, e]
  split_ifs <;> ring

theorem existsFinInfDet {M : matrixZMod_2 p} (hM : IsUnit M.det) {U : Sub p} (h1 : ∀ A, A.det ≠ 0 → A ∈ U ∨ NegZeroBoxCondition U A → matrixInProof_2 φ A)
    (h2 : φ.det = 0 → ∀ A, NegZeroBoxCondition U A → ∃ c : ZMod p, A = c • φ) {τ τ' : ℍ} (c : WithoutComplexMultiplicationImpl τ) : ∃ (b : Bool) (m : ℕ),
    finInf (if φ.det = 0 then 3 else 2) (p ^ (4 - if φ.det = 0 then 3 else 2)) (valuationStrictBound M 1 U) τ τ' ≤ 24 + 12 * mulIdentity_5 φ * (1 / √m) ∧
      (m ≠ 0 → ∃ X, SubgroupCondition X ∧ NullCondition X τ τ' ∧ submoduleAddSubmonoid φ M b X m) := by
  by_cases ex : ∃ X, NullCondition X τ τ'
  swap
  · exact ⟨true, 0, (finInfEqZero (not_exists.1 ex)).trans_le (by simp), fun z => absurd rfl z⟩
  obtain ⟨X, pr, h⟩ := D.existsSubgroupConditionNullCondition ex.choose_spec
  have p0 := (Fact.out : p.Prime).pos
  have k := multiplicityBound (i := if φ.det = 0 then 3 else 2) (U := valuationStrictBound M 1 U) c pr h (Nat.one_le_pow _ _ p0) le_rfl
  obtain ⟨q1Impl, q2Impl, q3Impl⟩ := mulIdentityIdentity_2 φ
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h.1.le
  have n0 : 0 < n := by have := h.1; omega
  have r : 0 < √n := by positivity
  have e : polynomialIdentity p X = M * (M⁻¹ * polynomialIdentity p X) * 1 := by rw [Matrix.mul_one, mul_nonsing_inv_cancel_left _ _ hM]
  have dt : (M⁻¹ * polynomialIdentity p X).det = 0 ↔ p ∣ n := by
    rw [det_mul, mul_eq_zero_iff_left (isUnit_nonsing_inv_det M hM).ne_zero, polynomialIdentityEqDet, hn, Int.cast_natCast,
      ZMod.natCast_eq_zero_iff]
  rw [q2Impl, Nat.cast_pow, div_self (by positivity), one_mul, e, hn, Int.cast_natCast, sqrt_div' _ (by positivity),
    sqrt_div' _ (by positivity), sqrt_mul (by positivity), sqrt_sq (by positivity), sqrt_sq (by positivity)] at k
  simp only [iffSubmoduleMemMapEquiv (U := U) hM.ne_zero (show (1 : matrixZMod_2 p).det ≠ 0 by simp),
    mulIff_11 (U := U) hM.ne_zero (show (1 : matrixZMod_2 p).det ≠ 0 by simp)] at k
  generalize finInf _ _ (valuationStrictBound M 1 U) τ τ' = μ at k ⊢
  have q0 : 0 < mulIdentity_5 φ := by linarith
  have a1 : 6 / (√n / mulIdentity_5 φ) = 6 * mulIdentity_5 φ * (1 / √n) := by field_simp
  have a2 : φ.det ≠ 0 → 6 / (√n * mulIdentity_5 φ / p) = 6 * mulIdentity_5 φ * (1 / √n) := fun z => by rw [q3Impl, ite_eq_right z]; field_simp
  have a0 : 0 ≤ 6 * mulIdentity_5 φ * (1 / √n) := by positivity
  rw [a1] at k
  by_cases d : p ∣ n
  · have a3 : 6 * mulIdentity_5 φ * (1 / √n) ≤ 6 := by
      rw [mul_one_div, div_le_iff₀ r]
      gcongr
      refine le_sqrt_of_sq_le (le_trans ?_ (Nat.cast_le.2 (Nat.le_of_dvd n0 d)))
      rw [q3Impl]; exact pow_le_pow_right₀ q1Impl (by split_ifs <;> simp)
    by_cases z : φ.det = 0 ∧ NegZeroBoxCondition U (M⁻¹ * polynomialIdentity p X)
    · obtain ⟨m, rfl⟩ := d
      rw [ite_eq_left z.1] at q3Impl
      have a4Impl : 6 / (√(p * m : ℕ) * mulIdentity_5 φ / p) = 6 * mulIdentity_5 φ * (1 / √m) := by
        rw [Nat.cast_mul, sqrt_mul (by positivity), q3Impl, show mulIdentity_5 φ ^ 4 = (mulIdentity_5 φ ^ 2) ^ 2 by ring, sqrt_sq (by positivity)]
        field_simp
      have ackBound_2 : 0 ≤ 6 * mulIdentity_5 φ * (1 / √m) := by positivity
      rw [ite_eq_left z.2, a4Impl] at k
      by_cases d : p ∣ m
      · have m0 := Nat.pos_of_mul_pos_left n0
        have : 6 * mulIdentity_5 φ * (1 / √m) ≤ 6 := by
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          gcongr
          refine le_sqrt_of_sq_le (le_trans ?_ (Nat.cast_le.2 (Nat.le_of_dvd m0 d)))
          rw [q3Impl]; exact pow_le_pow_right₀ q1Impl (by simp)
        exact ⟨true, 0, by split_ifs at k <;> simp <;> linarith, fun z => absurd rfl z⟩
      · exact ⟨false, m, by split_ifs at k <;> linarith, fun _ => ⟨X, pr, h, d, by simpa using hn, z.1, h2 z.1 _ z.2⟩⟩
    · refine ⟨true, 0, ?_, fun z => absurd rfl z⟩
      split_ifs at k with x y y <;> simp <;> first | linarith | (rw [a2 fun w => z ⟨w, y⟩] at k; linarith)
  · by_cases z : matrixInProof_2 φ (M⁻¹ * polynomialIdentity p X)
    · refine ⟨true, n, ?_, fun _ => ⟨X, pr, h, d, hn, z⟩⟩
      have ackBound_3 : NegZeroBoxCondition U (M⁻¹ * polynomialIdentity p X) → φ.det ≠ 0 := fun y w => d (dt.1 (by
        obtain ⟨c, e⟩ := h2 w _ y
        rw [e, det_smul, w, mul_zero]))
      split_ifs at k with x y y <;> first | linarith | (rw [a2 (ackBound_3 y)] at k; linarith)
    · have := not_or.1 (mt (h1 _ (mt dt.1 d)) z)
      rw [ite_eq_right this.1, ite_eq_right this.2] at k
      exact ⟨true, 0, by simp; linarith, fun z => absurd rfl z⟩

theorem adjoinEqPow {X : subringInProof_33} {e m : ℕ} (h : X.det = p ^ e * m) (d : ¬p ∣ m) : ringHomEqSupport p X = m := by
  rw [ringHomEqSupport, h, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast,
    Nat.ordCompl_self_pow_mul _ _ Fact.out, Nat.factorization_eq_zero_of_not_dvd d, pow_zero, Nat.div_one]

theorem matrixInProof_620 (n : φ ≠ 0) (t : φ.trace = 0) {τ s s' : ℍ} (c : WithoutComplexMultiplicationImpl τ) (ce : CardFilterCondition p τ) {σ σ' : ℂ ≃+* ℂ}
    (e : σ (modularFormDiscriminant τ) = modularFormDiscriminant s) (e' : σ' (modularFormDiscriminant τ) = modularFormDiscriminant s') {M M' : matrixZMod_2 p} (hM : IsUnit M.det) (hM' : IsUnit M'.det)
    {X X' : subringInProof_33} {b m} (pr : SubgroupCondition X) (pderivCMul : SubgroupCondition X') (h : NullCondition X τ s) (h' : NullCondition X' τ s') (a : submoduleAddSubmonoid φ M b X m)
    (a' : submoduleAddSubmonoid φ M' b X' m) : modularFormDiscriminant s = modularFormDiscriminant s' ∧ (s = s' → matrixInProof_2 φ (M⁻¹ * M')) := by
  have cm := nullCondition_3 h' (nullConditionAdjugate h)
  have p0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨W, k, hW, weierstrassCurve_3, d, d'⟩ : ∃ (W : subringInProof_33) (k : ℕ), NullCondition W s s' ∧ W.det = m ^ 2 ∧ X.det = p ^ k * m ∧
      X'.det = p ^ k * m := by
    cases b
    · have z : ∀ {M : matrixZMod_2 p} {X}, IsUnit M.det → submoduleAddSubmonoid φ M false X m → polynomialIdentity p X * φ = 0 := fun {M X} hM ⟨_, _, d, c, e⟩ => by
        have : φ * φ = 0 := by
          rw [trace_fin_two] at t
          rw [det_fin_two] at d
          simp only [existsNeZeroInjective, mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
          grind
        rw [← mul_nonsing_inv_cancel_left M (polynomialIdentity p X) hM, e, Matrix.mul_assoc, Matrix.smul_mul, this]; simp
      obtain ⟨W, w1Impl, -, w2Impl⟩ := D.adjoinRootMaximalIdeal (l := p) cm (by rw [polynomialIdentityIdentity, polynomialIdentityIdentity_9]; exact D.statement_eq_proof_type n (z hM' a') (z hM a))
      refine ⟨W, 1, w1Impl, mul_left_cancel₀ (pow_ne_zero 2 p0) ?_, by simpa using a.2.1, by simpa using a'.2.1⟩
      rw [← w2Impl, det_mul, D.adjugateEqDet_2, a.2.1, a'.2.1]; ring
    · exact ⟨_, 0, cm, by rw [det_mul, D.adjugateEqDet_2, a.2.1, a'.2.1, sq], by simpa using a.2.1, by simpa using a'.2.1⟩
  constructor
  · obtain ⟨Z, z1Impl, z2Impl⟩ := D.existsSubgroupConditionNullCondition hW
    obtain ⟨z, hz⟩ := Int.eq_ofNat_of_zero_le z2Impl.1.le
    have natDegreeBound := D.matrixDvdDelta (D.withoutComplexMultiplication_2 c h) z1Impl z2Impl hW
    rw [hz, weierstrassCurve_3] at natDegreeBound
    have := (ce ![s, τ, s'] _ _ _ (fun i => by fin_cases i; exacts [⟨σ, e⟩, ⟨.refl _, rfl⟩, ⟨σ', e'⟩]) (D.subgroupConditionAdjugate pr) pderivCMul z1Impl
      (nullConditionAdjugate h) h' z2Impl).2
    rw [adjoinEqPow (D.adjugateEqDet_2.trans d) a.1, adjoinEqPow d' a.1, adjoinEqPow (e := 0) (m := z) (by simpa using hz) fun x =>
      a.1 ((Fact.out : p.Prime).dvd_of_dvd_pow (x.trans (by exact_mod_cast natDegreeBound))), Nat.gcd_self, ← sq,
      mul_eq_right₀ (pow_ne_zero _ fun x => a.1 (by simp [x]))] at this
    exact D.algebraMapEqLam z2Impl (by rw [hz, this]; rfl)
  · rintro rfl
    have sg : polynomialIdentity p X' = polynomialIdentity p X ∨ polynomialIdentity p X' = -polynomialIdentity p X := (D.iccBound c pr h h' (d'.trans d.symm)).imp (congrArg _)
      fun x => by rw [x]; ext; simp
    cases b
    · obtain ⟨-, -, -, x, ex⟩ := a
      obtain ⟨-, -, -, y, eyImpl⟩ := a'
      have eyImpl : polynomialIdentity p X' = y • (M' * φ) := by rw [← Matrix.mul_smul, ← eyImpl, mul_nonsing_inv_cancel_left _ _ hM']
      have y0Impl : y ≠ 0 := fun z => D.zeroDivNormZeroNe pderivCMul (by rw [eyImpl, z, zero_smul])
      have ddImpl : (M⁻¹ * M').det ≠ 0 := by rw [det_mul]; exact ((isUnit_nonsing_inv_det M hM).mul hM').ne_zero
      have : M⁻¹ * M' * φ = y⁻¹ • (M⁻¹ * polynomialIdentity p X') := by rw [eyImpl, Matrix.mul_smul, inv_smul_smul₀ y0Impl, Matrix.mul_assoc]
      rcases sg with z | z
      · exact matrixInProof_334 t ddImpl (by rw [this, z, ex, smul_smul])
      · exact matrixInProof_334 t ddImpl (by rw [this, z, Matrix.mul_neg, ex, ← _root_.neg_smul, smul_smul])
    · have u : IsUnit (polynomialIdentity p X').det := by
        rw [polynomialIdentityEqDet, a'.2.1, Int.cast_natCast]; exact Ne.isUnit (mt (ZMod.natCast_eq_zero_iff _ _).1 a.1)
      have := matrixInProof_260 (show matrixInProof_2 φ (M⁻¹ * polynomialIdentity p X') from sg.elim (fun z => z ▸ a.2.2) fun z => by
        rw [z, Matrix.mul_neg]; exact unfoldSupportNegEq_2 a.2.2)
        (matrixInProof_628 n (by rw [det_mul]; exact (isUnit_nonsing_inv_det _ hM').mul u) a'.2.2)
      rwa [Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hM', Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ u] at this

theorem outPrimeEq_3 (hC : ClosedConditionDimCondition_2) (hI : FrameSubringCondition) {σ : ℂ ≃+* ℂ} {P P' Q Q' : frameInProof} {M M' : matrixZMod_2 p} (c : WithoutComplexMultiplicationImpl P.τ)
    (a : ValuationSubmonoidCondition σ P P' p M) (b : ValuationSubmonoidCondition σ Q Q' p M') (e : Q.τ = P.τ) (e' : Q'.τ = P'.τ) : M' = M ∨ M' = -M := by
  obtain ⟨X, x1, x2Impl, -, x⟩ := hI σ P Q P' Q' 1 c (e ▸ D.singleInProof_5 _) (D.powIdentityMapPowEq a) (D.powIdentityMapPowEq b)
  have x := x p M M' (Fact.out : p.Prime).one_lt a b
  rcases D.iccBound (D.withoutComplexMultiplication hC c (D.powIdentityMapPowEq a)) (D.subgroupCondition_2 (by simp)) (D.singleInProof_5 _) (e' ▸ x1) x2Impl with rfl | rfl
  · exact (show M = M' ∨ M = -M' by simpa [polynomialIdentity] using x).imp Eq.symm fun z => by rw [z, neg_neg]
  · rw [show polynomialIdentity p (-1) = -1 by ext; simp [one_apply]] at x
    simpa [polynomialIdentity, eq_comm, or_comm] using x

end
end LargeGaloisImage.I

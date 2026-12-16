module
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.VojtaBound
public import P.EffectiveVojtaInequality.SizeArithmetic.PowLePowRightTotalDegreeNeg

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm
open MvPolynomial
open Arithmetic.WittVectorMethod.NumberFieldSide (MatrixDerivationCondition supportCoeff supportCoeffBound supportCoeffBound_5 supportCoeffLeNatAbs supportCoeffEqOne
  powLePowRightTotalDegreeNeg)

private theorem sizeInProof_2 {τ : Type} {a b : ℕ} {P : MvPolynomial τ ℤ} (hP : MatrixDerivationCondition 2 a P)
    (hab : a ≤ b) : MatrixDerivationCondition 2 b P :=
  (powLePowRightTotalDegreeNeg τ 2 a b P P le_rfl).1 hP hab

private theorem leRfl_30 {τ : Type} {b : ℕ} {P : MvPolynomial τ ℤ} (hP : MatrixDerivationCondition 2 b P) :
    MatrixDerivationCondition 2 b (-P) :=
  (powLePowRightTotalDegreeNeg τ 2 b b P P le_rfl).2.1 hP

private theorem mvPolynomialInProof_1004 {τ : Type} (b : ℕ) :
    MatrixDerivationCondition 2 b (0 : MvPolynomial τ ℤ) ∧ MatrixDerivationCondition 2 b (1 : MvPolynomial τ ℤ) :=
  ⟨⟨by simp, by simp [supportCoeff]⟩, ⟨by simp, by rw [supportCoeffEqOne]; exact Nat.one_le_two_pow⟩⟩

private theorem cardDet_3 {τ n : Type} [Fintype n] [DecidableEq n] {b : ℕ}
    (M : Matrix n n (MvPolynomial τ ℤ)) (hM : ∀ i j, MatrixDerivationCondition 2 b (M i j)) :
    MatrixDerivationCondition 2 (Fintype.card n * b + Fintype.card n * Fintype.card n) M.det := by
  have htermImpl (π : Equiv.Perm n) :
      MatrixDerivationCondition 2 (Fintype.card n * b) (Equiv.Perm.sign π • ∏ i, M (π i) i) := by
    have hp : MatrixDerivationCondition 2 (Fintype.card n * b) (∏ i, M (π i) i) := by
      refine ⟨(totalDegree_finsetProd _ _).trans ?_, (supportCoeffBound_5 _ _).trans ?_⟩
      · have h := Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => (hM (π i) i).1
        rwa [Finset.card_univ, smul_eq_mul] at h
      · rw [mul_comm, pow_mul]
        have h := Finset.prod_le_pow_card Finset.univ _ _ fun i _ => (hM (π i) i).2
        rwa [Finset.card_univ] at h
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h]
    · simpa using hp
    · simpa using leRfl_30 hp
  rw [Matrix.det_apply]
  refine ⟨(totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun π _ => (htermImpl π).1.trans (Nat.le_add_right _ _)),
    (supportCoeffBound _ _).trans ?_⟩
  calc ∑ π, supportCoeff (Equiv.Perm.sign π • ∏ i, M (π i) i)
      ≤ Fintype.card (Equiv.Perm n) * 2 ^ (Fintype.card n * b) := by
        have h := Finset.sum_le_card_nsmul Finset.univ _ _ fun π _ => (htermImpl π).2
        rwa [Finset.card_univ, smul_eq_mul] at h
    _ ≤ 2 ^ (Fintype.card n * Fintype.card n) * 2 ^ (Fintype.card n * b) := by
        rw [Fintype.card_perm]
        gcongr
        calc (Fintype.card n).factorial ≤ Fintype.card n ^ Fintype.card n := Nat.factorial_le_pow _
          _ ≤ (2 ^ Fintype.card n) ^ Fintype.card n :=
            Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
          _ = _ := by rw [← pow_mul]
    _ = 2 ^ (Fintype.card n * b + Fintype.card n * Fintype.card n) := by rw [← pow_add, add_comm]

private theorem addBound_292 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    g * (3 * g * g + 1) + g * g ≤ G' g := by
  have hidImpl : id ≤ G := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.1.2 b))
  calc g * (3 * g * g + 1) + g * g ≤ (g + 2) ^ (g + 2) := by
        rcases lt_or_ge g 2 with hg | hg
        · interval_cases g <;> norm_num
        · calc g * (3 * g * g + 1) + g * g ≤ (g + 2) ^ 4 := by
                ring_nf
                linarith [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
            _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G g := hG.1.2 g
    _ ≤ G^[99] g := by
        rw [Function.iterate_succ_apply]
        exact Function.id_le_iterate_of_id_le hidImpl 98 (G g)
    _ ≤ G' g := hG.2 g

private theorem aevalEqMatrix {τ n F : Type} [Fintype n] [DecidableEq n] [Field F] (x : τ → F)
    (M : Matrix n n (MvPolynomial τ ℤ)) : aeval x M.det = (M.map (aeval x)).det := by
  simpa using AlgHom.map_det (aeval x) M

variable {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]

private def matrixMvPolynomial_28 (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) :
    Matrix ν ν (MvPolynomial (σ ⊕ ν) ℤ) :=
  Matrix.of fun i j => pderiv (.inr j) (ρ i)

private def mvPolynomialInProof_890 (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (s : σ) :
    σ ⊕ ν → MvPolynomial (σ ⊕ ν) ℤ
  | .inl t => if s = t then (matrixMvPolynomial_28 ρ).det else 0
  | .inr j => ((matrixMvPolynomial_28 ρ).updateCol j fun i => -pderiv (.inl s) (ρ i)).det

private theorem aevalIdentity_883 {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → F}
    {v : σ → σ ⊕ ν → F} (hvImpl : TangentImpl ρ x v) (s : σ) (l : σ ⊕ ν) :
    aeval x (matrixMvPolynomial_28 ρ).det * v s l = aeval x (mvPolynomialInProof_890 ρ s l) := by
  obtain ⟨-, -, transcendentalAlgebraMap_9, hsum⟩ := hvImpl
  cases l with
  | inl t => simp only [mvPolynomialInProof_890, transcendentalAlgebraMap_9]; split_ifs <;> simp
  | inr j =>
    set J := (matrixMvPolynomial_28 ρ).map (aeval x)
    have hw : J.mulVec (fun j => v s (.inr j)) = fun i => -aeval x (pderiv (.inl s) (ρ i)) := by
      funext i
      have h := hsum s i
      simp only [Fintype.sum_sum_type, transcendentalAlgebraMap_9, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true] at h
      simp only [J, Matrix.mulVec, dotProduct, Matrix.map_apply, matrixMvPolynomial_28,
        Matrix.of_apply]
      simp_rw [mul_comm (aeval x _) (v s _)]
      linear_combination h
    have hmapImpl : ((matrixMvPolynomial_28 ρ).updateCol j fun i => -pderiv (.inl s) (ρ i)).map (aeval x) =
        J.updateCol j (J.mulVec fun j => v s (.inr j)) := by
      rw [hw]
      ext i k
      simp only [Matrix.map_apply, Matrix.updateCol_apply, J]
      split_ifs <;> simp
    rw [mvPolynomialInProof_890, aevalEqMatrix, aevalEqMatrix, hmapImpl, ← Matrix.cramer_apply,
      Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl

private theorem aevalIdentity_774 {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → F}
    {v : σ → σ ⊕ ν → F} (hvImpl : TangentImpl ρ x v) (I : σ → σ ⊕ ν) (hx : ∀ t, x (I t) ≠ 0) :
    aeval x (Matrix.diagonal fun t => (matrixMvPolynomial_28 ρ).det * X (I t)).det * matrixDet_3 x v I =
      aeval x (Matrix.of fun s t => mvPolynomialInProof_890 ρ s (I t)).det := by
  rw [aevalEqMatrix, aevalEqMatrix, matrixDet_3, mul_comm, ← Matrix.det_mul,
    Matrix.diagonal_map (map_zero _)]
  congr 1
  ext s t
  simp only [Matrix.mul_diagonal, Matrix.map_apply, Matrix.of_apply, map_mul, aeval_X,
    ← aevalIdentity_883 hvImpl]
  field_simp [hx t]

theorem hcardAeval : LiftCardConditionCondition_3 := by
  intro G G' hG g σ ν F _ _ _ _ _ ρ x v hcard hρ hvImpl
  have hsize := addBound_292 hG g
  rw [Fintype.card_sum] at hcard
  have hderImpl (l : σ ⊕ ν) (i : ν) : MatrixDerivationCondition 2 (2 * g) (pderiv l (ρ i)) :=
    (powLePowRightTotalDegreeNeg _ 2 g g (ρ i) (ρ i) le_rfl).2.2.2.2.1 l (hρ i)
  have hdetImpl (M : Matrix ν ν (MvPolynomial (σ ⊕ ν) ℤ)) (hM : ∀ i j, MatrixDerivationCondition 2 (2 * g) (M i j)) :
      MatrixDerivationCondition 2 (3 * g * g) M.det :=
    sizeInProof_2 (cardDet_3 M hM) (by nlinarith)
  have hD : MatrixDerivationCondition 2 (3 * g * g) (matrixMvPolynomial_28 ρ).det := hdetImpl _ fun i j => hderImpl _ _
  have hnum (s : σ) (l : σ ⊕ ν) : MatrixDerivationCondition 2 (3 * g * g) (mvPolynomialInProof_890 ρ s l) := by
    cases l with
    | inl t => simp only [mvPolynomialInProof_890]; split_ifs; exacts [hD, (mvPolynomialInProof_1004 _).1]
    | inr j =>
      refine hdetImpl _ fun i k => ?_
      rw [Matrix.updateCol_apply]
      split_ifs
      exacts [leRfl_30 (hderImpl _ i), hderImpl _ _]
  have hD0 : aeval x (matrixMvPolynomial_28 ρ).det ≠ 0 := by
    rw [aevalEqMatrix]
    convert hvImpl.2.1 using 2
    ext i j
    simp [matrixMvPolynomial_28]
  have hbig (P : MvPolynomial (σ ⊕ ν) ℤ) (b : ℕ) (hP : MatrixDerivationCondition 2 b P)
      (hb : b ≤ g * (3 * g * g + 1) + g * g) : Bounded (G' g) P :=
    sizeInProof_2 hP (hb.trans hsize)
  have hNeInProof_9 : 3 * g * g ≤ g * (3 * g * g + 1) + g * g := by
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · simp
    · exact (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ hg).trans (Nat.le_add_right _ _))
  refine ⟨fun v' hv' => ?_, fun s l => ?_, fun I => ?_⟩
  · funext s l
    exact mul_left_cancel₀ hD0 ((aevalIdentity_883 hv' s l).trans (aevalIdentity_883 hvImpl s l).symm)
  · exact ⟨_, _, hbig _ _ (hnum s l) hNeInProof_9, hbig _ _ hD hNeInProof_9, hD0, aevalIdentity_883 hvImpl s l⟩
  by_cases hx : ∀ t, x (I t) ≠ 0
  · refine ⟨_, _, hbig _ _ (cardDet_3 _ fun s t => sizeInProof_2 (hnum s (I t)) (Nat.le_succ _)) ?_,
      hbig _ _ (cardDet_3 (b := 3 * g * g + 1) _ fun s t => ?_) ?_, ?_,
      aevalIdentity_774 hvImpl I hx⟩
    · nlinarith
    · rw [Matrix.diagonal_apply]
      split_ifs
      · exact (powLePowRightTotalDegreeNeg _ 2 _ _ _ _ le_rfl).2.2.2.1 hD
          ⟨by simp, by rw [X, supportCoeffLeNatAbs]; simp⟩
      · exact sizeInProof_2 (mvPolynomialInProof_1004 _).1 (Nat.zero_le _)
    · nlinarith
    · rw [aevalEqMatrix, Matrix.diagonal_map (by simp), Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun t _ => by simpa using mul_ne_zero hD0 (hx t)
  · simp only [not_forall, not_not] at hx
    obtain ⟨t, ht⟩ := hx
    refine ⟨0, 1, (mvPolynomialInProof_1004 _).1, (mvPolynomialInProof_1004 _).2, by simp, ?_⟩
    rw [matrixDet_3, Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [ht]]
    simp

end Arithmetic.V.EffectiveForm

import P.AbcPolynomialMethod.FinalStage.AbcStatementTowerCondition
import P.AbcPolynomialMethod.FinalStage.EvalDistinct

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.FinalStage
open MvPolynomial PderivXSubstitutionTheory

private abbrev AevalCarrier {d N : ℕ} (a : Fin d → ℚ) (ξ : Fin N → MvPolynomial (Fin d) ℤ) : Type :=
  {i // aeval a (ξ i) ≠ 0}

private abbrev InrInlCarrier {d N : ℕ} (r : ℕ) (a : Fin d → ℚ)
    (ξ : Fin N → MvPolynomial (Fin d) ℤ) : Type :=
  Fin r ⊕ (Unit ⊕ AevalCarrier a ξ)

section System
variable {Y b s r d N : ℕ} {a : Fin d → ℚ} (S : SharpInequalityReduction.MvPolynomialSmallAevalIsLeftData Y b s r a)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ)

private def shift (i : Fin r) : ℤ := if mvPolynomialIteratedPreimage S i = 0 then 1 else 0

private def mvPolynomialPolynomial_4 (i : Fin r) : MvPolynomial (Fin s ⊕ InrInlCarrier r a ξ) ℤ :=
  X (.inr (.inl i)) - C (shift S i)

private def mvPolynomialInProof_602 (i : Fin r) : MvPolynomial (Fin s ⊕ InrInlCarrier r a ξ) ℤ :=
  (S.eqn i).sum fun k P => rename Sum.inl P * mvPolynomialPolynomial_4 S ξ i ^ k

private def mvPolynomialInProof_343 (l : Fin d) : MvPolynomial (Fin s ⊕ InrInlCarrier r a ξ) ℤ :=
  ∑ k, C (S.scale * S.right l (.inl k)) * X (.inl k) + ∑ i, C (S.right l (.inr i)) * mvPolynomialPolynomial_4 S ξ i

private def matrixCard (c : ℕ) : InrInlCarrier r a ξ → MvPolynomial (Fin s ⊕ InrInlCarrier r a ξ) ℤ
  | .inl i => mvPolynomialInProof_602 S ξ i
  | .inr (.inl _) => X (.inr (.inr (.inl ()))) - C 2
  | .inr (.inr k) => C (S.scale ^ c) * X (.inr (.inr (.inr k))) - aeval (mvPolynomialInProof_343 S ξ)
                       (PderivXSubstitutionTheory.evalDistinct_2 S.scale c (ξ k.1))

private def valuationIdentity_4 : Fin s ⊕ InrInlCarrier r a ξ → ℚ
  | .inl j => S.imLmEqReLm j
  | .inr (.inl i) => mvPolynomialIteratedPreimage S i + shift S i
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr k)) => aeval a (ξ k.1)

private def tangentImpl (w : Fin s → Fin r → ℚ) (j : Fin s) : Fin s ⊕ InrInlCarrier r a ξ → ℚ
  | .inl l => if j = l then 1 else 0
  | .inr (.inl i) => w j i
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr k)) => ∑ l, aeval a (pderiv l (ξ k.1)) * inlInr_33 S w j l

private def valuationIdentity_5 (i : Fin r) : ℚ := (S.eqn i).sum fun k P =>
    aeval S.imLmEqReLm P * (k * mvPolynomialIteratedPreimage S i ^ (k - 1))

private theorem valuationIdentityEqEqn (i : Fin r) :
    valuationIdentity_5 S i = (S.eqn i).derivative.eval₂ (aeval S.imLmEqReLm).toRingHom (mvPolynomialIteratedPreimage S i) := by
  rw [Polynomial.derivative_apply, Polynomial.sum_def, Polynomial.eval₂_finsetSum, valuationIdentity_5,
      Polynomial.sum_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, map_natCast]
  simp
  ring

private theorem sumIdentity_109 (l : Fin d) :
    ∑ m, (S.right l m : ℚ) * ∑ l', (S.left m l' : ℚ) * a l' = a l := by
  have h1 : ∀ l', ∑ m, (S.right l m : ℚ) * S.left m l' = if l = l' then 1 else 0 := by
    intro l'
    have h := congrFun (congrFun S.inv.2.1 l) l'
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    split_ifs at h ⊢ <;> exact_mod_cast h
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, h1]
  simp

private theorem aevalIdentity_298 (i : Fin r) : aeval (valuationIdentity_4 S ξ) (mvPolynomialPolynomial_4 S ξ i) = mvPolynomialIteratedPreimage S i := by
  simp [mvPolynomialPolynomial_4, valuationIdentity_4]

private theorem aevalIdentity_295 (P : MvPolynomial (Fin s) ℤ) :
    aeval (valuationIdentity_4 S ξ) (rename Sum.inl P) = aeval S.imLmEqReLm P := by
  rw [aeval_rename]
  rfl

private theorem aevalEqScale (l : Fin d) : aeval (valuationIdentity_4 S ξ) (mvPolynomialInProof_343 S ξ l) = S.scale * a l := by
  rw [← sumIdentity_109 S l, Fintype.sum_sum_type]
  simp only [mvPolynomialInProof_343, map_add, map_sum, map_mul, map_intCast, aeval_X, aevalIdentity_298,
    eq_intCast, valuationIdentity_4, SharpInequalityReduction.MvPolynomialSmallAevalIsLeftData.imLmEqReLm, mvPolynomialIteratedPreimage, mul_add, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ => ?_ <;> ring

private theorem aevalEqZero_65 (i : Fin r) : aeval (valuationIdentity_4 S ξ) (mvPolynomialInProof_602 S ξ i) = 0 := by
  have h := (S.eqnMonic i).2.2
  rw [Polynomial.eval₂_eq_sum] at h
  simp only [mvPolynomialInProof_602, Polynomial.sum_def, map_sum, map_mul, map_pow, aevalIdentity_295,
      aevalIdentity_298]
  exact h

private theorem valuationIdentityEqEqn_2 (v : Fin s ⊕ InrInlCarrier r a ξ → ℚ) (i : Fin r) :
    endMvPolynomial_2 (valuationIdentity_4 S ξ) v (mvPolynomialInProof_602 S ξ i) =
      (S.eqn i).sum (fun k P => (∑ l, aeval S.imLmEqReLm (pderiv l P) * v (.inl l)) * mvPolynomialIteratedPreimage S
        i ^ k) + valuationIdentity_5 S i * v (.inr (.inl i)) := by
  have hr : ∀ P : MvPolynomial (Fin s) ℤ,
      endMvPolynomial_2 (valuationIdentity_4 S ξ) v (rename Sum.inl P) = ∑ l,
          aeval S.imLmEqReLm (pderiv l P) * v (.inl l) := by
    intro P
    have he : rename Sum.inl P = aeval (fun m =>
        (X (Sum.inl m) : MvPolynomial (Fin s ⊕ InrInlCarrier r a ξ) ℤ)) P := by
      induction P using MvPolynomial.induction_on with
      | C z => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p m h => simp only [map_mul, rename_X, aeval_X, h]
    rw [he]
    have hp : (fun m => valuationIdentity_4 S ξ (Sum.inl m)) = S.imLmEqReLm := funext fun _ => rfl
    rw [aevalIdentity_144]
    simp only [aeval_X, mvPolynomialIdentity_77, hp]
  have hs : endMvPolynomial_2 (valuationIdentity_4 S ξ) v (mvPolynomialPolynomial_4 S ξ i) = v (.inr (.inl i)) := by
    rw [mvPolynomialPolynomial_4, subIdentity_34, mvPolynomialIdentity_77, mvPolynomialEqZero_13, sub_zero]
  simp only [mvPolynomialInProof_602, valuationIdentity_5, Polynomial.sum_def, sumIdentity_144, mulEqAeval, powEqAeval, hr, hs,
    map_pow, aevalIdentity_295, aevalIdentity_298, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc]
  ring

private theorem valuationIdentityEqScale_2 (v : Fin s ⊕ InrInlCarrier r a ξ → ℚ) (l : Fin d) :
    endMvPolynomial_2 (valuationIdentity_4 S ξ) v (mvPolynomialInProof_343 S ξ l) =
      ∑ k, (S.scale : ℚ) * S.right l (.inl k) * v (.inl k) + ∑ i,
          (S.right l (.inr i) : ℚ) * v (.inr (.inl i)) := by
  simp only [mvPolynomialInProof_343, mvPolynomialPolynomial_4, addIdentity_149, sumIdentity_144, mulIdentity_291, subIdentity_34, mvPolynomialIdentity_77,
    mvPolynomialEqZero_13, sub_zero]
  push_cast
  rfl

private theorem aevalEqZero_44 {c : ℕ} (hξ : ∀ i, (ξ i).totalDegree ≤ c) (i : InrInlCarrier r a ξ) :
    aeval (valuationIdentity_4 S ξ) (matrixCard S ξ c i) = 0 := by
  rcases i with i | _ | k
  · exact aevalEqZero_65 S ξ i
  · simp [matrixCard, valuationIdentity_4]
  · simp only [matrixCard, map_sub, map_mul, aeval_C, aeval_X, aevalIdentity_15, aevalEqScale, valuationIdentity_4]
    rw [show (fun l => (S.scale : ℚ) * a l) = fun l => algebraMap ℤ ℚ S.scale * a l from rfl,
      aevalEqAlgebraMap_5 _ (hξ k.1)]
    simp

private theorem valuationIdentityEqScale (c : ℕ) (v : Fin s ⊕ InrInlCarrier r a ξ → ℚ) (k : AevalCarrier a ξ) :
    endMvPolynomial_2 (valuationIdentity_4 S ξ) v (matrixCard S ξ c (.inr (.inr k))) =
      (S.scale : ℚ) ^ c * v (.inr (.inr (.inr k))) - ∑ l, aeval (fun m => (S.scale : ℚ) * a m)
        (pderiv l (PderivXSubstitutionTheory.evalDistinct_2 S.scale c (ξ k.1))) * endMvPolynomial_2 (valuationIdentity_4 S ξ) v (mvPolynomialInProof_343 S
            ξ l) := by
  simp only [matrixCard, subIdentity_34, mulIdentity_291, mvPolynomialIdentity_77, aevalIdentity_144, aevalEqScale]
  push_cast
  rfl

private theorem valuationIdentityEqScale_3 (w : Fin s → Fin r → ℚ) (hq : S.scale ≠ 0) (j : Fin s)
    (l : Fin d) :
    endMvPolynomial_2 (valuationIdentity_4 S ξ) (tangentImpl S ξ w j) (mvPolynomialInProof_343 S ξ l) = S.scale * inlInr_33 S w j l := by
  rw [valuationIdentityEqScale_2]
  simp only [tangentImpl, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    inlInr_33, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (S.scale : ℚ) ≠ 0 := by exact_mod_cast hq
  field_simp

private theorem valuationIdentityEqZero_20 {c : ℕ} (w : Fin s → Fin r → ℚ) (hS : LocLocalTensorTensorData S w)
    (hq : S.scale ≠ 0)
    (hξ : ∀ i, (ξ i).totalDegree ≤ c) (j : Fin s) (i : InrInlCarrier r a ξ) :
    endMvPolynomial_2 (valuationIdentity_4 S ξ) (tangentImpl S ξ w j) (matrixCard S ξ c i) = 0 := by
  rcases i with i | _ | k
  · rw [matrixCard, valuationIdentityEqEqn_2, valuationIdentityEqEqn]
    simp only [tangentImpl, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [add_comm]
    exact (hS i).2 j
  · rw [matrixCard, subIdentity_34, mvPolynomialIdentity_77, mvPolynomialEqZero_13]
    simp [tangentImpl]
  · rw [valuationIdentityEqScale]
    simp only [valuationIdentityEqScale_3 S ξ w hq]
    rw [aevalIdentity_120 _ (hξ k.1)]
    simp [tangentImpl]

private theorem aevalEqValuationIdentity (c : ℕ) (i j : InrInlCarrier r a ξ) :
    aeval (valuationIdentity_4 S ξ) (pderiv (.inr j) (matrixCard S ξ c i)) =
      endMvPolynomial_2 (valuationIdentity_4 S ξ) (fun l => if l = .inr j then 1 else 0) (matrixCard S ξ c i) :=
  (aevalIdentity_148 _ _ _).symm

private theorem aevalNeZero_23 (c : ℕ) (w : Fin s → Fin r → ℚ) (hS : LocLocalTensorTensorData S w)
    (hq : S.scale ≠ 0) :
    aeval (valuationIdentity_4 S ξ) (NumberFieldAbc.GrowthSteps.matrixDependent (matrixCard S ξ c)) ≠ 0 := by
  rw [NumberFieldAbc.GrowthSteps.matrixDependent, AlgHom.map_det]
  set M := (aeval (valuationIdentity_4 S ξ)).mapMatrix
      (Matrix.of fun i j => pderiv (.inr j) (matrixCard S ξ c i)) with hMdefImpl
  have hM : ∀ i j, M i j = endMvPolynomial_2 (valuationIdentity_4 S ξ) (fun l => if l = .inr j then 1 else 0)
      (matrixCard S ξ c i) := by
    intro i j
    rw [hMdefImpl, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aevalEqValuationIdentity]
  have h12 : M.toBlocks₁₂ = 0 := by
    ext i j
    simp [Matrix.toBlocks₁₂, hM, matrixCard, valuationIdentityEqEqn_2, Polynomial.sum_def]
  have h11Impl : M.toBlocks₁₁ = Matrix.diagonal (valuationIdentity_5 S) := by
    ext i j
    simp [Matrix.toBlocks₁₁, hM, matrixCard, valuationIdentityEqEqn_2, Polynomial.sum_def,
        Matrix.diagonal_apply]
  have hToBlocksIdentity : M.toBlocks₂₂.toBlocks₁₂ = 0 := by
    ext i j
    simp only [Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.of_apply, hM, matrixCard, subIdentity_34,
      mvPolynomialIdentity_77, mvPolynomialEqZero_13]
    simp
  have hToBlocksIdentity_4 : M.toBlocks₂₂.toBlocks₁₁ = 1 := by
    ext i j
    simp only [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.of_apply, hM, matrixCard, subIdentity_34,
      mvPolynomialIdentity_77, mvPolynomialEqZero_13]
    simp
  have hValueEqZero_50 : M.toBlocks₂₂.toBlocks₂₂ = Matrix.diagonal fun _ => (S.scale : ℚ) ^ c := by
    ext i j
    simp only [Matrix.toBlocks₂₂, Matrix.of_apply, hM, valuationIdentityEqScale, valuationIdentityEqScale_2]
    simp [Matrix.diagonal_apply]
  rw [← Matrix.fromBlocks_toBlocks M, h12, Matrix.det_fromBlocks_zero₁₂, h11Impl, Matrix.det_diagonal,
    ← Matrix.fromBlocks_toBlocks M.toBlocks₂₂, hToBlocksIdentity, Matrix.det_fromBlocks_zero₁₂, hToBlocksIdentity_4, hValueEqZero_50,
    Matrix.det_one, Matrix.det_diagonal, one_mul]
  have hq' : (S.scale : ℚ) ≠ 0 := by exact_mod_cast hq
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
      (Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ hq')
  rw [valuationIdentityEqEqn]
  exact (hS i).1

private theorem shiftLeOne_2 (i : Fin r) : (shift S i).natAbs ≤ 1 := by
  unfold shift
  split_ifs <;> simp

private theorem totalDegreeLeSupportCoeff_5 (i : Fin r) : (mvPolynomialPolynomial_4 S ξ i).totalDegree ≤ 1 ∧
    ExplicitBounds.supportCoeff (mvPolynomialPolynomial_4 S ξ i) ≤ 2 := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (by rw [totalDegree_C]; omega)),
    (subLeAdd_3 _ _).trans ?_⟩
  rw [mvPolynomialEqNatAbs_2, mvPolynomialEqOne_4]
  have := shiftLeOne_2 S i
  omega

private theorem mvPolynomialLeSupportCoeff_4 (hY : 2 ≤ Y) (i : Fin r) :
    (mvPolynomialInProof_602 S ξ i).totalDegree ≤ 2 * b ∧ ExplicitBounds.supportCoeff (mvPolynomialInProof_602 S ξ i) ≤ Y ^ (3 * b) := by
  have hspImpl := (S.eqnMonic i).2.1
  have hk : ∀ k ∈ (S.eqn i).support, k ≤ b :=
      fun k hk => (Polynomial.le_natDegree_of_mem_supp k hk).trans hspImpl.1
  have hsh := totalDegreeLeSupportCoeff_5 S ξ i
  rw [mvPolynomialInProof_602, Polynomial.sum_def]
  constructor
  · refine totalDegreeLeB _ _ fun k hk' => (totalDegree_mul _ _).trans ?_
    have h1 := (totalDegree_rename_le (Sum.inl : Fin s → Fin s ⊕ InrInlCarrier r a ξ)
        ((S.eqn i).coeff k)).trans (hspImpl.2 k).1
    have h2 := (totalDegree_pow (mvPolynomialPolynomial_4 S ξ i) k).trans (Nat.mul_le_mul_left k hsh.1)
    have := hk k hk'
    omega
  · have hcard : (S.eqn i).support.card ≤ b + 1 :=
      (Finset.card_le_card Polynomial.supp_subset_range_natDegree_succ).trans (by simp [hspImpl.1])
    refine (sumLeCard_14 _ _ (B := Y ^ b * Y ^ b) fun k hk' => ?_).trans ?_
    · refine (ExplicitBounds.supportCoeffBound_2 _ _).trans (Nat.mul_le_mul ?_ ?_)
      · rw [renameIdentity_3 Sum.inl_injective]
        exact (hspImpl.2 k).2
      · exact (ExplicitBounds.supportCoeffBound_7 _ _).trans ((Nat.pow_le_pow_left (hsh.2.trans hY) k).trans
          (Nat.pow_le_pow_right (by omega) (hk k hk')))
    · have hb : b + 1 ≤ Y ^ b := Nat.succ_le_of_lt
          (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hY b))
      calc _ ≤ Y ^ b * (Y ^ b * Y ^ b) := Nat.mul_le_mul_right _ (hcard.trans hb)
        _ = Y ^ (3 * b) := by ring

private theorem mvPolynomialLeSupportCoeff_5 (hY : 2 ≤ Y) (hd : s + r = d) (hb : d ≤ b) (l : Fin d) :
    (mvPolynomialInProof_343 S ξ l).totalDegree ≤ 1 ∧ ExplicitBounds.supportCoeff (mvPolynomialInProof_343 S ξ l) ≤ Y ^ (3 * b + 1) := by
  have hq := S.hScaleDistinct.2
  have hR := S.inv.2.2.2
  have hYbEqLam : 1 ≤ Y ^ b := Nat.one_le_pow _ _ (by omega)
  constructor
  · refine (totalDegree_add _ _).trans (max_le
      (totalDegreeLeB _ _ fun k _ => mvPolynomialLeOne_5 _ _)
      (totalDegreeLeB _ _ fun i _ => (totalDegree_mul _ _).trans ?_))
    rw [totalDegree_C, zero_add]
    exact (totalDegreeLeSupportCoeff_5 S ξ i).1
  · have h1 : ExplicitBounds.supportCoeff (∑ k, C (S.scale * S.right l (.inl k)) * X (.inl k) :
        MvPolynomial (Fin s ⊕ InrInlCarrier r a ξ) ℤ) ≤ s * (2 * (Y ^ b * Y ^ b)) := by
      refine (sumLeCard_14 _ _ (B := 2 * (Y ^ b * Y ^ b)) fun k _ => ?_).trans (by simp)
      rw [mvPolynomialLeNatAbs, Int.natAbs_mul]
      have := hR l (.inl k)
      nlinarith [Nat.mul_le_mul hq this]
    have h2 : ExplicitBounds.supportCoeff (∑ i, C (S.right l (.inr i)) * mvPolynomialPolynomial_4 S ξ i) ≤ r * (2 * (Y ^ b * Y ^
        b)) := by
      refine (sumLeCard_14 _ _ (B := 2 * (Y ^ b * Y ^ b)) fun i _ => ?_).trans (by simp)
      refine (ExplicitBounds.supportCoeffBound_2 _ _).trans ?_
      rw [mvPolynomialEqNatAbs_2]
      have h3 := (totalDegreeLeSupportCoeff_5 S ξ i).2
      have h4 := hR l (.inr i)
      nlinarith [Nat.mul_le_mul h4 h3]
    refine (ExplicitBounds.supportCoeffBound_3 _ _).trans ?_
    have hDistBound_10 : d ≤ Y ^ b := hb.trans (ExplicitBounds.bLePow_4 hY b)
    calc _ ≤ s * (2 * (Y ^ b * Y ^ b)) + r * (2 * (Y ^ b * Y ^ b)) := add_le_add h1 h2
      _ = d * (2 * (Y ^ b * Y ^ b)) := by rw [← hd]; ring
      _ ≤ Y ^ b * (Y * (Y ^ b * Y ^ b)) := Nat.mul_le_mul hDistBound_10 (Nat.mul_le_mul_right _ hY)
      _ = Y ^ (3 * b + 1) := by ring

private theorem aevalLeSupportCoeff_2 (hY : 2 ≤ Y) (hd : s + r = d) (hb : d ≤ b) {c : ℕ}
    (P : MvPolynomial (Fin d) ℤ)
    (hP : SharpInequalityReduction.MatrixDerivationCondition 2 c P) :
    (aeval (mvPolynomialInProof_343 S ξ) (PderivXSubstitutionTheory.evalDistinct_2 S.scale c P)).totalDegree ≤ c ∧
      ExplicitBounds.supportCoeff (aeval (mvPolynomialInProof_343 S ξ) (PderivXSubstitutionTheory.evalDistinct_2 S.scale c P)) ≤ Y ^ (c + b * c + (3
          * b + 1) * c) := by
  have hq := S.hScaleDistinct.2
  have hYbEqLam : 1 ≤ Y ^ b := Nat.one_le_pow _ _ (by omega)
  have hL : ∀ l, SharpInequalityReduction.MatrixDerivationCondition (Y ^ (3 * b + 1)) 1 (mvPolynomialInProof_343 S ξ l) := fun l => by
    have := mvPolynomialLeSupportCoeff_5 S ξ hY hd hb l
    exact ⟨this.1, by rw [pow_one]; exact this.2⟩
  have hm : ∀ m ∈ P.support, (m.sum fun _ e => e) ≤ c := fun m hm => (le_totalDegree hm).trans hP.1
  simp only [PderivXSubstitutionTheory.evalDistinct_2, map_sum]
  constructor
  · exact totalDegreeLeB _ _ fun m hm' =>
        (SharpInequalityReduction.aevalLeSum _ hL m _).1.trans ((one_mul _).le.trans (hm m hm'))
  · refine (ExplicitBounds.supportCoeffBound _ _).trans ?_
    calc _ ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * (Y ^ (b * c) * Y ^ ((3 * b + 1) * c)) :=
          Finset.sum_le_sum fun m hm' => by
            refine (SharpInequalityReduction.aevalLeSum _ hL m _).2.trans ?_
            rw [Int.natAbs_mul, Int.natAbs_pow, mul_assoc]
            refine Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ ?_)
            · calc S.scale.natAbs ^ (c - m.sum fun _ e => e) ≤ (Y ^ b) ^ (c - m.sum fun _ e => e) :=
                    Nat.pow_le_pow_left hq _
                _ ≤ (Y ^ b) ^ c := Nat.pow_le_pow_right hYbEqLam (Nat.sub_le _ _)
                _ = Y ^ (b * c) := (pow_mul _ _ _).symm
            · rw [one_mul, ← pow_mul]
              exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (hm m hm'))
      _ = ExplicitBounds.supportCoeff P * (Y ^ (b * c) * Y ^ ((3 * b + 1) * c)) := by rw [ExplicitBounds.supportCoeff, Finset.sum_mul]
      _ ≤ Y ^ c * (Y ^ (b * c) * Y ^ ((3 * b + 1) * c)) :=
          Nat.mul_le_mul_right _ (hP.2.trans (Nat.pow_le_pow_left hY c))
      _ = Y ^ (c + b * c + (3 * b + 1) * c) := by ring

private theorem matrixCard_6 (hY : 2 ≤ Y) (hd : s + r = d) (hb : d ≤ b) {c : ℕ}
    (hξ : ∀ i, SharpInequalityReduction.MatrixDerivationCondition 2 c (ξ i))
    (i : InrInlCarrier r a ξ) : SharpInequalityReduction.MatrixDerivationCondition Y (4 * (c + 1) * (b + 1)) (matrixCard S ξ c i) := by
  have hT : ∀ {e : ℕ}, e ≤ 4 * (c + 1) * (b + 1) → Y ^ e ≤ Y ^ (4 * (c + 1) * (b + 1)) :=
    fun h => Nat.pow_le_pow_right (by omega) h
  rcases i with i | _ | k
  · have h := mvPolynomialLeSupportCoeff_4 S ξ hY i
    exact ⟨h.1.trans (by nlinarith), h.2.trans (hT (by nlinarith))⟩
  · refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by nlinarith))
      (by rw [totalDegree_C]; omega)), (subLeAdd_3 _ _).trans ?_⟩
    rw [mvPolynomialEqNatAbs_2, mvPolynomialEqOne_4]
    refine le_trans ?_ (hT (e := 2) (by nlinarith))
    have : (2 : ℤ).natAbs = 2 := rfl
    rw [this]
    nlinarith
  · have h := aevalLeSupportCoeff_2 S ξ hY hd hb _ (hξ k.1)
    have hq := S.hScaleDistinct.2
    refine ⟨(totalDegree_sub _ _).trans (max_le ((mvPolynomialLeOne_5 _ _).trans (by nlinarith))
      (h.1.trans (by nlinarith))), (subLeAdd_3 _ _).trans ?_⟩
    rw [mvPolynomialLeNatAbs, Int.natAbs_pow]
    set E := c + b * c + (3 * b + 1) * c
    have h1 : S.scale.natAbs ^ c ≤ Y ^ E := (Nat.pow_le_pow_left hq c).trans (by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by simp only [E]; nlinarith))
    calc _ ≤ Y ^ E + Y ^ E := add_le_add h1 h.2
      _ ≤ Y ^ (E + 1) := by rw [pow_succ]; nlinarith
      _ ≤ _ := hT (by simp only [E]; nlinarith)

private theorem valuationIdentityNeZero (hc : ∀ i, S.imLmEqReLm i ≠ 0) (l : Fin s ⊕ InrInlCarrier r a ξ) :
    valuationIdentity_4 S ξ l ≠ 0 := by
  rcases l with j | i | _ | k
  · exact hc j
  · simp only [valuationIdentity_4, shift]
    split_ifs with h <;> simp [h]
  · simp [valuationIdentity_4]
  · exact k.2

private theorem totalDegreeEqAeval_7 (hY : 2 ≤ Y) (hb : d ≤ b) {c : ℕ} (hξ : ∀ i, SharpInequalityReduction.MatrixDerivationCondition 2 c (ξ i))
    (l : Fin s ⊕ InrInlCarrier r a ξ) :
    ∃ P : MvPolynomial (Fin d) ℤ, P.totalDegree ≤ c + 1 ∧ ExplicitBounds.supportCoeff P ≤ Y ^ (c + 3 * b + 1) ∧
      valuationIdentity_4 S ξ l = aeval a P := by
  have hL := S.inv.2.2.1
  have hq := S.hScaleDistinct.2
  have hDistBound_10 : d ≤ Y ^ b := hb.trans (ExplicitBounds.bLePow_4 hY b)
  have hYbEqLam : 1 ≤ Y ^ b := Nat.one_le_pow _ _ (by omega)
  have hmono : ∀ {e : ℕ}, e ≤ c + 3 * b + 1 → Y ^ e ≤ Y ^ (c + 3 * b + 1) :=
    fun h => Nat.pow_le_pow_right (by omega) h
  rcases l with j | i | _ | k
  · refine ⟨∑ l, C (S.left (.inl j) l) * X l,
      totalDegreeLeB _ _ fun l _ => (mvPolynomialLeOne_5 _ _).trans (by omega), ?_, ?_⟩
    · refine (sumLeCard_14 _ _ (B := Y ^ b)
          fun l _ => by rw [mvPolynomialLeNatAbs]; exact hL _ _).trans ?_
      simp only [Finset.card_univ, Fintype.card_fin]
      calc d * Y ^ b ≤ Y ^ b * Y ^ b := Nat.mul_le_mul_right _ hDistBound_10
        _ = Y ^ (2 * b) := by ring
        _ ≤ _ := hmono (by omega)
    · simp [valuationIdentity_4, SharpInequalityReduction.MvPolynomialSmallAevalIsLeftData.imLmEqReLm]
  · refine ⟨∑ l, C (S.scale * S.left (.inr i) l) * X l + C (shift S i), ?_, ?_, ?_⟩
    · exact (totalDegree_add _ _).trans (max_le (totalDegreeLeB _ _ fun l _ =>
        (mvPolynomialLeOne_5 _ _).trans (by omega)) (by rw [totalDegree_C]; omega))
    · refine (ExplicitBounds.supportCoeffBound_3 _ _).trans ?_
      rw [mvPolynomialEqNatAbs_2]
      have h1 : ExplicitBounds.supportCoeff (∑ l, C (S.scale * S.left (.inr i) l) * X l : MvPolynomial (Fin d) ℤ) ≤
          d * (Y ^ b * Y ^ b) := by
        refine (sumLeCard_14 _ _ (B := Y ^ b * Y ^ b) fun l _ => ?_).trans (by simp)
        rw [mvPolynomialLeNatAbs, Int.natAbs_mul]
        exact Nat.mul_le_mul hq (hL _ _)
      have h2 := shiftLeOne_2 S i
      have h3 : d * (Y ^ b * Y ^ b) ≤ Y ^ b * (Y ^ b * Y ^ b) := Nat.mul_le_mul_right _ hDistBound_10
      have h4 : 1 ≤ Y ^ b * (Y ^ b * Y ^ b) := Nat.one_le_iff_ne_zero.2 (by positivity)
      calc _ ≤ Y ^ b * (Y ^ b * Y ^ b) + Y ^ b * (Y ^ b * Y ^ b) := by omega
        _ ≤ Y * (Y ^ b * (Y ^ b * Y ^ b)) := by nlinarith
        _ = Y ^ (3 * b + 1) := by ring
        _ ≤ _ := hmono (by omega)
    · simp [valuationIdentity_4, mvPolynomialIteratedPreimage, Finset.mul_sum, mul_assoc]
  · refine ⟨C 2, by rw [totalDegree_C]; omega, ?_, by simp [valuationIdentity_4]⟩
    rw [mvPolynomialEqNatAbs_2]
    calc (2 : ℤ).natAbs = 2 := rfl
      _ ≤ Y := hY
      _ = Y ^ 1 := (pow_one Y).symm
      _ ≤ _ := hmono (by omega)
  · exact ⟨ξ k.1, (hξ k.1).1.trans (by omega),
      (hξ k.1).2.trans ((Nat.pow_le_pow_left hY c).trans (hmono (by omega))), rfl⟩

end System

theorem totalDegreeCard : NumberFieldMatrixCondition_6 := by
  intro Y b c s r d N a S w ξ hY hd hb hS hξ hc
  have hq := S.hScaleDistinct.1
  have hdegImpl : ∀ i, (ξ i).totalDegree ≤ c := fun i => (hξ i).1
  let e : InrInlCarrier r a ξ ≃ Fin (Fintype.card (InrInlCarrier r a ξ)) := Fintype.equivFin _
  let σ : Fin s ⊕ InrInlCarrier r a ξ ≃ Fin s ⊕ Fin (Fintype.card (InrInlCarrier r a ξ)) :=
      Equiv.sumCongr (Equiv.refl _) e
  have hσ : (valuationIdentity_4 S ξ ∘ σ.symm) ∘ σ = valuationIdentity_4 S ξ := funext fun u => by simp
  refine ⟨Fintype.card (InrInlCarrier r a ξ), fun i => rename σ (matrixCard S ξ c (e.symm i)),
    valuationIdentity_4 S ξ ∘ σ.symm, Matrix.of fun j u => tangentImpl S ξ w j (σ.symm u), fun k =>
    σ (.inr (.inr (.inr k))), Fintype.card_pos_iff.2 ⟨.inr (.inl ())⟩, ?_, fun i => ⟨?_, ?_⟩, ?_,
    fun l => valuationIdentityNeZero S ξ hc _,
    ⟨fun j u => by simp [σ, tangentImpl], fun j i => ?_⟩, fun i => by simp [σ, valuationIdentity_4],
    fun k => ⟨by simp [σ, valuationIdentity_4], fun j => by simp [σ, tangentImpl]⟩, fun l =>
        totalDegreeEqAeval_7 S ξ hY hb hξ (σ.symm l)⟩
  · have := Fintype.card_subtype_le (fun i : Fin N => aeval a (ξ i) ≠ 0)
    simp only [InrInlCarrier, AevalCarrier, Fintype.card_sum, Fintype.card_unit,
        Fintype.card_fin] at this ⊢
    omega
  · have h := matrixCard_6 S ξ hY hd hb hξ (e.symm i)
    exact ⟨(totalDegree_rename_le _ _).trans h.1, (renameIdentity_3 σ.injective _).le.trans h.2⟩
  · rw [aeval_rename, hσ]
    exact aevalEqZero_44 S ξ hdegImpl (e.symm i)
  · have key : aeval (valuationIdentity_4 S ξ ∘ σ.symm)
        (NumberFieldAbc.GrowthSteps.matrixDependent fun i => rename σ (matrixCard S ξ c (e.symm i))) =
            aeval (valuationIdentity_4 S ξ) (NumberFieldAbc.GrowthSteps.matrixDependent (matrixCard S ξ c)) := by
      rw [NumberFieldAbc.GrowthSteps.matrixDependent, NumberFieldAbc.GrowthSteps.matrixDependent, AlgHom.map_det,
        AlgHom.map_det, ← Matrix.det_submatrix_equiv_self e.symm]
      congr 1
      ext i j
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply]
      have : (Sum.inr j : Fin s ⊕ Fin (Fintype.card (InrInlCarrier r a ξ))) = σ (.inr (e.symm j)) := by
        simp [σ]
      rw [this, pderiv_rename σ.injective, aeval_rename, hσ]
    rw [key]
    exact aevalNeZero_23 S ξ c w hS hq
  · rw [← Equiv.sum_comp σ]
    simp only [pderiv_rename σ.injective, aeval_rename, hσ, Matrix.of_apply, Equiv.symm_apply_apply]
    exact valuationIdentityEqZero_20 S ξ w hS hq hdegImpl j (e.symm i)

end ExplicitBounds.NumberFieldAbc.FinalStage

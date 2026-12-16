import P.AbcPolynomialMethod.FinalStage.AbcStatementTowerCondition

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.FinalStage
namespace EqnDerivativeCondition
open Polynomial

section PairAnalyticOnNhdCondition
variable {A : Type*} [CommRing A]

theorem coeffIdentity_29 (p : A[X]) (a : A) (k : ℕ) : (p.comp (C a * X)).coeff k =
    p.coeff k * a ^ k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, hp, hq, coeff_add, add_mul]
  | monomial n u =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : k = n
    · subst h; simp
    · simp [h, Ne.symm h]

def tendstoDistinct (p : A[X]) (m c c' : ℕ) : A[X] :=
  ∑ k ∈ Finset.range (m + 1),
    monomial k (if k = m then 1 else p.coeff k * ((c ^ (m - 1 - k) * c' ^ (m - k) : ℕ) : A))

theorem tendstoDistinctEqCoeff (p : A[X]) (m c c' k : ℕ) : (tendstoDistinct p m c c').coeff k =
    if k ≤ m then (if k = m then 1 else p.coeff k * ((c ^ (m - 1 - k) * c' ^ (m - k) : ℕ) : A))
        else 0 := by
  simp only [tendstoDistinct, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq' (Finset.range (m + 1)) k]
  simp [Finset.mem_range]

theorem tendstoDistinctLeM (p : A[X]) (m c c' : ℕ) : (tendstoDistinct p m c c').natDegree ≤ m :=
  natDegree_le_iff_coeff_eq_zero.2 fun k hk => by rw [tendstoDistinctEqCoeff, ite_eq_right (by omega)]

theorem tendstoDistinctMonic (p : A[X]) (m c c' : ℕ) : (tendstoDistinct p m c c').Monic :=
  monic_of_natDegree_le_of_coeff_eq_one m (tendstoDistinctLeM p m c c') (by simp [tendstoDistinctEqCoeff])

theorem tendstoDistinctEqPow (p : A[X]) {m c c' : ℕ} (hm : 1 ≤ m) (hc : p.coeff m = c)
    (hp : p.natDegree ≤ m) :
    (tendstoDistinct p m c c').comp (C ((c * c' : ℕ) : A) * X) =
        C ((c ^ (m - 1) * c' ^ m : ℕ) : A) * p := by
  ext k
  rw [coeffIdentity_29, tendstoDistinctEqCoeff, coeff_C_mul]
  rcases lt_trichotomy k m with h | rfl | h
  · obtain ⟨j, rfl⟩ : ∃ j, m = k + 1 + j := ⟨m - k - 1, by omega⟩
    rw [ite_eq_left h.le, ite_eq_right h.ne, show k + 1 + j - 1 - k =
        j by omega, show k + 1 + j - k = j + 1 by omega,
      show k + 1 + j - 1 = k + j by omega]
    push_cast; ring
  · simp only [le_refl, ite_true, hc]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; push_cast; ring
  · rw [ite_eq_right (by omega), coeff_eq_zero_of_natDegree_lt (hp.trans_lt h)]; simp

end PairAnalyticOnNhdCondition

section Order
variable {K : Type*} [Field K]

def taylorNatTrailingDegree (g : K[X]) (z : K) : ℕ := (taylor z g).natTrailingDegree

theorem oneBound_149 {g : K[X]} {z : K} (hg : g ≠ 0) (hz : g.eval z = 0) : 1 ≤
    taylorNatTrailingDegree g z := by
  by_contra h
  have h0 : taylorNatTrailingDegree g z = 0 := by omega
  have : (taylor z g).trailingCoeff = 0 := by
    rw [trailingCoeff, ← taylorNatTrailingDegree, h0, taylor_coeff_zero, hz]
  exact hg ((taylor_eq_zero z g).1 (trailingCoeff_eq_zero.1 this))

theorem natDegreeBound_15 (g : K[X]) (z : K) : taylorNatTrailingDegree g z ≤ g.natDegree :=
  (natTrailingDegree_le_natDegree _).trans (natDegree_taylor g z).le

theorem hasseDerivEqZero_2 (g : K[X]) (z : K) (hg : g ≠ 0) (hz : g.eval z = 0) :
    (hasseDeriv (taylorNatTrailingDegree g z - 1) g).eval z = 0 := by
  rw [← taylor_coeff]
  exact coeff_eq_zero_of_lt_natTrailingDegree
      (by have := oneBound_149 hg hz; unfold taylorNatTrailingDegree at this ⊢; omega)

theorem derivativeNeZero_8 [CharZero K] (g : K[X]) (z : K) (hg : g ≠ 0)
    (hz : g.eval z = 0) :
    (derivative (hasseDeriv (taylorNatTrailingDegree g z - 1) g)).eval z ≠ 0 := by
  have h1 := oneBound_149 hg hz
  have hcomp := congrArg (fun L => L g) (hasseDeriv_comp (R := K) 1 (taylorNatTrailingDegree g z - 1))
  simp only [LinearMap.comp_apply, hasseDeriv_one, LinearMap.smul_apply] at hcomp
  rw [hcomp, show 1 + (taylorNatTrailingDegree g z - 1) = taylorNatTrailingDegree g z by omega, Nat.choose_one_right, eval_smul,
    ← taylor_coeff, nsmul_eq_mul]
  refine mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) ?_
  have : (taylor z g).trailingCoeff ≠ 0 :=
      fun h => hg ((taylor_eq_zero z g).1 (trailingCoeff_eq_zero.1 h))
  exact this

end Order

section PairFilterLogUpdateCommData
variable {σ : Type}

theorem supportCoeffLeNatAbs_6 (n : ℤ) (P : MvPolynomial σ ℤ) : ExplicitBounds.supportCoeff (MvPolynomial.C n * P) ≤
    n.natAbs * ExplicitBounds.supportCoeff P := by
  unfold ExplicitBounds.supportCoeff
  rw [Finset.mul_sum]
  calc ∑ u ∈ (MvPolynomial.C n * P).support, ((MvPolynomial.C n * P).coeff u).natAbs
      ≤ ∑ u ∈ P.support, ((MvPolynomial.C n * P).coeff u).natAbs := by
        refine Finset.sum_le_sum_of_subset fun u hu => ?_
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hu
        exact MvPolynomial.mem_support_iff.2 (right_ne_zero_of_mul hu)
    _ = _ := Finset.sum_congr rfl fun u _ => by rw [MvPolynomial.coeff_C_mul, Int.natAbs_mul]

theorem mvPolynomialInProof_645 {X b B : ℕ} (n : ℤ) (P : MvPolynomial σ ℤ) (hP : SharpInequalityReduction.MatrixDerivationCondition X b P) (hb : b
    ≤ B)
    (hn : n.natAbs * X ^ b ≤ X ^ B) : SharpInequalityReduction.MatrixDerivationCondition X B (MvPolynomial.C n * P) :=
  ⟨(MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hP.1.trans hb),
    (supportCoeffLeNatAbs_6 n P).trans ((Nat.mul_le_mul_left _ hP.2).trans hn)⟩

theorem mvPolynomialInProof_423 {X B : ℕ} (hX : 1 ≤ X) : SharpInequalityReduction.MatrixDerivationCondition X B (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simpa [SharpInequalityReduction.supportCoeff] using Nat.one_le_pow _ _ hX⟩

theorem matrixGt_11 {X B : ℕ} : SharpInequalityReduction.MatrixDerivationCondition X B (0 : MvPolynomial σ ℤ) :=
    ⟨by simp, by simp [SharpInequalityReduction.supportCoeff]⟩

end PairFilterLogUpdateCommData

section State
variable {X b s r d : ℕ} {a : Fin d → ℚ} (S : SharpInequalityReduction.MvPolynomialSmallAevalIsLeftData X b s r a)

def eqnMvPolynomial (i : Fin r) : ℚ[X] := (S.eqn i).map (MvPolynomial.aeval S.imLmEqReLm).toRingHom

def order (i : Fin r) : ℕ := taylorNatTrailingDegree (eqnMvPolynomial S i) (mvPolynomialIteratedPreimage S i)

def polynomialMvPolynomial_54 (i : Fin r) : Polynomial (MvPolynomial (Fin s) ℤ) :=
  hasseDeriv (order S i - 1) (S.eqn i)

def eqnNatDegree_3 (i : Fin r) : ℕ := (S.eqn i).natDegree - (order S i - 1)

def eqnNatDegree_2 (i : Fin r) : ℕ := (S.eqn i).natDegree.choose (order S i - 1)

def univErase_8 (i : Fin r) : ℕ := ∏ j ∈ Finset.univ.erase i, eqnNatDegree_2 S j

def orderInProof_26 : ℕ := ∏ j, eqnNatDegree_2 S j

def polynomialMvPolynomial_56 (i : Fin r) : Polynomial (MvPolynomial (Fin s) ℤ) :=
  tendstoDistinct (polynomialMvPolynomial_54 S i) (eqnNatDegree_3 S i) (eqnNatDegree_2 S i) (univErase_8 S i)

variable (i : Fin r)

theorem valueNeZero_211 : eqnMvPolynomial S i ≠ 0 :=
  ((S.eqnMonic i).1.map _).ne_zero

theorem evalEqZero_76 : (eqnMvPolynomial S i).eval (mvPolynomialIteratedPreimage S i) = 0 := by
  rw [eqnMvPolynomial, eval_map]; exact (S.eqnMonic i).2.2

theorem oneLeHahnSeries : 1 ≤ order S i := oneBound_149 (valueNeZero_211 S i)
    (evalEqZero_76 S i)

theorem orderLeEqn : order S i ≤ (S.eqn i).natDegree :=
  (natDegreeBound_15 _ _).trans ((S.eqnMonic i).1.natDegree_map _).le

theorem oneBound_165 : 1 ≤ eqnNatDegree_3 S i := by
  have := oneLeHahnSeries S i; have := orderLeEqn S i; unfold eqnNatDegree_3; omega

theorem coeffEqOrder (k : ℕ) : (polynomialMvPolynomial_54 S i).coeff k =
    ((k + (order S i - 1)).choose (order S i - 1) : MvPolynomial (Fin s) ℤ) * (S.eqn i).coeff
        (k + (order S i - 1)) :=
  hasseDeriv_coeff _ _ k

theorem coeffEqMvPolynomial_6 :
    (polynomialMvPolynomial_54 S i).coeff (eqnNatDegree_3 S i) = (eqnNatDegree_2 S i : MvPolynomial (Fin s) ℤ) := by
  have := oneLeHahnSeries S i; have := orderLeEqn S i
  rw [coeffEqOrder, eqnNatDegree_3, show (S.eqn i).natDegree - (order S i - 1) +
    (order S i - 1) = (S.eqn i).natDegree by
      omega, (S.eqnMonic i).1.coeff_natDegree, mul_one, eqnNatDegree_2]

theorem natDegreeBound_16 : (polynomialMvPolynomial_54 S i).natDegree ≤ eqnNatDegree_3 S i :=
  natDegree_le_iff_coeff_eq_zero.2 fun k hk => by
    have := oneLeHahnSeries S i
    rw [coeffEqOrder, coeff_eq_zero_of_natDegree_lt (by unfold eqnNatDegree_3 at hk; omega),
        mul_zero]

theorem evalEqZero_90 :
    (polynomialMvPolynomial_54 S i).eval₂ (MvPolynomial.aeval S.imLmEqReLm).toRingHom (mvPolynomialIteratedPreimage S i) = 0 := by
  rw [← eval_map, polynomialMvPolynomial_54, ← hasseDeriv_map]
  exact hasseDerivEqZero_2 _ _ (valueNeZero_211 S i) (evalEqZero_76 S i)

theorem derivativeNeZero_6 :
    (derivative (polynomialMvPolynomial_54 S i)).eval₂ (MvPolynomial.aeval S.imLmEqReLm).toRingHom
        (mvPolynomialIteratedPreimage S i) ≠ 0 := by
  rw [← eval_map, ← derivative_map, polynomialMvPolynomial_54, ← hasseDeriv_map]
  exact derivativeNeZero_8 _ _ (valueNeZero_211 S i) (evalEqZero_76 S i)

theorem valuePos_120 : 0 < eqnNatDegree_2 S i := Nat.choose_pos (by have := orderLeEqn S i; omega)

theorem univEraseIdentity : orderInProof_26 S = eqnNatDegree_2 S i * univErase_8 S i :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

theorem univErasePos : 0 < univErase_8 S i := Finset.prod_pos fun j _ => valuePos_120 S j

end State

section Root
variable {X b s r d : ℕ} {a : Fin d → ℚ} (S : SharpInequalityReduction.MvPolynomialSmallAevalIsLeftData X b s r a) (i : Fin r)

theorem valuePos_164 : 0 < orderInProof_26 S := Finset.prod_pos fun j _ => valuePos_120 S j

theorem evalEqDerivative_5 :
    (polynomialMvPolynomial_56 S i).eval₂ (MvPolynomial.aeval S.imLmEqReLm).toRingHom
        ((orderInProof_26 S : ℚ) * mvPolynomialIteratedPreimage S i) = 0 ∧
    (derivative (polynomialMvPolynomial_56 S i)).eval₂ (MvPolynomial.aeval S.imLmEqReLm).toRingHom
      ((orderInProof_26 S : ℚ) * mvPolynomialIteratedPreimage S i) ≠ 0 := by
  have hc := tendstoDistinctEqPow (polynomialMvPolynomial_54 S i) (c' := univErase_8 S i) (oneBound_165 S i)
    (coeffEqMvPolynomial_6 S i) (natDegreeBound_16 S i)
  have hK : ((eqnNatDegree_2 S i * univErase_8 S i : ℕ) : ℚ) = orderInProof_26 S := by
    rw [univEraseIdentity S i]
  have hN : ((eqnNatDegree_2 S i ^ (eqnNatDegree_3 S i - 1) * univErase_8 S i ^ eqnNatDegree_3 S i : ℕ) :
      ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.mul_ne_zero (pow_ne_zero _ (valuePos_120 S i).ne')
        (pow_ne_zero _ (univErasePos S i).ne'))
  unfold polynomialMvPolynomial_56
  constructor
  · have h := congrArg (eval₂ (MvPolynomial.aeval S.imLmEqReLm).toRingHom (mvPolynomialIteratedPreimage S i)) hc
    simp only [eval₂_comp, eval₂_mul, eval₂_C, eval₂_X] at h
    simp only [map_natCast, hK, evalEqZero_90, mul_zero] at h
    exact h
  · intro h0
    have h := congrArg (fun p => eval₂ (MvPolynomial.aeval S.imLmEqReLm).toRingHom (mvPolynomialIteratedPreimage S i)
        (derivative p)) hc
    simp only [derivative_comp, derivative_C_mul] at h
    simp only [eval₂_mul, eval₂_comp, eval₂_C, eval₂_X] at h
    simp only [map_natCast, hK, h0, mul_zero] at h
    exact mul_ne_zero hN (derivativeNeZero_6 S i) h.symm

end Root

section Bounds
variable {X b s r d : ℕ} {a : Fin d → ℚ} (S : SharpInequalityReduction.MvPolynomialSmallAevalIsLeftData X b s r a) (i : Fin r)

theorem powBoundInProof_806 {X b : ℕ} (hX : 1 ≤ X) :
    X ^ b * ((X ^ b) ^ b * ((X ^ b) ^ b) ^ b) * X ^ b ≤ X ^ ((b + 2) ^ 3) := by
  simp only [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right hX (by nlinarith)

theorem powBoundInProof_759 (hX : 2 ≤ X) : eqnNatDegree_2 S i ≤ X ^ b :=
  (Nat.choose_le_two_pow _ _).trans
    ((Nat.pow_le_pow_right two_pos (S.eqnMonic i).2.1.1).trans (Nat.pow_le_pow_left hX b))

theorem prodLePow_6 (hX : 2 ≤ X) (hr : r ≤ b) (t : Finset (Fin r)) : ∏ j ∈ t, eqnNatDegree_2 S j ≤
    (X ^ b) ^ b :=
  (Finset.prod_le_pow_card t _ _ fun j _ => powBoundInProof_759 S j hX).trans
    (Nat.pow_le_pow_right (pow_pos (by omega) _)
        ((Finset.card_le_univ t).trans (by simpa using hr)))

theorem coeffInProof_28 (hX : 2 ≤ X) (hr : r ≤ b) (k : ℕ) :
    SharpInequalityReduction.MatrixDerivationCondition X ((b + 2) ^ 3) ((polynomialMvPolynomial_56 S i).coeff k) := by
  have hX1 : 1 ≤ X := by omega
  have hdegImpl := (S.eqnMonic i).2.1.1
  have ho := oneLeHahnSeries S i
  have ho' := orderLeEqn S i
  rw [polynomialMvPolynomial_56, tendstoDistinctEqCoeff]
  split_ifs with h1 h2
  · exact mvPolynomialInProof_423 hX1
  · have hk : k < eqnNatDegree_3 S i := lt_of_le_of_ne h1 h2
    unfold eqnNatDegree_3 at hk h1
    set e := eqnNatDegree_2 S i ^ (eqnNatDegree_3 S i - 1 - k) * univErase_8 S i ^ (eqnNatDegree_3 S i - k)
    set M := (k + (order S i - 1)).choose (order S i - 1) * e
    have hcoeff : (polynomialMvPolynomial_54 S i).coeff k * ((e : ℕ) : MvPolynomial (Fin s) ℤ) =
        MvPolynomial.C (M : ℤ) * (S.eqn i).coeff (k + (order S i - 1)) := by
      rw [coeffEqOrder]; simp only [M, map_natCast]; push_cast; ring
    rw [hcoeff]
    refine mvPolynomialInProof_645 _ _ ((S.eqnMonic i).2.1.2 _)
        ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by norm_num) _)) ?_
    rw [Int.natAbs_natCast]
    refine le_trans (Nat.mul_le_mul_right _ ?_) (powBoundInProof_806 hX1)
    have eqnsInProof_3 : 1 ≤ X ^ b := Nat.one_le_pow _ _ (by omega)
    have hdd : eqnNatDegree_3 S i ≤ b := (Nat.sub_le _ _).trans hdegImpl
    refine Nat.mul_le_mul ?_ (Nat.mul_le_mul ?_ ?_)
    · exact (Nat.choose_le_two_pow _ _).trans
        ((Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.pow_le_pow_left hX b))
    · exact (Nat.pow_le_pow_left (powBoundInProof_759 S i hX) _).trans (Nat.pow_le_pow_right eqnsInProof_3 (by omega))
    · exact (Nat.pow_le_pow_left (prodLePow_6 S hX hr _) _).trans
        (Nat.pow_le_pow_right (Nat.one_le_pow _ _ eqnsInProof_3) (by omega))
  · exact matrixGt_11

end Bounds

end EqnDerivativeCondition

open EqnDerivativeCondition in
theorem leAddRightLeSelfPow : EqnDerivativeCondition := by
  intro X b s r d a S hX hr
  have hX1 : 1 ≤ X := by omega
  have hB : b ≤ (b + 2) ^ 3 := (Nat.le_add_right b 2).trans (Nat.le_self_pow (by norm_num) _)
  have hXB : X ^ b ≤ X ^ ((b + 2) ^ 3) := Nat.pow_le_pow_right hX1 hB
  have eqnsInProof_3 : 1 ≤ X ^ b := Nat.one_le_pow _ _ (by omega)
  have hvImpl : ∀ i, (((S.scale * (orderInProof_26 S : ℤ) : ℤ) : ℚ) * ∑ l, (S.left (.inr i) l : ℚ) * a l) =
      (orderInProof_26 S : ℚ) * mvPolynomialIteratedPreimage S i := fun i => by
    simp only [mvPolynomialIteratedPreimage]; push_cast; ring
  let S' : SharpInequalityReduction.MvPolynomialSmallAevalIsLeftData X ((b + 2) ^ 3) s r a :=
    { left := S.left
      right := S.right
      inv := ⟨S.inv.1, S.inv.2.1, fun i j => (S.inv.2.2.1 i j).trans hXB, fun i j =>
          (S.inv.2.2.2 i j).trans hXB⟩
      scale := S.scale * orderInProof_26 S
      hScaleDistinct := ⟨mul_ne_zero S.hScaleDistinct.1 (Nat.cast_ne_zero.2 (valuePos_164 S).ne'), by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        refine (Nat.mul_le_mul S.hScaleDistinct.2 (prodLePow_6 S hX hr _)).trans
            (le_trans ?_ (powBoundInProof_806 hX1))
        calc X ^ b * (X ^ b) ^ b = X ^ b * ((X ^ b) ^ b * 1) * 1 := by ring
          _ ≤ X ^ b * ((X ^ b) ^ b * ((X ^ b) ^ b) ^ b) * X ^ b :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _
                (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (Nat.one_le_pow _ _ eqnsInProof_3))))
              eqnsInProof_3⟩
      eqn := polynomialMvPolynomial_56 S
      eqnMonic := fun i => ⟨tendstoDistinctMonic _ _ _ _,
        ⟨(tendstoDistinctLeM _ _ _ _).trans
            ((Nat.sub_le _ _).trans ((S.eqnMonic i).2.1.1.trans hB)),
          coeffInProof_28 S i hX hr⟩, by rw [hvImpl]; exact (evalEqDerivative_5 S i).1⟩ }
  refine ⟨S', rfl, fun i => ?_⟩
  have := (evalEqDerivative_5 S i).2
  rwa [← hvImpl] at this

end ExplicitBounds.NumberFieldAbc.FinalStage

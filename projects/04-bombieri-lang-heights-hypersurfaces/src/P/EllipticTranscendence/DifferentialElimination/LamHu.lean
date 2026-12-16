import Mathlib
import P.EllipticTranscendence.DifferentialElimination.NumberFieldValuationCondition
import P.EllipticTranscendence.DifferentialElimination.DerivationExtCommutatorApply
import P.EllipticTranscendence.DifferentialElimination.ModelSpecCondition
import P.EllipticTranscendence.DifferentialElimination.OneLeTwoPowSizeBound
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.M

namespace AdjugateFinThreeAtLeastTwoTheory

open MvPolynomial IsogenyEstimates IsogenyEstimates.E

section TotalDegreeTopCondition

variable {σ τ R : Type*} [CommRing R]

theorem degBoundInProof_7 {S : Type*} [CommRing S] (f : R →+* S) (p : MvPolynomial σ R) :
    (map f p).totalDegree ≤ p.totalDegree := by
  classical
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset f p)

theorem bindLeTotalDegree_2 (g : σ → MvPolynomial τ R) (hg : ∀ i, (g i).totalDegree ≤ 1)
    (p : MvPolynomial σ R) : (bind₁ g p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun i _ => (totalDegree_pow (g i) (s i)).trans
    (Nat.mul_le_mul_left _ (hg i))) ?_
  simp only [mul_one]
  exact le_totalDegree hs

theorem addEqG {a b : MvPolynomial σ R} {p q : ℕ} (ha : a.totalDegree ≤ p) (hb : b.totalDegree ≤ q) :
    (a + b).totalDegree ≤ max p q :=
  (totalDegree_add a b).trans (max_le_max ha hb)

theorem totalDegreeLeMax {a b : MvPolynomial σ R} {p q : ℕ} (ha : a.totalDegree ≤ p) (hb : b.totalDegree ≤ q) :
    (a - b).totalDegree ≤ max p q :=
  (totalDegree_sub a b).trans (max_le_max ha hb)

theorem totalDegreeEqAeval_4 {a b : MvPolynomial σ R} {p q : ℕ} (ha : a.totalDegree ≤ p) (hb : b.totalDegree ≤ q) :
    (a * b).totalDegree ≤ p + q :=
  (totalDegree_mul a b).trans (Nat.add_le_add ha hb)

theorem totalDegreeLeP {a : MvPolynomial σ R} {p : ℕ} (ha : a.totalDegree ≤ p) : (-a).totalDegree ≤ p := by
  rw [totalDegree_neg]; exact ha

theorem derivativeEqZero {a : MvPolynomial σ R} {p : ℕ} (n : ℕ) (ha : a.totalDegree ≤ p) :
    (a ^ n).totalDegree ≤ n * p :=
  (totalDegree_pow a n).trans (Nat.mul_le_mul_left n ha)

theorem diagonalEqSubmoduleZMod (i : σ) : (X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  classical
  refine (totalDegree_monomial_le _ _).trans ?_
  simp

theorem ofNatNonpos_2 (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : MvPolynomial σ R).totalDegree ≤ 0 := by
  rw [← map_ofNat C n, totalDegree_C]

theorem mvPolynomialNonpos_7 : (1 : MvPolynomial σ R).totalDegree ≤ 0 := by
  rw [totalDegree_one]

theorem mvPolynomialNonpos_2 : (0 : MvPolynomial σ R).totalDegree ≤ 0 := by
  rw [totalDegree_zero]

end TotalDegreeTopCondition

theorem totalDegreeBound_57 (i : Fin 5) : (e ℤ (X i)).totalDegree ≤ 2 := by
  rw [AddChooseMulFactorialMulFactorialTheory.powIdentity_123]
  fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact mvPolynomialNonpos_2.trans (by norm_num)
  · exact mvPolynomialNonpos_2.trans (by norm_num)
  · exact (totalDegreeLeMax (derivativeEqZero 2 (diagonalEqSubmoduleZMod _)) (diagonalEqSubmoduleZMod _)).trans (by norm_num)
  · exact (totalDegreeEqAeval_4 (ofNatNonpos_2 _) (totalDegreeLeMax (totalDegreeEqAeval_4 (diagonalEqSubmoduleZMod _) (diagonalEqSubmoduleZMod _)) (diagonalEqSubmoduleZMod _))).trans (by norm_num)
  · exact (totalDegreeEqAeval_4 (ofNatNonpos_2 _) (totalDegreeLeMax (totalDegreeEqAeval_4 (diagonalEqSubmoduleZMod _) (diagonalEqSubmoduleZMod _)) (derivativeEqZero 2 (diagonalEqSubmoduleZMod _)))).trans (by norm_num)

theorem totalDegreeBound_56 (i : Fin 5) : (h ℤ (X i)).totalDegree ≤ 2 := by
  rw [AddChooseMulFactorialMulFactorialTheory.mulIdentity_355]
  fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact mvPolynomialNonpos_2.trans (by norm_num)
  · exact mvPolynomialNonpos_2.trans (by norm_num)
  · exact (totalDegreeEqAeval_4 (ofNatNonpos_2 _) (diagonalEqSubmoduleZMod _)).trans (by norm_num)
  · exact (totalDegreeEqAeval_4 (ofNatNonpos_2 _) (diagonalEqSubmoduleZMod _)).trans (by norm_num)
  · exact (totalDegreeEqAeval_4 (ofNatNonpos_2 _) (diagonalEqSubmoduleZMod _)).trans (by norm_num)

theorem rangeIdentityBound_3 (i : Fin 5) : (rangeIdentity_3 ℤ (X i)).totalDegree ≤ 2 := by
  rw [AddChooseMulFactorialMulFactorialTheory.rangeIdentityIdentity]
  fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact mvPolynomialNonpos_2.trans (by norm_num)
  · exact mvPolynomialNonpos_2.trans (by norm_num)
  · exact mvPolynomialNonpos_7.trans (by norm_num)
  · exact mvPolynomialNonpos_2.trans (by norm_num)
  · exact mvPolynomialNonpos_2.trans (by norm_num)

theorem matrixBound_245 (m i : Fin 3) : (matrixInProof_376 ℤ m i).totalDegree ≤ 2 := by
  simp only [matrixInProof_376, Matrix.of_apply]
  fin_cases m
  · exact totalDegreeBound_57 _
  · exact totalDegreeBound_56 _
  · exact rangeIdentityBound_3 _

theorem adjugateLeAdd {σ R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) (MvPolynomial σ R)) (c : ℕ)
    (h : ∀ i j, (M i j).totalDegree ≤ c) (m i : Fin 3) : (M.adjugate m i).totalDegree ≤ c + c := by
  rw [Matrix.adjugate_fin_three]
  fin_cases m <;> fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one,
    Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact (totalDegreeLeMax (totalDegreeEqAeval_4 (h _ _) (h _ _)) (totalDegreeEqAeval_4 (h _ _) (h _ _))).trans (max_self _).le
  · exact (addEqG (totalDegreeLeP (totalDegreeEqAeval_4 (h _ _) (h _ _))) (totalDegreeEqAeval_4 (h _ _) (h _ _))).trans (max_self _).le
  · exact (totalDegreeLeMax (totalDegreeEqAeval_4 (h _ _) (h _ _)) (totalDegreeEqAeval_4 (h _ _) (h _ _))).trans (max_self _).le
  · exact (addEqG (totalDegreeLeP (totalDegreeEqAeval_4 (h _ _) (h _ _))) (totalDegreeEqAeval_4 (h _ _) (h _ _))).trans (max_self _).le
  · exact (totalDegreeLeMax (totalDegreeEqAeval_4 (h _ _) (h _ _)) (totalDegreeEqAeval_4 (h _ _) (h _ _))).trans (max_self _).le
  · exact (addEqG (totalDegreeLeP (totalDegreeEqAeval_4 (h _ _) (h _ _))) (totalDegreeEqAeval_4 (h _ _) (h _ _))).trans (max_self _).le
  · exact (totalDegreeLeMax (totalDegreeEqAeval_4 (h _ _) (h _ _)) (totalDegreeEqAeval_4 (h _ _) (h _ _))).trans (max_self _).le
  · exact (addEqG (totalDegreeLeP (totalDegreeEqAeval_4 (h _ _) (h _ _))) (totalDegreeEqAeval_4 (h _ _) (h _ _))).trans (max_self _).le
  · exact (totalDegreeLeMax (totalDegreeEqAeval_4 (h _ _) (h _ _)) (totalDegreeEqAeval_4 (h _ _) (h _ _))).trans (max_self _).le

theorem finrankLeCard_12 (m i : Fin 3) : ((matrixInProof_376 ℤ).adjugate m i).totalDegree ≤ 4 :=
  adjugateLeAdd (matrixInProof_376 ℤ) 2 matrixBound_245 m i

theorem totalDegreeBound_45 (i : Fin 5) : (D ℤ (X i : CharpolyCarrier ℤ)).totalDegree ≤ 3 :=
  (IsogenyEstimates.G.MonomialZeroAtLeastTwoTheory.totalDegreeBound_19 (X i)).trans (by have := diagonalEqSubmoduleZMod (R := ℤ) i; omega)

theorem totalDegreeBound_63 : (HasDerivAtCondition_2 ℤ).totalDegree ≤ 3 :=
  (totalDegreeLeMax (derivativeEqZero 3 (diagonalEqSubmoduleZMod (R := ℤ) (3 : Fin 5))) (derivativeEqZero 2 (diagonalEqSubmoduleZMod (R := ℤ) (4 : Fin 5)))).trans (by norm_num)

theorem differentialEqAevalAeval {FractionRingMvPolynomialCarrier : Type*} [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier] (d : Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier) {n : ℕ}
    (η : Fin n → FractionRingMvPolynomialCarrier) (P : MvPolynomial (Fin n) ℤ) :
    d (aeval η P) = ∑ j, aeval η (pderiv j P) * d (η j) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [Derivation.map_intCast]
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, pderiv_X, map_add,
      add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    simp [Pi.single_apply, mul_comm, mul_left_comm]

end AdjugateFinThreeAtLeastTwoTheory

end IsogenyEstimates.M

namespace IsogenyEstimates.M

namespace AdjugateFinThreeAtLeastTwoTheory

open MvPolynomial IsogenyEstimates IsogenyEstimates.E

theorem aevalConditionIffMatrix {K : Type*} [Field K] [CharZero K] (d : Derivation ℚ K K) (y : Fin 5 → K) (n : Fin 3 → K) :
    AevalCondition_9 d y n ↔ Matrix.vecMul n ((matrixInProof_376 ℤ).map (aeval y)) =
      fun i => d (y (powerSeries_7 i)) - d (y 0) * aeval y (D ℤ (X (powerSeries_7 i))) := by
  simp only [AevalCondition_9, funext_iff, Matrix.vecMul, dotProduct, Matrix.map_apply, matrixInProof_376, Matrix.of_apply]
  constructor
  · intro h i
    rw [h i]
    ring
  · intro h i
    linear_combination -(h i)

theorem matrixEqAeval_4 (K : Type*) [Field K] (y : Fin 5 → K) :
    ((matrixInProof_376 ℤ).map (aeval y)).det = 24 * aeval y (HasDerivAtCondition_2 ℤ) := by
  have h := RingHom.map_det (aeval y).toRingHom (matrixInProof_376 ℤ)
  rw [matrixDetFinThree ℤ] at h
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_ofNat] at h
  rw [h]
  rfl

end AdjugateFinThreeAtLeastTwoTheory

open MvPolynomial IsogenyEstimates IsogenyEstimates.E

theorem matrixAeval_5 : CharZeroDerivationCondition_16 := by
  intro K _ _ d y hy
  classical
  set A := (matrixInProof_376 ℤ).map (aeval y) with hA
  have hdetImpl : IsUnit A.det := by
    rw [hA, AdjugateFinThreeAtLeastTwoTheory.matrixEqAeval_4]
    exact (mul_ne_zero (by norm_num) hy).isUnit
  set r : Fin 3 → K := fun i => d (y (powerSeries_7 i)) - d (y 0) * aeval y (D ℤ (X (powerSeries_7 i))) with hr
  refine ⟨Matrix.vecMul r A⁻¹, ?_, ?_⟩
  · show AevalCondition_9 d y (Matrix.vecMul r A⁻¹)
    rw [AdjugateFinThreeAtLeastTwoTheory.aevalConditionIffMatrix, ← hA, ← hr, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hdetImpl,
      Matrix.vecMul_one]
  · intro n hn
    change AevalCondition_9 d y n at hn
    rw [AdjugateFinThreeAtLeastTwoTheory.aevalConditionIffMatrix, ← hA, ← hr] at hn
    rw [← hn, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdetImpl, Matrix.vecMul_one]

namespace AdjugateFinThreeAtLeastTwoTheory

theorem sMemEval {FractionRingMvPolynomialCarrier : Type*} [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier] (d : Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier) (η : Fin 10 → FractionRingMvPolynomialCarrier)
    (Δ : FractionRingMvPolynomialCarrier) (hΔ : Δ ≠ 0) (G : Fin 10 → MvPolynomial (Fin 10) ℚ) (c : ℕ)
    (hG : ∀ j, (G j).totalDegree ≤ c) (hDLeCard : ∀ j, Δ * d (η j) = aeval η (G j))
    (L : Fin 5 → MvPolynomial (Fin 10) ℤ) (hL : ∀ i, (L i).totalDegree ≤ 1)
    (hD2Impl : aeval (fun i => aeval η (L i)) (HasDerivAtCondition_2 ℤ) ≠ 0) (n : Fin 3 → FractionRingMvPolynomialCarrier)
    (hn : AevalCondition_9 d (fun i => aeval η (L i)) n) (k : Fin 3) :
    ∃ N : MvPolynomial (Fin 10) ℚ, N.totalDegree ≤ c + 8 ∧
      n k = aeval η N / (Δ * aeval (fun i => aeval η (L i)) (HasDerivAtCondition_2 ℤ)) := by
  classical
  set y : Fin 5 → FractionRingMvPolynomialCarrier := fun i => aeval η (L i) with hy
  let HP : MvPolynomial (Fin 10) ℤ → MvPolynomial (Fin 10) ℚ :=
    fun P => ∑ j, map (algebraMap ℤ ℚ) (pderiv j P) * G j
  have algebraMapInProof_158 : ∀ P, aeval η (HP P) = Δ * d (aeval η P) := by
    intro P
    simp only [HP, map_sum, map_mul, aeval_map_algebraMap, differentialEqAevalAeval, Finset.mul_sum, ← hDLeCard]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hTotalDegreeEqBy_17 : ∀ P, (HP P).totalDegree ≤ P.totalDegree + c := by
    intro P
    refine totalDegree_finsetSum_le fun j _ => (totalDegreeEqAeval_4 ((degBoundInProof_7 _ _).trans ?_) (hG j))
    exact (IsogenyEstimates.E.ConvexHalfSpaceGtIsConstantOrIsTheory.pderivEqZero j P).trans (Nat.sub_le _ _)
  have logHeightLeFinrank : ∀ Q : CharpolyCarrier ℤ, aeval y Q = aeval η (map (algebraMap ℤ ℚ) (bind₁ L Q)) := by
    intro Q
    rw [aeval_map_algebraMap, aeval_bind₁]
  set A := (matrixInProof_376 ℤ).map (aeval y) with hA
  have periodPair := (aevalConditionIffMatrix d y n).1 hn
  rw [← hA] at periodPair
  have key : Matrix.vecMul (Matrix.vecMul n A) A.adjugate = A.det • n := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]
  rw [periodPair, hA, matrixEqAeval_4] at key
  have hadj : ((matrixInProof_376 ℤ).map (aeval y)).adjugate = (matrixInProof_376 ℤ).adjugate.map (aeval y) := by
    have := RingHom.map_adjugate (aeval y).toRingHom (matrixInProof_376 ℤ)
    exact this.symm
  rw [hadj] at key
  have hk := congrFun key k
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hk
  refine ⟨C (1 / 24 : ℚ) * ∑ i : Fin 3, (HP (L (powerSeries_7 i)) - HP (L 0) *
      map (algebraMap ℤ ℚ) (bind₁ L (D ℤ (X (powerSeries_7 i))))) * map (algebraMap ℤ ℚ) (bind₁ L ((matrixInProof_376 ℤ).adjugate i k)), ?_, ?_⟩
  · refine (totalDegreeEqAeval_4 (totalDegree_C _).le (?_ : _ ≤ c + 8)).trans (by omega)
    refine totalDegree_finsetSum_le fun i _ => ?_
    refine (totalDegreeEqAeval_4 (totalDegreeLeMax (hTotalDegreeEqBy_17 _) (totalDegreeEqAeval_4 (hTotalDegreeEqBy_17 _) ((degBoundInProof_7 _ _).trans
      ((bindLeTotalDegree_2 L hL _).trans (totalDegreeBound_45 _))))) ((degBoundInProof_7 _ _).trans
      ((bindLeTotalDegree_2 L hL _).trans (finrankLeCard_12 _ _)))).trans ?_
    have h1 := hL (powerSeries_7 i)
    have h0 := hL 0
    omega
  · rw [eq_div_iff (mul_ne_zero hΔ hD2Impl)]
    simp only [map_mul, map_sum, map_sub, aeval_C, algebraMapInProof_158, ← logHeightLeFinrank]
    have hsum : ∑ x : Fin 3, (Δ * d (aeval η (L (powerSeries_7 x))) - Δ * d (aeval η (L 0)) *
        aeval y (D ℤ (X (powerSeries_7 x)))) * aeval y ((matrixInProof_376 ℤ).adjugate x k) =
        Δ * (24 * aeval y (HasDerivAtCondition_2 ℤ) * n k) := by
      rw [← hk, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsum]
    simp only [map_div₀, map_one, map_ofNat]
    field_simp

end AdjugateFinThreeAtLeastTwoTheory

theorem lamHu_6 (h6Impl : IsogenyEstimates.E.CharZeroMvPolynomialCondition_34) : CharZeroLamCondition_4 := by
  intro F _ _ x z δ ξ lam mu m FractionRingMvPolynomialCarrier _ _ η d i hδ hS hG hu hi hD
  have hTypeInProof_8 := hS.2.2.2.1
  have hLP := hS.2.1
  have hu' := hu
  simp only [mvPolynomialEqDet] at hu'
  have hq := right_ne_zero_of_mul hu'
  have hy := right_ne_zero_of_mul (left_ne_zero_of_mul hu')
  have hΔ := left_ne_zero_of_mul (left_ne_zero_of_mul hu')
  have hE := h6Impl F FractionRingMvPolynomialCarrier z δ ξ m η d i (by omega) hTypeInProof_8 hG hΔ hi hD
  choose G differentiableAtInProof_33 logSc using hE
  have hMvPolynomialBound_2 : ∀ L : Fin 5 → MvPolynomial (Fin 10) ℤ, (∀ i, (L i).totalDegree ≤ 1) →
      (map (algebraMap ℤ ℚ) (bind₁ L (HasDerivAtCondition_2 ℤ))).totalDegree ≤ 3 := fun L hL =>
    (AdjugateFinThreeAtLeastTwoTheory.degBoundInProof_7 _ _).trans ((AdjugateFinThreeAtLeastTwoTheory.bindLeTotalDegree_2 L hL _).trans AdjugateFinThreeAtLeastTwoTheory.totalDegreeBound_63)
  have hMulIdentity_27 : ∀ i : Fin 5, (lam (Fin.castAdd 5 i)).totalDegree ≤ 1 :=
    fun i => ((hLP.1 _).1).totalDegree_le
  have hLamIdentity_4 : ∀ i : Fin 5, (lam (Fin.natAdd 5 i)).totalDegree ≤ 1 :=
    fun i => ((hLP.1 _).1).totalDegree_le
  refine ⟨fun n hn k => ?_, fun n hn k => ?_⟩
  · obtain ⟨N, hN, integerInProof_15⟩ := AdjugateFinThreeAtLeastTwoTheory.sMemEval d η _ hΔ G (10 * δ) differentiableAtInProof_33 logSc _ hMulIdentity_27 hy n hn k
    refine ⟨N * map (algebraMap ℤ ℚ) (bind₁ (fun i => lam (Fin.natAdd 5 i)) (HasDerivAtCondition_2 ℤ)), ?_, ?_⟩
    · exact (AdjugateFinThreeAtLeastTwoTheory.totalDegreeEqAeval_4 hN (hMvPolynomialBound_2 _ hLamIdentity_4)).trans (by omega)
    · have e1 : aevalLam lam η = fun i => aeval η (lam (Fin.castAdd 5 i)) := rfl
      have e2 : aevalLam_2 lam η = fun i => aeval η (lam (Fin.natAdd 5 i)) := rfl
      rw [integerInProof_15, pow_one, mvPolynomialEqDet, map_mul, aeval_map_algebraMap, aeval_bind₁]
      rw [e1] at hy
      rw [e2] at hq
      rw [e1, e2]
      field_simp
  · obtain ⟨N, hN, integerInProof_15⟩ := AdjugateFinThreeAtLeastTwoTheory.sMemEval d η _ hΔ G (10 * δ) differentiableAtInProof_33 logSc _ hLamIdentity_4 hq n hn k
    refine ⟨N * map (algebraMap ℤ ℚ) (bind₁ (fun i => lam (Fin.castAdd 5 i)) (HasDerivAtCondition_2 ℤ)), ?_, ?_⟩
    · exact (AdjugateFinThreeAtLeastTwoTheory.totalDegreeEqAeval_4 hN (hMvPolynomialBound_2 _ hMulIdentity_27)).trans (by omega)
    · have e1 : aevalLam lam η = fun i => aeval η (lam (Fin.castAdd 5 i)) := rfl
      have e2 : aevalLam_2 lam η = fun i => aeval η (lam (Fin.natAdd 5 i)) := rfl
      rw [integerInProof_15, pow_one, mvPolynomialEqDet, map_mul, aeval_map_algebraMap, aeval_bind₁]
      rw [e1] at hy
      rw [e2] at hq
      rw [e1, e2]
      field_simp

end IsogenyEstimates.M

import P.SpecialClosureComplexity.AlgebraicDependenceBounds.ExistsSubmodule8
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.SaHomX
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.OptionEquivLeftOptionEquivLeftCoeffCoeff
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.EvalEqSuccAbove
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.ToSubfieldSubfield

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.AlgebraicCoordinates.H.F
open MvPolynomial W W.LtPowSelfAddOneLeExpTheory A V K
open BaseChangeLmulCharpolyBaseChangeTheory (subringInProof_16)
open SiegelModularVarieties.F (AlgebraicNumbersImpl)
theorem mvPolynomialMulBoundGt (e c : ℕ) (rel : PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : MvPolynomialCardCondition => h e) c) : PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun _ : True => sMemEval e) c := by
  intro κ Λ _ _ ω j Y k k' a p h b l mvPolynomialInProof kY hi hr hd mulBoundInProof constantCoeffEqAdd b0Impl p0 hx H
  obtain ⟨M, m1, prodEqMul, maxLeMaxRightMap⟩ := cardGt_5 (Δ := matrixIdentity_10 e (Fintype.card κ) Y) hi hd (by
    simpa only [evalIdentity_207, matrixIdentity_10, Nat.cast_id] using ringHomEqSupport _ ω hr (wt := 1) (p := fun o => adjoinEqA (b o)) fun o => totalDegreeLeQ_2 ((constantCoeffEqAdd o).1.trans (mul_one Y).ge)) b0Impl p0 hx H
  have hM : ∀ t, ∑ i, |(M t i : ℝ)| ≤ Real.exp (b1Impl e (Fintype.card κ) Y : ℕ) := fun t => by
    have := m1 t
    rw [b1Impl]
    simp only [Nat.cast_id]
    generalize (e + 1) * (matrixIdentity_10 e (Fintype.card κ) Y * (e + 1) ^ e * 1) = δ at this ⊢
    rw [Nat.cast_mul, Real.exp_nat_mul]
    refine (show _ ≤ ((2 * (δ + 1) : ℕ) : ℝ) ^ Fintype.card (Option Λ) by exact_mod_cast this).trans ((pow_le_pow_right₀ (by
      exact_mod_cast (by omega : 1 ≤ 2 * (δ + 1))) l).trans ?_)
    gcongr
    linarith [Real.add_one_le_exp (2 * (δ + 1) : ℕ)]
  let q : Option (Fin (e + 1)) → MvPolynomial κ ℂ := fun o => o.elim (adjoinEqA a) (natDegreeEqQ M fun i => adjoinEqA (b i))
  have hq : (fun v o => eval v (q o)) = fun v (o : Option _) => o.elim (ez v a) (natDegreeEqQ M fun i => ez v (b i)) := by
    funext v o; cases o <;> simp only [q, Option.elim, toRingHomIdentity_2, evalIdentity_207]
  have aevalLeMul : ∀ o, (q o).totalDegree ≤ Y * valuationSubringInProof_3 k o := fun o => by
    cases o
    exacts [totalDegreeLeQ_2 (mulBoundInProof.1.trans (Nat.le_mul_of_pos_right Y mvPolynomialInProof)), totalDegreeLeQ M (fun i => totalDegreeLeQ_2 ((constantCoeffEqAdd i).1.trans (mul_one Y).ge)) _]
  have i1Impl := vanishingIdealEqIdeal ω (valuationSubringInProof_3 k) q
  have i2Impl := ringHomEqSupport _ ω hr aevalLeMul
  rw [hq] at i1Impl i2Impl
  obtain ⟨d, d0, d1, mulLePow⟩ := rel _ _ (IsOpenIsConnectedCondition ω) (ez · a) (fun v => natDegreeEqQ M fun i => ez v (b i)) k (matrixIdentity_10 e (Fintype.card κ) Y)
    ((b1Impl e (Fintype.card κ) Y : ℕ) + (Y + Y * (Y + Y * (grImpl e (Fintype.card κ) c Y : ℕ) + 1))) (by positivity)
    ⟨i1Impl, i2Impl, {v ∈ IsOpenIsConnectedCondition ω | ∃ n : Fin e → ℕ, (∀ i, n i ≤ grImpl e (Fintype.card κ) c Y) ∧ v ∘ j = fun i => (n i : ℂ)},
      fun _ m => m.1, fun v ⟨m, n, n1, n2Impl⟩ => ⟨1, one_ne_zero, fun o => by
        rw [one_pow, one_mul]
        cases o
        exacts [ConsInjectiveIffLinearIndependentTheory.mono (hzvImpl hd Y.cast_nonneg m n1 n2Impl mulBoundInProof) (le_add_of_nonneg_left (Nat.cast_nonneg _)),
          ConsInjectiveIffLinearIndependentTheory.natDegreeNeEval _ _ _ (fun i _ => hzvImpl hd Y.cast_nonneg m n1 n2Impl (constantCoeffEqAdd i)) (hM _)]⟩, fun J comapSubtype P hP z => by
        simp only [← congrFun hq, ← evalIdentity_19] at z ⊢
        exact subringEqOne (gEqInl hi hd) (mvPolynomialInProof.trans_le kY) hr (aevalLeTotalDegree_3 aevalLeMul hP) fun v m n n1 n2Impl => z v ⟨m, n, fun i => (n1 i).trans
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (comapSubtype.trans (by gcongr)))), n2Impl⟩⟩ ⟨id, prodEqMul⟩ maxLeMaxRightMap
  obtain ⟨d2, d3⟩ := valueNonposIsIntegral mulLePow (qMemIdealDep ω)
  clear mulLePow rel i2Impl m1
  rw [valuationLePow]
  generalize b1Impl e (Fintype.card κ) Y = B1Impl at *
  generalize grImpl e (Fintype.card κ) c Y = G at *
  generalize matrixIdentity_10 e (Fintype.card κ) Y = Δ at *
  rw [Fintype.card_fin] at d1 d3
  push_cast at d1 d3 ⊢
  refine ⟨d, d0, ConsInjectiveIffLinearIndependentTheory.mono d1 (le_add_of_le_of_nonneg (by gcongr) (by positivity)), fun O ρ r => d2 O ρ fun t => ?_, fun φ => (d3 φ).trans ?_⟩
  · rw [natDegreeEqQ, Finset.mul_sum]
    exact sum_mem fun i _ => mul_left_comm ρ _ _ ▸ mul_mem (intCast_mem O _) (r i)
  have : ‖φ ∘ natDegreeEqQ M fun i => ez ω (b i)‖ ≤ Real.exp B1Impl * ‖φ ∘ fun i => ez ω (b i)‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun t => by
    rw [Function.comp_apply, toRingHomIdentity_2]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans ((Finset.sum_mul _ _ _).ge.trans
      (mul_le_mul_of_nonneg_right (hM t) (norm_nonneg _))))
    rw [norm_mul, Complex.norm_intCast]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (φ ∘ fun i => ez ω (b i)) i) (abs_nonneg _)
  rw [Real.exp_add, mul_assoc, Real.exp_nat_mul]
  refine mul_le_mul (by gcongr) ((pow_le_pow_left₀ (norm_nonneg _) this k).trans ?_) (by positivity) (by positivity)
  rw [mul_pow]
  gcongr
  exact Real.one_le_exp B1Impl.cast_nonneg
theorem mulGt_85 {e n c c' : ℕ} (core : PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun _ : True => sMemEval e) c) (hc : ∀ r ≤ n, PureShimuraBounds.ContainsSpecialLinearCardCondition_7.PbImpl c' fun x => x * valuationLePow e r c (x * (x * x + x * x))) :
    PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : CharZeroIsAlgClosedCondition_8 => h e n) (2 * c') := by
  classical
  intro κ Λ _ _ ω j Q k k' B a a' p h b b' ln hLogBound_58 hExistsSingleMembership _ constantZeroImpl hi hr mulBoundInProof sa' a0 p0 constantCoeffEqAdd hx H
  obtain ⟨Y, y1Impl, y2, hRLeY⟩ : ∃ Y : ℕ, Q + 1 ≤ Y ∧ B ≤ Y ∧ (Y : ℝ) + 2 ≤ (Q + B + 2) ^ 2 := ⟨Q + 1 + ⌊B⌋₊, by omega, by
    push_cast; linarith [Nat.lt_floor_add_one B, Q.cast_nonneg (α := ℝ)], by
    push_cast; nlinarith [Nat.floor_le constantZeroImpl, Q.cast_nonneg (α := ℝ)]⟩
  have naturalInProof_2 : Fintype.card (Option Λ) ≤ Y := by rw [Fintype.card_option]; omega
  let m : Option Λ → MvPolynomial κ subringInProof_16 := fun o => o.elim a' b'
  let E (f : MvPolynomial κ subringInProof_16) (o : Option Λ) := ∏ i, Function.update m o f i
  let ν : Option Λ → MvPolynomial κ subringInProof_16 := fun o => o.elim a' b
  let β (v : κ → ℂ) (o : Option Λ) := o.elim 1 fun l => ez v (b l) / ez v (b' l)
  have toNNRealInProof : ∀ f o, TotalDegreeCondition B Q f → TotalDegreeCondition (Y * Y : ℕ) (Y * Y) (E f o) := fun f o s => TotalDegreeCondition.mono (TotalDegreeCondition.inlMemInr (B := B) (Q := Q) fun i => by
    rcases eq_or_ne i o with rfl | q
    · rwa [Function.update_self]
    · rw [Function.update_of_ne q]; cases i; exacts [sa', (constantCoeffEqAdd _).2.1]) (by push_cast; gcongr; exact naturalInProof_2) (by gcongr; exacts [naturalInProof_2, by omega])
  have derivationInProof_137 : ∀ o, TotalDegreeCondition B Q (ν o) := fun o => by cases o; exacts [sa', (constantCoeffEqAdd _).1]
  have e0 : E a' none = ∏ i, m i := congrArg Finset.univ.prod (Function.update_eq_self none m)
  have cardInProof_2 : ∀ v f o, ez v (m o) ≠ 0 → ez v (E f o) = ez v (E a' none) * (ez v f / ez v (m o)) := fun v f o q => by
    rw [e0, ← Finset.mul_prod_erase _ m (Finset.mem_univ o), show E f o = _ from Finset.prod_update_of_mem (Finset.mem_univ o) m f,
      Finset.sdiff_singleton_eq_erase, map_mul, map_mul]
    field_simp
  have nz : ∀ v, ez v (E a' none * E a' none) ≠ 0 ↔ ∀ o, ez v (m o) ≠ 0 := fun v => by
    rw [map_mul, mul_self_ne_zero, e0, map_prod, Finset.prod_ne_zero_iff]; simp only [Finset.mem_univ, true_imp_iff]
  have evalIdentity : ∀ v, (∀ o, ez v (m o) ≠ 0) → ∀ o, ez v (E (ν o) o * E a' none) = ez v (E a' none * E a' none) * β v o ∧
      ez v (E a none * E (ν o) o * (E a' none * E a' none) ^ k) = ez v (E a' none * E a' none) ^ (k + 1) * (ez v a / ez v a' * β v o) :=
    fun v q o => by
      have : ez v (ν o) / ez v (m o) = β v o := by cases o; exacts [div_self (q none), rfl]
      simp only [map_mul, map_pow, cardInProof_2 v (ν o) o (q o), cardInProof_2 v a none (q none), this]
      exact ⟨by ring, by simp only [m, Option.elim]; ring⟩
  have mω : ∀ o, ez ω (m o) ≠ 0 := fun o => by cases o; exacts [a0, (constantCoeffEqAdd _).2.2]
  have le : Y * Y + Y * Y ≤ Y * (Y * Y + Y * Y) := Nat.le_mul_of_pos_left _ (by omega)
  have analyticAtInProof : Y ≤ Y * (Y * Y + Y * Y) := ((Nat.le_mul_self Y).trans (Nat.le_add_left _ _)).trans le
  have l1 : Y * Y + Y * Y + k * (Y * Y + Y * Y) ≤ Y * (Y * Y + Y * Y) := by rw [← one_add_mul]; gcongr; omega
  choose d d0 d1 d2 using fun o => core κ Λ ω j _ (k + 1) k' (E a none * E (ν o) o * (E a' none * E a' none) ^ k) p h
    (fun o => E (ν o) o * E a' none) (naturalInProof_2.trans analyticAtInProof) k.succ_pos (by omega) hi
    (fun o => let ⟨R, r1, r2, addBound, zMod_4⟩ := (hr o).1; ⟨R, r1, by omega, fun m => ⟨(addBound m).1.trans (by omega), (addBound m).2⟩, zMod_4⟩)
    (fun o => let ⟨P, p1, p2, p3Impl⟩ := (hr o).2; ⟨P, p1, p2, fun σ v t q => (p3Impl σ v t q).trans (by
      gcongr; exacts [y2.trans (Nat.cast_le.2 analyticAtInProof), le_add_of_nonneg_right (norm_nonneg _), by omega])⟩)
    (TotalDegreeCondition.mono (TotalDegreeCondition.mul (TotalDegreeCondition.mul (toNNRealInProof _ _ mulBoundInProof) (toNNRealInProof _ _ (derivationInProof_137 o))) (by
      simpa only [Finset.prod_const, Finset.card_range] using TotalDegreeCondition.inlMemInr (s := .range k) fun _ => TotalDegreeCondition.mul (toNNRealInProof _ none sa') (toNNRealInProof _ none sa')))
      (by exact_mod_cast l1) l1) (fun o => TotalDegreeCondition.mono (TotalDegreeCondition.mul (toNNRealInProof _ _ (derivationInProof_137 o)) (toNNRealInProof _ _ sa')) (by exact_mod_cast le) le)
    ((nz ω).2 mω) p0 (fun i => by
      obtain ⟨l, l', q1Impl, q2Impl⟩ := hx i
      refine ⟨some l, some l', ?_⟩
      rw [map_sub, map_mul _ _ (X _), map_sub, eval₂Hom_X', (evalIdentity ω mω _).1, (evalIdentity ω mω _).1]
      exact ⟨mul_ne_zero ((nz ω).2 mω) (div_ne_zero q1Impl (mω (some l'))), by rw [← mul_sub, mul_assoc, sub_eq_zero]; exact congrArg _ q2Impl⟩)
    fun N₀ => by
      obtain ⟨N, n, K, K0, H⟩ := H N₀
      refine ⟨N, n, K, K0, fun v mv q q' ρ r => ?_⟩
      replace q : ez v (E a' none * E a' none) ≠ 0 := q
      have q1Impl := (nz v).1 q
      replace r : ∀ l, ‖β v l‖ ≤ ρ := fun l => mul_div_cancel_left₀ (β v l) q ▸ (evalIdentity v q1Impl l).1 ▸ r l
      have := H v mv (q1Impl none) q' ρ (norm_one.ge.trans (r none)) fun l => ⟨q1Impl (some l), r (some l)⟩
      simp only [show ν none = a' from rfl]
      rw [(evalIdentity v q1Impl o).2, mul_div_cancel_left₀ _ (pow_ne_zero _ q), norm_mul, mul_pow, mul_right_comm]
      exact (mul_le_mul this (pow_le_pow_left₀ (norm_nonneg _) (r o) N) (by positivity) ((by positivity : _ ≤ _).trans this)).trans_eq (by ring)
  simp only [(evalIdentity ω mω _).1, (evalIdentity ω mω _).2] at d2
  have : (Fintype.card (Option Λ) : ℝ) * (valuationLePow e (Fintype.card κ) c (Y * (Y * Y + Y * Y)) : ℕ) ≤ (Q + B + 2) ^ (2 * c') := by
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 naturalInProof_2) (Nat.cast_nonneg _)).trans (Eq.trans_le (by simp [valuationLePow, grImpl, b1Impl, matrixIdentity_10])
      ((le_abs_self _).trans ((hc _ ln Y Y.cast_nonneg).trans ?_)))
    rw [pow_mul]; gcongr
  exact ⟨∏ o, d o, Finset.prod_ne_zero_iff.2 fun o _ => d0 o, ConsInjectiveIffLinearIndependentTheory.mono (ConsInjectiveIffLinearIndependentTheory.inlMemInr _ d _ fun o _ => d1 o) (by simpa using this),
    Le.mono (transitionMapImpl ((nz ω).2 mω) rfl d1 d2) this⟩
theorem submoduleGtAdd_6 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) {e r c : ℕ} (_ : e ≤ submoduleInProof_30) (_ : r ≤ submoduleInProof_30) (_ : c ≤ PureShimuraBounds.A 5 submoduleInProof_30) : PureShimuraBounds.ContainsSpecialLinearCardCondition_7.PbImpl (PureShimuraBounds.A 40 submoduleInProof_30) fun x => x * valuationLePow e r c (x * (x * x + x * x)) := by
  simp only [valuationLePow, grImpl, b1Impl, matrixIdentity_10]
  repeat' first | (with_reducible first | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.primrecEqAdd factorialBoundIdentity | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.pm factorialBoundIdentity | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.finrankEqSubmodule factorialBoundIdentity | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.toAddSubgroupAddMonoidHom factorialBoundIdentity | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationEqOne_3 factorialBoundIdentity | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.subInProof_7 factorialBoundIdentity | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.existsIsUnitFactorial_2 factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity) | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_›
theorem existsSubmodule_42 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) {e n : ℕ} (a : e ≤ submoduleInProof_30) (b : n ≤ submoduleInProof_30) : ∃ c ≤ PureShimuraBounds.A 41 submoduleInProof_30, PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : CharZeroIsAlgClosedCondition_8 => h e n) c :=
  let ⟨c, l, h⟩ := leTransAeval factorialBoundIdentity a
  ⟨_, PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity (PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide)) le_rfl, mulGt_85 (mvPolynomialMulBoundGt e c h) fun _ t => submoduleGtAdd_6 factorialBoundIdentity a (t.trans b) l⟩
end PureShimura.AlgebraicCoordinates.H.F
namespace PureShimura.AlgebraicCoordinates.H.F
open MvPolynomial W W.LtPowSelfAddOneLeExpTheory A V K
open SiegelModularVarieties.F (AlgebraicNumbersImpl)
theorem existsSubmodule_25 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (adjoinIffDetMatrix : ElimMvPolynomialCondition) {n : ℕ} (_ : n ≤ submoduleInProof_30) : ∃ c ≤ PureShimuraBounds.A 5 submoduleInProof_30, PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : SubringElimCondition => h n) c := ⟨1 + n ^ 2 + n + n * n + 1, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, fun D r M w z Δ hn hM E A M' k a y singleMembership M0 d f v => by
  obtain ⟨β, hβ⟩ := (adjoinIffDetMatrix D).1
  obtain ⟨cd, c⟩ := ex adjoinIffDetMatrix hβ
  have S : IsSymmSubCondition M' w z (valuationSubringInProof_3 k) (fun y (o : Option _) => o.elim (a y) (z y)) some := ⟨fun o => by
    cases o; exacts [f, (mul_one w).symm ▸ subringInProof_38 (E.isHomogeneousIdentity _) d], fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨m, l, H, h1, -, h2, -⟩ := c.aevalEquivEqMinpoly E S (asIdealEqP E M0 E.pos.2.2.2.1 S.isHomogeneousIdentity le_rfl) (xMemT_2 E M0 S singleMembership) (k := k) (isWeightedHomogeneous_X ℂ _ none)
  refine algebraicIndependentAlgebraic_2 h1 (by simpa only [eval_X, Option.elim_none] using h2) v ((Nat.mul_le_mul_right _ l).trans ?_)
  have h1 : existsFderivContDiff D ≤ n := (Nat.div_le_self _ _).trans ((Matrix.rank_le_width _).trans hn)
  have h2 := E.pos.2.2.2.2
  generalize existsFderivContDiff D = e at h1 ⊢
  have p : ∀ {a i j}, a ≤ Δ + M' + k + 2 → i ≤ j → a ^ i ≤ (Δ + M' + k + 2) ^ j := fun a b =>
    (Nat.pow_le_pow_left a _).trans (Nat.pow_le_pow_right (by omega) b)
  simp only [pow_add, pow_one, pow_mul]
  refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (p (by omega) (by gcongr))) (p (by omega) h1))
    ((Nat.pow_le_pow_right (by omega) h1).trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self.trans_le (p (by omega) h1)) _))) (by omega)⟩
end PureShimura.AlgebraicCoordinates.H.F
namespace PureShimura.AlgebraicCoordinates.H
open MvPolynomial W V K Filter
open Sum (inl inr)
open BaseChangeLmulCharpolyBaseChangeTheory (subringInProof_16)
open SiegelModularVarieties.F (AlgebraicNumbersImpl)
variable {e Q : ℕ} {κ : Type} [Fintype κ]
theorem constantZeroNumGt (e n c : ℕ) (fr : PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : CharZeroIsAlgClosedCondition_8 => h e (n + e)) c) : PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : CharZeroIsAlgClosedCondition_8 => yEqElim h e n) c := by
  intro κ _ ω j o o' q Q w B hn h f r Y hX
  obtain ⟨m, m', analyticAtGtPolynomial⟩ := h.prodLeNorm
  obtain ⟨LatticeSubmoduleCondition, placeValuation_2, constantZeroImpl⟩ := h.num
  let ι : Fin e → κ ⊕ Fin e := fun i => inl (j i)
  let a : MvPolynomial (κ ⊕ Fin e) subringInProof_16 := X (inl o) * (∏ i, rename ι (q i)) ^ w
  let a' : MvPolynomial (κ ⊕ Fin e) subringInProof_16 := X (inl o') * (∏ i, X (inr i)) ^ w
  let b := fun l : Fin e × (Fin Q ⊕ Fin 2) => rename ι (l.2.elim (fun i : Fin Q => (mvPolynomialPolynomial_2 l.1 (q l.1)).coeff (Q - i) * q l.1 ^ (Q - i - 1))
    fun _ => q l.1)
  let b' := fun l : Fin e × (Fin Q ⊕ Fin 2) => l.2.elim (fun i : Fin Q => (X (inr l.1) : MvPolynomial (κ ⊕ Fin e) subringInProof_16) ^ (Q - i))
    fun c : Fin 2 => X (inr l.1) * (X (ι l.1) - ((c : ℕ) : MvPolynomial (κ ⊕ Fin e) subringInProof_16))
  have e1 : ∀ v : κ ⊕ Fin e → ℂ, ez v a / ez v a' = v (inl o) / v (inl o') * (∏ i, ez (v ∘ ι) (q i) / v (inr i)) ^ w := fun v => by
    simp only [a, a', map_mul, map_pow, map_prod, eval₂Hom_X', eval₂Hom_rename, Finset.prod_div_distrib, div_pow, mul_div_mul_comm]
  have e2 : ∀ v : κ ⊕ Fin e → ℂ, (∀ i, ez (v ∘ ι) (q i) ≠ 0) → ∀ l, ez v (b l) / ez v (b' l) =
      traceEqZero q Q (v ∘ ι) (fun i => ez (v ∘ ι) (q i) / v (inr i)) l := fun v u ⟨i, l⟩ => by
    obtain l | l := l <;> simp only [b, b', traceEqZero, Sum.elim_inl, Sum.elim_inr, eval₂Hom_rename, evalIdentity_98]
    · rw [Polynomial.coeff_map, map_mul, map_pow, map_pow, eval₂Hom_X', pow_sub₀ _ (u i) (by omega : 1 ≤ Q - l), div_pow]
      ring
    · simp [div_div]
  have pairIdentity : ∀ i, f i ≠ 0 := fun i => fNeZero_2 ((evalIdentity_98 (j := i) _ _).trans_ne (h.mNePolynomial i).2.1) ((evalIdentity_94 _ _ _).trans (r i))
  have u0 : ∀ i, ez (ω ∘ j) (q i) / f i ≠ 0 := fun i => div_ne_zero (h.mNePolynomial i).2.1 (pairIdentity i)
  have x0 : ∀ i (c : Fin 2), ω (j i) - (c : ℕ) ≠ 0 := fun i c z => (h.mNePolynomial i).2.1 ((h.mNePolynomial i).2.2 _ c (sub_eq_zero.1 z))
  have e3Impl : (fun i => ez (ω ∘ j) (q i) / (ez (ω ∘ j) (q i) / f i)) = f := funext fun i => div_div_cancel₀ (h.mNePolynomial i).2.1
  have b0Impl : 0 ≤ B + Q := by positivity
  have s0 : ∀ {g : MvPolynomial (κ ⊕ Fin e) subringInProof_16} {B' Q'}, TotalDegreeCondition B' Q' g → B' ≤ B + Q → Q' ≤ Q → submoduleInProof_106 (B + Q) Q 1 g := fun u v v' =>
    u.le (by simpa using v) (by simpa using v')
  have s1 : ∀ i : κ ⊕ Fin e, submoduleInProof_106 (B + Q) Q 1 (X i) := fun i => s0 (by simpa using mvPolynomialSubring_3 i 0) b0Impl LatticeSubmoduleCondition
  have s2 : ∀ i, submoduleInProof_106 (B + Q) Q 1 (rename ι (q i)) := fun i => s0 ((h.mNePolynomial i).1.supportEqAlgebraMap ι) (by simp) le_rfl
  have n1 : 1 + e * w ≤ (e + 1) * (Q + 2) ∧ Q + 2 ≤ (e + 1) * (Q + 2) := ⟨by nlinarith, by nlinarith⟩
  have n2Impl : e * (Q + 2) ≤ (e + 1) * (Q + 2) := by nlinarith
  generalize (e + 1) * (Q + 2) = n₀ at n1 n2Impl hX
  have toNNRealSubmodule : n₀ ≤ n₀ * Q ∧ Q * Q ≤ n₀ * Q := ⟨Nat.le_mul_of_pos_right _ LatticeSubmoduleCondition, Nat.mul_le_mul_right _ (by omega)⟩
  have powBoundInProof_3 : B + Q + Q ≤ n₀ * (B + Q) := by
    have : (2 : ℝ) ≤ n₀ := by exact_mod_cast le_add_self.trans n1.2
    nlinarith
  have addLePow := (Nat.le_mul_self Q).trans toNNRealSubmodule.2
  have s3Impl : ∀ l, submoduleInProof_106 (B + Q) Q n₀ (b l) ∧ submoduleInProof_106 (B + Q) Q n₀ (b' l) ∧ ez (Sum.elim ω fun i => ez (ω ∘ j) (q i) / f i) (b' l) ≠ 0 := by
    rintro ⟨i, l | l⟩ <;> simp only [b, b', Sum.elim_inl, Sum.elim_inr, map_mul, map_pow, map_sub, map_natCast, eval₂Hom_X']
    exacts [⟨((s0 (((h.mNePolynomial i).1.mvPolynomialPolynomial_2 _).supportEqAlgebraMap ι) le_rfl le_rfl).mul ((s2 i).pow _)).le b0Impl (by omega), ((s1 _).pow _).le b0Impl (by omega),
      pow_ne_zero _ (u0 i)⟩, ⟨(s2 i).le b0Impl (by omega), ((s1 _).mul (s0 (mvPolynomialSubring_3 _ l) b0Impl LatticeSubmoduleCondition)).le b0Impl (by omega), mul_ne_zero (u0 i) (x0 i l)⟩]
  have e4 := e2 (Sum.elim ω fun i => ez (ω ∘ j) (q i) / f i) fun i => (h.mNePolynomial i).2.1
  have e5 := e1 (Sum.elim ω fun i => ez (ω ∘ j) (q i) / f i)
  replace e4 := fun l => (e4 l).trans (congrArg (traceEqZero q Q (ω ∘ j) · l) e3Impl)
  replace e5 := e5.trans (congrArg (fun g : Fin e → ℂ => ω o / ω o' * (∏ i, g i) ^ w) e3Impl)
  rw [hX, ← e5, ← funext e4]
  refine fr _ _ _ ι _ _ (e * m) _ a a' ((∏ i, rename ι (q i)) ^ (m + 1)) (X (inl o') ^ m' * (∏ i, X (inr i)) ^ m * ∏ i, rename ι (q i))
    b b' (by simpa using hn) (by simpa using n2Impl.trans toNNRealSubmodule.1) (by omega) (Nat.succ_pos _) (by positivity) h.ind.1 (Sum.rec (fun o => ⟨algLeCard (h.alg o).1 addLePow,
      (h.alg o).2.le (by linarith [Q.cast_nonneg (α := ℝ)]) addLePow⟩) fun i => (pNeNatDegree_8 (h.mNePolynomial i).1 (h.mNePolynomial i).2.1 (r i)).imp (algLeCard · toNNRealSubmodule.2)
        (·.le powBoundInProof_3 addLePow)) (((s1 _).mul ((submoduleMembership_71 _ s2).pow w)).le b0Impl (by simpa using n1.1))
    (((s1 _).mul ((submoduleMembership_71 _ fun i => s1 _).pow w)).le b0Impl (by simpa using n1.1)) ?_ ?_ s3Impl (fun i => ⟨(i, inr 0), (i, inr 1), ?_, ?_⟩)
    fun N₀ => (analyticAtGtPolynomial N₀).imp fun N ⟨u, K, K0, analyticAtGtPolynomial⟩ => ⟨u, K * (Q + 1) ^ (e * w * N + e * m), by positivity, fun v hvImpl v1 v2 ρ r1 r2 => ?_⟩
  · simp only [a', map_mul, map_pow, map_prod, eval₂Hom_X']
    exact mul_ne_zero h.ind.2 (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => u0 i))
  · simp only [map_pow, map_prod, eval₂Hom_rename]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => (h.mNePolynomial i).2.1)
  · exact (eval₂Hom_rename _ _ _ _).trans_ne (h.mNePolynomial i).2.1
  · have := x0 i 0
    have := x0 i 1
    simp only [e4, traceEqZero, ι, Sum.elim_inl, Sum.elim_inr, Function.comp]
    field_simp
    simp
  · rw [e1]
    simp only [a', map_mul, map_pow, map_prod, eval₂Hom_X', eval₂Hom_rename] at v1 v2 ⊢
    have t0 := fun i => Finset.prod_ne_zero_iff.1 (ne_zero_pow m.succ_ne_zero v2) i (Finset.mem_univ i)
    obtain ⟨g, g1, g2⟩ := analyticAtGtPolynomial (v ∘ inl) (aevalEqZero_18.2 fun R z => (aeval_rename _ _ R).symm.trans (aevalEqZero_18.1 hvImpl _
      ((aeval_rename _ _ R).trans z))) (left_ne_zero_of_mul v1) t0
    have continuousLinearMapInProof : ‖∏ i, ez (v ∘ ι) (q i) / v (inr i)‖ ≤ ((Q + 1) * ρ) ^ e * ‖∏ i, g i‖ := by
      rw [norm_prod, norm_prod, ← Fin.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
      have c0 := (evalIdentity_98 (j := i) _ _).trans_ne (t0 i)
      have c1 := (evalIdentity_94 _ _ _).trans (g1 i)
      have := NsmulLeNsmulLeftAddNsmulTheory.pNeNatDegree _ _ _ Q ρ _ (zero_le_one.trans r1) (fun l _ => l.2) (fun l _ => ((congrArg norm (e2 v t0 (i, inl l))).ge.trans
        (r2 (i, inl l)).2).trans (le_self_pow₀ r1 (Nat.sub_ne_zero_of_lt l.2))) (evalEqZero_8 c0 (Polynomial.natDegree_map_le.trans
          (natDegreeLeTotalDegree_3.1.trans (h.mNePolynomial i).1.1)) c1 (ez (v ∘ ι) (q i) / v (inr i)))
      rwa [norm_div _ (g i), div_le_iff₀ (norm_pos_iff.2 (fNeZero_2 c0 c1)), Finset.card_fin] at this
    have subgroupInProof_2 : ∏ i, ez (v ∘ ι) (q i) = (∏ i, ez (v ∘ ι) (q i) / v (inr i)) * ∏ i, v (inr i) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => (div_mul_cancel₀ _ (left_ne_zero_of_mul (by simpa [b'] using (r2 (i, inr 0)).1 :
        v (inr i) * v (ι i) ≠ 0))).symm
    exact mulDivAssocDivLtIffLt r1 K0 g2 continuousLinearMapInProof subgroupInProof_2
end PureShimura.AlgebraicCoordinates.H
namespace PureShimura.AlgebraicCoordinates.H.Y
open MvPolynomial W K Filter
open BaseChangeLmulCharpolyBaseChangeTheory (subringInProof_16)
theorem logConditionGt_2 {e n c c' : ℕ} (h1 : PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : CharZeroIsAlgClosedCondition_8 => yEqElim h e n) c) (h2 : PureShimuraBounds.ContainsSpecialLinearCardCondition_7.PbImpl c' fun x => x ^ e * ((e + 1) * (x + 2) * x + (e + 1) * (x + 2) * x + 2) ^ c +
      ((e + 1) * (x + 2) * x + (e + 1) * (x + 2) * x + 2) ^ c + (e * x + 1) * x) :
    PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : LogCondition_5 => h e n) c' := by
  intro κ _ ω j o o' q Q w B hn h
  obtain ⟨LatticeSubmoduleCondition, placeValuation_2, constantZeroImpl⟩ := h.num
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = _ := ⟨_, rfl⟩
  choose! d d0 hd le using fun f r => h1 κ ω j o o' q Q w B hn h f r X hX
  have xNeZeroIsHomogeneousXNotMem : 0 ≤ X := hX ▸ by positivity
  have valuationLePow : (Q ^ e : ℕ) * X + X + (e * w + 1 : ℕ) * (Q : ℝ) ≤ (Q + B + 2) ^ c' := by
    refine le_trans ?_ ((le_abs_self _).trans (h2 _ (by positivity)))
    have a : (Q : ℝ) ≤ Q + B := le_add_of_nonneg_right constantZeroImpl
    have a' : (w : ℝ) ≤ Q + B := (Nat.cast_le.2 placeValuation_2).trans a
    rw [hX, add_comm B]
    push_cast
    gcongr
  have n0 := fun i => (h.mNePolynomial i).2.1
  have n1 := fun i => (h.mNePolynomial i).1.1
  have n2Impl := fun i => (h.mNePolynomial i).2.2
  clear h h1 hX
  generalize ω ∘ j = x at *
  have toNNRealSubmodule : ∀ i (c : Fin 2), (c : ℕ) - x i ∈ (evalEqSuccAbove q x i).roots := fun i c => (submoduleMembership_30 (n0 i)).2 (n2Impl i _ c (by simp))
  let F := Fintype.piFinset fun i => (evalEqSuccAbove q x i).roots.toFinset
  have mF : ∀ f, f ∈ F ↔ SingleSubmoduleCondition q x f := fun f => Fintype.mem_piFinset.trans (forall_congr' fun i => Multiset.mem_toFinset.trans (submoduleMembership_30 (n0 i)))
  have hz : ∀ s ⊆ F, PowLePowRightOneLeTwoCondition ((Q ^ e : ℕ) * X) (∏ f ∈ s, d f) := fun s l => (cardMembership_7 s fun f m => hd f ((mF f).1 (l m))).imp_right fun u σ =>
    (u σ).trans (by
      gcongr
      exact (Finset.card_le_card l).trans ((Fintype.card_piFinset _).trans_le ((Finset.prod_le_pow_card _ _ _ fun i _ =>
        (rootsLeTotalDegree i).trans (n1 i)).trans_eq (by simp))))
  have sp : ∀ f ∈ F, (∏ f ∈ F, d f) * (ω o / ω o') * (∏ i, f i) ^ w = (∏ f ∈ F.erase f, d f) * (d f * (ω o / ω o' * (∏ i, f i) ^ w)) :=
    fun f m => by rw [← F.prod_erase_mul d m]; ring
  have valuationSubringInProof_2 : ∀ (a : ℂ) i (c : Fin 2), a / (x i - (c : ℕ)) = -(a / ((c : ℕ) - x i)) := fun a i c => by rw [← neg_sub, div_neg]
  refine ⟨∏ f ∈ F, d f, Finset.prod_ne_zero_iff.2 fun f m => d0 f ((mF f).1 m), (hz F le_rfl).imp_right fun u σ => (u σ).trans
    (Real.exp_le_exp.2 (le_trans (by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)) valuationLePow)), fun O => ?_, fun φ => ?_⟩
  · choose f m k using fun i => (evalEqSuccAbove q x i).roots.toFinset.exists_min_image O.valuation ⟨_, Multiset.mem_toFinset.2 (toNNRealSubmodule i 0)⟩
    replace m := Fintype.mem_piFinset.2 m
    have k : ∀ i, ∀ r ∈ (evalEqSuccAbove q x i).roots, f i / r ∈ O := fun i r u => (O.valuation_le_one_iff _).1 (by
      rw [map_div₀]; exact div_le_one_of_le₀ (k i r (Multiset.mem_toFinset.2 u)) zero_le)
    refine ⟨f, (mF f).1 m, sp f m ▸ mul_mem (dMemO (hz _ (F.erase_subset f)) O) ?_⟩
    refine (by simpa only [one_pow, one_mul] using ·) ((le f ((mF f).1 m)).1 O 1 ?_)
    rintro (_ | ⟨i, l | l⟩) <;> rw [one_mul]
    exacts [one_mem O, coeffMemO (O := O.toSubring) (coeffNeZero_8 (n0 i)) (k i) _, (congrArg (· ∈ O) (valuationSubringInProof_2 _ i l)).mpr (neg_mem (k i _ (toNNRealSubmodule i l)))]
  · choose f m k using fun i => (evalEqSuccAbove q x i).roots.toFinset.exists_min_image (‖φ ·‖) ⟨_, Multiset.mem_toFinset.2 (toNNRealSubmodule i 0)⟩
    replace m := Fintype.mem_piFinset.2 m
    have k : ∀ i, ∀ r ∈ (evalEqSuccAbove q x i).roots, ‖φ (f i / r)‖ ≤ 1 := fun i r u => by
      rw [map_div₀, norm_div]; exact div_le_one_of_le₀ (k i r (Multiset.mem_toFinset.2 u)) (norm_nonneg _)
    refine ⟨f, (mF f).1 m, le_trans ?_ (Real.exp_le_exp.2 valuationLePow)⟩
    have t : (2 : ℝ) ^ Q ≤ Real.exp Q := by
      rw [← Real.exp_one_pow]; exact pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) Q
    have t' : 1 ≤ Real.exp Q := Real.one_le_exp (by positivity)
    rw [sp f m, map_mul, norm_mul, add_assoc, Real.exp_add, Real.exp_add, Real.exp_nat_mul (Q : ℝ)]
    refine mul_le_mul ((hz _ (F.erase_subset f)).2 φ) (((le f ((mF f).1 m)).2 φ).trans ?_) (norm_nonneg _) (by positivity)
    gcongr
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 ?_
    rintro (_ | ⟨i, l | l⟩)
    exacts [by simpa using t', (maxBound_3 (coeffNeZero_8 (n0 i)) ((natDegreeLeTotalDegree_6 i).trans (n1 i)) φ (k i) _).trans t,
      (congrArg (‖φ ·‖) (valuationSubringInProof_2 _ i l)).trans_le (by rw [map_neg, norm_neg]; exact (k i _ (toNNRealSubmodule i l)).trans t')]
theorem submoduleGtPow_2 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) {e c : ℕ} (_ : e ≤ submoduleInProof_30) (_ : c ≤ PureShimuraBounds.A 42 submoduleInProof_30) : PureShimuraBounds.ContainsSpecialLinearCardCondition_7.PbImpl (PureShimuraBounds.A 60 submoduleInProof_30) fun x => x ^ e * ((e + 1) * (x + 2) * x + (e + 1) * (x + 2) * x + 2) ^ c +
      ((e + 1) * (x + 2) * x + (e + 1) * (x + 2) * x + 2) ^ c + (e * x + 1) * x := by
  repeat' first | (with_reducible first | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.primrecEqAdd factorialBoundIdentity | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.pm factorialBoundIdentity | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.finrankEqSubmodule factorialBoundIdentity | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.toAddSubgroupAddMonoidHom factorialBoundIdentity | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationEqOne_3 factorialBoundIdentity | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.subInProof_7 factorialBoundIdentity | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.existsIsUnitFactorial_2 factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity) | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_›
theorem logConditionGt {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) {e n : ℕ} (a : e ≤ submoduleInProof_30) (b : n ≤ submoduleInProof_30) : ∃ c ≤ PureShimuraBounds.A 60 submoduleInProof_30, PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : LogCondition_5 => h e n) c :=
  let ⟨c, l, h⟩ := F.existsSubmodule_42 (PureShimuraBounds.ValInvImpTheory.factorialBound (j := 1) factorialBoundIdentity) (PureShimuraBounds.ValInvImpTheory.powIdentity_2 a) (PureShimuraBounds.ValInvImpTheory.ad (j := 0) factorialBoundIdentity b a)
  ⟨_, le_rfl, logConditionGt_2 (constantZeroNumGt e n c h) (submoduleGtPow_2 factorialBoundIdentity a (l.trans_eq PureShimuraBounds.ValInvImpTheory.addIdentity_4))⟩
end PureShimura.AlgebraicCoordinates.H.Y
namespace PureShimura.AlgebraicCoordinates.H.Y
open MvPolynomial W K MeasureTheory IntermediateField
open BaseChangeLmulCharpolyBaseChangeTheory (subringInProof_16)
open SiegelModularVarieties.F (AlgebraicNumbersImpl)
theorem evalIdentity_380 {e c c₁ c₂ : ℕ} (ar : PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : NumberFieldFinrankCondition_71 => h e) c₁) (rk : PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : LamCondition_14 => h e) c₂) (hc : PureShimuraBounds.ContainsSpecialLinearCardCondition_7.PbImpl c fun x => e.factorial * (((x + 2) ^ c₂ + 2 * (e * (e * x)) + 2) ^ c₁) ^ e) :
    SubfieldIntermediateFieldCondition e c := by
  classical
  intro n Q Q₁ w ν B t x δ b F E₀ q g d hF hb fd existsCastSubmatrix natDegreeBound h₀ logLeNatAbs
  obtain ⟨E, _, m, l⟩ := finiteDimensionalEqFinrank d E₀ hF hb fd existsCastSubmatrix natDegreeBound
  have h := fun j => And.intro (h₀ j).2.2.2.1 (And.intro (h₀ j).2.2.1 (h₀ j).2.2.2.2)
  have z : ∀ j, (mvPolynomialPolynomial_2 j (q j)).map (ez x) ≠ 0 := fun j y => (h j).2.1 ((evalIdentity_98 _ x).symm.trans (by rw [y, Polynomial.coeff_zero]))
  have rtImpl : ∀ j f, ((mvPolynomialPolynomial_2 j (q j)).map (ez x)).eval f = 0 → SubmoduleMatrixCondition Q x f := fun j f =>
    polynomialNotForall (z j) (natDegreeLeTotalDegree_3.1.trans (h j).1) fun n => (natDegreeLeTotalDegree_3.2 n).trans (h j).1
  refine ⟨fun O o => ?_, fun σ => ?_⟩
  · obtain ⟨f, r, a⟩ := logLeNatAbs.1 O
    obtain ⟨ε, -, y⟩ := triImpl (δ := δ) (fun j => (h j).2) r
    have : (((Q.factorial ^ n * ν * Q.factorial : ℕ) : ℂ) • Matrix.of fun i j => δ i (f j) / f j).det ∈ O := by
      rw [Matrix.det_apply']
      exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun j _ => (polynomialIdentity_2 d E l (fun j => m _ (h₀ j).1)
        (rtImpl j _ ((evalIdentity_94 _ _ _).trans (r j)))).2 O o _ (mem_adjoin_simple_self E _) _)
    rw [Matrix.det_smul, Fintype.card_fin] at this
    convert mul_mem (mul_mem a (pow_mem this w)) (pow_mem (intCast_mem O ε) w) using 1
    rw [y, matrixIdentity_10]
    push_cast
    ring
  let R := Finset.univ.biUnion fun j => ((mvPolynomialPolynomial_2 j (q j)).map (ez x)).roots.toFinset
  refine (algebraMapGt (Finset.univ ×ˢ R) (a := fun i => δ i.1 i.2 / i.2) (N := e * (e * Q)) (by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ ((Finset.card_biUnion_le_card_mul _ _ Q fun j _ => (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans (natDegreeLeTotalDegree_3.1.trans (h j).1)))).trans (by simp)))
    (fun i v => ar t δ _ _ _ _ d (rk _ t x (Q + Q₁) _ (fun j => algLeCard (h₀ j).2.1 le_add_self) ((Finset.mem_biUnion.1 (Finset.mem_product.1 v).2).elim fun j y =>
      algLeCard (rtImpl j _ (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.1 y.2))) le_self_add))) σ).imp fun S s => ⟨s.1, fun φ u v w' => ?_⟩
  obtain ⟨f, r, a⟩ := logLeNatAbs.2 φ
  obtain ⟨ε, e1, y⟩ := triImpl (δ := δ) (fun j => (h j).2) r
  have := Matrix.det_le (A := φ.toRingHom.mapMatrix (Matrix.of fun i j => δ i (f j) / f j)) (abv := NormedField.toAbsoluteValue ℂ)
    fun i j => s.2 φ u v w' (i, f j) (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _,
      Multiset.mem_toFinset.2 ((Polynomial.mem_roots (z j)).2 ((evalIdentity_94 _ _ _).trans (r j)))⟩⟩)
  rw [← RingHom.map_det, Fintype.card_fin, nsmul_eq_mul] at this
  rw [y, show g * (ε * ((∏ j, f j) * matrixIdentity_10 δ f)) ^ w = g * (∏ j, f j) ^ w * (ε * matrixIdentity_10 δ f) ^ w by ring, map_mul, norm_mul, map_pow φ (_ * _),
    norm_pow, map_mul φ (ε : ℂ), norm_mul, map_intCast, Complex.norm_intCast, pow_mul]
  refine mul_le_mul a (pow_le_pow_left₀ (by positivity) ((mul_le_of_le_one_left (norm_nonneg _) (by exact_mod_cast e1)).trans
    (this.trans (le_trans ?_ ((le_abs_self _).trans (hc (Q + Q₁) (by positivity)))))) w) (by positivity) (by positivity)
  have q1Impl : (Q : ℝ) ≤ Q + Q₁ := le_add_of_nonneg_right Q₁.cast_nonneg
  push_cast
  gcongr
theorem submoduleGtFactorial {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) {e c₁ c₂ : ℕ} (_ : e ≤ submoduleInProof_30) (_ : c₁ ≤ PureShimuraBounds.A 3 submoduleInProof_30) (_ : c₂ ≤ PureShimuraBounds.A 3 submoduleInProof_30) : PureShimuraBounds.ContainsSpecialLinearCardCondition_7.PbImpl (PureShimuraBounds.A 20 submoduleInProof_30) fun x => e.factorial * (((x + 2) ^ c₂ + 2 * (e * (e * x)) + 2) ^ c₁) ^ e := by
  repeat' first | (with_reducible first | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.primrecEqAdd factorialBoundIdentity | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.pm factorialBoundIdentity | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.finrankEqSubmodule factorialBoundIdentity | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.toAddSubgroupAddMonoidHom factorialBoundIdentity | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationEqOne_3 factorialBoundIdentity | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.subInProof_7 factorialBoundIdentity | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.existsIsUnitFactorial_2 factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity) | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_›
theorem existsSubmodule_22 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (tb : MvPolynomialVolumeCondition) {e : ℕ} (a : e ≤ submoduleInProof_30) : ∃ c ≤ PureShimuraBounds.A 20 submoduleInProof_30, SubfieldIntermediateFieldCondition e c :=
  let ⟨_, l, h⟩ := EqZeroOfDvdOfEvalOfRealLeOneTheory.existsSubmodule_11 factorialBoundIdentity tb a
  let ⟨_, l', h'⟩ := CardMulLeLeDivIffMulLeTheory.existsSubmodule_9 factorialBoundIdentity a
  ⟨_, le_rfl, evalIdentity_380 h h' (submoduleGtFactorial factorialBoundIdentity a l l')⟩
end PureShimura.AlgebraicCoordinates.H.Y

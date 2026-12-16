import P.PureShimuraBounds.ZariskiClosureBounds.CommuteIdentityImp
import P.PureShimuraBounds.ZariskiClosureBounds.One

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.primePadicAlgCl_2
open Set AckLeAckLtAckRightTheory MvPolynomial
attribute [local irreducible] finrankEqSubmodule
variable {K : Type} [Field K] {R x : ℕ}
theorem matrixAck {σ : Type} {P Q : MvPolynomial σ K} (p : matrixInProof_9 R P) (q : matrixInProof_9 R Q) (o : 2 ≤ R) : matrixInProof_9 (finrankEqSubmodule^[8] R) (P - Q) :=
  ⟨(totalDegree_sub P Q).trans ((max_le p.1 q.1).trans (xLePow_2 8 R)), fun m => by
    have g := (mvPolynomialGtPow (K := K) o).st
    rw [sub_eq_add_neg]
    exact ((g 1 _ (g 0 _ (p.2 m)).1).2.2 _ (g 0 _ (q.2 m)).2.1).1⟩
theorem matrixDerivative {σ : Type} [Fintype σ] {P : MvPolynomial σ K} (p : matrixInProof_9 R P) (o : 2 ≤ R) (i : σ) : matrixInProof_9 (finrankEqSubmodule^[4] R) (pderiv i P) :=
  ⟨(pderivLeTotalDegree_5 i P).trans (p.1.trans (xLePow_2 4 R)), fun m => by
    rw [coeff_pderiv]
    by_cases h : m + Finsupp.single i 1 ∈ P.support
    · have := degBoundInProof p.1 h i
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
      exact subringCard_2 (p.2 _) (by simpa using subringInProof_14 (K := K) (c := m i + 1) (abs_le.2 ⟨by omega, by omega⟩) (by omega : 1 ≤ R)) o
    · rw [notMem_support_iff.1 h, zero_mul]; exact subringCard ((by omega : 1 ≤ R).trans (xLePow_2 4 R))⟩
theorem ofIsomorphicEquiv {a b : ℕ} (p : a ≤ x) (q : b ≤ x) : a * b ≤ finrankEqSubmodule x := (Nat.mul_le_mul (by omega) (by omega)).trans (idealLeValuationBound x)
variable {T : intermediateFieldInProof K} {α β : Type} [LstSubgroupCondition K α] [LstSubgroupCondition K β] {w : T.W} (a : α)
def polynomialInProof_4 (R : ℕ) (a : α) : Set (Polynomial K) := aevalIdentity_2 (LstSubgroupCondition.e a) '' {P | matrixInProof_9 R P}
theorem aevalIdentityIdentity_67 (P : MvPolynomial (LstSubgroupCondition.ι K (α × K)) K) (t : K) : (aevalIdentity_2 (LstSubgroupCondition.e a) P).eval t = PureShimuraBounds.ev (a, t) P :=
  (aevalIdentityEqMvPolynomial _ P t).trans (congrArg (eval · P) (funext fun i => by cases i <;> rfl))
variable {a} in
theorem polynomialMatrix {R' : ℕ} (l : R ≤ R') : cardEqNatDegree (K := K) (polynomialInProof_4 R a) ⊆ cardEqNatDegree (polynomialInProof_4 R' a) := fun _ ⟨f, ⟨P, p, e⟩, h⟩ => ⟨f, ⟨P, matrixInProof_46 p l, e⟩, h⟩
variable [CharZero K]
theorem polynomialNotForall {b : β} (h : ∀ j, LstSubgroupCondition.e (K := K) b j ∈ cardEqNatDegree (polynomialInProof_4 R a)) : SubmoduleMatrixCondition K R a b := fun j => by
  obtain ⟨_, ⟨P, p, rfl⟩, o, e⟩ := h j
  exact ⟨P, p, aevalIdentityIdentity_67 a P _ ▸ e, (not_forall.1 (mt (Polynomial.zero_of_eval_zero _) o)).imp fun t n => aevalIdentityIdentity_67 a P t ▸ n⟩
theorem ncardLePow_3 (R : ℕ) : {z : K | IsAlgebraicSubringCondition R z}.ncard ≤ finrankEqSubmodule^[3] R := by
  have f := AddSubmonoidSubmoduleCarrier.fin (d := R) (finite_Icc (-R : ℤ) R)
  have t := ncardBound_5 (f.image (Polynomial.map (algebraMap ℤ K)))
  have := idealLeValuationBound R
  have s : {z : K | IsAlgebraicSubringCondition R z} ⊆ cardEqNatDegree (Polynomial.map (algebraMap ℤ K) '' AddSubmonoidSubmoduleCarrier R (Icc (-R : ℤ) R)) := fun z ⟨P, o, d, c, e⟩ =>
    ⟨_, ⟨P, ⟨d, fun i => abs_le.1 (c i)⟩, rfl⟩, (Polynomial.map_ne_zero_iff (algebraMap ℤ K).injective_int).2 o,
      (Polynomial.eval_map_algebraMap P z).trans e⟩
  refine (ncard_le_ncard s t.1).trans ((t.2 R (by
      rintro _ ⟨P, p, rfl⟩; exact Polynomial.natDegree_map_le.trans p.1)).trans (ofIsomorphicEquiv ((ncard_image_le f).trans
        ((ncardBound_6 (finite_Icc _ _) R).trans (derivIdealSheafIterate_pow_le (x := finrankEqSubmodule R) ?_ (by nlinarith)))) (xLePow_2 2 R)))
  rw [← Finset.coe_Icc, ncard_coe_finset, Int.card_Icc]
  have : 2 * R ≤ finrankEqSubmodule R := by nlinarith
  omega
theorem polynomialInProof_59 (c : contDiffAtEqFderiv K α ≤ R) : (polynomialInProof_4 (K := K) R a).Finite ∧ (cardEqNatDegree (K := K) (polynomialInProof_4 R a)).ncard ≤ finrankEqSubmodule^[5] R := by
  obtain ⟨f, n⟩ := countableMemPts (σ := LstSubgroupCondition.ι K α ⊕ Unit) (polynomialBUnionRootsFinite (K := K) R) R
  exact ⟨f.image _, ((ncardBound_5 (f.image _)).2 R (by rintro _ ⟨P, p, rfl⟩; exact (aevalIdentityLeTotalDegree_2 _ P).trans p.1)).trans (ofIsomorphicEquiv
    ((ncard_image_le f).trans (n.trans (derivIdealSheafIterate_pow_le ((ncardLePow_3 R).trans (Nat.le_add_right _ 2)) ((derivIdealSheafIterate_pow_le (x := R) (by omega)
      (by rw [Fintype.card_sum]; exact add_le_add c (by simp))).trans ((xLePow_2 2 _).trans (Nat.le_add_right _ 2)))))) (xLePow_2 4 R))⟩
theorem ackMembership (o : One (T.r w)) (l : 45 ≤ x) (c : contDiffAtEqFderiv K α < x) (z : K) :
    (z ∈ cardEqNatDegree (polynomialInProof_4 (ack 4 (ack 4 x)) a) ∨ ¬ {z' | Eqv T x w (a, z) w (a, z')}.Countable) ∧
      ∃ z' ∈ cardEqNatDegree (polynomialInProof_4 (ack 4 (ack 4 x)) a), Eqv T x w (a, z) w (a, z') := by
  have e : finrankEqSubmodule^[8] (finrankEqSubmodule^[8] (finrankEqSubmodule^[8] x)) ≤ ack 4 (ack 4 x) := (powLeAck_4 24 x).trans (ack_mono_right 4 (le_trans (by omega) (hasDerivAtGtAeval le_rfl)))
  have y := xLePow_2 8 x
  by_cases h : z ∈ cardEqNatDegree (polynomialInProof_4 (finrankEqSubmodule^[8] x) a)
  · exact have := polynomialMatrix ((xLePow_2 8 _).trans ((xLePow_2 8 _).trans e)) h; ⟨.inl this, z, this, fun _ _ _ _ => .rfl⟩
  obtain ⟨f, n⟩ := polynomialInProof_59 a (c.le.trans y)
  obtain ⟨Y, y1Impl, y2, z', hRLeY, maxInProof⟩ := o.completionIdentity _ f z h
  have t : Y ⊆ {z' | Eqv T x w (a, z) w (a, z')} := fun z' m P Q p q => by
    have := y1Impl z' m _ ⟨_, matrixAck p q (by omega), rfl⟩
    rwa [aevalIdentityIdentity_67, aevalIdentityIdentity_67, PureShimuraBounds.ev, PureShimuraBounds.ev, map_sub, map_sub, ← o.sub, ← o.sub] at this
  refine ⟨.inr (mt (·.mono t) y2), z', polynomialMatrix e ?_, t hRLeY⟩
  generalize finrankEqSubmodule^[8] x = s at *
  have u := xLePow_2 8 s
  obtain ⟨m, b, rfl⟩ | ⟨_, ⟨P, p, rfl⟩, _, ⟨Q, q, rfl⟩, _, b, d⟩ := maxInProof
  · have := (b.trans n).trans (powBoundInProof_27 (show 5 ≤ 8 by omega) s)
    exact ⟨Polynomial.X - .C (m : K), ⟨_, matrixAck (R := finrankEqSubmodule^[8] s) (matrixMvPolynomial_2 (by omega) (.inr ())) (matrixMvPolynomial_4 (subringInProof_14 (c := m)
      (abs_le.2 ⟨by omega, by omega⟩) (by omega))) (by omega), by simp [aevalIdentity_2]⟩, Polynomial.X_sub_C_ne_zero _, by simp⟩
  have r := matrixInProof_99 (σ := LstSubgroupCondition.ι K α ⊕ Unit) (by rw [Fintype.card_sum, Fintype.card_unit]; exact c.trans_le y) p q (by omega)
  refine ⟨_, ?_, d⟩
  obtain rfl | rfl := b
  · exact ⟨_, matrixInProof_46 (matrixDerivative r (by omega) _) (powBoundInProof_27 (show 4 ≤ 8 by omega) (finrankEqSubmodule^[8] s)), by rw [aevalIdentityEqDerivative, map_mul]⟩
  · exact ⟨_, matrixAck (R := finrankEqSubmodule^[8] s) r (matrixMvPolynomial_4 (subringInProof_14 (c := 1) (abs_le.2 ⟨by omega, by omega⟩) (by omega))) (by omega), by simp⟩
end PureShimuraBounds.primePadicAlgCl_2

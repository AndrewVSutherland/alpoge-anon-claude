module
public import P.SmallPlaneModels.ChartEquations.Closed
public import P.SmallPlaneModels.ChartEquations.AevalAevalLeNatDegreeOfNeZero

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {d e n : ℕ} {u v G : R[X][Y]}

theorem coeffConditionArithmeticGt (A : ArithmeticCarrier_4 d → R) : CoeffCondition_5 d (arithmeticGt_3 A) := by
  intro i j hij
  by_contra hlt
  exact hij (coeffEqZero_37 A (by omega))

theorem coeffConditionArithmeticGt_2 (A : ArithmeticCarrier_4 n → R) : CoeffCondition_5 n (arithmeticGt_6 A) := by
  intro i j hij
  by_contra hlt
  exact hij (coeffEqZero_35 A (by omega))

theorem coeffCondition_32 (a : Fin (n + 1) × Fin (n - 1)) : CoeffCondition_5 (2 * n) (arithmeticPolynomial R n a) := by
  intro i j hij
  rw [arithmeticPolynomial, coeff_monomial] at hij
  split_ifs at hij with hj
  · rw [coeff_monomial] at hij
    split_ifs at hij with hi
    · have := a.1.isLt
      have := a.2.isLt
      omega
    · exact absurd rfl hij
  · exact absurd (coeff_zero i) hij

theorem CoeffCondition_5.smul (h : CoeffCondition_5 d u) (c : R) : CoeffCondition_5 d (c • u) := by
  intro i j hij
  simp only [coeff_smul, smul_eq_mul] at hij
  exact h i j (right_ne_zero_of_mul hij)

theorem CoeffCondition_5.arithmeticGt_5 (h : CoeffCondition_5 d u) : CoeffCondition_5 (d - 1) (arithmeticGt_5 u) := by
  intro i j hij
  rw [coeffEqDerivative_6, coeff_derivative] at hij
  have := h (i + 1) j (left_ne_zero_of_mul hij)
  omega

theorem CoeffCondition_5.arithmeticGt_4 (hG : CoeffCondition_5 n G) (h : CoeffCondition_5 d u) : CoeffCondition_5 (n + d - 1) (arithmeticGt_4 G u) := by
  exact ((hG.derivPowerSeries.mul h.arithmeticGt_5).intermediateFieldGt (hG.arithmeticGt_5.mul h.derivPowerSeries)).mono (by omega)

theorem CoeffCondition_5.arithmeticGt (hG : CoeffCondition_5 n G) (h : CoeffCondition_5 d u) (h' : CoeffCondition_5 e v) :
    CoeffCondition_5 (n + d + e) (arithmeticGt G u v) := by
  exact ((h.mul (hG.arithmeticGt_4 h')).mono (by omega)).intermediateFieldGt ((h'.mul (hG.arithmeticGt_4 h)).mono (by omega))

private theorem natDegreeCoeffCondition (hm : G.Monic) (hG : CoeffCondition_5 G.natDegree G) :
    ∀ (k : ℕ) (u : R[X][Y]), u.natDegree < k → CoeffCondition_5 d u → CoeffCondition_5 d (u %ₘ G) := by
  intro k
  induction k with
  | zero => intro u hk; omega
  | succ k ih =>
    intro u hk h
    cases subsingleton_or_nontrivial R with
    | inl hR => exact fun i j hij => absurd (Subsingleton.elim _ _) hij
    | inr hR =>
    rcases eq_or_ne u 0 with rfl | hu0
    · rwa [zero_modByMonic]
    by_cases hlt : u.degree < G.degree
    · rwa [(modByMonic_eq_self_iff hm).2 hlt]
    have hle : G.degree ≤ u.degree := not_lt.1 hlt
    have hN : G.natDegree ≤ u.natDegree := natDegree_le_natDegree hle
    have hud := h.minpolyBound
    set t : R[X][Y] := C u.leadingCoeff * Y ^ (u.natDegree - G.natDegree) with ht
    have hdegImpl := div_wf_lemma ⟨hle, hu0⟩ hm
    have key : u %ₘ G = (u - G * t) %ₘ G := by
      rw [sub_modByMonic, self_mul_modByMonic hm, sub_zero]
    have coeffInProof_52 : CoeffCondition_5 d (u - G * t) := by
      refine h.intermediateFieldGt ((hG.mul ((coeffCondition_9 (h.coeffLeSub u.natDegree)).mul
        (coeffCondition_10.pow (u.natDegree - G.natDegree)))).mono ?_)
      omega
    rw [key]
    rcases eq_or_ne (u - G * t) 0 with h0 | h0
    · rw [h0, zero_modByMonic]
      exact fun i j hij => by simp at hij
    exact ih _ ((natDegree_lt_natDegree h0 hdegImpl).trans_le (Nat.lt_succ_iff.1 hk)) coeffInProof_52

theorem CoeffCondition_5.divModByMonicUnique (hm : G.Monic) (hG : CoeffCondition_5 G.natDegree G) (h : CoeffCondition_5 d u) :
    CoeffCondition_5 d (u %ₘ G) := by
  exact natDegreeCoeffCondition hm hG (u.natDegree + 1) u (Nat.lt_succ_self _) h

theorem CoeffCondition_5.rangeNatDegree_3 {a b c : R[X][Y]} (ha : CoeffCondition_5 e a) (hb : CoeffCondition_5 e b) (hc : CoeffCondition_5 e c) (d : ℕ)
    (q : R[X][Y]) : CoeffCondition_5 (d * e) (rangeNatDegree_3 d q a b c) := by
  refine CoeffCondition_5.mprInProof _ fun j hj => CoeffCondition_5.mprInProof _ fun i hi => ?_
  rw [Finset.mem_range] at hi hj
  have h0 : CoeffCondition_5 0 (algebraMap R R[X][Y] ((q.coeff j).coeff i)) := by
    rw [Polynomial.algebraMap_apply]
    exact coeffCondition_9 (by simp)
  refine (((h0.mul (hb.pow i)).mul (hc.pow j)).mul (ha.pow (d - i - j))).mono (le_of_eq ?_)
  have hd : i + j + (d - i - j) = d := by omega
  calc 0 + i * e + j * e + (d - i - j) * e = (i + j + (d - i - j)) * e := by ring
    _ = d * e := by rw [hd]

theorem mapSumMapMulEq [Algebra R S] [Algebra R T] (f : S →ₐ[R] T) (d : ℕ) (q : R[X][Y]) (a b c : S) :
    f (rangeNatDegree_3 d q a b c) = rangeNatDegree_3 d q (f a) (f b) (f c) := by
  simp only [rangeNatDegree_3, map_sum, map_mul, map_pow, AlgHom.commutes]

theorem mapRingHomIdentity_27 (f : R →+* S) (d : ℕ) (q a b c : R[X][Y]) :
    rangeNatDegree_3 d (q.map (mapRingHom f)) (a.map (mapRingHom f)) (b.map (mapRingHom f)) (c.map (mapRingHom f)) =
      (rangeNatDegree_3 d q a b c).map (mapRingHom f) := by
  simp [rangeNatDegree_3, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, coeff_map]

theorem sumIdentity_179 [Algebra R S] {α : Type} (s : Finset α) (d : ℕ) (t : α → R) (q : α → R[X][Y])
    (a b c : S) : rangeNatDegree_3 d (∑ l ∈ s, t l • q l) a b c = ∑ l ∈ s, t l • rangeNatDegree_3 d (q l) a b c := by
  simp only [rangeNatDegree_3, finsetSum_coeff, coeff_smul, smul_eq_mul, map_sum, map_mul, Finset.sum_mul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Algebra.smul_def]
  ring

theorem CoeffCondition_5.arithmeticEqAevalAeval [Algebra R S] (h : CoeffCondition_5 d u) (w a b : S) :
    Arithmetic.CurveReduction.rangeNatDegree_3 d u w (a * w) (b * w) = w ^ d * aevalAeval a b u := by
  rw [h.aevalAevalEqAeval, ← mulEqPow_23, mul_one, mul_comm a, mul_comm b]

theorem NumberFieldIdealCondition_2.rangeNatDegree_3 {ι : Type} {E A B C : ClosedCarrier ι} (hE : NumberFieldIdealCondition_2 E) (hA : NumberFieldIdealCondition_2 A) (hB : NumberFieldIdealCondition_2 B)
    (hC : NumberFieldIdealCondition_2 C) (d : ℕ) : NumberFieldIdealCondition_2 fun R _ x => Arithmetic.CurveReduction.rangeNatDegree_3 d (E R x) (A R x) (B R x) (C R x) := by
  intro R S _ _ f x
  simp only [hE R S f x, hA R S f x, hB R S f x, hC R S f x]
  exact mapRingHomIdentity_27 f d _ _ _ _

end Arithmetic.CurveReduction

import P.EffectiveAbelianVarieties.ComputableUniformBounds.Tangent
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.DotProductAddDifferentiableOn

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Complex Topology

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

def mvPolynomialPolynomial_4 (a : V ν) (l : ν → ℤ) (i : ν) : ℂ := (l i : ℂ) + a.1 i

noncomputable def term (Ω : Matrix ν ν ℂ) (a : V ν) (l : ν → ℤ) : ℂ :=
  ex (mvPolynomialPolynomial_4 a l ⬝ᵥ Ω *ᵥ mvPolynomialPolynomial_4 a l + (fun i => 2 * (l i : ℂ) + a.1 i) ⬝ᵥ ofRealIdentity a.2)

omit [DecidableEq ν] in
theorem elimIdentity_2 (a : V ν) (j : Option ν) : supportMemIdeal Ω a j = ∑' l, j.elim 1 (mvPolynomialPolynomial_4 a l) * term Ω a l := rfl

omit [DecidableEq ν] in
theorem termEqExp (a : V ν) (l : ν → ℤ) : ‖term Ω a l‖ =
    Real.exp (-(Real.pi * ((fun i => (l i : ℝ) + a.1 i) ⬝ᵥ Ω.map im *ᵥ fun i => (l i : ℝ) + a.1 i))) := by
  have e : mvPolynomialPolynomial_4 a l = ofRealIdentity fun i => (l i : ℝ) + a.1 i := by funext i; simp [mvPolynomialPolynomial_4, ofRealIdentity]
  have e' : (fun i => 2 * (l i : ℂ) + a.1 i) = ofRealIdentity fun i => 2 * (l i : ℝ) + a.1 i := by funext i; simp [ofRealIdentity]
  rw [term, normEqExp_2, e, e', dotProductEq, add_im, ofReal_im, add_zero, dotProductGt_2, mulVecDotProductGt_2]

omit [DecidableEq ν] in
theorem expBound_24 (h : (Ω.map im).PosDef) (a : V ν) (R : ℝ) : ∃ ε > 0, ∃ K : ℝ, ∀ W : Matrix ν ν ℂ,
    (∀ i j, ‖W i j - Ω i j‖ ≤ ε) → ∀ l : ν → ℤ,
      Real.exp (R * ∑ i, |(l i : ℝ)|) * ‖term W a l‖ ≤ K * Real.exp (-∑ i, |(l i : ℝ)|) := by
  obtain ⟨c, c0, hc⟩ := sumBound_11 h
  refine ⟨c / 2, by positivity, Real.exp ((|R| + 1) * ∑ i, |a.1 i| + (|R| + 1) ^ 2 / (4 * c)), fun W hW l => ?_⟩
  rw [termEqExp, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  set x : ν → ℝ := fun i => (l i : ℝ) + a.1 i with hx
  have h1 := hc x
  have h2 : |x ⬝ᵥ (W.map im - Ω.map im) *ᵥ x| ≤ c / 2 * (∑ i, |x i|) * ∑ i, |x i| := by
    refine unfoldDotProduct_2 _ _ fun i => ?_
    change |(W.map im - Ω.map im) i ⬝ᵥ x| ≤ _
    rw [dotProduct_comm]
    exact unfoldDotProduct_2 _ _ fun j => (abs_im_le_norm (W i j - Ω i j)).trans (hW i j)
  have h3 : ∑ i, |(l i : ℝ)| ≤ ∑ i, |x i| + ∑ i, |a.1 i| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by simpa [hx] using abs_sub (x i) (a.1 i)
  have t0 : 0 ≤ ∑ i, |(l i : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [sub_mulVec, dotProduct_sub] at h2
  generalize ∑ i, |x i| = s at h1 h2 h3
  have h4 : (|R| + 1) * s - (|R| + 1) ^ 2 / (4 * c) ≤ c * s ^ 2 := by
    have : 0 ≤ (2 * c * s - (|R| + 1)) ^ 2 / (4 * c) := by positivity
    have e : (2 * c * s - (|R| + 1)) ^ 2 / (4 * c) =
      c * s ^ 2 - (|R| + 1) * s + (|R| + 1) ^ 2 / (4 * c) := by field_simp; ring
    linarith
  have h5 : c / 2 * s ^ 2 ≤ x ⬝ᵥ W.map im *ᵥ x := by nlinarith [(abs_le.1 h2).1]
  have h6Impl := mul_le_mul Real.two_le_pi h5 (by positivity) Real.pi_pos.le
  have h7 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ |R| + 1 by positivity)
  have h8Impl := mul_le_mul_of_nonneg_right (le_abs_self R) t0
  linarith

omit [DecidableEq ν] in
theorem inrBound_2 (a : V ν) (m : List ν) : ∃ K : ℝ, ∀ l : ν → ℤ,
    ‖(m.map (mvPolynomialPolynomial_4 a l)).prod‖ ≤ K * Real.exp (m.length * ∑ i, |(l i : ℝ)|) := by
  induction m with
  | nil => exact ⟨1, by simp⟩
  | cons i m ih =>
    obtain ⟨K, hK⟩ := ih
    refine ⟨(1 + |a.1 i|) * K, fun l => ?_⟩
    have t0 : 0 ≤ ∑ i, |(l i : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h1 : |(l i : ℝ)| ≤ ∑ i, |(l i : ℝ)| :=
      Finset.single_le_sum (f := fun i => |(l i : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 := Real.add_one_le_exp (∑ i, |(l i : ℝ)|)
    have h3 : ‖mvPolynomialPolynomial_4 a l i‖ ≤ (1 + |a.1 i|) * Real.exp (∑ i, |(l i : ℝ)|) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_intCast, norm_real, Real.norm_eq_abs]
      nlinarith [abs_nonneg (a.1 i)]
    rw [List.map_cons, List.prod_cons, norm_mul, List.length_cons, Nat.cast_succ, add_mul (m.length : ℝ), one_mul,
      Real.exp_add]
    exact (mul_le_mul h3 (hK l) (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem summableGtProd (h : (Ω.map im).PosDef) (a : V ν) (m : List ν) :
    Summable fun l => ‖(m.map (mvPolynomialPolynomial_4 a l)).prod * term Ω a l‖ := by
  obtain ⟨K, hK⟩ := inrBound_2 a m
  obtain ⟨ε, ε0, K', hK'⟩ := expBound_24 h a m.length
  refine (expGt.mul_left (|K| * K')).of_nonneg_of_le (fun _ => norm_nonneg _) fun l => ?_
  rw [norm_mul, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK' Ω (fun i j => by simpa using ε0.le) l) (abs_nonneg K))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((hK l).trans
    (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le)) (norm_nonneg _)

theorem summableGtElim (h : (Ω.map im).PosDef) (a : V ν) (j : Option ν) :
    Summable fun l => ‖j.elim 1 (mvPolynomialPolynomial_4 a l) * term Ω a l‖ := by
  simpa using summableGtProd h a j.toList |>.congr fun l => by cases j <;> simp

omit [DecidableEq ν] in
theorem intermediateFieldIdentity_3 (h : Ω.IsSymm) (a : V ν) : supportMemIdeal Ω a none = intermediateFieldInProof Ω a := by
  rw [elimIdentity_2, intermediateFieldInProof, aevalIdentity_4, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : mvPolynomialPolynomial_4 a l = (fun i => (l i : ℂ)) + ofRealIdentity a.1 := rfl
  have e' : (fun i => 2 * (l i : ℂ) + a.1 i) = (fun i => (l i : ℂ)) + (fun i => (l i : ℂ)) + ofRealIdentity a.1 := by
    funext i; simp [ofRealIdentity, two_mul]
  rw [Option.elim_none, one_mul, term, ← addEqMul_2, e, e']
  simp only [mapsToIdentity, two_smul, mulVec_add, dotProduct_add, add_dotProduct]
  rw [dotProductMulVecMulVecTransposeEq h (ofRealIdentity a.1) (fun i => (l i : ℂ))]
  congr 1
  ring

omit [DecidableEq ν] in
theorem belowEqIsLeft (h : Ω.IsSymm) (N : ℕ) (a : V ν) (b : toLexInProof ν N) : valuationIdentity_4 N Ω a b = algebraicIndependentEqZero 1 (mvPolynomialEqAeval b) (intermediateFieldInProof Ω) a := by
  simp [valuationIdentity_4, fieldIdentity, algebraicIndependentEqZero, intermediateFieldIdentity_3 h]

omit [DecidableEq ν] in
theorem addEqSym_4 (a : V ν) (l : (ν → ℤ) × (ν → ℤ)) (j : Option ν) :
    supportMemIdeal Ω (a + weierstrassPIdentity l) j = ex ((l.1 ⬝ᵥ l.2 : ℤ) + sym a (weierstrassPIdentity l)) * supportMemIdeal Ω a j := by
  rw [elimIdentity_2, elimIdentity_2, ← (Equiv.addRight l.1).tsum_eq (fun n => j.elim 1 (mvPolynomialPolynomial_4 a n) * term Ω a n), ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : mvPolynomialPolynomial_4 (a + weierstrassPIdentity l) n = mvPolynomialPolynomial_4 a (n + l.1) := by
    funext i; simp [mvPolynomialPolynomial_4, weierstrassPIdentity]; ring
  have e' : (fun i => 2 * (n i : ℂ) + (a + weierstrassPIdentity l).1 i) ⬝ᵥ ofRealIdentity (a + weierstrassPIdentity l).2 =
      ((l.1 ⬝ᵥ l.2 : ℤ) + sym a (weierstrassPIdentity l)) + (fun i => 2 * ((n + l.1) i : ℂ) + a.1 i) ⬝ᵥ ofRealIdentity a.2 +
        2 * (n ⬝ᵥ l.2 : ℤ) := by
    simp only [dotProduct, sym, ofRealIdentity, weierstrassPIdentity, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Equiv.coe_addRight, term, term, e, e', mul_left_comm, ← addEqMul_2, ← add_assoc, addEqMul_2 _ (2 * _),
    mulEqOne_10, mul_one, add_left_comm]

end ExplicitAbelianVarieties

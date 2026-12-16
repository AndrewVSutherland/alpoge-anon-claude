import P.ExplicitAbelianVarieties.ThetaConstants.NormLeExp
import P.ExplicitAbelianVarieties.ThetaConstants.Siegel
import P.ExplicitAbelianVarieties.ThetaConstants.Shift

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Complex Arithmetic.AbelianHeights

variable {g M : ℕ}

def mvPolynomialInProof_172 (t : Option (arithmeticAbelianHeights g)) (x : Fin g → ℝ) : ℂ :=
  t.elim 1 fun p => x p.1.1 * x p.1.2

noncomputable def mvPolynomialInProof_140 (Ω : Matrix (Fin g) (Fin g) ℂ) (a : FinInProof (Fin g))
    (t : Option (arithmeticAbelianHeights g)) : ℂ :=
  hermiteInProof_4 Ω a (mvPolynomialInProof_172 t)

noncomputable def mvPolynomialDet (Ω : Matrix (Fin g) (Fin g) ℂ) (A : Option (arithmeticAbelianHeights g) →
    FinInProof (Fin g)) : ℂ :=
  (of fun s t => mvPolynomialInProof_140 Ω (A s) t).det

noncomputable def phaseInProof_2 (b : FactorialCarrier (Fin g) M) : ℂ :=
  expInProof_3 (explicitBounds_5 (explicitBounds_4 b).1 ⬝ᵥ explicitBounds_5 (explicitBounds_4 b).2)

@[ext] structure PhaseSurjectiveSurjectivePhaseData (g M : ℕ) where
  map : FactorialCarrier (Fin g) M → FactorialCarrier (Fin g) M
  phase : FactorialCarrier (Fin g) M → ℂ
  surjective : Function.Surjective map
  powEqOne : ∀ b, phase b ^ (4 * M ^ 2) = 1
  relBound_6 : ∀ χ, PhaseCondition χ → PhaseCondition (map ∘ χ)

namespace PhaseSurjectiveSurjectivePhaseData

variable (s : PhaseSurjectiveSurjectivePhaseData g M)

noncomputable def null (Ω : Matrix (Fin g) (Fin g) ℂ) (b : FactorialCarrier (Fin g) M) : ℂ :=
  s.phase b * expInProof M Ω (s.map b)

noncomputable def natDegreeIdentity (Ω : Matrix (Fin g) (Fin g) ℂ) (f : Frame g M) : ℂ :=
  ((∏ i, s.phase (f i)) * genFinsuppMembership M Ω (s.map ∘ f)) ^ 4

def NullCondition (Ω W : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ expInProof M Ω = c • s.null W ∧
  (fun f => genFinsuppMembership M Ω f ^ 4) = c ^ (4 * arithmeticAbelianHeights_2 g) • s.natDegreeIdentity W

def NullConditionCondition : Prop :=
  (∀ Ω, IsSymmPosDefCondition Ω → ∃ W, IsSymmPosDefCondition W ∧ s.NullCondition Ω W) ∧ ∀ W, IsSymmPosDefCondition W → ∃ Ω,
  IsSymmPosDefCondition Ω ∧ s.NullCondition Ω W

end PhaseSurjectiveSurjectivePhaseData

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Complex Arithmetic.AbelianHeights

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem expCondition_3 (t : Option (arithmeticAbelianHeights g)) : ExpCondition (mvPolynomialInProof_172 t) := by
  cases t with
  | none => exact elimGt_6 (none : Option (Fin g))
  | some p =>
    intro x
    have h := expCondition (D := single p.1.1 p.1.2 (1 : ℂ)) (fun i j => by
      rw [single_apply]
      split_ifs <;> simp) x
    simpa [mvPolynomialInProof_172, single_mulVec, explicitBounds_5, dotProduct, Function.update_apply] using h

theorem elimIdentity_11 (a : FinInProof (Fin g)) (t : Option (arithmeticAbelianHeights g)) : mvPolynomialInProof_140 Ω a t =
    ∑' l, (t.elim 1 fun p => mvPolynomialPolynomial_4 a l p.1.1 * mvPolynomialPolynomial_4 a l p.1.2) * term Ω a l := by
  rw [mvPolynomialInProof_140, termGt]
  refine tsum_congr fun l => ?_
  cases t <;> simp [mvPolynomialInProof_172, mvPolynomialPolynomial_4]

theorem elimIdentityEq (h : Ω.IsSymm) (a : FinInProof (Fin g)) :
    mvPolynomialInProof_140 Ω a none = expInProof_6 Ω a := by
  rw [elimIdentity_11, ← elimIdentity_6 h, elimIdentity_8]
  rfl

theorem mvPolynomialEqExp (a : FinInProof (Fin g)) (l : (Fin g → ℤ) × (Fin g →
    ℤ)) (t : Option (arithmeticAbelianHeights g)) :
    mvPolynomialInProof_140 Ω (a + explicitBounds_2 l) t = expInProof_3 ((l.1 ⬝ᵥ l.2 : ℤ) + explicitBounds a
      (explicitBounds_2 l)) * mvPolynomialInProof_140 Ω a t := by
  rw [elimIdentity_11, elimIdentity_11, ← (Equiv.addRight l.1).tsum_eq (fun n =>
    (t.elim 1 fun p => mvPolynomialPolynomial_4 a n p.1.1 * mvPolynomialPolynomial_4 a n p.1.2) * term Ω a n), ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : mvPolynomialPolynomial_4 (a + explicitBounds_2 l) n = mvPolynomialPolynomial_4 a (n + l.1) := by
    funext i; simp [mvPolynomialPolynomial_4, explicitBounds_2]; ring
  have e' : (fun i => 2 * (n i : ℂ) + (a + explicitBounds_2 l).1 i) ⬝ᵥ explicitBounds_5
    (a + explicitBounds_2 l).2 =
      ((l.1 ⬝ᵥ l.2 : ℤ) + explicitBounds a (explicitBounds_2 l)) + (fun i =>
        2 * ((n + l.1) i : ℂ) + a.1 i) ⬝ᵥ explicitBounds_5 a.2 +
        2 * (n ⬝ᵥ l.2 : ℤ) := by
    simp only [dotProduct, explicitBounds, explicitBounds_5, explicitBounds_2, Prod.fst_add, Prod.snd_add,
      Pi.add_apply]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Equiv.coe_addRight, term, term, e, e', mul_left_comm, ← expIdentity_4, ← add_assoc,
    expIdentity_4 _ (2 * _),
    expEqOne_3, mul_one, add_left_comm]

theorem normLePow_4 {R : ℕ} (hR : R ≠ 0) (h : PhaseCondition_2 (1 / R) Ω) (a : FinInProof (Fin g))
    (t : Option (arithmeticAbelianHeights g)) : ‖mvPolynomialInProof_140 Ω a t‖ ≤ 12 ^ (R * g) := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast Nat.pos_of_ne_zero hR
  have k : HermiteCondition R Ω := fun x => by
    have h1 := h x
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀' hR'] at h1
    simpa [dotProduct, sq, hermiteInProof_2] using h1
  have h2 := k.inrBound_2 (expCondition_3 t) a (m := 0) fun l =>
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)).trans (h _)
  simpa [mvPolynomialInProof_140] using h2

theorem powEqOne_2 (b : FactorialCarrier (Fin g) M) : phaseInProof_2 b ^ (2 * M ^ 2) = 1 := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  rw [phaseInProof_2, expInProof_3, ← exp_nat_mul, ← expEqOne_3 (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)),
    expInProof_3]
  congr 1
  simp only [dotProduct, explicitBounds_5, explicitBounds_4]
  push_cast
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by field_simp

private theorem expEqElim (b : FactorialCarrier (Fin g) M) :
    expInProof M Ω b = phaseInProof_2 b * elimInProof_18 Ω (explicitBounds_4 b) none := by
  rw [elimIdentity_8, expInProof, expInProof_2, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : (fun j => (l j : ℂ) + ((b.1 j : ℕ) : ℂ) / M) = mvPolynomialPolynomial_4 (explicitBounds_4 b) l := by
    funext j; simp [mvPolynomialPolynomial_4, explicitBounds_4]
  simp only [e]
  rw [Option.elim_none, one_mul, phaseInProof_2, term, ← expIdentity_4, expInProof_3, mul_add, mul_add,
    add_left_comm, ← mul_add,
    mul_assoc 2, mul_right_comm 2, mul_comm _ (Real.pi * I : ℂ)]
  congr 3
  simp only [dotProduct, mvPolynomialPolynomial_4, explicitBounds_5, explicitBounds_4, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by push_cast; simp; ring

theorem mulIdentity_20 (h : Ω.IsSymm) (b : FactorialCarrier (Fin g) M) :
    expInProof M Ω b = phaseInProof_2 b * expInProof_6 Ω (explicitBounds_4 b) := by
  rw [expEqElim, elimIdentity_6 h]

private theorem fderivIdentity_10 (h : IsSymmPosDefCondition Ω) (b : FactorialCarrier (Fin g) M)
    (p : arithmeticAbelianHeights g) :
    derivExp M Ω b p = phaseInProof_2 b * mvPolynomialInProof_140 Ω (explicitBounds_4 b) (some p) := by
  have e : ∀ x : Fin g → ℂ, x ⬝ᵥ matrixInProof_67 p *ᵥ x = 2 * (x p.1.1 * x p.1.2) := fun x => by
    simp [matrixInProof_67, add_mulVec, single_mulVec, dotProduct, Function.update_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  have h1 := ((hasDerivAtGtElim_2 h.2 (matrixInProof_67 p) (explicitBounds_4 b)).const_mul
    (phaseInProof_2 b)).deriv
  simp only [e, mul_assoc (2 : ℂ), tsum_mul_left] at h1
  have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [derivExp, expEqElim, h1, elimIdentity_11,
    Option.elim_some]
  field_simp

theorem exponentIdentity (h : IsSymmPosDefCondition Ω) (f : Frame g M) :
    genFinsuppMembership M Ω f = (∏ i, phaseInProof_2 (f i)) * mvPolynomialDet Ω fun i =>
      explicitBounds_4 (f i) := by
  rw [genFinsuppMembership, mvPolynomialDet, ← det_mul_column]
  congr 1
  ext s t
  cases t with
  | none => simp [mulIdentity_20 h.1, elimIdentityEq h.1]
  | some p => simp [fderivIdentity_10 h]

end ExplicitAbelianVarieties

end

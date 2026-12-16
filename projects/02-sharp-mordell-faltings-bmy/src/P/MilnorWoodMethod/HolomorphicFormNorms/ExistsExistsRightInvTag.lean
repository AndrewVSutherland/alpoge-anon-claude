import P.MilnorWoodMethod.HolomorphicFormNorms.Forms
import P.MilnorWoodMethod.FiberDiscriminants.SubmoduleCondition

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.FormsL2Norm
open GenusImpl PointedCurveAlgebra
open Hyperbolic (Space)

variable {P R : Type} [CommRing R] {g : ℕ} {ρ : P → R →+* ℂ} {C : MvPolynomialPolynomialConstBallData R g}

theorem yMembership_36 (cl : CardInjectiveSupportMonomialPrimes) (hρ : ∀ r, (∀ p, ρ p r = 0) → r = 0) (hC : C.IsAdmissibleImpl) {y : R⸨X⸩}
    (hy : ∀ p, y.map (ρ p) ∈ (C.map (ρ p)).ring) : y ∈ C.ring := by
  obtain ⟨m, hm⟩ := existsOrderToNat y
  have h : y = ∑ j ∈ Finset.range (m + 1), y.coeff (-(j : ℤ)) • C.f j := by
    ext n
    refine sub_eq_zero.1 (hρ _ fun p => ?_)
    have h := (cl g ℂ _ ((cl g R C hC).2.2.2.2 ℂ (ρ p)).1).2.1 _ (hy p) m (hm.map (ρ p))
    have h' : tagInProof (ρ p) y = tagInProof (ρ p) (∑ j ∈ Finset.range (m + 1), y.coeff (-(j : ℤ)) • C.f j) := by
      simp only [map_sum, tagIdentity_5]
      exact h
    rw [map_sub, sub_eq_zero]
    exact congrArg (HahnSeries.coeff · n) h'
  rw [h]
  exact C.ring.sum_mem fun j _ => cardEqPow _ (subsetAdjoinMem C j)

theorem tagEqSubringMembership (C : MvPolynomialPolynomialConstBallData R g) (i : Fin g) : ∃ η : R⸨X⸩, ∀ ρ : R →+* ℂ, tagInProof ρ η = subringMembership (C.map ρ) i := by
  refine ⟨HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk fun n => (if n + 1 = Nat.nth (· ∈ C.cardLeDistBound) i then 1 else 0) -
    (C.f (n + 1)).coeff (-(Nat.nth (· ∈ C.cardLeDistBound) i : ℕ))), fun ρ => ?_⟩
  ext n
  simp only [tagIdentity_4, HahnSeries.map_coeff, subringMembership, PowerSeries.coeff_coe, apply_ite ρ, map_zero, map_one,
    PowerSeries.coeff_mk, map_sub]
  rfl

theorem tagEqHahnSeries_2 (ρ : R →+* ℂ) (n : ℤ) (c : R) : tagInProof ρ (HahnSeries.single n c) = HahnSeries.single n (ρ c) := by
  ext m
  rcases eq_or_ne m n with rfl | h
  · simp [tagIdentity_4]
  · simp [tagIdentity_4, h]

theorem existsExistsRightInvTag (cl : CardInjectiveSupportMonomialPrimes) (hρ : ∀ r, (∀ p, ρ p r = 0) → r = 0) (hC : C.IsAdmissibleImpl) {k : ℕ}
    (hk : IsUnit (k : R)) (D : R[X]) (i : Fin g) (φ a : ∀ p, (C.map (ρ p)).ring)
    (hφ : ∀ p, (φ p).1 = HahnSeries.single (-(k : ℤ)) 1)
    (ha : ∀ p, SubmoduleFinrankBoundCondition (φ p) (a p) (D.map (ρ p)) (subringMembership (C.map (ρ p)) i)) :
    ∃ a₀ ∈ C.ring, ∀ p, (a p).1 = a₀.map (ρ p) := by
  obtain ⟨η, hη⟩ := tagEqSubringMembership C i
  obtain ⟨c, hc⟩ := hk.exists_right_inv
  have h : ∀ p, (a p).1 = tagInProof (ρ p)
      (aeval (HahnSeries.single (-(k : ℤ)) 1 : R⸨X⸩) D * η * HahnSeries.single (k + 1 : ℤ) (-c)) := fun p => by
    have hc' : (k : ℂ) * ρ p c = 1 := by rw [← map_natCast (ρ p), ← map_mul, hc, map_one]
    have hd : aevalEqPolynomial (φ p).1 * HahnSeries.single (k + 1 : ℤ) (ρ p (-c)) = 1 := by
      rw [hφ, aevalEqPolynomial, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single, HahnSeries.single_mul_single]
      simp [hc']
    rw [map_mul, map_mul, tagEqAeval, tagEqHahnSeries_2, tagEqHahnSeries_2, map_one, hη, ← hφ p, ← polynomialIdentity_6, ← (ha p).2,
      mul_assoc, hd, mul_one]
  exact ⟨_, yMembership_36 cl hρ hC fun p => (h p).subst (a p).2, h⟩

end Arithmetic.MilnorWood.FormsL2Norm

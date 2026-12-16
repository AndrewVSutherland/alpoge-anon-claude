import P.MilnorWoodMethod.FiberDiscriminants.ExpBound

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

abbrev SubmoduleCondition (g : ℕ) (G : Finset ℕ) : Type := {j : Fin (2 * g) // j.1 ∉ G}

variable {R : Type} [CommRing R] {g k : ℕ} {C : MvPolynomialPolynomialConstBallData R g} {φ : R⸨X⸩}

theorem univIdentity_8 (hC : C.IsAdmissibleImpl) : Fintype.card (SubmoduleCondition g C.cardLeDistBound) = g := by
  have : (Finset.univ.filter fun j : Fin (2 * g) => j.1 ∈ C.cardLeDistBound).card = C.cardLeDistBound.card :=
    Finset.card_bij (fun j _ => j.1) (fun _ hj => (Finset.mem_filter.1 hj).2) (fun _ _ _ _ => Fin.ext)
      fun i hi => ⟨⟨i, (hC.range i hi).2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype, this, hC.card]
  omega

theorem subsetAdjoinMem (C : MvPolynomialPolynomialConstBallData R g) (j : ℕ) : C.f j ∈ C.ring := by
  exact Algebra.subset_adjoin ⟨j, rfl⟩

theorem coeffCondition_3 (hL : CardInjectiveSupportMonomialPrimes) (hC : C.IsAdmissibleImpl) {j : ℕ} (hj : 2 * g ≤ j) : CoeffCondition_2 j (C.f j) := by
  have hj' : j ∉ C.cardLeDistBound := fun h => by have := (hC.range j h).2; omega
  refine ⟨(hC.mvPolynomialEqCoeff j hj' j hj').trans (ite_eq_left rfl), fun n hn => (hL g R C hC).2.2.1 j n hn (by omega)⟩

theorem aevalIdentity_237 (hL : CardInjectiveSupportMonomialPrimes) (hC : C.IsAdmissibleImpl) (hk : 0 < k) (hφ : φ ∈ C.ring) (hm : CoeffCondition_2 k φ)
    {y : R⸨X⸩} (hy : y ∈ C.ring) : ∃ (r : SubmoduleCondition g C.cardLeDistBound → R) (q : Fin k → R[X]),
      y = ∑ j, r j • C.f j.1 + ∑ a, aeval φ (q a) * C.f (2 * g + a) := by
  obtain ⟨m, hm'⟩ : ∃ m : ℕ, AbsoluteValueMvPolynomialCondition ((2 * g + m : ℕ) - 1) y :=
    let ⟨m, h⟩ := existsOrderToNat y
    ⟨m + 1, h.mono (by omega)⟩
  induction m generalizing y with
  | zero =>
    refine ⟨fun j => y.coeff (-(j.1 : ℤ)), 0, ?_⟩
    have h := (hL g R C hC).2.1 y hy (2 * g) (hm'.mono (by omega))
    rw [Finset.sum_range_succ, hm' _ (by omega), zero_smul, add_zero, Finset.sum_range,
      ← Fintype.sum_subtype_add_sum_subtype (fun j : Fin (2 * g) => j.1 ∈ C.cardLeDistBound),
      Finset.sum_eq_zero (fun j _ => by rw [hC.zero _ j.2, smul_zero]), zero_add] at h
    simpa using h
  | succ m ih =>
    let a₀ : Fin k := ⟨m % k, Nat.mod_lt m hk⟩
    have hz : CoeffCondition_2 (2 * g + m) (φ ^ (m / k) * C.f (2 * g + a₀)) := by
      have := (hm.pow (m / k)).mul (coeffCondition_3 hL hC (Nat.le_add_right (2 * g) a₀))
      rwa [add_left_comm, Nat.div_add_mod'] at this
    have hz' : φ ^ (m / k) * C.f (2 * g + a₀) ∈ C.ring := mul_mem (pow_mem hφ _) (subsetAdjoinMem C _)
    obtain ⟨r, q, h⟩ := ih (sub_mem hy (cardEqPow _ hz')) (hz.coeffInProof_8 (hm'.mono (by omega)))
    refine ⟨r, q + Pi.single a₀ (monomial (m / k) (y.coeff (-(2 * g + m : ℕ)))), ?_⟩
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
    rw [← add_assoc, ← h, Fintype.sum_eq_single a₀ fun a ha => by rw [Pi.single_eq_of_ne ha, map_zero, zero_mul],
      Pi.single_eq_same, aeval_monomial, mul_assoc, algebraMapIdentity_72, sub_add_cancel]

theorem rIdentity_10 (hL : CardInjectiveSupportMonomialPrimes) (hC : C.IsAdmissibleImpl) (hm : CoeffCondition_2 k φ) {r : SubmoduleCondition g C.cardLeDistBound → R}
    {q : Fin k → R[X]} (h : ∑ j, r j • C.f j.1 + ∑ a, aeval φ (q a) * C.f (2 * g + a) = 0) : r = 0 ∧ q = 0 := by
  have hlowImpl : AbsoluteValueMvPolynomialCondition ((2 * g : ℕ) - 1) (∑ j, r j • C.f j.1) := AbsoluteValueMvPolynomialCondition.mprInProof fun j _ => AbsoluteValueMvPolynomialCondition.smul _ fun n hn =>
    (hL g R C hC).2.2.1 _ n (by have := j.1.2; omega) (by omega)
  have hq : q = 0 := by
    ext a e
    refine (addGt_98 fun a => coeffCondition_3 hL hC (Nat.le_add_right _ _)).coeffEqZero_2
      (m := (2 * g : ℕ) - 1) hm ?_ (by omega)
    rw [eq_neg_of_add_eq_zero_right h, ← zero_sub]
    exact AbsoluteValueMvPolynomialCondition.aevalIff.intermediateFieldGt hlowImpl
  refine ⟨funext fun i => ?_, hq⟩
  have := congrArg (·.coeff (-(i.1 : ℤ))) h
  simp only [hq, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero, HahnSeries.coeff_sum,
    HahnSeries.coeff_smul, HahnSeries.coeff_zero] at this
  rwa [Fintype.sum_eq_single i fun j hj => ?_, hC.mvPolynomialEqCoeff _ i.2 _ i.2, ite_eq_left rfl, smul_eq_mul, mul_one] at this
  rw [hC.mvPolynomialEqCoeff _ j.2 _ i.2, ite_eq_right fun e => hj (Subtype.ext (Fin.ext e)).symm, smul_zero]

end Arithmetic.MilnorWood.PointedCurveAlgebra

import P.PointedCurveHeights.MarkedCurveCells.TableLinear
import P.PointedCurveHeights.PointedCurveCells.AdjoinIdentity

noncomputable section

open scoped LaurentSeries

namespace Arithmetic.MilnorWood.MarkedCurves.ProofTable
open GenusImpl GenusImpl.NormalForms.MetricBallTheory.IsAdmissibleCoeffCondition.IsDomainEvalCondition

variable {R : Type} [CommRing R] {g : ℕ}

private theorem coeffEqZero_40 (y : R⸨X⸩) : ∃ N : ℕ, ∀ l, N ≤ l → y.coeff (-(l : ℤ)) = 0 := by
  obtain ⟨N, hN⟩ := (coeffDistinct_3 y).bddAbove
  refine ⟨N + 1, fun l hl => ?_⟩
  by_contra h
  have := hN h
  omega

private theorem valueEqRepr (p : ℕ → R) {y : R⸨X⸩} {N : ℕ} (h : ∀ l, N ≤ l → y.coeff (-(l : ℤ)) = 0) :
    valueImpl p y = ∑ l ∈ Finset.range N, y.coeff (-(l : ℤ)) * p l := by
  refine finsum_eq_sum_of_support_subset _ fun l hl => ?_
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h'
  exact hl (by simp [h l (not_lt.mp h')])

private def toFunValue (p : ℕ → R) : R⸨X⸩ →ₗ[R] R where
  toFun := valueImpl p
  map_add' y z := by
    obtain ⟨M, hM⟩ := coeffEqZero_40 y
    obtain ⟨N, hN⟩ := coeffEqZero_40 z
    rw [valueEqRepr p (N := M + N) fun l hl => by
        rw [HahnSeries.coeff_add, hM l (by omega), hN l (by omega), add_zero],
      valueEqRepr p (N := M + N) fun l hl => hM l (by omega),
      valueEqRepr p (N := M + N) fun l hl => hN l (by omega), ← Finset.sum_add_distrib]
    simp [add_mul]
  map_smul' r y := by
    obtain ⟨N, hN⟩ := coeffEqZero_40 y
    rw [valueEqRepr p (N := N) fun l hl => by rw [HahnSeries.coeff_smul, hN l hl, smul_zero],
      valueEqRepr p hN, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    simp [mul_assoc]

private theorem valueIdentity_2 (p : ℕ → R) (y z : R⸨X⸩) : valueImpl p (y + z) = valueImpl p y + valueImpl p z :=
  (toFunValue p).map_add y z

private theorem valueIdentity_53 (p : ℕ → R) (s : Finset ℕ) (c : ℕ → R) (y : ℕ → R⸨X⸩) :
    valueImpl p (∑ l ∈ s, c l • y l) = ∑ l ∈ s, c l * valueImpl p (y l) := by
  show toFunValue p _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ => (toFunValue p).map_smul (c l) (y l)

private theorem valueEqRange_3 (p : ℕ → R) {j : ℕ} {y : R⸨X⸩} (hy : CoeffCondition_2 j y) :
    valueImpl p y = ∑ l ∈ Finset.range j, y.coeff (-(l : ℤ)) * p l + p j := by
  rw [valueEqRepr p (N := j + 1) fun l hl => hy.2 _ (by omega), Finset.sum_range_succ, hy.1, one_mul]

private theorem valueIdentity_36 {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) {p : ℕ → R} (hp : ∀ j ∈ C.cardLeDistBound, p j = 0) (a : ℕ) :
    valueImpl p (C.f a) = p a := by
  by_cases ha : a ∈ C.cardLeDistBound
  · rw [hC.zero a ha, hp a ha]
    simp [valueImpl]
  · refine (finsum_eq_single _ a fun l hl => ?_).trans ?_
    · by_cases hlg : l ∈ C.cardLeDistBound
      · rw [hp l hlg, mul_zero]
      · rw [hC.mvPolynomialEqCoeff a ha l hlg]
        simp [hl]
    · rw [hC.mvPolynomialEqCoeff a ha a ha]
      simp

private theorem yEqRange {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) {y : R⸨X⸩} (hy : y ∈ C.ring) {N : ℕ}
    (h : ∀ l, N ≤ l → y.coeff (-(l : ℤ)) = 0) : y = ∑ l ∈ Finset.range N, y.coeff (-(l : ℤ)) • C.f l := by
  refine ((valuationSubringAtPrimeIff C hC y).mp hy).trans (finsum_eq_sum_of_support_subset _ fun l hl => ?_)
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h'
  exact hl (by simp [h l (not_lt.mp h')])

private theorem subsetAdjoinMem (C : MvPolynomialPolynomialConstBallData R g) (a : ℕ) : C.f a ∈ C.ring := Algebra.subset_adjoin ⟨a, rfl⟩

private theorem valueIdentity_71 {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) {p : ℕ → R}
    (hs : ∀ k, valueImpl p (C.f (2 * g) * C.f k) = p (2 * g) * valueImpl p (C.f k)) {y : R⸨X⸩} (hy : y ∈ C.ring) :
    valueImpl p (C.f (2 * g) * y) = p (2 * g) * valueImpl p y := by
  obtain ⟨N, hN⟩ := coeffEqZero_40 y
  have hy' := yEqRange hC hy hN
  calc valueImpl p (C.f (2 * g) * y)
      = valueImpl p (∑ l ∈ Finset.range N, y.coeff (-(l : ℤ)) • (C.f (2 * g) * C.f l)) := by
        conv_lhs => rw [hy']
        simp only [Finset.mul_sum, ← HahnSeries.C_mul_eq_smul]
        exact congrArg _ (Finset.sum_congr rfl fun l _ => by ring)
    _ = p (2 * g) * valueImpl p y := by
        conv_rhs => rw [hy']
        rw [valueIdentity_53, valueIdentity_53, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [hs]; ring

private theorem coeffCondition_86 {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) {j : ℕ} (hj : 4 * g ≤ j) :
    CoeffCondition_2 j (C.f (2 * g) * C.f (j - 2 * g)) := by
  have := coeffCondition_2 (coeffCondition_3 C hC le_rfl) (coeffCondition_3 C hC (j := j - 2 * g) (by omega))
  rwa [show 2 * g + (j - 2 * g) = j by omega] at this

private theorem isPointIffRange (hg : 0 < g) {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) (p : ℕ → R) :
    IsPointInProof C p ↔ p 0 = 1 ∧ (∀ j ∈ C.cardLeDistBound, p j = 0) ∧ (∀ j > 4 * g + 1, p j = p (2 * g) * p (j - 2 * g) -
      ∑ l ∈ Finset.range j, (C.f (2 * g) * C.f (j - 2 * g)).coeff (-(l : ℤ)) * p l) ∧
    ∀ a ≤ 4 * g + 1, ∀ b ≤ 4 * g + 1, p a * p b = valueImpl p (C.f a * C.f b) := by
  constructor
  · rintro ⟨h0, hMatrixBound, hmul⟩
    refine ⟨h0, hMatrixBound, fun j hj => ?_, fun a _ b _ => hmul a b⟩
    rw [hmul, valueEqRange_3 p (coeffCondition_86 hC (by omega))]
    ring
  · rintro ⟨h0, hMatrixBound, hrec, hmul⟩
    refine ⟨h0, hMatrixBound, ?_⟩
    have hs : ∀ k, valueImpl p (C.f (2 * g) * C.f k) = p (2 * g) * valueImpl p (C.f k) := fun k => by
      rw [valueIdentity_36 hC hMatrixBound k]
      by_cases hk : k ≤ 4 * g + 1
      · exact (hmul _ (by omega) _ hk).symm
      · have hm := coeffCondition_86 hC (j := 2 * g + k) (by omega)
        have hr := hrec (2 * g + k) (by omega)
        rw [show 2 * g + k - 2 * g = k by omega] at hm hr
        rw [valueEqRange_3 p hm, hr]
        ring
    have key : ∀ n a b, a + b < n → valueImpl p (C.f a * C.f b) = p a * p b := by
      intro n
      induction n with
      | zero => intro a b h; omega
      | succ n ih =>
        have factorialBound : ∀ a b, a + b < n + 1 → 4 * g + 1 < a → valueImpl p (C.f a * C.f b) = p a * p b := by
          intro a b hab ha
          obtain ⟨r, hr⟩ : ∃ r, r = C.f a - C.f (2 * g) * C.f (a - 2 * g) := ⟨_, rfl⟩
          have hmAImpl := coeffCondition_3 C hC (j := a) (by omega)
          have hmBImpl := coeffCondition_86 hC (j := a) (by omega)
          have hrN : ∀ l, a ≤ l → r.coeff (-(l : ℤ)) = 0 := by
            intro l hl
            rcases hl.lt_or_eq with hl | rfl
            · rw [hr, HahnSeries.coeff_sub, hmAImpl.2 _ (by omega), hmBImpl.2 _ (by omega), sub_zero]
            · rw [hr, HahnSeries.coeff_sub, hmAImpl.1, hmBImpl.1, sub_self]
          have hrmem : r ∈ C.ring := hr ▸ sub_mem (subsetAdjoinMem C a) (mul_mem (subsetAdjoinMem C _) (subsetAdjoinMem C _))
          have hfaImpl : C.f a = C.f (2 * g) * C.f (a - 2 * g) +
              ∑ l ∈ Finset.range a, r.coeff (-(l : ℤ)) • C.f l := by
            rw [← yEqRange hC hrmem hrN, hr]
            ring
          have hpa : p a = p (2 * g) * p (a - 2 * g) + ∑ l ∈ Finset.range a, r.coeff (-(l : ℤ)) * p l := by
            rw [← valueIdentity_36 hC hMatrixBound a, hfaImpl, valueIdentity_2, hs, valueIdentity_53, valueIdentity_36 hC hMatrixBound]
            exact congrArg _ (Finset.sum_congr rfl fun l _ => by rw [valueIdentity_36 hC hMatrixBound])
          have hprodImpl : C.f a * C.f b = C.f (2 * g) * (C.f (a - 2 * g) * C.f b) +
              ∑ l ∈ Finset.range a, r.coeff (-(l : ℤ)) • (C.f l * C.f b) := by
            rw [hfaImpl, add_mul, Finset.sum_mul, mul_assoc]
            simp only [← HahnSeries.C_mul_eq_smul, mul_assoc]
          rw [hprodImpl, valueIdentity_2, valueIdentity_71 hC hs (mul_mem (subsetAdjoinMem C _) (subsetAdjoinMem C _)),
            ih _ _ (by omega), valueIdentity_53, hpa, add_mul, Finset.sum_mul]
          congr 1
          · ring
          · exact Finset.sum_congr rfl fun l hl => by
              rw [ih _ _ (by simp at hl; omega)]
              ring
        intro a b hab
        by_cases ha : 4 * g + 1 < a
        · exact factorialBound a b hab ha
        by_cases hb : 4 * g + 1 < b
        · rw [mul_comm, factorialBound b a (by omega) hb, mul_comm]
        · exact (hmul a (by omega) b (by omega)).symm
    exact fun a b => (key (a + b + 1) a b (by omega)).symm

private theorem hahnSeriesAlgebraMapEq (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (r : R) (x : R⸨X⸩) : Φ (r • x) = r • Φ x := by
  have hC : (HahnSeries.C r : R⸨X⸩) = algebraMap R R⸨X⸩ r := by simp [HahnSeries.algebraMap_apply']
  rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, map_mul, hC, AlgEquiv.commutes]

private theorem subalgebraMemMapEq_2 {C C₀ : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) (hC₀ : C₀.IsAdmissibleImpl) {μ : Rˣ}
    {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hiso : C₀.subsemiringDep C μ Φ) {p p' : ℕ → R} (hMatrixBound : ∀ j ∈ C.cardLeDistBound, p j = 0 ∧ p' j = 0)
    (hvalImpl : ∀ l ≤ 4 * g + 1, valueImpl p (Φ (C₀.f l)) = valueImpl p' (Φ (C₀.f l))) {j : ℕ} (hj : j ≤ 4 * g + 1) :
    p j = p' j := by
  by_cases hOrderEqBy : j ∈ C.cardLeDistBound
  · rw [(hMatrixBound j hOrderEqBy).1, (hMatrixBound j hOrderEqBy).2]
  have hFEqMvPolynomial : C.f j ∈ C₀.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) := hiso.2 ▸ subsetAdjoinMem C j
  obtain ⟨y, hy, hyjImpl⟩ := Subalgebra.mem_map.mp hFEqMvPolynomial
  replace hyjImpl : Φ y = C.f j := hyjImpl
  have hbound : ∀ l, 4 * g + 1 < l → (C.f j).coeff (-(l : ℤ)) = 0 := fun l hl => by
    have hl' : l ∉ C.cardLeDistBound := fun h => by have := (hC.range l h).2; omega
    rw [hC.mvPolynomialEqCoeff j hOrderEqBy l hl']
    simp only [show l ≠ j by omega, ↓reduceIte]
  have minpolyInProof_4 : ∀ l, 4 * g + 2 ≤ l → y.coeff (-(l : ℤ)) = 0 := by
    intro l hl
    by_contra hNeInProof
    have hy0 : y ≠ 0 := fun h => hNeInProof (by rw [h, HahnSeries.coeff_zero])
    have hordImpl : y.order ≤ -(l : ℤ) := HahnSeries.order_le_of_coeff_ne_zero hNeInProof
    have hch := hiso.1 y.order y fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm
    have hne' : (C.f j).coeff y.order ≠ 0 := by
      rw [← hyjImpl, hch.2]
      exact (Units.mul_right_eq_zero _).not.mpr (HahnSeries.coeff_order_eq_zero.not.mpr hy0)
    have hm : (((-y.order).toNat : ℕ) : ℤ) = -y.order := Int.toNat_of_nonneg (by omega)
    apply hne'
    have := hbound (-y.order).toNat (by omega)
    rwa [hm, neg_neg] at this
  have hRangeIdentity_40 : C.f j = ∑ l ∈ Finset.range (4 * g + 2), y.coeff (-(l : ℤ)) • Φ (C₀.f l) := by
    calc C.f j = Φ y := hyjImpl.symm
      _ = Φ (∑ l ∈ Finset.range (4 * g + 2), y.coeff (-(l : ℤ)) • C₀.f l) :=
          congrArg Φ (yEqRange hC₀ hy minpolyInProof_4)
      _ = _ := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun l _ => hahnSeriesAlgebraMapEq Φ _ _
  rw [← valueIdentity_36 hC (fun i hi => (hMatrixBound i hi).1) j, ← valueIdentity_36 hC (fun i hi => (hMatrixBound i hi).2) j, hRangeIdentity_40,
    valueIdentity_53, valueIdentity_53]
  exact Finset.sum_congr rfl fun l hl => by rw [hvalImpl l (by simp at hl; omega)]

theorem algebraicClosureLt : ArithmeticGeneratorsCondition_23 := fun _ _ _ _ _ _ hg hC =>
  ⟨isPointIffRange hg hC _, fun _ _ _ _ hC₀ hiso hMatrixBound hvalImpl _ hj => subalgebraMemMapEq_2 hC hC₀ hiso hMatrixBound hvalImpl hj⟩

end Arithmetic.MilnorWood.MarkedCurves.ProofTable

import P.PointedCurveHeights.SmoothPlaneCurves.PointedCech

noncomputable section

open MvPolynomial

namespace Arithmetic.MilnorWood.PlaneCurves.StepProofs.IsDomainIsDiscreteValuationRing.MemPowersIffInvSelfTheory

open Arithmetic.MilnorWood.PlaneCurves

private lemma aevalEqAlgebraMap_2 {σ R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    {P : MvPolynomial σ R} {n : ℕ} (h : P.IsHomogeneous n) (c : B) (x : σ → B) :
    aeval (c • x) P = c ^ n * aeval x P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl : ∑ i ∈ d.support, d i = n := by
    have := h (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    hdegImpl]
  ring

private lemma valueEqAlgebraMap {B C : Type} [CommRing B] [CommRing C] (f : B →+* C)
    (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) (G : SubfieldWittVectorCondition B) : valueImpl Δ (map f G) = f (valueImpl Δ G) := by
  simp only [valueImpl, coeff_map]
  rw [aeval_def, aeval_def, hom_eval₂, RingHom.ext_int (f.comp (algebraMap ℤ B)) (algebraMap ℤ C)]

private lemma aevalEqEval_44 {B C : Type} [CommRing B] [CommRing C] (f : B →+* C)
    {P : MvPolynomial (Fin 3) B} {n : ℕ} (h : P.IsHomogeneous n) (c : C) (Y : Fin 3 → B) :
    aeval (c • fun k => f (Y k)) (map f P) = c ^ n * f (eval Y P) := by
  rw [aevalEqAlgebraMap_2 (h.map f)]
  congr 1
  rw [aeval_def, eval₂_map, MvPolynomial.eval, coe_eval₂Hom, eval₂_comp_left]
  rfl

theorem exceptionalDivisorEqComap (hsq : SubmoduleConditionDetCondition) {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 3 ≤ δ)
    (hΔ : IsHomogeneousSupportCondition δ Δ) {A K : Type} [CommRing A] [Field K] (ι : A →+* K) {G : SubfieldWittVectorCondition A}
    (hG : G.IsHomogeneous δ) {Y : Fin 3 → A} (hY : eval Y G = 0) {t : K}
    (ht : ∀ k, t * ι (eval Y (pderiv k G)) ∈ ι.range) (j : Fin 3) :
    (∃ (n : ℕ) (a : A), t ^ 2 * ι (valueImpl Δ G) * ι (Y j) ^ n = ι a) ∧
      ∃ (n : ℕ) (a : A), t * ι (valueImpl Δ G) * ι (Y j) ^ n = ι a := by
  by_cases h0 : ι (Y j) = 0
  · exact ⟨⟨1, 0, by simp [h0]⟩, ⟨1, 0, by simp [h0]⟩⟩
  have hu : IsUnit (ι (Y j)) := isUnit_iff_ne_zero.mpr h0
  let R := Localization.Away (Y j)
  let φ : R →+* K := IsLocalization.Away.lift (Y j) hu
  have hφ : ∀ a : A, φ (algebraMap A R a) = ι a := IsLocalization.Away.lift_eq (Y j) hu
  let u : R := IsLocalization.Away.invSelf (Y j)
  let x : Fin 3 → R := u • fun k => algebraMap A R (Y k)
  let subalgebraInProof_2 : SubfieldWittVectorCondition R := map (algebraMap A R) G
  let S : Subring K := φ.range
  have hInjectiveEqSubtype_3 : ∀ a : A, ι a ∈ S := fun a => ⟨algebraMap A R a, hφ a⟩
  have hAbcAndLogarithmicRadicalBound : ∀ r : R, φ r ∈ S := fun r => ⟨r, rfl⟩
  have hx : x j = 1 := by
    simp only [x, Pi.smul_apply, smul_eq_mul, u]
    rw [mul_comm]
    exact IsLocalization.Away.mul_invSelf (Y j)
  have evalPderiv_4 : ∀ k, evalLeUniv subalgebraInProof_2 x k = u ^ (δ - 1) * algebraMap A R (eval Y (pderiv k G)) := by
    intro k
    simp only [evalLeUniv, subalgebraInProof_2, x]
    rw [pderiv_map, aevalEqEval_44 (algebraMap A R) hG.pderiv u Y]
  have hzeroImpl : eval x subalgebraInProof_2 = 0 := by
    have h := aevalEqEval_44 (algebraMap A R) hG u Y
    change (aeval x) subalgebraInProof_2 = 0
    simp only [subalgebraInProof_2, x]
    rw [h, hY, map_zero, mul_zero]
  let I : Ideal R := Ideal.span (Set.range (evalLeUniv subalgebraInProof_2 x))
  have hSubalgebraIdentity_32 := (hsq δ Δ hδ hΔ R subalgebraInProof_2 x j I (hG.map _) hx (fun k => Ideal.subset_span ⟨k, rfl⟩)).1 hzeroImpl
  have hvalImpl : φ (valueImpl Δ subalgebraInProof_2) = ι (valueImpl Δ G) := by
    simp only [subalgebraInProof_2]
    rw [valueEqAlgebraMap, hφ]
  let T : Ideal R :=
    { carrier := {z | t * φ z ∈ S}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add, mul_add] at *
        exact S.add_mem ha hb
      zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero, mul_zero]; exact S.zero_mem
      smul_mem' := fun c z hz => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at *
        rw [mul_left_comm]
        exact S.mul_mem (hAbcAndLogarithmicRadicalBound c) hz }
  let T2Impl : Ideal R :=
    { carrier := {z | t ^ 2 * φ z ∈ S}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add, mul_add] at *
        exact S.add_mem ha hb
      zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero, mul_zero]; exact S.zero_mem
      smul_mem' := fun c z hz => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at *
        rw [mul_left_comm]
        exact S.mul_mem (hAbcAndLogarithmicRadicalBound c) hz }
  have hIT : I ≤ T := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    show t * φ (evalLeUniv subalgebraInProof_2 x k) ∈ S
    rw [evalPderiv_4, map_mul, map_pow, hφ, mul_left_comm]
    obtain ⟨a, ha⟩ := ht k
    refine S.mul_mem (S.pow_mem (hAbcAndLogarithmicRadicalBound u) _) ?_
    rw [← ha]
    exact hInjectiveEqSubtype_3 a
  have hPowEqBy_623 : I ^ 2 ≤ T2Impl := by
    rw [pow_two]
    refine Ideal.mul_le.mpr fun a ha b hb => ?_
    show t ^ 2 * φ (a * b) ∈ S
    have h1 : t * φ a ∈ S := hIT ha
    have h2 : t * φ b ∈ S := hIT hb
    rw [map_mul, show t ^ 2 * (φ a * φ b) = (t * φ a) * (t * φ b) by ring]
    exact S.mul_mem h1 h2
  have hmem1Impl : t * φ (valueImpl Δ subalgebraInProof_2) ∈ S := hIT (Ideal.pow_le_self two_ne_zero hSubalgebraIdentity_32)
  have hmem2Impl : t ^ 2 * φ (valueImpl Δ subalgebraInProof_2) ∈ S := hPowEqBy_623 hSubalgebraIdentity_32
  rw [hvalImpl] at hmem1Impl hmem2Impl
  have hclear : ∀ s ∈ S, ∃ (n : ℕ) (a : A), s * ι (Y j) ^ n = ι a := by
    rintro s ⟨r, rfl⟩
    obtain ⟨⟨a, ⟨y, hy⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (Y j)) r
    obtain ⟨n, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.mp hy
    refine ⟨n, a, ?_⟩
    have := congrArg φ (IsLocalization.mk'_spec R a (⟨Y j ^ n, hy⟩ : Submonoid.powers (Y j)))
    rw [map_mul, hφ, hφ, map_pow] at this
    exact this
  exact ⟨hclear _ hmem2Impl, hclear _ hmem1Impl⟩

end Arithmetic.MilnorWood.PlaneCurves.StepProofs.IsDomainIsDiscreteValuationRing.MemPowersIffInvSelfTheory

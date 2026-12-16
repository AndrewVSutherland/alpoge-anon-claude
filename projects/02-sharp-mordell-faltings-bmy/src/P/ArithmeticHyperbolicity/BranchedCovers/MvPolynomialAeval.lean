import P.ArithmeticHyperbolicity.BranchedCovers.Algebraic

noncomputable section

open Set Filter Topology

namespace Arithmetic.MilnorWood.CoversAndRothBounds
open Hyperbolic (Space tendstoGtAtTop_3 subalgebraMetric)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {n : ℕ}

private lemma polynomialEqMvPolynomial_2 (ξ : Fin n → K) (t : K) (a : MvPolynomial (Fin n) k) :
    subalgebraMetric ξ t (Polynomial.C a) = MvPolynomial.aeval ξ a := by
  simp [subalgebraMetric]

private lemma subalgebraMetricEqZero (ξ : Fin n → K) (t : K) :
    subalgebraMetric ξ t (0 : Polynomial (MvPolynomial (Fin n) k)) = 0 := by
  simp [subalgebraMetric]

private lemma subalgebraMetricIdentity_2 (ξ : Fin n → K) (t : K) (p q : Polynomial (MvPolynomial (Fin n) k)) :
    subalgebraMetric ξ t (p + q) = subalgebraMetric ξ t p + subalgebraMetric ξ t q := by
  simp [subalgebraMetric, Polynomial.eval₂_add]

private lemma subalgebraMetricIdentity_3 (ξ : Fin n → K) (t : K) (p q : Polynomial (MvPolynomial (Fin n) k)) :
    subalgebraMetric ξ t (p * q) = subalgebraMetric ξ t p * subalgebraMetric ξ t q := by
  simp [subalgebraMetric, Polynomial.eval₂_mul]

private lemma subalgebraMetricIdentity_6 (ξ : Fin n → K) (t : K) (p : Polynomial (MvPolynomial (Fin n) k)) :
    subalgebraMetric ξ t (p * Polynomial.X) = subalgebraMetric ξ t p * t := by
  simp [subalgebraMetric]

private lemma polynomialIdentity_185 (p : Polynomial (MvPolynomial (Fin n) k)) :
    Polynomial.derivative (p * Polynomial.X) = Polynomial.derivative p * Polynomial.X + p := by
  simp [Polynomial.derivative_mul]

private lemma hdAevalMem (D : Derivation k K K) {S : Set K} (hS : S ⊆ R)
    (hD : ∀ s ∈ S, D s ∈ R) {s : K} (hs : s ∈ Algebra.adjoin k S) : D s ∈ R := by
  induction hs using Algebra.adjoin_induction with
  | mem x hx => exact hD x hx
  | algebraMap r => simp [R.zero_mem]
  | add x y _ _ ihx ihy => rw [map_add]; exact R.add_mem ihx ihy
  | mul x y hx hy ihx ihy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact R.add_mem (R.mul_mem (Algebra.adjoin_le hS hx) ihy) (R.mul_mem (Algebra.adjoin_le hS hy) ihx)

private lemma subalgebraMetricMemR (D : Derivation k K K) (ξ : Fin n → K) (t : K)
    (hξ : ∀ a : MvPolynomial (Fin n) k, D (MvPolynomial.aeval ξ a) ∈ R) (ht : t ∈ R)
    (S : Polynomial (MvPolynomial (Fin n) k)) :
    D (subalgebraMetric ξ t S) - subalgebraMetric ξ t (Polynomial.derivative S) * D t ∈ R := by
  induction S using Polynomial.induction_on with
  | C a => simpa [polynomialEqMvPolynomial_2, subalgebraMetricEqZero] using hξ a
  | add p q hp hq =>
    rw [subalgebraMetricIdentity_2, map_add, Polynomial.derivative_add, subalgebraMetricIdentity_2]
    convert R.add_mem hp hq using 1
    ring
  | monomial m a ih =>
    rw [pow_succ, ← mul_assoc, subalgebraMetricIdentity_6, polynomialIdentity_185, subalgebraMetricIdentity_2, subalgebraMetricIdentity_6,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    convert R.mul_mem ht ih using 1
    ring

private lemma mvPolynomialMemIntermediateField (ξ : Fin n → K) (a : MvPolynomial (Fin n) k) :
    MvPolynomial.aeval ξ a ∈ Algebra.adjoin k (range ξ) := by
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨a, rfl⟩

variable [Algebra k ℂ]

private lemma pointEq (φ : MvPolynomialAevalCondition R) {s : K} (h : s ∈ R) :
    φ.val s = (show R →ₐ[k] ℂ from φ) ⟨s, h⟩ := by
  simp [MvPolynomialAevalCondition.val, h]

private lemma addNePadicValRat (φ : MvPolynomialAevalCondition R) {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    φ.val (x + y) = φ.val x + φ.val y := by
  rw [pointEq φ hx, pointEq φ hy, pointEq φ (R.add_mem hx hy), ← map_add]
  rfl

private lemma algebraMapInProof_2 (φ : MvPolynomialAevalCondition R) {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    φ.val (x * y) = φ.val x * φ.val y := by
  rw [pointEq φ hx, pointEq φ hy, pointEq φ (R.mul_mem hx hy), ← map_mul]
  rfl

private lemma algebraMapIdentity_79 (φ : MvPolynomialAevalCondition R) (c : k) : φ.val (algebraMap k K c) = algebraMap k ℂ c := by
  rw [pointEq φ (R.algebraMap_mem c)]
  exact (show R →ₐ[k] ℂ from φ).commutes c

private lemma valueEqZero_2 (φ : MvPolynomialAevalCondition R) : φ.val (0 : K) = 0 := by
  simpa using algebraMapIdentity_79 φ 0

private lemma valuationEqOne (φ : MvPolynomialAevalCondition R) : φ.val (1 : K) = 1 := by
  simpa using algebraMapIdentity_79 φ 1

private def polynomialMvPolynomial_2 (D : Derivation k K K) (τ : Space n → MvPolynomialAevalCondition R) (ζ : Space n) (j : Fin n) (s : K) : ℂ :=
  fderiv ℂ (MvPolynomialAevalCondition.val s ∘ τ) ζ (tendstoGtAtTop_3 j) - (τ ζ).val (D s)

section NumberFieldFinrankCondition_16
variable (D : Derivation k K K) (τ : Space n → MvPolynomialAevalCondition R) (ζ : Space n) (j : Fin n)

private lemma algebraMapEqZero_31 (c : k) : polynomialMvPolynomial_2 D τ ζ j (algebraMap k K c) = 0 := by
  have hf : MvPolynomialAevalCondition.val (algebraMap k K c) ∘ τ = fun _ => algebraMap k ℂ c :=
    funext fun z => algebraMapIdentity_79 (τ z) c
  simp [polynomialMvPolynomial_2, hf, valueEqZero_2]

private lemma mulBoundInProof_66 : polynomialMvPolynomial_2 D τ ζ j 0 = 0 := by
  simpa using algebraMapEqZero_31 D τ ζ j 0

private lemma parMatrixIdentityEq : polynomialMvPolynomial_2 D τ ζ j 1 = 0 := by
  simpa using algebraMapEqZero_31 D τ ζ j 1

variable (hdiff : ∀ s ∈ R, DifferentiableAt ℂ (MvPolynomialAevalCondition.val s ∘ τ) ζ) (hRMembership : ∀ s ∈ R, D s ∈ R)
include hdiff hRMembership

private lemma addIdentity_232 {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    polynomialMvPolynomial_2 D τ ζ j (x + y) = polynomialMvPolynomial_2 D τ ζ j x + polynomialMvPolynomial_2 D τ ζ j y := by
  have hf : MvPolynomialAevalCondition.val (x + y) ∘ τ = MvPolynomialAevalCondition.val x ∘ τ + MvPolynomialAevalCondition.val y ∘ τ :=
    funext fun z => addNePadicValRat (τ z) hx hy
  simp only [polynomialMvPolynomial_2]
  rw [hf, fderiv_add (hdiff x hx) (hdiff y hy), map_add, addNePadicValRat _ (hRMembership x hx) (hRMembership y hy)]
  simp only [FunLike.coe_add, Pi.add_apply]
  ring

private lemma valuationLtOne_35 {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    polynomialMvPolynomial_2 D τ ζ j (x * y) = (τ ζ).val x * polynomialMvPolynomial_2 D τ ζ j y + (τ ζ).val y * polynomialMvPolynomial_2 D τ ζ j x := by
  have hf : MvPolynomialAevalCondition.val (x * y) ∘ τ = (MvPolynomialAevalCondition.val x ∘ τ) * (MvPolynomialAevalCondition.val y ∘ τ) :=
    funext fun z => algebraMapInProof_2 (τ z) hx hy
  simp only [polynomialMvPolynomial_2]
  rw [hf, fderiv_mul (hdiff x hx) (hdiff y hy), Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    addNePadicValRat _ (R.mul_mem hx (hRMembership y hy)) (R.mul_mem hy (hRMembership x hx)), algebraMapInProof_2 _ hx (hRMembership y hy),
    algebraMapInProof_2 _ hy (hRMembership x hx)]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Function.comp_apply]
  ring

private lemma valueEqZero_1332 {S : Set K} (hS : S ⊆ R) (h : ∀ s ∈ S, polynomialMvPolynomial_2 D τ ζ j s = 0)
    {s : K} (hs : s ∈ Algebra.adjoin k S) : polynomialMvPolynomial_2 D τ ζ j s = 0 := by
  induction hs using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap r => exact algebraMapEqZero_31 D τ ζ j r
  | add x y hx hy ihx ihy =>
    rw [addIdentity_232 D τ ζ j hdiff hRMembership (Algebra.adjoin_le hS hx) (Algebra.adjoin_le hS hy), ihx, ihy, add_zero]
  | mul x y hx hy ihx ihy =>
    rw [valuationLtOne_35 D τ ζ j hdiff hRMembership (Algebra.adjoin_le hS hx) (Algebra.adjoin_le hS hy), ihx, ihy]
    ring

private lemma subalgebraMetricIdentity_8 (ξ : Fin n → K) (t : K) (hξ : ∀ a : MvPolynomial (Fin n) k, polynomialMvPolynomial_2 D τ ζ j (MvPolynomial.aeval ξ a) = 0)
    (hvalImpl : ∀ S : Polynomial (MvPolynomial (Fin n) k), subalgebraMetric ξ t S ∈ R) (ht : t ∈ R)
    (S : Polynomial (MvPolynomial (Fin n) k)) :
    polynomialMvPolynomial_2 D τ ζ j (subalgebraMetric ξ t S) = (τ ζ).val (subalgebraMetric ξ t (Polynomial.derivative S)) * polynomialMvPolynomial_2 D τ ζ j t := by
  induction S using Polynomial.induction_on with
  | C a => simp [polynomialEqMvPolynomial_2, subalgebraMetricEqZero, hξ, valueEqZero_2]
  | add p q hp hq =>
    rw [subalgebraMetricIdentity_2, addIdentity_232 D τ ζ j hdiff hRMembership (hvalImpl p) (hvalImpl q), hp, hq, Polynomial.derivative_add,
      subalgebraMetricIdentity_2, addNePadicValRat _ (hvalImpl _) (hvalImpl _)]
    ring
  | monomial m a ih =>
    have hp := hvalImpl (Polynomial.C a * Polynomial.X ^ m)
    rw [pow_succ, ← mul_assoc, subalgebraMetricIdentity_6, valuationLtOne_35 D τ ζ j hdiff hRMembership hp ht, ih, polynomialIdentity_185,
      subalgebraMetricIdentity_2, subalgebraMetricIdentity_6, addNePadicValRat _ (R.mul_mem (hvalImpl _) ht) hp, algebraMapInProof_2 _ (hvalImpl _) ht]
    ring

end NumberFieldFinrankCondition_16

theorem mvPolynomialAeval_17 : SubalgebraConditionCondition_5 := by
  intro reflInProof_15 skelInProof_5 k K _ _ _ _ n ξ t Δ Z hZImpl D hD
  obtain ⟨-, -, hδ, hvalImpl, -⟩ := reflInProof_15 k K n ξ t Δ Z hZImpl
  obtain ⟨-, -, hmodImpl⟩ := skelInProof_5 k K n ξ t Δ Z hZImpl
  obtain ⟨-, ⟨P, -, ⟨a, b, hab⟩, hdvd⟩, -⟩ := hZImpl
  set δ := MvPolynomial.aeval ξ Δ with hAddIdentity_8
  have hvalImpl : ∀ S, subalgebraMetric ξ t S ∈ subalgebraInProof_43 ξ t Δ := fun S => (hvalImpl S).1
  have ht : t ∈ subalgebraInProof_43 ξ t Δ := Algebra.subset_adjoin (mem_insert _ _)
  have hinv : δ⁻¹ ∈ subalgebraInProof_43 ξ t Δ := Algebra.subset_adjoin (mem_insert_of_mem _ (mem_insert _ _))
  have hrange : range ξ ⊆ subalgebraInProof_43 ξ t Δ := fun _ hx =>
    Algebra.subset_adjoin (mem_insert_of_mem _ (mem_insert_of_mem _ hx))
  have hgen : insert t (insert δ⁻¹ (range ξ)) ⊆ subalgebraInProof_43 ξ t Δ := Algebra.subset_adjoin
  have hP0 : subalgebraMetric ξ t P = 0 := (hdvd P).2 dvd_rfl
  have hrootsInProof_8 : subalgebraMetric ξ t b * subalgebraMetric ξ t (Polynomial.derivative P) = δ := by
    have := congrArg (subalgebraMetric ξ t) hab
    rwa [subalgebraMetricIdentity_2, subalgebraMetricIdentity_3, subalgebraMetricIdentity_3, hP0, mul_zero, zero_add, polynomialEqMvPolynomial_2] at this
  have hExpEqInvLeOfInvLe : δ * δ⁻¹ = 1 := mul_inv_cancel₀ hδ
  have hunit : subalgebraMetric ξ t (Polynomial.derivative P) * (subalgebraMetric ξ t b * δ⁻¹) = 1 := by
    rw [← hExpEqInvLeOfInvLe, ← hrootsInProof_8]
    ring
  have hRMembership : ∀ j, ∀ s ∈ subalgebraInProof_43 ξ t Δ, D j s ∈ subalgebraInProof_43 ξ t Δ := by
    intro j
    have aevalInProof_89 : ∀ a, D j (MvPolynomial.aeval ξ a) ∈ subalgebraInProof_43 ξ t Δ := fun a =>
      hdAevalMem (D j) hrange
        (by rintro _ ⟨i, rfl⟩; rw [hD]; split_ifs <;> simp)
        (mvPolynomialMemIntermediateField ξ a)
    have hDt : D j t ∈ subalgebraInProof_43 ξ t Δ := by
      have h := subalgebraMetricMemR (D j) ξ t aevalInProof_89 ht P
      rw [hP0, map_zero, zero_sub] at h
      have he : D j t = -(-(subalgebraMetric ξ t (Polynomial.derivative P) * D j t) * (subalgebraMetric ξ t b * δ⁻¹)) := by
        linear_combination (-(D j t)) * hunit
      rw [he]
      exact Subalgebra.neg_mem _ (Subalgebra.mul_mem _ h (Subalgebra.mul_mem _ (hvalImpl b) hinv))
    have hHahnSeriesIdentity_2 : D j δ⁻¹ ∈ subalgebraInProof_43 ξ t Δ := by
      have h := congrArg (D j) hExpEqInvLeOfInvLe
      rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
      have he : D j δ⁻¹ = -(δ⁻¹ * δ⁻¹ * D j δ) := by
        linear_combination δ⁻¹ * h - D j δ⁻¹ * hExpEqInvLeOfInvLe
      rw [he]
      exact Subalgebra.neg_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hinv hinv) (aevalInProof_89 Δ))
    intro s hs
    refine hdAevalMem (D j) hgen ?_ hs
    rintro _ (rfl | rfl | ⟨i, rfl⟩)
    · exact hDt
    · exact hHahnSeriesIdentity_2
    · simpa using aevalInProof_89 (MvPolynomial.X i)
  intro s hs j
  refine ⟨hRMembership j s hs, fun O τ hτ ζ hζ => ?_⟩
  have hdiff : ∀ s ∈ subalgebraInProof_43 ξ t Δ, DifferentiableAt ℂ (MvPolynomialAevalCondition.val s ∘ τ) ζ := fun s hs =>
    ((hmodImpl s hs).1 O τ hτ).differentiableAt (hτ.1.mem_nhds hζ)
  have hξ : ∀ i, polynomialMvPolynomial_2 (D j) τ ζ j (ξ i) = 0 := by
    intro i
    have logHeightLeFinrank : MvPolynomialAevalCondition.val (ξ i) ∘ τ =ᶠ[𝓝 ζ] fun z : Space n => z i := by
      filter_upwards [hτ.1.mem_nhds hζ] with z hz
      exact congrFun (hτ.2.2 z hz).2 i
    have hproj : (fun z : Space n => z i) = ⇑(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i) :=
      rfl
    simp only [polynomialMvPolynomial_2]
    rw [logHeightLeFinrank.fderiv_eq, hproj, ContinuousLinearMap.fderiv, hD]
    split_ifs with h
    · subst h; simp [tendstoGtAtTop_3, valuationEqOne]
    · simp [tendstoGtAtTop_3, h, valueEqZero_2]
  have aevalEqEvalEval : ∀ a, polynomialMvPolynomial_2 (D j) τ ζ j (MvPolynomial.aeval ξ a) = 0 := fun a =>
    valueEqZero_1332 (D j) τ ζ j hdiff (hRMembership j) hrange (by rintro _ ⟨i, rfl⟩; exact hξ i)
      (mvPolynomialMemIntermediateField ξ a)
  have hFrameIdentity_15 : (τ ζ).val (subalgebraMetric ξ t (Polynomial.derivative P)) ≠ 0 := by
    intro h0
    have := congrArg (τ ζ).val hunit
    rw [algebraMapInProof_2 _ (hvalImpl _) (Subalgebra.mul_mem _ (hvalImpl b) hinv), h0, zero_mul, valuationEqOne] at this
    exact zero_ne_one this
  have hdt : polynomialMvPolynomial_2 (D j) τ ζ j t = 0 := by
    have h := subalgebraMetricIdentity_8 (D j) τ ζ j hdiff (hRMembership j) ξ t aevalEqEvalEval hvalImpl ht P
    rw [hP0, mulBoundInProof_66 (D j) τ ζ j] at h
    exact (mul_eq_zero.1 h.symm).resolve_left hFrameIdentity_15
  have hDenIdentity_4 : polynomialMvPolynomial_2 (D j) τ ζ j δ⁻¹ = 0 := by
    have algebraMapInProof_163 : δ ∈ subalgebraInProof_43 ξ t Δ := Algebra.adjoin_le hrange (mvPolynomialMemIntermediateField ξ Δ)
    have h := valuationLtOne_35 (D j) τ ζ j hdiff (hRMembership j) algebraMapInProof_163 hinv
    rw [hExpEqInvLeOfInvLe, parMatrixIdentityEq (D j) τ ζ j, aevalEqEvalEval Δ, mul_zero, add_zero] at h
    have hPowEqMapPow_4 : (τ ζ).val δ ≠ 0 := by
      intro h0
      have := congrArg (τ ζ).val hExpEqInvLeOfInvLe
      rw [algebraMapInProof_2 _ algebraMapInProof_163 hinv, h0, zero_mul, valuationEqOne] at this
      exact zero_ne_one this
    exact (mul_eq_zero.1 h.symm).resolve_left hPowEqMapPow_4
  have hallImpl := valueEqZero_1332 (D j) τ ζ j hdiff (hRMembership j) hgen
    (by rintro _ (rfl | rfl | ⟨i, rfl⟩); exacts [hdt, hDenIdentity_4, hξ i]) hs
  exact sub_eq_zero.1 hallImpl

end Arithmetic.MilnorWood.CoversAndRothBounds

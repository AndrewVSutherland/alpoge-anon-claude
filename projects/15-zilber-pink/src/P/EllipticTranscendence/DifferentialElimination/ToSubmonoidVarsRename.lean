import Mathlib
import P.EllipticTranscendence.DifferentialElimination.NumberFieldLamCondition
import P.EllipticTranscendence.DifferentialElimination.VarsCore
import P.EllipticTranscendence.DifferentialElimination.LeadingCoeffHsurj

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.X.AddValuationMaxSynthPendingDepthTheory

open Polynomial IsogenyEstimates.E

abbrev submoduleInProof_32 (z : ℕ) : Type := {i : Fin 10 // i.val < z}

abbrev SubmoduleCarrier_3 (z : ℕ) : Type := {i : submoduleInProof_32 z // i.1.val + 1 < z}

noncomputable def mvPolynomialInProof_206 {FractionRingMvPolynomialCarrier : Type} [Field FractionRingMvPolynomialCarrier] (z : ℕ) (η : Fin 10 → FractionRingMvPolynomialCarrier) :
    MvPolynomial (submoduleInProof_32 z) ℤ →ₐ[ℤ] FractionRingMvPolynomialCarrier :=
  MvPolynomial.aeval fun i => η i.1

noncomputable def ZsImpl (z : ℕ) : Subring (MvPolynomial (submoduleInProof_32 z) ℤ) :=
  (MvPolynomial.rename (R := ℤ) (Subtype.val : SubmoduleCarrier_3 z → submoduleInProof_32 z)).range.toSubring

theorem mvPolynomialMemT {R FractionRingMvPolynomialCarrier ι' S : Type} [CommRing R] [Field FractionRingMvPolynomialCarrier] [Algebra R FractionRingMvPolynomialCarrier] [SetLike S FractionRingMvPolynomialCarrier]
    [SubringClass S FractionRingMvPolynomialCarrier] (T : S)
    (x : ι' → FractionRingMvPolynomialCarrier) (hx : ∀ i, x i ∈ T) (p : MvPolynomial ι' R)
    (hC : ∀ r : R, algebraMap R FractionRingMvPolynomialCarrier r ∈ T) : MvPolynomial.aeval x p ∈ T := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [MvPolynomial.aeval_C]; exact hC r
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (hx i)

theorem injectiveMvPolynomial_8 {FractionRingMvPolynomialCarrier : Type} [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier] (z : ℕ) (η : Fin 10 → FractionRingMvPolynomialCarrier)
    (hAI : AlgebraicIndependent ℚ (fun i : submoduleInProof_32 z => η i.1)) : Function.Injective (mvPolynomialInProof_206 z η) := by
  intro a b hab
  have h1 := (algebraicIndependent_iff_injective_aeval.1 hAI)
  have h2 : ∀ p : MvPolynomial (submoduleInProof_32 z) ℤ,
      mvPolynomialInProof_206 z η p = MvPolynomial.aeval (fun i : submoduleInProof_32 z => η i.1)
        (MvPolynomial.map (algebraMap ℤ ℚ) p) := fun p => by
    rw [MvPolynomial.aeval_map_algebraMap]; rfl
  rw [h2, h2] at hab
  exact MvPolynomial.map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ)) (h1 hab)

theorem intermediateFieldMembership_13 {FractionRingMvPolynomialCarrier : Type} [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier] (z : ℕ) (η : Fin 10 → FractionRingMvPolynomialCarrier) (i : Fin 10)
    (hi : i.val + 1 < z) : η i ∈ intermediateFieldInProof_26 z η :=
  IntermediateField.subset_adjoin ℚ _ ⟨i, hi, rfl⟩

theorem mvPolynomialMemAdjoin_3 {FractionRingMvPolynomialCarrier : Type} [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier] (z : ℕ) (η : Fin 10 → FractionRingMvPolynomialCarrier)
    (w : Fin 10) (hw : w.val + 1 = z) (x : MvPolynomial (submoduleInProof_32 z) ℤ) :
    mvPolynomialInProof_206 z η x ∈ Algebra.adjoin (intermediateFieldInProof_26 z η) {η w} := by
  refine mvPolynomialMemT (R := ℤ) (Algebra.adjoin (intermediateFieldInProof_26 z η) {η w}) _ (fun i => ?_) x
    (fun r => by rw [eq_intCast]; exact intCast_mem _ r)
  by_cases hi : i.1.val + 1 < z
  · exact Subalgebra.algebraMap_mem _ (⟨η i.1, intermediateFieldMembership_13 z η i.1 hi⟩ : intermediateFieldInProof_26 z η)
  · have : i.1 = w := Fin.ext (by have := i.2; omega)
    rw [this]; exact Algebra.self_mem_adjoin_singleton _ _

theorem mvPolynomialMemIntermediateField_2 {FractionRingMvPolynomialCarrier : Type} [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier] (z : ℕ) (η : Fin 10 → FractionRingMvPolynomialCarrier)
    (d : MvPolynomial (submoduleInProof_32 z) ℤ) (hd : d ∈ ZsImpl z) : mvPolynomialInProof_206 z η d ∈ intermediateFieldInProof_26 z η := by
  have hd' : d ∈ (MvPolynomial.rename (R := ℤ) (Subtype.val : SubmoduleCarrier_3 z → submoduleInProof_32 z)).range := hd
  obtain ⟨d', rfl⟩ := hd'
  rw [mvPolynomialInProof_206, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_rename]
  have h1 : ∀ i : SubmoduleCarrier_3 z, ((fun i : submoduleInProof_32 z => η i.1) ∘ Subtype.val) i ∈ intermediateFieldInProof_26 z η :=
    fun i => intermediateFieldMembership_13 z η i.1.1 i.2
  have h2 : ∀ r : ℤ, algebraMap ℤ FractionRingMvPolynomialCarrier r ∈ intermediateFieldInProof_26 z η := fun r => by
    rw [eq_intCast]; exact intCast_mem _ r
  exact mvPolynomialMemT (R := ℤ) (S := IntermediateField ℚ FractionRingMvPolynomialCarrier) (intermediateFieldInProof_26 z η) _ h1 d' h2

def mvPolynomialInProof_921 {FractionRingMvPolynomialCarrier : Type} [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier] (z : ℕ) (η : Fin 10 → FractionRingMvPolynomialCarrier) : Set FractionRingMvPolynomialCarrier :=
  {k | ∃ d ∈ ZsImpl z, ∃ x ∈ ZsImpl z, mvPolynomialInProof_206 z η d ≠ 0 ∧ mvPolynomialInProof_206 z η x = mvPolynomialInProof_206 z η d * k}

noncomputable def intermediateFieldInProof_42 {FractionRingMvPolynomialCarrier : Type} [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier] (z : ℕ) (η : Fin 10 → FractionRingMvPolynomialCarrier) :
    IntermediateField ℚ FractionRingMvPolynomialCarrier where
  carrier := mvPolynomialInProof_921 z η
  mul_mem' := by
    rintro a b ⟨d1, hd1Impl, x1, hx1, hPowEqPowLePowLeft_22, h1⟩ ⟨d2, hd2Impl, x2Impl, hx2, hNonZeroDivisorsDistinct, h2⟩
    refine ⟨d1 * d2, (ZsImpl z).mul_mem hd1Impl hd2Impl, x1 * x2Impl, (ZsImpl z).mul_mem hx1 hx2, ?_, ?_⟩
    · rw [map_mul]; exact mul_ne_zero hPowEqPowLePowLeft_22 hNonZeroDivisorsDistinct
    · rw [map_mul, map_mul, h1, h2]; ring
  one_mem' := ⟨1, (ZsImpl z).one_mem, 1, (ZsImpl z).one_mem, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨d1, hd1Impl, x1, hx1, hPowEqPowLePowLeft_22, h1⟩ ⟨d2, hd2Impl, x2Impl, hx2, hNonZeroDivisorsDistinct, h2⟩
    refine ⟨d1 * d2, (ZsImpl z).mul_mem hd1Impl hd2Impl, x1 * d2 + x2Impl * d1,
      (ZsImpl z).add_mem ((ZsImpl z).mul_mem hx1 hd2Impl) ((ZsImpl z).mul_mem hx2 hd1Impl), ?_, ?_⟩
    · rw [map_mul]; exact mul_ne_zero hPowEqPowLePowLeft_22 hNonZeroDivisorsDistinct
    · rw [map_add, map_mul, map_mul, map_mul, h1, h2]; ring
  zero_mem' := ⟨1, (ZsImpl z).one_mem, 0, (ZsImpl z).zero_mem, by simp, by simp⟩
  algebraMap_mem' := by
    intro r
    refine ⟨(r.den : MvPolynomial (submoduleInProof_32 z) ℤ), natCast_mem (ZsImpl z) _,
      (r.num : MvPolynomial (submoduleInProof_32 z) ℤ), intCast_mem (ZsImpl z) _, ?_, ?_⟩
    · rw [map_natCast]; exact_mod_cast r.den_nz
    · rw [map_natCast, map_intCast, eq_ratCast]
      have hd : (r.den : FractionRingMvPolynomialCarrier) ≠ 0 := by exact_mod_cast r.den_nz
      rw [Rat.cast_def]
      field_simp
  inv_mem' := by
    rintro k ⟨d, hd, x, hx, hd0Impl, h⟩
    by_cases hk : k = 0
    · rw [hk, inv_zero]; exact ⟨1, (ZsImpl z).one_mem, 0, (ZsImpl z).zero_mem, by simp, by simp⟩
    · refine ⟨x, hx, d, hd, ?_, ?_⟩
      · rw [h]; exact mul_ne_zero hd0Impl hk
      · rw [h]; field_simp

theorem mvPolynomialDistinct_27 {FractionRingMvPolynomialCarrier : Type} [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier] (z : ℕ) (η : Fin 10 → FractionRingMvPolynomialCarrier)
    (k : FractionRingMvPolynomialCarrier) (hk : k ∈ intermediateFieldInProof_26 z η) :
    ∃ d ∈ ZsImpl z, ∃ x ∈ ZsImpl z, mvPolynomialInProof_206 z η d ≠ 0 ∧ mvPolynomialInProof_206 z η x = mvPolynomialInProof_206 z η d * k := by
  have hle : intermediateFieldInProof_26 z η ≤ intermediateFieldInProof_42 z η := by
    rw [intermediateFieldInProof_26, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    have hi' : i.val + 1 < z := hi
    refine ⟨1, (ZsImpl z).one_mem, MvPolynomial.rename Subtype.val
      (MvPolynomial.X (⟨⟨i, by omega⟩, hi'⟩ : SubmoduleCarrier_3 z)), ⟨_, rfl⟩, by simp, ?_⟩
    simp [mvPolynomialInProof_206]
  exact hle hk

theorem finiteDimensionalIntermediateField_15 {FractionRingMvPolynomialCarrier : Type} [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier] (z : ℕ) (η : Fin 10 → FractionRingMvPolynomialCarrier)
    (w : Fin 10) (hw : w.val + 1 = z) (hfin : FiniteDimensional (intermediateFieldInProof_28 z η) FractionRingMvPolynomialCarrier) :
    FiniteDimensional (IntermediateField.adjoin (intermediateFieldInProof_26 z η) {η w}) FractionRingMvPolynomialCarrier := by
  set E := IntermediateField.adjoin (intermediateFieldInProof_26 z η) {η w}
  have hle : intermediateFieldInProof_28 z η ≤ E.restrictScalars ℚ := by
    rw [intermediateFieldInProof_28, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    change η i ∈ E
    by_cases hi' : i.val + 1 < z
    · exact E.algebraMap_mem (⟨η i, intermediateFieldMembership_13 z η i hi'⟩ : intermediateFieldInProof_26 z η)
    · have : i = w := Fin.ext (by simp [relInProof_2] at hi; omega)
      rw [this]; exact IntermediateField.mem_adjoin_simple_self _ _
  let _ := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower (intermediateFieldInProof_28 z η) (E.restrictScalars ℚ) FractionRingMvPolynomialCarrier := .of_algebraMap_eq' rfl
  have h2 : FiniteDimensional (E.restrictScalars ℚ) FractionRingMvPolynomialCarrier :=
    Module.Finite.of_restrictScalars_finite (intermediateFieldInProof_28 z η) _ FractionRingMvPolynomialCarrier
  exact h2


open scoped IntermediateField.algebraAdjoinAdjoin in
theorem intermediateFieldMvPolynomial {FractionRingMvPolynomialCarrier : Type} [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier] (z : ℕ) (η : Fin 10 → FractionRingMvPolynomialCarrier)
    (w : Fin 10) (hw : w.val + 1 = z)
    (hAI : AlgebraicIndependent ℚ (fun i : submoduleInProof_32 z => η i.1))
    (hfin : FiniteDimensional (intermediateFieldInProof_28 z η) FractionRingMvPolynomialCarrier)
    (P : (MvPolynomial (submoduleInProof_32 z) ℤ)[X]) (hP : Irreducible P) (hdegImpl : 1 ≤ P.natDegree) (φ : FractionRingMvPolynomialCarrier)
    (hφ : (P.map (mvPolynomialInProof_206 z η).toRingHom).eval φ = 0) (N : MvPolynomial (submoduleInProof_32 z) ℤ)
    (hN : ∀ (v : AddValuation FractionRingMvPolynomialCarrier (WithTop ℤ)) (π : FractionRingMvPolynomialCarrier),
      IsogenyEstimates.G.AlgebraMapCondition_10 (κ := intermediateFieldInProof_26 z η) (η w) v π → 0 < v (mvPolynomialInProof_206 z η N) → 0 ≤ v φ) :
    VarsUnivFilterCondition z (MvPolynomial.rename Subtype.val N)
      (MvPolynomial.rename Subtype.val P.leadingCoeff) := by
  classical
  let ι : MvPolynomial (submoduleInProof_32 z) ℤ →+* Algebra.adjoin (intermediateFieldInProof_26 z η) {η w} :=
    (mvPolynomialInProof_206 z η).toRingHom.codRestrict _ (mvPolynomialMemAdjoin_3 z η w hw)
  have hAdjoinEqMvPolynomial : ∀ x, ((ι x : Algebra.adjoin (intermediateFieldInProof_26 z η) {η w}) : FractionRingMvPolynomialCarrier) = mvPolynomialInProof_206 z η x := fun x => rfl
  have hι : Function.Injective ι := fun a b h =>
    injectiveMvPolynomial_8 z η hAI (by rw [← hAdjoinEqMvPolynomial, ← hAdjoinEqMvPolynomial, h])
  have hZImpl : ∀ d ∈ (ZsImpl z).toSubmonoid, d ≠ 0 → IsUnit (ι d) := by
    intro d hd hd0Impl
    have hmem := mvPolynomialMemIntermediateField_2 z η d hd
    let k : intermediateFieldInProof_26 z η := ⟨mvPolynomialInProof_206 z η d, hmem⟩
    have hk : k ≠ 0 := fun h => hd0Impl (injectiveMvPolynomial_8 z η hAI (by
      rw [map_zero]; exact congrArg Subtype.val h))
    refine isUnit_iff_exists_inv.2 ⟨algebraMap (intermediateFieldInProof_26 z η) _ k⁻¹, ?_⟩
    apply Subtype.ext
    rw [Subalgebra.coe_mul, hAdjoinEqMvPolynomial, Subalgebra.coe_algebraMap, Subalgebra.coe_one]
    have e : mvPolynomialInProof_206 z η d = algebraMap (intermediateFieldInProof_26 z η) FractionRingMvPolynomialCarrier k := rfl
    rw [e, ← map_mul, mul_inv_cancel₀ hk, map_one]
  have hlift : ∀ a : Algebra.adjoin (intermediateFieldInProof_26 z η) {η w},
      ∃ d ∈ (ZsImpl z).toSubmonoid, d ≠ 0 ∧ ∃ x, ι x = ι d * a := by
    have key : ∀ p : Polynomial (intermediateFieldInProof_26 z η), ∃ d ∈ ZsImpl z, d ≠ 0 ∧ ∃ x,
        mvPolynomialInProof_206 z η x = mvPolynomialInProof_206 z η d * Polynomial.aeval (η w) p := by
      intro p
      induction p using Polynomial.induction_on' with
      | add f g hf hg =>
        obtain ⟨d1, hHcoordEach, hd1Impl, x1, hx1⟩ := hf
        obtain ⟨d2, hAddValuation_21, hd2Impl, x2Impl, hx2⟩ := hg
        refine ⟨d1 * d2, (ZsImpl z).mul_mem hHcoordEach hAddValuation_21, mul_ne_zero hd1Impl hd2Impl, x1 * d2 + x2Impl * d1, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul, hx1, hx2, map_add]; ring
      | monomial n k =>
        obtain ⟨d, hd, x, hx, hd0Impl, h⟩ := mvPolynomialDistinct_27 z η k k.2
        refine ⟨d, hd, fun h0 => hd0Impl (by rw [h0, map_zero]),
          x * MvPolynomial.X ⟨w, by omega⟩ ^ n, ?_⟩
        rw [map_mul, map_pow, h, Polynomial.aeval_monomial]
        simp only [mvPolynomialInProof_206, MvPolynomial.aeval_X]
        rw [IntermediateField.algebraMap_apply]
        ring
    rintro ⟨a, ha⟩
    have ha' := ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
    obtain ⟨p, hp⟩ := ha'
    obtain ⟨d, hd, hd0Impl, x, hx⟩ := key p
    refine ⟨d, hd, hd0Impl, x, Subtype.ext ?_⟩
    rw [Subalgebra.coe_mul, hAdjoinEqMvPolynomial, hAdjoinEqMvPolynomial, hx]
    exact congrArg _ hp
  have hK := finiteDimensionalIntermediateField_15 z η w hw hfin
  have hφ' : Polynomial.aeval φ (P.map ι) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    rw [Polynomial.eval_map] at hφ
    exact hφ
  obtain ⟨x, y, d, cardinalInProof_2, hd0Impl, hxy⟩ := leadingCoeffHsurj hK _ rfl ι hι (ZsImpl z).toSubmonoid hZImpl
    hlift P hP hdegImpl φ hφ' N (fun v π hvImpl hNMembership => hN v π hvImpl hNMembership)
  have hVarsSubsetUniv : ∀ p : MvPolynomial (submoduleInProof_32 z) ℤ, (MvPolynomial.rename Subtype.val p).vars ⊆ univFilter_4 z := by
    intro p i hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (MvPolynomial.vars_rename _ p hi)
    simp [univFilter_4, j.2]
  refine ⟨MvPolynomial.rename Subtype.val x, MvPolynomial.rename Subtype.val y, hVarsSubsetUniv x, hVarsSubsetUniv y, ?_, ?_⟩
  · rw [← map_mul, ← map_mul, ← map_add, hxy]
    exact fun h => hd0Impl (MvPolynomial.rename_injective _ Subtype.val_injective (by rw [h, map_zero]))
  · rw [← map_mul, ← map_mul, ← map_add, hxy]
    have hd' : d ∈ (MvPolynomial.rename (R := ℤ) (Subtype.val : SubmoduleCarrier_3 z → submoduleInProof_32 z)).range := cardinalInProof_2
    obtain ⟨d', rfl⟩ := hd'
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_rename]
    intro i hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (MvPolynomial.vars_rename _ d' hi)
    simp only [univFilter_4, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp]
    have := j.2; omega

end IsogenyEstimates.X.AddValuationMaxSynthPendingDepthTheory

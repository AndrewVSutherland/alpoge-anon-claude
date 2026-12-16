import Mathlib
import P.EllipticTranscendence.DifferentialElimination.NumberFieldLamCondition
import P.EllipticTranscendence.DifferentialElimination.LamBind
import P.EllipticTranscendence.DifferentialElimination.AevalNatDegree

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.E

namespace MonMaxSynthPendingDepthTheory

open MvPolynomial IsogenyEstimates.G

section ZetaCarrier

variable {FractionRingMvPolynomialCarrier : Type} [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier]

theorem charZeroIntermediateField_2 (z : ℕ) (η : Fin 10 → FractionRingMvPolynomialCarrier) : CharZero (intermediateFieldInProof_26 z η) := inferInstance

noncomputable def polynomialIntermediateField (z : ℕ) (η : Fin 10 → FractionRingMvPolynomialCarrier) (w : Fin 10) :
    Fin 10 → Polynomial (intermediateFieldInProof_26 z η) := fun i =>
  if i = w then Polynomial.X else
    if h : i.val + 1 < z then
      Polynomial.C ⟨η i, IntermediateField.subset_adjoin _ _ ⟨i, h, rfl⟩⟩ else 0

theorem natDegreeLeOne_6 (z : ℕ) (η : Fin 10 → FractionRingMvPolynomialCarrier) (w : Fin 10) (i : Fin 10) :
    (polynomialIntermediateField z η w i).natDegree ≤ 1 := by
  unfold polynomialIntermediateField
  split_ifs <;> simp

theorem polynomialEqAeval_13 (z : ℕ) (η : Fin 10 → FractionRingMvPolynomialCarrier) (w : Fin 10) (hw : w.val + 1 = z)
    (b : MvPolynomial (Fin 10) ℤ) (hb : b.vars ⊆ univFilter_4 z) :
    Polynomial.aeval (η w) (aeval (polynomialIntermediateField z η w) b) = aeval η b := by
  have := hom_congr_vars (f₁ := (Polynomial.aeval (η w)).toRingHom.comp
      (aeval (polynomialIntermediateField z η w)).toRingHom) (f₂ := (aeval η).toRingHom) (p₁ := b) (p₂ := b)
    (RingHom.ext_int _ _) ?_ rfl
  · simpa using this
  · intro i hi _
    have hi' : i.val < z := by
      have := hb hi
      simpa [univFilter_4] using this
    simp only [RingHom.coe_comp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Function.comp_apply,
      aeval_X]
    unfold polynomialIntermediateField
    by_cases hCircleIntegrableEqBy : i = w
    · subst hCircleIntegrableEqBy; simp
    · rw [if_neg hCircleIntegrableEqBy, dif_pos (by
        have : i.val ≠ w.val := fun h => hCircleIntegrableEqBy (Fin.ext h)
        omega)]
      simp

theorem aevalLeTotalDegree_12 (z : ℕ) (η : Fin 10 → FractionRingMvPolynomialCarrier) (w : Fin 10)
    (b : MvPolynomial (Fin 10) ℤ) :
    (aeval (polynomialIntermediateField z η w) b).natDegree ≤ b.totalDegree := by
  conv_lhs => rw [b.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  rw [aeval_monomial, Finsupp.prod]
  refine le_trans (Polynomial.natDegree_mul_le) ?_
  rw [show (algebraMap ℤ (Polynomial (intermediateFieldInProof_26 z η))) (b.coeff d) =
      Polynomial.C (algebraMap ℤ (intermediateFieldInProof_26 z η) (b.coeff d)) from rfl, Polynomial.natDegree_C, zero_add]
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  refine le_trans (Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le) ?_
  refine le_trans (Finset.sum_le_sum fun i _ =>
    Nat.mul_le_mul_left (d i) (natDegreeLeOne_6 z η w i)) ?_
  simp only [mul_one]
  exact le_totalDegree hd

theorem aevalNeZero_4 (z : ℕ) (η : Fin 10 → FractionRingMvPolynomialCarrier)
    (hind : AlgebraicIndependent ℚ (fun i : {i : Fin 10 // i.val < z} => η i.1))
    (b : MvPolynomial (Fin 10) ℤ) (hb : b.vars ⊆ univFilter_4 z) (hb0Impl : b ≠ 0) : aeval η b ≠ 0 := by
  obtain ⟨b', rfl⟩ := exists_rename_eq_of_vars_subset_range b
    (Subtype.val : {i : Fin 10 // i.val < z} → Fin 10) Subtype.val_injective (by
      intro i hi
      have := hb hi
      simp only [univFilter_4, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact ⟨⟨i, this⟩, rfl⟩)
  rw [aeval_rename, ← aeval_map_algebraMap ℚ]
  intro h0
  have h1 : MvPolynomial.map (algebraMap ℤ ℚ) b' = 0 := by
    apply hind
    rw [map_zero]
    exact h0
  have h2 : b' = 0 := by
    apply MvPolynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
    rw [h1, map_zero]
  exact hb0Impl (by rw [h2, map_zero])

theorem transcendentalIntermediateField_2 (z : ℕ) (η : Fin 10 → FractionRingMvPolynomialCarrier) (w : Fin 10) (hw : w.val + 1 = z)
    (hind : AlgebraicIndependent ℚ (fun i : {i : Fin 10 // i.val < z} => η i.1)) :
    Transcendental (intermediateFieldInProof_26 z η) (η w) := by
  have h := hind.transcendental_adjoin (s := {i | i.1.val + 1 < z}) (i := ⟨w, by omega⟩)
    (by simp [hw])
  have himgImpl : ((fun i : {i : Fin 10 // i.val < z} => η i.1) '' {i | i.1.val + 1 < z}) =
      η '' {i : Fin 10 | i.val + 1 < z} := by
    ext y
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i.1, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, by simp at hi; omega⟩, hi, rfl⟩
  rw [himgImpl] at h
  exact (IntermediateField.transcendental_adjoin_iff).mpr h

theorem intermediateFieldIdentity_74 (z : ℕ) (η : Fin 10 → FractionRingMvPolynomialCarrier) (w : Fin 10) (hw : w.val + 1 = z) :
    (IntermediateField.adjoin (intermediateFieldInProof_26 z η) {η w}).restrictScalars ℚ = intermediateFieldInProof_28 z η := by
  unfold intermediateFieldInProof_26
  refine (IntermediateField.adjoin_adjoin_left (F := ℚ) (S := η '' {i : Fin 10 | i.val + 1 < z}) {η w}).trans ?_
  unfold intermediateFieldInProof_28
  congr 1
  ext y
  simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff, relInProof_2]
  constructor
  · rintro (⟨i, hi, rfl⟩ | rfl)
    · exact ⟨i, by omega, rfl⟩
    · exact ⟨w, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    by_cases h : i.val + 1 < z
    · exact Or.inl ⟨i, h, rfl⟩
    · right
      have : i = w := Fin.ext (by omega)
      rw [this]

theorem finrankIdentity_61 (z : ℕ) (η : Fin 10 → FractionRingMvPolynomialCarrier) (w : Fin 10) (hw : w.val + 1 = z) :
    Module.finrank (IntermediateField.adjoin (intermediateFieldInProof_26 z η) {η w}) FractionRingMvPolynomialCarrier =
      Module.finrank (intermediateFieldInProof_28 z η) FractionRingMvPolynomialCarrier := by
  rw [← intermediateFieldIdentity_74 z η w hw]
  rfl

end ZetaCarrier

end MonMaxSynthPendingDepthTheory


open MvPolynomial IsogenyEstimates.G MonMaxSynthPendingDepthTheory in
theorem leTransOneLeTwoPow (h5 : MvPolynomialTotalDegreeCondition_29) : CharZeroMvPolynomialCondition_24 := by
  classical
  intro F _ _ FractionRingMvPolynomialCarrier _ _ z δ γ β ξ m η v hz hδ hγ hβ htriImpl hgen hRangeNotMem hValuationLeOne hv0Impl
  obtain ⟨b, ⟨i1Impl, hi1⟩, hb, A, -, hrel⟩ := h5 z δ γ β m 1 v hz hδ hγ hβ htriImpl (by simp) hRangeNotMem
    (le_trans MaxSynthPendingDepthMemZmultiplesTheory.mvPolynomialLeOne_6 (Nat.one_le_two_pow)) hValuationLeOne
  have hex : ∃ n, ∃ h : n < matrixZMod_7 δ + 1, b ⟨n, h⟩ ≠ 0 := ⟨i1Impl, i1Impl.2, hi1⟩
  obtain ⟨hFindSpec_2, hBiNeMulZero⟩ := Nat.find_spec hex
  have hlowImpl : ∀ n (h : n < matrixZMod_7 δ + 1), n < Nat.find hex → b ⟨n, h⟩ = 0 := fun n h hn => by
    by_contra hc
    exact Nat.find_min hex hn ⟨h, hc⟩
  let bN : ℕ → MvPolynomial (Fin 10) ℤ := fun n => if h : n < matrixZMod_7 δ + 1 then b ⟨n, h⟩ else 0
  let x := aeval η v
  let c : ℕ → FractionRingMvPolynomialCarrier := fun n => aeval η (bN n)
  refine ⟨fun i => bN (i.val + Nat.find hex), ?_, ?_, ?_⟩
  · simp only [bN, Fin.val_zero, zero_add, dif_pos hFindSpec_2]
    exact hBiNeMulZero
  · intro i
    by_cases h : i.val + Nat.find hex < matrixZMod_7 δ + 1
    · simp only [bN, dif_pos h]; exact hb _
    · simp only [bN, dif_neg h]
      refine ⟨by simp, by simp, fun mon => by simp⟩
  · have hS : ∑ n ∈ Finset.range (matrixZMod_7 δ + 1), c n * x ^ n = 0 := by
      have h1 := congrArg (aeval η) hrel
      rw [map_sum, map_sum] at h1
      simp only [map_mul, map_pow, one_pow, mul_one] at h1
      have hR : ∑ j ∈ univFilter_8 z, aeval η (A j) * aeval η (m j) = 0 :=
        Finset.sum_eq_zero (fun j hj => by
          rw [hgen.2.2.2.1 j (Finset.mem_filter.mp hj).2, mul_zero])
      rw [hR] at h1
      rw [← h1, ← Fin.sum_univ_eq_sum_range (fun n => c n * x ^ n)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [c, bN, x, dif_pos i.2, Fin.eta]
    have hLowIdentity_3 : ∑ n ∈ Finset.range (Nat.find hex), c n * x ^ n = 0 :=
      Finset.sum_eq_zero fun n hn => by
        have hn' := Finset.mem_range.mp hn
        simp only [c, bN, dif_pos (show n < matrixZMod_7 δ + 1 by omega), hlowImpl n (by omega) hn', map_zero,
          zero_mul]
    have hAddBound_17 : ∑ n ∈ Finset.range (Nat.find hex),
        c (matrixZMod_7 δ + 1 + n) * x ^ (matrixZMod_7 δ + 1 + n) = 0 :=
      Finset.sum_eq_zero fun n _ => by
        simp only [c, bN, dif_neg (show ¬ (matrixZMod_7 δ + 1 + n < matrixZMod_7 δ + 1) by omega), map_zero,
          zero_mul]
    have s1 := Finset.sum_range_add (fun n => c n * x ^ n) (Nat.find hex) (matrixZMod_7 δ + 1)
    have s2 := Finset.sum_range_add (fun n => c n * x ^ n) (matrixZMod_7 δ + 1) (Nat.find hex)
    rw [add_comm (Nat.find hex) (matrixZMod_7 δ + 1)] at s1
    have hT : ∑ n ∈ Finset.range (matrixZMod_7 δ + 1),
        c (Nat.find hex + n) * x ^ (Nat.find hex + n) = 0 := by
      linear_combination s2 - s1 - hLowIdentity_3 + hS + hAddBound_17
    have e3Impl : x ^ Nat.find hex *
        ∑ n ∈ Finset.range (matrixZMod_7 δ + 1), c (n + Nat.find hex) * x ^ n = 0 := by
      rw [Finset.mul_sum, ← hT]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [add_comm (Nat.find hex) n, pow_add]
      ring
    have e4 := (mul_eq_zero.mp e3Impl).resolve_left (pow_ne_zero _ hv0Impl)
    rw [← e4, ← Fin.sum_univ_eq_sum_range (fun n => c (n + Nat.find hex) * x ^ n)]

open MvPolynomial IsogenyEstimates.G MonMaxSynthPendingDepthTheory in
theorem leOfLtLtTwoPowSelf (h5 : CharZeroMvPolynomialCondition_24) : CharZeroMvPolynomialCondition_29 := by
  classical
  intro F _ _ FractionRingMvPolynomialCarrier _ _ z δ γ ξ m η v w hw hδ hγ htriImpl hgen hRangeNotMem hv0Impl nu π hpvImpl
  have hz : z ≤ 10 := by have := w.2; omega
  obtain ⟨b, hb0Impl, hb, hsum⟩ := h5 F FractionRingMvPolynomialCarrier z δ γ (l1InProof_2 v + 1) ξ m η v hz hδ hγ (by omega) htriImpl hgen
    hRangeNotMem (le_of_lt (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num) (by omega)))) hv0Impl
  set x := aeval η v with hx
  by_cases hneg : nu x ≤ 0
  · exact le_trans hneg (by exact_mod_cast (Nat.zero_le _))
  have hpos : 0 ≤ nu x := le_of_lt (not_le.mp hneg)
  have : CharZero (intermediateFieldInProof_26 z η) := charZeroIntermediateField_2 z η
  have htrImpl := transcendentalIntermediateField_2 z η w hw hgen.2.1
  have hfr := finrankIdentity_61 z η w hw
  have : FiniteDimensional (IntermediateField.adjoin (intermediateFieldInProof_26 z η) {η w}) FractionRingMvPolynomialCarrier := by
    have := hgen.2.2.2.2.1
    exact Module.finite_of_finrank_pos (by rw [hfr]; exact Module.finrank_pos)
  have hrep : ∀ i, Polynomial.aeval (η w) (aeval (polynomialIntermediateField z η w) (b i)) = aeval η (b i) :=
    fun i => polynomialEqAeval_13 z η w hw (b i) (hb i).1
  have hA : nu x ≤ nu (aeval η (b 0)) := by
    rw [Fin.sum_univ_succ] at hsum
    have h0 : aeval η (b 0) = -∑ i : Fin (matrixZMod_7 δ), aeval η (b i.succ) * x ^ (i.succ : ℕ) := by
      rw [eq_neg_iff_add_eq_zero, ← hsum]
      simp
    rw [h0, nu.map_neg]
    refine nu.map_le_sum fun i _ => ?_
    rw [nu.map_mul, nu.map_pow, ← hrep]
    refine le_trans ?_ (le_add_of_nonneg_left (aevalNonneg hpvImpl _))
    rw [Fin.val_succ, succ_nsmul]
    exact le_add_of_nonneg_left (nsmul_nonneg hpos _)
  have hNeInProof : aeval η (b 0) ≠ 0 := aevalNeZero_4 z η hgen.2.1 (b 0) (hb 0).1 hb0Impl
  have rEqZero : aeval (polynomialIntermediateField z η w) (b 0) ≠ 0 := by
    intro h; apply hNeInProof; rw [← hrep, h, map_zero]
  have hB := aevalNatDegree_2 htrImpl hpvImpl _ rEqZero
  rw [hrep] at hB
  refine le_trans hA (le_trans hB ?_)
  rw [WithTop.coe_le_coe, Nat.cast_le, hfr]
  have hd : (aeval (polynomialIntermediateField z η w) (b 0)).natDegree ≤ δ ^ 14 * γ :=
    le_trans (aevalLeTotalDegree_12 z η w _) (hb 0).2.1
  have hr : Module.finrank (intermediateFieldInProof_28 z η) FractionRingMvPolynomialCarrier ≤ δ ^ 10 := hgen.2.2.2.2.2.1
  calc (aeval (polynomialIntermediateField z η w) (b 0)).natDegree * Module.finrank (intermediateFieldInProof_28 z η) FractionRingMvPolynomialCarrier
      ≤ δ ^ 14 * γ * δ ^ 10 := Nat.mul_le_mul hd hr
    _ = δ ^ 24 * γ := by ring

end IsogenyEstimates.E

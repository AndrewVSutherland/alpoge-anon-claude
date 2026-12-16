import P.NumberFieldHouses.PlaneModels.PolynomialNatDegree
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Separable

noncomputable section
namespace Arithmetic.PlaneModel
open NumberField Polynomial IntermediateField Module D

section Helpers

variable {S : Type*} [CommRing S]

private lemma coeffIdentity_45 (G : MvPolynomial (Fin 2) S) (j k : ℕ) :
    ((polynomialInProof_6 G).coeff j).coeff k = G.coeff (Finsupp.single 0 k + Finsupp.single 1 j) := by
  refine MvPolynomial.induction_on' G (fun s c => ?_) (fun p q hp hq => ?_)
  · have hs : polynomialInProof_6 (MvPolynomial.monomial s c) = C (C c * X ^ s 0) * X ^ s 1 := by
      simp [polynomialInProof_6, MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two, C_mul, C_pow, mul_assoc]
    have key : s = Finsupp.single 0 k + Finsupp.single 1 j ↔ j = s 1 ∧ k = s 0 := by
      constructor
      · rintro rfl
        simp
      · rintro ⟨h1, h0⟩
        ext i
        fin_cases i <;> simp [h0, h1]
    rw [hs, coeff_C_mul_X_pow, MvPolynomial.coeff_monomial]
    by_cases h : j = s 1 ∧ k = s 0
    · rw [ite_eq_left h.1, coeff_C_mul_X_pow, ite_eq_left h.2, ite_eq_left (key.mpr h)]
    · rw [ite_eq_right (mt key.mp h)]
      by_cases h1 : j = s 1
      · rw [ite_eq_left h1, coeff_C_mul_X_pow, ite_eq_right (fun h0 => h ⟨h1, h0⟩)]
      · rw [ite_eq_right h1, coeff_zero]
  · rw [show polynomialInProof_6 (p + q) = polynomialInProof_6 p + polynomialInProof_6 q from MvPolynomial.eval₂_add _ _, coeff_add, coeff_add, hp, hq]
    simp

private lemma addLeTotalDegree_7 (G : MvPolynomial (Fin 2) S) {j k : ℕ}
    (h : ((polynomialInProof_6 G).coeff j).coeff k ≠ 0) : k + j ≤ G.totalDegree := by
  rw [coeffIdentity_45] at h
  have := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr h)
  simpa [Finsupp.sum_add_index', Finsupp.sum_single_index] using this

private lemma coeffLeTotalDegree (G : MvPolynomial (Fin 2) S) (j : ℕ) :
    ((polynomialInProof_6 G).coeff j).natDegree ≤ G.totalDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  by_contra h
  have := addLeTotalDegree_7 G h
  omega

private lemma natDegreeLeTotalDegree (G : MvPolynomial (Fin 2) S) :
    (polynomialInProof_6 G).natDegree ≤ G.totalDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  ext k
  by_contra h
  have := addLeTotalDegree_7 G h
  omega

private lemma mvPolynomialEqMapRingHom {T : Type*} [CommRing T] (f : S →+* T) (G : MvPolynomial (Fin 2) S) :
    polynomialInProof_6 (MvPolynomial.map f G) = (polynomialInProof_6 G).map (mapRingHom f) := by
  ext j k
  simp [coeffIdentity_45, Polynomial.coeff_map, MvPolynomial.coeff_map]

private def mvPolynomialInProof_329 : MvPolynomial (Fin 2) S ≃+* S[X][X] :=
  RingEquiv.ofRingHom
    (MvPolynomial.eval₂Hom ((C : S[X] →+* S[X][X]).comp (C : S →+* S[X])) ![C X, X])
    (eval₂RingHom (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1))
    (by
      refine ringHom_ext' (ringHom_ext' ?_ ?_) ?_
      · ext r
        simp
      · simp
      · simp)
    (by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
      · simp
      · fin_cases i <;> simp)

private lemma detLeCard_4 {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n S[X]) (d : ℕ)
    (h : ∀ i j, (A i j).natDegree ≤ d) : A.det.natDegree ≤ Fintype.card n * d := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ (fun σ _ => ?_)
  rw [Units.smul_def]
  refine (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  calc ∑ i, (A (σ i) i).natDegree ≤ ∑ _i : n, d := Finset.sum_le_sum (fun i _ => h _ _)
    _ = Fintype.card n * d := by simp

private lemma polynomialLeNatDegree_2 (f g : S[X][X]) (m n d : ℕ) (hf : ∀ k, (f.coeff k).natDegree ≤ d)
    (hg : ∀ k, (g.coeff k).natDegree ≤ d) : (resultant f g m n).natDegree ≤ (m + n) * d := by
  rw [resultant]
  refine (detLeCard_4 _ d (fun i j => ?_)).trans (by simp)
  induction j using Fin.addCases <;> simp only [sylvester, Matrix.of_apply, Fin.addCases_left,
    Fin.addCases_right] <;> split_ifs <;> simp [hf, hg]

end Helpers

variable {K : Type} [Field K] [NumberField K]

theorem evalNeAeval (G₀ : MvPolynomial (Fin 2) (𝓞 K)) (i : K →+* AlgebraicNumbers) (δ : ℕ) (hδ : G₀.totalDegree ≤ δ)
    (hirr : Irreducible (MvPolynomial.map (i.comp (algebraMap (𝓞 K) K)) G₀)) (hy : 0 < (polynomialInProof_6 G₀).natDegree) :
    ∃ e : ℕ, e ≤ 2 * δ ^ 2 + δ ∧ (polynomialInProof_6 G₀).leadingCoeff.eval (e : 𝓞 K) ≠ 0 ∧
      (((polynomialInProof_6 G₀).map (evalRingHom (e : 𝓞 K))).map (algebraMap (𝓞 K) K)).Separable := by
  classical
  set A := polynomialInProof_6 G₀ with hA
  set φ : 𝓞 K →+* AlgebraicNumbers := i.comp (algebraMap (𝓞 K) K) with hDerivativeIdentity_4
  have hφ : Function.Injective φ := i.injective.comp (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  have hLinearIndependentSmulIdentity : Function.Injective (mapRingHom φ) := map_injective φ hφ
  obtain ⟨B, hB⟩ : ∃ B : AlgebraicNumbers[X][X], B = A.map (mapRingHom φ) := ⟨_, rfl⟩
  have hAevalEqMulLeMulRight_2 : B.natDegree = A.natDegree := by rw [hB]; exact natDegree_map_eq_of_injective hLinearIndependentSmulIdentity A
  have hIrreducibleEqBy_2 : Irreducible B := by
    have := (MulEquiv.irreducible_iff (mvPolynomialInProof_329 (S := AlgebraicNumbers))).mpr hirr
    rwa [show mvPolynomialInProof_329 (MvPolynomial.map φ G₀) = B from hB ▸ mvPolynomialEqMapRingHom φ G₀] at this
  have hprim : B.IsPrimitive := hIrreducibleEqBy_2.isPrimitive (by omega)
  have hAlgebraMapIdentity_61 : (B.map (algebraMap AlgebraicNumbers[X] (FractionRing AlgebraicNumbers[X]))).Separable :=
    ((hprim.irreducible_iff_irreducible_map_fraction_map (K := FractionRing AlgebraicNumbers[X])).mp hIrreducibleEqBy_2).separable
  have hψ : Function.Injective (algebraMap AlgebraicNumbers[X] (FractionRing AlgebraicNumbers[X])) := IsFractionRing.injective _ _
  have hResultantIdentity : resultant B (derivative B) ≠ 0 := by
    intro h0
    have h1 : resultant (B.map (algebraMap AlgebraicNumbers[X] (FractionRing AlgebraicNumbers[X])))
        (derivative (B.map (algebraMap AlgebraicNumbers[X] (FractionRing AlgebraicNumbers[X])))) =
        algebraMap AlgebraicNumbers[X] (FractionRing AlgebraicNumbers[X]) (resultant B (derivative B)) := by
      rw [derivative_map, natDegree_map_eq_of_injective hψ, natDegree_map_eq_of_injective hψ,
        resultant_map_map]
    exact resultant_ne_zero _ _ hAlgebraMapIdentity_61 (by rw [h1, h0, map_zero])
  obtain ⟨P, Q, -, -, hPQ⟩ := exists_mul_add_mul_eq_C_resultant B (derivative B) le_rfl le_rfl
    (Or.inl (by omega))
  have hCoeffIdentity_55 : ∀ k, (A.coeff k).natDegree ≤ δ := fun k => (coeffLeTotalDegree G₀ k).trans hδ
  have hNatDegreeBound_2 : A.natDegree ≤ δ := (natDegreeLeTotalDegree G₀).trans hδ
  have hCoeffIdentity_35 : ∀ k, (B.coeff k).natDegree ≤ δ := fun k => by
    rw [hB, coeff_map, coe_mapRingHom]
    exact natDegree_map_le.trans (hCoeffIdentity_55 k)
  have hDerivativeIdentity_16 : ∀ k, ((derivative B).coeff k).natDegree ≤ δ := fun k => by
    rw [coeff_derivative]
    have : ((k : AlgebraicNumbers[X]) + 1).natDegree = 0 := by rw [← Nat.cast_succ, natDegree_natCast]
    exact natDegree_mul_le.trans (by rw [this, add_zero]; exact hCoeffIdentity_35 (k + 1))
  have hResultantEqBy : (resultant B (derivative B)).natDegree ≤ (A.natDegree + (A.natDegree - 1)) * δ := by
    refine (polynomialLeNatDegree_2 B (derivative B) _ _ δ hCoeffIdentity_35 hDerivativeIdentity_16).trans ?_
    have := natDegree_derivative_le B
    exact Nat.mul_le_mul_right _ (by omega)
  have hB0 : B ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hLeadingCoeffNeLeadingCoeffNeZero_2 : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hB0
  have hLeadingCoeffIdentity_7 : B.leadingCoeff.natDegree ≤ δ := hCoeffIdentity_35 _
  have hLeadingCoeffIdentity_5 : B.leadingCoeff = A.leadingCoeff.map φ := by
    rw [hB, leadingCoeff_map_of_injective hLinearIndependentSmulIdentity, coe_mapRingHom]
  have hLeadingCoeffNeMulNeZero : B.leadingCoeff * resultant B (derivative B) ≠ 0 := mul_ne_zero hLeadingCoeffNeLeadingCoeffNeZero_2 hResultantIdentity
  have hLeadingCoeffEqBy_2 : (B.leadingCoeff * resultant B (derivative B)).natDegree ≤ 2 * δ ^ 2 := by
    refine natDegree_mul_le.trans ?_
    have h2 : (A.natDegree + (A.natDegree - 1)) * δ + δ = 2 * A.natDegree * δ := by
      have : A.natDegree + (A.natDegree - 1) + 1 = 2 * A.natDegree := by omega
      rw [← this]
      ring
    have h3 : 2 * A.natDegree * δ ≤ 2 * δ ^ 2 := by
      rw [sq, mul_assoc]
      exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right δ hNatDegreeBound_2)
    linarith
  obtain ⟨e, he, logHeightLeFinrank⟩ : ∃ e ∈ Finset.range (2 * δ ^ 2 + δ + 1),
      (B.leadingCoeff * resultant B (derivative B)).eval (e : AlgebraicNumbers) ≠ 0 := by
    by_contra! h
    have hsub : (Finset.range (2 * δ ^ 2 + δ + 1)).image (Nat.cast : ℕ → AlgebraicNumbers) ⊆
        (B.leadingCoeff * resultant B (derivative B)).roots.toFinset := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, mem_roots hLeadingCoeffNeMulNeZero]
      exact h e he
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] at h1
    have h2 := (Multiset.toFinset_card_le _).trans (card_roots' (B.leadingCoeff * resultant B (derivative B)))
    linarith
  rw [eval_mul, mul_ne_zero_iff] at logHeightLeFinrank
  obtain ⟨hResultant_2, hResultant⟩ := logHeightLeFinrank
  refine ⟨e, Nat.lt_succ_iff.mp (Finset.mem_range.mp he), fun h0 => hResultant_2 ?_, ?_⟩
  · rw [hLeadingCoeffIdentity_5, eval_map, ← map_natCast φ e, eval₂_at_apply, h0, map_zero]
  ·
    rw [← separable_map i, Polynomial.map_map, Polynomial.map_map]
    have hcomp : (i.comp (algebraMap (𝓞 K) K)).comp (evalRingHom (e : 𝓞 K)) =
        (evalRingHom (e : AlgebraicNumbers)).comp (mapRingHom φ) := by
      refine RingHom.ext fun q => ?_
      simp only [RingHom.comp_apply, coe_evalRingHom, coe_mapRingHom]
      rw [eval_map, ← map_natCast φ e, eval₂_at_apply]
      rfl
    rw [hcomp, ← Polynomial.map_map, ← hB]
    have hmapImpl := congrArg (Polynomial.map (evalRingHom (e : AlgebraicNumbers))) hPQ
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, coe_evalRingHom] at hmapImpl
    rw [← derivative_map] at hmapImpl
    refine ⟨C ((resultant B (derivative B)).eval (e : AlgebraicNumbers))⁻¹ * P.map (evalRingHom (e : AlgebraicNumbers)),
      C ((resultant B (derivative B)).eval (e : AlgebraicNumbers))⁻¹ * Q.map (evalRingHom (e : AlgebraicNumbers)), ?_⟩
    have hc : C ((resultant B (derivative B)).eval (e : AlgebraicNumbers))⁻¹ * C ((resultant B (derivative B)).eval (e : AlgebraicNumbers)) =
        (1 : AlgebraicNumbers[X]) := by
      rw [← C_mul, inv_mul_cancel₀ hResultant, C_1]
    linear_combination C ((resultant B (derivative B)).eval (e : AlgebraicNumbers))⁻¹ * hmapImpl + hc

end Arithmetic.PlaneModel

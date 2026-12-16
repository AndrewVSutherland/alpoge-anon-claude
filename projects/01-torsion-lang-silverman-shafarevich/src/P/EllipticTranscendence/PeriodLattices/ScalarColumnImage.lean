import Mathlib
import P.EllipticTranscendence.PeriodLattices.CoeMcastModularForm
import P.EllipticTranscendence.UnlikelyIntersections.CoefficientNorm

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.HeightInequalities.LeadingCoeffProdToConjActSmulTheory

open UpperHalfPlane ModularForm JInvariantUnlikelyIntersections.J.QuotientFuncMkToCuspFormApplyTheory
open scoped MatrixGroups Pointwise

noncomputable section

def scalarColumnImage (N : ℕ) (γ : SL(2, ℤ)) : ZMod N × ZMod N :=
  (((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ZMod N), ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ZMod N))

theorem matrixIdentity_1150 (g : SL(2, ℤ)) :
    ((Matrix.SpecialLinearGroup.mapGL ℝ g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of fun i j => (((g : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ℝ) := by
  ext i j
  rfl

theorem matrixMemSubgroup_3 (n : ℕ) (δ : SL(2, ℤ))
    (h : ((n + 1 : ℕ) : ℤ) ∣ (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 0) :
    Matrix.SpecialLinearGroup.mapGL ℝ δ ∈ subgroupInProof_3 n := by
  obtain ⟨c, hc⟩ := h
  have hdetImpl : (δ : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := δ.2
  rw [Matrix.det_fin_two, hc] at hdetImpl
  let δ' : SL(2, ℤ) := ⟨!![(δ : Matrix (Fin 2) (Fin 2) ℤ) 0 0,
      ((n + 1 : ℕ) : ℤ) * (δ : Matrix (Fin 2) (Fin 2) ℤ) 0 1; c, (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 1],
    by rw [Matrix.det_fin_two_of]; linear_combination hdetImpl⟩
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv, ConjAct.toConjAct_smul]
  refine ⟨δ', ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, matrixIdentity_1150, matrixIdentity_1150, matrixEqAdd_17]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [δ', Matrix.mul_apply, Fin.sum_univ_two, hc] <;> ring

theorem unfoldQuotientGroupEq (n : ℕ) (γ γ' : SL(2, ℤ)) (h : scalarColumnImage (n + 1) γ = scalarColumnImage (n + 1) γ') :
    matrixSpecialLinearGroup n γ = matrixSpecialLinearGroup n γ' := by
  unfold matrixSpecialLinearGroup
  refine QuotientGroup.eq.mpr ?_
  rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, ← map_inv, ← map_mul]
  apply matrixMemSubgroup_3
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [scalarColumnImage, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  push_cast
  rw [← h1, ← h2]
  ring

theorem cardLePow_82 (n : ℕ) : Nat.card (SubgroupSubgroupOfCarrier n) ≤ (n + 1) ^ 2 := by
  have hinj : Function.Injective
      (fun q : SubgroupSubgroupOfCarrier n => scalarColumnImage (n + 1) (Classical.choose (rep n q))) := by
    intro q q' hq
    calc q = matrixSpecialLinearGroup n (Classical.choose (rep n q)) := Classical.choose_spec (rep n q)
      _ = matrixSpecialLinearGroup n (Classical.choose (rep n q')) := unfoldQuotientGroupEq n _ _ hq
      _ = q' := (Classical.choose_spec (rep n q')).symm
  have h := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_prod, Nat.card_zmod] at h
  rw [sq]
  exact h

theorem polynomialIdentity_196 (a b : ℂ) (hb : b ≠ 0) :
    (Polynomial.C a - Polynomial.C b * Polynomial.X).natDegree = 1 ∧
      (Polynomial.C a - Polynomial.C b * Polynomial.X).leadingCoeff = -b := by
  have e : Polynomial.C a - Polynomial.C b * Polynomial.X =
      Polynomial.C (-b) * Polynomial.X + Polynomial.C a := by
    rw [Polynomial.C_neg]; ring
  rw [e]
  exact ⟨Polynomial.natDegree_linear (neg_ne_zero.mpr hb),
    Polynomial.leadingCoeff_linear (neg_ne_zero.mpr hb)⟩

theorem matrixNeZero_75 (n : ℕ) (q : SubgroupSubgroupOfCarrier n) (τ : ℍ) : matrixInProof_17 modularFormInProof_9 n q τ ≠ 0 := by
  obtain ⟨γ, rfl⟩ := rep n q
  rw [matrixEqMul_58, modularFormEqDiscriminant]
  exact mul_ne_zero (valueNeZero_295 n γ τ) (discriminant_ne_zero _)

theorem coeffNeZero_36 (n : ℕ) (τ : ℍ) : (polynomialInProof_53 n τ).coeff (Nat.card (SubgroupSubgroupOfCarrier n)) ≠ 0 := by
  let _ := Fintype.ofFinite (SubgroupSubgroupOfCarrier n)
  have hd : ∀ q : SubgroupSubgroupOfCarrier n, (Polynomial.C (matrixInProof_17 E3 n q τ) - Polynomial.C (matrixInProof_17 modularFormInProof_9 n q τ) *
      Polynomial.X).natDegree = 1 ∧ (Polynomial.C (matrixInProof_17 E3 n q τ) - Polynomial.C (matrixInProof_17 modularFormInProof_9 n q τ) *
      Polynomial.X).leadingCoeff = -matrixInProof_17 modularFormInProof_9 n q τ := fun q => polynomialIdentity_196 _ _ (matrixNeZero_75 n q τ)
  have hNeInProof : ∀ q ∈ (Finset.univ : Finset (SubgroupSubgroupOfCarrier n)), (Polynomial.C (matrixInProof_17 E3 n q τ) -
      Polynomial.C (matrixInProof_17 modularFormInProof_9 n q τ) * Polynomial.X) ≠ 0 := by
    intro q _ h0
    have := (hd q).1
    rw [h0, Polynomial.natDegree_zero] at this
    exact zero_ne_one this
  have hdegImpl : (polynomialInProof_53 n τ).natDegree = Nat.card (SubgroupSubgroupOfCarrier n) := by
    rw [polynomialInProof_53, Polynomial.natDegree_prod _ _ hNeInProof, Nat.card_eq_fintype_card]
    simp [fun q => (hd q).1]
  rw [← hdegImpl, Polynomial.coeff_natDegree, polynomialInProof_53, Polynomial.leadingCoeff_prod,
    Finset.prod_ne_zero_iff]
  intro q _
  rw [(hd q).2]
  exact neg_ne_zero.mpr (matrixNeZero_75 n q τ)

theorem polynomialEqCoeff_12 (n : ℕ) (τ : ℍ) (i : ℕ) :
    ((polynomialInProof_2 n).coeff i).eval (JInvariantUnlikelyIntersections.discriminantInProof τ) =
      (polynomialInProof_53 n τ).coeff i * (discriminant τ ^ Nat.card (SubgroupSubgroupOfCarrier n))⁻¹ := by
  have e : (polynomialInProof_2 n).map (Polynomial.evalRingHom (JInvariantUnlikelyIntersections.discriminantInProof τ)) =
      polynomialInProof_53 n τ * Polynomial.C (discriminant τ ^ Nat.card (SubgroupSubgroupOfCarrier n))⁻¹ := by
    apply Polynomial.funext
    intro y
    rw [Polynomial.map_evalRingHom_eval, polynomialIdentity_84, Polynomial.eval_mul, Polynomial.eval_C,
      div_eq_mul_inv]
  have := congrArg (fun p => Polynomial.coeff p i) e
  simp only [Polynomial.coeff_map, Polynomial.coe_evalRingHom, Polynomial.coeff_mul_C] at this
  exact this

theorem discriminantEqX (x : ℂ) : ∃ τ : ℍ, JInvariantUnlikelyIntersections.discriminantInProof τ = x := JInvariantUnlikelyIntersections.J.symOfApply x

theorem cNePolynomial_4 (n : ℕ) : ∃ c : ℂ, c ≠ 0 ∧ (polynomialInProof_2 n).coeff (Nat.card (SubgroupSubgroupOfCarrier n)) = Polynomial.C c := by
  set p := (polynomialInProof_2 n).coeff (Nat.card (SubgroupSubgroupOfCarrier n))
  have oneLeExpExp : ∀ x : ℂ, p.eval x ≠ 0 := by
    intro x
    obtain ⟨τ, rfl⟩ := discriminantEqX x
    rw [polynomialEqCoeff_12]
    exact mul_ne_zero (coeffNeZero_36 n τ) (inv_ne_zero (pow_ne_zero _ (discriminant_ne_zero τ)))
  have h0 : p.natDegree = 0 := by
    by_contra h
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p (by
      rw [Polynomial.degree_eq_natDegree (fun h' => by rw [h'] at h; exact h rfl)]
      exact_mod_cast h)
    exact oneLeExpExp z (by rw [Polynomial.IsRoot.def] at hz; exact hz)
  refine ⟨p.coeff 0, ?_, Polynomial.eq_C_of_natDegree_eq_zero h0⟩
  intro hc
  apply oneLeExpExp 0
  rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, Polynomial.eval_C]

theorem polynomialLeCard_6 (n : ℕ) : (polynomialInProof_2 n).natDegree ≤ Nat.card (SubgroupSubgroupOfCarrier n) := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro i hi
  apply Polynomial.funext
  intro x
  obtain ⟨τ, rfl⟩ := discriminantEqX x
  rw [polynomialEqCoeff_12, Polynomial.eval_zero,
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (polynomialLeCard_5 n τ) (by exact_mod_cast hi)),
    zero_mul]

theorem polynomialLeCard_7 (n i : ℕ) : ((polynomialInProof_2 n).coeff i).natDegree ≤ Nat.card (SubgroupSubgroupOfCarrier n) := by
  rw [polynomialInProof_2, Polynomial.finsetSum_coeff]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
  refine (Polynomial.natDegree_mul_C_le _ _).trans ?_
  exact (Classical.choose_spec (polynomialEqDiscriminant _ (modularFormCard n k))).1

theorem polynomialIffAdd (n : ℕ) (x y : ℂ) :
    Polynomial.evalEval x y (polynomialInProof_2 n) = 0 ↔ JInvariantUnlikelyIntersections.DiscriminantCondition (n + 1) x y := by
  have hΔ : ∀ τ : ℍ, discriminant τ ^ Nat.card (SubgroupSubgroupOfCarrier n) ≠ 0 :=
    fun τ => pow_ne_zero _ (discriminant_ne_zero τ)
  constructor
  · intro h
    obtain ⟨τ, rfl⟩ := JInvariantUnlikelyIntersections.J.symOfApply x
    rw [polynomialIdentity_84, div_eq_zero_iff, or_iff_left (hΔ τ), polynomialIffDiscriminant] at h
    obtain ⟨γ, hγ⟩ := h
    refine ⟨γ⁻¹ • τ, matrixGeneralLinearGroup_2 n • (γ⁻¹ • τ), ?_, ?_, hγ.symm⟩
    · exact addIdentity_439 n _
    · exact ((JInvariantUnlikelyIntersections.J.ContinuousOnDslopeCuspFunctionZeroTheory.discriminantIdentity_3 γ⁻¹ τ).1).symm
  · rintro ⟨σ, σ', hσ', rfl, rfl⟩
    rw [polynomialIdentity_84, div_eq_zero_iff, or_iff_left (hΔ σ), polynomialIffDiscriminant]
    refine ⟨1, ?_⟩
    have h1 : matrixGeneralLinearGroup_2 n • ((1 : SL(2, ℤ))⁻¹ • σ) = σ' := by
      apply UpperHalfPlane.ext
      rw [inv_one, one_smul, addIdentity_439, hσ']
    rw [h1]

theorem polynomialNatDegree_2 : UnlikelyIntersections.HeightInequalities.PolynomialMonicCondition := by
  intro N hN
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨c, hc0, hc⟩ := cNePolynomial_4 n
  have hdegImpl : (polynomialInProof_2 n).natDegree = Nat.card (SubgroupSubgroupOfCarrier n) := by
    refine le_antisymm (polynomialLeCard_6 n) (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [hc]
    exact Polynomial.C_ne_zero.mpr hc0
  refine ⟨Nat.card (SubgroupSubgroupOfCarrier n), polynomialInProof_2 n * Polynomial.C (Polynomial.C c⁻¹), ?_, ?_, ?_, ?_, ?_⟩
  · calc Nat.card (SubgroupSubgroupOfCarrier n) ≤ (n + 1) ^ 2 := cardLePow_82 n
      _ ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos n) (by norm_num)
  · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff, hdegImpl, hc, ← Polynomial.C_mul, mul_inv_cancel₀ hc0, Polynomial.C_1]
  · exact (Polynomial.natDegree_mul_C_le _ _).trans (polynomialLeCard_6 n)
  · intro i
    rw [Polynomial.coeff_mul_C]
    exact (Polynomial.natDegree_mul_C_le _ _).trans (polynomialLeCard_7 n i)
  · intro x y
    rw [Polynomial.evalEval_mul, Polynomial.evalEval_C, Polynomial.eval_C,
      mul_eq_zero, or_iff_left (inv_ne_zero hc0)]
    exact polynomialIffAdd n x y

end

end UnlikelyIntersections.HeightInequalities.LeadingCoeffProdToConjActSmulTheory

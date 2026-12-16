module
public import P.DiophantineApplications.BinaryPolynomialValues.Quantitative

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.BinaryValues
open MvPolynomial
open scoped Polynomial

namespace RootMultiplicityCompCMulXAddCRootTheory

def shiftIndexProd (n : ℕ) : Fin 2 → ℕ := ![n, 1]

theorem finsuppIdentity_109 (n : ℕ) (m : Fin 2 →₀ ℕ) :
    wt (n : ℚ) m = ((Finsupp.weight (shiftIndexProd n) m : ℕ) : ℚ) := by
  simp [wt, Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two, shiftIndexProd]

def binaryPolynomial_27 (n : ℕ) (a s : ℚ) : Fin 2 → BinaryPolynomial := ![C s * X 0 + C a * X 1 ^ n, X 1]

def depMvPolynomial_3 (n : ℕ) (a s : ℚ) : BinaryPolynomial →ₐ[ℚ] BinaryPolynomial := aeval (binaryPolynomial_27 n a s)

def binaryPolynomial_46 (n : ℕ) (a s : ℚ) : BinaryPolynomial →ₐ[ℚ] BinaryPolynomial :=
  aeval ![C s⁻¹ * X 0 - C (s⁻¹ * a) * X 1 ^ n, X 1]

def mvPolynomialInProof_275 (n : ℕ) (a s : ℚ) (hs : s ≠ 0) : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial :=
  AlgEquiv.ofAlgHom (depMvPolynomial_3 n a s) (binaryPolynomial_46 n a s)
    (by
      have h : C s * C s⁻¹ = (1 : BinaryPolynomial) := by rw [← C_mul, mul_inv_cancel₀ hs, C_1]
      refine MvPolynomial.algHom_ext fun i => ?_
      fin_cases i
      · simp only [depMvPolynomial_3, binaryPolynomial_46, binaryPolynomial_27, AlgHom.comp_apply, aeval_X, map_sub, map_mul,
          Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, AlgHom.coe_id, id_eq, aeval_C,
          algebraMap_eq, map_pow]
        linear_combination X 0 * h
      · simp [depMvPolynomial_3, binaryPolynomial_46, binaryPolynomial_27])
    (by
      have h : C s * C s⁻¹ = (1 : BinaryPolynomial) := by rw [← C_mul, mul_inv_cancel₀ hs, C_1]
      refine MvPolynomial.algHom_ext fun i => ?_
      fin_cases i
      · simp only [depMvPolynomial_3, binaryPolynomial_46, binaryPolynomial_27, AlgHom.comp_apply, aeval_X, map_add, map_mul,
          Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, AlgHom.coe_id, id_eq, aeval_C,
          algebraMap_eq, map_pow]
        linear_combination (X 0 - C a * X 1 ^ n) * h
      · simp [depMvPolynomial_3, binaryPolynomial_46, binaryPolynomial_27])

theorem isWeightedHomogeneousBinary (n : ℕ) (a s : ℚ) (i : Fin 2) :
    IsWeightedHomogeneous (shiftIndexProd n) (binaryPolynomial_27 n a s i) (shiftIndexProd n i) := by
  fin_cases i
  · have h1 := ((isWeightedHomogeneous_X ℚ (shiftIndexProd n) 1).pow n).C_mul a
    have h0 := (isWeightedHomogeneous_X ℚ (shiftIndexProd n) 0).C_mul s
    simp only [shiftIndexProd, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      mul_one] at h0 h1
    exact h0.add h1
  · exact isWeightedHomogeneous_X ℚ (shiftIndexProd n) 1

theorem isWeightedHomogeneousAeval_2 {w : Fin 2 → ℕ} (φ : Fin 2 → BinaryPolynomial)
    (hφ : ∀ i, IsWeightedHomogeneous w (φ i) (w i)) (m : Fin 2 →₀ ℕ) (c : ℚ) :
    IsWeightedHomogeneous w (aeval φ (monomial m c)) (Finsupp.weight w m) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two,
    algebraMap_eq]
  have hw : Finsupp.weight w m = 0 + (m 0 • w 0 + m 1 • w 1) := by
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]
  rw [hw]
  exact (isWeightedHomogeneous_C w c).mul (((hφ 0).pow _).mul ((hφ 1).pow _))

theorem weightedHomogeneousComponentEq_6 {w : Fin 2 → ℕ} (φ : Fin 2 → BinaryPolynomial)
    (hφ : ∀ i, IsWeightedHomogeneous w (φ i) (w i)) (d : ℕ) (g : BinaryPolynomial) :
    weightedHomogeneousComponent w d (aeval φ g) =
      aeval φ (weightedHomogeneousComponent w d g) := by
  classical
  induction g using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [weightedHomogeneousComponent_of_mem (n := Finsupp.weight w m)
        ((mem_weightedHomogeneousSubmodule _ _ _ _).2
          (isWeightedHomogeneousAeval_2 φ hφ m c)),
      weightedHomogeneousComponent_of_mem (n := Finsupp.weight w m)
        ((mem_weightedHomogeneousSubmodule _ _ _ _).2
          (isWeightedHomogeneous_monomial w m c rfl))]
    split_ifs <;> simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]

theorem cardGtEqAeval (g : BinaryPolynomial) (n d : ℕ) :
    cardGt_3 g n d = aeval ![(Polynomial.X : ℚ[X]), 1]
      (weightedHomogeneousComponent (shiftIndexProd n) d g) := by
  classical
  rw [weightedHomogeneousComponent_apply, map_sum, cardGt_3]
  refine Finset.sum_congr ?_ fun m _ => ?_
  · ext m
    simp only [Finset.mem_filter, finsuppIdentity_109, Nat.cast_inj]
  · rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
    simp [Polynomial.C_mul_X_pow_eq_monomial]

theorem dIdentity_25 {g : BinaryPolynomial} {n : ℕ} {μ : ℚ} (h : PosTopCardEventuallyCurryIffData g n μ) : ∃ d : ℕ, μ = d := by
  obtain ⟨m, -, hm⟩ := h.2
  exact ⟨_, hm.symm.trans (finsuppIdentity_109 n m)⟩

theorem finsuppEqD {w : Fin 2 → ℕ} {g : BinaryPolynomial} {d : ℕ}
    (h : weightedHomogeneousComponent w d g ≠ 0) :
    ∃ m ∈ g.support, Finsupp.weight w m = d := by
  classical
  obtain ⟨m, hm⟩ := ne_zero_iff.1 h
  rw [coeff_weightedHomogeneousComponent] at hm
  split_ifs at hm with hw
  · exact ⟨m, mem_support_iff.2 hm, hw⟩
  · exact absurd rfl hm

theorem weightedHomogeneousComponentNeZero {w : Fin 2 → ℕ} {g : BinaryPolynomial} {m : Fin 2 →₀ ℕ} (hm : m ∈ g.support) :
    weightedHomogeneousComponent w (Finsupp.weight w m) g ≠ 0 := by
  classical
  intro h
  have := congrArg (fun p : BinaryPolynomial => p.coeff m) h
  simp only [coeff_weightedHomogeneousComponent, ite_true] at this
  exact mem_support_iff.1 hm (by simpa using this)

theorem finsuppIdentity_121 {n : ℕ} {a s : ℚ} {g : BinaryPolynomial} {m : Fin 2 →₀ ℕ}
    (hm : m ∈ (depMvPolynomial_3 n a s g).support) :
    ∃ m' ∈ g.support, Finsupp.weight (shiftIndexProd n) m' = Finsupp.weight (shiftIndexProd n) m := by
  classical
  apply finsuppEqD
  intro h0
  have hc := congrArg (fun p : BinaryPolynomial => p.coeff m)
    (weightedHomogeneousComponentEq_6 (binaryPolynomial_27 n a s) (isWeightedHomogeneousBinary n a s)
      (Finsupp.weight (shiftIndexProd n) m) g)
  rw [coeff_weightedHomogeneousComponent, h0, map_zero] at hc
  exact mem_support_iff.1 hm (by simpa [depMvPolynomial_3] using hc)

theorem hmFinsuppIdentity {g : BinaryPolynomial} {n : ℕ} {μ a s : ℚ} (hs : s ≠ 0) (h : PosTopCardEventuallyCurryIffData g n μ) :
    PosTopCardEventuallyCurryIffData (depMvPolynomial_3 n a s g) n μ := by
  classical
  refine ⟨fun m hm => ?_, ?_⟩
  · obtain ⟨m', hm', hw⟩ := finsuppIdentity_121 hm
    rw [finsuppIdentity_109, ← hw, ← finsuppIdentity_109]
    exact h.1 m' hm'
  · obtain ⟨m₀, hm₀, hμ⟩ := h.2
    set d := Finsupp.weight (shiftIndexProd n) m₀
    have hNeInProof : depMvPolynomial_3 n a s (weightedHomogeneousComponent (shiftIndexProd n) d g) ≠ 0 := by
      intro h0
      apply weightedHomogeneousComponentNeZero (w := shiftIndexProd n) hm₀
      exact (mvPolynomialInProof_275 n a s hs).injective (h0.trans (map_zero _).symm)
    rw [depMvPolynomial_3, ← weightedHomogeneousComponentEq_6 _ (isWeightedHomogeneousBinary n a s)] at hNeInProof
    obtain ⟨m, hm⟩ := ne_zero_iff.1 hNeInProof
    rw [coeff_weightedHomogeneousComponent] at hm
    split_ifs at hm with hw
    · refine ⟨m, mem_support_iff.2 hm, ?_⟩
      rw [finsuppIdentity_109, hw, ← hμ, finsuppIdentity_109]
    · exact absurd rfl hm

theorem cardGtIdentity_2 (g : BinaryPolynomial) (n d : ℕ) (a s : ℚ) :
    cardGt_3 (depMvPolynomial_3 n a s g) n d =
      (cardGt_3 g n d).comp (Polynomial.C s * Polynomial.X + Polynomial.C a) := by
  rw [cardGtEqAeval, cardGtEqAeval, depMvPolynomial_3,
    weightedHomogeneousComponentEq_6 _ (isWeightedHomogeneousBinary n a s), Polynomial.comp_eq_aeval,
    ← AlgHom.comp_apply, comp_aeval, ← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext i
  fin_cases i <;> simp [binaryPolynomial_27]

theorem polynomialEqRootMultiplicity (p : ℚ[X]) (a s : ℚ) (hs : s ≠ 0) :
    (p.comp (Polynomial.C s * Polynomial.X + Polynomial.C a)).natTrailingDegree =
      p.rootMultiplicity a := by
  rw [← Polynomial.rootMultiplicity_eq_natTrailingDegree',
    Polynomial.rootMultiplicity_comp_C_mul_X_add_C _ _ _ _ (isUnit_iff_ne_zero.2 hs)]
  simp

theorem finInfEqCardGt (g : BinaryPolynomial) (lam μ a : ℚ) :
    finInf g lam μ a = (cardGt_3 g lam μ).rootMultiplicity a := by
  rw [finInf, Polynomial.eq_rootMultiplicity_map (algebraMap ℚ ℝ).injective a]
  simp

theorem polynomialIdentity_50 (n : ℕ) (a s : ℚ) (g : BinaryPolynomial) :
    finSuccEquiv ℚ 1 (depMvPolynomial_3 n a s g) = (finSuccEquiv ℚ 1 g).comp
      (Polynomial.C (C s) * Polynomial.X + Polynomial.C (C a * X 0 ^ n)) := by
  have hX1 : finSuccEquiv ℚ 1 (X 1) = Polynomial.C (X 0) := by
    rw [show (1 : Fin 2) = Fin.succ 0 from rfl, finSuccEquiv_X_succ]
  have hC : ∀ r : ℚ, finSuccEquiv ℚ 1 (C r) = Polynomial.C (C r) := fun r => by
    rw [← algebraMap_eq, AlgEquiv.commutes, Polynomial.algebraMap_apply, algebraMap_eq]
  induction g using MvPolynomial.induction_on with
  | C r => rw [depMvPolynomial_3, aeval_C, algebraMap_eq, hC, Polynomial.C_comp]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, Polynomial.add_comp]
  | mul_X p i hp =>
    rw [map_mul (depMvPolynomial_3 n a s), map_mul (finSuccEquiv ℚ 1), map_mul (finSuccEquiv ℚ 1) p, hp,
      Polynomial.mul_comp]
    refine congrArg (HMul.hMul _) ?_
    fin_cases i
    · simp [depMvPolynomial_3, binaryPolynomial_27, hX1, hC, finSuccEquiv_X_zero]
    · simp [depMvPolynomial_3, binaryPolynomial_27, hX1]

theorem degreeOfIdentity_3 (n : ℕ) (a s : ℚ) (hs : s ≠ 0) (g : BinaryPolynomial) :
    (depMvPolynomial_3 n a s g).degreeOf 0 = g.degreeOf 0 := by
  rw [← natDegree_finSuccEquiv, ← natDegree_finSuccEquiv, polynomialIdentity_50,
    Polynomial.natDegree_comp, Polynomial.natDegree_linear (by simpa using hs), mul_one]

theorem totalDegreeIdentity_11 {g : BinaryPolynomial} {μ : ℚ} (h : PosTopCardEventuallyCurryIffData g 1 μ) : (g.totalDegree : ℚ) = μ := by
  have hsum : ∀ m : Fin 2 →₀ ℕ, ((m.sum fun _ e => e : ℕ) : ℚ) = wt 1 m := by
    intro m
    simp [wt, Finsupp.sum_fintype, Fin.sum_univ_two]
  obtain ⟨m₀, hm₀, hμ⟩ := h.2
  apply le_antisymm
  · obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup g.support (support_nonempty.2
      (ne_zero_iff.2 ⟨m₀, mem_support_iff.1 hm₀⟩)) (fun m => m.sum fun _ e => e)
    rw [totalDegree, hmax, hsum]
    exact h.1 m hm
  · rw [← hμ, ← hsum]
    exact_mod_cast le_totalDegree hm₀

end RootMultiplicityCompCMulXAddCRootTheory

open RootMultiplicityCompCMulXAddCRootTheory in
theorem dIdentityMvPolynomial : BinaryPolynomialCardGtCondition := by
  intro f n μ a s hf hn hs
  obtain ⟨d, rfl⟩ := dIdentity_25 hf
  refine ⟨mvPolynomialInProof_275 n a s hs, fun z => ?_, hmFinsuppIdentity hs hf, ?_, degreeOfIdentity_3 n a s hs f,
    fun h1 => ?_⟩
  · simp [finsuppEqAdd, ev, mvPolynomialInProof_275, depMvPolynomial_3, binaryPolynomial_27]
  · change (cardGt_3 (depMvPolynomial_3 n a s f) n d).natTrailingDegree = _
    rw [cardGtIdentity_2, polynomialEqRootMultiplicity _ _ _ hs, finInfEqCardGt]
  · subst h1
    have h1 := hmFinsuppIdentity (a := a) hs hf
    rw [Nat.cast_one] at hf h1
    change (depMvPolynomial_3 1 a s f).totalDegree = _
    exact_mod_cast (totalDegreeIdentity_11 h1).trans (totalDegreeIdentity_11 hf).symm

end Arithmetic.Deduction.BinaryValues

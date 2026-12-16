module
public import P.DiophantineApplications.BinaryPolynomialValues.Quantitative

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.BinaryValues
open MvPolynomial Finsupp

namespace RootMultiplicityZeroDerivativeCMulTheory

theorem mvPolynomialIdentity_4 {m n : Fin 2 →₀ ℕ} (h0 : m 0 = n 0) (h1 : m 1 = n 1) : m = n := by
  ext i; fin_cases i
  · exact h0
  · exact h1

theorem mulEqAdd_72 (m : Fin 2 →₀ ℕ) : 3 * wt (2 / 3) m = ((2 * m 0 + 3 * m 1 : ℕ) : ℚ) := by
  simp only [wt]; push_cast; ring

theorem addIff_35 (m : Fin 2 →₀ ℕ) : wt (2 / 3) m ≤ 4 ↔ 2 * m 0 + 3 * m 1 ≤ 12 := by
  have h := mulEqAdd_72 m
  constructor
  · intro hw; have : ((2 * m 0 + 3 * m 1 : ℕ) : ℚ) ≤ 12 := by linarith
    exact_mod_cast this
  · intro hw; have : ((2 * m 0 + 3 * m 1 : ℕ) : ℚ) ≤ 12 := by exact_mod_cast hw
    linarith

theorem withTopIff (m : Fin 2 →₀ ℕ) : wt (2 / 3) m = 4 ↔ 2 * m 0 + 3 * m 1 = 12 := by
  have h := mulEqAdd_72 m
  constructor
  · intro hw; have : ((2 * m 0 + 3 * m 1 : ℕ) : ℚ) = 12 := by linarith
    exact_mod_cast this
  · intro hw; have : ((2 * m 0 + 3 * m 1 : ℕ) : ℚ) = 12 := by exact_mod_cast hw
    linarith

abbrev singleInProof_38 : Fin 2 →₀ ℕ := single 0 6

abbrev singleInProof_47 : Fin 2 →₀ ℕ := single 0 3 + single 1 2

abbrev singleInProof_44 : Fin 2 →₀ ℕ := single 1 4

theorem mEqSingle {m : Fin 2 →₀ ℕ} (h : 2 * m 0 + 3 * m 1 = 12) :
    m = singleInProof_38 ∨ m = singleInProof_47 ∨ m = singleInProof_44 := by
  rcases (by omega : (m 0 = 6 ∧ m 1 = 0) ∨ (m 0 = 3 ∧ m 1 = 2) ∨ (m 0 = 0 ∧ m 1 = 4))
    with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact Or.inl (mvPolynomialIdentity_4 (by simp [h0]) (by simp [h1]))
  · exact Or.inr (Or.inl (mvPolynomialIdentity_4 (by simp [h0]) (by simp [h1])))
  · exact Or.inr (Or.inr (mvPolynomialIdentity_4 (by simp [h0]) (by simp [h1])))

theorem cardGtEqPolynomial (f : BinaryPolynomial) : cardGt_3 f (2 / 3) 4 = Polynomial.C (f.coeff singleInProof_38) * Polynomial.X ^ 6 +
    Polynomial.C (f.coeff singleInProof_47) * Polynomial.X ^ 3 + Polynomial.C (f.coeff singleInProof_44) := by
  classical
  have hW : ∀ m ∈ ({singleInProof_38, singleInProof_47, singleInProof_44} : Finset (Fin 2 →₀ ℕ)),
      wt (2 / 3) m = 4 := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rw [withTopIff]
    rcases hm with rfl | rfl | rfl <;> simp
  unfold cardGt_3
  rw [Finset.sum_subset (s₂ := ({singleInProof_38, singleInProof_47, singleInProof_44} : Finset (Fin 2 →₀ ℕ)))]
  · rw [Finset.sum_insert
      (by simp [Finset.mem_insert, Finset.mem_singleton, Finsupp.ext_iff, Fin.forall_fin_two]),
      Finset.sum_insert (by simp [Finset.mem_singleton, Finsupp.ext_iff, Fin.forall_fin_two]),
      Finset.sum_singleton]
    simp [Polynomial.C_mul_X_pow_eq_monomial, add_assoc]
  · intro m hm
    rw [Finset.mem_filter, withTopIff] at hm
    rcases mEqSingle hm.2 with rfl | rfl | rfl <;> simp
  · intro m hm hm'
    have : m ∉ f.support := fun hs => hm' (Finset.mem_filter.2 ⟨hs, hW m hm⟩)
    rw [MvPolynomial.mem_support_iff, not_not] at this
    simp [this]

theorem powDistinct_32 (dvdRflAlg c3Impl c0 : ℚ) (a : ℝ) (ha : 0 < a)
    (hm : ((Polynomial.C dvdRflAlg * Polynomial.X ^ 6 + Polynomial.C c3Impl * Polynomial.X ^ 3 +
      Polynomial.C c0).map (algebraMap ℚ ℝ)).rootMultiplicity a = 2) :
    c3Impl ≠ 0 ∧ ((-2 * c0 / c3Impl : ℚ) : ℝ) = a ^ 3 := by
  set p := (Polynomial.C dvdRflAlg * Polynomial.X ^ 6 + Polynomial.C c3Impl * Polynomial.X ^ 3 +
      Polynomial.C c0).map (algebraMap ℚ ℝ) with hp
  have hp0 : p ≠ 0 := by
    intro h; rw [h, Polynomial.rootMultiplicity_zero] at hm; exact absurd hm (by norm_num)
  have h2 := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hp0).1 (by rw [hm]; norm_num)
  obtain ⟨he, hd⟩ := h2
  simp only [hp, Polynomial.IsRoot, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.derivative_add,
    Polynomial.derivative_C_mul_X_pow, Polynomial.derivative_C,
    add_zero, eq_ratCast] at he hd
  push_cast at he hd
  have ha2Impl : a ^ 2 ≠ 0 := by positivity
  have hk : 3 * a ^ 2 * (2 * (dvdRflAlg : ℝ) * a ^ 3 + c3Impl) = 0 := by linear_combination hd
  have hk' : 2 * (dvdRflAlg : ℝ) * a ^ 3 + c3Impl = 0 := by
    rcases mul_eq_zero.1 hk with h | h
    · exact absurd h (by positivity)
    · exact h
  have hc3 : c3Impl ≠ 0 := by
    intro h3
    have h3Impl : (c3Impl : ℝ) = 0 := by exact_mod_cast h3
    have h6Impl : (dvdRflAlg : ℝ) = 0 := by
      have : (dvdRflAlg : ℝ) * (2 * a ^ 3) = 0 := by linear_combination hk' - h3Impl
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h (by positivity)
    have h0 : (c0 : ℝ) = 0 := by linear_combination he - a ^ 6 * h6Impl - a ^ 3 * h3Impl
    apply hp0
    have hSingle_4 : dvdRflAlg = 0 := by exact_mod_cast h6Impl
    have h0q : c0 = 0 := by exact_mod_cast h0
    rw [hp, hSingle_4, h3, h0q]; simp
  refine ⟨hc3, ?_⟩
  have hSingle : (c3Impl : ℝ) ≠ 0 := by exact_mod_cast hc3
  have key : -2 * (c0 : ℝ) = c3Impl * a ^ 3 := by linear_combination (-2) * he + a ^ 3 * hk'
  push_cast
  rw [key]; field_simp

theorem binaryPolynomialEqMonomial (r : ℚ) : (X 1 * (X 0 ^ 3 - C r * X 1 ^ 2) : BinaryPolynomial) =
    monomial (single 0 3 + single 1 1) 1 - monomial (single 1 3) r := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial,
    show (X 1 : BinaryPolynomial) = monomial (single 1 1) 1 from rfl, mul_sub,
    monomial_mul_monomial, monomial_mul_monomial,
    add_comm (single 1 1), ← single_add]
  norm_num

end RootMultiplicityZeroDerivativeCMulTheory

open RootMultiplicityZeroDerivativeCMulTheory in
theorem finInfCoeff : BinaryPolynomialFinInfCondition_2 := by
  intro f a htop ha hm
  rw [finInf, cardGtEqPolynomial] at hm
  obtain ⟨hc3, hr⟩ := powDistinct_32 _ _ _ a ha hm
  have hc : 2 * f.coeff singleInProof_47 ≠ 0 := mul_ne_zero two_ne_zero hc3
  have hw : ∀ n ∈ f.support, 2 * n 0 + 3 * n 1 ≤ 12 := fun n hn => (addIff_35 n).1 (htop.1 n hn)
  refine ⟨2 * f.coeff singleInProof_47, -2 * f.coeff singleInProof_44 / f.coeff singleInProof_47,
    C (1 / (2 * f.coeff singleInProof_47)) * pderiv 1 f -
      X 1 * (X 0 ^ 3 - C (-2 * f.coeff singleInProof_44 / f.coeff singleInProof_47) * X 1 ^ 2),
    hc, ?_, ?_, ?_⟩
  · have : (0 : ℝ) < ((-2 * f.coeff singleInProof_44 / f.coeff singleInProof_47 : ℚ) : ℝ) := hr ▸ pow_pos ha 3
    exact_mod_cast this
  · intro m hm'
    by_contra hlt
    apply (MvPolynomial.mem_support_iff.1 hm')
    rw [coeff_sub, coeff_C_mul, coeff_pderiv, binaryPolynomialEqMonomial, coeff_sub, coeff_monomial, coeff_monomial]
    have hNeInProof : (single 1 3 : Fin 2 →₀ ℕ) ≠ single 0 3 + single 1 1 := fun h => by
      simpa using congrArg (fun n => n 0) h
    by_cases h9Impl : 2 * m 0 + 3 * m 1 = 9
    · rcases (by omega : (m 0 = 3 ∧ m 1 = 1) ∨ (m 0 = 0 ∧ m 1 = 3)) with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · have hm1 : m = single 0 3 + single 1 1 := mvPolynomialIdentity_4 (by simp [h0]) (by simp [h1])
        have he : single 0 3 + single 1 1 + single 1 1 = singleInProof_47 := mvPolynomialIdentity_4 (by simp) (by simp)
        rw [hm1, he, ite_eq_left rfl, ite_eq_right hNeInProof]
        simp only [Finsupp.add_apply, single_eq_same, single_apply]
        field_simp
        norm_num
      · have hm1 : m = single 1 3 := mvPolynomialIdentity_4 (by simp [h0]) (by simp [h1])
        have he : single 1 3 + single 1 1 = singleInProof_44 := mvPolynomialIdentity_4 (by simp) (by simp)
        rw [hm1, he, ite_eq_left rfl, ite_eq_right (Ne.symm hNeInProof)]
        simp only [single_eq_same]
        field_simp
        norm_num
        ring
    · have hz : f.coeff (m + single 1 1) = 0 := by
        by_contra h
        have := hw _ (MvPolynomial.mem_support_iff.2 h)
        simp at this
        omega
      have hn1 : single 0 3 + single 1 1 ≠ m := fun h => h9Impl (by subst h; simp)
      have hn2 : single 1 3 ≠ m := fun h => h9Impl (by subst h; simp)
      rw [hz, ite_eq_right hn1, ite_eq_right hn2]
      simp
  · have hsub : ∀ x y : BinaryPolynomial, x + (y - x) = y := fun x y => by ring
    rw [hsub, ← mul_assoc, ← C_mul, mul_one_div_cancel hc, C_1,    one_mul]

end Arithmetic.Deduction.BinaryValues

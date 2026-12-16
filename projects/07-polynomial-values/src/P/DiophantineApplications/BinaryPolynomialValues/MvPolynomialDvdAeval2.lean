module
public import P.DiophantineApplications.BinaryPolynomialValues.Quantitative

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.BinaryValues
open MvPolynomial

namespace NatTrailingDegreeEqZeroOfAlgHomTheory

theorem monomialEqPolynomial_7 (m : Fin 2 →₀ ℕ) (a : ℚ) :
    (monomial m a : BinaryPolynomial) = X 1 ^ m 1 * Polynomial.aeval (X 0) (Polynomial.monomial (m 0) a) := by
  have hm : m = Finsupp.single 1 (m 1) + Finsupp.single 0 (m 0) :=
    Finsupp.ext (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)
  rw [Polynomial.aeval_monomial, algebraMap_eq, X_pow_eq_monomial, X_pow_eq_monomial,
    C_mul_monomial, monomial_mul_monomial, mul_one, one_mul, ← hm]

theorem cardGtEqCoeff_2 (f : BinaryPolynomial) (lam μ : ℚ) (m : Fin 2 →₀ ℕ) (hm : wt lam m = μ) :
    (cardGt_3 f lam μ).coeff (m 0) = f.coeff m := by
  unfold cardGt_3
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single m]
  · simp
  · intro b hb hbmImpl
    split_ifs with h
    · exfalso
      apply hbmImpl
      have hw := (Finset.mem_filter.mp hb).2
      unfold wt at hw hm
      rw [h] at hw
      have h1 : (b 1 : ℚ) = m 1 := by linarith
      exact Finsupp.ext (Fin.forall_fin_two.mpr ⟨h, by exact_mod_cast h1⟩)
    · rfl
  · intro hm'
    split_ifs with h
    · by_contra hc
      exact hm' (Finset.mem_filter.mpr ⟨mem_support_iff.mpr hc, hm⟩)
    · rfl

theorem cNePolynomial (f : BinaryPolynomial) (lam : ℚ) (htop : PosTopCardEventuallyCurryIffData f lam 2) (hlam : 0 < lam)
    (htrImpl : (cardGt_3 f lam 2).natTrailingDegree = 0) :
    ∃ (c : ℚ) (b g : Polynomial ℚ), c ≠ 0 ∧
      f = C c * X 1 ^ 2 + X 1 * Polynomial.aeval (X 0) b + Polynomial.aeval (X 0) g := by
  obtain ⟨hle, m₀, hm₀, hwt⟩ := htop
  have h2 : wt lam (Finsupp.single 1 2) = 2 := by simp [wt]
  have hc : f.coeff (Finsupp.single 1 2) ≠ 0 := by
    have hNeInProof : cardGt_3 f lam 2 ≠ 0 := by
      intro h0
      have h := cardGtEqCoeff_2 f lam 2 m₀ hwt
      rw [h0, Polynomial.coeff_zero] at h
      exact (mem_support_iff.mp hm₀) h.symm
    have h := cardGtEqCoeff_2 f lam 2 _ h2
    have hz : (Finsupp.single (1 : Fin 2) 2) 0 = 0 := by simp
    rw [hz] at h
    rcases Polynomial.natTrailingDegree_eq_zero.mp htrImpl with h' | h'
    · exact absurd h' hNeInProof
    · rwa [h] at h'
  have hsup : ∀ m ∈ f.support, m 1 ≤ 2 ∧ (m 1 = 2 → m 0 = 0) := by
    intro m hm
    have h := hle m hm
    unfold wt at h
    have h0 : (0 : ℚ) ≤ (m 0 : ℚ) * lam := mul_nonneg (Nat.cast_nonneg _) hlam.le
    refine ⟨by exact_mod_cast (show (m 1 : ℚ) ≤ 2 by linarith), fun h1 => ?_⟩
    rw [h1] at h
    push_cast at h
    by_contra hNeInProof
    have hpos : (0 : ℚ) < m 0 := by exact_mod_cast Nat.pos_of_ne_zero hNeInProof
    have := mul_pos hpos hlam
    linarith
  refine ⟨f.coeff (Finsupp.single 1 2),
    ∑ m ∈ f.support.filter (fun m => m 1 = 1), Polynomial.monomial (m 0) (f.coeff m),
    ∑ m ∈ (f.support.filter (fun m => ¬ m 1 = 1)).filter (fun m => m 1 = 0),
      Polynomial.monomial (m 0) (f.coeff m), hc, ?_⟩
  have hA : ∑ m ∈ f.support.filter (fun m => m 1 = 1), monomial m (f.coeff m) =
      X 1 * Polynomial.aeval (X 0)
        (∑ m ∈ f.support.filter (fun m => m 1 = 1), Polynomial.monomial (m 0) (f.coeff m)) := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [monomialEqPolynomial_7, (Finset.mem_filter.mp hm).2, pow_one]
  have hB : ∑ m ∈ (f.support.filter (fun m => ¬ m 1 = 1)).filter (fun m => m 1 = 0),
      monomial m (f.coeff m) = Polynomial.aeval (X 0)
        (∑ m ∈ (f.support.filter (fun m => ¬ m 1 = 1)).filter (fun m => m 1 = 0),
          Polynomial.monomial (m 0) (f.coeff m)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [monomialEqPolynomial_7, (Finset.mem_filter.mp hm).2, pow_zero, one_mul]
  have hC : ∑ m ∈ (f.support.filter (fun m => ¬ m 1 = 1)).filter (fun m => ¬ m 1 = 0),
      monomial m (f.coeff m) = C (f.coeff (Finsupp.single 1 2)) * X 1 ^ 2 := by
    rw [C_mul_X_pow_eq_monomial]
    refine Finset.sum_eq_single _ (fun m hm hNeInProof => ?_) (fun hn => ?_)
    · exfalso
      apply hNeInProof
      simp only [Finset.mem_filter] at hm
      obtain ⟨⟨hmSImpl, h1⟩, h0⟩ := hm
      obtain ⟨hm2Impl, hForallFinTwo⟩ := hsup m hmSImpl
      have h12 : m 1 = 2 := by omega
      exact Finsupp.ext (Fin.forall_fin_two.mpr ⟨by simp [hForallFinTwo h12], by simp [h12]⟩)
    · exfalso
      exact hn (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨mem_support_iff.mpr hc, by simp⟩, by simp⟩)
  conv_lhs => rw [f.as_sum, ← Finset.sum_filter_add_sum_filter_not f.support (fun m => m 1 = 1),
    ← Finset.sum_filter_add_sum_filter_not (f.support.filter fun m => ¬ m 1 = 1)
      (fun m => m 1 = 0)]
  rw [hA, hB, hC]
  ring

def mvPolynomialDvdAeval (D : BinaryPolynomial) : BinaryPolynomial →ₐ[ℚ] BinaryPolynomial := aeval ![X 0, X 1 + D]

theorem forallFinTwoEq (D : BinaryPolynomial) : mvPolynomialDvdAeval D (X 0) = X 0 := by simp [mvPolynomialDvdAeval]

theorem addIdentity_1161 (D : BinaryPolynomial) : mvPolynomialDvdAeval D (X 1) = X 1 + D := by simp [mvPolynomialDvdAeval]

theorem polynomialIdentity_15 (D : BinaryPolynomial) (r : ℚ) : mvPolynomialDvdAeval D (C r) = C r := by simp [mvPolynomialDvdAeval, algebraMap_eq]

theorem polynomialIdentity_206 (D : BinaryPolynomial) (p : Polynomial ℚ) :
    mvPolynomialDvdAeval D (Polynomial.aeval (X 0) p) = Polynomial.aeval (X 0) p := by
  rw [← Polynomial.aeval_algHom_apply, forallFinTwoEq]

theorem mvPolynomialIdentity_229 (d : Polynomial ℚ) :
    (mvPolynomialDvdAeval (Polynomial.aeval (X 0) d)).comp (mvPolynomialDvdAeval (Polynomial.aeval (X 0) (-d))) =
      AlgHom.id ℚ BinaryPolynomial := by
  refine algHom_ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, forallFinTwoEq]
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, addIdentity_1161, map_add, polynomialIdentity_206, map_neg]
    ring

theorem mvPolynomialIdentity_23 (z : Fin 2 → ℚ) (p : Polynomial ℚ) :
    eval z (Polynomial.aeval (X 0) p) = p.eval (z 0) := by
  have h := Polynomial.aeval_algHom_apply (aeval z : BinaryPolynomial →ₐ[ℚ] ℚ) (X 0) p
  rw [aeval_X, Polynomial.coe_aeval_eq_eval] at h
  rw [← coe_aeval_eq_eval]
  exact h.symm

theorem isAdicCompleteIdeal_3 (c : ℚ) (b g : Polynomial ℚ) (hc : c ≠ 0) :
    BinaryPolynomialPolynomialCondition (C c * X 1 ^ 2 + X 1 * Polynomial.aeval (X 0) b + Polynomial.aeval (X 0) g) := by
  set d : Polynomial ℚ := Polynomial.C (2 * c)⁻¹ * (b - Polynomial.C (b.eval 0)) with hd
  have h2 : (2 : Polynomial ℚ) * Polynomial.C c * Polynomial.C (2 * c)⁻¹ = 1 := by
    rw [← map_ofNat Polynomial.C 2, ← map_mul, ← map_mul,
      mul_inv_cancel₀ (mul_ne_zero two_ne_zero hc), map_one]
  have hb : b = Polynomial.C (b.eval 0) + 2 * Polynomial.C c * d := by
    rw [hd]
    linear_combination -(b - Polynomial.C (b.eval 0)) * h2
  have hB : Polynomial.aeval (X 0 : BinaryPolynomial) b =
      C (b.eval 0) + 2 * C c * Polynomial.aeval (X 0) d := by
    conv_lhs => rw [hb]
    simp only [map_add, map_mul, Polynomial.aeval_C, map_ofNat, algebraMap_eq]
  have hd0Impl : d.eval 0 = 0 := by simp [hd]
  let σ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial := AlgEquiv.ofAlgHom (mvPolynomialDvdAeval (Polynomial.aeval (X 0) (-d)))
    (mvPolynomialDvdAeval (Polynomial.aeval (X 0) d)) (by simpa using mvPolynomialIdentity_229 (-d)) (mvPolynomialIdentity_229 d)
  have hσ : ∀ p, σ p = mvPolynomialDvdAeval (Polynomial.aeval (X 0) (-d)) p := fun _ => rfl
  refine ⟨σ, c, b.eval 0, g + Polynomial.C c * d ^ 2 - b * d, ?_, ?_⟩
  · simp only [finsuppEqAdd, hσ, forallFinTwoEq, addIdentity_1161, ev, map_add, eval_X, mvPolynomialIdentity_23]
    simp [hd0Impl]
  · rw [hσ]
    simp only [map_add, map_mul, map_pow, map_sub, map_neg, polynomialIdentity_15, addIdentity_1161, polynomialIdentity_206,
      Polynomial.aeval_C, algebraMap_eq]
    rw [hB]
    ring

end NatTrailingDegreeEqZeroOfAlgHomTheory

theorem lamInProof_29 : BinaryPolynomialLamCondition_4 := by
  intro f lam htop hlam htrImpl
  obtain ⟨c, b, g, hc, rfl⟩ := NatTrailingDegreeEqZeroOfAlgHomTheory.cNePolynomial f lam htop hlam htrImpl
  exact NatTrailingDegreeEqZeroOfAlgHomTheory.isAdicCompleteIdeal_3 c b g hc

end Arithmetic.Deduction.BinaryValues

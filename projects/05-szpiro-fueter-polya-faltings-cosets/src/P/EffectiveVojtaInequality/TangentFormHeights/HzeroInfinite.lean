import P.EffectiveVojtaInequality.TangentFormHeights.ArithmeticCondition3

noncomputable section

namespace Arithmetic.TangentFormHeights.IdealMvPolynomialBaseDenData

open MvPolynomial

namespace CharZeroMvPolynomialCondition_49

theorem homogeneousComponentIdentity_7 {σ R : Type*} [CommSemiring R] {f : MvPolynomial σ R} {m E : ℕ}
    (hf : f.IsHomogeneous m) (hAlgebraMapBound_7 : m ≤ E) (h : MvPolynomial σ R) :
    homogeneousComponent E (h * f) = homogeneousComponent (E - m) h * f := by
  have key : ∀ j, homogeneousComponent E (homogeneousComponent j h * f) =
      if j = E - m then homogeneousComponent j h * f else 0 := by
    intro j
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2
      ((homogeneousComponent_isHomogeneous j h).mul hf))]
    split_ifs <;> first | rfl | omega
  conv_lhs => rw [← sum_homogeneousComponent h, Finset.sum_mul, map_sum]
  simp_rw [key, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · rw [homogeneousComponent_eq_zero, zero_mul]
    rw [Finset.mem_range] at hmem
    omega

theorem univImageMembership_4 {R : Type*} [CommSemiring R] {q D : ℕ} {h : MvPolynomial (Fin q) R}
    {μ : Fin q →₀ ℕ} (hμ : μ ∈ (homogeneousComponent D h).support) : μ ∈ univImage q D := by
  rw [mem_support_iff, coeff_homogeneousComponent] at hμ
  have hdegImpl : μ.degree = D := by
    by_contra hNeInProof
    simp [hNeInProof] at hμ
  simp only [univImage, Finset.mem_map, Equiv.coe_toEmbedding, Finset.Nat.mem_antidiagonalTuple]
  exact ⟨μ, by rw [← Finsupp.degree_eq_sum]; exact hdegImpl, Finsupp.equivFunOnFinite_symm_coe μ⟩

theorem homogeneousComponentMemSubmodule {F ι : Type*} [Field F] {q : ℕ} (D : ℕ) (f : ι → MvPolynomial (Fin q) F)
    (h : MvPolynomial (Fin q) F) (a : ι) :
    homogeneousComponent D h * f a ∈
      Submodule.span F (Set.range fun p : univImage q D × ι => monomial p.1.1 1 * f p.2) := by
  rw [as_sum (homogeneousComponent D h), Finset.sum_mul]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  have hsmulImpl : monomial μ ((homogeneousComponent D h).coeff μ) * f a =
      (homogeneousComponent D h).coeff μ • (monomial μ 1 * f a) := by
    rw [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
  rw [hsmulImpl]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(⟨μ, univImageMembership_4 hμ⟩, a), rfl⟩)

theorem mLeFactorial {q : ℕ} (m : ℕ) (hq : 0 < q) : m ≤ factorialInProof_4 q m := by
  have h1 : m ≤ m ^ 2 ^ q := Nat.le_self_pow (by positivity) m
  have h2 : m ^ 2 ^ q ≤ q * m ^ 2 ^ q := Nat.le_mul_of_pos_left _ hq
  unfold factorialInProof_4
  omega

end CharZeroMvPolynomialCondition_49

open CharZeroMvPolynomialCondition_49 in
theorem hzeroInfinite : CharZeroMvPolynomialCondition_49 := by
  intro hN q m ι F _ _ _ f hq hf hzeroImpl g hg
  have : Infinite F := CharZero.infinite F
  obtain ⟨h, hsum⟩ := Ideal.mem_span_range_iff_exists_fun.1 (hN q m ι F f hf hzeroImpl g hg)
  have hgEImpl : g = homogeneousComponent (factorialInProof_4 q m) g := by
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2 hg)]
    simp
  rw [hgEImpl, ← hsum, map_sum]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [homogeneousComponentIdentity_7 (hf a) (mLeFactorial m hq)]
  exact homogeneousComponentMemSubmodule _ f (h a) a

end Arithmetic.TangentFormHeights.IdealMvPolynomialBaseDenData

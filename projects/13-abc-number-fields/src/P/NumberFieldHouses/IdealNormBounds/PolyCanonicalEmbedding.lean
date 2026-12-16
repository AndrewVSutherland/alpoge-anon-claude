import P.NumberFieldHouses.IdealNormBounds.HTFinsumNonneg

section

noncomputable section
namespace Arithmetic.modularFormCard
open MvPolynomial NumberField
open ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory (ex mulMemBall)

section Poly
variable {σ : Type} {f g : MvPolynomial σ ℤ} {n n' : ℕ} {c c' : ℤ}

def MonomialTotalDegreeCondition (f : MvPolynomial σ ℤ) (n : ℕ) : Prop := (∃ s, f = monomial s 1) ∧ f.totalDegree ≤ n
def Bd (f : MvPolynomial σ ℤ) (n : ℕ) (c : ℤ) : Prop := f.totalDegree ≤ n ∧ ∀ a, |f.coeff a| ≤ c

theorem mvPolynomialInProof_621 : MonomialTotalDegreeCondition (1 : MvPolynomial σ ℤ) 0 := ⟨⟨0, by simp⟩, by simp⟩
theorem MonomialTotalDegreeCondition.mono (hf : MonomialTotalDegreeCondition f n) (h : n ≤ n') : MonomialTotalDegreeCondition f n' := ⟨hf.1, hf.2.trans h⟩
theorem MonomialTotalDegreeCondition.mul (hf : MonomialTotalDegreeCondition f n) (hg : MonomialTotalDegreeCondition g n') : MonomialTotalDegreeCondition (f * g) (n + n') := by
  refine ⟨?_, (totalDegree_mul _ _).trans (add_le_add hf.2 hg.2)⟩
  obtain ⟨s, rfl⟩ := hf.1
  obtain ⟨s', rfl⟩ := hg.1
  exact ⟨s + s', by rw [MvPolynomial.monomial_mul_monomial, one_mul]⟩
theorem MonomialTotalDegreeCondition.pow (hf : MonomialTotalDegreeCondition f n) (e : ℕ) : MonomialTotalDegreeCondition (f ^ e) (e * n) := by
  induction e with
  | zero => rw [pow_zero, zero_mul]; exact mvPolynomialInProof_621
  | succ e ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hf
theorem MonomialTotalDegreeCondition.valuationLePow (hf : MonomialTotalDegreeCondition f n) (h : n ≤ n') : Bd f n' 1 := by
  classical
  refine ⟨hf.2.trans h, fun a => ?_⟩
  obtain ⟨s, rfl⟩ := hf.1
  rw [coeff_monomial]
  split_ifs <;> simp
theorem Bd.intermediateFieldGt (hf : Bd f n c) (hg : Bd g n c') : Bd (f - g) n (c + c') := by
  refine ⟨(totalDegree_sub _ _).trans (max_le hf.1 hg.1), fun a => ?_⟩
  rw [MvPolynomial.coeff_sub]
  exact (abs_sub _ _).trans (add_le_add (hf.2 a) (hg.2 a))
theorem Bd.mono (hf : Bd f n c) (h : c ≤ c') : Bd f n c' := ⟨hf.1, fun a => (hf.2 a).trans h⟩
end Poly

section Field
variable {F : Type} [Field F] [NumberField F]

theorem valueNonneg_7 (x : 𝓞 F) : 0 ≤ varLocalHeight x := Real.log_nonneg (le_max_left _ _)
theorem valueNonneg_15 (x : ℤ) : 0 ≤ intLogHeight x := Real.log_nonneg (le_max_left _ _)

theorem normLeHouse_2 (x : 𝓞 F) : |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤
    house (x : F) ^ Module.finrank ℚ F := by
  have h1 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h2 := Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F)
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← h1]
    simp
  rw [h3, h2, norm_prod, ← AlgHom.card ℚ F ℂ, ← Finset.card_univ, ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom

theorem normLeFinrank (x : 𝓞 F) : intLogHeight (Algebra.norm ℤ x) ≤ Module.finrank ℚ F * varLocalHeight x := by
  unfold intLogHeight varLocalHeight
  rw [← Real.log_pow]
  refine Real.log_le_log (by positivity)
      (max_le (one_le_pow₀ (le_max_left _ _)) ((normLeHouse_2 x).trans ?_))
  exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _

end Field

end Arithmetic.modularFormCard

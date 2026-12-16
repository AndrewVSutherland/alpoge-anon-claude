module
public import P.DiophantineApplications.PolynomialValueRadicals.HqLeTransLe
public import P.DiophantineApplications.PolynomialValueRadicals.Corollaries3
public import P.DiophantineApplications.PolynomialValueRadicals.AbcStatementLeB
import P.DiophantineApplications.PolynomialValueRadicals.UnfoldSum

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

def factorialInProof_8 (e H : ℕ) : ℕ := corollariesInProof_54 e (corollariesInProof_96 e H + 1) * (e + 2) + 1

theorem factorialBound_50 {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') :
    factorialInProof_8 e H ≤ factorialInProof_8 e' H' := by
  unfold factorialInProof_8
  gcongr
  exact mulLeMulUnfoldLe he (Nat.add_le_add_right (mulLeMulPowLePowRightLe_2 he hH) 1)

theorem primrecFactorial_2 : Primrec₂ factorialInProof_8 := by
  have hq : Primrec fun p : ℕ × ℕ => corollariesInProof_96 p.1 p.2 := primrecInProof_6
  have hr : Primrec fun p : ℕ × ℕ => corollariesInProof_54 p.1 (corollariesInProof_96 p.1 p.2 + 1) :=
    primrecInProof_5.comp Primrec.fst (Primrec.nat_add.comp hq (Primrec.const 1))
  exact Primrec.nat_add.comp
    (Primrec.nat_mul.comp hr (Primrec.nat_add.comp Primrec.fst (Primrec.const 2))) (Primrec.const 1)

private lemma valueNonneg_351 {F : Type} [Field F] [NumberField F] (f : ℚ[X]) (x : F) :
    0 ≤ heightOneSpectrumValuation f x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

private lemma valueNonneg_18 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma mulLeSum_5 {F : Type} [Field F] [NumberField F] (g q : ℚ[X]) (x : F)
    (hgx : aeval x g ≠ 0) (evalDerivative_2 : aeval x q ≠ 0) :
    heightOneSpectrumValuation (g * q) x ≤ heightOneSpectrumValuation g x + sumInProof_2 (aeval x q) := by
  unfold heightOneSpectrumValuation sumInProof_2
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine heightOneSpectrumBound_2
    (P := fun v => 1 < v.valuation F x ∨ v.valuation F (aeval x (g * q)) < 1)
    (Q := fun v => 1 < v.valuation F x ∨ v.valuation F (aeval x g) < 1)
    (R := fun v => v.valuation F (aeval x q) < 1)
    (((heightOneSpectrumLtValuation x).union (heightOneSpectrumStrictBound hgx)).subset fun _ hvImpl => hvImpl)
    (heightOneSpectrumStrictBound evalDerivative_2) ?_
  rintro v (hvImpl | hvImpl)
  · exact Or.inl (Or.inl hvImpl)
  · by_cases hg : v.valuation F (aeval x g) < 1
    · exact Or.inl (Or.inr hg)
    · refine Or.inr (not_le.1 fun hq => ?_)
      rw [map_mul, map_mul] at hvImpl
      exact (not_lt.2 (one_le_mul (not_lt.1 hg) hq)) hvImpl

private lemma natDegreeLeE_2 {P : ℚ[X]} {e H : ℕ} (h : PolynomialCondition_2 P e H) : P.natDegree ≤ e := by
  obtain ⟨m, hm0, -, hd, -⟩ := h
  rwa [natDegree_C_mul (by exact_mod_cast hm0.ne')] at hd

private lemma polynomialCondition_7 {e K : ℕ} (hK : 1 ≤ K) : PolynomialCondition_2 1 e K := by
  refine ⟨1, one_pos, hK, by simp, fun i => ?_⟩
  by_cases hi : i = 0
  · exact ⟨1, by simpa using hK, by simp [hi]⟩
  · exact ⟨0, by simp, by simp [coeff_one, hi]⟩

theorem factorialInProof_138 {f g : ℚ[X]} {e H : ℕ} (rEqZero : f ≠ 0) (hgf : g ∣ f) (hf : PolynomialCondition_2 f e H)
    (hg : PolynomialCondition_2 g e H) {ε : ℝ} (hε0 : 0 ≤ ε) (hSubMemPow : ε ≤ 1) (F : Type) [Field F] [NumberField F] (B : ℝ)
    (hB : -log 2 ≤ B) (h : AevalNatDegreeCondition F f ε B) : AevalNatDegreeCondition F g ε (B + factorialInProof_8 e H) := by
  obtain ⟨q, rfl⟩ := hgf
  have hg0 : g ≠ 0 := left_ne_zero_of_mul rEqZero
  have hq0Impl : q ≠ 0 := right_ne_zero_of_mul rEqZero
  have hq : PolynomialCondition_2 q e (corollariesInProof_96 e H + 1) :=
    (polynomialCondition_3 rEqZero hg hf rfl).mono le_rfl (Nat.le_succ _)
  set R := corollariesInProof_54 e (corollariesInProof_96 e H + 1) with hR
  have hC : (factorialInProof_8 e H : ℝ) = R * (e + 2) + 1 := by
    simp [factorialInProof_8, hR]
  have hR0Impl : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hdegImpl : (g.natDegree : ℝ) ≤ e := by exact_mod_cast natDegreeLeE_2 hg
  have differentiableOnEqExp : log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  intro x hgx
  have hT := valueNonneg_351 g x
  have h0 := valueNonneg_18 x
  rw [hC]
  by_cases evalDerivative_2 : aeval x q = 0
  · have hx : ht x ≤ R := hqLeTransLe hq0Impl hq F x evalDerivative_2
    have h1 : ((g.natDegree : ℝ) - 1 - ε) * ht x ≤ (e + 2) * R := by
      calc ((g.natDegree : ℝ) - 1 - ε) * ht x ≤ |(g.natDegree : ℝ) - 1 - ε| * ht x :=
            mul_le_mul_of_nonneg_right (le_abs_self _) h0
        _ ≤ (e + 2) * R := by
          refine mul_le_mul ?_ hx h0 (by positivity)
          rw [abs_le]
          constructor <;> nlinarith [(Nat.cast_nonneg g.natDegree : (0 : ℝ) ≤ _)]
    nlinarith
  · have hfx : aeval x (g * q) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hgx evalDerivative_2
    have h1 := h x hfx
    have h2 := mulLeSum_5 g q x hgx          evalDerivative_2
    have h3 := unfoldSum F (aeval           x q) evalDerivative_2
    have h4 := aevalMax (isCoprime_one_right (x := q)) hq (polynomialCondition_7 (Nat.le_add_left _ _)) F x
    simp only [map_one, div_one, natDegree_one, Nat.zero_le, max_eq_left] at h4
    have h5 := (abs_le.1 h4).2
    rw [natDegree_mul hg0 hq0Impl, Nat.cast_add] at h1
    nlinarith

end Corollaries

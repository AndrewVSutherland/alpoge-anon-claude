import P.BombieriLangHeights.SearchProcedures.AlgebraicIndependentGtMvPower

noncomputable section

namespace Arithmetic.SearchHeights.ModelConditionCondition_9

open MvPolynomial V.SchemeSetting GetDCondition_2

theorem countableMvPolynomial_2 {ι : Type} [Countable ι] : Countable (MvPolynomial ι ℚ) :=
  Cardinal.mk_le_aleph0_iff.1 (MvPolynomial.cardinalMk_le_max.trans
    (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))

theorem cNeAlgebraMap {σ : Type} (g : MvPolynomial σ ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ g' : MvPolynomial σ ℤ, map (algebraMap ℤ ℚ) g' = C (d : ℚ) * g := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ)
    (S := ℚ) g.coeffs
  refine ⟨b, nonZeroDivisors.coe_ne_zero b, ?_⟩
  have : C ((b : ℤ) : ℚ) * g ∈ Set.range (map (σ := σ) (algebraMap ℤ ℚ)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hc
    rw [coeff_C_mul]
    by_cases h0 : g.coeff m = 0
    · rw [h0, mul_zero]
      exact ⟨0, map_zero _⟩
    · obtain ⟨y, hy⟩ := hb _ (coeff_mem_coeffs m h0)
      exact ⟨y, by rw [hy, Algebra.smul_def]; rfl⟩
  obtain ⟨g', hg'⟩ := this
  exact ⟨g', hg'⟩

theorem aevalEqZero_71 {N : ℕ} {η x : ℕ → ℂ} (hB : BelowInProof N η x) (g : MvPolynomial (Fin N) ℚ)
    (hg : aeval (fun i : Fin N => η i) g = 0) : aeval (fun i : Fin N => x i) g = 0 := by
  obtain ⟨d, hd, g', hg'⟩ := cNeAlgebraMap g
  have e : ∀ v : Fin N → ℂ, aeval v g' = d * aeval v g := by
    intro v
    rw [← aeval_map_algebraMap (A := ℚ), hg', map_mul, aeval_C]
    simp
  have := hB g' (by rw [e, hg, mul_zero])
  rw [e] at this
  exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast hd)

theorem isAlgebraicGen_3 (hC : SearchProcedureMvPolynomialCondition) (T : List ℕ) (η : ℕ → ℂ) (q : SearchProcedure) (a : ℂ)
    (h : CharZeroValuationSubringCondition_2 q a (comapEqValuation T η)) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range fun l : Fin T.length => η (T.get l))) a := by
  set R₀ := Algebra.adjoin ℚ (Set.range fun l : Fin T.length => η (T.get l))
  have hmem : ∀ l, comapEqValuation T η l ∈ R₀ := by
    intro l
    by_cases hl : l < T.length
    · have hp : comapEqValuation T η l = η (T.get ⟨l, hl⟩) := by simp [comapEqValuation, hl]
      rw [hp]
      exact Algebra.subset_adjoin ⟨_, rfl⟩
    · have hp : comapEqValuation T η l = 0 := by simp [comapEqValuation, hl]
      rw [hp]
      exact R₀.zero_mem
  let v : ℕ → R₀ := fun l => ⟨comapEqValuation T η l, hmem l⟩
  have hk : ∀ p : MvPolynomial ℕ ℤ, (Polynomial.aeval a).toRingHom
      (aeval (logGtRec Polynomial.X fun l => Polynomial.C (v l)) p) = aeval (logGtRec a (comapEqValuation T η)) p := by
    intro p
    have hf : (⇑(Polynomial.aeval a).toRingHom ∘ fun l => Polynomial.C (v l)) = comapEqValuation T η := by
      funext l
      simp [v]
    rw [aevalIdentity_139, arithmeticSearchHeightsEq, hf]
    simp
  refine ⟨aeval (logGtRec Polynomial.X fun l => Polynomial.C (v l)) (SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) q), fun hP => ?_, ?_⟩
  · have := congrArg (fun r => (Polynomial.aeval a).toRingHom (Polynomial.derivative r)) hP
    simp only [polynomialEqAeval_4, hk, map_zero] at this
    apply h.2
    rw [aevalEqC hC, searchProcedureTendstoBound hC]
    exact this
  · exact (hk _).trans ((aevalEqC hC _ q).symm.trans h.1)

theorem polynomialAeval_9 (hC : SearchProcedureMvPolynomialCondition) (q : SearchProcedure) (u : ℕ → ℂ) :
    {a | CharZeroValuationSubringCondition_2 q a u}.Finite := by
  let P : Polynomial ℂ := aeval (logGtRec Polynomial.X fun l => Polynomial.C (u l)) (SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) q)
  have hvImpl : ∀ a, q.val (logGtRec a u) = P.eval a := fun a => by rw [aevalEqC hC, aevalIdentity_229]
  have hd : ∀ a, (q.tendstoBound 0).val (logGtRec a u) = (Polynomial.derivative P).eval a := fun a => by
    rw [aevalEqC hC, searchProcedureTendstoBound hC, polynomialEqAeval_4, aevalIdentity_229]
  by_cases hP : P = 0
  · refine Set.finite_empty.subset fun a ha => ?_
    apply ha.2
    rw [hd, hP]
    simp
  · exact (Polynomial.finite_setOfPred_isRoot hP).subset fun a ha => by
      simpa [Polynomial.IsRoot, hvImpl] using ha.1

end Arithmetic.SearchHeights.ModelConditionCondition_9

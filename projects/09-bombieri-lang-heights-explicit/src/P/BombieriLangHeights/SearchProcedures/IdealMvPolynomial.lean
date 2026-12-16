import P.BombieriLangHeights.SearchProcedures.AvoidsCenters
import P.BombieriLangHeights.SearchProcedures.ExistsToAlgebraToRatAlgHom
import P.BombieriLangHeights.SearchProcedures.PolynomialAeval

noncomputable section

namespace Arithmetic.SearchHeights.AvoidsCentersCondition

open MvPolynomial V.SchemeSetting GetDCondition_2 ModelConditionCondition_9

theorem _root_.Arithmetic.SearchHeights.idealMvPolynomial_39 : AvoidsCentersCondition := by
  intro hC E T hE
  classical
  let J : Ideal (MvPolynomial ℕ ℚ) := Ideal.span
    ((fun c : SearchProcedure => map (algebraMap ℤ ℚ) (SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) c)) '' {c | c ∈ E})
  let ρ : MvPolynomial (Fin T.length) ℚ →ₐ[ℚ] MvPolynomial ℕ ℚ := rename fun l => 2 * T.get l
  let M : Submonoid (MvPolynomial ℕ ℚ) := (nonZeroDivisors (MvPolynomial (Fin T.length) ℚ)).map ρ
  by_cases hd : Disjoint (J : Set (MvPolynomial ℕ ℚ)) M
  · exfalso
    obtain ⟨P, hP, hJP, hPowBound_76⟩ := Ideal.exists_le_prime_disjoint J M hd
    obtain ⟨z, hz⟩ := countEqLinearMap P
    have hMatrixGt_2 : normLeBoundedContinuousFunction (fun i => z (2 * i)) (fun i => z (2 * i + 1)) = z := by
      funext i
      simp only [normLeBoundedContinuousFunction]
      split_ifs with h <;> congr 1 <;> omega
    refine hE (fun i => z (2 * i)) ⟨fun i => z (2 * i + 1), fun c hc => ?_⟩ ?_
    · rw [hMatrixGt_2, aevalEqC hC, ← aeval_map_algebraMap (A := ℚ), hz]
      exact hJP (Ideal.subset_span ⟨c, hc, rfl⟩)
    · rw [FilterCondition, algebraicIndependent_iff]
      intro g hg
      have hρ : ρ g ∈ P := (hz _).1 (by rw [aeval_rename]; exact hg)
      by_contra hg0
      exact Set.disjoint_left.1 hPowBound_76 hρ
        (Submonoid.mem_map.2 ⟨g, mem_nonZeroDivisors_of_ne_zero hg0, rfl⟩)
  · rw [Set.not_disjoint_iff] at hd
    obtain ⟨a, hJImpl, ha⟩ := hd
    obtain ⟨g, hg0, rfl⟩ := Submonoid.mem_map.1 ha
    obtain ⟨d, hd0Impl, g', hg'⟩ := cNeAlgebraMap g
    obtain ⟨D, hD, -⟩ := (hC [] []).2.2.2.2.2.2 (rename Fin.val g')
    refine ⟨D, ?_, ?_⟩
    · have hfunImpl : (comapEqValuation (List.range T.length) (X : ℕ → MvPolynomial ℕ ℤ) ∘
          (Fin.val : Fin T.length → ℕ)) = X ∘ (Fin.val : Fin T.length → ℕ) := by
        funext l
        simp [comapEqValuation, l.2]
      rw [aevalEqC hC, hD, aeval_rename, hfunImpl, ← aeval_rename, aeval_X_left_apply]
      intro h
      have h₀ : g' = 0 := rename_injective _ Fin.val_injective (h.trans (map_zero _).symm)
      rw [h₀, map_zero] at hg'
      rcases mul_eq_zero.1 hg'.symm with h | h
      · exact hd0Impl (by exact_mod_cast C_eq_zero.1 h)
      · exact nonZeroDivisors.ne_zero hg0 h
    · rintro x ⟨y, hy⟩
      have hJ₀ : J ≤ RingHom.ker (aeval (normLeBoundedContinuousFunction x y) : MvPolynomial ℕ ℚ →ₐ[ℚ] ℂ).toRingHom := by
        rw [Ideal.span_le]
        rintro _ ⟨c, hc, rfl⟩
        simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          aeval_map_algebraMap]
        rw [← aevalEqC hC]
        exact hy c hc
      have h₁ : aeval (normLeBoundedContinuousFunction x y) (ρ g) = 0 := hJ₀ hJImpl
      have hfunImpl : (normLeBoundedContinuousFunction x y ∘ fun l : Fin T.length => 2 * T.get l) = fun l => x (T.get l) := by
        funext l
        simp [normLeBoundedContinuousFunction]
      rw [aeval_rename, hfunImpl] at h₁
      have hGetIdentity_2 : (comapEqValuation T x ∘ Fin.val : Fin T.length → ℂ) = fun l => x (T.get l) := by
        funext l
        simp [comapEqValuation]
      rw [aevalEqC hC, hD, aeval_rename, hGetIdentity_2, ← aeval_map_algebraMap (A := ℚ), hg', map_mul, h₁,
        mul_zero]

end Arithmetic.SearchHeights.AvoidsCentersCondition

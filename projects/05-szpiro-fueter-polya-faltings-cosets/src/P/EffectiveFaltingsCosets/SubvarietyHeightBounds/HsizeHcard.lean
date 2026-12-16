module
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.CorollariesLogCotangentCondition
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.InfiniteMemSubring
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.LogHeightBound2
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.ElimEqns

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial CorollariesLogCotangentCondition_5 CorollariesLogCotangentCondition_9

theorem hsizeHcard_4 : CorollariesLogCotangentCondition_5 := by
  intro memFieldRange_3 A B hoff g k _ _ θ r ι ι' _ _ ρ hρ ω G hω hclImpl hsize F E _ _ _ _ _ _ _ _ σ hσ hcard hdegImpl z P hP subringInProof_502
  classical
  have hz : ∀ i, aeval z (ρ i) = 0 := fun i => by
    have := hP.aevalIffEval hρ i
    rw [show (fun l => algebraMap F E (z l)) = algebraMap F E ∘ z from rfl, aeval_algebraMap_apply] at this
    exact (map_eq_zero_iff _ (algebraMap F E).injective).1 this
  obtain ⟨o, hΛ, ho⟩ := hP.interiorInProof
  have hzo : z o ≠ 0 := fun h => ho (by simp [h])
  have hint : Interior ω.Λ z := ⟨o, hΛ, hzo⟩
  set c := elimCoeff_3 σ with hCEqAdd
  have hc0 : ∀ s, c s ≠ 0 := fun s => Finsupp.mem_support_iff.1 (Finset.mem_filter.1 s.2.2).1
  have hc1 : ∀ s, c s ≠ 1 := fun s => (Finset.mem_filter.1 s.2.2).2
  set ω' := restrictImpl (eqnsInProof (ArithmeticHyperbolicCarrier σ) ω) (finsuppMembership k σ) with hScIdentity_4
  have hY : ∀ i, aeval (isHomogeneousEqEval_2 z c) (Sum.elim (eqns ρ) (finsuppMembership k σ) i) = 0 := by
    rintro (i | p)
    · exact aevalEqZero_90 hρ hz hc0 hc1 i
    · simp only [Sum.elim_inr]
      rw [aevalIdentity_393]
      have h := (hP.subringIffEval hσ).1 subringInProof_502 p.2
      rw [show (fun l => algebraMap F E (z l)) = algebraMap F E ∘ z from rfl, aeval_algebraMap_apply] at h
      rw [(map_eq_zero_iff _ (algebraMap F E).injective).1 h, mul_zero]
  have hAlgebraMapEqBy_12 : Interior ω'.Λ (isHomogeneousEqEval_2 z c) := interiorDim_2 hint c
  by_cases hs : ω'.ArithmeticActionCondition fun j => algebraMap F (AlgebraicClosure F) (isHomogeneousEqEval_2 z c j)
  · left
    set z' : Fin (r + 1) → AlgebraicClosure F := fun l => algebraMap F (AlgebraicClosure F) (z l)
    have hz' : ∀ i, aeval z' (ρ i) = 0 := fun i => by
      rw [show z' = algebraMap F (AlgebraicClosure F) ∘ z from rfl, aeval_algebraMap_apply]
      exact (map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).2 (hz i)
    obtain ⟨P', hP'⟩ : ∃ P' : G.Point (AlgebraicClosure F), P'.SrcCompatAevalIffTgtData z' :=
      LogForms.Point.existsPoint (ω := ω) hρ hz' ⟨o, hΛ, (map_ne_zero _).2 hzo⟩
    obtain ⟨H', hHP_19, hHP_17⟩ := infiniteMemSubring memFieldRange_3 hρ G hω hσ hP' hs
    let f : AlgebraicClosure F →ₐ[F] E := (IsAlgClosure.equiv F (AlgebraicClosure F) E : _ →ₐ[F] E)
    let fkImpl : AlgebraicClosure F →ₐ[k] E := f.restrictScalars k
    have hPf : G.map hρ fkImpl P' = P := by
      refine LogForms.Point.SrcCompatAevalIffTgtData.ext (G.pointGtHIdentityGt hρ fkImpl hP') ?_
      convert hP using 2 with l
      simp [fkImpl, f, z']
    refine ⟨H'.map (G.map hρ fkImpl), ?_, fun b hb => ?_⟩
    · haveI := hHP_19
      exact Infinite.of_injective (AddSubgroup.equivMapOfInjective H' _ (G.injectiveRingHom hρ fkImpl))
        (AddSubgroup.equivMapOfInjective H' _ (G.injectiveRingHom hρ fkImpl)).injective
    · obtain ⟨b', hb', rfl⟩ := AddSubgroup.mem_map.1 hb
      rw [← hPf, ← map_add]
      have hQ := LogForms.Point.repInProof (P' + b')
      refine ((G.pointGtHIdentityGt hρ fkImpl hQ).subringIffEval hσ).2 fun i => ?_
      have h0 := (hQ.subringIffEval hσ).1 (hHP_17 b' hb') i
      have := congrArg f h0
      rw [map_zero, MvPolynomial.comp_aeval_apply] at this
      exact this
  · right
    have h1 := hoff (corollariesLogCotangent g) k θ _ _ (Sum.elim (eqns ρ) (finsuppMembership k σ))
      (homogeneousElim (homogeneousEqns hρ) (homogeneousFinsuppMembership hσ)) ω'
      (restrictInProof_29 _ (emptyIdentityCard hω)) (restrictClosed _ (closedInProof_15 hclImpl))
      (elimEqns hsize hcard hdegImpl) F (isHomogeneousEqEval_2 z c) hY hAlgebraMapEqBy_12 hs
    have h2 := logHeightBound_43 z c
    have h3 := logHeightBound_48 ω ω' rfl z c hc0 hc1
    set d := finrank ℚ F
    set fs := corollariesLogCotangent g
    set L := 1 + Real.log |(discr F : ℝ)|
    set H := ∑ i, ∑ α ∈ (σ i).support, logHeight₁ ((σ i).coeff α)
    have hsum : ∑ s, (3 * logHeight₁ (c s) + (d : ℝ) * Real.log 2) =
        3 * ∑ s, logHeight₁ (c s) + (Fintype.card (ArithmeticHyperbolicCarrier σ) : ℝ) * (d * Real.log 2) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h4 : ∑ s, logHeight₁ (c s) ≤ H := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_le_sum fun i _ => ?_
      refine (Finset.sum_coe_sort _ (fun α => logHeight₁ ((σ i).coeff α))).le.trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => zero_le_logHeight₁ _
    have hHs : 0 ≤ ∑ s, logHeight₁ (c s) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
    have h5 : (Fintype.card (ArithmeticHyperbolicCarrier σ) : ℝ) ≤ fs := by exact_mod_cast cardBound_33 hcard hsize.2.2.2.1 hdegImpl
    have hcnt : 0 ≤ ω.heightOneSpectrumValuation_2 z := finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _
    have hD : 0 ≤ Real.log |(discr F : ℝ)| :=
      Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
    have hl2Impl : Real.log 2 ≤ L := by have := Real.log_two_lt_d9; linarith
    have ha : (0 : ℝ) ≤ A fs := Nat.cast_nonneg _
    have hb : (0 : ℝ) ≤ B fs d := Nat.cast_nonneg _
    have e1 : (Fintype.card (ArithmeticHyperbolicCarrier σ) : ℝ) * (d * Real.log 2) ≤ fs * d * L := by
      have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
      have hAlgebraMapNeZero : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      rw [mul_assoc]
      exact mul_le_mul h5 (mul_le_mul_of_nonneg_left hl2Impl hd) (mul_nonneg hd hAlgebraMapNeZero) (Nat.cast_nonneg _)
    have e2 := mul_le_mul_of_nonneg_left h3 ha
    have e3Impl := mul_le_mul_of_nonneg_left e1 ha
    have e4 := mul_le_mul_of_nonneg_left h4 ha
    have e5 := mul_nonneg ha hcnt
    show logHeight z ≤ ((3 * A fs : ℕ) : ℝ) * (ω.heightOneSpectrumValuation_2 z + H) + ((B fs d + A fs * fs * d : ℕ) : ℝ) * L
    push_cast
    rw [hsum] at e2
    linear_combination h2 + h1 + e2 + e3Impl + 3 * e4 + 2 * e5

end Corollaries.LogCotangent

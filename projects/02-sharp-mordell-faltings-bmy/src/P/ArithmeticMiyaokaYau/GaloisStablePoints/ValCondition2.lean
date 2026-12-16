import P.ArithmeticMiyaokaYau.GaloisStablePoints.ArithmeticEffectiveFormCondition
import P.ArithmeticMiyaokaYau.SlopeInequalities.HeqApplyNonneg

noncomputable section

namespace Arithmetic.EffectiveFormImpl

open Parshin Parshin.PluricanonicalDegree Module NumberField DynamicalSetting MvPolynomial

open ArithmeticConditionCondition_27 in
theorem valCondition_16 : ValCondition_25 := by
  rintro MonoSubringValuationSubringData ⟨c₁, t1, hRootInProof_3⟩ ⟨c₀, algebraMapIdentity_3, hE⟩
  have mapMulMulNeZeroEq : lamInProof fun p : ℕ × ℕ × ℕ × AbsInvData => inlEqOne (p.2.2.2.val / (p.2.1 * c₁ (p.1, p.2.1) + 1)) :=
    lamInProof.lamGt_6 (by fun_prop) (by fun_prop) fun p => le_add_of_nonneg_left (by positivity)
  refine ⟨fun p => c₀ (c₁ (p.1, p.2.1), p.2.1, p.2.2.1, inlEqOne (p.2.2.2.val / (p.2.1 * c₁ (p.1, p.2.1) + 1))),
    algebraMapIdentity_3.comp (lamInProof.evalEqZero (by fun_prop) (lamInProof.evalEqZero (by fun_prop) (lamInProof.evalEqZero (by fun_prop) mapMulMulNeZeroEq))),
    fun d s A ε hε a₀ hA => ?_⟩
  obtain ⟨D, hDrestrict, hD⟩ := hRootInProof_3 d s
  have hε' : 0 < ε / (s * D + 1) := by positivity
  obtain ⟨Z, hZ0, hZc, hZImpl⟩ := hE D s A (ε / (s * D + 1)) hε' a₀ hA
  refine ⟨Z, hZ0, by subst hDrestrict; exact hZc, fun F _ _ _ hF b hb => ?_⟩
  obtain ⟨E, _, _, _, hWittVectorGt, hFE, hEMembership, hγ⟩ := hD F hF b hb
  choose b' hb' using hEMembership
  obtain rfl : b = fun i => up (b' i) := funext fun i => (hb' i).symm
  have hinj : Function.Injective b' := fun i j h => hb.inj (by simp [h])
  have hNeInProof : ∀ i, b' i ≠ 0 := fun i h => hb.ne i (by simp [h])
  obtain ⟨r, u, ⟨hW1Impl, hW2Impl⟩, hEqImpl, iffInProof_2, cardCondition⟩ := hZImpl E b' hWittVectorGt hinj hNeInProof
  have hH0 : 0 ≤ ht (fun i => up (b' i)) :=
    (MonoSubringValuationSubringData.part.1 (Fin s) (Fin s) _ _ fun j => Or.inr (Or.inr ⟨j, rfl⟩)).1
  have hsum : (∑ i, Height.logHeight₁ (b' i)) ≤ s * (D * ht (fun i => up (b' i))) := by
    calc (∑ i, Height.logHeight₁ (b' i)) ≤ ∑ _i : Fin s, (D * ht (fun i => up (b' i))) := by
          refine Finset.sum_le_sum fun i _ => (MonoSubringValuationSubringData.part.2 E (Fin s) b' i).trans ?_
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hWittVectorGt) hH0
      _ = s * (D * ht (fun i => up (b' i))) := by simp
  have hη : ε / (s * D + 1) * (∑ i, Height.logHeight₁ (b' i) + 1) ≤ ε * (ht (fun i => up (b' i)) + 1) := by
    have hs : (0 : ℝ) ≤ s * D := by positivity
    have key : (∑ i, Height.logHeight₁ (b' i)) + 1 ≤ (s * D + 1) * (ht (fun i => up (b' i)) + 1) := by
      nlinarith
    calc ε / (s * D + 1) * (∑ i, Height.logHeight₁ (b' i) + 1)
        ≤ ε / (s * D + 1) * ((s * D + 1) * (ht (fun i => up (b' i)) + 1)) := by gcongr
      _ = ε * (ht (fun i => up (b' i)) + 1) := by field_simp
  refine ⟨r, fun a i => up (u a i), ⟨fun a p hp h0 => ?_, fun n hn T => ?_⟩,
    ⟨fun γ i j hij a => ?_, fun σ => ?_, fun v hvImpl p hp hvp => ?_⟩⟩
  · have h0Impl : aeval b' p = 0 := (algebraMap E AlgebraicClosureCarrier).injective (by rw [map_zero, ← h0]; exact (aevalIdentity_313 b' p).symm)
    have := hW1Impl a p hp h0Impl
    have hg : ∀ i, evalLeUniv (fun i => up (b' i)) p i = up (evalLeUniv b' p i) := fun i => aevalIdentity_313 b' (pderiv i p)
    calc ∑ i, up (u a i) * evalLeUniv (fun i => up (b' i)) p i = ∑ i, up (u a i * evalLeUniv b' p i) := by
          simp only [hg, map_mul]
      _ = up (∑ i, u a i * evalLeUniv b' p i) := (map_sum _ _ _).symm
      _ = 0 := by rw [this]; exact map_zero (algebraMap E AlgebraicClosureCarrier)
  · rcases hW2Impl n hn T with ⟨q, hq, h⟩ | h
    · refine Or.inl ⟨q, hq, ?_⟩
      have := aevalIdentity_313 (b' ∘ T) q
      rw [h] at this
      exact this.trans (map_zero (algebraMap E AlgebraicClosureCarrier))
    · right
      simpa [Function.comp_def] using (linearIndependent_algebraMap_comp_iff (S := AlgebraicClosureCarrier)).2 h
  · obtain ⟨φ, hφ⟩ := hγ γ
    have hij' : φ (b' i) = b' j := (algebraMap E AlgebraicClosureCarrier).injective ((hφ (b' i)).trans hij)
    show γ (up (u a i)) = up (u a j)
    rw [← hEqImpl φ i j hij' a]
    exact (hφ (u a i)).symm
  · intro a
    have hw := iffInProof_2 (InfinitePlace.mk (σ.comp (algebraMap E AlgebraicClosureCarrier))) a
    refine ⟨fun i => ?_, fun π => ?_⟩
    · have h1 := hw.1 i
      rw [InfinitePlace.apply] at h1
      calc ‖σ (up (u a i) / up (b' i))‖ = ‖(σ.comp (algebraMap E AlgebraicClosureCarrier)) (u a i / b' i)‖ := by simp
        _ ≤ _ := h1
        _ ≤ _ := Real.exp_le_exp.2 hη
    · have h1 := hw.2 π
      rw [InfinitePlace.apply] at h1
      calc ‖σ (mvPolynomialInProof_3 (fun i => up (b' i)) (fun i => up (u a i)) π)‖
          = ‖(σ.comp (algebraMap E AlgebraicClosureCarrier)) (mvPolynomialInProof_3 b' (u a) π)‖ := by rw [mvPolynomialIdentity_313]; rfl
        _ ≤ _ := h1
        _ ≤ _ := Real.exp_le_exp.2 hη
  · obtain ⟨l, -, t, ht, htv⟩ := MonoSubringValuationSubringData.restrict E v hvImpl ⟨p, hp.ne_zero, hvp⟩
    have hlpImpl : l (p : E) < 1 := by
      have := (aevalIdentity_5 ht htv (p : E) 1).2
      simp only [map_natCast, map_one] at this
      exact this.1 hvp
    exact aevalIdentityLeAntisymmGt ht htv b' u p (cardCondition l p hp hlpImpl)

end Arithmetic.EffectiveFormImpl

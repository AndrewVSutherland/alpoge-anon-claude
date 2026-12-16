import P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.DetGt
import P.EffectiveAbelianVarieties.HermiteReduction.NullEqForm

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Complex Arithmetic.AbelianHeights QExpansionSystems

theorem onePosFactorial : IsRightCondition_2 := by
  intro g
  obtain ⟨N, hN⟩ := nullEqForm g one_pos
  refine ⟨4 * (N + factorialInProof g + 1), by positivity, fun M hM hd => ?_⟩
  have h₄ : 4 ∣ M := (dvd_mul_right _ _).trans hd
  have le := Nat.le_of_dvd hM hd
  have hL : factorialInProof g ≤ M := by omega
  refine ⟨fun f => ?_, fun f => ?_, fun f => ?_⟩
  · by_cases h : ∀ i, ¬ (f i).isRight
    · exact ⟨Polynomial.X, Polynomial.monic_X, fun P _ => by simp [detEqZero_3 h]⟩
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact detGt_5 hL h₄ f id (by omega) (Finset.card_ne_zero.2 ⟨i, by simpa using hi⟩) rfl
        fun s c d P Q k => by rw [mul_add 4, ← mul_assoc 4 2]; exact k.detEqUniv f
  · exact detGt_5 hL h₄ (fun i => .inr (f i)) (fun t => .inl (t.elim (.inl true) .inr)) (k := 2)
      (m := g + 1) (by omega) (by omega) (by simp) fun s c d P Q k => k.detLogIff f
  · obtain ⟨S, _, X, h₁, -, s, n, hn, h₂⟩ :=
      hN M (by omega) (even_iff_two_dvd.2 ((show 2 ∣ 4 by norm_num).trans h₄))
    rcases Set.eq_empty_or_nonempty {τ : Matrix (Fin g) (Fin g) ℂ | SiegelImpl τ} with e | ⟨Ω, h₀⟩
    · exact ⟨1, Polynomial.monic_one, fun P hP => absurd hP (Set.eq_empty_iff_forall_notMem.1 e P.1)⟩
    obtain ⟨χ, hχ, ne⟩ := intermediateFieldNeZero addCommInProof neIffEvenTwo hM.ne' h₄ h₀
    obtain ⟨ξ, hξ, e, -⟩ := h₂ Ω h₀
    refine PolynomialMvPolynomialCondition_11.mvPolynomialToRingHom hn four_ne_zero ((X.domainGtForm_2 (by unfold arithmeticAbelianHeights_2; omega) (h₁ χ hχ)
      (by positivity) s ⟨ξ, hξ, fun c => ?_⟩ f).transfer MvPolynomial.X fun ⟨τ, c⟩ hτ => ?_)
    · rw [e, mulIdentity_20 h₀.1]
      exact mul_ne_zero (exp_ne_zero _) (ne c)
    · obtain ⟨ξ, hξ, e, e'⟩ := h₂ τ hτ
      exact ⟨(ξ, c), hξ, by simp only [e']; ring, fun i => by simp only [e, MvPolynomial.aeval_X]⟩

end ExplicitAbelianVarieties

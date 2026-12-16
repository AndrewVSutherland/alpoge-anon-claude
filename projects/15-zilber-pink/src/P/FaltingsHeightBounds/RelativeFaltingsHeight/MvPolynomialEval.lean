module
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.ArithmeticAbelianHeightsCondition2

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial Filter Topology

private theorem addGt_180 {g M : ℕ} {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ)
    (hθ : ∀ (c : CharZeroDerivationRankGermData g M) (z w : Fin g → ℂ),
      Differentiable ℂ fun t : ℂ => expInProof_2 M τ (z + t • w) c)
    (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) (z w : Fin g → ℂ) :
    Differentiable ℂ fun t : ℂ =>
      MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
        (fun c z => expInProof_2 M τ z c) P (z + t • w) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
    exact differentiable_const _
  | add p q hp hq =>
    simp only [map_add, Pi.add_apply]
    exact hp.add hq
  | mul_X p n hp =>
    simp only [map_mul, Pi.mul_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    exact hp.mul (hθ n z w)

public theorem mvPolynomialEval_20 : ArithmeticAbelianHeightsCondition_160 := by
  intro hθ g M L _ i τ hτ
  set φ := MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
    (fun c z => expInProof_2 M τ z c) with hφ
  have hLogBound_36 : ∀ (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) (z w : Fin g → ℂ),
      Differentiable ℂ fun t : ℂ => φ P (z + t • w) :=
    addGt_180 i τ (fun c z w => hθ g M τ hτ c z w)
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial (CharZeroDerivationRankGermData g M) L) ∈ idealMvPolynomial_3 L i τ M := by
      rw [htop]; exact Submodule.mem_top
    have h2 : φ 1 = 0 := RingHom.mem_ker.mp h1
    have h3 := congrFun h2 0
    simp at h3
  · intro P Q hPQ
    have hPQ' : φ P * φ Q = 0 := by
      rw [← map_mul]; exact RingHom.mem_ker.mp hPQ
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨hP, hQ⟩ := hcon
    have hP' : φ P ≠ 0 := fun h => hP (RingHom.mem_ker.mpr h)
    have hQ' : φ Q ≠ 0 := fun h => hQ (RingHom.mem_ker.mpr h)
    obtain ⟨z₀, hz₀⟩ := Function.ne_iff.mp hP'
    obtain ⟨z₁, hz₁⟩ := Function.ne_iff.mp hQ'
    set p : ℂ → ℂ := fun t => φ P (z₀ + t • (z₁ - z₀)) with hp
    set q : ℂ → ℂ := fun t => φ Q (z₀ + t • (z₁ - z₀)) with hq
    have hpd : Differentiable ℂ p := hLogBound_36 P z₀ (z₁ - z₀)
    have hNatDegreeStrictBound : Differentiable ℂ q := hLogBound_36 Q z₀ (z₁ - z₀)
    have hp0 : p 0 ≠ 0 := by simpa [hp] using hz₀
    have hq1Impl : q 1 ≠ 0 := by simpa [hq] using hz₁
    have hpq : ∀ t, p t * q t = 0 := fun t => by
      have := congrFun hPQ' (z₀ + t • (z₁ - z₀))
      simpa [hp, hq] using this
    have valuationAlgebraMap_5 : ∀ᶠ t in 𝓝 (0 : ℂ), p t ≠ 0 :=
      hpd.continuous.continuousAt.eventually_ne hp0
    have hQIdentity_2 : q =ᶠ[𝓝 (0 : ℂ)] 0 := by
      filter_upwards [valuationAlgebraMap_5] with t ht
      exact (mul_eq_zero.mp (hpq t)).resolve_left ht
    have han : AnalyticOnNhd ℂ q Set.univ := fun t _ => hNatDegreeStrictBound.analyticAt t
    have hzeroImpl := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ 0) hQIdentity_2
    exact hq1Impl (hzeroImpl (Set.mem_univ 1))

end Arithmetic.AbelianHeights

module
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial Filter Topology

private theorem analyticOnNhdMvPolynomial {g : ℕ} {ι : Type} (v : ι → (Fin g → ℂ) → ℂ)
    (hvImpl : ∀ c, AnalyticOnNhd ℂ (v c) Set.univ) (P : MvPolynomial ι ℂ) :
    AnalyticOnNhd ℂ
      (MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ)) v P)
      Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.eval₂Hom_C]
    exact analyticOnNhd_const
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p c hp =>
    rw [map_mul, MvPolynomial.eval₂Hom_X']
    exact hp.mul (hvImpl c)

private theorem ringHomKer_28 {g : ℕ} {ι : Type} (v : ι → (Fin g → ℂ) → ℂ)
    (hvImpl : ∀ c, AnalyticOnNhd ℂ (v c) Set.univ) :
    (RingHom.ker (MvPolynomial.eval₂Hom
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ)) v)).IsPrime := by
  set φ := MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ)) v
  refine (Ideal.isPrime_iff).2 ⟨RingHom.ker_ne_top φ, ?_⟩
  intro P Q hPQ
  rw [RingHom.mem_ker, map_mul] at hPQ
  by_contra hNeInProof
  rw [not_or, RingHom.mem_ker, RingHom.mem_ker] at hNeInProof
  obtain ⟨hP, hQ⟩ := hNeInProof
  obtain ⟨z₁, hz₁⟩ : ∃ z, φ P z ≠ 0 := Function.ne_iff.1 hP
  have setInProof_2 := analyticOnNhdMvPolynomial v hvImpl P
  have aevalInProof_86 := analyticOnNhdMvPolynomial v hvImpl Q
  have valuationAlgebraMap_5 : ∀ᶠ z in 𝓝 z₁, φ P z ≠ 0 :=
    (setInProof_2 z₁ (Set.mem_univ _)).continuousAt.eventually_ne hz₁
  have hConstRingHom : φ Q =ᶠ[𝓝 z₁] 0 := by
    filter_upwards [valuationAlgebraMap_5] with z hz
    have h0 : φ P z * φ Q z = 0 := congrFun hPQ z
    exact (mul_eq_zero.1 h0).resolve_left hz
  have hallImpl := aevalInProof_86.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ z₁) hConstRingHom
  exact hQ (funext fun z => hallImpl (Set.mem_univ z))

theorem analyticOnNhdConst : ArithmeticAbelianHeightsCondition_186 := by
  intro hθ g M τ σ ε hτ
  refine ringHomKer_28 _ fun c => ?_
  exact (analyticOnNhd_const.mul (hθ g M τ hτ (σ c)))

end Arithmetic.AbelianHeights

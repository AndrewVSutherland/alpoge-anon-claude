module
public import P.DiophantineApplications.LocalHeightEstimates.LiftConditionCondition

noncomputable section
namespace Corollaries.Curves

open MvPolynomial Arithmetic.V

private lemma isHomogeneousInProof_26 {F L A : Type} [Field F] [Field L] (z : PointImpl L F)
    {H : MvPolynomial A L} {n : ℕ} (hH : H.IsHomogeneous n) : (onePointZMod_6 z H).IsHomogeneous n := by
  unfold onePointZMod_6
  refine IsHomogeneous.sum _ _ _ fun β hβ => isHomogeneous_monomial _ ?_
  have h := hH (mem_support_iff.1 hβ)
  rw [Finsupp.degree_eq_weight_one]
  exact h

private lemma hIdentity_15 {F A : Type} [Field F] (H : MvPolynomial A F) :
    aeval (fun a => X a + C ((0 : A → F) a)) H = H := by
  simp only [Pi.zero_apply, map_zero, add_zero]
  exact aeval_X_left_apply H

public theorem factorialIsHomogeneous : CorollariesCurvesCondition_10 := by
  classical
  intro hT G hNo F K _ _ _ _ 𝓑 P₀ y g D₀ H q P z hS hq hN hz hFactorialIdentity
  set D₁ := G (g + D₀)
  have hdegImpl : ∀ e D, D₀ ≤ D → D ≤ D₁ →
      (onePointZMod_6 z (mvPolynomialCardCarrier P e D) ^ (D₁.factorial ^ 2 / D ^ 2)).IsHomogeneous
        (D₁.factorial ^ 2) := by
    intro e D hD hD'
    have hpos : 0 < D := lt_of_lt_of_le hFactorialIdentity hD
    have hdvd : D ^ 2 ∣ D₁.factorial ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_factorial hpos hD') 2
    have hH := isHomogeneousInProof_26 z ((hT F K 𝓑 Empty P).2 e D).1
    have hp := hH.pow (D₁.factorial ^ 2 / D ^ 2)
    rwa [Nat.mul_div_cancel' hdvd] at hp
  refine ⟨?_, ?_, ?_⟩
  · intro R hR
    obtain ⟨⟨e, D⟩, hp, rfl⟩ := Finset.mem_image.1 hR
    obtain ⟨-, hD⟩ := Finset.mem_product.1 hp
    obtain ⟨hD, hD'⟩ := Finset.mem_Icc.1 hD
    exact hdegImpl e D hD hD'
  · intro R _ w hw
    rw [Submodule.mem_bot] at hw
    subst hw
    exact hIdentity_15 R
  · intro v hvImpl
    have h0 : v = 0 := by
      refine hNo F K 𝓑 P₀ y g D₀ H q P z hS hq hN hz v fun e he D hD hD' => ?_
      have h1 := hvImpl _ (Finset.mem_image.2 ⟨(e, D), Finset.mem_product.2
        ⟨Finset.mem_range.2 (Nat.lt_succ_of_le he), Finset.mem_Icc.2 ⟨hD, hD'⟩⟩, rfl⟩)
      rw [map_pow] at h1
      exact pow_eq_zero_iff'.1 h1 |>.1
    rw [h0]
    exact Submodule.zero_mem _

end Corollaries.Curves

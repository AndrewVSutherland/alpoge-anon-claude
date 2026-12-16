import P.TranscendenceValuations.ComputableDegreeBounds.PreIrreducible
import P.TranscendenceValuations.ComputableDegreeBounds.Val2

set_option autoImplicit false
namespace UniformPoints.ToRatAlgHomCompElimTheory
open MvPolynomial
theorem elimDistinct {K L : Type} [Field K] [Field L] (φ : K →+* L) {m C N s r : ℕ} {κ : Fin C → K} {ξ : Fin N → K} {η : Fin s ⊕ Fin r → K} {f : Option (Fin r) → K} (h : filterInProof_5 m κ ξ η f) :
    filterInProof_5 m (φ ∘ κ) (φ ∘ ξ) (φ ∘ η) (φ ∘ f) := ⟨h.1, h.2.1, (map_ne_zero φ).2 h.2.2.1, fun o => ⟨(Sum.comp_elim φ κ (η ∘ .inr)).subst (motive := fun y => SmoothHypersurfaces.EffectiveFormImpl.AlgImpl C y (φ (η o))) (vanishingIdealIff φ (h.2.2.2.1 o).1),
      (Sum.comp_elim φ κ ξ).subst (motive := fun y => SmoothHypersurfaces.EffectiveFormImpl.ValCondition C y (φ (η o))) (isHomogeneousEqEval φ (h.2.2.2.1 o).2)⟩, fun o => (Sum.comp_elim φ κ η).subst (motive := fun y => SmoothHypersurfaces.EffectiveFormImpl.ValCondition C y (φ (f o))) (isHomogeneousEqEval φ (h.2.2.2.2 o))⟩
theorem snd (uniformPoints_66 : UniformPoints.ComputableIntermediateFieldCondition) (mvPolynomialEqAeval_2 : UniformPoints.SubringCharZeroCondition_3) (lq : UniformPoints.ComputableLangCondition) (uniformPoints_16 : UniformPoints.AddSubgroupPreCondition) (aMemE : UniformPoints.AlgebraMapAlgCondition) (uniformPoints_28 : UniformPoints.AdjoinRangeCondition_7) : UniformPoints.InlIdentityUnivCondition := fun qs => by
  obtain ⟨E, subalgebraMatrixOfReal, lq⟩ := lq
  obtain ⟨R, kl⟩ := uniformPoints_66 E subalgebraMatrixOfReal
  refine (qs E R kl).imp fun c h => ⟨h.1, fun σ k _ _ _ K L _ _ _ _ j m C N s r κ ξ η f ⟨φ⟩ l uniformPointsSucc Ω _ _ ρ e p g => ?_⟩
  let χ : K →+* ℂ := φ.comp j
  let ψ : k →+* ℂ := χ.comp (algebraMap k K)
  have hValueEqZero_31 : ψ = φ.comp (algebraMap k L) := RingHom.ext fun a => congrArg φ (j.commutes a)
  have H : filterInProof_5 m (ψ ∘ κ) (φ ∘ ξ) (χ ∘ η) (χ ∘ f) := by
    rw [hValueEqZero_31]
    exact elimDistinct φ uniformPointsSucc.2.2.2.1
  obtain ⟨n, ln, o⟩ := h.2 σ m C N s r _ (ψ ∘ ρ ∘ e) _ _ _ H l
  have eyImpl : Sum.elim (ψ ∘ κ) (pre (ψ ∘ ρ ∘ e) n) = ψ ∘ Sum.elim κ (pre (ρ ∘ e) n) := (Sum.comp_elim ψ κ (pre (ρ ∘ e) n)).symm
  have epImpl : ∀ i, mvPolynomialEqAeval N (ψ ∘ κ) (ψ ∘ ρ ∘ e) i = ψ ∘ mvPolynomialEqAeval N κ (ρ ∘ e) i := fun i => funext fun _ => by simp only [mvPolynomialEqAeval, Function.comp, map_sum, map_mul]
  have cf := (aMemE k K χ _ (Sum.elim κ (pre (ρ ∘ e) n))).2
  have e0 := fun x Q => evalIffAeval_2 (ι := Fin N) ψ (ψ := ψ) (RingHom.comp_id ψ).symm x Q
  simp only [PostCarrier, eyImpl, epImpl] at o
  obtain ⟨A, a, b, o⟩ | ⟨u, o⟩ | ⟨P, b, o⟩ | ⟨b, -, a, o⟩ := o
  · obtain ⟨Q, -, rfl⟩ := (cf _).1 n A b
    refine (a ?_).elim
    rw [uniformPointsSucc.2.2.1.eq_zero_of_aeval_eq_zero Q ((evalIffAeval_2 χ rfl _ Q).1 ((congrArg (eval · _) (funext fun i => map_div₀ χ _ _)).trans o)), map_zero]
  · exact (uniformPointsSucc.2.2.2.2 u (uniformPoints_28 k K χ _ _ s r η n m (f u) uniformPointsSucc.1 uniformPointsSucc.2.1 o)).elim
  · obtain ⟨Q, d, rfl⟩ := (cf _).1 n P b
    obtain ⟨a, i, -, o⟩ | ⟨a, o⟩ := o
    · exact (o ((e0 _ Q).2 (g i ((evalIffAeval_2 φ hValueEqZero_31 ξ Q).1 a)))).elim
    · exact ⟨n, ln, Q, fun z => a ((evalIffAeval_2 φ hValueEqZero_31 ξ Q).2 z), d, fun i w => (e0 _ Q).1 (o i w)⟩
  · rw [((kl.2 b).1 n).resolve_left a] at o
    exact ((uniformPoints_16 E Ω ℂ (ψ.comp ρ) e).1 b n o (mvPolynomialEqAeval_2 E Ω ℚ (fun S => (p S).map fun f => f.toRingHom.toRatAlgHom) lq)).elim
end UniformPoints.ToRatAlgHomCompElimTheory

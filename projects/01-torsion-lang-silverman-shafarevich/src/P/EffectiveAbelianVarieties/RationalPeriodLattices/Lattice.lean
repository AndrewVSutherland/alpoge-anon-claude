import P.EffectiveAbelianVarieties.RationalPeriodLattices.MvPolynomialDistinct
import P.EffectiveAbelianVarieties.RationalPeriodLattices.VectorLattice

namespace ExplicitAbelianVarieties.ThetaHeights.SubmoduleEvenCondition

open ThetaCharacteristics.K ChartsAndUniformization Matrix

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {e : V (Fin g) →ₗ[ℝ] V (Fin g)}

theorem symIdentity_47 (he : MatrixLinearAdjointSymData Ω e) (a b : V (Fin g)) :
    sym (a - e a) (b - e b) + sym (e a) (e b) = sym a b := by
  have h₁ : sym (e a) (e b) = sym a (e b) := by rw [he.adjoint, he.idempotent]
  have h₂ : sym (e a) b = sym a (e b) := he.adjoint a b
  simp only [sym, Prod.fst_sub, Prod.snd_sub, sub_dotProduct, dotProduct_sub] at h₁ h₂ ⊢
  linarith

theorem latticeInProof_7 (mvPowerSeriesPderiv : subringMvPolynomial Ω) (he : MatrixLinearAdjointSymData Ω e) {L : AddSubgroup (ZmultiplesCarrier (Fin g))}
    {F₁ F₂ : V (Fin g) → ℂ} (c : ℕ) (h₁ : ActionCondition Ω (submoduleInProof_19 (Fin g)) (2 ^ 2) F₁)
    (h₂ : ActionCondition Ω (submoduleInProof_19 (Fin g)) (2 ^ 2) F₂)
    (int : ∀ l ∈ L, (∃ m, (c : ℝ) • (existsEncArr l - e (existsEncArr l)) = weierstrassPIdentity m) ∧ ∃ m, (c : ℝ) • e (existsEncArr l) = weierstrassPIdentity m) :
    ActionCondition Ω L ((2 * c) ^ 2) fun x => F₁ ((c : ℝ) • (x - e x)) * F₂ ((c : ℝ) • e x) := by
  obtain ⟨N, hN⟩ := he.linear
  obtain ⟨N', hN'⟩ := he.fromBlocksIdentity_5.linear
  have scale (a b : V (Fin g)) : ((2 ^ 2 : ℕ) : ℝ) * sym ((c : ℝ) • (a - e a)) ((c : ℝ) • (b - e b)) +
      ((2 ^ 2 : ℕ) : ℝ) * sym ((c : ℝ) • e a) ((c : ℝ) • e b) = (((2 * c) ^ 2 : ℕ) : ℝ) * sym a b := by
    rw [SpanBoundArithmeticActionCondition.symIdentity, SpanBoundArithmeticActionCondition.symIdentity_3, SpanBoundArithmeticActionCondition.symIdentity, SpanBoundArithmeticActionCondition.symIdentity_3, ← symIdentity_47 he a b]
    push_cast
    ring
  refine ⟨?_, fun l hl => funext fun x => ?_⟩
  · have := OpensDifferentiableAtToMulData.inlMemInr mvPowerSeriesPderiv (α := Fin 2) (W := fun _ => Ω) (fun _ => mvPowerSeriesPderiv) (l := fun _ => (c : ℝ) ^ 2 * ((2 ^ 2 : ℕ) : ℝ))
      (G := ![fun y => F₁ ((c : ℝ) • y), fun y => F₂ ((c : ℝ) • y)])
      (Fin.forall_fin_two.2 ⟨powGt_3 h₁.1 _, powGt_3 h₂.1 _⟩) ![LinearMap.id - e, e] ![N', N]
      (Fin.forall_fin_two.2 ⟨hN', hN⟩) (k := (((2 * c) ^ 2 : ℕ) : ℝ)) (fun a b => by
        rw [Fin.sum_univ_two, ← scale]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.sub_apply, LinearMap.id_apply,
          SpanBoundArithmeticActionCondition.symIdentity, SpanBoundArithmeticActionCondition.symIdentity_3]
        ring)
    convert this using 1
    funext x
    simp [Fin.prod_univ_two]
  · obtain ⟨⟨m₁, hm₁⟩, m₂, hm₂⟩ := int l hl
    have e₁ := congrFun (h₁.2 _ (submoduleMembership_12 m₁)) ((c : ℝ) • (x - e x))
    have e₂ := congrFun (h₂.2 _ (submoduleMembership_12 m₂)) ((c : ℝ) • e x)
    simp only [algebraicIndependentEqZero, zmultiplesCarrierIdentity] at e₁ e₂ ⊢
    have s₁ : (c : ℝ) • (x + existsEncArr l - e (x + existsEncArr l)) = (c : ℝ) • (x - e x) + weierstrassPIdentity m₁ := by
      rw [← hm₁, map_add, ← smul_add]
      congr 1
      abel
    have s₂ : (c : ℝ) • e (x + existsEncArr l) = (c : ℝ) • e x + weierstrassPIdentity m₂ := by rw [← hm₂, map_add, smul_add]
    have hex : ex (((((2 * c) ^ 2 : ℕ) : ℝ) : ℂ) * (sym (existsEncArr l) x : ℂ)) =
        ex ((((2 ^ 2 : ℕ) : ℝ) : ℂ) * (sym (weierstrassPIdentity m₁) ((c : ℝ) • (x - e x)) : ℂ)) *
          ex ((((2 ^ 2 : ℕ) : ℝ) : ℂ) * (sym (weierstrassPIdentity m₂) ((c : ℝ) • e x) : ℂ)) := by
      rw [← SpanBoundArithmeticActionCondition.addEqMul, ← hm₁, ← hm₂]
      congr 1
      exact_mod_cast (scale (existsEncArr l) x).symm
    rw [s₁, s₂, ← e₁, ← e₂, hex]
    ring

end ExplicitAbelianVarieties.ThetaHeights.SubmoduleEvenCondition

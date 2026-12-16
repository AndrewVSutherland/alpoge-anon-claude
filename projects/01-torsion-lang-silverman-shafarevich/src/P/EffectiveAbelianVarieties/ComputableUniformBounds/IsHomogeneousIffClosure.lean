import P.EffectiveAbelianVarieties.ThetaValueIntegrality.Trans
import P.EffectiveAbelianVarieties.ComputableUniformBounds.IsHomogeneousNeZero
import P.EffectiveAbelianVarieties.ComputableUniformBounds.SubmatrixNeZero
import P.EffectiveAbelianVarieties.ComputableUniformBounds.LeftNeZeroOfMulRightNeZeroOfMul
import P.EffectiveAbelianVarieties.ComplexUniformization.VanishingIdealEqIdeal

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K MvPolynomial

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : UniformlyEncardCondition g k C Γ}
  {F F' F'' G G' : V (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → V (Fin g) → ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

private theorem AddSubgroupDifferentiableData.qEqZero [Fintype ι] (h : AddSubgroupDifferentiableData f Λ) (hp : ModelTranscendentalCondition.MvPolynomialIsHomogeneousCondition_12 f) :
    ∃ e : Option (Fin g) → ι, ∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n, Q.IsHomogeneous n →
      (∀ z, eval (f z ∘ e) Q = 0) → Q = 0 := by
  refine ModelTranscendentalCondition.qEqZero (fun z => Matrix.of fun b j => j.elim (f z b) fun i => fderiv ℂ f z (Pi.single i 1) b) hp
    (fun n Q hQ Q₀ z j => ?_) fun z => submatrixNeZero fun v hvImpl => ?_
  · obtain _ | i := j
    · have e := hasDerivAtGtMvPolynomial (x := fun s : ℝ => (1 + s : ℂ) • f z) (x' := f z) (t := 0)
        (fun b => by simpa using ((Complex.ofRealCLM.hasDerivAt (x := 0)).const_add 1).mul_const (f z b)) Q
      simp only [mvPolynomialIdentity_5 hQ, Q₀, mul_zero] at e
      simpa using e.unique (hasDerivAt_const _ _)
    · have d := hasDerivAtGtFderiv_2 h.differentiable z 0 (Pi.single i 1)
      rw [← Complex.ofReal_zero] at d
      have e := hasDerivAtGtMvPolynomial (fun b => (hasDerivAt_pi.1 d b).comp_ofReal) Q
      simp only [Q₀] at e
      simpa using e.unique (hasDerivAt_const _ _)
  · have hb : v none • f z + fderiv ℂ f z (fun i => v (some i)) = 0 := by
      rw [← hvImpl, ← Finset.univ_sum_single fun i => v (some i), map_sum]
      funext b
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, Matrix.of_apply, Option.elim, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mul_comm (f z b)]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [← mul_one (v (some i)), ← smul_eq_mul, Pi.single_smul, map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        mul_one, mul_comm]
    have h1 := h.matrixIsSymm z _ (-v none) (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hb)
    rw [h1, map_zero, add_zero] at hb
    funext j
    obtain _ | i := j
    · exact (smul_eq_zero.1 hb).resolve_right (h.ne_zero z)
    · exact congrFun h1 i

private theorem UniformlyEncardCondition.IdealMvPolynomialCutMoveData.evalIff_25 [Fintype ι] (h : X.IdealMvPolynomialCutMoveData ψ f Λ) {κ : Type}
    (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) {Q : MvPolynomial κ ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n) :
    (∀ z, eval (L (f z)) Q = 0) ↔ ∀ x, eval (L fun i => ψ i x) Q = 0 := by
  obtain ⟨P, hP⟩ := X.pNeEval.algebraMapEqAeval
  have e : ∀ a, eval (L (f (P a))) Q = 0 ↔ eval (L fun i => ψ i (16 • a)) Q = 0 := fun a => by
    obtain ⟨c, c₀, hc⟩ := h.value a
    rw [hP, hc, map_smul, mvPolynomialIdentity_5 hQ, mul_eq_zero_iff_left (pow_ne_zero n c₀)]
  refine ⟨fun H x => ?_, fun H z => ?_⟩
  · have := (e ((16 : ℝ)⁻¹ • x)).1 (H _)
    rwa [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, smul_inv_smul₀ (by norm_num)] at this
  · obtain ⟨a, rfl⟩ := P.surjective z
    exact (e a).2 (H _)

private theorem UniformlyEncardCondition.IsThetaGenEvalIdentityActionData.formInProof [Fintype ι] (s : X.IsThetaGenEvalIdentityActionData ψ) {κ : Type} (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ))
    {Q : MvPolynomial κ ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n) :
    WittVectorMvPolynomialCondition (16 * k) X.Ω n fun x => eval (L fun i => ψ i x) Q := by
  classical
  refine WittVectorMvPolynomialCondition.eval (w := 1) (fun v => ?_) hQ
  have e : (fun x => L (fun i => ψ i x) v) = ∑ i, (fun _ => L (fun j => if i = j then 1 else 0) v) * ψ i := by
    funext x
    rw [LinearMap.pi_apply_eq_sum_univ]
    simp [mul_comm]
  rw [e]
  exact Finset.sum_induction _ _ (fun _ _ => WittVectorMvPolynomialCondition.add) WittVectorMvPolynomialCondition.aevalIff fun i _ =>
    (WittVectorMvPolynomialCondition.const _).mul (s.isTheta i).formInProof

theorem UniformlyEncardCondition.IdealMvPolynomialCutMoveData.isHomogeneousIffClosure [Fintype ι] (h : X.IdealMvPolynomialCutMoveData ψ f Λ) (s : X.IsThetaGenEvalIdentityActionData ψ) {y : ι → ℂ} (y₀ : y ≠ 0)
    (off : ∀ z (c : ℂ), y ≠ c • f z) : ∃ Q : MvPolynomial ι ℂ, Q.IsHomogeneous (denseInProof g (16 * k)) ∧
      (∀ x, eval (fun i => ψ i x) Q = 0) ∧ eval y Q ≠ 0 := by
  have N₀ : 16 * k ≠ 0 := mul_ne_zero (by norm_num) X.ne_zero
  have hN : Even (16 * k) := Even.mul_right (by norm_num) k
  have T : ComplexTori.T.NormedAddCommGroupNormedSpaceAddData (RingHom.id ℂ) Λ f := ⟨h.embeds.differentiable, h.embeds.ne_zero, h.embeds.fibre,
    h.embeds.matrixIsSymm, h.embeds.compact, fun z _ _ _ => ⟨1, f z, (one_smul _ _).symm⟩⟩
  obtain ⟨P, d, hP, zero, ne⟩ : ∃ (P : MvPolynomial ι ℂ) (d : ℕ), P.IsHomogeneous d ∧ (∀ z, eval (f z) P = 0) ∧
      eval y P ≠ 0 := by
    by_contra! H
    obtain ⟨z, c, hz⟩ := T.nontrivialTensorProduct y₀ H
    exact off z c hz
  obtain ⟨e, free⟩ := h.embeds.qEqZero fun τ _ H hH => by
    have := Fintype.ofFinite τ
    choose n hn using fun t => (hH t).1
    have hHImpl : (∏ t, H t).IsHomogeneous (∑ t, n t) := IsHomogeneous.prod _ _ _ fun t _ => hn t
    obtain ⟨x, hx⟩ := Function.ne_iff.1 (WittVectorMvPolynomialCondition.prodNeZero X.pNeEval Finset.univ
      (fun t _ => s.formInProof LinearMap.id (hn t)) fun t _ => Function.ne_iff.2
        (not_forall.1 fun H₀ => not_forall.2 (hH t).2 ((h.evalIff_25 LinearMap.id (hn t)).2 H₀)))
    obtain ⟨z, hz⟩ := not_forall.1 fun H₀ => hx (by simpa using (h.evalIff_25 LinearMap.id hHImpl).1 H₀ x)
    rw [map_prod] at hz
    exact ⟨z, fun t => Finset.prod_ne_zero_iff.1 hz t (Finset.mem_univ t)⟩
  obtain ⟨Q, hQ, Q₀, Q₁⟩ := isHomogeneousNeZero (p := f) (r := denseInProof g (16 * k)) 0 (fun Q Q' H => by
    by_contra! H'
    obtain ⟨z, _, c, _, _, hz⟩ := T.vanishingIdealEqIdeal H'.1 H'.2
    exact hz (H z c)) free (fun L => by
    obtain ⟨R, hR, hi⟩ := ModelTranscendentalCondition.existsMvPolynomialIsHomogeneous (κ := Option (Fin g)) (((g + 1) * (16 * k) ^ 2) ^ g)
    rw [Fintype.card_option, Fintype.card_fin] at hR
    obtain ⟨Q, Q₀, hQ, Q₁⟩ := ModelTranscendentalCondition.qNeIsHomogeneous (fun x => L fun i => ψ i x) hR hi fun hi => by
      have e := WittVectorMvPolynomialCondition.finrankLeNcard X.pNeEval hN N₀ (by positivity) (fun u => s.formInProof L (hR u)) hi
      rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin, mul_right_comm,
        mul_pow _ (_ ^ g), ← pow_succ'] at e
      exact e.not_gt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) g.succ_ne_zero)
    exact ⟨Q, Q₀, hQ, (h.evalIff_25 L hQ).2 Q₁⟩) hP zero ne
  exact ⟨Q, hQ, (h.evalIff_25 LinearMap.id hQ).1 Q₀, Q₁⟩

end ExplicitAbelianVarieties

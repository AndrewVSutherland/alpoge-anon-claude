import P.EffectiveAbelianVarieties.AlgebraicTorsionValues.AckCondition
import P.EffectiveAbelianVarieties.AlgebraicTorsionValues.All
set_option autoImplicit false

namespace CanonicalHeights.P.TorFiniteLengthLeTheory
open CanonicalHeights.P.DimFinrankCondition

theorem move {g : ℕ} {I J G T : Type} [Fintype I] [Fintype J] [AddCommGroup G] [AddCommGroup T] {e : Q →+* ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
    {u : AddSubgroup ((Fin g → ℂ) × G)} {H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → I → ℂ} {y : G → I → Q} (f : BaseBaseInjAckData e Λ u H ϑ y)
    (θ : G ≃+ T) (σ : I ≃ J) (x : T → J → Q) (p : ∀ P, IdealIndRenameBindData (y P) (x (θ P) ∘ σ)) :
    ∃ u', BaseBaseInjAckData e Λ u' H (fun z => ϑ z ∘ σ.symm) x := by
  obtain ⟨u', m⟩ : ∃ u' : AddSubgroup ((Fin g → ℂ) × T), ∀ z a, (z, a) ∈ u' ↔ (z, θ.symm a) ∈ u :=
    ⟨u.comap ((AddMonoidHom.id _).prodMap θ.symm.toAddMonoidHom), fun _ _ => Iff.rfl⟩
  have k : ∀ z, (∃ a, (z, a) ∈ u) → ∃ a, (z, a) ∈ u' := fun z ⟨a, h⟩ => ⟨θ a, (m _ _).2 (by rwa [θ.symm_apply_apply])⟩
  refine ⟨u', ⟨f.base.weierstrassPIdentity, f.base.continuousLinearMapProj, fun a => (f.base.gEqInl _).imp fun z h => (m z a).2 h, ⟨fun z => ?_, fun a h => ?_⟩,
      fun z n n0 h => k z (f.base.tor z n n0 h)⟩,
    ⟨f.aevalMemSubmodule_2.wIdentity_2, differentiable_pi.2 fun j => differentiable_pi.1 f.aevalMemSubmodule_2.diff (σ.symm j),
      fun l hl => (f.aevalMemSubmodule_2.mapsToIdentity l hl).imp fun χ h => ⟨h.1, fun z => funext fun j => congrFun (h.2 z) (σ.symm j)⟩⟩,
    fun z h => f.ne z (pNeNatDegree_2 σ h), fun z a h => ?_, fun z w c h => f.inj z w c (pNeNatDegree_2 σ h), fun z c η h => k z (f.all z c _ (all e σ h))⟩
  · rw [m, map_zero]
    exact f.base.ker.1 z
  · exact θ.symm.map_eq_zero_iff.1 (f.base.ker.2 _ ((m _ _).1 h))
  · obtain ⟨κ, hκ⟩ := f.val z _ ((m _ _).1 h)
    obtain ⟨c, -, hc⟩ := p (θ.symm a)
    rw [θ.apply_symm_apply] at hc
    exact ⟨_, val e σ hκ hc⟩

theorem existsArithmeticAbelianHeights (mod : CharZeroCardCondition) (overSpec : FiniteDimensionalFinrankCondition) (vr : NumberFieldSubalgebraCondition_5) (canonicalHeights_15 : ElimInrEmbeddingCondition) {ι T D : Type} [Fintype ι] [AddCommGroup T] [AddCommGroup D] {k : intermediateFieldAlgebraicNumbers_2} [NumberField k]
    {R β : ℕ} {x : T → ι → Q} {ξ : D → ι → Q} {τ : D →+ T} (M : FiniteDimensionalCardInjAckData k R β x ξ τ) (e : Q →+* ℂ) :
    ∃ (A : Arithmetic.AbelianHeights.AbelianVariety k) (_ : Embedding A (Fintype.card ι)) (θ : MatrixMvPolynomialMatrixZeroLocus A ≃+ T), (∀ a, subringMvPolynomial_3 k (x a) → ∃ P, θ (up A P) = a) ∧
      ∃ (Λ : AddSubgroup (Fin A.dim → ℂ)) (u H ϑ : _), BaseBaseInjAckData e Λ u H ϑ x := by
  obtain ⟨L, G, q, -⟩ := mod ι T D k R β x ξ τ M
  obtain ⟨A, c, θ, σ, h1, h2, -⟩ := vr k ι T x L q.expIdentity q.subalgebraInProof_26 M.inj (fun y y0Impl h => M.cut y y0Impl fun p hp => by
    obtain ⟨P, hP⟩ := natDegreeIdentity p
    have := hP 1 y
    rw [one_smul, one_pow, one_mul] at this
    exact this.symm.trans (h P fun a c => (hP c _).trans (mul_eq_zero_of_right _ (hp a)))) M.mNePolynomial.vanishingIdealEqIdeal fun γ a =>
      (overSpec ι T D k R β x ξ τ M γ.toRingEquiv fun z m => γ.commutes ⟨z, m⟩).elim fun ρ h => ⟨ρ a, h a⟩
  obtain ⟨y, Ω, j, Λ, u, E⟩ := canonicalHeights_15 k A _ c e
  obtain ⟨H, ϑ, t1, -, t2, t3Impl, univPiFinset, ltOfLeOfNeSubAddCancel⟩ := E.polynomialMvPolynomial
  obtain ⟨u', f⟩ := move ⟨E.base, t1, t2, t3Impl, univPiFinset, ltOfLeOfNeSubAddCancel⟩ θ σ x (h1 y E.isTranscendenceBasisEqTrdeg)
  exact ⟨A, c, θ, h2, Λ, u', H, _, f⟩

end CanonicalHeights.P.TorFiniteLengthLeTheory

theorem CanonicalHeights.P.valuationIdentity_10 (mod : CanonicalHeights.CharZeroCardCondition) (overSpec : CanonicalHeights.FiniteDimensionalFinrankCondition) (vr : CanonicalHeights.NumberFieldSubalgebraCondition_5) (canonicalHeights_15 : CanonicalHeights.ElimInrEmbeddingCondition) : CanonicalHeights.NumberFieldValuationSubringCondition := by
  intro ι T D _ _ _ k R β x ξ τ M e
  have : NumberField k := @NumberField.mk k _ _ M.fd
  obtain ⟨A, -, -, -, h⟩ := CanonicalHeights.P.TorFiniteLengthLeTheory.existsArithmeticAbelianHeights mod overSpec vr canonicalHeights_15 M e
  exact ⟨_, h⟩

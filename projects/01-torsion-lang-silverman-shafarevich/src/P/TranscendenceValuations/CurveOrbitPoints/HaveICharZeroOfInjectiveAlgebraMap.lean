import P.TranscendenceValuations.CurveOrbitPoints.AMemB
import P.TranscendenceValuations.CurveOrbitPoints.StarRingEndEqPadicAlgCl
import P.TranscendenceValuations.CurveOrbitPoints.BindEqAdd
import P.TranscendenceValuations.CurveOrbitPoints.SubmoduleInProof22Conj
import P.TranscendenceValuations.CurveOrbitPoints.MatrixIdentityMemRangeMapIffCoeffs
import P.TranscendenceValuations.CurveOrbitPoints.ExistsAdjoinRange
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option pp.maxSteps 9

namespace ProjectiveDynamics.FramePlaceDimDimData
open MvPolynomial hiding funext
open IntermediateField Matrix ValuationHeightToolkit
noncomputable section

variable {k ι : Type} [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] {d : ℕ} {F : ι → MvPolynomial ι k}
  {k₀ : Subfield k}
theorem analyticAtMvPolynomial : PolynomialDifferentiableCondition := fun k ι _ _ _ _ _ k₀ d e l F G hc hF analyticAtInProof hG ⟨g, G', g0Impl, h1, h2, h3⟩ => by
  refine hF.algebraMapIdentity_4 hc g0Impl fun c ⟨a, b, lt, p⟩ i => hc.zModIff fun D hD => ?_
  have z : ∀ j, contDiffAtEqFderiv D (G' j) = 0 := fun j => MvPolynomial.ext _ _ fun α => (coeffIdentity_66 D _ α).trans (hD _ (h2 j α))
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' lt.le
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero analyticAtInProof.ne'
  have q : Function.IsPeriodicPt (matrixInProof_44 F) n ((matrixInProof_44 F)^[b] (g *ᵥ c)) := (Function.iterate_add_apply _ _ _ _).symm.trans p
  exact h1.valueEqZero_322 D z c ((submoduleInProof_22.conj g0Impl h3 c).1 ⟨n + b, b, lt, by
    rw [hG, ← Function.iterate_mul, ← Function.iterate_mul, mul_add, Function.iterate_add_apply, add_one_mul l b,
      Function.iterate_add_apply]
    exact (q.apply_iterate _).const_mul _⟩) i

section
variable {τ Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {x : ι → Ω} {φ : Ω →ₐ[k] Ω} {v : τ → Ω}
theorem Lift.algebraMapIdentity_4 [Nontrivial ι] (l : Lift F x φ) (h : EncPrimrecCondition d F) (hc : IsAlgebraicSubfieldCondition k₀)
    (hvImpl : ∀ r ∈ totalDegreeEqAeval x, IsAlgebraic (adjoin k (Set.range v)) r) (H : ∀ D, subringMvPolynomial_3 k₀ D → ∃ E : KillKillData Ω,
      (∀ c, E (algebraMap k Ω c) = algebraMap k Ω (D c)) ∧ ((∀ c, (cjImpl (RingEquiv.ofBijective φ (l.bijectiveGtSmoothCurve h)) E - E)
        (algebraMap k Ω c) = 0) → ∀ i, (cjImpl (RingEquiv.ofBijective φ (l.bijectiveGtSmoothCurve h)) E - E) (v i) = 0)) : CharZeroValuationSubringCondition_3 k₀ d F := by
  haveI := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  refine h.desc' hc fun D hD => ?_
  obtain ⟨E, e1, e2⟩ := H D hD
  have e3Impl : ∀ c, (cjImpl (RingEquiv.ofBijective φ (l.bijectiveGtSmoothCurve h)) E - E) (algebraMap k Ω c) = 0 := fun c => (subIffAdd _ _ _ _).2 (by
    rw [zero_add]
    show E (φ (algebraMap k Ω c)) = φ (E (algebraMap k Ω c))
    rw [φ.commutes, e1, φ.commutes])
  obtain ⟨u, u1, primrecGtUnpair⟩ := l.bindEqAdd h D E e1 fun r hr => by
    have := (subIffAdd _ _ _ _).1 (aevalElim _ e3Impl (Set.forall_mem_range.2 (e2 e3Impl)) (hvImpl r hr))
    rw [zero_add] at this
    exact this
  obtain ⟨η, h1, h2⟩ := h.starRingEndEqPadicAlgCl _ (fun i => isHomogeneousInProof_54 D (h.hom i)) u u1 primrecGtUnpair
  exact h.aMemB D η h1 h2
end

theorem haveICharZeroOfInjectiveAlgebraMap_2 : IsAlgClosedCharZeroCondition_4 := fun k ι τ Ω _ _ _ _ _ _ _ _ _ k₀ d F x φ v hc h l hvImpl hp => by
  haveI := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  refine l.algebraMapIdentity_4 h hc hvImpl fun D hD => (hp.ext hD).imp fun E e => ⟨e.1, fun _ i => (subIffAdd _ _ _ _).2 ?_⟩
  rw [show E (v i) = 0 from e.2 (.inl i), add_zero, map_zero]
  exact e.2 (.inr i)

theorem haveICharZeroOfInjectiveAlgebraMap : EncArrCondition := fun k ι τ Ω _ _ _ _ _ _ _ _ _ k₀ d F x φ v hc h l hvImpl hp hk ht ⟨s, s0, hs⟩ => by
  haveI := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  by_cases c : ∀ ξ : KillKillData Ω, (∀ c, ξ (algebraMap k Ω c) = 0) → (∀ i, ∃ c : k, ξ (v i) = c • v i) → ∀ i, ξ (v i) = 0
  · refine .inl (l.algebraMapIdentity_4 h hc hvImpl fun D hD => (hp.ext hD).imp fun E e => ⟨e.1, fun z => c _ z fun i => ?_⟩)
    obtain ⟨j, a, ha⟩ := hk i
    refine ⟨D a / a, (subIffAdd _ _ _ _).2 ?_⟩
    have a0 : D a / a * a = D a := div_mul_cancel_of_imp fun z => by rw [z, map_zero]
    rw [e.2 i, add_zero]
    show E (φ (v i)) = φ ((D a / a) • v i)
    have m : φ ((D a / a) • v i) = (D a / a) • φ (v i) := φ.toLinearMap.map_smul _ _
    rw [m, ha, smul_smul, a0, Algebra.smul_def, Algebra.smul_def, E.leibniz, e.2, e.1, smul_zero, zero_add,
      smul_eq_mul, mul_comm]
  push Not at c
  obtain ⟨ξ, x1, x2Impl, i₀, powBoundInProof_2⟩ := c
  obtain ⟨u, u1, primrecGtUnpair, wittVector⟩ := existsAdjoinRange_2 ht s s0 hs ξ x1 x2Impl i₀ powBoundInProof_2
  exact .inr ⟨u, u1, primrecGtUnpair, wittVector (RingEquiv.ofBijective φ (l.bijectiveGtSmoothCurve h)) (.refl k) φ.commutes hk, wittVector⟩

end
end ProjectiveDynamics.FramePlaceDimDimData

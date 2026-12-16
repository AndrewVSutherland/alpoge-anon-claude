import P.TranscendenceValuations.PrimeReductionFilters.HImageDisjoint
import P.TranscendenceValuations.PrimeReductionFilters.ValRevRev
import P.TranscendenceValuations.CartierOperators.DifferentiableAtEqToP
import P.TranscendenceValuations.PrimeReductionFilters.LinOptionEquivSumPUnit

set_option autoImplicit false
namespace UniformBounds.CertFiniteEmptyTheory
open Submodule Set
open scoped Pointwise

theorem pderivDivisibilityEqCard_3 {k R τ κ : Type} [Field k] [Field R] [Algebra k R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] (t : τ → R) (D : τ ⊕ κ → Derivation k R R)
    (h : ∀ a b, D a (t b) = if a = .inl b then 1 else 0) (f : Option κ → R) (n0 : f none ≠ 0) :
    pderivDivisibility (D <| .inr ·) f = f none ^ (Fintype.card κ + 1) * UniformBoundedness.ReductionModP.arithmeticEqMvPolynomial D (Sum.elim t fun b => f (some b) / f none) :=
  (elimEqCard_5 (fun a => D (.inr a)) f n0).trans (congrArg (_ * ·) (detEqInr (Matrix.of fun a b => D a (Sum.elim t (fun b => f (some b) / f none) b)) h).symm)

theorem centerInvariant : UniformBounds.hImageDisjoint := by
  intro p k Ω R τ κ _ _ _ _ _ _ _ _ _ _ _ _ _ t y D₀ D C hp f₀ fr hC M x θ e N a m l j J d minpolyIdentity ha hm hq hJImpl hN _ hl H
  obtain ⟨C₀, h₀⟩ := UniformBoundedness.ReductionModP.charPOfInjectiveAlgebraMapAlgebra p k Ω _ _ _ hp f₀
  have differentiableAtEqToP := UniformBoundedness.ReductionModP.differentiableAtEqToP p k R _ _ _ hp fr C
  obtain ⟨q, eq⟩ : ∃ q, q = m * j := ⟨_, rfl⟩
  rw [← eq] at hq
  subst hq
  have E : submoduleAddSubmonoid Ω (D <| .inr ·) x θ a 1 = span Ω {θ ^ a} * submoduleInProof_53 Ω (D <| .inr ·) x * aevalIdentity_2 Ω x := by
    rw [submoduleAddSubmonoid, pow_one, show a - 1 * (Fintype.card κ + 1) = 1 by omega, pow_one]
  have E' : span Ω {θ ^ a} * submoduleInProof_53 Ω (D <| .inr ·) x * aevalIdentity_2 Ω x = span Ω ({θ ^ a} * range (fun I : Option κ → Fin M => pderivDivisibility (D <| .inr ·) (x ∘ I)) * range x) := by
    rw [← span_mul_span, ← span_mul_span]; rfl
  intro h hh
  rw [E, E'] at hh
  rw [E]
  refine lead hC.lin (fun h m => ?_) h hh
  obtain ⟨_, m', _, ⟨i, rfl⟩, rfl⟩ := Set.mem_mul.1 m
  obtain ⟨_, m'', _, ⟨I, rfl⟩, rfl⟩ := Set.mem_mul.1 m'
  rw [mem_singleton_iff.1 m'']
  by_cases finsuppStrictBound : pderivDivisibility (D <| .inr ·) (x ∘ I) = 0
  · exact ⟨0, zero_mem _, fun c => by rw [smul_zero, map_zero]; exact (mul_eq_zero_of_right _ (mul_eq_zero_of_left (mul_eq_zero_of_right _ finsuppStrictBound) _)).symm⟩
  obtain ⟨l', lt, d', md', P, P0, hP, ePImpl⟩ := H I finsuppStrictBound
  have n0 : (x ∘ I) none ≠ 0 := matrixNeZero_24 (fun a => D (.inr a)) (x ∘ I) finsuppStrictBound
  have vAddRingChar := pderivDivisibilityEqCard_3 (algebraMap Ω R ∘ t) D (fun a b => fr.dual a (.inl b)) (x ∘ I) n0
  obtain ⟨C', hC', eCImpl⟩ := differentiableAtEqToP _ hC (right_ne_zero_of_mul fun z => finsuppStrictBound (vAddRingChar.trans z))
  have inlInProof : ∀ i, x i ∈ aevalIdentity_2 Ω x := fun i => subset_span ⟨i, rfl⟩
  have addBound_2 := minpolyIdentity.cert
  rw [add_assoc] at addBound_2
  exact sMemEval hC'.lin (UniformBoundedness.ReductionModP.normLeBoundedContinuousFunction h₀ hC') hC.lin (top (UniformBoundedness.ReductionModP.normLeBoundedContinuousFunction h₀ hC)) eCImpl addBound_2 ha hm eq hJImpl hN hl (fun b => (mul_div_cancel₀ _ n0).symm) (fun b => inlInProof _) (inlInProof i)
    (subset_span ⟨I, rfl⟩) vAddRingChar lt md' P0 hP ePImpl
end UniformBounds.CertFiniteEmptyTheory

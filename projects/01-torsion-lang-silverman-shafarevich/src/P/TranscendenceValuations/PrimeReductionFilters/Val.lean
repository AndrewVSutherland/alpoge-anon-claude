import P.TranscendenceValuations.ResidueMaps.UniformBoundsCondition
import P.TranscendenceValuations.PrimeReductionFilters.ValRevRev
import P.TranscendenceValuations.CartierOperators.DifferentiableAtEqToP
import P.TranscendenceValuations.PrimeReductionFilters.LinOptionEquivSumPUnit
import P.TranscendenceValuations.PrimeReductionFilters.ValueNeZero

set_option autoImplicit false
namespace UniformBounds.EssFiniteTypeIffFgTopIffTheory
open Submodule Set UniformBounds.CertFiniteEmptyTheory
open scoped Pointwise

theorem val {Ω R κ : Type} [Field Ω] [Field R] [Algebra Ω R] [Fintype κ] {q : ℕ} {C C₁ : R →+ R} (lin : ∀ a b, C (a ^ (q + 1) * b) = a * C b) {u : κ → R} {φ : Ω → R}
    (normLeBoundedContinuousFunction : ∀ (c : Ω) (α : κ → Fin (q + 1)), C (c • ∏ i, u i ^ (α i).1) = if ∀ i, (α i).1 + 1 = q + 1 then φ c else 0) (memMul : ∀ a b, C₁ (a ^ (q + 1) * b) = a * C₁ b) {ω : R}
    (eCImpl : ∀ g, C₁ (g * ω) = C g * ω) (finsuppStrictBound : ω ≠ 0) {P : MvPolynomial κ Ω} (l : P.totalDegree < q + 1) {β : κ →₀ ℕ} (m : β ∈ P.support) (f : R) (c : Ω) :
    C₁ (c • (P.coeff β)⁻¹ • ((f / ω) ^ (q + 1) * (MvPolynomial.aeval u P * (∏ b, u b ^ (q - β b)) * ω))) = φ c * f := by
  rw [smul_smul, ← mul_smul_comm, memMul, ← smul_mul_assoc, eCImpl, mvPolynomialEqSupport_5, map_sum, Finset.sum_eq_single_of_mem β m fun γ m' ne => ?_]
  · rw [Finset.prod_congr rfl fun b _ => congrArg (u b ^ ·) (Nat.add_sub_cancel' (detLeCard l m b)), top normLeBoundedContinuousFunction, inv_mul_cancel_right₀ (MvPolynomial.mem_support_iff.1 m),
      mul_left_comm, div_mul_cancel₀ _ finsuppStrictBound]
  · obtain ⟨b, hb⟩ := DFunLike.ne_iff.1 ne
    exact existsMvPolynomialAeval lin normLeBoundedContinuousFunction _ (fun b => γ b + (q - β b)) b (valueNeZero_171 (detLeCard l m' b) (detLeCard l m b) hb)

theorem uniformBounds_80 : UniformBounds.InrAevalIdentityCondition := by
  intro p k Ω R τ κ _ _ _ _ _ _ _ _ _ _ _ _ _ t y D₀ D C hp f₀ fr hC M n b l N x s X e h θ d m c a q j J polynomialInProof tr d0 m0 ha hq hJImpl hl H
  obtain ⟨C₀, h₀⟩ := UniformBoundedness.ReductionModP.charPOfInjectiveAlgebraMapAlgebra p k Ω _ _ _ hp f₀
  have differentiableAtEqToP := UniformBoundedness.ReductionModP.differentiableAtEqToP p k R _ _ _ hp fr C
  obtain ⟨Q, eq⟩ : ∃ Q, Q = m * (c * a + 1) * j := ⟨_, rfl⟩
  rw [← eq] at hq
  subst hq
  obtain ⟨-, ch, spanBound⟩ := polynomialInProof
  have E : span Ω {θ ^ a} * aevalIdentity_2 Ω s * aevalIdentity_2 Ω x ^ a ≤ span Ω ({θ ^ a} * range s * range (X ^ (l + 2)) * ((aevalIdentity_2 Ω x ^ N :) : Set R)) := by
    rw [← span_mul_span, ← span_mul_span, ← span_mul_span, span_eq, mul_assoc (span Ω {θ ^ a} * span Ω (range s))]
    exact mul_le_mul' le_rfl (ha ▸ spanBound)
  have inlInProof : ∀ {z}, z ∈ range x → z ∈ aevalIdentity_2 Ω x := fun z => subset_span z
  have lamGt_3 : span Ω {θ} * aevalIdentity_2 Ω x ≤ aevalIdentity_2 Ω s ^ c := by
    rw [aevalIdentity_2, span_mul_span, span_le]
    rintro _ ⟨_, rfl, _, ⟨i, rfl⟩, rfl⟩
    exact tr i
  intro f hf
  refine lead hC.lin (fun f m₀ => ?_) f (E hf)
  obtain ⟨_, m₁, v, mv, rfl⟩ := Set.mem_mul.1 m₀
  obtain ⟨_, m₂, _, ⟨i, rfl⟩, rfl⟩ := Set.mem_mul.1 m₁
  obtain ⟨_, m₃, _, ⟨z, rfl⟩, rfl⟩ := Set.mem_mul.1 m₂
  rw [mem_singleton_iff.1 m₃]
  obtain ⟨-, gMemIdeal, toSubmoduleInProof_2, o, s0, finsuppAntidiagIffDegree, zMod_11⟩ := ch i
  obtain ⟨P, γ, A, B, mγ, lt, hB, hA, endInProof_4⟩ := H i
  have vAddRingChar : UniformBoundedness.ReductionModP.arithmeticEqMvPolynomial D (Sum.elim (algebraMap Ω R ∘ t) (h i)) = (Matrix.of fun a c => D (.inr a) (h i c)).det :=
    detEqInr (Matrix.of fun a b => D a (Sum.elim (algebraMap Ω R ∘ t) (h i) b)) fun a b => fr.dual a (.inl b)
  have finsuppStrictBound := (div_ne_zero_iff.1 ((pow_ne_zero_iff m0.ne').1 (right_ne_zero_of_mul (zMod_11.symm.trans_ne s0)))).1
  obtain ⟨C', hC', eCImpl⟩ := differentiableAtEqToP _ hC (vAddRingChar.trans_ne finsuppStrictBound)
  rw [vAddRingChar] at eCImpl
  have matrixSumApply : X i ^ l * ∏ j, e i j ∈ aevalIdentity_2 Ω x ^ l := by
    simpa [Finset.prod_mul_distrib] using pm Finset.univ (fun j => X i * e i j) (fun _ => 1) fun j => inlInProof (toSubmoduleInProof_2 j)
  have logInProof_5 : (∏ b, h i b ^ (Q - γ b)) * ∏ b, h i b ^ γ b = (∏ b, h i b) ^ Q := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun b _ => by rw [← pow_add, Nat.sub_add_cancel (detLeCard lt mγ b)]
  exact ⟨_, smul_mem _ (P.coeff γ)⁻¹ (powMemSpan lamGt_3 d0 m0 ha eq hJImpl hl hB hA (subset_span ⟨z, rfl⟩) (inlInProof gMemIdeal) matrixSumApply (inlInProof (finsuppAntidiagIffDegree z)) mv s0 zMod_11 logInProof_5 endInProof_4), fun c =>
    (val hC'.lin (UniformBoundedness.ReductionModP.normLeBoundedContinuousFunction h₀ hC') hC.lin eCImpl finsuppStrictBound lt mγ _ c).trans (congrArg (· * _) (top (UniformBoundedness.ReductionModP.normLeBoundedContinuousFunction h₀ hC) c).symm)⟩
end UniformBounds.EssFiniteTypeIffFgTopIffTheory

import Mathlib
import P.SiegelModularVarieties.EtaleCoordinates.IdealConditionCondition

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelModularVarieties.SequenceOfBlowupsCondition

variable {g : ℕ}

private lemma addIff_48 {J a : matrixSymplecticGroup g ℝ} : a ∈ pp J ↔ a * J + J * a = 0 := by
  simp [pp]

private lemma mulEqAdd_188 (x p q : matrixSymplecticGroup g ℝ) :
    x * (p * q - q * p) - (p * q - q * p) * x =
      ((x * p - p * x) * q - q * (x * p - p * x)) + (p * (x * q - q * x) - (x * q - q * x) * p) := by
  noncomm_ring

private lemma linearMapMulLeft_4 (P : Submodule ℝ (matrixSymplecticGroup g ℝ)) (x : matrixSymplecticGroup g ℝ)
    (h1 : ∀ p ∈ P, x * p - p * x ∈ P ⊔ singleIdentity_5 (P : Set (matrixSymplecticGroup g ℝ)))
    (h2 : ∀ p ∈ P, ∀ q ∈ P, x * (p * q - q * p) - (p * q - q * p) * x ∈ P ⊔ singleIdentity_5 (P : Set (matrixSymplecticGroup g ℝ))) :
    SubMatrixLowRelEqCases x (P ⊔ singleIdentity_5 (P : Set (matrixSymplecticGroup g ℝ))) := by
  intro a ha
  let D : matrixSymplecticGroup g ℝ →ₗ[ℝ] matrixSymplecticGroup g ℝ := LinearMap.mulLeft ℝ x - LinearMap.mulRight ℝ x
  have hle : P ⊔ singleIdentity_5 (P : Set (matrixSymplecticGroup g ℝ)) ≤ (P ⊔ singleIdentity_5 (P : Set (matrixSymplecticGroup g ℝ))).comap D := by
    refine sup_le (fun p hp => by simpa [D] using h1 p hp) (Submodule.span_le.2 ?_)
    rintro _ ⟨p, hp, q, hq, rfl⟩
    simpa [D] using h2 p hp q hq
  simpa [D] using hle ha

private lemma mulMembership_70 {J c p : matrixSymplecticGroup g ℝ} (hc : J * c - c * J = 0) (hp : p ∈ pp J) :
    c * p - p * c ∈ pp J := by
  rw [addIff_48] at hp ⊢
  have e : (c * p - p * c) * J + J * (c * p - p * c) =
      c * (p * J + J * p) - (p * J + J * p) * c + (J * c - c * J) * p + p * (J * c - c * J) := by
    noncomm_ring
  rw [e, hp, hc]
  simp

private lemma mulEqZero_54 {J d p : matrixSymplecticGroup g ℝ} (hd : d ∈ pp J) (hp : p ∈ pp J) :
    J * (d * p - p * d) - (d * p - p * d) * J = 0 := by
  rw [addIff_48] at hd hp
  have e : J * (d * p - p * d) - (d * p - p * d) * J =
      (d * J + J * d) * p - d * (p * J + J * p) - (p * J + J * p) * d + p * (d * J + J * d) := by
    noncomm_ring
  rw [e, hd, hp]
  simp

private lemma submoduleInProof_598 {J c : matrixSymplecticGroup g ℝ} {L : Submodule ℝ (matrixSymplecticGroup g ℝ)}
    (hc : J * c - c * J = 0) (hAlgebraMapLeT : ∀ p ∈ L ⊓ pp J, c * p - p * c ∈ L) :
    SubMatrixLowRelEqCases c ((L ⊓ pp J) ⊔ singleIdentity_5 ((L ⊓ pp J : Submodule ℝ _) : Set (matrixSymplecticGroup g ℝ))) := by
  have hP : ∀ p ∈ L ⊓ pp J, c * p - p * c ∈ L ⊓ pp J := fun p hp =>
    ⟨hAlgebraMapLeT p hp, mulMembership_70 hc hp.2⟩
  refine linearMapMulLeft_4 _ c (fun p hp => Submodule.mem_sup_left (hP p hp)) ?_
  intro p hp q hq
  rw [mulEqAdd_188]
  exact Submodule.mem_sup_right (add_mem (Submodule.subset_span ⟨_, hP p hp, q, hq, rfl⟩)
    (Submodule.subset_span ⟨p, hp, _, hP q hq, rfl⟩))

private lemma submoduleInProof_611 {J d : matrixSymplecticGroup g ℝ} {L : Submodule ℝ (matrixSymplecticGroup g ℝ)}
    (hL : ∀ a ∈ L, ∀ b ∈ L, a * b - b * a ∈ L) (hd : d ∈ L ⊓ pp J) :
    SubMatrixLowRelEqCases d ((L ⊓ pp J) ⊔ singleIdentity_5 ((L ⊓ pp J : Submodule ℝ _) : Set (matrixSymplecticGroup g ℝ))) := by
  have hP : ∀ p ∈ L ⊓ pp J, ∀ q ∈ L ⊓ pp J,
      (d * p - p * d) * q - q * (d * p - p * d) ∈ L ⊓ pp J := fun p hp q hq =>
    ⟨hL _ (hL d hd.1 p hp.1) q hq.1, mulMembership_70 (mulEqZero_54 hd.2 hp.2) hq.2⟩
  refine linearMapMulLeft_4 _ d
    (fun p hp => Submodule.mem_sup_right (Submodule.subset_span ⟨d, hd, p, hp, rfl⟩)) ?_
  intro p hp q hq
  rw [mulEqAdd_188, ← neg_sub ((d * q - q * d) * p)]
  exact Submodule.mem_sup_left (sub_mem (hP p hp q hq) (hP q hq p hp))

theorem submoduleSubSelf : BallDifferentiableOnCondition := by
  intro g J L hJImpl hL hN
  constructor
  · exact submoduleInProof_598 (sub_self _) (fun p hp => hN p hp.1)
  · intro b hb
    have h1 : J * (J * b) = -b := by rw [← mul_assoc, hJImpl, neg_one_mul]
    have h2 : b * J * J = -b := by rw [mul_assoc, hJImpl, mul_neg_one]
    have h3 : J * b * J * J = -(J * b) := by rw [mul_assoc, hJImpl, mul_neg_one]
    have h4 : J * (J * b * J) = -(b * J) := by
      rw [← mul_assoc, ← mul_assoc, hJImpl, neg_one_mul, neg_mul]
    have hELeL : b + J * b * J ∈ L := by
      have e : b + J * b * J = (-2⁻¹ : ℝ) • (J * (J * b - b * J) - (J * b - b * J) * J) := by
        rw [mul_sub, sub_mul, h1, h2, ← mul_assoc]
        module
      rw [e]
      exact L.smul_mem _ (hN _ (hN b hb))
    have hEqnEqBy : b + J * b * J ∈ L ⊓ pp J := by
      refine ⟨hELeL, addIff_48.2 ?_⟩
      rw [add_mul, mul_add, h3, h4]
      abel
    have hAlgebraMapLeT : b - J * b * J ∈ L := by
      have e : b - J * b * J = b + b - (b + J * b * J) := by abel
      rw [e]
      exact sub_mem (add_mem hb hb) hELeL
    have hcJ : J * (b - J * b * J) - (b - J * b * J) * J = 0 := by
      rw [mul_sub, sub_mul, h3, h4]
      abel
    have hc := submoduleInProof_598 hcJ (fun p hp => hL _ hAlgebraMapLeT p hp.1)
    have he := submoduleInProof_611 hL hEqnEqBy
    intro a ha
    have e : b * a - a * b = (2⁻¹ : ℝ) • (((b - J * b * J) * a - a * (b - J * b * J)) +
        ((b + J * b * J) * a - a * (b + J * b * J))) := by
      simp only [sub_mul, add_mul, mul_sub, mul_add]
      module
    rw [e]
    exact Submodule.smul_mem _ _ (add_mem (hc a ha) (he a ha))

end SiegelModularVarieties.SequenceOfBlowupsCondition

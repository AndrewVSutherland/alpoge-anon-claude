module
public import P.IntegralSubmoduleSystems.ScalarRestriction.HAInfClosed

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

namespace NeTopOfLeNeTopAddNeTopTheory
variable {T : ClosedSubmoduleSystem} {ω : Module.Basis D ℤ O} {f : ℕ} {isoInProof_2 : ClosedBasisSubIsoData T ω f} {B : ClosedBasisSubPureData T ω f}
  {κ : Type} [Fintype κ]

theorem addIdentity_453 (s t : ℝ) {A : isoInProof_2.Q.toSubmoduleSystem.Sub κ} (hA : A ∈ sublatticeSub isoInProof_2 B κ) :
    subInProof_43 isoInProof_2 (s + t) A = subInProof_43 isoInProof_2 s (subInProof_43 isoInProof_2 t A) := by
  apply (isoInProof_2.J κ).injective
  rw [sIdentityEq_3 hA, sIdentityEq_3 (sublatticeSubMembership hA t), sIdentityEq_3 hA, ClosedSubmoduleSystem.singleEqMul _ _ hA.1]

theorem aIdentity_132 {A : isoInProof_2.Q.toSubmoduleSystem.Sub κ} (hA : A ∈ sublatticeSub isoInProof_2 B κ) : subInProof_43 isoInProof_2 0 A = A := by
  apply (isoInProof_2.J κ).injective
  rw [sIdentityEq_3 hA, ClosedSubmoduleSystem.sIdentity hA.1]

theorem iffLeIffLeHA (r : ℝ) {A A' : isoInProof_2.Q.toSubmoduleSystem.Sub κ} (hA : A ∈ sublatticeSub isoInProof_2 B κ) (hA' : A' ∈ sublatticeSub isoInProof_2 B κ) :
    subInProof_43 isoInProof_2 r A ≤ subInProof_43 isoInProof_2 r A' ↔ A ≤ A' := by
  rw [← (isoInProof_2.J κ).le_iff_le, sIdentityEq_3 hA, sIdentityEq_3 hA', ClosedSubmoduleSystem.monotoneInProof _ hA.1 hA'.1, (isoInProof_2.J κ).le_iff_le]

theorem relDistinct_30 (r : ℝ) : T.rel (B.u κ) (T.scale r (B.u κ)) ≠ ∞ := by
  rcases le_or_gt 0 r with hr | hr
  · rw [(B.pure κ).relEqENNReal hr]
    exact ENNReal.ofReal_ne_top
  · have hle : B.u κ ≤ T.scale r (B.u κ) := by
      have e : B.u κ = T.scale (-r) (T.scale r (B.u κ)) := by
        rw [← ClosedSubmoduleSystem.singleEqMul _ _ B.subringClosure, neg_add_cancel, ClosedSubmoduleSystem.sIdentity B.subringClosure]
      calc B.u κ = T.scale (-r) (T.scale r (B.u κ)) := e
        _ ≤ T.scale r (B.u κ) := T.scale_le (-r) (by linarith) _ (T.scale_mem_C r _ B.subringClosure)
    rw [T.rel_eq_zero_of_le hle]
    exact ENNReal.zero_ne_top

theorem neTopOfLeNeTopENNRealMem {A : isoInProof_2.Q.toSubmoduleSystem.Sub κ} (hA : A ∈ sublatticeSub_2 isoInProof_2 B κ) (r : ℝ) : subInProof_43 isoInProof_2 r A ∈ sublatticeSub_2 isoInProof_2 B κ := by
  refine ⟨sublatticeSubMembership hA.1 r, ?_⟩
  rw [sIdentityEq_3 hA.1]
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨relDistinct_30 r, ?_⟩)
    (T.relBound_2 _ (T.scale r (B.u κ)) _)
  rw [ClosedSubmoduleSystem.relEqENNReal r B.subringClosure hA.1.1]
  exact hA.2

variable (isoInProof_2 B) in
def sublatticeSub_4 (s : ℝ) (κ : Type) [Fintype κ] : sublatticeSub_2 isoInProof_2 B κ ≃o sublatticeSub_2 isoInProof_2 B κ where
  toFun A := ⟨subInProof_43 isoInProof_2 (-s) A.1, neTopOfLeNeTopENNRealMem A.2 _⟩
  invFun A := ⟨subInProof_43 isoInProof_2 s A.1, neTopOfLeNeTopENNRealMem A.2 _⟩
  left_inv A := Subtype.ext (by
    change subInProof_43 isoInProof_2 s (subInProof_43 isoInProof_2 (-s) A.1) = A.1
    rw [← addIdentity_453 _ _ A.2.1, add_neg_cancel, aIdentity_132 A.2.1])
  right_inv A := Subtype.ext (by
    change subInProof_43 isoInProof_2 (-s) (subInProof_43 isoInProof_2 s A.1) = A.1
    rw [← addIdentity_453 _ _ A.2.1, neg_add_cancel, aIdentity_132 A.2.1])
  map_rel_iff' {A A'} := by
    change subInProof_43 isoInProof_2 (-s) A.1 ≤ subInProof_43 isoInProof_2 (-s) A'.1 ↔ A.1 ≤ A'.1
    exact iffLeIffLeHA _ A.2.1 A'.2.1

theorem sublatticeSubIdentity_7 (s : ℝ) (A : sublatticeSub_2 isoInProof_2 B κ) : (sublatticeSub_4 isoInProof_2 B s κ A).1 = subInProof_43 isoInProof_2 (-s) A.1 := rfl

end NeTopOfLeNeTopAddNeTopTheory

end ZeroFreeHalfPlane.Field

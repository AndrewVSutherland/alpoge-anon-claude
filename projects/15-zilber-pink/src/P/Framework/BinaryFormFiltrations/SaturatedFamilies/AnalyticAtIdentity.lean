module

public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.DerivationIntermediateFieldCondition

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace SubmoduleSystem
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι : Type} [Fintype ι]

namespace Sub

def analyticAtIdentity (U : M.Sub Unit) : Submodule R M.W := U.1.comap (LinearMap.pi fun _ => LinearMap.id)

variable {U V : M.Sub Unit} {w : M.W}

private theorem iffIff_16 : w ∈ U.analyticAtIdentity ↔ (fun _ : Unit => w) ∈ U.1 := Iff.rfl

theorem iffIffSub_3 {x : Unit → M.W} : x ∈ U.1 ↔ x () ∈ U.analyticAtIdentity := Iff.rfl

theorem hALe (h : U ≤ V) : U.analyticAtIdentity ≤ V.analyticAtIdentity := fun _ hw => Sub.iffIffConst.mp h hw

theorem uLeV (h : ∀ w ∈ U.analyticAtIdentity, w ∈ V.analyticAtIdentity) : U ≤ V :=
  Sub.iffIffConst.mpr fun _ hx => iffIffSub_3.mpr (h _ (iffIffSub_3.mp hx))

theorem iffIffAddIff : w ∈ (U ⊓ V).analyticAtIdentity ↔ w ∈ U.analyticAtIdentity ∧ w ∈ V.analyticAtIdentity := by
  rw [iffIff_16, Sub.subMatrixEq, Submodule.mem_inf]; rfl

theorem addIff_6 : w ∈ (U ⊔ V).analyticAtIdentity ↔ ∃ a ∈ U.analyticAtIdentity, ∃ b ∈ V.analyticAtIdentity, a + b = w := by
  rw [iffIff_16, Sub.subMatrixEq_2, Submodule.mem_sup]
  exact ⟨fun ⟨y, hy, z, hz, e⟩ => ⟨_, hy, _, hz, congrFun e ()⟩,
    fun ⟨a, ha, b, hb, e⟩ => ⟨_, ha, _, hb, funext fun _ => e⟩⟩

theorem subIff_16 : w ∈ (U ⊔ V).analyticAtIdentity ↔ ∃ a ∈ U.analyticAtIdentity, w - a ∈ V.analyticAtIdentity := by
  simp [addIff_6, ← eq_sub_iff_add_eq']

theorem wMemSub (w : M.W) : w ∈ (⊤ : M.Sub Unit).analyticAtIdentity := by
  simp [iffIff_16]

theorem subIff_11 : w ∈ (⊥ : M.Sub Unit).analyticAtIdentity ↔ w = 0 := by
  simp [iffIff_16, funext_iff]

theorem arithmeticActionIff_3 {t : Matrix Unit ι R} {A : M.Sub ι} :
    w ∈ (A.map t).analyticAtIdentity ↔ ∃ x ∈ A.1, arithmeticAction M.W t x () = w := by
  simp [iffIff_16, funext_iff, Unique.forall_iff]

theorem iffSubalgebraEndIff {f : M.subalgebraEnd} : w ∈ (U.subInProof_3 f).analyticAtIdentity ↔ ∃ v ∈ U.analyticAtIdentity, f.1 v = w := by
  rw [iffIff_16, Sub.iffIffSub]
  exact ⟨fun ⟨x, hx, e⟩ => ⟨_, hx, congrFun e ()⟩, fun ⟨v, hvImpl, e⟩ => ⟨_, hvImpl, funext fun _ => e⟩⟩

theorem iffIffSub_5 {f : M.subalgebraEnd} : w ∈ (U.subInProof_18 f).analyticAtIdentity ↔ f.1 w ∈ U.analyticAtIdentity := Iff.rfl
end Sub
end SubmoduleSystem

end ArithmeticProofFramework

module
public import P.EllipticGaloisImages.FrameGaloisAction.AddSubgroupMembership
public import P.EllipticGaloisImages.LatticeIsogenies.AddOrderOfBound

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

theorem detLePow {B : ℕ → ℕ} (hB : NumberFieldWeierstrassCurveCondition_2 B) (f : Frame W p L)
    (hΔ : W.Δ ≠ 0) (hcmImpl : PeriodPairLatticeCondition_2 W) {d : ℕ} (hd : finrank ℚ F ≤ d) (a b : F →+* L)
    {X₀ : Matrix (Fin 2) (Fin 2) ℤ} (hValuationIdentity_3 : NullCondition X₀ (f.τ a) (f.τ b))
    (hgen : ∀ X, NullCondition X (f.τ a) (f.τ b) → ∃ k : ℤ, X = k • X₀) :
    X₀.det ≤ B (60 * d ^ 2) := by
  obtain ⟨P, hordImpl, hstab⟩ := addSubgroupMembership_12 f hΔ a b hValuationIdentity_3 hgen
  rcases le_or_gt X₀.det 0 with hle | hlt
  · exact hle.trans (Int.natCast_nonneg _)
  have hP : 0 < addOrderOf P := by exact_mod_cast hordImpl ▸ hlt
  set adjugateMatrix : IntermediateField ℚ L := a.toRatAlgHom.fieldRange
  set subfieldInProof : IntermediateField ℚ L := b.toRatAlgHom.fieldRange
  set K : IntermediateField ℚ L := adjugateMatrix ⊔ subfieldInProof
  have hAevalEqBy : ∀ y, a y ∈ K := fun y => le_sup_left (a := adjugateMatrix) (AlgHom.mem_fieldRange.2 ⟨y, rfl⟩)
  have hmemB : ∀ y, b y ∈ K := fun y => le_sup_right (b := subfieldInProof) (AlgHom.mem_fieldRange.2 ⟨y, rfl⟩)
  have hdA : finrank ℚ adjugateMatrix = finrank ℚ F := (AlgHom.equivFieldRange _).toLinearEquiv.finrank_eq.symm
  have hdB : finrank ℚ subfieldInProof = finrank ℚ F := (AlgHom.equivFieldRange _).toLinearEquiv.finrank_eq.symm
  have hdegImpl : finrank ℚ K ≤ 60 * d ^ 2 := by
    refine (IntermediateField.finrank_sup_le adjugateMatrix subfieldInProof).trans ?_
    rw [hdA, hdB]
    calc finrank ℚ F * finrank ℚ F ≤ d * d := Nat.mul_le_mul hd hd
      _ ≤ 60 * d ^ 2 := by nlinarith
  let f' : F →+* K := a.codRestrict K hAevalEqBy
  let κ : K →+* ℂ := f.ι.comp (algebraMap K L)
  have hf : κ.comp f' = f.ι.comp a := RingHom.ext fun _ => rfl
  have hbound := addOrderOfBound hB hΔ hcmImpl (f.ι.comp a) f' κ hf hdegImpl P hP
    fun τ h hτ => hstab τ h (fun y => hτ ⟨a y, hAevalEqBy y⟩) (fun y => hτ ⟨b y, hmemB y⟩)
  rw [← hordImpl]
  exact_mod_cast hbound

end Corollaries.LargeModPImage

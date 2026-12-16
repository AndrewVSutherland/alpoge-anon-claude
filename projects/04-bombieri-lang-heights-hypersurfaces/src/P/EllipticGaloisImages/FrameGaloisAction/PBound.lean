module
public import P.EllipticGaloisImages.FrameGaloisAction.ElimCexpIdentity
public import P.EllipticGaloisImages.LatticeIsogenies.AddOrderOfBound
public import P.EllipticGaloisImages.FrameGaloisAction.ZModEqElimCexp

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

private theorem algebraicClosureIdentity (hL : IsGalois ℚ L) (ι : L →+* ℂ) (τ : ℂ ≃+* ℂ) :
    ∃ s : L ≃ₐ[ℚ] L, ∀ x, τ (ι x) = ι (s x) := by
  let : Algebra L ℂ := ι.toAlgebra
  have : IsScalarTower ℚ L ℂ := IsScalarTower.of_algebraMap_eq fun x => by
    simp [RingHom.algebraMap_toAlgebra]
  let τ' : ℂ ≃ₐ[ℚ] ℂ := AlgEquiv.ofRingEquiv (f := τ) fun x => by simp
  exact ⟨τ'.restrictNormal L, fun x => (τ'.restrictNormal_commutes L x).symm⟩

omit [NumberField F] in
private theorem elimCexpIdentity_7 (f : Frame W p L) (hj : jInv W ≠ 0) (hj' : jInv W ≠ 1728)
    (hp : 1000 ≤ p) (s : L ≃ₐ[ℚ] L) (a : F →+* L) (hsa : (s : L →+* L).comp a = a) (τ : ℂ ≃+* ℂ)
    (hτ : ∀ x, τ (f.ι x) = f.ι (s x)) {Λ : PeriodPair} {c : ℂ}
    (hΛ : CorollariesCondition_2 (W.map (f.ι.comp a)) Λ) (hc : c ≠ 0)
    (hLatticeIff : ∀ z, z ∈ Λ.lattice ↔ ∃ ω ∈ (periodPair_3 (f.τ a)).lattice, z = c * ω)
    (h : (W.map (f.ι.comp a)).map (τ : ℂ →+* ℂ) = W.map (f.ι.comp a)) :
    ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧ ∀ v,
      toAffinePoint_11 (τ : ℂ →+* ℂ) h (toAffinePoint_3 (W.map (f.ι.comp a)) Λ (c * elimCexp p v (f.τ a))) =
        toAffinePoint_3 (W.map (f.ι.comp a)) Λ (c * elimCexp p ((ε • f.S s a) *ᵥ v) (f.τ a)) := by
  have key : ∀ b, (s : L →+* L).comp a = b → ∀ (cardInProof_135 : CorollariesCondition_2 (W.map (f.ι.comp b)) Λ)
      (hLatticeIff_3 : ∀ z, z ∈ Λ.lattice ↔ ∃ ω ∈ (periodPair_3 (f.τ b)).lattice, z = c * ω)
      (h₂ : (W.map (f.ι.comp a)).map (τ : ℂ →+* ℂ) = W.map (f.ι.comp b)),
      ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧ ∀ v,
        toAffinePoint_11 (τ : ℂ →+* ℂ) h₂
            (toAffinePoint_3 (W.map (f.ι.comp a)) Λ (c * elimCexp p v (f.τ a))) =
          toAffinePoint_3 (W.map (f.ι.comp b)) Λ (c * elimCexp p ((ε • f.S s a) *ᵥ v) (f.τ b)) := by
    rintro b rfl cardInProof_135 hLatticeIff_3 h₂
    exact elimCexpIdentity_2 f hj hj' hp s a τ hτ hΛ hc hLatticeIff cardInProof_135 hc hLatticeIff_3 h₂
  exact key a hsa hΛ hLatticeIff h

theorem pBound_7 {B : ℕ → ℕ} (hB : NumberFieldWeierstrassCurveCondition_2 B) (f : Frame W p L) (hΔ : W.Δ ≠ 0)
    (hj : jInv W ≠ 0) (hj' : jInv W ≠ 1728) (hcmImpl : PeriodPairLatticeCondition_2 W) (hp : 1000 ≤ p) (a : F →+* L)
    (H : Subgroup (L ≃ₐ[ℚ] L)) (hH : ∀ s ∈ H, (s : L →+* L).comp a = a ∧ ZModCondition_3 (f.S s a)) {m : ℕ}
    (hm : finrank ℚ (IntermediateField.fixedField H) ≤ m) : p ≤ B m := by
  have := f.detIdentityLeM
  set K := IntermediateField.fixedField H
  have haK : ∀ x, a x ∈ K := fun x => (IntermediateField.mem_fixedField_iff H _).2 fun s hs =>
    RingHom.congr_fun (hH s hs).1 x
  let a' : F →+* K := a.codRestrict K.toSubfield haK
  let κ : K →+* ℂ := f.ι.comp (algebraMap K L)
  have hκ : κ.comp a' = f.ι.comp a := rfl
  obtain ⟨Λ, c, hΛ, hc, hLatticeIff⟩ := latticeIff_5 f hΔ a
  obtain ⟨e, ⟨he, -⟩, logHeightLeFinrank⟩ := zModEqElimCexp (f.τ a) p hΛ hc hLatticeIff
  have hP : addOrderOf (e (Pi.single 0 1)) = p := by
    refine addOrderOf_eq_prime ?_ ?_
    · rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul, map_zero]
    · rw [Ne, ← map_zero e, he.eq_iff]
      exact fun h0 => (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa using congr_fun h0 0)
  rw [← hP]
  refine addOrderOfBound hB hΔ hcmImpl (f.ι.comp a) a' κ hκ hm _ (by rw [hP]; exact
    (Fact.out : p.Prime).pos) ?_
  intro τ h hFixingSubgroupMembership
  obtain ⟨s, hs⟩ := algebraicClosureIdentity f.detIdentityLeM f.ι τ
  have realInProof_43 : s ∈ H := by
    rw [← IntermediateField.fixingSubgroup_fixedField H]
    rintro ⟨x, hx⟩
    exact f.ι.injective ((hs x).symm.trans (hFixingSubgroupMembership ⟨x, hx⟩))
  obtain ⟨hsa, d, hd⟩ := hH s realInProof_43
  obtain ⟨ε, -, hε⟩ := elimCexpIdentity_7 f hj hj' hp s a hsa τ hs hΛ hc hLatticeIff h
  have h1 := hε (Pi.single 0 1)
  rw [← logHeightLeFinrank, ← logHeightLeFinrank] at h1
  rw [h1, hd, smul_smul, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← ZMod.natCast_zmod_val (ε * d), Nat.cast_smul_eq_nsmul, map_nsmul]
  exact (AddSubgroup.zmultiples _).nsmul_mem (AddSubgroup.mem_zmultiples _) _

end Corollaries.LargeModPImage

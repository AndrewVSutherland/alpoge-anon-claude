module

public import P.ArtinLFunctions.GaloisRepresentations.SubgroupGal
public import P.ArtinLFunctions.GaloisRepresentations.LinearMapIdentity

@[expose] public section

namespace ArtinLSeries.RestrictMapQTheory

noncomputable section

namespace LinearMapQextMemInvariantsTheory

def representationInProof_3 {G X : Type*} [Group G] [AddCommGroup X] [Module ℂ X] (ρ : Representation ℂ G X)
    (Y : Submodule ℂ X) (hY : ∀ g, ∀ x ∈ Y, ρ g x ∈ Y) : Representation ℂ G Y where
  toFun g := (ρ g).restrict (hY g)
  map_one' := LinearMap.ext fun x => Subtype.ext (by simp)
  map_mul' g h := LinearMap.ext fun x => Subtype.ext (by simp [Module.End.mul_apply])

def representationInProof_4 {G Y : Type*} [Group G] [AddCommGroup Y] [Module ℂ Y] (σ : Representation ℂ G Y)
    (U : Submodule ℂ Y) (hU : ∀ g, U ≤ U.comap (σ g)) : Representation ℂ G (Y ⧸ U) where
  toFun g := U.mapQ U (σ g) (hU g)
  map_one' := Submodule.linearMap_qext _ (LinearMap.ext fun x => by simp)
  map_mul' g h := Submodule.linearMap_qext _ (LinearMap.ext fun x => by
    simp [Module.End.mul_apply])

end LinearMapQextMemInvariantsTheory

open LinearMapQextMemInvariantsTheory

theorem characterEqZero {G : Type*} [Group G] [Fintype G] {X : Type} [AddCommGroup X]
    [Module ℂ X] [FiniteDimensional ℂ X] (ρ : Representation ℂ G X) (U Y : Submodule ℂ X)
    (hUY : U ≤ Y) (hU : ∀ g, ∀ x ∈ U, ρ g x ∈ U) (hY : ∀ g, ∀ x ∈ Y, ρ g x ∈ Y)
    (hinv : ∀ y ∈ Y, (∀ g, ρ g y = y) → y ∈ U) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (ρ' : Representation ℂ G W),
      (∀ g, ρ'.character g = linearMapTrace_3 Y (ρ g) - linearMapTrace_3 U (ρ g)) ∧
        Module.finrank ℂ ρ'.invariants = 0 := by
  classical
  set σ := representationInProof_3 ρ Y hY with hσ
  set U' : Submodule ℂ Y := U.comap Y.subtype with hU'
  have hLocEqU : ∀ g, U' ≤ U'.comap (σ g) := fun g x hx => hU g x.1 hx
  refine ⟨Y ⧸ U', inferInstance, inferInstance, inferInstance, representationInProof_4 σ U' hLocEqU, fun g => ?_, ?_⟩
  ·
    have htrImpl := linearMapIdentity_14 (σ g) U' (hLocEqU g)
    have hLinearMapIdentity_13 : LinearMap.trace ℂ U ((ρ g).restrict (hU g)) =
        LinearMap.trace ℂ U' ((σ g).restrict (hLocEqU g)) := by
      rw [← LinearMap.trace_conj' ((σ g).restrict (hLocEqU g)) (Submodule.comapSubtypeEquivOfLe hUY)]
      congr 1
    rw [linearMapTrace_3, dif_pos (hY g), linearMapTrace_3, dif_pos (hU g), hLinearMapIdentity_13]
    have hLinearMapIdentity_6 : LinearMap.trace ℂ Y ((ρ g).restrict (hY g)) = LinearMap.trace ℂ Y (σ g) := rfl
    rw [hLinearMapIdentity_6, htrImpl]
    simp only [Representation.character]
    ring_nf
    rfl
  ·
    rw [Submodule.finrank_eq_zero, eq_bot_iff]
    intro w hw
    rw [Submodule.mem_bot]
    have hw' : ∀ g, representationInProof_4 σ U' hLocEqU g w = w := ((representationInProof_4 σ U' hLocEqU).mem_invariants w).1 hw
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective U' w
    have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    set v : X := (Fintype.card G : ℂ)⁻¹ • ∑ g, ρ g (y : X) with hvImpl
    have hSmulMemIdentity : v ∈ Y := Y.smul_mem _ (Y.sum_mem fun g _ => hY g _ y.2)
    have hPowEqMapInv : ∀ h, ρ h v = v := fun h => by
      rw [hvImpl, map_smul, map_sum]
      congr 1
      simp only [← Module.End.mul_apply, ← map_mul]
      exact Equiv.sum_comp (Equiv.mulLeft h) (fun g => ρ g (y : X))
    have hvU : v ∈ U := hinv v hSmulMemIdentity hPowEqMapInv
    have hv0Impl : (Submodule.Quotient.mk (⟨v, hSmulMemIdentity⟩ : Y) : Y ⧸ U') = 0 :=
      (Submodule.Quotient.mk_eq_zero U').2 hvU
    have hLogHeightEqBy_13 : (⟨v, hSmulMemIdentity⟩ : Y) = (Fintype.card G : ℂ)⁻¹ • ∑ g, σ g y := by
      apply Subtype.ext
      simp [hvImpl, σ, representationInProof_3, Submodule.coe_sum]
    have hmkImpl : ∀ g, (Submodule.Quotient.mk (σ g y) : Y ⧸ U') = Submodule.Quotient.mk y :=
      fun g => hw' g
    rw [hLogHeightEqBy_13, ← Submodule.mkQ_apply, map_smul, map_sum] at hv0Impl
    simp only [Submodule.mkQ_apply, hmkImpl, Finset.sum_const, Finset.card_univ] at hv0Impl
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hc, one_smul] at hv0Impl
    exact hv0Impl

end

end ArtinLSeries.RestrictMapQTheory

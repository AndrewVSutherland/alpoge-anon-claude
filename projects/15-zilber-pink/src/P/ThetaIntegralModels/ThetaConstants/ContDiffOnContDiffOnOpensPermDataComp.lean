module
public import P.ThetaIntegralModels.ThetaConstants.Preimage

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff
open Arithmetic.MatrixConditionSubmonoidSingleData

def ContDiffOnContDiffOnOpensPermData.reflImpl (g M : ℕ) : ContDiffOnContDiffOnOpensPermData g M where
  map := fun x => x
  contDiffOn := contDiffOn_id
  mapsTo := fun _ h => h
  surjOn := fun y hy => ⟨y, hy, rfl⟩
  act := fun τ => τ
  factor := fun _ => 1
  hMatrixEqAct := fun _ => rfl
  map_none := fun _ => (mul_one _).symm
  cNeZero := fun _ _ => one_ne_zero
  perm := Equiv.refl _
  equivPerm_10 := Equiv.refl _
  exponent := fun _ => 0
  naturalInProof_9 := 0
  naturalInProof_10 := 0
  permEquivPerm := fun _ _ h => h
  permInProof_2 := fun _ _ h => h
  expEqIntermediateField := fun _ _ _ => by simp
  matrixDetEqDet := fun _ _ _ => by simp
  opensLinearMap := fun _ => by simp

theorem ContDiffOnContDiffOnOpensPermData.siegelAct {M : ℕ} (Γ : ContDiffOnContDiffOnOpensPermData g M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : SiegelImpl τ) : SiegelImpl (Γ.act τ) := by
  obtain ⟨x, hx, -⟩ := matrixIdentity_48 hτ 1
  have h : SiegelImpl (matrixInProof_68 (Γ.map x.1)) := Γ.mapsTo x.2
  rwa [Γ.hMatrixEqAct x, hx] at h

def ContDiffOnContDiffOnOpensPermData.comp {M : ℕ} (Γ₂ Γ₁ : ContDiffOnContDiffOnOpensPermData g M) : ContDiffOnContDiffOnOpensPermData g M where
  map := Γ₂.map ∘ Γ₁.map
  contDiffOn := Γ₂.contDiffOn.comp Γ₁.contDiffOn Γ₁.mapsTo
  mapsTo := Γ₂.mapsTo.comp Γ₁.mapsTo
  surjOn := Γ₂.surjOn.comp Γ₁.surjOn
  act := Γ₂.act ∘ Γ₁.act
  factor := fun τ => Γ₁.factor τ * Γ₂.factor (Γ₁.act τ)
  hMatrixEqAct := fun x => by
    have h : matrixInProof_68 (Γ₂.map (Γ₁.map x.1)) = Γ₂.act (matrixInProof_68 (Γ₁.map x.1)) :=
      Γ₂.hMatrixEqAct ⟨Γ₁.map x.1, Γ₁.mapsTo x.2⟩
    rw [Function.comp_apply, h, Γ₁.hMatrixEqAct x, Function.comp_apply]
  map_none := fun x => by
    have h : Γ₂.map (Γ₁.map x.1) none = Γ₁.map x.1 none * Γ₂.factor (matrixInProof_68 (Γ₁.map x.1)) :=
      Γ₂.map_none ⟨Γ₁.map x.1, Γ₁.mapsTo x.2⟩
    rw [Function.comp_apply, h, Γ₁.map_none x, Γ₁.hMatrixEqAct x, mul_assoc]
  cNeZero := fun τ hτ => mul_ne_zero (Γ₁.cNeZero τ hτ) (Γ₂.cNeZero _ (Γ₁.siegelAct hτ))
  perm := Γ₁.perm.trans Γ₂.perm
  equivPerm_10 := Γ₁.equivPerm_10.trans Γ₂.equivPerm_10
  exponent := fun a => Γ₁.exponent a + Γ₂.exponent (Γ₁.perm a)
  naturalInProof_9 := Γ₁.naturalInProof_9 + Γ₂.naturalInProof_9
  naturalInProof_10 := Γ₁.naturalInProof_10 + Γ₂.naturalInProof_10
  permEquivPerm := fun a s h => Γ₂.permEquivPerm _ _ (Γ₁.permEquivPerm a s h)
  permInProof_2 := fun a b h => Γ₂.permInProof_2 _ _ (Γ₁.permInProof_2 a b h)
  expEqIntermediateField := fun τ hτ a => by
    rw [Γ₁.expEqIntermediateField τ hτ a, Γ₂.expEqIntermediateField _ (Γ₁.siegelAct hτ) (Γ₁.perm a)]
    simp only [Function.comp_apply, Equiv.trans_apply, pow_add]
    ring
  matrixDetEqDet := fun τ hτ E => by
    have hE : (Γ₁.perm.trans Γ₂.perm) ∘ E = Γ₂.perm ∘ (Γ₁.perm ∘ E) := rfl
    rw [Γ₁.matrixDetEqDet τ hτ E, Γ₂.matrixDetEqDet _ (Γ₁.siegelAct hτ) (Γ₁.perm ∘ E), hE]
    simp only [Function.comp_apply, Finset.sum_add_distrib, pow_add, mul_pow]
    ring
  opensLinearMap := fun x => by
    have hd₁ : DifferentiableAt ℂ Γ₁.map x.1 :=
      (Γ₁.contDiffOn.differentiableOn (by simp)).differentiableAt ((opensInProof g).isOpen.mem_nhds x.2)
    have hd₂ : DifferentiableAt ℂ Γ₂.map (Γ₁.map x.1) :=
      (Γ₂.contDiffOn.differentiableOn (by simp)).differentiableAt
        ((opensInProof g).isOpen.mem_nhds (Γ₁.mapsTo x.2))
    have h₂ : LinearMap.det (fderiv ℂ Γ₂.map (Γ₁.map x.1) : (arithmeticAbelianHeights_4 g → ℂ) →ₗ[ℂ] arithmeticAbelianHeights_4 g → ℂ) =
        expInProof_7 M ^ Γ₂.naturalInProof_9 * Γ₂.factor (matrixInProof_68 (Γ₁.map x.1)) ^ (2 * g + 3) :=
      Γ₂.opensLinearMap ⟨Γ₁.map x.1, Γ₁.mapsTo x.2⟩
    rw [fderiv_comp x.1 hd₂ hd₁, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, h₂, Γ₁.opensLinearMap x,
      Γ₁.hMatrixEqAct x]
    simp only [pow_add, mul_pow]
    ring

theorem ContDiffOnContDiffOnOpensPermData.reflIdentity_4 (g M : ℕ) : (ContDiffOnContDiffOnOpensPermData.reflImpl g M).act = fun τ => τ := rfl

theorem ContDiffOnContDiffOnOpensPermData.actIdentity_6 {M : ℕ} (Γ₂ Γ₁ : ContDiffOnContDiffOnOpensPermData g M) : (Γ₂.comp Γ₁).act = Γ₂.act ∘ Γ₁.act := rfl

end Arithmetic.AbelianHeights

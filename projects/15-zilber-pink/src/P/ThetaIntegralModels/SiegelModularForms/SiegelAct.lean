module
public import P.ThetaIntegralModels.SiegelModularForms.HfFderiv
public import P.ThetaIntegralModels.SiegelModularForms.HboundUnfold

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic.MatrixConditionSubmonoidSingleData

def ContDiffOnContDiffOnOpensPermData.siegelAct_2 {M : ℕ} (Γ Γ' : ContDiffOnContDiffOnOpensPermData g M) : ContDiffOnContDiffOnOpensPermData g M :=
  have hact : ∀ τ, SiegelImpl τ → SiegelImpl (Γ'.act τ) := fun τ hτ => by
    obtain ⟨y, hy, -⟩ := matrixIdentity_48 hτ 1
    rw [← hy, ← Γ'.hMatrixEqAct y]
    exact Γ'.mapsTo y.2
  { map := Γ.map ∘ Γ'.map
    contDiffOn := Γ.contDiffOn.comp Γ'.contDiffOn Γ'.mapsTo
    mapsTo := Γ.mapsTo.comp Γ'.mapsTo
    surjOn := Γ.surjOn.comp Γ'.surjOn
    act := Γ.act ∘ Γ'.act
    factor τ := Γ'.factor τ * Γ.factor (Γ'.act τ)
    hMatrixEqAct := fun x => by
      rw [Function.comp_apply, Γ.hMatrixEqAct ⟨Γ'.map x.1, Γ'.mapsTo x.2⟩, Γ'.hMatrixEqAct x,
        Function.comp_apply]
    map_none := fun x => by
      have h := Γ.map_none ⟨Γ'.map x.1, Γ'.mapsTo x.2⟩
      dsimp only at h
      rw [Function.comp_apply, h, Γ'.map_none x, Γ'.hMatrixEqAct x, mul_assoc]
    cNeZero := fun τ hτ => mul_ne_zero (Γ'.cNeZero τ hτ) (Γ.cNeZero _ (hact τ hτ))
    perm := Γ'.perm.trans Γ.perm
    equivPerm_10 := Γ'.equivPerm_10.trans Γ.equivPerm_10
    exponent a := Γ'.exponent a + Γ.exponent (Γ'.perm a)
    naturalInProof_9 := Γ'.naturalInProof_9 + Γ.naturalInProof_9
    naturalInProof_10 := Γ'.naturalInProof_10 + Γ.naturalInProof_10
    permEquivPerm := fun a s h => Γ.permEquivPerm _ _ (Γ'.permEquivPerm a s h)
    permInProof_2 := fun a b h => Γ.permInProof_2 _ _ (Γ'.permInProof_2 a b h)
    expEqIntermediateField := fun τ hτ a => by
      rw [Γ'.expEqIntermediateField τ hτ a, Γ.expEqIntermediateField _ (hact τ hτ), Equiv.trans_apply,
        Function.comp_apply, pow_add]
      ring
    matrixDetEqDet := fun τ hτ E => by
      rw [Γ'.matrixDetEqDet τ hτ E, Γ.matrixDetEqDet _ (hact τ hτ), Function.comp_apply,
        Finset.sum_add_distrib]
      have hp : Γ.perm ∘ Γ'.perm ∘ E = (Γ'.perm.trans Γ.perm) ∘ E := rfl
      have hs : ∑ i, Γ.exponent ((Γ'.perm ∘ E) i) = ∑ i, Γ.exponent (Γ'.perm (E i)) := rfl
      rw [hp, hs, pow_add, pow_add, pow_add, mul_pow]
      ring
    opensLinearMap := fun x => by
      have h := fderiv_comp x.1
        ((Γ.contDiffOn.contDiffAt ((opensInProof g).isOpen.mem_nhds (Γ'.mapsTo x.2))).differentiableAt (by simp))
        ((Γ'.contDiffOn.contDiffAt ((opensInProof g).isOpen.mem_nhds x.2)).differentiableAt (by simp))
      rw [h, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, Γ'.opensLinearMap x,
        Γ.opensLinearMap ⟨Γ'.map x.1, Γ'.mapsTo x.2⟩, Γ'.hMatrixEqAct x, pow_add, mul_pow]
      ring }

theorem ContDiffOnContDiffOnOpensPermData.siegelActEqPreimage {M : ℕ} (Γ Γ' : ContDiffOnContDiffOnOpensPermData g M) (F : subalgebraOpens g) :
    (Γ.siegelAct_2 Γ').preimageImpl F = Γ'.preimageImpl (Γ.preimageImpl F) :=
  rfl

private theorem valueNeZero_566 (M : ℕ) : expInProof_7 M ≠ 0 := exp_ne_zero _

theorem ContDiffOnContDiffOnOpensPermData.injectivePreimage {M : ℕ} (Γ : ContDiffOnContDiffOnOpensPermData g M) : Function.Injective Γ.preimageImpl := by
  refine (injective_iff_map_eq_zero Γ.preimageImpl).2 fun G hG => ?_
  obtain ⟨t, ht⟩ := siegelMatrix (g := g)
  let x : opensInProof g := ⟨fun o => o.elim 0 t, ht⟩
  have hd : (fderiv ℂ Γ.map x.1).det ≠ 0 := by
    change LinearMap.det (fderiv ℂ Γ.map x.1 : (arithmeticAbelianHeights_4 g → ℂ) →ₗ[ℂ] arithmeticAbelianHeights_4 g → ℂ) ≠ 0
    rw [Γ.opensLinearMap x]
    exact mul_ne_zero (pow_ne_zero _ (valueNeZero_566 M)) (pow_ne_zero _ (Γ.cNeZero _ x.2))
  have hs : HasStrictFDerivAt Γ.map
      ((fderiv ℂ Γ.map x.1).toContinuousLinearEquivOfDetNeZero hd : _ →L[ℂ] _) x.1 := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (Γ.contDiffOn.contDiffAt ((opensInProof g).isOpen.mem_nhds x.2)).hasStrictFDerivAt (by simp)
  have hn := hs.map_nhds_eq_of_equiv
  have hz : ∀ᶠ y in nhds x.1, subalgebraInProof_12.castSuccEqLast G (Γ.map y) = 0 := by
    filter_upwards [(opensInProof g).isOpen.mem_nhds x.2] with y hy
    rw [subalgebraInProof_12.subalgebraIdentity G ⟨Γ.map y, Γ.mapsTo hy⟩]
    exact congrArg (fun H : subalgebraOpens g => H.1 ⟨y, hy⟩) hG
  have hz' : ∀ᶠ z in nhds (Γ.map x.1), subalgebraInProof_12.castSuccEqLast G z = 0 := by
    rw [← hn]
    exact hz
  refine subalgebraInProof_12.fEqZero_7
    (fun y hy z hz a b ha hb hab => convexMatrix hy hz ha hb hab) G ⟨Γ.map x.1, Γ.mapsTo x.2⟩ ?_
  rw [nhds_subtype_eq_comap, Filter.eventually_comap]
  filter_upwards [hz'] with z hz y hy
  rw [← subalgebraInProof_12.subalgebraIdentity G y, hy]
  exact hz

theorem ContDiffOnContDiffOnOpensPermData.preimageInProof {M d : ℕ} (Γ : ContDiffOnContDiffOnOpensPermData g M) {F : subalgebraOpens g}
    (hF : MatrixOpensCondition d F) : MatrixOpensCondition d (Γ.preimageImpl F) := by
  obtain ⟨f, hf⟩ := hF
  refine ⟨fun τ => Γ.factor τ ^ d * f (Γ.act τ), fun x => ?_⟩
  change F.1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩ = _
  have h := hf ⟨Γ.map x.1, Γ.mapsTo x.2⟩
  dsimp only at h
  rw [h, Γ.map_none x, Γ.hMatrixEqAct x, mul_pow, mul_assoc]

theorem ContDiffOnContDiffOnOpensPermData.expIdentity_61 {M : ℕ} (Γ : ContDiffOnContDiffOnOpensPermData g M) (x : opensInProof g) :
    ‖fun a => (expInProof_5 M a).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩‖ = ‖fun a => (expInProof_5 M a).1 x‖ := by
  have hr : ‖expInProof_7 M‖ = 1 := by
    have h : 2 * Real.pi * I / (8 * (M : ℂ) ^ 2) = ((2 * Real.pi / (8 * (M : ℝ) ^ 2) : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [expInProof_7, h, norm_exp_ofReal_mul_I]
  have he : ∀ a, ‖(expInProof_5 M a).1 x‖ =
      ‖(expInProof_5 M (Γ.perm a)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩‖ := fun a => by
    have h := congrArg (fun H : subalgebraOpens g => H.1 x) (Γ.expEqExponent a)
    change (expInProof_5 M a).1 x =
      expInProof_7 M ^ Γ.exponent a * (expInProof_5 M (Γ.perm a)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩ at h
    rw [h, norm_mul, norm_pow, hr, one_pow, one_mul]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => ?_)
  · have hb := he (Γ.perm.symm b)
    rw [Equiv.apply_symm_apply] at hb
    rw [← hb]
    exact norm_le_pi_norm (fun a => (expInProof_5 M a).1 x) _
  · rw [he a]
    exact norm_le_pi_norm (fun a => (expInProof_5 M a).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩) _

end Arithmetic.AbelianHeights

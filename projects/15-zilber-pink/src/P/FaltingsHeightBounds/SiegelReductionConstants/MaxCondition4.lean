module
public import P.FaltingsHeightBounds.SiegelReductionConstants.MaxCondition
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition2

public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private def toFunExp (A : Matrix (Fin g) (Fin g) ℂ) (ε : Fin g → ℂ) (q : (Fin g → ℂ) → ℂ)
    (k : ℕ) : ((Fin g → ℂ) → ℂ) →ₗ[ℂ] ((Fin g → ℂ) → ℂ) where
  toFun f z := exp (k * q z) * f (A *ᵥ z + ε)
  map_add' f h := by
    funext z
    simp only [Pi.add_apply]
    ring
  map_smul' c f := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private lemma addEqMul_37 (A : Matrix (Fin g) (Fin g) ℂ) (ε : Fin g → ℂ)
    (q : (Fin g → ℂ) → ℂ) (a b : ℕ) (f h : (Fin g → ℂ) → ℂ) :
    toFunExp A ε q (a + b) (f * h) = toFunExp A ε q a f * toFunExp A ε q b h := by
  funext z
  simp only [toFunExp, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply, Nat.cast_add, add_mul,
    Complex.exp_add]
  ring

private lemma expEqF (A : Matrix (Fin g) (Fin g) ℂ) (hA : IsUnit A.det)
    (ε : Fin g → ℂ) (q : (Fin g → ℂ) → ℂ) (k : ℕ) (F : (Fin g → ℂ) → ℂ) :
    toFunExp A ε q k
      (fun w => exp (-(k * q (A⁻¹ *ᵥ (w - ε)))) * F (A⁻¹ *ᵥ (w - ε))) = F := by
  funext z
  have hz : A⁻¹ *ᵥ (A *ᵥ z + ε - ε) = z := by
    rw [add_sub_cancel_right, mulVec_mulVec, nonsing_inv_mul A hA, one_mulVec]
  simp only [toFunExp, LinearMap.coe_mk, AddHom.coe_mk, hz, ← mul_assoc,
    ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

theorem maxCondition_11 : ThetaEmbeddingBounds.MaxCondition_26 := by
  intro c₀ L toBlocksInProof_3 hRed clsInProof_10 dvdTrans_2 g
  obtain ⟨hc, hred⟩ := hRed g
  have hN := clsInProof_10 g _ hc
  beta_reduce
  generalize L g (c₀ g) = N₀ at hN ⊢
  generalize c₀ g = c at hc hred hN
  intro a b ha hb τ hτ F hF
  have ha0 : 0 < a := lt_of_lt_of_le Nat.one_pos (le_of_max_le_right ha)
  have hb0Impl : 0 < b := lt_of_lt_of_le Nat.one_pos (le_of_max_le_right hb)
  obtain ⟨γ, hγ, hsmoothInProof_4⟩ := hred τ hτ
  have hSiegelIdentity : SiegelImpl (matrixInProof_70 γ τ) := (toBlocksInProof_3 g γ hγ τ hτ).2.1
  obtain ⟨A, ε, q, hA, hT⟩ := dvdTrans_2 g γ hγ τ hτ
  set T := toFunExp A ε q
  set F' : (Fin g → ℂ) → ℂ :=
    fun w => exp (-(((a + b : ℕ) : ℂ) * q (A⁻¹ *ᵥ (w - ε)))) * F (A⁻¹ *ᵥ (w - ε))
  have hAddIdentity_178 : T (a + b) F' = F := expEqF A hA ε q (a + b) F
  have hF' : DifferentiableExpCondition_4 (a + b) (matrixInProof_70 γ τ) F' := by
    refine (hT (a + b) (Nat.add_pos_left ha0 b) F').2 ?_
    have : (fun z => exp (((a + b : ℕ) : ℂ) * q z) * F' (A *ᵥ z + ε)) = T (a + b) F' := rfl
    rw [this, hAddIdentity_178]
    exact hF
  have hmem : F' ∈ submoduleInProof_142 a b (matrixInProof_70 γ τ) :=
    hN a b (le_of_max_le_left ha) (le_of_max_le_left hb) _ hSiegelIdentity hsmoothInProof_4 F' hF'
  have hle : submoduleInProof_142 a b (matrixInProof_70 γ τ) ≤
      (submoduleInProof_142 a b τ).comap (T (a + b)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨f, h, hf, hh, rfl⟩
    refine Submodule.subset_span ⟨T a f, T b h, (hT a ha0 f).1 hf, (hT b hb0Impl h).1 hh, ?_⟩
    exact addEqMul_37 A ε q a b f h
  have := hle hmem
  rwa [Submodule.mem_comap, hAddIdentity_178] at this

end Arithmetic.AbelianHeights

module
public import P.ThetaIntegralModels.SiegelModularForms.BoundedDegree
public import P.ThetaIntegralModels.SiegelModularForms.EquivPerm
public import P.ThetaIntegralModels.SiegelModularForms.HboundUnfold

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.SpecialLinearGroupData

open Matrix Complex Arithmetic.MatrixConditionSubmonoidSingleData

variable {g M : ℕ}

def expInProof_71 (κ : EquivPermCarrier_2 g M) (a : CharZeroDerivationRankGermData g M) : subalgebraOpens g :=
  expInProof_7 M ^ (κ.2.1 a).val • expInProof_5 M (κ.1 a)

def subalgebraOpens_33 (κ : EquivPermCarrier_2 g M) (E : Fin g → CharZeroDerivationRankGermData g M) : subalgebraOpens g :=
  expInProof_7 M ^ (κ.2.2.1 + ∑ i, κ.2.1 (E i)).val • subalgebraOpens_4 M (κ.1 ∘ E)

def frameInProof_59 (κ : EquivPermCarrier_2 g M) (f : Frame g M) : subalgebraOpens g :=
  expInProof_7 M ^ (κ.2.2.2 + ∑ s, κ.2.1 (f s)).val • subalgebraOpens_3 M (κ.1 ∘ f)

private theorem powEqOne_29 {M : ℕ} (hM : 0 < M) : expInProof_7 M ^ (8 * M ^ 2) = 1 := by
  rw [expInProof_7, ← Complex.exp_nat_mul]
  have h : ((8 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = 2 * Real.pi * I := by
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    push_cast
    field_simp
  rw [h, Complex.exp_two_pi_mul_I]

private theorem zModEqPow_20 {M : ℕ} (hM : 0 < M) (k : ℕ) :
    expInProof_7 M ^ (k : ZMod (8 * M ^ 2)).val = expInProof_7 M ^ k := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod k (8 * M ^ 2), pow_add, pow_mul, powEqOne_29 hM, one_pow, one_mul]

private theorem prodIdentity_56 (c : arithmeticAbelianHeights_4 g → ℂ) (F : arithmeticAbelianHeights_4 g → subalgebraOpens g) :
    subalgebraOpens_5 (fun s => c s • F s) = (∏ s, c s) • subalgebraOpens_5 F := by
  have h : subalgebraInProof_12.matrixDependent (fun s => c s • F s) =
      algebraMap ℂ (subalgebraOpens g) (∏ s, c s) * subalgebraInProof_12.matrixDependent F := by
    unfold subalgebraInProof_12.matrixDependent
    rw [map_prod, ← Matrix.det_mul_column]
    congr 1
    refine Matrix.ext fun s t => ?_
    simp only [Matrix.of_apply]
    rw [Derivation.map_smul, Algebra.smul_def]
  unfold subalgebraOpens_5
  rw [h]
  simp only [Algebra.smul_def]
  ring

theorem preimageEqExp (hM : 0 < M) (Γ : ContDiffOnContDiffOnOpensPermData g M) (a : CharZeroDerivationRankGermData g M) :
    Γ.preimageImpl (expInProof_71 Γ.equivPerm_13 a) = expInProof_5 M a := by
  rw [expInProof_71, ContDiffOnContDiffOnOpensPermData.equivPerm_13, zModEqPow_20 hM, map_smul, ← Γ.expEqExponent a]

theorem preimageIdentity_3 (hM : 0 < M) (Γ : ContDiffOnContDiffOnOpensPermData g M) (E : Fin g → CharZeroDerivationRankGermData g M) :
    Γ.preimageImpl (subalgebraOpens_33 Γ.equivPerm_13 E) = subalgebraOpens_4 M E := by
  have hk : ((Γ.naturalInProof_10 : ZMod (8 * M ^ 2)) + ∑ i, (Γ.exponent (E i) : ZMod (8 * M ^ 2))) =
      ((Γ.naturalInProof_10 + ∑ i, Γ.exponent (E i) : ℕ) : ZMod (8 * M ^ 2)) := by
    push_cast
    rfl
  change Γ.preimageImpl (expInProof_7 M ^ ((Γ.naturalInProof_10 : ZMod (8 * M ^ 2)) +
    ∑ i, (Γ.exponent (E i) : ZMod (8 * M ^ 2))).val • subalgebraOpens_4 M (Γ.perm ∘ E)) = _
  rw [hk, zModEqPow_20 hM, map_smul, ← Γ.subalgebraOpensEqExponent E]

theorem preimageIdentity_2 (hM : 0 < M) (Γ : ContDiffOnContDiffOnOpensPermData g M) (f : Frame g M) :
    Γ.preimageImpl (frameInProof_59 Γ.equivPerm_13 f) = subalgebraOpens_3 M f := by
  have key : subalgebraOpens_3 M f = expInProof_7 M ^ (Γ.naturalInProof_9 + ∑ s, Γ.exponent (f s)) •
      Γ.preimageImpl (subalgebraOpens_3 M (Γ.perm ∘ f)) := by
    have hθ : (fun s => expInProof_5 M (f s)) =
        fun s => expInProof_7 M ^ Γ.exponent (f s) • Γ.preimageImpl (expInProof_5 M (Γ.perm (f s))) :=
      funext fun s => Γ.expEqExponent (f s)
    rw [subalgebraOpens_3, hθ, prodIdentity_56, Γ.subalgebraOpensEqPreimage, smul_smul,
      Finset.prod_pow_eq_pow_sum, ← pow_add, add_comm]
    rfl
  have hk : ((Γ.naturalInProof_9 : ZMod (8 * M ^ 2)) + ∑ s, (Γ.exponent (f s) : ZMod (8 * M ^ 2))) =
      ((Γ.naturalInProof_9 + ∑ s, Γ.exponent (f s) : ℕ) : ZMod (8 * M ^ 2)) := by
    push_cast
    rfl
  change Γ.preimageImpl (expInProof_7 M ^ ((Γ.naturalInProof_9 : ZMod (8 * M ^ 2)) +
    ∑ s, (Γ.exponent (f s) : ZMod (8 * M ^ 2))).val • subalgebraOpens_3 M (Γ.perm ∘ f)) = _
  rw [hk, zModEqPow_20 hM, map_smul, ← key]

end Arithmetic.AbelianHeights.SpecialLinearGroupData

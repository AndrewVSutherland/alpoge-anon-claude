module
public import P.ThetaIntegralModels.SiegelModularForms.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic.MatrixConditionSubmonoidSingleData

private theorem mulIdentity_129 (c : ℂ) (F : subalgebraOpens g) (x : opensInProof g) : (c • F).1 x = c * F.1 x := rfl

private theorem subalgebraOpensEqCard (F : arithmeticAbelianHeights_4 g → subalgebraOpens g) (x : opensInProof g) :
    (subalgebraOpens_5 F).1 x = ((2 * Real.pi * I) ^ Fintype.card (arithmeticAbelianHeights g))⁻¹ *
      (x.1 none ^ (2 * g + 3) * (subalgebraInProof_12.matrixDependent F).1 x) := rfl

private theorem ContDiffOnContDiffOnOpensPermData.preimageEqMapsTo {M : ℕ} (Γ : ContDiffOnContDiffOnOpensPermData g M) (F : subalgebraOpens g) (x : opensInProof g) :
    (Γ.preimageImpl F).1 x = F.1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩ := rfl

private theorem valueEqAlgebraMap_2 (x : opensInProof g) (F : subalgebraOpens g) : subalgebraInProof_12.valueImpl x F = F.1 x := rfl

private theorem regAtEqMvPolynomial {σ : Type} (v : σ → subalgebraOpens g) (P : MvPolynomial σ ℚ) (x : opensInProof g) :
    subalgebraInProof_12.valueImpl x (MvPolynomial.aeval v P) = MvPolynomial.aeval (fun i => (v i).1 x) P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def]
  have h := MvPolynomial.eval₂_comp_left (subalgebraInProof_12.valueImpl x).toRingHom (algebraMap ℚ (subalgebraOpens g)) v P
  rw [RingHom.ext_rat ((subalgebraInProof_12.valueImpl x).toRingHom.comp (algebraMap ℚ (subalgebraOpens g))) (algebraMap ℚ ℂ)] at h
  exact h

private theorem aevalEqAlgebraMap_3 {σ A : Type} [CommRing A] [Algebra ℚ A]
    {P : MvPolynomial σ ℚ} {d : ℕ}
    (hP : P.IsHomogeneous d) (a : A) (v : σ → A) :
    MvPolynomial.aeval (fun i => a * v i) P = a ^ d * MvPolynomial.aeval v P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [hP.degree_eq_sum_deg_support hs, ← Finset.prod_pow_eq_pow_sum]
  simp_rw [mul_pow, Finset.prod_mul_distrib]
  ring

private theorem normEqOne_19 (M : ℕ) : ‖expInProof_7 M‖ = 1 := by
  have h : 2 * Real.pi * I / (8 * (M : ℂ) ^ 2) = ((2 * Real.pi / (8 * (M : ℝ) ^ 2) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [expInProof_7, h, norm_exp_ofReal_mul_I]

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

theorem ContDiffOnContDiffOnOpensPermData.subalgebraOpensEqPreimage {M : ℕ} (Γ : ContDiffOnContDiffOnOpensPermData g M) (F : arithmeticAbelianHeights_4 g → subalgebraOpens g) :
    subalgebraOpens_5 (fun s => Γ.preimageImpl (F s)) =
      expInProof_7 M ^ Γ.naturalInProof_9 • Γ.preimageImpl (subalgebraOpens_5 F) := by
  apply Subtype.ext
  funext x
  have hj : (subalgebraInProof_12.matrixDependent fun s => Γ.preimageImpl (F s)).1 x =
      (subalgebraInProof_12.matrixDependent F).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩ *
        LinearMap.det (fderiv ℂ Γ.map x.1 : (arithmeticAbelianHeights_4 g → ℂ) →ₗ[ℂ] arithmeticAbelianHeights_4 g → ℂ) :=
    subalgebraInProof_12.subalgebraMatrixDependent Γ.map Γ.contDiffOn Γ.mapsTo F x
  change (subalgebraOpens_5 fun s => Γ.preimageImpl (F s)).1 x =
    expInProof_7 M ^ Γ.naturalInProof_9 * (subalgebraOpens_5 F).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩
  rw [subalgebraOpensEqCard, subalgebraOpensEqCard, hj, Γ.opensLinearMap x]
  change _ = _ * (_ * (Γ.map x.1 none ^ (2 * g + 3) * _))
  rw [Γ.map_none x]
  ring

theorem ContDiffOnContDiffOnOpensPermData.expEqExponent {M : ℕ} (Γ : ContDiffOnContDiffOnOpensPermData g M) (a : CharZeroDerivationRankGermData g M) :
    expInProof_5 M a = expInProof_7 M ^ Γ.exponent a • Γ.preimageImpl (expInProof_5 M (Γ.perm a)) := by
  apply Subtype.ext
  funext x
  have hx : SiegelImpl (matrixInProof_68 x.1) := x.2
  change (expInProof_5 M a).1 x = expInProof_7 M ^ Γ.exponent a * (expInProof_5 M (Γ.perm a)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩
  rw [expEqMatrix, expEqMatrix]
  change _ = _ * (Γ.map x.1 none * expInProof M (matrixInProof_68 (Γ.map x.1)) _)
  rw [Γ.map_none x, Γ.hMatrixEqAct x, Γ.expEqIntermediateField _ hx a]
  ring

theorem ContDiffOnContDiffOnOpensPermData.subalgebraOpensEqExponent {M : ℕ} (Γ : ContDiffOnContDiffOnOpensPermData g M) (E : Fin g → CharZeroDerivationRankGermData g M) :
    subalgebraOpens_4 M E =
      expInProof_7 M ^ (Γ.naturalInProof_10 + ∑ i, Γ.exponent (E i)) • Γ.preimageImpl (subalgebraOpens_4 M (Γ.perm ∘ E)) := by
  apply Subtype.ext
  funext x
  have hx : SiegelImpl (matrixInProof_68 x.1) := x.2
  change (subalgebraOpens_4 M E).1 x = expInProof_7 M ^ (Γ.naturalInProof_10 + ∑ i, Γ.exponent (E i)) *
    (subalgebraOpens_4 M (Γ.perm ∘ E)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩
  rw [subalgebraOpensEqMatrixDet, subalgebraOpensEqMatrixDet]
  change _ = _ * (Γ.map x.1 none ^ (g + 2) * matrixDet_5 M (matrixInProof_68 (Γ.map x.1)) _)
  rw [Γ.map_none x, Γ.hMatrixEqAct x, Γ.matrixDetEqDet _ hx E]
  ring

theorem ContDiffOnContDiffOnOpensPermData.exponentIdentity {M : ℕ} (Γ : ContDiffOnContDiffOnOpensPermData g M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : SiegelImpl τ) (f : Frame g M) :
    genFinsuppMembership M τ f = expInProof_7 M ^ (Γ.naturalInProof_9 + ∑ s, Γ.exponent (f s)) *
      Γ.factor τ ^ arithmeticAbelianHeights_2 g * genFinsuppMembership M (Γ.act τ) (Γ.perm ∘ f) := by
  obtain ⟨x, hMulNonnegIdentity_3, hx1⟩ := matrixIdentity_48 hτ 1
  have key : subalgebraOpens_3 M f = expInProof_7 M ^ (Γ.naturalInProof_9 + ∑ s, Γ.exponent (f s)) •
      Γ.preimageImpl (subalgebraOpens_3 M (Γ.perm ∘ f)) := by
    have hθ : (fun s => expInProof_5 M (f s)) =
        fun s => expInProof_7 M ^ Γ.exponent (f s) • Γ.preimageImpl (expInProof_5 M (Γ.perm (f s))) :=
      funext fun s => Γ.expEqExponent (f s)
    rw [subalgebraOpens_3, hθ, prodIdentity_56, Γ.subalgebraOpensEqPreimage, smul_smul,
      Finset.prod_pow_eq_pow_sum, ← pow_add, add_comm]
    rfl
  have h := congrArg (fun F : subalgebraOpens g => F.1 x) key
  change (subalgebraOpens_3 M f).1 x = expInProof_7 M ^ (Γ.naturalInProof_9 + ∑ s, Γ.exponent (f s)) *
    (subalgebraOpens_3 M (Γ.perm ∘ f)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩ at h
  rw [subalgebraOpensEqMatrix, subalgebraOpensEqMatrix] at h
  change _ = _ * (Γ.map x.1 none ^ arithmeticAbelianHeights_2 g * genFinsuppMembership M (matrixInProof_68 (Γ.map x.1)) _) at h
  rw [Γ.map_none x, Γ.hMatrixEqAct x, hMulNonnegIdentity_3, hx1, one_pow, one_mul, one_mul] at h
  rw [h]
  ring

theorem actFactor (h : ArithmeticAbelianHeightsCondition_7) : MatrixSiegelCondition_108 := by
  intro g
  obtain ⟨c, hc, hred⟩ := h g
  refine ⟨c, hc, fun M hM h4 τ hτ => ?_⟩
  obtain ⟨Γ, hΓ⟩ := hred M hM h4 τ hτ
  refine ⟨Γ.act τ, ‖Γ.factor τ‖, Γ.perm, Γ.equivPerm_10, hΓ, norm_pos_iff.2 (Γ.cNeZero τ hτ),
    Γ.permEquivPerm, fun a => ?_, fun f => ?_⟩
  · rw [Γ.expEqIntermediateField τ hτ a, norm_mul, norm_mul, norm_pow, normEqOne_19, one_pow, one_mul]
  · rw [Γ.exponentIdentity hτ f, norm_mul, norm_mul, norm_pow, norm_pow, normEqOne_19, one_pow, one_mul]

theorem expMembership_3 (M : ℕ) (c : CharZeroDerivationRankGermData g M) : expInProof_5 M c ∈ subalgebraSubalgebraOpens g M := by
  rw [subalgebraSubalgebraOpens, Algebra.mem_sInf]
  exact fun S hS => hS.2.1 c

theorem subalgebraOpensMembership_2 (M : ℕ) (E : Fin g → CharZeroDerivationRankGermData g M) :
    subalgebraOpens_4 M E ∈ subalgebraSubalgebraOpens g M := by
  rw [subalgebraSubalgebraOpens, Algebra.mem_sInf]
  exact fun S hS => hS.2.2.1 E

theorem algebraMapMembership_5 (M : ℕ) : algebraMap ℂ (subalgebraOpens g) (expInProof_7 M) ∈ subalgebraSubalgebraOpens g M := by
  rw [subalgebraSubalgebraOpens, Algebra.mem_sInf]
  exact fun S hS => hS.1

theorem subalgebraOpensMembership_3 {M : ℕ} {F : subalgebraOpens g} (hF : F ∈ subalgebraSubalgebraOpens g M) (f : Frame g M)
    (i : arithmeticAbelianHeights_4 g) : subalgebraOpens_5 (Function.update (fun s => expInProof_5 M (f s)) i F) ∈ subalgebraSubalgebraOpens g M := by
  rw [subalgebraSubalgebraOpens, Algebra.mem_sInf] at hF ⊢
  exact fun S hS => hS.2.2.2 F (hF S hS) f i

theorem subalgebraOpensMembership (M : ℕ) (f : Frame g M) : subalgebraOpens_3 M f ∈ subalgebraSubalgebraOpens g M := by
  have h := subalgebraOpensMembership_3 (expMembership_3 M (f none)) f none
  rwa [Function.update_eq_self] at h

private theorem mvPolynomialAeval_68 (M : ℕ) (P : MvPolynomial (CharZeroDerivationRankGermData g M) ℚ) :
    MvPolynomial.aeval (expInProof_5 (g := g) M) P ∈ subalgebraSubalgebraOpens g M := by
  have h : MvPolynomial.aeval (expInProof_5 (g := g) M) P ∈ Algebra.adjoin ℚ (Set.range (expInProof_5 (g := g) M)) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  refine Algebra.adjoin_le ?_ h
  rintro _ ⟨c, rfl⟩
  exact expMembership_3 M c

private theorem mvPolynomialIdentity_209 (M : ℕ) {P : MvPolynomial (CharZeroDerivationRankGermData g M) ℚ} {d : ℕ}
    (hP : P.IsHomogeneous d) (x : opensInProof g) :
    (MvPolynomial.aeval (expInProof_5 M) P).1 x =
      x.1 none ^ d * MvPolynomial.aeval (expInProof M (matrixInProof_68 x.1)) P := by
  rw [← valueEqAlgebraMap_2, regAtEqMvPolynomial]
  simp only [expEqMatrix]
  exact aevalEqAlgebraMap_3 hP (x.1 none) (expInProof M (matrixInProof_68 x.1))

private theorem subalgebraOpensEqMatrix_2 (M : ℕ) (x : opensInProof g) :
    (fun f => (subalgebraOpens_3 M f).1 x) = (x.1 none ^ arithmeticAbelianHeights_2 g) • genFinsuppMembership M (matrixInProof_68 x.1) := by
  funext f
  rw [subalgebraOpensEqMatrix, Pi.smul_apply, smul_eq_mul]

theorem hboundUnfold_2 (h : ArithmeticAbelianHeightsCondition_20) : ArithmeticAbelianHeightsCondition_147 := by
  intro g
  obtain ⟨M₀, hOneBound_23⟩ := h g
  refine ⟨M₀, fun M hM hDvdTransIdentity_3 h4 => ?_⟩
  have hB := (hOneBound_23 M hM hDvdTransIdentity_3 h4).2.2.2.1
  intro T P hP hbound
  obtain ⟨C, hC⟩ := hbound
  have hk : 0 < arithmeticAbelianHeights_2 g := by
    unfold arithmeticAbelianHeights_2
    positivity
  have hform : ∀ f : Frame g M,
      subalgebraOpens_3 M f ∈ subalgebraSubalgebraOpens g M ∧ MatrixOpensCondition (arithmeticAbelianHeights_2 g) (subalgebraOpens_3 M f) :=
    fun f => ⟨subalgebraOpensMembership M f, fun τ => genFinsuppMembership M τ f, subalgebraOpensEqMatrix M f⟩
  have hMvPolynomialIdentity_135 : MatrixOpensCondition (arithmeticAbelianHeights_2 g * T) (MvPolynomial.aeval (expInProof_5 M) P) :=
    ⟨fun τ => MvPolynomial.aeval (expInProof M τ) P, mvPolynomialIdentity_209 M hP⟩
  have hMvPolynomialBound : ∀ x : opensInProof g, ‖(MvPolynomial.aeval (expInProof_5 M) P).1 x‖ ≤
      C * ‖fun f => (subalgebraOpens_3 M f).1 x‖ ^ T := by
    intro x
    have hx : SiegelImpl (matrixInProof_68 x.1) := x.2
    have h0 : 0 ≤ ‖x.1 none‖ ^ (arithmeticAbelianHeights_2 g * T) := by positivity
    calc ‖(MvPolynomial.aeval (expInProof_5 M) P).1 x‖
        = ‖x.1 none‖ ^ (arithmeticAbelianHeights_2 g * T) * ‖MvPolynomial.aeval (expInProof M (matrixInProof_68 x.1)) P‖ := by
          rw [mvPolynomialIdentity_209 M hP x, norm_mul, norm_pow]
      _ ≤ ‖x.1 none‖ ^ (arithmeticAbelianHeights_2 g * T) * (C * ‖genFinsuppMembership M (matrixInProof_68 x.1)‖ ^ T) :=
          mul_le_mul_of_nonneg_left (hC _ hx) h0
      _ = C * ‖fun f => (subalgebraOpens_3 M f).1 x‖ ^ T := by
          rw [subalgebraOpensEqMatrix_2, norm_smul, norm_pow, mul_pow, ← pow_mul]
          ring
  obtain ⟨m, Q, hQ, heq⟩ := hB (Frame g M) (arithmeticAbelianHeights_2 g) T (subalgebraOpens_3 M) (MvPolynomial.aeval (expInProof_5 M) P)
    hform hk (mvPolynomialAeval_68 M P) hMvPolynomialIdentity_135 ⟨C, hMvPolynomialBound⟩
  refine ⟨m, Q, hQ, fun τ hτ => ?_⟩
  obtain ⟨x, hMulNonnegIdentity_3, hx1⟩ := matrixIdentity_48 hτ 1
  have hθ : ∀ c, (expInProof_5 M c).1 x = expInProof M τ c := fun c => by
    rw [expEqMatrix, hx1, hMulNonnegIdentity_3, one_mul]
  have hJImpl : ∀ f, (subalgebraOpens_3 M f).1 x = genFinsuppMembership M τ f := fun f => by
    rw [subalgebraOpensEqMatrix, hx1, hMulNonnegIdentity_3, one_pow, one_mul]
  have h0 := congrArg (subalgebraInProof_12.valueImpl x) heq
  simp only [map_add, map_sum, map_mul, map_pow, map_zero, regAtEqMvPolynomial, hθ, hJImpl] at h0
  exact h0

end Arithmetic.AbelianHeights

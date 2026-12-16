import P.SpecialClosureComplexity.AlgebraicDependenceBounds.SubringMvPolynomial2
import P.SpecialClosureComplexity.AuxiliaryModularForms.MatrixEqExp
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.Tower2
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.SignIsIntegralOne
import P.PureShimuraVarieties.DerivativeEstimates.BijDifferentiableOn

set_option autoImplicit false
noncomputable section
namespace PureShimura.AuxiliaryModularForms.subalgebraInProof_4
open Matrix Complex Asymptotics PureShimura.Z.subringInProof PureShimura.IsAlgebraicSubringCondition_2 PureShimura.IsAlgebraicSubringCondition_2.Q
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff MatrixTranslateIsSymmPhaseCases)
open W (aevalIff_2 CardCondition SubmoduleMvPolynomialCondition RankMatrixCondition EtaleCoordinates)
open E (snocLast)
variable {D : Dt} {κ : Type} [Fintype κ] {B B' : ℝ} {p E N : ℕ}
theorem generalPositionDominates {A κ : Type} [Fintype κ] {X : Set A} {B B' k a a'} {b : A → κ → ℂ} (h : SubmoduleMvPolynomialCondition X B k a b) (l : B ≤ B')
    (e : ∀ y ∈ X, a' y = a y) : SubmoduleMvPolynomialCondition X B' k a' b := h.imp fun _ q => ⟨q.1, q.2.1, fun y m => e y m ▸ q.2.2.1 y m, fun σ x t z =>
  (q.2.2.2 σ x t z).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 l) (by positivity))⟩
theorem cardCondition_3 {z : κ → ℂ} (h : CardCondition B z) (l : B ≤ B') : CardCondition B' z := h.imp_right (.imp fun _ a => ⟨a.1, fun i => W.ConsInjectiveIffLinearIndependentTheory.mono (a.2 i) l⟩)
theorem supIdentityEqNone {r M w Δ : ℕ} {z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} (h : RankMatrixCondition D M w z Δ) {x} (q : x ∈ D.X) : z x ≠ 0 :=
  (h.spanBoundLeK x q).elim fun a h e => h.1 (by rw [e, dotProduct_zero])
theorem etaleCoordinates_3 {z : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {Ξ s 𝔇} (h : EtaleCoordinates D z Ξ B s 𝔇) (l : B ≤ B') : EtaleCoordinates D z Ξ B' s 𝔇 :=
  ⟨h.1.imp fun _ a => ⟨fun i j => (a.1 i j).trans (Real.exp_le_exp.2 l), a.2⟩, h.2.1.imp fun _ a => ⟨a.1, W.ConsInjectiveIffLinearIndependentTheory.mono a.2.1 l,
    fun i => generalPositionDominates (a.2.2 i) l fun _ _ => rfl⟩, h.2.2.1.trans l, h.2.2.2.1, fun μ => W.ConsInjectiveIffLinearIndependentTheory.mono (h.2.2.2.2.1 μ) l, h.2.2.2.2.2⟩
theorem uniformPoints_5 {t : ℝ} (h : 2 ≤ t) (a : ℕ) : (a : ℝ) + 1 ≤ t ^ a := by
  linarith [one_add_mul_sub_le_pow (show -1 ≤ t by linarith) a, le_mul_of_one_le_right a.cast_nonneg (show 1 ≤ t - 1 by linarith)]
theorem aevalIffIdentity {a b c : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) (β : Matrix (Fin b) (Fin c) ℚ) (y : MatrixMvPolynomialCondition c ℝ) :
    aevalIff_2 (α * β) y = aevalIff_2 α (aevalIff_2 β y) :=
  (congrArg (· *ᵥ y) (Matrix.map_mul (f := Rat.castHom ℝ))).trans (mulVec_mulVec _ _ _).symm
theorem aevalIffEqArithmeticAction_2 (γ : memPts D.n) (y : MatrixMvPolynomialCondition D.n ℝ) : aevalIff_2 (isAlgebraicIff γ.1) y = arithmeticAction γ y := arithmeticActionIdentity_13 γ y
theorem mulIdentity_7 {n : ℕ} (γ δ : memPts n) : isAlgebraicIff (γ * δ).1 = isAlgebraicIff γ.1 * isAlgebraicIff δ.1 := map_mul (idealEqTop n) _ _
theorem invEqRightInvSubMembershipEq {n : ℕ} (γ : memPts n) : isAlgebraicIff γ⁻¹.1 * isAlgebraicIff γ.1 = 1 := mul_eq_one_comm.1 (mulEqOne_14 γ)
theorem ePosInProof_2 {C : D.BaseBaseIsAlgebraicYData} {v : MatrixSubmoduleArithmeticAction p} {x y} (h : MatrixTranslateIsSymmPhaseCases C v E N x y) : 0 < E :=
  let ⟨_, j, _, l, _⟩ := h 0 0 0 ⟨(AutomorphicForms.P.subalgebraInProof_6 D).zero_mem, fun _ _ => by simp, fun _ _ _ _ _ _ => by simp⟩ (isBigO_zero _ _)
  (pow_pos v.hp.1.pos j).trans_le l
theorem cardCondition_12 {C : D.BaseBaseIsAlgebraicYData} {k : snocLast} {y η} (m : y ∈ D.X) (h : C.DerivationMvPolynomialCondition k y η) : CardCondition η (C.θ 3 y) :=
  ⟨(b3Impl C).model.ne y m, h.2.imp fun _ a => ⟨a.1, fun i => (a.2 i).2⟩⟩
open MvPolynomial in
theorem cardCondition_13 {r : ℕ} {z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} {Ξ B s 𝔇} (h : EtaleCoordinates D z Ξ B s 𝔇) : (∀ i, SubmoduleMvPolynomialCondition D.X (B + 2 * r) 1 (s · i) z) ∧
    ∀ y ∈ D.X, ∀ η, CardCondition η (z y) → CardCondition (B + 2 * r + η) (s y) := by
  obtain ⟨⟨A, a, e⟩, ⟨d, d0, -, b⟩, -⟩ := h
  have k : ∀ i, SubmoduleMvPolynomialCondition D.X (B + 2 * r) 1 (s · i) z := fun i => W.NsmulLeNsmulLeftAddNsmulTheory.dominatesComap _ _ (r * Real.exp B) 1 1 _ _ {()} (fun _ => 0)
    (fun _ => -∑ j, C (A i j : ℂ) * X j) (fun _ _ => one_pos) (fun _ _ => ⟨(IsHomogeneous.sum _ _ _ fun _ _ =>
      isHomogeneous_C_mul_X _ _).neg, neg_mem (sum_mem fun j _ => mul_mem (W.NsmulLeNsmulLeftAddNsmulTheory.mapCMapXMem (isIntegral_intCast _)) (W.NsmulLeNsmulLeftAddNsmulTheory.mapXFactorialMem j))⟩)
    (fun y _ => by simp [e y, mulVec, dotProduct]) (by positivity) (fun σ x _ _ => by
      simp only [map_neg, norm_neg, map_sum, map_mul, map_intCast, eval₂Hom_X', Nat.sub_zero, pow_one]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (Real.exp B * ‖x‖) fun j _ => ?_).trans_eq (by
        rw [Finset.card_fin, nsmul_eq_mul, mul_assoc]))
      rw [norm_mul, norm_intCast]
      exact mul_le_mul (a i j) (norm_le_pi_norm x j) (norm_nonneg _) (Real.exp_pos _).le) (by
      rw [Finset.card_singleton, Nat.cast_one, one_add_one_eq_two, ← mul_assoc, Real.exp_add, mul_comm]
      exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (Real.exp_pos _).le)
  refine ⟨k, fun y m η ⟨n, t, t0, q⟩ => ⟨fun o => n (_root_.funext fun i => ?_), t, t0, fun i => by
    simpa only [pow_one, Nat.cast_one, one_mul] using actSmulExpAdd (valueNonposIsIntegral (k i) m) q⟩⟩
  have := (valueNonposIsIntegral (b i) m).2 (.refl ℂ)
  rw [o, show (RingEquiv.refl ℂ) ∘ (0 : Fin (complexDimension D.L D.y₀ + 1) → ℂ) = 0 from rfl, norm_zero, pow_one, mul_zero] at this
  exact (mul_eq_zero.1 (norm_le_zero_iff.1 this)).resolve_left d0

end PureShimura.AuxiliaryModularForms.subalgebraInProof_4

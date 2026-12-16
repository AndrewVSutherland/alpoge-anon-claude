module
public import P.ThetaIntegralModels.SiegelModularForms.NatDegreeIdentity
public import P.ThetaIntegralModels.SiegelModularForms.OpensLeExp
public import P.ThetaIntegralModels.SiegelModularForms.NormBound
public import P.ThetaIntegralModels.SiegelModularForms.InfG

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic.MatrixConditionSubmonoidSingleData

private theorem mvPolynomialGtCoeff {M : ℕ} (N : CoeffAlgebraicIndependentExpIhzData g M) (x : opensInProof g)
    (q : MvPolynomial (arithmeticAbelianHeights_4 g) ℂ) :
    (MvPolynomial.aeval (fun i => ∑ b, (N.coeff i b : ℂ) • expInProof_5 (g := g) M b) q).1 x =
      MvPolynomial.eval (fun i => (N.natDegreeIdentity i).1 x) q := by
  have h := congrArg (fun φ : MvPolynomial (arithmeticAbelianHeights_4 g) ℂ →ₐ[ℂ] ℂ => φ q)
    (MvPolynomial.comp_aeval (R := ℂ) (fun i => ∑ b, (N.coeff i b : ℂ) • expInProof_5 (g := g) M b)
      (subalgebraInProof_12.valueImpl x))
  simp only [AlgHom.comp_apply] at h
  change subalgebraInProof_12.valueImpl x _ = _
  rw [h, MvPolynomial.aeval_eq_eval₂Hom]
  rfl

theorem CoeffAlgebraicIndependentExpIhzData.opensGtExp {M : ℕ} (N : CoeffAlgebraicIndependentExpIhzData g M) : ∃ C : ℝ,
    ∀ x : opensInProof g, ‖fun a => (expInProof_5 M a).1 x‖ ≤ C * ‖fun i => (N.natDegreeIdentity i).1 x‖ := by
  have hC : ∀ a, ∃ C : ℝ, ∀ x : opensInProof g, ‖(expInProof_5 M a).1 x‖ ≤ C * ‖fun i => (N.natDegreeIdentity i).1 x‖ := by
    intro a
    obtain ⟨m, Q, -, hQ, heq⟩ := N.integral a
    obtain ⟨C, hC⟩ := normBoundInProof_53 m Q hQ
    refine ⟨C, fun x => hC _ _ ?_⟩
    have h := congrArg (subalgebraInProof_12.valueImpl x) heq
    simp only [map_add, map_sum, map_mul, map_pow, map_zero] at h
    simpa only [subalgebraInProof_12.valueImpl, AlgHom.comp_apply, Subalgebra.coe_val, Pi.evalAlgHom_apply,
      ← mvPolynomialGtCoeff N x] using h
  choose C hC using hC
  refine ⟨∑ a, max (C a) 0, fun x => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => (hC a x).trans ?_
  gcongr
  exact (le_max_left _ _).trans (Finset.single_le_sum (f := fun a => max (C a) 0)
    (fun b _ => le_max_right _ _) (Finset.mem_univ a))

private def OpensCondition {M : ℕ} (N : CoeffAlgebraicIndependentExpIhzData g M) (F : subalgebraOpens g) : Prop :=
  ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧ ∀ x : opensInProof g, ‖F.1 x‖ ≤ C * (1 + ‖fun i => (N.natDegreeIdentity i).1 x‖) ^ D

private theorem oneLeNorm_11 {ι : Type*} [Fintype ι] (w : ι → ℂ) : 1 ≤ 1 + ‖w‖ :=
  le_add_of_nonneg_right (norm_nonneg w)

private theorem normBoundInProof_112 {M : ℕ} {N : CoeffAlgebraicIndependentExpIhzData g M} {F : subalgebraOpens g} {C : ℝ} {D E : ℕ}
    (hC : 0 ≤ C) (hDE : D ≤ E) (h : ∀ x : opensInProof g, ‖F.1 x‖ ≤ C * (1 + ‖fun i => (N.natDegreeIdentity i).1 x‖) ^ D)
    (x : opensInProof g) : ‖F.1 x‖ ≤ C * (1 + ‖fun i => (N.natDegreeIdentity i).1 x‖) ^ E :=
  (h x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (oneLeNorm_11 _) hDE) hC)

private theorem OpensCondition.add {M : ℕ} {N : CoeffAlgebraicIndependentExpIhzData g M} {F G : subalgebraOpens g}
    (hF : OpensCondition N F) (hG : OpensCondition N G) : OpensCondition N (F + G) := by
  obtain ⟨C, D, hC, hF⟩ := hF
  obtain ⟨C', D', hC', hG⟩ := hG
  refine ⟨C + C', max D D', add_nonneg hC hC', fun x => ?_⟩
  calc ‖(F + G).1 x‖ ≤ ‖F.1 x‖ + ‖G.1 x‖ := norm_add_le _ _
    _ ≤ C * (1 + ‖fun i => (N.natDegreeIdentity i).1 x‖) ^ max D D' + C' * (1 + ‖fun i => (N.natDegreeIdentity i).1 x‖) ^ max D D' :=
      add_le_add (normBoundInProof_112 hC (le_max_left _ _) hF x) (normBoundInProof_112 hC' (le_max_right _ _) hG x)
    _ = _ := by ring

private theorem OpensCondition.mul {M : ℕ} {N : CoeffAlgebraicIndependentExpIhzData g M} {F G : subalgebraOpens g}
    (hF : OpensCondition N F) (hG : OpensCondition N G) : OpensCondition N (F * G) := by
  obtain ⟨C, D, hC, hF⟩ := hF
  obtain ⟨C', D', hC', hG⟩ := hG
  refine ⟨C * C', D + D', mul_nonneg hC hC', fun x => ?_⟩
  calc ‖(F * G).1 x‖ = ‖F.1 x‖ * ‖G.1 x‖ := norm_mul _ _
    _ ≤ (C * (1 + ‖fun i => (N.natDegreeIdentity i).1 x‖) ^ D) * (C' * (1 + ‖fun i => (N.natDegreeIdentity i).1 x‖) ^ D') :=
      mul_le_mul (hF x) (hG x) (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem opensConditionAlgebraMap {M : ℕ} (N : CoeffAlgebraicIndependentExpIhzData g M) (r : ℂ) :
    OpensCondition N (algebraMap ℂ (subalgebraOpens g) r) :=
  ⟨‖r‖, 0, norm_nonneg r, fun x => by simp⟩

private theorem opensConditionMembership {M : ℕ} {N : CoeffAlgebraicIndependentExpIhzData g M} (s : Finset ℕ) (G : ℕ → subalgebraOpens g)
    (hG : ∀ d ∈ s, OpensCondition N (G d)) : OpensCondition N (∑ d ∈ s, G d) := by
  induction s using Finset.induction_on with
  | empty => simpa using opensConditionAlgebraMap N 0
  | insert d s hd ih =>
    rw [Finset.sum_insert hd]
    exact (hG d (Finset.mem_insert_self d s)).add (ih fun e he => hG e (Finset.mem_insert_of_mem he))

theorem CoeffAlgebraicIndependentExpIhzData.opensLeNorm_2 {M : ℕ} {c : ℝ} (hL : FactorialConditionCondition g c M) :
    ∀ (N : CoeffAlgebraicIndependentExpIhzData g M) (F : subalgebraOpens g), F ∈ subalgebraInProof_40 g M → ∃ (C : ℝ) (D : ℕ),
      ∀ x : opensInProof g, ‖F.1 x‖ ≤ C * (1 + ‖fun i => (N.natDegreeIdentity i).1 x‖) ^ D := by
  intro N F hF
  obtain ⟨C₁, hC₁⟩ := N.opensGtExp
  have hform : ∀ (d : ℕ) (G : subalgebraOpens g), G ∈ subalgebraSubalgebraOpens g M → MatrixOpensCondition d G → OpensCondition N G := by
    intro d G hG differentiableAtInProof_33
    obtain ⟨K, hK⟩ := opensLeExp hL d G hG differentiableAtInProof_33
    refine ⟨max K 0 * max C₁ 0 ^ d, d, by positivity, fun x => ?_⟩
    have hθ : ‖fun a => (expInProof_5 M a).1 x‖ ≤ max C₁ 0 * (1 + ‖fun i => (N.natDegreeIdentity i).1 x‖) :=
      (hC₁ x).trans (mul_le_mul (le_max_left _ _) (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
        (le_max_right _ _))
    calc ‖G.1 x‖ ≤ K * ‖fun a => (expInProof_5 M a).1 x‖ ^ d := hK x
      _ ≤ max K 0 * ‖fun a => (expInProof_5 M a).1 x‖ ^ d := by gcongr; exact le_max_left _ _
      _ ≤ max K 0 * (max C₁ 0 * (1 + ‖fun i => (N.natDegreeIdentity i).1 x‖)) ^ d := by gcongr
      _ = _ := by rw [mul_pow, mul_assoc]
  have hP : OpensCondition N F := by
    refine Algebra.adjoin_induction (p := fun F _ => OpensCondition N F) (fun G hG => ?_)
      (opensConditionAlgebraMap N) (fun _ _ _ _ hF hG => hF.add hG) (fun _ _ _ _ hF hG => hF.mul hG) hF
    obtain ⟨D, G', hG', rfl⟩ := subalgebraAlgebraMapMem g M G hG
    exact opensConditionMembership _ _ fun d _ => hform d (G' d) (hG' d).1 (hG' d).2
  obtain ⟨C, D, -, hCD⟩ := hP
  exact ⟨C, D, hCD⟩

theorem CoeffAlgebraicIndependentExpIhzData.normLeOfComplex (h : ArithmeticAbelianHeightsCondition_7) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M →
    4 ∣ M → ∀ (N : CoeffAlgebraicIndependentExpIhzData g M) (F : subalgebraOpens g), F ∈ subalgebraInProof_40 g M → ∃ (C : ℝ) (D : ℕ),
      ∀ x : opensInProof g, ‖F.1 x‖ ≤ C * (1 + ‖fun i => (N.natDegreeIdentity i).1 x‖) ^ D := by
  obtain ⟨c, M₀, hOneBound_23⟩ := existsRangeMemRange h g
  exact ⟨M₀, fun M hMulEqOne_2 hM h4 N F hF => N.opensLeNorm_2 (hOneBound_23 M hMulEqOne_2 hM h4) F hF⟩

end Arithmetic.AbelianHeights

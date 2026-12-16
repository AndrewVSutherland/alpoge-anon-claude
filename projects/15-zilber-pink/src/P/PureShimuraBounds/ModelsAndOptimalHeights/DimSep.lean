import P.PureShimuraBounds.ModelsAndOptimalHeights.RelIndexAnalyticAt
import P.PureShimuraVarieties.DerivativeEstimates.BijDifferentiableOn

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.SepSmulRightInjectiveTheory.InvInvZpowNegOneTheory
open PureShimura
open mvPolynomialInProof_2 (matrixInProof_18)
open AutomorphicForms (adjoinEqA idealInProof BasisAevalIdentityCondition SubalgebraCastGtCondition)
open AutomorphicForms.P (arithmeticActionMembership arithmeticActionIdentity mulIdentity_14 valuationSubringValuation mvPolynomialEqSum)

section
variable {D : Dt} {w : ℕ} {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} {y : MatrixMvPolynomialCondition D.n ℝ} {γ δ : memPts D.n} (cn : BasisAevalIdentityCondition)
include cn
theorem idealEqCastGt (h : ArithmeticActionCondition_2 D.L D.y₀ γ) (hy : y ∈ D.X) : idealInProof D δ w f (arithmeticAction γ y) = D.castGt (adjoinEqA D γ) y ^ w * idealInProof D (δ * γ) w f y := by
  rw [idealInProof, idealInProof, arithmeticActionIdentity, mulIdentity_14, (valuationSubringValuation cn h hy).2.1, mul_pow, ← mul_div_assoc, mul_comm (D.castGt (adjoinEqA D γ) y ^ w),
    mul_div_mul_right _ _ (pow_ne_zero _ (valuationSubringValuation cn h hy).1)]
theorem idealIdentity_23 {Γ : Subgroup (memPts D.n)} (l : matrixInProof_18 D Γ w f) (m : δ ∈ Γ) (d : ArithmeticActionCondition_2 D.L D.y₀ δ) (h : ArithmeticActionCondition_2 D.L D.y₀ γ) (hy : y ∈ D.X) :
    idealInProof D (δ * γ) w f y = idealInProof D γ w f y := by
  rw [idealInProof, idealInProof, arithmeticActionIdentity, mulIdentity_14, (valuationSubringValuation cn h hy).2.1, mul_pow, l δ m _ (arithmeticActionMembership h hy),
    mul_div_mul_left _ _ (pow_ne_zero _ (valuationSubringValuation cn d (arithmeticActionMembership h hy)).1)]
end

theorem isUnitGtElim {A : Type} (Y : Set A) (S : (A → ℂ) → Prop) (d : ℕ)
    (h : ∀ n (f : A → Fin n → ℂ), (∀ i, S (f · i)) → (LinearIndependent ℂ fun i (y : Y) => f y i) → n ≤ d) :
    ∃ m ≤ d, ∃ f : A → Fin m → ℂ, (∀ i, S (f · i)) ∧ ∀ φ, S φ → ∃ c : Fin m → ℂ, ∀ y ∈ Y, φ y = ∑ i, c i * f y i := by
  classical
  let T : ℕ → Prop := fun n => ∃ f : A → Fin n → ℂ, (∀ i, S (f · i)) ∧ LinearIndependent ℂ fun i (y : Y) => f y i
  obtain ⟨f, a, b⟩ : T (Nat.findGreatest T d) := Nat.findGreatest_spec d.zero_le ⟨fun _ => Fin.elim0, fun i => i.elim0, linearIndependent_empty_type⟩
  refine ⟨_, Nat.findGreatest_le d, f, a, fun φ p => ?_⟩
  have m : (fun y : Y => φ y) ∈ Submodule.span ℂ (Set.range fun i (y : Y) => f y i) := by
    by_contra n
    have t : T (Nat.findGreatest T d + 1) := ⟨fun y => Fin.cons (φ y) (f y), fun i => Fin.cases p a i, by
      convert linearIndependent_finCons.2 ⟨b, n⟩ using 1
      funext i
      refine Fin.cases rfl (fun _ => rfl) i⟩
    obtain ⟨f', a', b'⟩ := id t
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (h _ f' a' b') t
  obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 m
  exact ⟨c, fun y hy => (congrFun e ⟨y, hy⟩).symm.trans (by simp)⟩

theorem dimSep (cn : BasisAevalIdentityCondition) (mulBoundInProof : SubalgebraCastGtCondition) (lv : F.CanonicalHeightsImpl) : SubMembershipRelIndexCondition := fun D M w d Γ le _ ixImpl dim sep => by
  have auImpl : ∀ g : D.subMembership M, ArithmeticActionCondition_2 D.L D.y₀ g.1 := fun g => (((lv D M).1 g.1).1 g.2).1
  obtain ⟨m, minpolyIdentity, f, a, b⟩ := isUnitGtElim D.X (fun φ => φ ∈ D.castGtDet ∧ matrixInProof_18 D Γ w φ) d fun n f a b => dim n f (fun i =>
    let ⟨⟨p, B, c, q⟩, l⟩ := a i
    ⟨⟨p, B, c, fun y hy => q y hy.1⟩, fun γ hγ _ y hy => l γ hγ y hy.1⟩) b
  let H := Γ.subgroupOf (D.subMembership M)
  let φ : D.subMembership M ⧸ H ≃ Fin (Γ.relIndex (D.subMembership M)) := Nat.equivFinOfCardPos ixImpl
  let U : D.subMembership M → MatrixMvPolynomialCondition D.n ℝ → Fin m → ℂ := fun g y i => idealInProof D g⁻¹.1 w (f · i) y
  have u1 : ∀ g g' : D.subMembership M, ∀ y ∈ D.X, U g y = U g' y ↔ (g : D.subMembership M ⧸ H) = g' := fun g g' y hy => by
    rw [QuotientGroup.eq]
    refine ⟨fun e => by_contra fun n => ?_, fun e => funext fun i => ?_⟩
    · obtain ⟨ψ, p1, p2, p3Impl, primrecGtPair⟩ := sep _ (arithmeticActionMembership (auImpl g'⁻¹) hy)
      obtain ⟨c, q⟩ := b ψ ⟨p1, p2⟩
      have s : ∀ x : D.subMembership M, idealInProof D x⁻¹.1 w ψ y = ∑ i, c i * U x y i := fun x => by
        simp only [U, idealInProof, q _ (arithmeticActionMembership (auImpl x⁻¹) hy), Finset.sum_div, mul_div_assoc]
      have z := primrecGtPair _ (g⁻¹ * g').2 n
      rw [← arithmeticActionIdentity, ← Subgroup.coe_mul, mul_inv_cancel_right] at z
      have r := s g
      rw [e, ← s g', idealInProof, z, zero_div] at r
      exact div_ne_zero p3Impl (pow_ne_zero _ (valuationSubringValuation cn (auImpl g'⁻¹) hy).1) r.symm
    · have := idealIdentity_23 cn (a i).2 (δ := (g⁻¹ * g').1) e (auImpl _) (auImpl g'⁻¹) hy
      rwa [← Subgroup.coe_mul, mul_inv_cancel_right] at this
  let u : MatrixMvPolynomialCondition D.n ℝ → Fin (Γ.relIndex (D.subMembership M)) → Fin m → ℂ := fun y q => U (φ.symm q).out y
  have inj : ∀ y ∈ D.X, Function.Injective (u y) := fun y hy q q' e => φ.symm.injective (by
    have := (u1 _ _ y hy).1 e
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this)
  have mv : ∀ (γ : D.subMembership M) q, SubgroupEquivSubmoduleCondition D w u γ.1 q (φ (γ⁻¹ • φ.symm q)) := fun γ q y hy => by
    have e : U (γ⁻¹ * (φ.symm q).out) y = u y (φ (γ⁻¹ • φ.symm q)) := (u1 _ _ y hy).2 (by
      rw [QuotientGroup.out_eq', Equiv.symm_apply_apply]
      exact MulAction.Quotient.mk_smul_out H γ⁻¹ _)
    rw [← e]
    funext i
    have := idealEqCastGt cn (w := w) (f := (f · i)) (δ := (φ.symm q).out⁻¹.1) (auImpl γ) hy
    rw [← Subgroup.coe_mul, show (φ.symm q).out⁻¹ * γ = (γ⁻¹ * (φ.symm q).out)⁻¹ by rw [mul_inv_rev, inv_inv]] at this
    exact this
  have finsuppAntidiagIffDegree : ∀ γ : D.subMembership M, SubgroupEquivSubmoduleCondition D w u γ.1 (φ (1 : D.subMembership M)) (φ (γ⁻¹ : D.subMembership M)) := fun γ => by
    have := mv γ (φ (1 : D.subMembership M))
    rwa [Equiv.symm_apply_apply, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at this
  refine ⟨m, minpolyIdentity, u, φ (1 : D.subMembership M), ⟨fun q i => ((mulBoundInProof D).2.2 _ w _ (auImpl _)).1 (a i).1, fun γ hγ =>
    ⟨(φ.symm.trans (MulAction.toPerm (⟨γ, hγ⟩ : D.subMembership M)⁻¹)).trans φ, mv ⟨γ, hγ⟩⟩⟩, inj, le, fun γ hγ => ⟨fun p => ?_, fun p => ?_⟩,
    fun q => ⟨_, (φ.symm q).out⁻¹.2, ?_⟩⟩
  · have := finsuppAntidiagIffDegree ⟨γ, hγ⟩
    rwa [show (((⟨γ, hγ⟩ : D.subMembership M)⁻¹ : D.subMembership M) : D.subMembership M ⧸ H) = (1 : D.subMembership M) from QuotientGroup.eq.2 (by rw [inv_inv, mul_one]; exact p)] at this
  · have e := smul_right_injective _ (pow_ne_zero w (valuationSubringValuation cn (auImpl ⟨γ, hγ⟩) mvPolynomialEqSum).1) ((finsuppAntidiagIffDegree ⟨γ, hγ⟩ _ mvPolynomialEqSum).symm.trans (p _ mvPolynomialEqSum))
    have := QuotientGroup.eq.1 (φ.injective (inj _ mvPolynomialEqSum e))
    rwa [inv_inv, mul_one] at this
  · have := finsuppAntidiagIffDegree (φ.symm q).out⁻¹
    rwa [inv_inv, QuotientGroup.out_eq', Equiv.apply_symm_apply] at this

end PureShimuraBounds.SepSmulRightInjectiveTheory.InvInvZpowNegOneTheory

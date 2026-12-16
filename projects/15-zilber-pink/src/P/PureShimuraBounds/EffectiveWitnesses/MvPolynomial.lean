import P.PureShimuraBounds.EffectiveWitnesses.SubmoduleIsHomogeneousCondition
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.BSpan
import P.PureShimuraVarieties.HermitianSymmetricDomains.BoundedDegreeRename

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.NumberFieldFullCondition
open PureShimura ValInvImpTheory Matrix MvPolynomial PureShimura.IsAlgebraicSubringCondition_2.Q PureShimura.AlgebraicCoordinates.T PureShimura.Z.subringInProof
open W (PowLePowRightOneLeTwoCondition CardCondition KeepKeepData)

theorem evalIdentity_65 {Y : Type} (X : Set Y) {r : ℕ} (θ : Y → Fin r → ℂ) (w : ℕ) : ∃ (r' : ℕ) (μ : Fin r' → Fin r →₀ ℕ), (∀ i, (μ i).degree = w) ∧
    LinearIndependent ℂ (fun i (y : X) => eval (θ y) (monomial (μ i) (1 : ℂ))) ∧ ∀ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous w →
      ∃ x : Fin r' → ℂ, ∀ y ∈ X, eval (θ y) P = x ⬝ᵥ fun i => eval (θ y) (monomial (μ i) 1) := by
  haveI : Finite {μ : Fin r →₀ ℕ // μ.degree = w} := ((Finsupp.finite_of_degree_le w).subset fun _ (h : _ = w) => h.le).to_subtype
  obtain ⟨κ, a, ia, sp, li⟩ := exists_linearIndependent' ℂ fun (μ : {μ : Fin r →₀ ℕ // μ.degree = w}) (y : X) =>
    eval (θ y) (monomial μ.1 (1 : ℂ))
  haveI := Finite.of_injective a ia
  obtain ⟨r', ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  refine ⟨r', fun i => (a (e.symm i)).1, fun i => (a _).2, li.comp _ e.symm.injective, fun P h => ?_⟩
  rw [← e.symm.surjective.range_comp] at sp
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (sp.ge (sum_mem fun μ (m : μ ∈ P.support) =>
    Submodule.smul_mem _ (P.coeff μ) (x := fun y : X => eval (θ y) (monomial μ (1 : ℂ)))
      (Submodule.subset_span ⟨⟨μ, by_contra fun n => mem_support_iff.1 m (h.coeff_eq_zero n)⟩, rfl⟩)))
  refine ⟨x, fun y m => ?_⟩
  have := congrFun hx ⟨y, m⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp] at this
  refine Eq.trans ?_ this.symm
  rw [eval_eq]
  exact Finset.sum_congr rfl fun μ _ => by rw [eval_monomial, one_mul, Finsupp.prod]
theorem univGtEval {Y κ : Type} {X : Set Y} {k : ℕ} {b : Y → κ → ℂ} {Q : MvPolynomial κ ℂ} (q : Q.IsHomogeneous k) :
    W.Int X Set.univ k (fun y => eval (b y) Q) b := by
  refine ⟨Polynomial.X - Polynomial.C Q, Polynomial.monic_X_sub_C Q, fun m => ⟨?_, fun _ => trivial⟩,
    fun x _ => by rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_self]⟩
  rw [Polynomial.natDegree_X_sub_C]
  rcases m with _ | _ | m
  exacts [by simpa using q.neg, by simpa using isHomogeneous_one _ _, by simpa [Polynomial.coeff_X] using isHomogeneous_zero _ _ _]

theorem mvPolynomialInProof_7 (colIdentity : AlgebraicCoordinates.ElimMvPolynomialCondition) (S : EvenAevalIdentityValuationData) : IsHomogeneousEvalCondition_5 S := by
  rintro D n R R' factorialBoundIdentity sz ⟨addBound, k, prodEqZero, wt⟩ ⟨c₁, l1, submoduleInProof_2⟩ ⟨c, lc, r, z, polynomialMvPolynomial, starIdentity_2⟩ lR hp
  have kl := detBound_2 factorialBoundIdentity sz
  have R1Impl : R ≤ R' := (powIdentity_2 le_rfl).trans lR
  have hSupportHouseEqBy_4 : ContainsSpecialLinearImpl R' := factorialBoundIdentity.trans R1Impl
  refine ⟨c, powIdentity_2 (lc.trans R1Impl), r, z, polynomialMvPolynomial, fun w em => ?_⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = (detBound D + 5) ^ c + k + (S.C D).r 3 + 3 := ⟨_, rfl⟩
  have hTransLeIdentity_11 : Δ ≤ A 11 R := hΔ.trans_le (ValInvImpTheory.ad factorialBoundIdentity (ValInvImpTheory.ad factorialBoundIdentity (ValInvImpTheory.ad factorialBoundIdentity (finrankEqSubmodule factorialBoundIdentity (ValInvImpTheory.ad factorialBoundIdentity kl (coeffEqSupport factorialBoundIdentity (by decide))) (powIdentity_2 lc)) (powIdentity_2 prodEqZero)) (powIdentity_2 addBound)) (coeffEqSupport factorialBoundIdentity (by decide)))
  obtain ⟨Ξ, s1, s2⟩ := starIdentity_2 ((Δ + 2) ^ c₁)
  have hLogBound_58 : (detBound D + (Δ + 2) ^ c₁ + 5) ^ c ≤ A 20 R := up (finrankEqSubmodule factorialBoundIdentity (ValInvImpTheory.ad factorialBoundIdentity (ValInvImpTheory.ad factorialBoundIdentity (up kl) (finrankEqSubmodule factorialBoundIdentity (ValInvImpTheory.ad factorialBoundIdentity hTransLeIdentity_11 (coeffEqSupport factorialBoundIdentity (by decide))) (powIdentity_2 l1)))
    (coeffEqSupport factorialBoundIdentity (by decide))) (powIdentity_2 lc))
  obtain ⟨-, -, -, finsuppStrictBound, lw⟩ := em.pos
  obtain ⟨r', μ, m1, prodEqMul, maxLeMaxRightMap⟩ := evalIdentity_65 D.X ((S.C D).θ 3) w
  have modelInProof : ∀ i, (monomial (μ i) (1 : ℂ)).IsHomogeneous w := fun i => isHomogeneous_monomial _ (m1 i)
  have sizeInProof : ∀ i, D.subringInProof_4 3 (k * w) fun y => eval ((S.C D).θ 3 y) (monomial (μ i) 1) := fun i => (wt.2 _ _).2 ⟨_, modelInProof i, fun _ _ => rfl⟩
  have B1Impl : (R' : ℝ) ≤ (w * R' : ℕ) := Nat.cast_le.2 (Nat.le_mul_of_pos_left _ finsuppStrictBound)
  obtain ⟨d, ρ, d0, hz, t⟩ := submoduleInProof_2 D _ 3 w (z D 3) Δ le_rfl (by omega) (supIdentityBound em (by omega)) k w _ _ r' ((S.C D).θ 3) (z D 3)
    (fun y i => eval ((S.C D).θ 3 y) (monomial (μ i) 1)) Ξ (w * R' : ℕ) (Nat.cast_nonneg _) wt.1 finsuppStrictBound (by omega) s1 (HeckeWronskians.P.subringGt wt) em.isHomogeneousIdentity prodEqMul
    (fun f => (wt.2 _ _).trans ⟨fun ⟨P, a, b⟩ => (maxLeMaxRightMap P a).imp fun _ e y m => (b y m).trans (e y m), fun ⟨x, e⟩ =>
      ⟨∑ i, C (x i) * monomial (μ i) 1, IsHomogeneous.sum _ _ _ fun i _ => (modelInProof i).C_mul _, fun y m => by
        rw [e y m, map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul, eval_C]⟩⟩)
    (fun i => ⟨univGtEval (modelInProof i), em.int 3 k _ three_pos (mul_comm k w ▸ sizeInProof i)⟩) (existsColIdentityImm colIdentity em) (fun _ => supIdentityEqNone em) fun y m => by
      obtain ⟨n0, s, s0, p⟩ := hp y (FixedLocusForms.Bc.impGcongrSubset (s2 y m).1 hLogBound_58)
      refine ⟨cardCondition_3 ⟨n0, s, s0, p⟩ B1Impl, cardCondition_3 (s2 y m).2 ((Nat.cast_le.2 (hLogBound_58.trans lR)).trans B1Impl), fun o => ?_, s ^ w, pow_ne_zero _ s0,
        fun i => ?_⟩
      · obtain ⟨i, n1⟩ := Function.ne_iff.1 n0
        obtain ⟨x, e⟩ := maxLeMaxRightMap (X i ^ w) (isHomogeneous_X_pow i w)
        exact pow_ne_zero w n1 (by simpa using (e y (s1.1 m)).trans ((congrArg _ o).trans (dotProduct_zero x)))
      · rw [← mvPolynomialIdentity_11 (modelInProof i), eval_monomial, one_mul, Finsupp.prod]
        refine W.ConsInjectiveIffLinearIndependentTheory.mono (W.ConsInjectiveIffLinearIndependentTheory.inlMemInr _ _ _ fun j _ => W.ConsInjectiveIffLinearIndependentTheory.pow (p j) (μ i j)) (le_of_eq ?_)
        rw [← Finset.sum_mul, ← Nat.cast_sum, ← Nat.cast_mul, ← m1 i, Finsupp.degree_apply]
  have ackBound_4 : ρ ≠ 0 := by
    rintro rfl
    obtain ⟨i, n1⟩ := Function.ne_iff.1 (supIdentityEqNone em AutomorphicForms.P.mvPolynomialEqSum)
    have := (valueNonposIsIntegral (t.2 i) AutomorphicForms.P.mvPolynomialEqSum).2 (.refl ℂ)
    rw [zero_smul, show (RingEquiv.refl ℂ) ∘ (0 : Fin ((S.C D).r 3) → ℂ) = 0 from rfl, norm_zero, zero_pow finsuppStrictBound.ne', mul_zero] at this
    exact mul_ne_zero d0 (pow_ne_zero _ n1) (norm_le_zero_iff.1 this)
  obtain ⟨τ, e⟩ := IsAlgClosed.exists_pow_nat_eq (ρ⁻¹ ^ w) wt.1
  have t2 := onePosLeRflGt t (σ := fun _ => ρ⁻¹) (τ := fun _ => τ) fun _ => e.symm
  simp only [inv_smul_smul₀ ackBound_4] at t2
  have l2Impl : Δ ≤ R' := (up hTransLeIdentity_11).trans lR
  have expLeNorm : ((Δ : ℝ) + (w * R' : ℕ) + 2) ^ c₁ ≤ (A 9 R' : ℕ) := by
    exact_mod_cast up (k := 9) (finrankEqSubmodule hSupportHouseEqBy_4 (ValInvImpTheory.ad hSupportHouseEqBy_4 (ValInvImpTheory.ad hSupportHouseEqBy_4 (powIdentity_2 l2Impl) (evalGtIdentity (j := 0) hSupportHouseEqBy_4 (show w ≤ R' by omega) le_rfl)) (coeffEqSupport hSupportHouseEqBy_4 (by decide)))
      (powIdentity_2 (l1.trans R1Impl)))
  exact ⟨τ, d, k, powIdentity_2 (prodEqZero.trans R1Impl), ne_zero_pow wt.1.ne' (e.trans_ne (pow_ne_zero _ (inv_ne_zero ackBound_4))), d0, W.ConsInjectiveIffLinearIndependentTheory.mono hz expLeNorm, wt.1,
    leRflMulPow ⟨t2.2, t2.1⟩ expLeNorm⟩

end PureShimuraBounds.NumberFieldFullCondition

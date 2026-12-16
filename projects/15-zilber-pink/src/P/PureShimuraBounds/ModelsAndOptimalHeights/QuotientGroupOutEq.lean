import P.PureShimuraBounds.ModelsAndOptimalHeights.MvPolynomialEvalCondition
import P.PureShimuraBounds.ModelsAndOptimalHeights.DimSep
import P.PureShimuraBounds.ModelsAndOptimalHeights.GcSym

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.RelIndexSepTheory.EquivFinOfCardPosMaxSizeTheory
open PureShimura PureShimuraBounds.K MvPolynomial PureShimura.AutomorphicForms.P PureShimura.AlgebraicCoordinates.K Function SepSmulRightInjectiveTheory SepSmulRightInjectiveTheory.MvPolynomialContainsSpecialLinear
open SepSmulRightInjectiveTheory.InvInvZpowNegOneTheory (idealEqCastGt idealIdentity_23)
open NeIffEvalMvPolynomialTheory (addSubgroupLam)
open mvPolynomialInProof_2 (matrixInProof_18)
open AutomorphicForms (adjoinEqA idealInProof BasisAevalIdentityCondition SubalgebraCastGtCondition)
open MonodromyFramework.AlgImpl (canonicalHeightsMulNonneg)
variable {D : Dt} {M w N m b : ℕ} {Γ : Subgroup (memPts D.n)} {u : MatrixMvPolynomialCondition D.n ℝ → Fin N → Fin m → ℂ} {o : Fin N}

theorem matrixMembership_50 (h : submonoidEnd_2 D M w u Γ o) (i) : (u · o i) ∈ D.castGtDet ∧ matrixInProof_18 D Γ w (u · o i) :=
  ⟨h.1.1 o i, fun γ g y hy => congrFun ((h.2.2.2.1 γ (h.2.2.1 g)).1 g y hy) i⟩
theorem subfieldNat_2 {η η' : MatrixMvPolynomialCondition D.n ℝ → Fin m → ℂ} (h : CanonicalModels.StarIdentityConstantCoeffCondition D η ∧ (∀ i, (η · i) ∈ D.castGtDet ∧ matrixInProof_18 D Γ w (η · i)) ∧
    ∀ φ, φ ∈ D.castGtDet ∧ matrixInProof_18 D Γ w φ → ∃ c : Fin m → ℂ, ∀ y ∈ D.X, φ y = ∑ i, c i * η y i) (l : CanonicalModels.StarIdentityConstantCoeffCondition D η')
    (f : ∀ i, (η' · i) ∈ D.castGtDet ∧ matrixInProof_18 D Γ w (η' · i)) : MvPolynomialMemEvalIsPrimeData D Γ w η' := by
  have k (φ) (p : φ ∈ D.castGtDet ∧ matrixInProof_18 D Γ w φ) : (fun y : D.X => φ y) ∈ Submodule.span ℂ (Set.range fun i (y : D.X) => η y i) :=
    (Submodule.mem_span_range_iff_exists_fun ℂ).2 ((h.2.2 φ p).imp fun c e => funext fun y => by simp [e y y.2])
  haveI := FiniteDimensional.span_of_finite ℂ (Set.finite_range fun i (y : D.X) => η y i)
  have e := Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => k _ (f i)))
    ((finrank_span_eq_card h.1).trans (finrank_span_eq_card l).symm).le
  refine ⟨l, f, fun φ p q => ((Submodule.mem_span_range_iff_exists_fun ℂ).1 (e.ge (k φ ⟨p, q⟩))).imp fun c e y hy => ?_⟩
  exact (congrFun e ⟨y, hy⟩).symm.trans (by simp [dotProduct])
theorem submoduleMembership_84 {A : Type} (Y : Set A) (S : (A → ℂ) → Prop) (d : ℕ)
    (h : ∀ n (f : A → Fin n → ℂ), (∀ i, S (f · i)) → (LinearIndependent ℂ fun i (y : Y) => f y i) → n ≤ d) :
    ∃ m ≤ d, ∃ f : A → Fin m → ℂ, (∀ i, S (f · i)) ∧ (LinearIndependent ℂ fun i (y : Y) => f y i) ∧
      ∀ φ, S φ → ∃ c : Fin m → ℂ, ∀ y ∈ Y, φ y = ∑ i, c i * f y i := by
  classical
  let T : ℕ → Prop := fun n => ∃ f : A → Fin n → ℂ, (∀ i, S (f · i)) ∧ LinearIndependent ℂ fun i (y : Y) => f y i
  obtain ⟨f, a, b⟩ : T (Nat.findGreatest T d) := Nat.findGreatest_spec d.zero_le ⟨fun _ => Fin.elim0, fun i => i.elim0, linearIndependent_empty_type⟩
  refine ⟨_, Nat.findGreatest_le d, f, a, b, fun φ p => ?_⟩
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

theorem mulMemSubmodule_3 (cn : BasisAevalIdentityCondition) (mulBoundInProof : SubalgebraCastGtCondition) (lv : F.CanonicalHeightsImpl) : SubMembershipRelIndexCondition_2 := fun D M w d Γ le _ ixImpl dim sep => by
  have auImpl : ∀ g : D.subMembership M, ArithmeticActionCondition_2 D.L D.y₀ g.1 := fun g => (((lv D M).1 g.1).1 g.2).1
  obtain ⟨m, minpolyIdentity, f, a, li, b⟩ := submoduleMembership_84 D.X (fun φ => φ ∈ D.castGtDet ∧ matrixInProof_18 D Γ w φ) d fun n f a b => dim n f (fun i =>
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
  have u0 : ∀ y ∈ D.X, u y (φ (1 : D.subMembership M)) = f y := fun y hy => ((u1 _ 1 y hy).2 (by
    rw [QuotientGroup.out_eq', Equiv.symm_apply_apply])).trans (funext fun i => by
      show idealInProof D (1 : D.subMembership M)⁻¹.1 w (f · i) y = _
      rw [inv_one, OneMemClass.coe_one, idealInProof, arithmeticActionEqEval, show adjoinEqA D 1 = 1 from L.idealIdentityEqOne, castGtEqOne cn hy, one_pow, div_one])
  suffices comapIffValuation : submonoidEnd_2 D M w u Γ (φ (1 : D.subMembership M)) from ⟨m, minpolyIdentity, u, _, comapIffValuation, subfieldNat_2 ⟨li, a, b⟩ (by
    rw [CanonicalModels.StarIdentityConstantCoeffCondition, show (fun i (y : D.X) => u y (φ (1 : D.subMembership M)) i) = fun i (y : D.X) => f y i from
      funext fun i => funext fun y => congrFun (u0 y y.2) i]; exact li) (matrixMembership_50 comapIffValuation)⟩
  refine ⟨⟨fun q i => ((mulBoundInProof D).2.2 _ w _ (auImpl _)).1 (a i).1, fun γ hγ =>
    ⟨(φ.symm.trans (MulAction.toPerm (⟨γ, hγ⟩ : D.subMembership M)⁻¹)).trans φ, mv ⟨γ, hγ⟩⟩⟩, inj, le, fun γ hγ => ⟨fun p => ?_, fun p => ?_⟩,
    fun q => ⟨_, (φ.symm q).out⁻¹.2, ?_⟩⟩
  · have := finsuppAntidiagIffDegree ⟨γ, hγ⟩
    rwa [show (((⟨γ, hγ⟩ : D.subMembership M)⁻¹ : D.subMembership M) : D.subMembership M ⧸ H) = (1 : D.subMembership M) from QuotientGroup.eq.2 (by rw [inv_inv, mul_one]; exact p)] at this
  · have e := smul_right_injective _ (pow_ne_zero w (valuationSubringValuation cn (auImpl ⟨γ, hγ⟩) mvPolynomialEqSum).1) ((finsuppAntidiagIffDegree ⟨γ, hγ⟩ _ mvPolynomialEqSum).symm.trans (p _ mvPolynomialEqSum))
    have := QuotientGroup.eq.1 (φ.injective (inj _ mvPolynomialEqSum e))
    rwa [inv_inv, mul_one] at this
  · have := finsuppAntidiagIffDegree (φ.symm q).out⁻¹
    rwa [inv_inv, QuotientGroup.out_eq', Equiv.apply_symm_apply] at this

section
variable {κ μ : Type} [Fintype μ] [Fintype κ] [DecidableEq κ] [DecidableEq μ] {d : ℕ}
def argInProof_2 (Y : (κ → ℂ) → Prop) (c : subringInProof_17 (κ ⊕ Option μ) d → ℂ) : Prop :=
  ∀ T : Option μ → ℂ, T none = 0 → (∀ x, Y x → eval (Sum.elim x T) (valuationLtOne_3 c) = 0) → ∀ a, T (some a) = 0
theorem mvPolynomialInProof_712 (s : Sc) [FInProof intermediateFieldInProof_2 s] [mulIdentity s (Fintype.card κ) 2] [mulIdentity s d 2] {Y : (κ → ℂ) → Prop} (h : ElimCardValuationSubringCondition (s.mvPolynomialInProof_3 0) Y) [mulIdentity s (Fintype.card μ) 3] :
    ElimCardValuationSubringCondition (s.mvPolynomialInProof_3 50) (argInProof_2 (μ := μ) (d := d) Y) := by
  have := (logDet.subringLinearMap (s := s) h).comp
  unfold argInProof_2
  exact aMembership_2 s 50
end
theorem existsMatrix_33 (valueEqZero_11 : FinrankSubmoduleCondition) {r m j n c : ℕ} {Y : (Fin r → ℂ) → Prop} (factorialBoundIdentity : ContainsSpecialLinearImpl b) (l : n + r + j + N + m ≤ b) (t1 : c ≤ (2 * b + 1) ^ (n * n))
    (supportEqUpdate : ElimCardValuationSubringCondition b Y) (h : ∀ a : Fin (N.factorial ^ c + 1) → subringInProof_17 (Fin r ⊕ Option (Fin m)) (N * (j + 1)) → ℂ, (∀ i, mvPolynomialDistBound Y j N (a i)) →
      ∃ i l, i ≠ l ∧ subalgebraInProof_29 Y j N (a i, a l)) {a : subringInProof_17 (Fin r ⊕ Option (Fin m)) (N * (j + 1)) → ℂ} (g : mvPolynomialDistBound Y j N a ∧ argInProof_2 Y a) :
    ∃ a', (mvPolynomialDistBound Y j N a' ∧ argInProof_2 Y a') ∧ matrixInProof_9 (A 20 b) (valuationLtOne_3 a') ∧ (subalgebraInProof_29 Y j N (a, a') ∨ subalgebraInProof_29 Y j N (a', a)) := by
  have e0 : (cardGt factorialBoundIdentity).mvPolynomialInProof_3 0 = b := rfl
  have nn : ∀ a i, a ≤ b → mulIdentity (cardGt factorialBoundIdentity) a i := fun a i h => ⟨(h.trans e0.ge).trans (cardGt factorialBoundIdentity).up⟩
  have := nn n 0 (by omega)
  have := nn r 2 (by omega)
  have := nn m 2 (by omega)
  have : mulIdentity (cardGt factorialBoundIdentity) (N * (j + 1)) 2 := have := nn j 0 (by omega); have := nn N 0 (by omega); ⟨subgroupEquivEval _ _ _⟩
  have := nn j 2 (by omega)
  have := nn N 2 (by omega)
  have : mulIdentity (cardGt factorialBoundIdentity) c 9 := ⟨t1.trans (subgroupEquivEval _ _ _)⟩
  have l1 : Fintype.card (subringInProof_17 (Fin r ⊕ Option (Fin m)) (N * (j + 1))) ≤ A 1 b := containsSpecialLinearIntermediate factorialBoundIdentity _
  have l2Impl : N.factorial ^ c ≤ A 1 b := containsSpecialLinearIntermediate factorialBoundIdentity _
  have expLeNorm : Fintype.card (Fin r ⊕ Option (Fin m)) * (N * (j + 1)) ≤ A 1 b := containsSpecialLinearIntermediate factorialBoundIdentity _
  have d0 : ElimCardValuationSubringCondition ((cardGt factorialBoundIdentity).mvPolynomialInProof_3 0) Y := P.eqvAddSubmonoid supportEqUpdate e0.ge
  have d2 := P.eqvAddSubmonoid (mvPolynomialInProof_642 (μ := Fin m) (j := j) (N := N) (d := N * (j + 1)) (cardGt factorialBoundIdentity) d0) (cardGtMvPolynomial factorialBoundIdentity 60)
  have := nn (Fintype.card (Fin m)) 3 ((Fintype.card_fin m).trans_le (by omega))
  have d1 := P.eqvAddSubmonoid (mvPolynomialInProof_537 (μ := Fin m) (j := j) (N := N) (d := N * (j + 1)) (cardGt factorialBoundIdentity) d0) (cardGtMvPolynomial factorialBoundIdentity 50)
  have d3 := P.eqvAddSubmonoid (mvPolynomialInProof_712 (μ := Fin m) (d := N * (j + 1)) (cardGt factorialBoundIdentity) d0) (cardGtMvPolynomial factorialBoundIdentity 50)
  obtain ⟨a', p, q, e⟩ := valueEqZero_11 _ (A 1 b) _ (fun a => mvPolynomialDistBound Y j N a ∧ argInProof_2 Y a) (subalgebraInProof_29 Y j N) (factorialBoundIdentity.trans (P.rBound_3 1 b)) l1 l2Impl
    (fun _ _ _ _ e => .imp (d1 _ _ _ _ e) (d3 _ _ _ _ e)) d2 (fun a p => h a fun i => (p i).1) a g
  exact ⟨a', p, matrixInProof_211 (fun i => AckLeAckLtAckRightTheory.subringMono (q (i, ())) ((CanonicalModels.addIdentity_20 9 1 b).trans_le (CanonicalModels.monotoneIterateOfIdLeLtAckRightLe_2 (by omega) b))) (expLeNorm.trans (CanonicalModels.monotoneIterateOfIdLeLtAckRightLe_2 (by omega) b)), e⟩
variable {r j d : ℕ} {θ : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} {c : subringInProof_17 (Fin r ⊕ Option (Fin m)) d → ℂ} (p : ∀ y ∈ D.X, polynomialMvPolynomial_6 (valuationLtOne_3 c) j (θ y) (u y))
include p
theorem linearIndependentIffElim (n : argInProof_2 (· ∈ addSubgroupLam D.X θ) c) : CanonicalModels.StarIdentityConstantCoeffCondition D (u · o) := Fintype.linearIndependent_iff.2 fun g e => n (fun a => a.elim 0 g) rfl (by
  rintro _ ⟨y, hy, s, s0, rfl⟩
  refine (p y hy s s0 0 g).trans (Finset.prod_eq_zero (Finset.mem_univ o) ?_)
  rw [Pi.smul_apply, dotProduct_smul, show g ⬝ᵥ u y o = 0 by simpa [dotProduct] using congrFun e ⟨y, hy⟩, smul_zero, sub_zero])
theorem colIdentitySubmoduleMem (colIdentity : AlgebraicCoordinates.ElimMvPolynomialCondition) (comapIffValuation : submonoidEnd_2 D M w u Γ o) (l : CanonicalModels.StarIdentityConstantCoeffCondition D (u · o)) : argInProof_2 (· ∈ addSubgroupLam D.X θ) c := fun T z h => by
  obtain ⟨β, hβ⟩ := (colIdentity D).1
  obtain ⟨cd, ch⟩ := AlgebraicCoordinates.K.ex colIdentity hβ
  obtain ⟨y₀, m₀, matrixVandermondeEq⟩ := ch.matrixVandermondeEq (fun q : Fin N => ∑ a, T (some a) • (u · q a)) fun q =>
    (submoduleInProof_44 D).sum_mem fun a _ => (submoduleInProof_44 D).smul_mem (comapIffValuation.1.1 q a).1 _
  obtain ⟨q, -, e⟩ := Finset.prod_eq_zero_iff.1 ((oneNeZeroInjective (p y₀ m₀) 0 fun a => T (some a)).symm.trans (Eq.trans
    (congrArg (fun z => eval (Sum.elim (θ y₀) z) (valuationLtOne_3 c)) (funext fun a => a.casesOn z.symm fun _ => rfl)) (h _ (y1Impl m₀))))
  obtain ⟨γ, g, v⟩ := comapIffValuation.2.2.2.2 q
  refine Fintype.linearIndependent_iff.1 l (fun a => T (some a)) (funext fun y => ?_)
  have m := arithmeticActionMembership (canonicalHeightsMulNonneg (inv_mem g)) y.2
  have t := v _ m
  rw [← arithmeticActionIdentity, mul_inv_cancel, arithmeticActionEqEval] at t
  have := matrixVandermondeEq q (by simpa [dotProduct] using e) _ m
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, t, mul_left_comm _ (_ ^ w), ← Finset.mul_sum] at this ⊢
  rw [this, mul_zero]
omit p
attribute [local irreducible] valuationLtOne_3 A
theorem dNeCoeff (cn : BasisAevalIdentityCondition) (ballEval : PolynomialMvPowerSeriesCondition) (colIdentity : AlgebraicCoordinates.ElimMvPolynomialCondition) (sym : SubmoduleMvPolynomialCondition_2) (aevalEqPolynomial : SubmoduleAnalyticOnNhdCondition) (valueEqZero_11 : FinrankSubmoduleCondition) : SubmoduleSubalgebraCondition_4 := by
  intro D M k r θ _ _ _ B W j N m u Γ o b factorialBoundIdentity l ge supportEqUpdate comapIffValuation boundedDegreePolynomial
  have pm : ∀ {ν : Type} [Fintype ν] {Φ : MvPolynomial (Fin r ⊕ Option ν) ℂ} {x} {u : Fin N → ν → ℂ}, PrImpl Φ x u → Injective u →
    ∀ u', PrImpl Φ x u' ↔ ∃ e : Equiv.Perm (Fin N), u' = u ∘ e := fun h i => ((aevalEqPolynomial _ _ _ _ _ _ h).2.1 i).2
  obtain ⟨c₀, g₀, p₀⟩ := aevalEqCoeff W sym comapIffValuation.1 comapIffValuation.2.1
  obtain ⟨T, t1, t2⟩ := AppendBijTheory.cardIff D.n b
  have subringInProof_22 := logPos_2 (j := j) (ν := Fin m) cn W ballEval B.model.ne @pm sym ge t2
  obtain ⟨c, gc, al, e⟩ := existsMatrix_33 (Y := (· ∈ addSubgroupLam D.X θ)) valueEqZero_11 factorialBoundIdentity l t1 supportEqUpdate subringInProof_22 ⟨g₀, colIdentitySubmoduleMem p₀ colIdentity comapIffValuation boundedDegreePolynomial.1⟩
  obtain ⟨u', o', h, v⟩ := expLeS cn W ballEval B.model.ne @pm colIdentity comapIffValuation p₀ gc.1 e
  exact ⟨valuationLtOne_3 c, u', o', al, h, v, subfieldNat_2 ⟨boundedDegreePolynomial.1, boundedDegreePolynomial.2.1, fun φ q => boundedDegreePolynomial.2.2 φ q.1 q.2⟩ (linearIndependentIffElim v.1 gc.2) (matrixMembership_50 h)⟩

end PureShimuraBounds.RelIndexSepTheory.EquivFinOfCardPosMaxSizeTheory

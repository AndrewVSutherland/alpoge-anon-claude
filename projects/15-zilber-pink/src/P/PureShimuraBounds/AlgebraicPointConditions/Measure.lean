import P.SiegelSubdomainBounds.SubdomainZilberPink.VanishingIdealLie
import P.PureShimuraBounds.AlgebraicPointConditions.TransitionMap
import P.PureShimuraVarieties.GeneralPosition.SchemeBranchSmoothCurveIntegralData
import P.SiegelModularVarieties.AnalyticDiscs.MonotoneNatOfLeSuccAddRightComm
set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.B.toLexInProof
open PureShimura Set SiegelOptimalBounds

@[reducible] def measureInProof_2 (n : ℕ) : MulAction (memPts n) (MatrixMvPolynomialCondition n ℝ) where
  smul := arithmeticAction
  one_smul := mvPolynomialInProof_2.arithmeticActionEqEval
  mul_smul := mvPolynomialInProof_2.arithmeticActionIdentity
attribute [local instance] measureInProof_2
variable {D : Dt} {Γ N : Subgroup (memPts D.n)} {i R : ℕ}
theorem isIntegralDistinct (h : Index D.L D.y₀ Γ i) : DimCondition D.L D.y₀ Γ := ⟨h.1, h.2.elim fun T k => ⟨T, T.finite_toSet, k.2⟩⟩
variable (lv : F.CanonicalHeightsImpl) (isHomogeneousIdentity : mvPolynomialInProof_2.MatrixIsHomogeneousCondition) (evalEqOne : GaussianRealDistCondition)
include lv isHomogeneousIdentity
theorem isAlgClosedIsLocalRing (h : Index D.L D.y₀ Γ i) : Closed D.L D.y₀ Γ = SiegelModularVarieties.F.ClosedImpl D.X (mvPolynomialInProof_2.coeffEqSign D Γ) :=
  funext fun W => propext (isHomogeneousIdentity D Γ (fun γ g => mvPolynomialInProof_2.subMembershipMembership lv (h.1 γ g)) W)
theorem fderivIdentity (h : Index D.L D.y₀ Γ i) {V} (c : Closed D.L D.y₀ Γ V) : fixedFieldMemIcc Γ V ⊆ V := by
  rw [isAlgClosedIsLocalRing lv isHomogeneousIdentity h] at c
  obtain ⟨T, t, rfl⟩ := c
  rintro _ ⟨γ, g, y, ⟨a, b⟩, rfl⟩
  exact ⟨(h.1 γ g).2.subset ⟨y, a, rfl⟩, fun f m => (t m).elim fun k z => (z.2.1 γ g y a).trans (mul_eq_zero_of_right _ (b f m))⟩
include evalEqOne
theorem addBound_2 (h : Index D.L D.y₀ Γ i) : MvPolynomialTotalDegreeCondition (Closed D.L D.y₀ Γ) (CutOutInWeight D.L D.y₀ Γ) := by
  have toSubringInProof : ∀ {δ V}, CutOutInWeight D.L D.y₀ Γ δ V → Closed D.L D.y₀ Γ V := fun ⟨T, t, e⟩ => ⟨T, fun f m => (t f m).imp fun _ => And.right, e⟩
  refine ⟨toSubringInProof, ?_, fun l ⟨T, t, e⟩ => ⟨T, fun f m => (t f m).imp fun _ z => ⟨z.1.trans l, z.2⟩, e⟩⟩
  rintro _ ⟨T, t, rfl⟩
  obtain ⟨_, ⟨δ, rfl⟩, m⟩ := (evalEqOne D Γ (isIntegralDistinct h)).1.wf (range fun δ : ℕ => {J ∈ hermitianDomain D.L D.y₀ | ∀ f ∈ {f ∈ T | ∃ k ≤ δ, IsForm D.L D.y₀ Γ k f},
    ∀ B, IsFrame D.L D.y₀ J B → f B = 0}) (range_nonempty _) (by
      rintro _ ⟨δ, rfl⟩
      rw [← isAlgClosedIsLocalRing lv isHomogeneousIdentity h]
      exact toSubringInProof (δ := δ) ⟨_, fun _ => And.right, rfl⟩)
  refine ⟨δ, _, fun _ => And.right, Subset.antisymm (fun J a => ⟨a.1, fun f b => a.2 f b.1⟩) fun J a => ⟨a.1, fun f b => ?_⟩⟩
  obtain ⟨k, z⟩ := t f b
  exact (m ⟨max δ k, rfl⟩ (fun J a => ⟨a.1, fun f b => a.2 f ⟨b.1, b.2.imp fun _ z => ⟨z.1.trans (le_max_left _ _), z.2⟩⟩⟩) a).2 f
    ⟨b, k, le_max_right _ _, z⟩
theorem cardLeIntermediateField (finrankEqProd : SubgroupMemPtsCondition) (h : Index D.L D.y₀ N i) (h' : Index D.L D.y₀ Γ R) (l : N ≤ Γ) (n : ∀ γ ∈ D.subMembership 1, ∀ β ∈ N, γ * β * γ⁻¹ ∈ N) :
    ∃ T : Finset (memPts D.n), T.card ≤ i ∧ intermediateFieldInProof_8 Γ T (i ^ 2) (Closed D.L D.y₀ N) (Closed D.L D.y₀ Γ) (Special D.L D.y₀ N) (Special D.L D.y₀ Γ)
      (CutOutInWeight D.L D.y₀ N) (CutOutInWeight D.L D.y₀ Γ) := by
  classical
  obtain ⟨T, t1, t2⟩ := h.2
  have le : Γ ≤ D.subMembership 1 := fun γ g => mvPolynomialInProof_2.subMembershipMembership lv (h'.1 γ g)
  obtain ⟨⟨a, b, c, -⟩, s⟩ := evalEqOne D N (isIntegralDistinct h)
  rw [← isAlgClosedIsLocalRing lv isHomogeneousIdentity h] at a b c
  refine ⟨T.filter (· ∈ Γ), (Finset.card_filter_le _ _).trans t1, addBound_2 lv isHomogeneousIdentity evalEqOne h, addBound_2 lv isHomogeneousIdentity evalEqOne h', a, b, c, fun t m => (Finset.mem_filter.1 m).2,
    fun γ g => ?_, fun ⟨S, z, e⟩ => ⟨S, fun f m => (z f m).imp fun _ z => ⟨z.1, z.2.holo, z.2.wt, fun γ g => z.2.inv γ (l g), z.2.bdd⟩, e⟩,
    fun {δ 𝒱} ⟨V, v⟩ k => ?_, fun k => finrankEqProd D N Γ i _ _ h l le (fun γ g => n γ (le g)) k, fderivIdentity lv isHomogeneousIdentity h', mvPolynomialInProof_2.isSymmPowBound l, fun z => ⟨(s.2.1 _ z).1, ?_⟩⟩
  · obtain ⟨t, m, u⟩ := t2 γ (h'.1 γ g)
    exact ⟨t, Finset.mem_filter.2 ⟨m, by simpa using mul_mem g (inv_mem (l u))⟩, fun Y y => smulEqMatrix (fderivIdentity lv isHomogeneousIdentity h y) u⟩
  · choose! S s1 s2 using k
    refine ⟨⋃ V ∈ 𝒱, S V, fun f m => ?_, Set.ext fun J => ⟨fun a => ⟨((s2 V v).subset (a V v)).1, fun f m => ?_⟩,
      fun a W w => (s2 W w).superset ⟨a.1, fun f m => a.2 f (mem_biUnion w m)⟩⟩⟩ <;> obtain ⟨W, w, m⟩ := mem_iUnion₂.1 m
    exacts [s1 W w f m, ((s2 W w).subset (a W w)).2 f m]
  · obtain ⟨U, u1, primrecGtUnpair, rfl⟩ := z
    intro γ g
    obtain ⟨U', v1, v2⟩ := mvPolynomialInProof_2.subIdentity_15 lv (le g) u1
    exact ⟨U', v1, v2 ▸ primrecGtUnpair.image _, (mvPolynomialInProof_2.subgroupIdentity_2 n (le g) _).trans (congrArg _ v2)⟩
end PureShimuraBounds.B.toLexInProof
namespace PureShimuraBounds.B
open PureShimura SiegelOptimalBounds toLexInProof

theorem factorialBoundMatrix (lv : F.CanonicalHeightsImpl) (isHomogeneousIdentity : mvPolynomialInProof_2.MatrixIsHomogeneousCondition) : CanonicalHeightsBaseCondition_2 := fun evalEqOne finrankEqProd D Λ Γ R C factorialBound a b finsuppAntidiagIffDegree h => by
  obtain ⟨T, t1, t2⟩ := b.2
  obtain ⟨T', hBLeMax, hCLeMax⟩ := a.2
  obtain ⟨N, U, n1, n2Impl, toNNRealSubmodule, powBoundInProof_3, addLePow⟩ := sMemEval (H := D.subMembership 1) (fun γ g => t2 γ (mvPolynomialInProof_2.subgroupEquiv_2 lv g)) fun γ g => hCLeMax γ (mvPolynomialInProof_2.subgroupEquiv_2 lv g)
  have i : Index D.L D.y₀ N (R * R).factorial :=
    ⟨fun γ g => b.1 γ (n1 g), U, powBoundInProof_3.trans (Nat.factorial_le (Nat.mul_le_mul t1 hBLeMax)), fun γ g => addLePow γ (mvPolynomialInProof_2.subMembershipMembership lv g)⟩
  obtain ⟨P, -, p⟩ := cardLeIntermediateField lv isHomogeneousIdentity evalEqOne finrankEqProd i b n1 toNNRealSubmodule
  obtain ⟨Q, q1Impl, q⟩ := cardLeIntermediateField lv isHomogeneousIdentity evalEqOne finrankEqProd i a n2Impl toNNRealSubmodule
  let := measureInProof_2 D.n
  refine (p.up (pow_pos (Nat.factorial_pos _) 2) (q.transitionMapImpl h)).mono p.c' fun δ => ?_
  have f : ∀ {j x}, Le (j + 3) (x + R) (R * R).factorial := ((Le.subInProof_2 (Nat.le_add_left _ _)).mul (Le.subInProof_2 (Nat.le_add_left _ _))).primrecGtFactorial
  exact integralBoundEqMin (factorialBound.mono (Nat.le_add_left _ _)) ((f.pow Le.ackBound).mul ((Le.pow Le.ackBound (Le.lamInProof_2 q1Impl f)).mul ((Le.lamInProof_2 q1Impl f).mul (Le.subInProof_2 ((finsuppAntidiagIffDegree
    (integralBoundEqMin (factorialBound.mono (Nat.le_add_left _ _)) ((f.pow Le.ackBound).mul (Le.subInProof_2 (Nat.le_add_right _ _))))).trans (Nat.le_add_right _ _))))))
end PureShimuraBounds.B

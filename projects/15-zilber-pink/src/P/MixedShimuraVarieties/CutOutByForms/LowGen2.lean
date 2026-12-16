import P.MixedShimuraVarieties.CutOutByForms.LinearIndependentMemSubmodule
import P.MixedShimuraVarieties.CutOutByForms.EvalIffAeval2
import P.MixedShimuraVarieties.CutOutByForms.ElimNoneElimSome
import P.MixedShimuraVarieties.CutOutByForms.DifferentialEqAevalAeval

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.matrixInProof_45
open SiegelModularVarieties Matrix MvPolynomial MixedSiegelBounds
open SiegelOptimalBounds (ContainsSpecialLinearImpl E MvPolynomialEvalCondition_5 SubfieldWittVectorCondition Le polynomialIdentity_2 integralBoundEqMin rBound monotoneNatOfLeSuccXBoundLe addIdentity_3)
open SiegelModularVarieties.IntegralClosureBounds (submoduleInProof_10)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

attribute [local irreducible] OptimalSubvarieties.co SiegelOptimalBounds.E
theorem lowGen (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (k : ConjData) (b : MvPolynomialSubringCondition_2) (valuationLtOne : ContainsSpecialLinearCardCondition_3) (p1 : IntegralClosureBounds.colIdentityMemValuationSubring) (fx : SiegelOptimalBounds.subgroupRingAut) (bl' : CharZeroGeneralTypeCondition) (up : LieFinrankCondition) (al : MatrixAlgebraicNumbersCondition)
    (low : SubringSubCondition_3) : hImageDisjoint := by
  intro g r j M M' e R ω V L analyticAtEqDet L' naturalInProof_57 natDegreeBound hAckBound hj a1 a2 a3 a4Impl ackBound_2 ackBound_3 eq a7 sV mvPolynomialInProof_44 subringInProof_8
  classical
  have hM := L'.good.maxIdentity.1
  obtain ⟨⟨𝒯, finsuppAntidiagIffDegree⟩, -⟩ := b.conjInProof_5 g r M _ _ L.good
  obtain ⟨⟨hConjLeRfl, hConjLeRfl_2⟩, -⟩ := b.conjInProof_5 (g * j) (r * j) M' _ _ (naturalInProof_57 j le_rfl).good
  have submoduleInProof_8 := b.extInProof_2 g r M' _ _ L'.good
  obtain ⟨π, hπ⟩ := (bl' g r j M').1
  obtain ⟨ι, hι⟩ := (bl' g r j M).2 M' hM natDegreeBound
  obtain ⟨valuationLeOne, c₀, I, ind, hf⟩ := linearIndependentMemSubmodule G finsuppAntidiagIffDegree sV mvPolynomialInProof_44
  choose f f1 f2 f3Impl using hf
  choose y₀ f2 using f2
  obtain ⟨h1, h2⟩ := cardNeZero_4 (d := e) Finset.univ (f := fun c y => f c fun o => o.elim (y₀ c none) y) fun c _ => ⟨by
    convert (f1 c).intermediateFieldGt fun o => o.elim (Sum.inl (y₀ c none)) Sum.inr using 3
    ext o; cases o <;> rfl, fun i => y₀ c (some i), by convert f2 c using 2; ext o; cases o <;> rfl⟩
  obtain ⟨T₀, t₀⟩ := sV.2.1
  have sub := OptimalSubvarieties.JacobiForms.computableGtSub sV.1
  have ex : ∃ n, ∃ 𝔩 τ, SubSubmoduleCondition 𝔩 τ ∧ V ⊆ fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule 𝔩 τ) ∧ minpolyIdentity 𝔩 τ = n := by
    obtain ⟨𝔭, -, hp⟩ := (l.extInProof_3 g r).2.1
    exact ⟨_, 𝔭, T₀, (hp _ (sub t₀)).1.inlEqMvPolynomial l, fun y hy => xMembership _ ((hp _ (sub t₀)).2.1.ge (sub hy)), rfl⟩
  obtain ⟨𝔩, τ₀, n1, n2Impl, toNNRealSubmodule⟩ := Nat.find_spec ex
  obtain ⟨s, hs⟩ := ((G.f.subgroupInProof_21 _ _ _ _).1 V sV.1).1
  obtain ⟨_, _, K, -, k2Impl, k3, -, -, k6⟩ := subfieldSubsetK s
  obtain ⟨A1, A2, BallEncardCondition, BallSigCondition, BallDifferentiableOnCondition⟩ := hAuxBnd hAckBound (μ := evalGtIdentity (Fintype.card (elimAddCases g r M)) e) (by omega) a1 (valuationLeOne.trans a4Impl) ackBound_2 a2 a3
  obtain ⟨matrixInProof_81, z1Impl, z2Impl, powMemAddSubmonoid⟩ := subringInProof_8 (evalGtIdentity (Fintype.card (elimAddCases g r M)) e + j * zilberPinkConjectureEqToL M V) (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans A2)
  have hMonoIdentity_23 := hAckBound.mono a7
  have u : ∀ {x} (i : ℕ), x ≤ R → x ≤ E i ω := fun i h => (h.trans a7).trans (rBound i ω)
  have B1Impl := powBoundInProof_14 (hMonoIdentity_23.E 1) (u 1 a4Impl)
  have B2Impl := powBoundInProof_14 (hMonoIdentity_23.E 1) (u 1 ackBound_3)
  obtain ⟨C1, C2Impl, fEqFinrank⟩ := mulIdentityNatAbs_2 ((hMonoIdentity_23.E 1).E 1) ((u 1 a1).trans (rBound 1 _)) ((u 1 (valuationLeOne.trans a4Impl)).trans (rBound 1 _))
    ((u 1 ackBound_2).trans (rBound 1 _))
  have mvPolynomialEqDet : E 1 R ≤ E 1 (E 1 (E 1 ω)) := SiegelOptimalBounds.stepIffWIdentityLe 1 ((u 1 le_rfl).trans (rBound 1 _))
  have cVImpl := MixedSiegelBounds.A.univInProof_2 (MixedSiegelBounds.A.univCard fx finsuppAntidiagIffDegree sV (ω := ω + 2) (by omega) (MixedSiegelBounds.A.MvPolynomialUnivCondition.mono mvPolynomialInProof_44 (by omega)))
    (powBoundInProof_14 hMonoIdentity_23 (a4Impl.trans a7)).1
  choose! Φ mvPolynomialAeval_74 mvPolynomialInProof_1022 using fun W (h : W ∈ z1Impl.toFinset.filter fun W => differentiableOnGtEval M' W + zilberPinkConjectureEqToL M' W < (j * minpolyIdentity 𝔩 τ₀ : ℕ)) =>
    have o := z1Impl.mem_toFinset.1 (Finset.mem_filter.1 h).1
    elim valuationLtOne G.f.conjInProof_31 p1 (((hMonoIdentity_23.E 1).E 1).E 1) hM submoduleInProof_8 (eq.mono ((rBound 1 R).trans mvPolynomialEqDet)) (A1.trans mvPolynomialEqDet) hπ hι (c₀ := c₀) (I := I) cVImpl
      (MixedSiegelBounds.A.univInProof_2 (MixedSiegelBounds.A.univCard fx hConjLeRfl_2 o.1 (ω := ω + 2) (by omega) (MixedSiegelBounds.A.MvPolynomialUnivCondition.mono (powMemAddSubmonoid W o) (by omega)))
        (powBoundInProof_14 hMonoIdentity_23 (ackBound_3.trans a7)).1) B1Impl.2.1 B1Impl.2.2 B2Impl.2.2 C1 C2Impl fEqFinrank K fun p hp hW hi => by
      have x1 := low g r j M M' V K c₀ I _ p L analyticAtEqDet L' naturalInProof_57 natDegreeBound sV k3 k2Impl (closedInProof (Subfield.closure_le.2 k6) hs)
        (fun lieInProof_138 τ x y => toNNRealSubmodule.le.trans (Nat.find_min' ex ⟨lieInProof_138, τ, x, y, rfl⟩)) hp hi
      have x2Impl := dimBound_3 G l (naturalInProof_57 j le_rfl) (OptimalSubvarieties.JacobiForms.computableGtSub o.1.1) hW
      have powBoundInProof_2 := (Finset.mem_filter.1 h).2
      omega
  obtain ⟨natAddIdentity, natAddIdentity_2⟩ := cardNeZero_4 _ mvPolynomialAeval_74
  have D1 := boundRange ((((hMonoIdentity_23.E 1).E 1).E 1).E 2) (rBound 2 _) (c := (z1Impl.toFinset.filter
      fun W => differentiableOnGtEval M' W + zilberPinkConjectureEqToL M' W < (j * minpolyIdentity 𝔩 τ₀ : ℕ)).card) (by
      rw [addIdentity_3, addIdentity_3, addIdentity_3]
      exact (((Finset.card_filter_le _ _).trans (Set.ncard_eq_toFinset_card _ z1Impl).ge).trans z2Impl).trans (rBound _ _))
    (n := Fintype.card (elimAddCases g r M)) (by rw [addIdentity_3, addIdentity_3, addIdentity_3]; exact u _ a4Impl) (e := e) (by rw [addIdentity_3, addIdentity_3, addIdentity_3]; exact u _ a2)
  rw [show E 1 (E 2 (E 1 (E 1 (E 1 ω)))) = E 6 ω by rw [addIdentity_3, addIdentity_3, addIdentity_3, addIdentity_3]] at D1
  generalize Finset.card _ * (_ * E 2 _) = D at natAddIdentity D1
  by_contra hn
  obtain ⟨p, x1, x2Impl, powBoundInProof_2⟩ := differentialEqAevalAeval G l k b bl' al L L' naturalInProof_57 hι n1 n2Impl K (y := fun T i => F.totalDegreeEqAeval (co M) c₀ T (I i))
    (ok := fun T => co M T c₀ ≠ 0 ∧ ∏ c, f c (fun o => o.elim (y₀ c none) fun i => F.totalDegreeEqAeval (co M) c₀ T (I i)) ≠ 0)
    (fun φ y1Impl y2 => by
      obtain ⟨hRLeY, maxInProof⟩ := cardNeZero_4 (d := Fintype.card (elimAddCases g r M) * e + D) Finset.univ
        (f := fun c : Bool => cond c (fun y => ∏ c, f c fun o => o.elim (y₀ c none) y) φ) fun c _ => by
          cases c
          exacts [⟨y1Impl.mono (Nat.le_add_left _ _), y2⟩, ⟨h1.mono (Nat.le_add_right _ _), h2⟩]
      simp only [Fintype.prod_bool, cond_true, cond_false, Finset.card_univ, Fintype.card_bool] at hRLeY maxInProof
      obtain ⟨Θ, t1, t2⟩ := (hRLeY.intermediateFieldGt fun i => Sum.inr (I i)).hom c₀
      obtain ⟨T, ofRealInv, hAddEqCastAdd, hMulEqCastMul⟩ := ind _ _ hRLeY maxInProof
      by_contra hc
      refine hn ⟨Θ, ⟨⟨_, D1, t1⟩, fun _ => trivial⟩, ⟨T, ofRealInv, fun z => hMulEqCastMul ((t2 _).1 z hAddEqCastAdd)⟩, fun W w1Impl w2Impl submoduleExpSym T' submoduleInProof_20 =>
        by_contra fun z => hc ⟨W, w1Impl, w2Impl, submoduleExpSym, Θ, _, t1, ⟨T', submoduleInProof_20, z⟩, fun T z => ?_⟩⟩
      obtain ⟨q1Impl, q2Impl⟩ := Classical.not_imp.1 ((t2 _).not.1 z)
      exact ⟨⟨q1Impl, left_ne_zero_of_mul q2Impl⟩, right_ne_zero_of_mul q2Impl⟩) j le_rfl _ natAddIdentity natAddIdentity_2
  have idealMvPolynomial := evalIffAeval valuationLtOne G.f.conjInProof_31 p1 (hAckBound.E 1) hM submoduleInProof_8 (eq.mono (rBound 1 R)) A1 hπ hι (al.1 g r M M' L L' natDegreeBound) f1 (fun c => y₀ c none)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ valuationLeOne))) _) A2 BallEncardCondition BallSigCondition BallDifferentiableOnCondition
    fun i => ⟨sub (x1 i).1, (x1 i).2.2.1, fun c => ⟨f3Impl c _ (x1 i).1 (x1 i).2.2.1,
      Finset.prod_ne_zero_iff.1 (x1 i).2.2.2 c (Finset.mem_univ c)⟩⟩
  rw [addIdentity_3] at idealMvPolynomial
  obtain ⟨W, w1Impl, w2Impl, submoduleExpSym⟩ := aevalEqZero_3 G k b (naturalInProof_57 j le_rfl) K matrixInProof_81 idealMvPolynomial
  have submoduleInProof_20 := up g r j 𝔩 τ₀ p n1 fun i => (x1 i).2.1
  have hValuationEqMax : W ∈ z1Impl.toFinset.filter fun W => differentiableOnGtEval M' W + zilberPinkConjectureEqToL M' W < (j * minpolyIdentity 𝔩 τ₀ : ℕ) :=
    Finset.mem_filter.2 ⟨z1Impl.mem_toFinset.2 w1Impl, by
      rw [Nat.mul_succ] at powBoundInProof_2
      generalize j * zilberPinkConjectureEqToL M V = a at *
      generalize j * minpolyIdentity 𝔩 τ₀ = c at *
      omega⟩
  exact x2Impl (Finset.prod_eq_zero hValuationEqMax (mvPolynomialInProof_1022 W hValuationEqMax p (fun i => ⟨(x1 i).1, (x1 i).2.2.1⟩) w2Impl))
end OptimalSubvarieties.matrixInProof_45

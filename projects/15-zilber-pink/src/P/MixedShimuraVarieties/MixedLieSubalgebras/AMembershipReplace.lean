import P.MixedShimuraVarieties.MixedLieSubalgebras.LieSub
import P.MixedShimuraVarieties.CutOutByForms.SubmoduleCompletion
import P.MixedShimuraVarieties.MixedCaseAssembly.SubmoduleSubmoduleBound
import P.MixedShimuraVarieties.MixedLieSubalgebras.CanonicalHeights
import P.MumfordTateHeights.EffectiveLieBounds.ExistsValuationSubringMatrix

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.SupMonoMaxSizeTheory
open PureShimura PureShimura.L Matrix Module MixedShimura OptimalSubvarieties SiegelModularVarieties OptimalSubvarieties.PolynomialBounds
open SiegelOptimalBounds (E)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem toSubmoduleInProof_7 {G X Y : ℕ} {𝔫 𝔨 : Lie G} (h : SubmoduleSpanCondition 𝔫.toSubmodule X) (h' : SubmoduleSpanCondition 𝔨.toSubmodule Y) (n : 𝔨 ≤ 𝔫.normalizer) :
    SubmoduleSpanCondition (𝔫 ⊔ 𝔨).toSubmodule (X + Y) := by
  let 𝔰 : Lie G := { 𝔫.toSubmodule ⊔ 𝔨.toSubmodule with
    lie_mem' := fun {x y} p q => by
      obtain ⟨a, a1, b, b1Impl, rfl⟩ := Submodule.mem_sup.1 p
      obtain ⟨a', a2, b', b2Impl, rfl⟩ := Submodule.mem_sup.1 q
      rw [add_lie, lie_add, lie_add, ← add_assoc]
      exact Submodule.add_mem_sup (𝔫.add_mem (𝔫.add_mem (𝔫.lie_mem a1 a2) ((𝔫.mem_normalizer_iff' _).1 (n b2Impl) a a1))
        ((𝔫.mem_normalizer_iff _).1 (n b1Impl) a' a2)) (𝔨.lie_mem b1Impl b2Impl) }
  have e : 𝔫 ⊔ 𝔨 ≤ 𝔰 := sup_le (fun _ p => Submodule.mem_sup_left p) fun _ p => Submodule.mem_sup_right p
  refine le_trans (show _ ≤ 𝔫.toSubmodule ⊔ 𝔨.toSubmodule from e) (sup_le (h.trans (Submodule.span_mono fun _ k => ?_))
    (h'.trans (Submodule.span_mono fun _ k => ?_)))
  · exact ⟨(le_sup_left : 𝔫 ≤ 𝔫 ⊔ 𝔨) k.1, IBImpl.mono k.2 (Nat.le_add_right _ _)⟩
  · exact ⟨(le_sup_right : 𝔨 ≤ 𝔫 ⊔ 𝔨) k.1, IBImpl.mono k.2 (Nat.le_add_left _ _)⟩
theorem aMembershipReplace (a : SubmoduleFrameSubalgebraEmbGraphData) (l1 : SiegelModularVarieties.coefficientNormImpl) (l2Impl : SiegelModularVarieties.TendstoFilterCondition) (addBound_3 : SiegelModularVarieties.LieSubmoduleCondition) (z1Impl : SiegelModularVarieties.matrixInProof_59) (powMemAddSubmonoid : SiegelModularVarieties.NumberFieldIndepConditionCondition) {F : ℕ → ℕ} (grImpl : PureShimuraBounds.submoduleCompletion F) : ContainsSpecialLinearLieCondition_5 F := by
  rintro g r N hB hg 𝔮 𝔫 lieInProof_139 𝔲 subInProof_23 T T' subIsSymm hLogInProof_6 s u aMembership n w pInProof_2 valuationLtOne sz ⟨𝔨, k1Impl, k2Impl, k3, k4⟩
  replace hB : SiegelOptimalBounds.ContainsSpecialLinearImpl N := hB
  have n0 : 65536 ≤ N := hB
  obtain ⟨c₀, c1, c0, red⟩ := EffectiveLieBounds.existsValuationSubringMatrix g N hB (by omega)
  obtain ⟨d1, -, -, -, valuationIdentity_8, valueEqZero_18⟩ : subalgebraInProof_5 g r (E 10 N) := subalgebraInProof_51 hB (by omega) (by omega) (SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe (by decide) _)
  obtain ⟨f, pf, hN⟩ := existsValuationSubringLie_2 l2Impl a.l.extInProof_7 a.l.extInProof_10 a.l.extInProof_9 a.l.extInProof_20 a.l.extInProof_23 g r _ d1 (existsSubalgebraValuationIdentity l1 l2Impl addBound_3 z1Impl powMemAddSubmonoid a.l.extInProof_7 a.l.extInProof_10 a.l.extInProof_8 a.l.extInProof_9
    a.l.extInProof_3 a.l.extInProof_20 a.l.extInProof_23 g r c0 _ (hB.E 1) (SiegelOptimalBounds.cardLeMinpoly 1 (by omega)) (SiegelOptimalBounds.cardLeMinpoly 1 (by omega)) c1 (E 10 N) (SiegelOptimalBounds.addIdentity_3 9 1 N).le)
  obtain ⟨fn, existsIsUnitFactorial_2, hn⟩ := existsValuationSubringLieSubalgebra (idealMvPowerSeries_2 (g + r)) _ valuationIdentity_8 valueEqZero_18
  have K := valuationSubringCardFactorial _ _ valueEqZero_18
  have b := (SiegelOptimalBounds.polynomialIdentity_2 hB ((valuationSubringInProof.mono (j := 90) (pf.add (K.comp ((K.comp pf).add (existsIsUnitFactorial_2.comp pf))))).val (.subInProof_2 (SiegelOptimalBounds.rBound 10 N))).mono).trans
    ((ackBound_13 (by omega) (by omega)).trans ((monotoneIterateOfIdLeLtAckRightLe_2 (m := 1) (by omega) N).trans (grImpl.le N)))
  have LieSubmoduleSubmoduleCondition := a.l.extInProof_12 g r
  have LieSubmoduleCondition := (a.l.extInProof_3 g r).2.2
  obtain ⟨n', w1Impl, w2Impl⟩ := (LieSubmoduleSubmoduleCondition 𝔫 T n).2.1 T' w
  obtain ⟨γ, i, hr⟩ := (a.l.extInProof_8 g r).2.2.2.2.2.2 c₀ red T' w.1
  have i' := baseVarInProof_3 a.l i
  have back : ∀ 𝔩, OptimalSubvarieties.SubSubmoduleCondition 𝔩 T' → TotalDegreeCondition 𝔩 N → ∃ hMkInProof : Lie (g + r), SubmoduleSpanCondition hMkInProof.toSubmodule (f N) ∧ ∃ hLamSubmodule, numberFieldHeight (derivationInProof γ⁻¹.1) hMkInProof hLamSubmodule ∧ OptimalSubvarieties.SubSubmoduleCondition hMkInProof (SiegelModularVarieties.arithmeticActionImpl γ.1 T') ∧
      OptimalSubvarieties.submoduleSubmodule hMkInProof (SiegelModularVarieties.arithmeticActionImpl γ.1 T') = SiegelModularVarieties.arithmeticActionImpl γ.1 '' OptimalSubvarieties.submoduleSubmodule 𝔩 T' ∧ ∀ 𝔲, detNeAlgebraMap g 𝔲 ≤ 𝔩 → detNeAlgebraMap g 𝔲 ≤ hMkInProof := fun 𝔩 h z => by
    obtain ⟨lieInProof_138, c1⟩ := existsDerivation a.G γ 𝔩
    obtain ⟨t1, t2, t3Impl⟩ := traceDivisibility a.G a.l i c1
    obtain ⟨hMkInProof, m, -, x1, x2Impl, powBoundInProof_2⟩ := (hN _ _ _ hr (t1 _ z) ((t3Impl T' w.1).1 h)).2
    exact ⟨hMkInProof, m, _, (existsDerivation a.G γ⁻¹ hMkInProof).choose_spec, x1, x2Impl.trans (t3Impl T' w.1).2.2.1.symm, fun 𝔲 e => powBoundInProof_2 𝔲 (t2 𝔲 e)⟩
  obtain ⟨hHQDistinct, m1, -, -, x1, x2Impl, powBoundInProof_2⟩ := back 𝔫 n' sz
  obtain ⟨modelLie, prodEqMul, -, -, y1Impl, y2, -⟩ := back 𝔨 k1Impl k4
  have u1 : detNeAlgebraMap g subInProof_23 ≤ 𝔫 := s.le.2.2.2.trans inf_le_right
  have am := (LieSubmoduleCondition T n.1).2.2.2.2.2 𝔲 subIsSymm |>.1
  have am' := am.submoduleSubmoduleIff.1 (valuationLtOne w)
  have weightInProof := ((LieSubmoduleSubmoduleCondition _ T (am.inlEqMvPolynomial a.l)).2.1 T' (valuationLtOne w)).2.1
  have km : OptimalSubvarieties.submoduleSubmodule 𝔨 T' ⊆ OptimalSubvarieties.submoduleSubmodule (lieInProof_2 𝔲 T) T' := k2Impl.trans (by
    rw [lieInProof_2, sup_comm]
    exact submoduleSubmoduleInclusion_2 a ((LieSubmoduleCondition T' w.1).2.2.2.2.2 subInProof_23 hLogInProof_6).2.1 ((LieSubmoduleCondition T' w.1).1.inlEqMvPolynomial a.l) (normalizerBound a.l subInProof_23 (LieSubmoduleCondition T' w.1).1.2.1) (am'.inlEqMvPolynomial a.l)
      ((submoduleSubmoduleInclusion u1 _).trans (by rw [w1Impl, weightInProof]; exact valuationLtOne)) (submoduleSubmoduleInclusion (am'.subDepLeU a.l) _))
  have mulIdentity_16 : OptimalSubvarieties.SubSubmoduleCondition (modelLie ⊓ hHQDistinct.normalizer) (SiegelModularVarieties.arithmeticActionImpl γ.1 T') ∧ OptimalSubvarieties.submoduleSubmodule modelLie (SiegelModularVarieties.arithmeticActionImpl γ.1 T') ⊆ OptimalSubvarieties.submoduleSubmodule (modelLie ⊓ hHQDistinct.normalizer) (SiegelModularVarieties.arithmeticActionImpl γ.1 T') := by
    obtain ⟨𝔭, p1, p2⟩ := (a.l.extInProof_3 g r).2.1
    have ap := (p2 _ x1.1).1.normalizerInProof a.l x1
    obtain ⟨e1, e2, -⟩ := (LieSubmoduleSubmoduleCondition modelLie _ y1Impl).2.2.2.1 _ (ap.inlEqMvPolynomial a.l)
    rw [← inf_assoc, inf_eq_left.2 (show modelLie ≤ 𝔭 from fun A h => (p1 A).2 (y1Impl.2.1 A h))] at e1 e2
    refine ⟨e1, e2.ge.trans' (Set.subset_inter subset_rfl ?_)⟩
    rw [y2]
    refine (Set.image_mono k2Impl).trans (((traceDivisibility a.G a.l i (derivationLie a.G a.l i subInProof_23 w.1)).2.2 T' w.1).2.2.1.le.trans (submoduleSubmoduleInclusion (sup_le (ap.subDepLeU a.l) ?_) _))
    exact le_inf (fun A h => (p1 A).2 (x1.2.1 A (powBoundInProof_2 _ u1 h))) ((powBoundInProof_2 _ u1).trans hHQDistinct.le_normalizer)
  have evalEqOne := (((LieSubmoduleSubmoduleCondition hHQDistinct _ x1).2.2.2.1 _ mulIdentity_16.1).2.2.2.2 inf_le_right).1
  obtain ⟨𝔪, c1⟩ := existsDerivation a.G γ⁻¹ (hHQDistinct ⊔ modelLie ⊓ hHQDistinct.normalizer)
  obtain ⟨t1, t2, t3Impl⟩ := traceDivisibility a.G a.l i' c1
  obtain ⟨univPiFinset, -, ltOfLeOfNeSubAddCancel, -⟩ := t3Impl _ x1.1
  rw [arithmeticActionIdentity_2 a.G a.l i w.1] at univPiFinset ltOfLeOfNeSubAddCancel
  have up : ∀ 𝔩, SiegelModularVarieties.arithmeticActionImpl γ.1 '' OptimalSubvarieties.submoduleSubmodule 𝔩 T' ⊆ OptimalSubvarieties.submoduleSubmodule (hHQDistinct ⊔ modelLie ⊓ hHQDistinct.normalizer) (SiegelModularVarieties.arithmeticActionImpl γ.1 T') → OptimalSubvarieties.submoduleSubmodule 𝔩 T' ⊆ OptimalSubvarieties.submoduleSubmodule 𝔪 T' :=
    fun 𝔩 h Z z => ltOfLeOfNeSubAddCancel.le ⟨_, h ⟨Z, z, rfl⟩, arithmeticActionIdentity_2 a.G a.l i z.1⟩
  have s1 := up 𝔫 (x2Impl.ge.trans (submoduleSubmoduleInclusion le_sup_left _))
  have s2 := up 𝔨 (y2.ge.trans (mulIdentity_16.2.trans (submoduleSubmoduleInclusion le_sup_right _)))
  obtain ⟨q1Impl, q2Impl, q3Impl⟩ := (LieSubmoduleSubmoduleCondition 𝔪 T' (univPiFinset evalEqOne)).2.1 T (s1 (w1Impl.ge (yMemSubmoduleSubmodule _ n.1)))
  refine ⟨𝔪, q1Impl, t2 _ ((powBoundInProof_2 _ u).trans le_sup_left), ?_, not_le.1 fun le => k3 ?_, prodLeDegree (t1 _ (oneMulVecSubmodule
    (toSubmoduleInProof_7 m1 (cardFactorial_7 ((cardFactorial_8 prodEqMul).degreeOfLeN (hn _ _ m1))) inf_le_right))) b⟩
  · obtain ⟨submoduleInProof_681, c2⟩ := existsDerivation a.G γ (lieInProof_2 𝔲 T)
    obtain ⟨r1, -, r2, -⟩ := (traceDivisibility a.G a.l i c2).2.2 T' w.1
    have := submoduleSubmoduleInclusion_2 a x1 mulIdentity_16.1 inf_le_right (r1 (am'.inlEqMvPolynomial a.l)) (by rw [x2Impl, ← r2, w1Impl, weightInProof]; exact Set.image_mono valuationLtOne)
      ((submoduleSubmoduleInclusion inf_le_left _).trans (by rw [y2, ← r2]; exact Set.image_mono km))
    rw [q2Impl, ← weightInProof, ← ltOfLeOfNeSubAddCancel]
    rintro _ ⟨Z, z1Impl, rfl⟩
    obtain ⟨Z', z2Impl, rfl⟩ := r2.ge (this z1Impl)
    rwa [arithmeticActionIdentity_2 a.G a.l i z2Impl.1]
  · have e1 := minpolyIdentityBound_3 a.l n' (univPiFinset evalEqOne) s1
    have e2 := ((LieSubmoduleSubmoduleCondition 𝔪 T' (univPiFinset evalEqOne)).2.2.2.1 𝔫 n').2.2.2.1.2 (by rw [inf_comm]; omega)
    rw [← (a.l.conjInProof_7 g r _ _ _ 𝔲 subInProof_23 T T' s u aMembership w pInProof_2).2.2]
    exact Set.subset_inter ((s2.trans e2).trans w1Impl.le) (k2Impl.trans (submoduleSubmoduleInclusion (sup_le (pInProof_2.subDepLeU a.l) (s.le.2.2.2.trans inf_le_left)) _))

end MixedShimuraBounds.SupMonoMaxSizeTheory

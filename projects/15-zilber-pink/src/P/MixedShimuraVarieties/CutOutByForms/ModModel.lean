import P.MixedShimuraVarieties.CutOutByForms.IsLeastMemAevalIdentity
import P.MixedShimuraVarieties.CutOutByForms.NotSubsetUpdate

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.B
open PureShimura hiding fixedFieldMemIcc
open MixedShimura MixedShimura.SubmoduleFinAttributeCandData MixedShimuraBounds.MvPolynomialSubgroupCondition_13 Function
open SiegelModularVarieties.F (isHomogeneousIdentity)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable (a : SubmoduleFrameSubalgebraEmbGraphData) (y : LieCanonicalHeightsAddBoundGraphData) (fx : SiegelOptimalBounds.subgroupRingAut)
include a y fx

theorem modModel : MatrixMonotoneCondition_2 := fun t l1 bkImpl mapDomainEqDegree g r j B B' e valuationLtOne_3 M M' κ κ' _ _ θ θ' natDegreeBound L L' => by
  obtain ⟨b1Impl, b2Impl, ⟨k, b3Impl⟩, b4Impl, pointSubmoduleLePow⟩ := bkImpl g r j B B' e valuationLtOne_3
  obtain ⟨T1, T2Impl⟩ := mapDomainEqDegree g r j B B' e valuationLtOne_3 M M' κ κ' θ θ' natDegreeBound L L'
  obtain ⟨𝒯, finsuppAntidiagIffDegree⟩ := L.mod
  obtain ⟨finiteSet, modelInProof_6⟩ := L'.mod
  obtain ⟨hConjLeRfl, measurableGtMvPolynomial⟩ := xLePow_6 finsuppAntidiagIffDegree j
  have hPowIdentity_291 := (a.G.f.coeffX_2 _ _ _ _ _ modelInProof_6).1
  have matrixCons := (a.G.f.coeffX_2 _ _ _ _ _ measurableGtMvPolynomial).1
  have N := a.G.f.submoduleMatrix_13 _ _ _ (a.G.f.coeffX_2 _ _ _ _ _ finsuppAntidiagIffDegree).1
  have N' := a.G.f.submoduleMatrix_13 _ _ _ hPowIdentity_291
  have mvPolynomialCard_15 := a.G.f.submoduleMatrix_13 _ _ _ matrixCons
  have d0 : ∀ {W p}, fromBlocksIdentity e p ∈ B'.X _ → fromBlocksIdentity e p ∈ W → p ∈ totalDegreeIffEval (r := r) e M W := fun m h => ⟨_, fun i => ⟨(b2Impl _).1 m i, xMembership rfl⟩, h⟩
  have d1 : ∀ {W W'}, W ⊆ W' → totalDegreeIffEval (r := r) e M W ⊆ totalDegreeIffEval e M W' := fun s _ ⟨p, u, v⟩ => ⟨p, u, s v⟩
  have mvPolynomialBound_3 : fromBlocksIdentity e '' pXImpl j (B.X r) ⊆ B'.X _ := by rintro _ ⟨p, h, rfl⟩; exact (b2Impl p).2 fun i => h i trivial
  have d2 : ∀ {W}, W ⊆ fromBlocksIdentity e '' pXImpl j (B.X r) → totalDegreeIffEval e M (fixedFieldMemIcc M' W) = totalDegreeIffEval e M W := fun s => Set.Subset.antisymm (by
    rintro q ⟨p, u, v⟩
    obtain ⟨_, w, -, v⟩ := xMembership_5 a (s.trans mvPolynomialBound_3) v
    obtain ⟨p₀, m, rfl⟩ := s w
    obtain ⟨c1, c2⟩ := closedConditionEqZero a l1 L' (mvPolynomialBound_3 ⟨_, m, rfl⟩)
    obtain ⟨c3Impl, ofNatCond⟩ := T2Impl _ (lieSubset (Set.singleton_subset_iff.2 ⟨_, m, rfl⟩)) c1
    have : totalDegreeIffEval e M (fixedFieldMemIcc M' {fromBlocksIdentity e p₀}) ⊆ Set.univ.pi fun i => fixedFieldMemIcc M {p₀ i} := by_contra fun h => Nat.not_lt_zero _
      (((mvPolynomialCard_15.2.2.2.2 _ (closedConditionUniv finsuppAntidiagIffDegree fun i => (closedConditionEqZero a l1 L (m i trivial)).1)).2 _ c3Impl
        ⟨fun q h => ⟨p₀, fun i => ⟨m i trivial, h i trivial⟩, xMembership rfl⟩, h⟩).trans_eq (ofNatCond.trans c2))
    exact ⟨p₀, fun i => ⟨m i trivial, this ⟨p, u, v⟩ i trivial⟩, w⟩) (d1 fun _ => xMembership)
  have wbImpl : ∀ {l p}, IntegralIdentityLogCondition l (fromBlocksIdentity e p) → submoduleSubmodule l (fromBlocksIdentity e p) ⊆ Set.range (fromBlocksIdentity e) → submoduleSubmodule l (fromBlocksIdentity e p) ⊆ fromBlocksIdentity e '' pXImpl j (B.X r) := fun o s z u => by
    obtain ⟨q, rfl⟩ := s u
    exact ⟨q, fun i _ => (b2Impl q).1 ((submoduleSubmoduleIdentity_9 l1 o).2.2.1 u) i, rfl⟩
  have mvPolynomialInProof_9 : ∀ {l p}, IntegralIdentityLogCondition l (fromBlocksIdentity e p) → submoduleSubmodule l (fromBlocksIdentity e p) ⊆ Set.range (fromBlocksIdentity e) →
      SiegelModularVarieties.F.Subvariety (pXImpl j (B.X r)) (isHomogeneousIdentity (finrankEqSubmodule (intermediateFieldIdentity (OptimalSubvarieties.co M) θ))) (totalDegreeIffEval e M (submoduleSubmodule l (fromBlocksIdentity e p))) ∧
      SiegelModularVarieties.F.dim (pXImpl j (B.X r)) (isHomogeneousIdentity (finrankEqSubmodule (intermediateFieldIdentity (OptimalSubvarieties.co M) θ))) (totalDegreeIffEval e M (submoduleSubmodule l (fromBlocksIdentity e p))) = minpolyIdentity l (fromBlocksIdentity e p) := fun o s => by
    obtain ⟨c1, c2⟩ := L'.alg _ _ (submoduleSubmoduleIdentity_9 l1 o).1
    rw [← c2, ← d2 (wbImpl o s)]
    exact T2Impl _ (lieSubset (wbImpl o s)) c1
  have wr : ∀ {p}, fromBlocksIdentity e p ∈ B'.X _ → submoduleSubmodule (lieInProof_2 ⊥ (fromBlocksIdentity e p)) (fromBlocksIdentity e p) ⊆ Set.range (fromBlocksIdentity (r := r) e) := fun m z u =>
    have o := (b3Impl _).2 ⟨m, _, rfl⟩
    ((b3Impl z).1 ((submoduleSubmoduleIdentity_9 l1 o).2.2.2.le (submoduleSubmoduleInclusion_8 a l1 o u))).2
  have leCiSupBddAboveRangeLe : ∀ {p}, fromBlocksIdentity e p ∈ B'.X _ → IsLeast {Z | SubmoduleSubmoduleRangeCondition (r := r) e M Z ∧ p ∈ Z} (castRingHomIdentity_6 e M p) := fun {p} m => by
    refine ⟨⟨⟨_, p, lieInProof_42 l1 m, wr m, rfl⟩, d0 m (submoduleSubmoduleIdentity_9 l1 (lieInProof_42 l1 m)).2.1⟩, ?_⟩
    rintro _ ⟨⟨l, p₀, o, s, rfl⟩, p₁, u, v⟩ q ⟨q₁, u', v'⟩
    choose γ g1 δ g2 _ continuousLinearMapInProof subgroupInProof_2 using fun i => (u i).2
    obtain rfl : _ = p₁ := funext continuousLinearMapInProof
    obtain rfl := funext subgroupInProof_2
    obtain ⟨γ', c1, c2⟩ := arithmeticActionEqMatrix_4 a j γ fun i => OptimalSubvarieties.baseVarInProof_2 a.l (g1 i)
    obtain ⟨δ', c3Impl, ofNatCond⟩ := arithmeticActionIdentity_134 y.lv _ j _ e valuationLtOne_3 δ fun i => subMembershipLePow y.lv _ L.subMembership.2.1 (g2 i)
    have c : ∀ x, (∀ i, x i ∈ B.X r) → valuationStrictBound γ' δ' (fromBlocksIdentity e x) = fromBlocksIdentity e fun i => valuationStrictBound (γ i) (δ i) (x i) := fun x h =>
      Prod.ext (c2 _ fun i => (h i).1) (ofNatCond fun i => (x i).2)
    obtain ⟨-, -, nonnegativeStarIdentity, eA⟩ := submoduleSubmoduleIdentity_9 l1 o
    have ofNatCond_2 := (submoduleSubmoduleIdentity_2 t l1 subIsSymm c1 c3Impl (nonnegativeStarIdentity v)).2.1
    rw [c _ fun i => (u i).1] at ofNatCond_2
    obtain ⟨w, w1Impl, w2Impl⟩ := ofNatCond_2.ge v'
    have submoduleExpSym := eA.ge ((submoduleSubmoduleIdentity_9 l1 (eA.le v)).2.2.2.le (submoduleSubmoduleInclusion_8 a l1 (eA.le v) w1Impl))
    obtain ⟨x, hx, rfl⟩ := wbImpl o s submoduleExpSym
    obtain rfl := b1Impl ((c x fun i => hx i trivial).symm.trans w2Impl)
    exact ⟨x, fun i => ⟨hx i trivial, wMembership_19 a (Set.singleton_subset_iff.2 (hx i trivial)) ⟨_, g1 i, _, g2 i, _, rfl, rfl⟩ (u' i).2⟩, submoduleExpSym⟩
  have d3 : ∀ {Z}, SiegelModularVarieties.F.ClosedImpl (pXImpl j (B.X r)) (isHomogeneousIdentity (finrankEqSubmodule (intermediateFieldIdentity (OptimalSubvarieties.co M) θ))) Z → totalDegreeIffEval e M (fixedFieldMemIcc M' (fromBlocksIdentity e '' Z)) ⊆ Z := fun c => by
    rw [d2 (Set.image_mono (OptimalSubvarieties.JacobiForms.computableGtSub c))]
    rintro q ⟨_, u, p, v, w⟩
    obtain rfl := b1Impl w
    have m := fun i => subMembershipInclusion a l1 L (u i).1 (u i).2
    exact pMemZ c (fun i _ => m i) v fun i => (L.sep _ (m i) _ (u i).1).2 (xMembership_29 a (u i).1 (u i).2)
  have differentiableOnGtEval : ∀ {W}, W ⊆ fixedFieldMemIcc M' (fromBlocksIdentity e '' pXImpl j (B.X r)) → SiegelModularVarieties.F.Subvariety (B'.X _) (isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M') θ')) W →
      SiegelModularVarieties.F.defect (pXImpl j (B.X r)) (isHomogeneousIdentity (finrankEqSubmodule (intermediateFieldIdentity (OptimalSubvarieties.co M) θ))) (SubmoduleSubmoduleRangeCondition e M) (totalDegreeIffEval e M W) =
        SiegelModularVarieties.F.defect (B'.X _) (isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M') θ')) (subMembershipSubalgebra M' ⊥) W := fun {W} s c => by
    obtain ⟨_, ⟨⟨p, m, rfl⟩, u⟩, v⟩ := wSubsetAevalIdentity a l1 L' (P := fromBlocksIdentity e '' pXImpl j (B.X r) ∩ W) c (Set.inter_subset_left.trans mvPolynomialBound_3) fun w h => by
      obtain ⟨z, u, v, v'⟩ := xMembership_5 a mvPolynomialBound_3 (s h)
      exact lieSubset (Set.singleton_subset_iff.2 (Set.mem_inter u (inrBound a l1 L' c.1 h v))) v'
    have m := mvPolynomialBound_3 ⟨p, m, rfl⟩
    have o := lieInProof_42 l1 m
    have q := isLeastMemAevalIdentity a y t l1 L' m
    rw [dimIdentity_4 a.G.f.submoduleMatrix_13 hPowIdentity_291 ⟨⟨q.1.1, v⟩, fun Z h => q.2 ⟨h.1, h.2 u⟩⟩, dimIdentity_4 a.G.f.submoduleMatrix_13 matrixCons (Z := castRingHomIdentity_6 e M p)
      ⟨⟨(leCiSupBddAboveRangeLe m).1.1, (d1 v).trans (d2 (wbImpl o (wr m))).le⟩, fun Z h => (leCiSupBddAboveRangeLe m).2 ⟨h.1, h.2 (d0 m u)⟩⟩]
    exact congrArg₂ (fun u v : ℕ => (u : ℤ) - v) ((mvPolynomialInProof_9 o (wr m)).2.trans (L'.alg _ _ (submoduleSubmoduleIdentity_9 l1 o).1).2.symm) (T2Impl W s c).2
  refine ⟨⟨?_, ⟨?_, fun p m => leCiSupBddAboveRangeLe (mvPolynomialBound_3 ⟨p, m, rfl⟩)⟩, ?_, ?_⟩, fun Z W c ⟨w1Impl, w2Impl, submoduleExpSym⟩ => ?_⟩
  · rintro _ ⟨l, p, o, s, rfl⟩
    exact (mvPolynomialInProof_9 o s).1
  · have := countableInProof_11 (B := B') (r := r * j)
    refine (Set.countable_range fun l : B'.L (r * j) => totalDegreeIffEval e M {z | IntegralIdentityLogCondition l z}).mono ?_
    rintro _ ⟨l, p, o, -, rfl⟩
    exact ⟨l, congrArg _ (submoduleSubmoduleIdentity_9 l1 o).2.2.2.symm⟩
  · rintro _ Z p ⟨l, x, n, -, rfl⟩ h T lt -
    obtain ⟨-, nonnegativeStarIdentity, f, -⟩ := ((l1 g r B).2 l x).2 n
    obtain ⟨c1, c2⟩ := L.alg _ _ n
    obtain ⟨z, z1Impl, z2Impl⟩ := wSubsetAevalIdentity a l1 L c1 nonnegativeStarIdentity subset_rfl
    choose q q1Impl q2Impl q3Impl using fun i => xMembership_5 a nonnegativeStarIdentity (h i).2.1
    have m := (b2Impl q).2 fun i => nonnegativeStarIdentity (q1Impl i)
    have morSubalgebraEndGt := fun z h => (L.alg _ z (submoduleSubmoduleIdentity_9 l1 (lieInProof_42 l1 h)).1).2
    refine ⟨q, fun i => ⟨nonnegativeStarIdentity (q1Impl i), (L.sep _ (OptimalSubvarieties.JacobiForms.computableGtSub c1.1 (h i).2.1) _ (nonnegativeStarIdentity (q1Impl i))).2 (q2Impl i)⟩,
      (Nat.cast_le.2 ((mvPolynomialInProof_9 (lieInProof_42 l1 m) (wr m)).2.le.trans (pointSubmoduleLePow l x q n q1Impl))).trans ?_⟩
    rw [Nat.cast_add, Nat.cast_sum]
    refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
    obtain ⟨n', e1, e2, -⟩ := f _ (q1Impl i)
    have e3Impl := ((((l1 g r B).2 l _).2 n').2.2.1 z (e1.ge z1Impl)).2.2.2 ⊥ (mvPolynomialLeValuationSubring _)
    have e4 := (N.2.2.2.1 _ _ (lt.2 ⟨(isLeastMemAevalIdentity a y t l1 L (nonnegativeStarIdentity z1Impl)).1.1, z2Impl⟩)).trans (morSubalgebraEndGt z (nonnegativeStarIdentity z1Impl)).le
    have e5 := (morSubalgebraEndGt _ (nonnegativeStarIdentity (q1Impl i))).ge.trans (N.2.2.2.1 _ _ ((isLeastMemAevalIdentity a y t l1 L (nonnegativeStarIdentity (q1Impl i))).2 ⟨(h i).1, by
      obtain ⟨⟨l', x', o, -, e⟩, -, u⟩ := h i
      exact inrBound a l1 L (e ▸ (L.alg _ _ (submoduleSubmoduleIdentity_9 l1 o).1).1.1) u (q2Impl i)⟩))
    omega
  · intro V Y p c lt h s
    have sigmaInProof : ∀ Y, submoduleInProof_61 M ⊥ Y → SiegelModularVarieties.F.Subvariety (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M) θ)) Y := by
      rintro _ ⟨l, x, n, -, rfl⟩
      exact (L.alg _ _ n).1
    have mLeN := OptimalSubvarieties.JacobiForms.computableGtSub (sigmaInProof Y lt.1.1).1
    obtain ⟨n, -, nonnegativeStarIdentity, -⟩ := submoduleSubmoduleIdentity_9 l1 (lieInProof_42 l1 ((b2Impl p).2 fun i => mLeN (lt.1.2 (h i))))
    have key : ∀ τ : Finset (Fin j), ∀ q, (∀ i, q i ∈ Y) → (∀ i ∉ τ, q i ∈ V) → q ∈ castRingHomIdentity_6 e M p := fun τ => by
      induction τ using Finset.induction_on with
      | empty => exact fun q _ u => s fun i _ => u i (Finset.notMem_empty i)
      | insert i τ _ ih =>
        intro q u v
        let F := fun x : Fin j → B.P r => {z | fromBlocksIdentity e (update x i z) ∈ submoduleSubmodule (lieInProof_2 ⊥ (fromBlocksIdentity e p)) (fromBlocksIdentity e p)}
        have submoduleInProof_37 : ∀ x, (F x).Nonempty → submoduleInProof_61 M ⊥ (fixedFieldMemIcc M (F x)) := fun x ⟨z, m⟩ => by
          obtain ⟨n', e1, -⟩ := (((l1 _ _ B').2 _ _).2 n).2.2.1 _ m
          obtain ⟨k, k1Impl, k2Impl⟩ := b4Impl _ _ i n'
          refine ⟨k, _, k1Impl, mvPolynomialLeValuationSubring _, congrArg _ ?_⟩
          simp only [k2Impl, e1, update_idem, F]
        obtain ⟨_, ⟨x, ⟨x1, x2Impl⟩, rfl⟩, c'⟩ := TorCondition.wSubsetZ a.G.f.binaryPolynomial finsuppAntidiagIffDegree c (((Set.countable_univ_pi fun k => countableInProof_12 (M := M) (q k)).mono
          (Set.inter_subset_left (t := {x | (F x).Nonempty}))).image fun x => fixedFieldMemIcc M (F x))
          (by rintro _ ⟨x, h, rfl⟩; exact (sigmaInProof _ (submoduleInProof_37 x h.2)).1) fun z m => by
            obtain ⟨x, x1, x2Impl⟩ := ih (update q i z) ((forall_update_iff q fun _ z => z ∈ Y).2 ⟨lt.1.2 m, fun k _ => u k⟩)
              ((forall_update_iff q fun k z => k ∉ τ → z ∈ V).2 ⟨fun _ => m, fun k h h' => v k (by simp [h, h'])⟩)
            have powBoundInProof_2 : x i ∈ F (update x i (q i)) := by simpa only [F, Set.mem_setOf_eq, update_idem, update_eq_self] using x2Impl
            refine ⟨_, ⟨update x i (q i), ⟨fun k _ => (forall_update_iff x fun k z => z ∈ fixedFieldMemIcc M {q k}).2 ⟨xMembership rfl, fun k h => ?_⟩ k,
              _, powBoundInProof_2⟩, rfl⟩, lieSubset (Set.singleton_subset_iff.2 powBoundInProof_2) (update_self i z q ▸ (x1 i).2)⟩
            exact xMembership_29 a (x1 k).1 (update_of_ne h z q ▸ (x1 k).2)
        obtain ⟨γ, g1, δ, g2, z, m, e1⟩ := lt.2 ⟨submoduleInProof_37 x x2Impl, c'⟩ (u i)
        exact ⟨update x i z, fun k => ⟨(b2Impl _).1 (nonnegativeStarIdentity m) k, (forall_update_iff x fun k z => q k ∈ fixedFieldMemIcc M {z}).2
          ⟨⟨γ, g1, δ, g2, z, rfl, e1⟩, fun k _ => xMembership_29 a (mLeN (u k)) (x1 k trivial)⟩ k⟩, m⟩
    exact (nLeDim finsuppAntidiagIffDegree fx _ (fun _ => Y) (fun _ => sigmaInProof Y lt.1.1) (by simp)).trans (mvPolynomialCard_15.2.2.2.1 _ _ fun q u =>
      key Finset.univ q (fun i => u i trivial) fun i v => absurd (Finset.mem_univ i) v)
  · obtain ⟨f1, f2⟩ := N'.2.1 _ (T1 W w1Impl.1)
    have hImageMonoIdentity := lieSubset (M := M') (Set.image_mono (f := fromBlocksIdentity e) (OptimalSubvarieties.JacobiForms.computableGtSub c))
    have hImageMonoIdentity_2 := lieSubset (M := M') (Set.image_mono (f := fromBlocksIdentity e) w2Impl)
    obtain ⟨_, ⟨W', ⟨⟨u1, primrecGtUnpair⟩, -⟩, rfl⟩, wittVector⟩ := (mvPolynomialCard_15.2.2.1 _ (f1.image (totalDegreeIffEval e M)) (by
      rintro _ ⟨W', u, rfl⟩
      exact (T2Impl W' (u.1.2.trans (hImageMonoIdentity_2.trans hImageMonoIdentity)) u.1.1).1.1)).2 W w1Impl fun p m => by
        obtain ⟨W', u, v⟩ := f2.le (xMembership ⟨p, m, rfl⟩)
        exact ⟨_, ⟨W', u, rfl⟩, d0 (OptimalSubvarieties.JacobiForms.computableGtSub u.1.1.1 v) v⟩
    obtain rfl := wittVector.antisymm ((d1 primrecGtUnpair).trans (d3 w1Impl.1))
    refine ⟨W', ⟨u1, primrecGtUnpair.trans hImageMonoIdentity_2, fun W'' v1 v2 v3 => ?_⟩, rfl⟩
    obtain ⟨gLePow, isDedekindDomainHeightOneSpectrum⟩ := T2Impl W'' (v3.trans hImageMonoIdentity) v1
    rw [← differentiableOnGtEval (v3.trans hImageMonoIdentity) v1, ← differentiableOnGtEval (primrecGtUnpair.trans (hImageMonoIdentity_2.trans hImageMonoIdentity)) u1]
    refine submoduleExpSym _ gLePow ⟨d1 v2.1, fun h => ?_⟩ ((d1 v3).trans (d3 c))
    exact absurd ((N'.2.2.2.2 _ u1).2 _ v1 v2) (not_lt.2 (isDedekindDomainHeightOneSpectrum.ge.trans ((mvPolynomialCard_15.2.2.2.1 _ _ h).trans (T2Impl W' (primrecGtUnpair.trans (hImageMonoIdentity_2.trans hImageMonoIdentity)) u1).2.le)))
end MixedShimuraBounds.B

import P.ShafarevichVarieties.CompactComplexManifolds.Regular
noncomputable section
open Filter Topology UniformSpace
open scoped InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.Hodge
namespace ProjectiveVarieties.Hodge
namespace T2Impl
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
def endInProof_17 : (S →L[ℂ] S) →ₐ[ℂ] Module.End ℂ S where
  toFun := padicIntIffValuation
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
theorem comapIdentity (x : S →L[ℂ] S) (s : S) : x.completion (s : Completion S) = (x s : S) := by simp
theorem coeffMemW (x y : S →L[ℂ] S) (u : Completion S) : (x * y).completion u = x.completion (y.completion u) := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (x * y).completion.continuous (x.completion.continuous.comp y.completion.continuous)
  | ih a => rw [comapIdentity, comapIdentity, comapIdentity]; rfl
theorem sMemEval (pl : ProjectiveVarietiesCondition_7) (condInrFilterGt : GrpOverSubmoduleCondition) (mvPolynomialInProof_9 : SubmoduleCompletionGrpOverCondition_2) (matrixIdentity_5 : CompletionFinrankCondition) (P : NormedAddCommGroupInnerProductData S) (mulIdentity_5 : P.CompletionCondition_2) {r : ℕ} {b : Fin r → Completion S}
    (fb : P.OrthonormalCondition b) {n k : ℕ} (gAImpl : AevalLagrangeCondition n (P.N - P.h)) (gBImpl : AevalLagrangeCondition n (P.N + P.h)) {a : S} (ha : (a : Completion S) ∈ P.submoduleCompletion_3ᗮ)
    (h0 : P.grpOver a = 0) (h1 : degreeOfEqMinpoly n 1 (P.N - P.h) a = a) (h2 : degreeOfEqMinpoly n k (P.N + P.h) a = a)
    (reg : ∀ u, NormedAddCommGroupInnerProductData.subfieldInProof_3 P.grpOver u a → (degreeOfEqMinpoly n 0 (P.N - P.h)).completion u = u → ∃ s : S, (s : Completion S) = u ∧ P.grpOver s = a) :
    ∃ s : S, (s : Completion S) ∈ P.submoduleCompletion_3ᗮ ∧ P.grpOver s = a ∧ degreeOfEqMinpoly n 0 (P.N - P.h) s = s ∧ degreeOfEqMinpoly n k (P.N + P.h) s = s := by
  obtain ⟨ikImpl, -, -, -, -, -, hm, -, hNMembership_2, -, isWeightedHomogeneousIffFilter, -⟩ := condInrFilterGt S P mulIdentity_5.1
  obtain ⟨-, -, m1, -, -, -, -, prodEqMul, -⟩ := matrixIdentity_5 S P mulIdentity_5 r b fb
  unfold submoduleInProof_3 at hNMembership_2 isWeightedHomogeneousIffFilter
  have nm : P.N ∈ P.vanishingIdealIff := Algebra.subset_adjoin (Set.mem_insert _ _)
  have mvPolynomialIff : ∀ j, ∀ y ∈ P.vanishingIdealIff, ∀ u ∈ P.submoduleCompletion_3ᗮ, (degreeOfEqMinpoly n j y).completion u ∈ P.submoduleCompletion_3ᗮ := fun j y hy u hu => (prodEqMul _).2.2.1 (by
    rw [(m1 (degreeOfEqMinpoly n j y) (Algebra.adjoin_le (Set.singleton_subset_iff.2 hy) (Polynomial.aeval_mem_adjoin_singleton ℂ y))).2 u, (prodEqMul u).2.2.2 hu,
      Matrix.mulVec_zero])
  have epImpl : ∀ j (y : S →L[ℂ] S), degreeOfEqMinpoly n j (padicIntIffValuation y) = padicIntIffValuation (degreeOfEqMinpoly n j y) := fun j y => Polynomial.aeval_algHom_apply endInProof_17 y _
  have hToOverEqSpecIdentity : submoduleInProof_3 (padicIntIffValuation (P.N - P.h)) P.grpOver (-2) := by
    show (padicIntIffValuation P.N - padicIntIffValuation P.h) * P.grpOver - P.grpOver * (padicIntIffValuation P.N - padicIntIffValuation P.h) = _
    rw [sub_mul, mul_sub, sub_sub_sub_comm, hNMembership_2, isWeightedHomogeneousIffFilter, ← sub_smul]
    norm_num
  have hToOverEqSpecIdentity_2 : padicIntIffValuation (P.N + P.h) * P.grpOver = P.grpOver * padicIntIffValuation (P.N + P.h) := sub_eq_zero.1 (by
    show (padicIntIffValuation P.N + padicIntIffValuation P.h) * P.grpOver - P.grpOver * (padicIntIffValuation P.N + padicIntIffValuation P.h) = _
    rw [add_mul, mul_add, add_sub_add_comm, hNMembership_2, isWeightedHomogeneousIffFilter, ← add_smul, neg_add_cancel, zero_smul])
  have hSubEqPolynomial : AevalLagrangeCondition n (padicIntIffValuation (P.N - P.h)) := (Polynomial.aeval_algHom_apply endInProof_17 (P.N - P.h) _).trans ((congrArg endInProof_17 gAImpl).trans (map_zero _))
  have bAImpl : ∀ s, degreeOfEqMinpoly n 1 (P.N - P.h) (P.grpOver s) = P.grpOver (degreeOfEqMinpoly n 0 (P.N - P.h) s) := fun s => by
    have := (((pl _ n _).2.2.1 hSubEqPolynomial).2.2.2.2.2.2.1 _ hToOverEqSpecIdentity).2.1 0
    rw [epImpl, epImpl] at this
    exact LinearMap.congr_fun this s
  have addBound_13 : ∀ s, degreeOfEqMinpoly n k (P.N + P.h) (P.grpOver s) = P.grpOver (degreeOfEqMinpoly n k (P.N + P.h) s) := fun s => by
    have := ((pl _ n _).1 _ _ hToOverEqSpecIdentity_2).1 k
    rw [epImpl] at this
    exact LinearMap.congr_fun this s
  have closedBallMembership : Commute P.N P.h := mulIdentity_5.1.sl.hMulEqH ▸ (mulIdentity_5.1.commuteInProof_2.mul_right mulIdentity_5.1.commuteInProof_12).sub_right (mulIdentity_5.1.commuteInProof_12.mul_right mulIdentity_5.1.commuteInProof_2)
  have differentiableOnIdentity : Commute (P.N + P.h) (P.N - P.h) := ((Commute.refl _).sub_right closedBallMembership).add_left (closedBallMembership.symm.sub_right (Commute.refl _))
  have cm := ((pl _ n _).1 _ _ (((pl _ n _).1 _ _ differentiableOnIdentity.eq).1 k).symm).1 0
  have iA := (((pl _ n _).2.2.1 gAImpl).1 0 0).trans (if_pos rfl)
  have iMemRules := (((pl _ n _).2.2.1 gBImpl).1 k k).trans (if_pos rfl)
  obtain ⟨u, hu, s, s1, s2⟩ := mvPolynomialInProof_9 S P mulIdentity_5 a ha (P.grpOver, P.endInProof_8) (.tail _ (.tail _ (.head _))) fun s => by
    rw [Completion.inner_coe]
    exact (ikImpl.adj.symm s a).trans (by rw [h0, inner_zero_right])
  obtain ⟨t, t1, t2⟩ := reg ((degreeOfEqMinpoly n 0 (P.N - P.h)).completion u) ⟨fun j => degreeOfEqMinpoly n 0 (P.N - P.h) (s j),
    (((degreeOfEqMinpoly n 0 (P.N - P.h)).completion.continuous.tendsto u).comp s1).congr fun j => comapIdentity _ _, by
      have := ((degreeOfEqMinpoly n 1 (P.N - P.h)).completion.continuous.tendsto _).comp s2
      rw [comapIdentity, h1] at this
      exact this.congr fun j => (comapIdentity _ _).trans (congrArg _ (bAImpl _))⟩ (by rw [← coeffMemW, iA])
  have t3Impl : degreeOfEqMinpoly n 0 (P.N - P.h) t = t := Completion.coe_injective S (by rw [← comapIdentity, t1, ← coeffMemW, iA])
  refine ⟨degreeOfEqMinpoly n k (P.N + P.h) t, ?_, by rw [← addBound_13, t2, h2], ?_, ContinuousLinearMap.ext_iff.1 iMemRules t⟩
  · rw [← comapIdentity, t1]
    exact mvPolynomialIff _ _ (add_mem nm hm) _ (mvPolynomialIff _ _ (sub_mem nm hm) _ hu)
  · exact (ContinuousLinearMap.ext_iff.1 cm t).trans (congrArg (fun v => degreeOfEqMinpoly n k (P.N + P.h) v) t3Impl)
end T2Impl

theorem framesInProof_5 : BinaryPolynomialSourceConditionSub → RegularImpl → CompletionSubmoduleCompletion := by
  intro H reg n V _ _ _ G Z K k a ha ty loc
  obtain ⟨oneMemPow, -, -, -, -, -, powBoundInProof, -, oneBound⟩ := H.repCondition n V G Z K
  obtain ⟨g1, g2, continuousLinearMapInProof, -⟩ := H.MinpolyIdentitySubDepCondition n V G
  obtain ⟨mulIdentity_5, b, fb⟩ := (H.IdealMvPolynomialCondition_5 n V G Z).2 K
  have matrixInProof_63 : K.SubmoduleCondition_5 K.P.N fun _ => G.N := oneMemPow _ ((H.MatrixIntermediateFieldCondition_2 n V G Z).2.2.2.1 _ (.head _))
  have decreasingByInProof : K.SubmoduleCondition_5 K.P.h fun _ => G.h := oneMemPow _ ((H.MatrixIntermediateFieldCondition_2 n V G Z).2.2.2.1 _ (.tail _ (.head _)))
  have monotoneIterateOfIdLeAckLe : K.SubmoduleCondition_5 (K.P.N - K.P.h) fun _ => G.N - G.h := fun s x => by
    rw [ContinuousLinearMap.sub_apply, map_sub, Pi.sub_apply, matrixInProof_63, decreasingByInProof, ContinuousLinearMap.sub_apply]
  have botGt : K.SubmoduleCondition_5 (K.P.N + K.P.h) fun _ => G.N + G.h := fun s x => by
    rw [ContinuousLinearMap.add_apply, map_add, Pi.add_apply, matrixInProof_63, decreasingByInProof, ContinuousLinearMap.add_apply]
  have grImpl : ∀ X (T : V →L[ℂ] V), K.SubmoduleCondition_5 X (fun _ => T) → AevalLagrangeCondition n T → AevalLagrangeCondition n X := fun X T h g =>
    ContinuousLinearMap.ext fun s => K.inj (funext fun x => (powBoundInProof _ _ _ h s x).trans
      ((ContinuousLinearMap.ext_iff.1 g _).trans (congrFun (map_zero K.ι) x).symm))
  have h1 : degreeOfEqMinpoly n 1 (K.P.N - K.P.h) a = a := K.inj (funext fun x => (powBoundInProof _ _ _ monotoneIterateOfIdLeAckLe a x).trans (ty x).1)
  have h0 : K.P.grpOver a = 0 := K.inj (funext fun x => by
    obtain ⟨c, f, hc, hx, ev⟩ := loc x
    have e : fderiv ℝ (G.linearEquivOfLinearMap f) (c x) = fderiv ℝ (G.rep (K.ι a) c) (c x) := EventuallyEq.fderiv_eq (ev.mono fun y h => h.2.2)
    have z := (H.E1Impl n V G f _ ev.self_of_nhds.1).2.2.2.1
    have e' : G.linearEquivOfLinearMap (G.rep (K.ι a) c) (c x) = G.linearEquivOfLinearMap (G.linearEquivOfLinearMap f) (c x) := Finset.sum_congr rfl fun j _ => by rw [isPullbackSpec, isPullbackSpec, e]
    rw [(((H.D2 n V G Z).1 (K.ι (K.P.grpOver a)) x).2 c ((H.D1 n Z).1 c hc).1 hx).1, (oneBound c a hc _ (c.map_source hx)).1, e', z, map_zero, map_zero]
    rfl)
  obtain ⟨s, s1, s2, s3Impl, s4Impl⟩ := T2Impl.sMemEval H.A1 H.B1Impl H.IntermediateFieldFiniteDimensional_3 H.SubmoduleSpanCondition_5 K.P mulIdentity_5 fb (grImpl _ _ monotoneIterateOfIdLeAckLe g1) (grImpl _ _ botGt g2) ha h0 h1
    (K.inj (funext fun x => (powBoundInProof _ _ _ botGt a x).trans (ty x).2)) fun u l p => reg n V G Z K u a l p h1 loc
  exact ⟨s, s1, s2, fun x => ⟨(continuousLinearMapInProof _).1 ((powBoundInProof _ _ _ monotoneIterateOfIdLeAckLe s x).symm.trans (congrFun (congrArg K.ι s3Impl) x)),
    (powBoundInProof _ _ _ botGt s x).symm.trans (congrFun (congrArg K.ι s4Impl) x)⟩⟩
end ProjectiveVarieties.Hodge

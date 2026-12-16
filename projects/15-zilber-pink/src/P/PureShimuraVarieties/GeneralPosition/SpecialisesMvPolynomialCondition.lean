import P.PureShimuraVarieties.GeneralPosition.GeneralPosition
set_option autoImplicit false
namespace SubdomainZilberPink.DiffContDiffOnDifferentiableOnData
open Set SiegelModularVarieties.F
variable {A G ι : Type} [Group G] {a : G → A → A} {Λ : Subgroup G} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)}

def SpecialisesMvPolynomialCondition (X : Set A) (𝓕 : Set (A → ℂ)) (T : ι → Set A → Prop) (V : Set A) : Prop := ∃ 𝒰 : Set ι, 𝒰.Finite ∧
  ∀ W, Optimal X 𝓕 (fun S => ∃ i, T i S) V W → ∃ i ∈ 𝒰, ∃ S, T i S ∧ IsLeast {S | (∃ i, T i S) ∧ W ⊆ S} S

variable (c : UniformlyEncardCondition a Λ X 𝓕 𝓕') (n1 : submoduleMatrix) (n : EmptyClosedUnionDimData X 𝓕) {T T' : ι → Set A → Prop}
  (t1 : ∀ i γ, ∃ i', ∀ S, T i S → T i' (a γ '' S)) (t2 : ∀ i S', T' i S' ↔ ∃ S, T i S ∧ S' = SiegelModularVarieties.F.inrBound a ⊤ S)
  (s3Impl : ClosedConditionIsLeastCondition X 𝓕 fun S => ∃ i, T i S)
include c n1 n t1 t2 s3Impl
theorem UniformlyEncardCondition.differentiableOnGtEval {W : Set A} (w : Subvariety X 𝓕 W) :
    defect X 𝓕' (fun S => ∃ i, T' i S) (SiegelModularVarieties.F.inrBound a ⊤ W) = defect X 𝓕 (fun S => ∃ i, T i S) W :=
  dimHSEq c.cl n1 n c.act c.arrGt (fun S ⟨i, h⟩ γ _ => (t1 i γ).imp fun _ u => u S h) (fun S' =>
    ⟨fun ⟨i, h⟩ => ((t2 i S').1 h).imp fun _ u => ⟨⟨i, u.1⟩, u.2⟩, fun ⟨S, ⟨i, h⟩, e⟩ => ⟨i, (t2 i S').2 ⟨S, h, e⟩⟩⟩) s3Impl w
theorem UniformlyEncardCondition.actArrGt (h : ∀ V, Subvariety X 𝓕 V → SpecialisesMvPolynomialCondition X 𝓕 T V) (V' : Set A) (v' : Subvariety X 𝓕' V') :
    SpecialisesMvPolynomialCondition X 𝓕' T' V' := by
  obtain ⟨V, v, rfl⟩ := closedConditionIdentity c.cl n1 n c.act c.arrGt v'
  refine (h V v).imp fun 𝒰 u => ⟨u.1, fun W' ⟨w1Impl, w2Impl, submoduleExpSym⟩ => ?_⟩
  obtain ⟨W, w, l, rfl⟩ := closedConditionIdentity_2 c.cl n1 n c.act c.arrGt w1Impl v.1 w2Impl
  obtain ⟨i, hi, S, b, ⟨-, b1Impl⟩, b2Impl⟩ := u.2 W ⟨w, l, fun Z z y x => by
    rw [← c.differentiableOnGtEval n1 n t1 t2 s3Impl w, ← c.differentiableOnGtEval n1 n t1 t2 s3Impl z]
    exact submoduleExpSym _ (c.intermediateFieldGt z) (ltOfLeOfNeMonotone n1 n c.act c.arrGt w z y) (inrBoundInclusion x)⟩
  have b3Impl := (t2 i _).2 ⟨S, b, rfl⟩
  refine ⟨i, hi, _, b3Impl, ⟨⟨i, b3Impl⟩, inrBoundInclusion b1Impl⟩, fun S' ⟨⟨j, p⟩, q⟩ => ?_⟩
  obtain ⟨R, r, rfl⟩ := (t2 j S').1 p
  have r' := (s3Impl.1 R ⟨j, r⟩).1
  obtain ⟨γ, t, e⟩ := zInclusion n1 n c.arrGt w r' ((wInclusion c.act (wSubsetX w.1)).trans q)
  exact (inrBoundInclusion (b2Impl ⟨(t1 j γ).imp fun _ u => u R r, e⟩)).trans (subsetAntisymmMulMemEq c.act t (wSubsetX r')).subset
theorem UniformlyEncardCondition.closedConditionWInclusion_2 (h : ∀ V, Subvariety X 𝓕' V → SpecialisesMvPolynomialCondition X 𝓕' T' V) (V₀ : Set A) (v₀ : Subvariety X 𝓕 V₀) :
    SpecialisesMvPolynomialCondition X 𝓕 T V₀ := by
  by_contra supportLeLog
  obtain ⟨V, ⟨v, hV⟩, m⟩ := n.wf {V | Subvariety X 𝓕 V ∧ ¬ SpecialisesMvPolynomialCondition X 𝓕 T V} ⟨V₀, v₀, supportLeLog⟩ fun _ u => u.1.1
  obtain ⟨i, cp, un, -⟩ := n1 A X 𝓕 n
  have ssImpl := fun {W} (w : Subvariety X 𝓕 W) => wInclusion c.act (wSubsetX w.1)
  have differentiableOnGtEval := fun {W} (w : Subvariety X 𝓕 W) => c.differentiableOnGtEval n1 n t1 t2 s3Impl w
  have := c.fin
  obtain ⟨𝒰, u1, primrecGtUnpair⟩ := h _ (c.intermediateFieldGt v)
  choose τ hτ using t1
  have f := ((c.arrGt V v.1).1.inter_of_left {Y | ¬ V ⊆ Y}).biUnion
    (t := fun Y => {Z | Maximal (fun Z => Subvariety X 𝓕 Z ∧ Z ⊆ V ∩ Y) Z})
    fun Y ⟨⟨γ, _, e⟩, _⟩ => (cp _ (i V Y v.1 (e ▸ c.mv V v.1 γ))).1
  choose! 𝒱 f1 f2 using fun V₁ (u : V₁ ∈ f.toFinset) => (mem_iUnion₂.1 (f.mem_toFinset.1 u)).elim fun Y y =>
    y.elim fun y b => (by_contra fun z => y.2 ((m ⟨b.1.1, z⟩ (b.1.2.trans inter_subset_left)).trans
      (b.1.2.trans inter_subset_right)) : SpecialisesMvPolynomialCondition X 𝓕 T V₁)
  refine hV ⟨_, (u1.image2 (fun i (q : G ⧸ Λ) => τ i q.out) finite_univ).union (f.toFinset.finite_toSet.biUnion f1),
    fun W ⟨w1Impl, w2Impl, submoduleExpSym⟩ => ?_⟩
  by_cases hW : ∃ γ, W ⊆ a γ '' V ∧ ¬ V ⊆ a γ '' V
  · obtain ⟨γ, b1Impl, b2Impl⟩ := hW
    obtain ⟨k1Impl, k2Impl⟩ := cp _ (i V _ v.1 (c.mv V v.1 γ))
    obtain ⟨V₁, k3, k4⟩ := (un _ k1Impl fun _ u => u.1.1.1).2 W w1Impl ((subset_inter w2Impl b1Impl).trans k2Impl.subset)
    have k5 := f.mem_toFinset.2 (mem_biUnion ⟨⟨γ, trivial, rfl⟩, b2Impl⟩ k3)
    exact (f2 V₁ k5 W ⟨w1Impl, k4, fun W' x y z => submoduleExpSym W' x y (z.trans (k3.1.2.trans inter_subset_left))⟩).imp
      fun _ u => ⟨.inr (mem_biUnion k5 u.1), u.2⟩
  obtain ⟨j, hj, _, p, ⟨-, p1⟩, p2⟩ := primrecGtUnpair _ ⟨c.intermediateFieldGt w1Impl, inrBoundInclusion w2Impl, fun W' x y z => by
    obtain ⟨Y, y1Impl, y2, rfl⟩ := closedConditionIdentity_2 c.cl n1 n c.act c.arrGt x v.1 z
    obtain ⟨γ, t, b⟩ := zInclusion n1 n c.arrGt w1Impl y1Impl.1 ((ssImpl w1Impl).trans y.1)
    have hRLeY := closedCondition_2 c.act c.arrGt t y1Impl
    have e := subsetAntisymmMulMemEq c.act t (wSubsetX y1Impl.1)
    have b1Impl : a γ '' V ⊆ V := c.strict n.wf v.1 (closedCondition_2 c.act c.arrGt t v)
      (by_contra fun z => hW ⟨γ, b.trans (image_mono y2), z⟩) fun _ ⟨x, u, e⟩ => ⟨γ, t, x, u, e.symm⟩
    rw [← e, differentiableOnGtEval w1Impl, differentiableOnGtEval hRLeY]
    exact submoduleExpSym _ hRLeY ⟨b, fun l => y.2 (e.superset.trans (inrBoundInclusion l))⟩ ((image_mono y2).trans b1Impl)⟩
  obtain ⟨R, r, rfl⟩ := (t2 j _).1 p
  have r' := s3Impl.1 R ⟨j, r⟩
  obtain ⟨γ, t, e⟩ := zInclusion n1 n c.arrGt w1Impl r'.1 ((ssImpl w1Impl).trans p1)
  obtain ⟨S, ⟨⟨k, s⟩, b1Impl⟩, b2Impl⟩ := s3Impl.2 W w1Impl
  have l := b2Impl ⟨⟨_, hτ j γ R r⟩, e⟩
  refine ⟨_, .inl ⟨j, hj, γ, trivial, rfl⟩, S, ?_, ⟨⟨k, s⟩, b1Impl⟩, b2Impl⟩
  rw [l.antisymm (c.strict n.wf (s3Impl.1 S ⟨k, s⟩).1 (closedCondition_2 c.act c.arrGt t r') l fun _ ⟨x, u, e⟩ =>
    p2 ⟨⟨k, (t2 k _).2 ⟨S, s, rfl⟩⟩, inrBoundInclusion b1Impl⟩ ⟨γ, t, x, u, e.symm⟩), ← c.matrixAckMembership r'.1]
  exact hτ j _ R r

end SubdomainZilberPink.DiffContDiffOnDifferentiableOnData

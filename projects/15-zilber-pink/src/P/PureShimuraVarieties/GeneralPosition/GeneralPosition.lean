import P.SiegelModularVarieties.NoetherianClosedSets.ClosedCondition
set_option autoImplicit false
namespace SubdomainZilberPink.DiffContDiffOnDifferentiableOnData
open Set SiegelModularVarieties.F
variable {A G : Type} [Group G] {a : G → A → A} {Λ : Subgroup G} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)}

theorem closedIffMvPolynomial {W : Set A} : ClosedImpl X 𝓕 W ↔ W ⊆ X ∧ ∀ τ ∈ X, τ ∉ W → ∃ f ∈ 𝓕, f τ ≠ 0 ∧ ∀ σ ∈ W, f σ = 0 :=
  ⟨fun ⟨_, t, e⟩ => ⟨fun _ u => (e.subset u).1, fun _ h n => by_contra fun c => n (e.superset ⟨h, fun f hf =>
    by_contra fun z => c ⟨f, t hf, z, fun _ u => (e.subset u).2 f hf⟩⟩)⟩,
  fun ⟨h1, h2⟩ => ⟨{f ∈ 𝓕 | ∀ σ ∈ W, f σ = 0}, fun _ h => h.1, Subset.antisymm (fun x u => ⟨h1 u, fun _ h => h.2 x u⟩)
    fun x u => by_contra fun n => let ⟨f, b1Impl, b2Impl, b3Impl⟩ := h2 x u.1 n; b2Impl (u.2 f ⟨b1Impl, b3Impl⟩)⟩⟩
theorem closedMembership_4 {ι : Type} {I : Set ι} {W : ι → Set A} (h : ∀ i ∈ I, ClosedImpl X 𝓕 (W i)) :
    ClosedImpl X 𝓕 {x ∈ X | ∀ i ∈ I, x ∈ W i} := closedIffMvPolynomial.2 ⟨fun _ u => u.1, fun x u n => by
  obtain ⟨i, hi, b⟩ : ∃ i ∈ I, x ∉ W i := by_contra fun c => n ⟨u, fun i hi => by_contra fun z => c ⟨i, hi, z⟩⟩
  obtain ⟨f, b1Impl, b2Impl, b3Impl⟩ := (closedIffMvPolynomial.1 (h i hi)).2 x u b
  exact ⟨f, b1Impl, b2Impl, fun σ v => b3Impl σ (v.2 i hi)⟩⟩
def ClosedMinimalCondition (X : Set A) (𝓕 : Set (A → ℂ)) : Prop :=
  ∀ 𝒞 : Set (Set A), 𝒞.Nonempty → (∀ Y ∈ 𝒞, ClosedImpl X 𝓕 Y) → ∃ Y, Minimal (· ∈ 𝒞) Y
def GeneralPositionImpl (X : Set A) (𝓕 : Set (A → ℂ)) : Prop := ∀ V, Subvariety X 𝓕 V → ∀ 𝒵 : Set (Set A), 𝒵.Countable →
  (∀ Z ∈ 𝒵, ClosedImpl X 𝓕 Z) → V ⊆ ⋃₀ 𝒵 → ∃ Z ∈ 𝒵, V ⊆ Z
theorem wellFoundedLTIff : ClosedMinimalCondition X 𝓕 ↔ WellFoundedLT {W // ClosedImpl X 𝓕 W} := by
  refine ⟨fun h => WellFounded.wellFounded_iff_has_min.2 fun s hs => ?_, fun h 𝒞 ⟨Y, hY⟩ hc => ?_⟩
  · obtain ⟨_, ⟨Y, hY, rfl⟩, m⟩ := h (Subtype.val '' s) (hs.image _) (forall_mem_image.2 fun Y _ => Y.2)
    exact ⟨Y, hY, fun Z hZImpl l => l.not_ge (m ⟨Z, hZImpl, rfl⟩ l.le)⟩
  · obtain ⟨Z, hZImpl, m⟩ := WellFounded.has_min h {Z | Z.1 ∈ 𝒞} ⟨⟨Y, hc Y hY⟩, hY⟩
    exact ⟨Z.1, hZImpl, fun W hW l => by_contra fun n => m ⟨W, hc W hW⟩ hW (lt_of_le_not_ge l n)⟩

structure UniformlyEncardCondition (a : G → A → A) (Λ : Subgroup G) (X : Set A) (𝓕 𝓕' : Set (A → ℂ)) : Prop where
  act : HWCondition a ⊤ X
  fin : Λ.FiniteIndex
  empty : ClosedImpl X 𝓕 ∅
  union : ∀ Y Z, ClosedImpl X 𝓕 Y → ClosedImpl X 𝓕 Z → ClosedImpl X 𝓕 (Y ∪ Z)
  mv : ∀ W, ClosedImpl X 𝓕 W → ∀ γ, ClosedImpl X 𝓕 (a γ '' W)
  inv : ∀ W, ClosedImpl X 𝓕 W → ∀ s ∈ Λ, ∀ x ∈ W, a s x ∈ W
  cl : ∀ W, ClosedImpl X 𝓕' W ↔ ClosedImpl X 𝓕 W ∧ inrBound a ⊤ W = W

variable (c : UniformlyEncardCondition a Λ X 𝓕 𝓕') {W : Set A}
include c
theorem UniformlyEncardCondition.mul (δ γ : G) (h : W ⊆ X) : a (δ * γ) '' W = a δ '' (a γ '' W) := by
  rw [image_image]
  exact image_congr fun x u => ((c.act x (h u)).2 γ trivial).2 δ trivial
theorem UniformlyEncardCondition.matrixAckMembership (h : ClosedImpl X 𝓕 W) (γ : G) : a (γ : G ⧸ Λ).out '' W = a γ '' W := by
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul Λ γ
  have w := wSubsetX h
  rw [hs, c.mul _ _ w]
  exact congrArg _ (Subset.antisymm (image_subset_iff.2 (c.inv W h s s.2)) fun x u =>
    image_mono (image_subset_iff.2 (c.inv W h _ (inv_mem s.2))) ((wIdentity_7 c.act trivial w).superset u))
theorem UniformlyEncardCondition.arrGt : ClosedCondition_2 a ⊤ X 𝓕 := fun W h =>
  have := c.fin
  ⟨(finite_range fun q : G ⧸ Λ => a q.out '' W).subset fun _ ⟨γ, _, e⟩ => ⟨γ, (c.matrixAckMembership h γ).trans e.symm⟩,
    fun γ _ => c.mv W h γ⟩
theorem UniformlyEncardCondition.inrBound (h : ClosedImpl X 𝓕 W) : ClosedImpl X 𝓕' (inrBound a ⊤ W) := by
  refine (c.cl _).2 ⟨?_, subsetAntisymmWInclusionEq c.act (wSubsetX h)⟩
  have k : ∀ 𝒞 : Set (Set A), 𝒞.Finite → (∀ Y ∈ 𝒞, ClosedImpl X 𝓕 Y) → ClosedImpl X 𝓕 (⋃₀ 𝒞) := fun 𝒞 f => by
    induction 𝒞, f using Set.Finite.induction_on with
    | empty => exact fun _ => sUnion_empty.symm ▸ c.empty
    | insert _ _ ih =>
      exact fun u => sUnion_insert _ _ ▸ c.union _ _ (forall_mem_insert.1 u).1 (ih (forall_mem_insert.1 u).2)
  rw [inrBoundIdentity_6]
  exact k _ (c.arrGt W h).1 fun _ ⟨γ, _, e⟩ => e ▸ c.mv W h γ
theorem UniformlyEncardCondition.finClosed (h : ClosedMinimalCondition X 𝓕') : ClosedMinimalCondition X 𝓕 := by
  have := c.fin
  have := wellFoundedLTIff.1 h
  let Φ : {W // ClosedImpl X 𝓕 W} → Set (G ⧸ Λ) → {W // ClosedImpl X 𝓕' W} := fun W I =>
    ⟨_, c.inrBound (closedMembership_4 (I := I) fun q _ => c.mv W.1 W.2 q.out)⟩
  have m : Monotone Φ := fun W W' l I => inrBoundInclusion fun x u => ⟨u.1, fun q hq => image_mono l (u.2 q hq)⟩
  refine wellFoundedLTIff.2 (StrictMono.wellFoundedLT (f := Φ) fun W W' l => lt_of_le_not_ge (m l.le) fun e => l.not_ge fun x hx => ?_)
  have w := wSubsetX W.2
  have w' := wSubsetX W'.2
  obtain ⟨δ, -, y, ⟨-, hy⟩, rfl⟩ := e {q | x ∈ a q.out '' W'.1} (wInclusion c.act (fun _ u => u.1) ⟨w' hx, fun _ u => u⟩)
  have one : ∀ V : {W // ClosedImpl X 𝓕 W}, a ((1 : G) : G ⧸ Λ).out '' V.1 = V.1 := fun V =>
    (c.matrixAckMembership V.2 1).trans ((image_congr fun x u => (c.act x (wSubsetX V.2 u)).1).trans (image_id' _))
  have k : {q : G ⧸ Λ | a δ y ∈ a q.out '' W.1} = {q | a δ y ∈ a q.out '' W'.1} :=
    eq_of_subset_of_ncard_le (fun q u => image_mono l.le u) (ncard_le_ncard_of_injOn (δ • ·) (fun q hq => by
      have := c.matrixAckMembership W.2 (δ * q.out)
      rw [← smul_eq_mul, MulAction.Quotient.coe_smul_out, smul_eq_mul, c.mul _ _ w] at this
      exact this.superset ⟨y, hy q hq, rfl⟩) (MulAction.injective δ).injOn)
  exact (one W).subset (k.superset ((one W').superset hx))
theorem UniformlyEncardCondition.strict (h : ClosedMinimalCondition X 𝓕) {Y Z : Set A} (hY : ClosedImpl X 𝓕 Y) (hZImpl : Subvariety X 𝓕 Z) (l : Y ⊆ Z)
    (u : Z ⊆ SiegelModularVarieties.F.inrBound a ⊤ Y) : Z ⊆ Y := by
  obtain ⟨_, ⟨γ, -, rfl⟩, u⟩ := wSubsetY c.empty c.union hZImpl (c.arrGt Y hY).1
    (fun _ ⟨γ, _, e⟩ => e ▸ c.mv Y hY γ) (inrBoundIdentity_6 (a := a) (Γ := ⊤) Y ▸ u)
  have y := wSubsetX hY
  have z := wSubsetX hZImpl.1
  obtain ⟨_, ⟨δ, rfl⟩, m⟩ := h (range fun δ => a δ '' Z) (range_nonempty _) (forall_mem_range.2 (c.mv Z hZImpl.1))
  have b : a (δ * γ⁻¹) '' Z ⊆ a δ '' Y := by
    rw [c.mul _ _ z]
    exact image_mono ((image_mono u).trans (wIdentity_9 c.act trivial y).subset)
  exact (wIdentity_9 c.act (γ := δ) trivial z).superset.trans
    ((image_mono ((m ⟨_, rfl⟩ (b.trans (image_mono l))).trans b)).trans (wIdentity_9 c.act trivial y).subset)
theorem UniformlyEncardCondition.intermediateFieldGt (h : Subvariety X 𝓕 W) : Subvariety X 𝓕' (SiegelModularVarieties.F.inrBound a ⊤ W) :=
  have s := wInclusion c.act (wSubsetX h.1)
  ⟨c.inrBound h.1, h.2.1.mono s, fun Y Z y z u => (h.2.2 Y Z ((c.cl Y).1 y).1 ((c.cl Z).1 z).1 (s.trans u)).imp
    (fun l => (inrBoundInclusion l).trans ((c.cl Y).1 y).2.subset) fun l => (inrBoundInclusion l).trans ((c.cl Z).1 z).2.subset⟩
theorem UniformlyEncardCondition.noeth (h : ClosedMinimalCondition X 𝓕') (b : BddAbove (chains X 𝓕' X)) : EmptyClosedUnionDimData X 𝓕 :=
  ⟨c.empty, c.union, c.finClosed h, BddAbove.mono (s := chains X 𝓕 X) (t := chains X 𝓕' X) (fun _ ⟨f, f1, f2⟩ => Exists.intro (fun i => SiegelModularVarieties.F.inrBound a ⊤ (f i)) ⟨
    fun i j l => lt_of_le_not_ge (inrBoundInclusion (f1 l).le) fun u => (f1 l).not_ge (c.strict (c.finClosed h) (f2 i).1.1 (f2 j).1
      (f1 l).le ((wInclusion c.act (f2 j).2).trans u)), fun i => ⟨c.intermediateFieldGt (f2 i).1, inrBoundSubsetX c.act (f2 i).2⟩⟩) b⟩
theorem UniformlyEncardCondition.gen (n1 : submoduleMatrix) (n : EmptyClosedUnionDimData X 𝓕) (h : GeneralPositionImpl X 𝓕') : GeneralPositionImpl X 𝓕 := fun V v 𝒵 z1Impl z2Impl u => by
  have i := fun Z hZImpl => (n1 A X 𝓕 n).1 V Z v.1 (z2Impl Z hZImpl)
  obtain ⟨_, ⟨Z, hZImpl, rfl⟩, b⟩ := h _ (c.intermediateFieldGt v) _ (z1Impl.image fun Z => SiegelModularVarieties.F.inrBound a ⊤ (V ∩ Z))
    (forall_mem_image.2 fun Z hZImpl => c.inrBound (i Z hZImpl))
    fun _ ⟨γ, t, x, hx, e⟩ => let ⟨Z, hZImpl, m⟩ := u hx; ⟨_, ⟨Z, hZImpl, rfl⟩, γ, t, x, ⟨hx, m⟩, e⟩
  exact ⟨Z, hZImpl, (c.strict n.wf (i Z hZImpl) v inter_subset_left
    ((wInclusion c.act (wSubsetX v.1)).trans b)).trans inter_subset_right⟩
theorem UniformlyEncardCondition.opt (n1 : submoduleMatrix) (n : EmptyClosedUnionDimData X 𝓕) {subMembershipSubalgebra setInProof_3 : Set A → Prop} (s1 : ∀ S, subMembershipSubalgebra S → ∀ γ ∈ (⊤ : Subgroup G), subMembershipSubalgebra (a γ '' S))
    (s2 : ∀ S', setInProof_3 S' ↔ ∃ S, subMembershipSubalgebra S ∧ S' = SiegelModularVarieties.F.inrBound a ⊤ S) (s3Impl : ClosedConditionIsLeastCondition X 𝓕 subMembershipSubalgebra) (h : ClosedConditionCondition_2 X 𝓕' setInProof_3) :
    ClosedConditionCondition_2 X 𝓕 subMembershipSubalgebra := fun V₀ v₀ => by
  by_contra supportLeLog
  obtain ⟨V, ⟨v, hV⟩, m⟩ := n.wf {V | Subvariety X 𝓕 V ∧ ¬ {W | Optimal X 𝓕 subMembershipSubalgebra V W}.Finite} ⟨V₀, v₀, supportLeLog⟩ fun _ u => u.1.1
  obtain ⟨i, cp, un, -⟩ := n1 A X 𝓕 n
  have ssImpl := fun {W} (w : Subvariety X 𝓕 W) => wInclusion c.act (wSubsetX w.1)
  have differentiableOnGtEval := fun {W} (w : Subvariety X 𝓕 W) => dimHSEq c.cl n1 n c.act c.arrGt s1 s2 s3Impl w
  have f1 := (h _ (c.intermediateFieldGt v)).biUnion fun W' u => (cp W' ((c.cl W').1 u.1.1).1).1
  have f2 := ((c.arrGt V v.1).1.inter_of_left {Y | ¬ V ⊆ Y}).biUnion
    (t := fun Y => ⋃ V₁ ∈ {Z | Maximal (fun Z => Subvariety X 𝓕 Z ∧ Z ⊆ V ∩ Y) Z}, {W | Optimal X 𝓕 subMembershipSubalgebra V₁ W})
    fun Y ⟨⟨γ, _, e⟩, u⟩ => (cp _ (i V Y v.1 (e ▸ c.mv V v.1 γ))).1.biUnion fun V₁ b => by_contra fun z =>
      u ((m ⟨b.1.1, z⟩ (b.1.2.trans inter_subset_left)).trans (b.1.2.trans inter_subset_right))
  refine hV ((f1.union f2).subset fun W ⟨w1Impl, w2Impl, submoduleExpSym⟩ => ?_)
  by_cases hW : ∃ γ, W ⊆ a γ '' V ∧ ¬ V ⊆ a γ '' V
  · obtain ⟨γ, b1Impl, b2Impl⟩ := hW
    obtain ⟨k1Impl, k2Impl⟩ := cp _ (i V _ v.1 (c.mv V v.1 γ))
    obtain ⟨V₁, k3, k4⟩ := (un _ k1Impl fun _ u => u.1.1.1).2 W w1Impl ((subset_inter w2Impl b1Impl).trans k2Impl.subset)
    exact .inr (mem_biUnion ⟨⟨γ, trivial, rfl⟩, b2Impl⟩ (mem_biUnion k3 ⟨w1Impl, k4, fun W' x y z =>
      submoduleExpSym W' x y (z.trans (k3.1.2.trans inter_subset_left))⟩))
  refine .inl (mem_biUnion (x := SiegelModularVarieties.F.inrBound a ⊤ W) ⟨c.intermediateFieldGt w1Impl, inrBoundInclusion w2Impl, fun W' x y z => ?_⟩
    ⟨⟨w1Impl, ssImpl w1Impl⟩, fun Z u l => c.strict n.wf w1Impl.1 u.1 l u.2⟩)
  obtain ⟨Y, y1Impl, y2, rfl⟩ := closedConditionIdentity_2 c.cl n1 n c.act c.arrGt x v.1 z
  obtain ⟨γ, t, b⟩ := zInclusion n1 n c.arrGt w1Impl y1Impl.1 ((ssImpl w1Impl).trans y.1)
  have hRLeY := closedCondition_2 c.act c.arrGt t y1Impl
  have e := subsetAntisymmMulMemEq c.act t (wSubsetX y1Impl.1)
  have b1Impl : a γ '' V ⊆ V := c.strict n.wf v.1 (closedCondition_2 c.act c.arrGt t v)
    (by_contra fun z => hW ⟨γ, b.trans (image_mono y2), z⟩) fun _ ⟨x, u, e⟩ => ⟨γ, t, x, u, e.symm⟩
  rw [← e, differentiableOnGtEval w1Impl, differentiableOnGtEval hRLeY]
  exact submoduleExpSym _ hRLeY ⟨b, fun l => y.2 (e.superset.trans (inrBoundInclusion l))⟩ ((image_mono y2).trans b1Impl)

omit c
theorem natDegreeEqZeroLocus {subMembershipSubalgebra : Set A → Prop} (h : GeneralPositionImpl X 𝓕) (addBound_2 : {S | subMembershipSubalgebra S}.Countable) (s1 : ∀ S, subMembershipSubalgebra S → Subvariety X 𝓕 S)
    (s2 : ∀ p ∈ X, ∃ S, IsLeast {S | subMembershipSubalgebra S ∧ p ∈ S} S) : ClosedConditionIsLeastCondition X 𝓕 subMembershipSubalgebra := ⟨s1, fun W w => by
  obtain ⟨p, hp, n⟩ := not_subset.1 fun u => (h W w {S | subMembershipSubalgebra S ∧ ¬ W ⊆ S} (addBound_2.mono fun _ v => v.1)
    (fun S v => (s1 S v.1).1) u).elim fun _ v => v.1.2 v.2
  obtain ⟨S, b1Impl, b2Impl⟩ := s2 p (wSubsetX w.1 hp)
  exact ⟨S, ⟨b1Impl.1, by_contra fun z => n ⟨S, ⟨b1Impl.1, z⟩, b1Impl.2⟩⟩, fun T t => b2Impl ⟨t.1, t.2 hp⟩⟩⟩
theorem transitionMapImpl (n1 : submoduleMatrix) (n : EmptyClosedUnionDimData X 𝓕) (h : GeneralPositionImpl X 𝓕) {D S : Set A} (s1 : ClosedImpl X 𝓕 S) (s2 : D ⊆ S)
    (s3Impl : ∀ x ∈ S, ∃ y ∈ D, ∀ Z, ClosedImpl X 𝓕 Z → (x ∈ Z ↔ y ∈ Z)) (e : ClosedImpl D 𝓕' ∅)
    (un : ∀ Y Z, ClosedImpl D 𝓕' Y → ClosedImpl D 𝓕' Z → ClosedImpl D 𝓕' (Y ∪ Z)) (cl : ∀ W, ClosedImpl D 𝓕' W → ClosedImpl D 𝓕 W) :
    ClosedMinimalCondition D 𝓕' ∧ GeneralPositionImpl D 𝓕' := by
  let k : Set A → Set A := fun W => {x ∈ X | ∀ f ∈ {f ∈ 𝓕 | ∀ y ∈ W, f y = 0}, f x = 0}
  have k1Impl : ∀ W, ClosedImpl X 𝓕 (k W) := fun W => ⟨_, fun _ u => u.1, rfl⟩
  have k2Impl : ∀ W, ClosedImpl D 𝓕' W → W ⊆ k W := fun W w x u =>
    ⟨wSubsetX s1 (s2 (wSubsetX w u)), fun _ v => v.2 x u⟩
  have k3 : ∀ W, ClosedImpl D 𝓕' W → ∀ x ∈ D, x ∈ k W → x ∈ W := fun W w x u v => by_contra fun z =>
    let ⟨f, b1Impl, b2Impl, b3Impl⟩ := (closedIffMvPolynomial.1 (cl W w)).2 x u z
    b2Impl (v.2 f ⟨b1Impl, b3Impl⟩)
  refine ⟨wellFoundedLTIff.2 ?_, fun V v 𝒵 z1Impl z2Impl u => ?_⟩
  · have := wellFoundedLTIff.1 n.wf
    exact StrictMono.wellFoundedLT (f := fun W : {W // ClosedImpl D 𝓕' W} => (⟨_, k1Impl W.1⟩ : {W // ClosedImpl X 𝓕 W}))
      fun W W' l => lt_of_le_not_ge (fun x u => ⟨u.1, fun f v => u.2 f ⟨v.1, fun y t => v.2 y (l.le t)⟩⟩)
        fun b => l.not_ge fun x u => k3 _ W.2 x (wSubsetX W'.2 u) (b (k2Impl _ W'.2 u))
  obtain ⟨i, cp, -⟩ := n1 A X 𝓕 n
  obtain ⟨c1, c2⟩ := cp _ (i _ _ (k1Impl V) s1)
  have b : ∀ Y ∈ {Y | Maximal (fun Y => Subvariety X 𝓕 Y ∧ Y ⊆ k V ∩ S) Y}, ∃ Z ∈ 𝒵, Y ⊆ k Z := fun Y y =>
    exists_mem_image.1 (h Y y.1.1 _ (z1Impl.image k) (forall_mem_image.2 fun Z _ => k1Impl Z) fun x t => by
      obtain ⟨p, p1, p2⟩ := s3Impl x (y.1.2 t).2
      obtain ⟨Z, hZImpl, m⟩ := u (k3 V v.1 p p1 ((p2 _ (k1Impl V)).1 (y.1.2 t).1))
      exact ⟨_, ⟨Z, hZImpl, rfl⟩, (p2 _ (k1Impl Z)).2 (k2Impl Z (z2Impl Z hZImpl) m)⟩)
  choose! Z b1Impl b2Impl using b
  obtain ⟨_, ⟨Y, y, rfl⟩, t⟩ := wSubsetY e un v (c1.image Z)
    (forall_mem_image.2 fun Y y => z2Impl _ (b1Impl Y y)) fun x t => by
      have d := wSubsetX v.1 t
      obtain ⟨Y, y, m⟩ := c2.subset ⟨k2Impl V v.1 t, s2 d⟩
      exact ⟨_, ⟨Y, y, rfl⟩, k3 _ (z2Impl _ (b1Impl Y y)) x d (b2Impl Y y m)⟩
  exact ⟨_, b1Impl Y y, t⟩
theorem generalPosition_4 (p2 : BinaryPolynomialImpl) {κ : Type} [Fintype κ] {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} (m : ModelInProof X θ 𝒯) :
    GeneralPositionImpl X (isHomogeneousIdentity θ) := fun V v 𝒵 z1Impl z2Impl u => by
  by_contra n
  have b : ∀ Z ∈ 𝒵, ∃ P : MvPolynomial κ ℂ, (∃ k, P.IsHomogeneous k) ∧ (∃ x ∈ V, MvPolynomial.eval (θ x) P ≠ 0) ∧
      ∀ y ∈ Z, MvPolynomial.eval (θ y) P = 0 := fun Z hZImpl => by
    obtain ⟨x, x1, x2Impl⟩ := not_subset.1 fun l => n ⟨Z, hZImpl, l⟩
    obtain ⟨_, ⟨k, P, b1Impl, -, rfl⟩, b2Impl, b3Impl⟩ := (closedIffMvPolynomial.1 (z2Impl Z hZImpl)).2 x (wSubsetX v.1 x1) x2Impl
    exact ⟨P, ⟨k, b1Impl⟩, ⟨x, x1, b2Impl⟩, b3Impl⟩
  choose! P b1Impl b2Impl b3Impl using b
  obtain ⟨p, hp, l⟩ := (p2 A κ X θ 𝒯 m).1 V _ v (z1Impl.biUnion fun Z _ => countable_range fun d => (P Z).coeff d)
  obtain ⟨Z, hZImpl, t⟩ := u hp
  obtain ⟨k, hk⟩ := b1Impl Z hZImpl
  obtain ⟨x, x1, x2Impl⟩ := b2Impl Z hZImpl
  exact x2Impl ((l x1).2 _ ⟨k, P Z, hk, fun d => mem_biUnion hZImpl ⟨d, rfl⟩, rfl⟩ (b3Impl Z hZImpl p t))

end SubdomainZilberPink.DiffContDiffOnDifferentiableOnData

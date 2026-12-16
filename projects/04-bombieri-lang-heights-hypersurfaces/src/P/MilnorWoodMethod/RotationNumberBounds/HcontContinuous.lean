import P.MilnorWoodMethod.RotationNumberBounds.LevelBoundValuationIdentityOrderData

noncomputable section

open Set Filter Topology

namespace Arithmetic.MilnorWood.CoeffCondition
open _root_.Arithmetic.MilnorWood.Order

variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] {G : Type} [Group G] [MulAction G Z]

private theorem isQuotientCoveringMapInProof {π : Z → X} (h : MatrixSquareAlternatingBlockData G π univ) :
    IsQuotientCoveringMap π G := by
  have hcov : IsCoveringMap π := isCoveringMap_iff_isCoveringMapOn_univ.mpr h.covering
  have hsurj : Function.Surjective π := fun x => h.surj x (mem_univ x)
  refine (isQuotientCoveringMap_iff_isCoveringMap_and (f := π) (G := G)).mpr
    ⟨hcov, hsurj, ⟨h.cont⟩, ?_, fun {a b} => ⟨fun hab => ?_, ?_⟩⟩
  · refine isCancelSMul_iff_eq_one_of_smul_eq.mpr fun g z hz => ?_
    exact (h.trans z z (mem_univ _) rfl).unique hz (one_smul G z)
  · obtain ⟨g, hg, -⟩ := h.trans b a (mem_univ _) hab
    exact ⟨g, hg⟩
  · rintro ⟨g, rfl⟩
    exact h.inv g b

private theorem isQuotientCoveringMapInProof_2 {Y : Type} [TopologicalSpace Y] {π : Z → X}
    (hπ : IsQuotientCoveringMap π G) (K : Subgroup G) {f : Z → Y} (hf : IsQuotientMap f)
    (hColMembership : ∀ a b, f a = f b ↔ ∃ k ∈ K, k • b = a) : IsQuotientCoveringMap f K where
  __ := hf
  continuous_const_smul k := hπ.toContinuousConstSMul.continuous_const_smul (k : G)
  apply_eq_iff_mem_orbit {a b} := by
    rw [hColMembership]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, hk⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, k.2, rfl⟩
  disjoint e := by
    obtain ⟨U, hU, hd⟩ := hπ.disjoint e
    exact ⟨U, hU, fun k hk => Subtype.ext (hd k hk)⟩

omit [TopologicalSpace Z] in
private theorem quotientIdentity_5 (N : Subgroup G) [hN : N.Normal] (g : G) (a b : Z)
    (h : a ∈ MulAction.orbit N b) :
    (Quotient.mk'' (g • a) : Quotient (MulAction.orbitRel N Z)) = Quotient.mk'' (g • b) := by
  obtain ⟨n, rfl⟩ := h
  apply Quotient.sound
  refine ⟨⟨g * n * g⁻¹, hN.conj_mem n n.2 g⟩, ?_⟩
  show (g * n * g⁻¹ : G) • g • b = g • ((n : G) • b)
  rw [mul_smul, inv_smul_smul, mul_smul]

private def quotientMulAction (hcont : ∀ g : G, Continuous fun z : Z => g • z) (N : Subgroup G) [N.Normal]
    (g : G) : Quotient (MulAction.orbitRel N Z) ≃ₜ Quotient (MulAction.orbitRel N Z) where
  toFun := Quotient.lift (fun z => Quotient.mk'' (g • z)) (quotientIdentity_5 N g)
  invFun := Quotient.lift (fun z => Quotient.mk'' (g⁻¹ • z)) (quotientIdentity_5 N g⁻¹)
  left_inv x := Quotient.inductionOn x fun z => congrArg Quotient.mk'' (inv_smul_smul g z)
  right_inv x := Quotient.inductionOn x fun z => congrArg Quotient.mk'' (smul_inv_smul g z)
  continuous_toFun := (continuous_quotient_mk'.comp (hcont g)).quotient_lift _
  continuous_invFun := (continuous_quotient_mk'.comp (hcont g⁻¹)).quotient_lift _

private def equivPerm_43 (hcont : ∀ g : G, Continuous fun z : Z => g • z) (N : Subgroup G) [N.Normal] :
    G →* Equiv.Perm (Quotient (MulAction.orbitRel N Z)) where
  toFun g := (quotientMulAction hcont N g).toEquiv
  map_one' := Equiv.ext fun x => Quotient.inductionOn x fun z => congrArg Quotient.mk'' (one_smul G z)
  map_mul' g h := Equiv.ext fun x => Quotient.inductionOn x fun z => congrArg Quotient.mk'' (mul_smul g h z)

private theorem isCoveringMapEqRelIndex {Y : Type} [TopologicalSpace Y]
    (hcont : ∀ g : G, Continuous fun z : Z => g • z) {N K : Subgroup G} [N.Normal] [N.FiniteIndex]
    (extInProof_15 : N ≤ K) {f : Z → Y} (hf : IsQuotientCoveringMap f K)
    (hopen : IsOpenMap (Quotient.mk'' : Z → Quotient (MulAction.orbitRel N Z)))
    (q : Quotient (MulAction.orbitRel N Z) → Y) (hq : ∀ z, q (Quotient.mk'' z) = f z) :
    IsCoveringMap q ∧ ∀ y, (q ⁻¹' {y}).encard = N.relIndex K := by
  let Q := K ⧸ N.subgroupOf K
  let φ : Q →* Equiv.Perm (Quotient (MulAction.orbitRel N Z)) :=
    QuotientGroup.lift (N.subgroupOf K) ((equivPerm_43 hcont N).comp K.subtype) fun k hk => by
      refine Equiv.ext fun x => Quotient.inductionOn x fun z => ?_
      exact Quotient.sound ⟨⟨k, hk⟩, rfl⟩
  let _ : MulAction Q (Quotient (MulAction.orbitRel N Z)) := MulAction.compHom _ φ
  have hsmulImpl : ∀ (k : K) (z : Z), ((k : Q) • (Quotient.mk'' z : Quotient (MulAction.orbitRel N Z))) =
      Quotient.mk'' ((k : G) • z) := fun _ _ => rfl
  have hQuotientIdentity_2 : IsQuotientMap (Quotient.mk'' : Z → Quotient (MulAction.orbitRel N Z)) :=
    isQuotientMap_quotient_mk'
  have hqf : q ∘ Quotient.mk'' = f := funext hq
  have hqc : Continuous q := by
    rw [hQuotientIdentity_2.continuous_iff, hqf]
    exact hf.toIsQuotientMap.continuous
  have hQ : IsQuotientCoveringMap q Q := by
    have hqqImpl : IsQuotientMap q := IsQuotientMap.of_comp hQuotientIdentity_2.continuous hqc (hqf ▸ hf.toIsQuotientMap)
    refine ⟨hqqImpl, ⟨fun c => ?_⟩, ?_, ?_⟩
    · induction c using QuotientGroup.induction_on with
      | H k =>
        rw [hQuotientIdentity_2.continuous_iff]
        exact (hQuotientIdentity_2.continuous.comp (hcont k)).congr fun z => (hsmulImpl k z).symm
    · intro e₁ e₂
      refine Quotient.inductionOn₂ e₁ e₂ fun a b => ?_
      show q (Quotient.mk'' a) = q (Quotient.mk'' b) ↔ Quotient.mk'' a ∈ MulAction.orbit Q (Quotient.mk'' b)
      rw [hq, hq, hf.apply_eq_iff_mem_orbit]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨(k : Q), hsmulImpl k b⟩
      · rintro ⟨c, hc⟩
        induction c using QuotientGroup.induction_on with
        | H k =>
          have hc' : Quotient.mk'' ((k : G) • b) = (Quotient.mk'' a : Quotient (MulAction.orbitRel N Z)) := hc
          obtain ⟨n, hn⟩ := Quotient.eq''.mp hc'
          refine ⟨⟨(n : G)⁻¹ * k, K.mul_mem (K.inv_mem (extInProof_15 n.2)) k.2⟩, ?_⟩
          show ((n : G)⁻¹ * k) • b = a
          have hn' : (n : G) • a = (k : G) • b := hn
          rw [mul_smul, ← hn', inv_smul_smul]
    · intro e
      refine Quotient.inductionOn e fun e => ?_
      obtain ⟨U, hU, hd⟩ := hf.disjoint e
      refine ⟨Quotient.mk'' '' interior U,
        (hopen _ isOpen_interior).mem_nhds ⟨e, mem_interior_iff_mem_nhds.mpr hU, rfl⟩, fun c hc => ?_⟩
      induction c using QuotientGroup.induction_on with
      | H k =>
        obtain ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, ⟨u', hu', hHu_9⟩⟩ := hc
        have hQuotientIdentity : (Quotient.mk'' u' : Quotient (MulAction.orbitRel N Z)) = Quotient.mk'' ((k : G) • u) :=
          hHu_9
        obtain ⟨n, hn⟩ := Quotient.eq''.mp hQuotientIdentity
        have hn' : (n : G) • (k : G) • u = u' := hn
        have h1 : (n : G) * k = 1 := congrArg Subtype.val
          (hd ⟨n * k, K.mul_mem (extInProof_15 n.2) k.2⟩ ⟨u', ⟨u, interior_subset hu, by
            show ((n : G) * k) • u = u'
            rw [mul_smul, hn']⟩, interior_subset hu'⟩)
        rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, eq_inv_of_mul_eq_one_right h1]
        exact N.inv_mem n.2
  refine ⟨hQ.isCoveringMap, fun y => ?_⟩
  obtain ⟨e, he⟩ := hf.toIsQuotientMap.surjective y
  let e' : q ⁻¹' {y} := ⟨Quotient.mk'' e, by rw [mem_preimage, hq, he, mem_singleton_iff]⟩
  have : Finite Q := inferInstance
  rw [Set.encard, ENat.card_congr (hQ.fiberEquivGroup e'), ENat.card_eq_coe_natCard,
    Subgroup.relIndex, Subgroup.index]

theorem hcontContinuous_4 : IntermediateFieldFiniteDimensional_4 := by
  intro X _ A j
  have hcont : ∀ g : A.G, Continuous fun z : A.Z => g • z := A.principal.cont
  have hπ := isQuotientCoveringMapInProof A.principal
  have hnorm : ∀ i, (A.N i).Normal := fun i => (A.residual.1 i).1
  have hfin : ∀ i, (A.N i).FiniteIndex := fun i => (A.residual.1 i).2
  have hmkImpl : ∀ i, IsQuotientCoveringMap (Quotient.mk'' : A.Z → A.GenElimCondition i) (A.N i) := fun i =>
    isQuotientCoveringMapInProof_2 hπ (A.N i) isQuotientMap_quotient_mk' fun a b => by
      rw [Quotient.eq'']
      exact ⟨fun ⟨k, hk⟩ => ⟨k, k.2, hk⟩, fun ⟨k, hk, e⟩ => ⟨⟨k, hk⟩, e⟩⟩
  have htop : IsQuotientCoveringMap A.π (⊤ : Subgroup A.G) :=
    isQuotientCoveringMapInProof_2 hπ ⊤ hπ.toIsQuotientMap fun a b => by
      rw [hπ.apply_eq_iff_mem_orbit]
      exact ⟨fun ⟨g, hg⟩ => ⟨g, Subgroup.mem_top g, hg⟩, fun ⟨g, _, hg⟩ => ⟨g, hg⟩⟩
  have := hnorm j
  have := hfin j
  have hproj := isCoveringMapEqRelIndex hcont (N := A.N j) le_top htop
    (hmkImpl j).isOpenQuotientMap.isOpenMap (A.proj j) fun _ => rfl
  rw [Subgroup.relIndex_top_right] at hproj
  have := (hmkImpl j).isCancelSMul
  refine ⟨Nat.pos_of_ne_zero (hfin j).index_ne_zero,
    fun n U => ⟨hproj.1.isCoveringMapOn.mono (subset_univ _), fun x _ => hproj.2 x⟩, hproj.1,
    ⟨(hmkImpl j).isCoveringMap.isCoveringMapOn, fun g => hcont g, fun g z => (hmkImpl j).map_smul g,
      fun x _ => Quotient.mk''_surjective x, fun z z' _ hHdet_6 => ?_⟩,
    fun g => ⟨quotientMulAction hcont (A.N j) g, fun _ => rfl⟩, fun i h => ?_⟩
  · obtain ⟨g, hg⟩ := (hmkImpl j).apply_eq_iff_mem_orbit.mp hHdet_6
    exact ⟨g, hg, fun g' hg' => IsCancelSMul.right_cancel g' g z (hg'.trans hg.symm)⟩
  · have hs := isCoveringMapEqRelIndex hcont (A.anti h) (hmkImpl i)
      (hmkImpl j).isOpenQuotientMap.isOpenMap (A.polynomialIdentity_2 h) fun _ => rfl
    exact ⟨funext fun x => Quotient.inductionOn x fun _ => rfl, hs.1,
      fun n V => ⟨hs.1.isCoveringMapOn.mono (subset_univ _), fun x _ => hs.2 x⟩⟩

end Arithmetic.MilnorWood.CoeffCondition

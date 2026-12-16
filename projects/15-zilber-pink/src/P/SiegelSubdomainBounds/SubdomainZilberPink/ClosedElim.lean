import P.SiegelSubdomainBounds.SubdomainZilberPink.HImageDisjointAckConditionCondition

set_option autoImplicit false
namespace SubdomainZilberPink.MvPolynomialExpCondition
open SubdomainZilberPink.ColIdentityBallData Set

theorem closedElim (n1 : SiegelModularVarieties.F.submoduleMatrix) : MvPolynomialExpCondition := by
  intro A X S D 𝓕 subMembershipSubalgebra hN hS0 hS hD h
  obtain ⟨i1Impl, -, -, i4Impl, -⟩ := n1 A X 𝓕 hN
  have cS : Closed X 𝓕 S := (hS0.1 S hS).1
  have hElimIdentity_18 : D ⊆ X := fun x hx => cS.elim fun T u => (u.2.subset (hD hx)).1
  have totalDegreeIffEval : ∀ Z, Closed X 𝓕 Z → Closed D 𝓕 (Z ∩ D) := fun Z ⟨T, t, e⟩ =>
    ⟨T, t, Set.ext fun x => ⟨fun u => ⟨u.2, (e.subset u.1).2⟩, fun u => ⟨e.superset ⟨hElimIdentity_18 u.1, u.2⟩, u.1⟩⟩⟩
  have up : ∀ Y, Closed D 𝓕 Y → ∃ Z, Closed X 𝓕 Z ∧ Z ⊆ S ∧ Z ∩ D = Y := fun Y ⟨T, t, e⟩ =>
    ⟨{p ∈ X | ∀ f ∈ T, f p = 0} ∩ S, i1Impl _ _ ⟨T, t, rfl⟩ cS, inter_subset_right, Set.ext fun x =>
      ⟨fun u => e.superset ⟨u.2, u.1.1.2⟩, fun u => ⟨⟨⟨hElimIdentity_18 (e.subset u).1, (e.subset u).2⟩, hD (e.subset u).1⟩, (e.subset u).1⟩⟩⟩
  have le : ∀ {Z Z'}, Closed X 𝓕 Z → Closed X 𝓕 Z' → Z ⊆ S → (Z ∩ D ⊆ Z' ∩ D ↔ Z ⊆ Z') := fun a b c =>
    ⟨fun u => h _ _ a b c (u.trans inter_subset_left), fun u => inter_subset_inter_left _ u⟩
  have lt : ∀ {Z Z'}, Closed X 𝓕 Z → Closed X 𝓕 Z' → Z ⊆ S → Z' ⊆ S → (Z ∩ D ⊂ Z' ∩ D ↔ Z ⊂ Z') := fun a b c d =>
    and_congr (le a b c) (not_congr (le b a d))
  have s1 : ∀ W, Subvariety X 𝓕 W → W ⊆ S → Subvariety D 𝓕 (W ∩ D) := fun W w c =>
    ⟨totalDegreeIffEval W w.1, by_contra fun u => w.2.1.elim fun x hx => h W ∅ w.1 hN.empty c (not_nonempty_iff_eq_empty.1 u).subset hx,
      fun Y Z y z u => by
        obtain ⟨Y, y1Impl, -, rfl⟩ := up Y y
        obtain ⟨Z, z1Impl, -, rfl⟩ := up Z z
        exact (w.2.2 Y Z y1Impl z1Impl (h W _ w.1 (hN.union _ _ y1Impl z1Impl) c
          (u.trans (union_subset_union inter_subset_left inter_subset_left)))).imp
            (inter_subset_inter_left _) (inter_subset_inter_left _)⟩
  have s2 : ∀ Y, Subvariety D 𝓕 Y → ∃ W, Subvariety X 𝓕 W ∧ W ⊆ S ∧ W ∩ D = Y := fun Y y => by
    obtain ⟨W, w, c, rfl⟩ := up Y y.1
    exact ⟨W, ⟨w, y.2.1.mono inter_subset_left, fun Y Z a b u => (y.2.2 _ _ (totalDegreeIffEval Y a) (totalDegreeIffEval Z b) fun x hx =>
      (u hx.1).imp (fun v => ⟨v, hx.2⟩) fun v => ⟨v, hx.2⟩).imp (le w a c).1 (le w b c).1⟩, c, rfl⟩
  have ch : ∀ Z, Closed X 𝓕 Z → Z ⊆ S → chains D 𝓕 (Z ∩ D) = chains X 𝓕 Z := fun Z z c => Set.ext fun n =>
    ⟨fun ⟨k, k1Impl, k2Impl⟩ => by
      choose W w1Impl w2Impl submoduleExpSym using fun i => s2 _ (k2Impl i).1
      exact ⟨W, fun i i' u => (lt (w1Impl i).1 (w1Impl i').1 (w2Impl i) (w2Impl i')).1 (by rw [submoduleExpSym, submoduleExpSym]; exact k1Impl u),
        fun i => ⟨w1Impl i, (le (w1Impl i).1 z (w2Impl i)).1 (by rw [submoduleExpSym]; exact (k2Impl i).2)⟩⟩,
    fun ⟨k, k1Impl, k2Impl⟩ => ⟨fun i => k i ∩ D, fun i i' u => (lt (k2Impl i).1.1 (k2Impl i').1.1 ((k2Impl i).2.trans c)
      ((k2Impl i').2.trans c)).2 (k1Impl u), fun i => ⟨s1 _ (k2Impl i).1 ((k2Impl i).2.trans c), inter_subset_inter_left _ (k2Impl i).2⟩⟩⟩
  have zilberPinkConjectureEqToL : ∀ Z, Closed X 𝓕 Z → Z ⊆ S → dim D 𝓕 (Z ∩ D) = dim X 𝓕 Z := fun Z z c => congrArg sSup (ch Z z c)
  have differentiableOnGtEval : ∀ W, Subvariety X 𝓕 W → W ⊆ S →
      defect D 𝓕 (fun Y => ∃ T, subMembershipSubalgebra T ∧ T ⊆ S ∧ Y = T ∩ D) (W ∩ D) = defect X 𝓕 subMembershipSubalgebra W := fun W w c => by
    obtain ⟨T, ⟨t1, t2⟩, t3Impl⟩ := hS0.2 W w
    have mvPowerSeries_4 : T ⊆ S := t3Impl ⟨hS, c⟩
    have a : IsLeast {n | ∃ Y, (∃ T, subMembershipSubalgebra T ∧ T ⊆ S ∧ Y = T ∩ D) ∧ W ∩ D ⊆ Y ∧ dim D 𝓕 Y = n} (dim X 𝓕 T) :=
      ⟨⟨_, ⟨T, t1, mvPowerSeries_4, rfl⟩, inter_subset_inter_left _ t2, zilberPinkConjectureEqToL T (hS0.1 T t1).1 mvPowerSeries_4⟩, by
        rintro _ ⟨_, ⟨T', u1, primrecGtUnpair, rfl⟩, wittVector, rfl⟩
        rw [zilberPinkConjectureEqToL T' (hS0.1 T' u1).1 primrecGtUnpair]
        exact i4Impl _ _ (t3Impl ⟨u1, (le w.1 (hS0.1 T' u1).1 c).1 wittVector⟩)⟩
    have b : IsLeast {n | ∃ T, subMembershipSubalgebra T ∧ W ⊆ T ∧ dim X 𝓕 T = n} (dim X 𝓕 T) :=
      ⟨⟨T, t1, t2, rfl⟩, by rintro _ ⟨T', u1, primrecGtUnpair, rfl⟩; exact i4Impl _ _ (t3Impl ⟨u1, primrecGtUnpair⟩)⟩
    unfold defect
    rw [a.csInf_eq, b.csInf_eq, zilberPinkConjectureEqToL W w.1 c]
  have continuousGtFderiv : chains D 𝓕 D = chains X 𝓕 S := (congrArg _ (inter_eq_right.2 hD).symm).trans (ch S cS subset_rfl)
  refine ⟨⟨empty_inter D ▸ totalDegreeIffEval ∅ hN.empty, fun Y Z y z => ?_, fun 𝒞 ⟨Y, hY⟩ c => ?_, ?_⟩, s1, continuousGtFderiv, ⟨?_, fun Y y => ?_⟩,
    fun o V v => ?_⟩
  · obtain ⟨Y, y1Impl, -, rfl⟩ := up Y y
    obtain ⟨Z, z1Impl, -, rfl⟩ := up Z z
    rw [← union_inter_distrib_right]
    exact totalDegreeIffEval _ (hN.union _ _ y1Impl z1Impl)
  · obtain ⟨Z, ⟨z1Impl, z2Impl, powMemAddSubmonoid⟩, m⟩ := hN.wf {Z | Closed X 𝓕 Z ∧ Z ⊆ S ∧ Z ∩ D ∈ 𝒞}
      ((up Y (c Y hY)).elim fun Z u => ⟨Z, u.1, u.2.1, by rw [u.2.2]; exact hY⟩) fun _ u => u.1
    refine ⟨Z ∩ D, powMemAddSubmonoid, fun Y' y u => ?_⟩
    obtain ⟨Z', a, b, rfl⟩ := up Y' (c Y' y)
    exact inter_subset_inter_left _ (m ⟨a, b, y⟩ ((le a z1Impl b).1 u))
  · show BddAbove (chains D 𝓕 D)
    rw [continuousGtFderiv]
    refine BddAbove.mono (t := chains X 𝓕 X) ?_ hN.bdd
    rintro n ⟨k, k1Impl, k2Impl⟩
    exact ⟨k, k1Impl, fun i => ⟨(k2Impl i).1, (k2Impl i).2.trans fun x hx => cS.elim fun T u => (u.2.subset hx).1⟩⟩
  · rintro _ ⟨T, t1, t2, rfl⟩
    exact s1 T (hS0.1 T t1) t2
  · obtain ⟨W, w, c, rfl⟩ := s2 Y y
    obtain ⟨T, ⟨t1, t2⟩, t3Impl⟩ := hS0.2 W w
    refine ⟨T ∩ D, ⟨⟨T, t1, t3Impl ⟨hS, c⟩, rfl⟩, inter_subset_inter_left _ t2⟩, ?_⟩
    rintro _ ⟨⟨T', u1, primrecGtUnpair, rfl⟩, wittVector⟩
    exact inter_subset_inter_left _ (t3Impl ⟨u1, (le w.1 (hS0.1 T' u1).1 c).1 wittVector⟩)
  · obtain ⟨V, v1, v2, rfl⟩ := s2 V v
    refine ((o V v1).image (· ∩ D)).subset fun Y y => ?_
    obtain ⟨W, w, c, rfl⟩ := s2 Y y.1
    refine ⟨W, ⟨w, (le w.1 v1.1 c).1 y.2.1, fun W' w' u u' => ?_⟩, rfl⟩
    rw [← differentiableOnGtEval W w c, ← differentiableOnGtEval W' w' (u'.trans v2)]
    exact y.2.2 _ (s1 W' w' (u'.trans v2)) ((lt w.1 w'.1 c (u'.trans v2)).2 u) (inter_subset_inter_left _ u')

end SubdomainZilberPink.MvPolynomialExpCondition

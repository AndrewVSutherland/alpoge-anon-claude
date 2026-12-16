module

public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ClosedAppSubAppDataTriv
public import P.Framework.SubmoduleSystems.FiniteMassSystems.FinrankLeMinpoly
import P.Framework.PrimePowerFiltrations.GoodRuleTowers.UnivLeAdd
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SubIsCompl
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubInfBotEq
import P.Framework.PointHyperplaneModels.ModelAxioms.HzBox
import P.Framework.SubmoduleSystems.CAT0Geometry.ValueEqZero

@[expose] public section

open Filter Topology

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry.CastLEProdNonnegTheory

open RadialMetricAction FiniteMassSubmoduleSystem SubmoduleSystem SubmoduleSystem.Sub

variable {K : Type} [Field K] {M N : FiniteMassSubmoduleSystem.{0} K} {ι : Type} [Fintype ι] {a b : M.F}

def ReadCondition_2 (a b : M.F) (e : M.toSubmoduleSystem.subalgebraEnd) : Prop :=
  e * e = e ∧ ∀ U, L2Filtration.PairingsCancelAt a b U → U.subInProof_3 e ≤ U

def SubalgebraEndTopIntIdemData (a b : M.F) (S : M.Sub ι) : Prop := ∀ e, ReadCondition_2 a b e → S.subInProof_3 e ≤ S

theorem subInProof_142 : SubalgebraEndTopIntIdemData a b (⊥ : M.Sub ι) := fun e _ => by rw [subEqBot_5]

theorem SubalgebraEndTopIntIdemData.submoduleEqTop {S T : M.Sub ι} (hS : SubalgebraEndTopIntIdemData a b S) (hT : SubalgebraEndTopIntIdemData a b T) : SubalgebraEndTopIntIdemData a b (S ⊔ T) :=
  fun e he => by rw [lSupEq]; exact sup_le_sup (hS e he) (hT e he)

theorem scalarColumnImage_2 (v : ι → K) {U : M.Sub Unit} (hU : L2Filtration.PairingsCancelAt a b U) : SubalgebraEndTopIntIdemData a b (U.columnImage v) :=
  fun e he => by rw [SubmoduleSystem.Sub.columnImage, Sub.subtypeSubmoduleEq]; exact monoIdentity _ (he.2 U hU)

theorem topEqStep_3 (h : L2Filtration.IsOpposite a b) (t : ℝ) :
    ∃ e, ReadCondition_2 a b e ∧ subInProof_3 e ⊤ = a.step t := by
  obtain ⟨e, he, hA, hB⟩ := mulEqSub (h.isComplMemIoi t)
  refine ⟨e, ⟨he, fun U hU => ?_⟩, hA⟩
  set B' := ⨆ s ∈ Set.Ioi (-t), b.step s
  have hInlIdentityEqMemRange : ∀ w : Unit → M.W, (fun i => e.1 (w i)) ∈ (a.step t).1 :=
    fun w => hA ▸ ⟨w, trivial, rfl⟩
  have hSubIdentity_12 : ∀ w : Unit → M.W, (fun i => (1 - e).1 (w i)) ∈ B'.1 := fun w => hB ▸ ⟨w, trivial, rfl⟩
  have kill : ∀ w : Unit → M.W, w ∈ B'.1 → (fun i => e.1 (w i)) = 0 := fun w hw =>
      funext fun i => by
    simpa [show (1 - e).1 = 1 - e.1 from rfl] using (subIff_15
      (IsIdempotentElem.one_sub (show IsIdempotentElem e from he))).1 (hB ▸ hw) i
  have bound : ∀ r < t, a.rankMeasure {r} = 0 → rank (U ⊔ U.subInProof_3 e) ≤ rank U +
      (rank (a.step r) - rank (a.step t)) := by
    intro r hr hr0
    have hrtImpl : a.step t ≤ a.step r := a.anti hr.le
    have hStepEqLeISup : b.step (-r) ≤ B' := le_iSup₂_of_le (-r) (neg_lt_neg hr) le_rfl
    have sub : U.subInProof_3 e ≤ U ⊔ (a.step r ⊓ B') := by
      rintro _ ⟨u, hu, rfl⟩
      rw [(h.sEqStep_2 U).1 hU r hr0] at hu
      obtain ⟨u1, hu1, primrecGtUnpair, hu2, rfl⟩ := Submodule.mem_sup.1 hu
      have k2Impl := congrFun (kill primrecGtUnpair (hStepEqLeISup hu2.2))
      have e1 : (fun i => e.1 ((u1 + primrecGtUnpair) i)) = u1 - (u1 - fun i => e.1 (u1 i)) := funext fun i => by
        have := k2Impl i; simp only [Pi.add_apply, map_add, Pi.sub_apply, Pi.zero_apply] at this ⊢
        rw [this]; abel
      show (fun i => e.1 ((u1 + primrecGtUnpair) i)) ∈ (U ⊔ a.step r ⊓ B').1
      rw [e1]
      exact Submodule.sub_mem_sup hu1.1
        ⟨Submodule.sub_mem _ hu1.2 (hrtImpl (hInlIdentityEqMemRange u1)), by convert hSubIdentity_12 u1 using 1⟩
    have hs : a.step t ⊔ a.step r ⊓ B' = a.step r := by
      rw [inf_comm, ← sup_inf_assoc_of_le _ hrtImpl, (h.isComplMemIoi t).sup_eq_top, top_inf_eq]
    have m := rank_sup_add_rank_inf (a.step t) (a.step r ⊓ B')
    rw [← inf_assoc, inf_eq_left.2 hrtImpl, (h.isComplMemIoi t).inf_eq_bot, FiniteMassSubmoduleSystem.rank_bot, hs] at m
    linarith [addBound_38 U (a.step r ⊓ B'), strictMono_rank.monotone (sup_le le_sup_left sub)]
  have algebraMapIdentity_17 : ∃ᶠ r in 𝓝[<] t, a.rankMeasure {r} = 0 := Filter.frequently_iff.2 fun hV => by
    obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hV
    obtain ⟨r, hr, hlr, hrtImpl⟩ :=
      (MeasureTheory.Measure.dense_of_ae (L2Filtration.InfEqLeftStepTheory.valueEqZero_141 a)).exists_between hl
    exact ⟨r, hsub ⟨hlr, hrtImpl⟩, hr⟩
  suffices hle : rank (U ⊔ U.subInProof_3 e) ≤ rank U from
    le_sup_right.trans (aEqB_4 le_sup_left hle).symm.le
  by_contra! hlt
  have ev := ((L2Filtration.tendstoGtStep a t).sub_const (val (a.step t))).eventually
    (Iio_mem_nhds (show _ < rank (U ⊔ U.subInProof_3 e) - rank U by rw [sub_self]; exact sub_pos.2 hlt))
  obtain ⟨r, hr0, hrlImpl, hr⟩ := (algebraMapIdentity_17.and_eventually (ev.and self_mem_nhdsWithin)).exists
  simp only [subCardEq] at hrlImpl
  linarith [bound r hr hr0]

theorem memImageEq {c c' : M.Sub Unit} (h : c' ≤ c) {e : M.toSubmoduleSystem.subalgebraEnd} (he : e * e = e)
    (image : subInProof_3 e ⊤ = c') {S T : M.Sub ι} (hS : S.subInProof_3 e ≤ S) (hT : T.subInProof_3 e ≤ T) :
    subInProof_31 h ι S ⊓ subInProof_31 h ι T = subInProof_31 h ι (S ⊓ T) := by
  have hE : (⊤ : M.Sub ι).subInProof_3 e = c'.pow ι := by rw [← subEqTop_3, Sub.subMatrixEq_4, image]
  have fix : ∀ x : ι → M.W, x ∈ (c'.pow ι).1 → (fun i => e.1 (x i)) = x := fun x hx =>
    funext ((subIff_15 he).1 (hE ▸ hx))
  have aMemAdjoin_3 : ∀ x : ι → M.W, (fun i => e.1 (x i)) ∈ (c'.pow ι).1 := fun x => hE ▸ ⟨x, trivial, rfl⟩
  have part : ∀ X : M.Sub ι, X.subInProof_3 e ≤ X → ∀ z : ι → M.W, z ∈ (X ⊓ c.pow ι ⊔ c'.pow ι).1 →
      (z - fun i => e.1 (z i)) ∈ (X ⊓ c.pow ι).1 := by
    intro X hX z hz
    obtain ⟨s, hs, b, hb, rfl⟩ := Submodule.mem_sup.1 hz
    have hsbImpl : ((s + b) - fun i => e.1 ((s + b) i)) = s - fun i => e.1 (s i) := funext fun i => by
      have hi := congrFun (fix b hb) i
      simp only [Pi.add_apply, Pi.sub_apply, map_add] at hi ⊢; rw [hi]; abel
    rw [hsbImpl]
    exact Submodule.sub_mem _ hs ⟨hX ⟨s, hs.1, rfl⟩, spanBound_2 h (aMemAdjoin_3 s)⟩
  have norm : ∀ X : M.Sub ι, subInProof_31 h ι X = subInProof_31 h ι (X ⊓ c.pow ι ⊔ c'.pow ι) := fun X =>
    le_antisymm ((iffSupLeIffAndIffLeft h).2 (le_sup_of_le_left (le_inf le_sup_left inf_le_right)))
      ((iffSupLeIffAndIffLeft h).2 inf_le_left)
  refine le_antisymm ?_ (le_inf ((subInProof_31 h ι).monotone inf_le_left)
      ((subInProof_31 h ι).monotone inf_le_right))
  rw [norm S, norm T, ← leInfSubmoduleSystemEq h le_sup_right, iffSupLeIffAndIffLeft]
  intro z hz
  have h1 := part S hS z hz.1.1
  rw [← sub_add_cancel z fun i => e.1 (z i)]
  exact Submodule.add_mem_sup ⟨⟨h1.1, (part T hT z hz.1.2).1⟩, h1.2⟩ (aMemAdjoin_3 z)

theorem mulOneAIdentityEq (h : L2Filtration.IsOpposite a b) (C : M.SubAntiAntitoneCastSuccLeSuccData)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ t, C.c j = a.step t)
    {S T : M.Sub ι} (hS : SubalgebraEndTopIntIdemData a b S) (hT : SubalgebraEndTopIntIdemData a b T) : rank (C.subInProof_32 ι S ⊓ C.subInProof_32 ι T) =
        rank (S ⊓ T) := by
  have iteratedPreimage : ∀ j : Fin C.n, subInProof_31 (C.coeffLeCard j) ι S ⊓ subInProof_31 (C.coeffLeCard j) ι T =
      subInProof_31 (C.coeffLeCard j) ι (S ⊓ T) := fun j => by
    rcases hC j.succ with e | e | ⟨t, e⟩
    · exact memImageEq _ (mul_one 1) (by rw [Sub.aIdentity_4, e]) (Sub.aIdentity_4 S).le
        (Sub.aIdentity_4 T).le
    · exact memImageEq _ (mul_zero 0) (by rw [Sub.botIdentity, e])
        ((Sub.botIdentity S).trans_le bot_le) ((Sub.botIdentity T).trans_le bot_le)
    · obtain ⟨f, hf, im⟩ := topEqStep_3 h t
      exact memImageEq _ hf.1 (im.trans e.symm) (hS f hf) (hT f hf)
  have := C.mulOneAIdentityEq (S ⊓ T) (S ⊓ T)
  simp only [inf_idem] at this
  rw [C.mulOneAIdentityEq, Finset.sum_congr rfl fun j _ => by rw [iteratedPreimage j], ← this]
  exact C.valueNonnegPolynomialLe.rank_app ι (S ⊓ T)

theorem existsSub_8 (a : M.F) :
    ∃ (N : FiniteMassSubmoduleSystem.{0} K) (d : LaxHom M N) (a' : N.F), TopComapBoundLowIdentityCastSuccLe d a a' ∧
    ∀ b, L2Filtration.IsOpposite a b → ∀ (ι : Type) [Fintype ι] (S T : M.Sub ι), SubalgebraEndTopIntIdemData a b S → SubalgebraEndTopIntIdemData a b T →
      d.app ι (S ⊔ T) = d.app ι S ⊔ d.app ι T := by
  obtain ⟨C, 𝒰, N, U, a', -, hC, -, grImpl, -⟩ := ultrafilterLeAtTop M a
      (ClosedAppSubAppData.triv Unit M) fun _ => rfl
  refine ⟨N, _, a', grImpl, fun b h ι _ S T hS hT => ?_⟩
  rw [U.idealInclusionIdentity_8, U.idealInclusionIdentity_8, U.idealInclusionIdentity_8, ← U.idealInclusionIdentity]
  congr 1; funext i
  show (C i).subInProof_32 ι (S ⊔ T) = (C i).subInProof_32 ι S ⊔ (C i).subInProof_32 ι T
  have l := fun X => (C i).valueNonnegPolynomialLe.rank_app ι X
  refine (aEqB_4 (sup_le ((C i).subInProof_32 ι |>.mono le_sup_left)
    ((C i).subInProof_32 ι |>.mono le_sup_right)) ?_).symm
  have := rank_sup_add_rank_inf ((C i).subInProof_32 ι S) ((C i).subInProof_32 ι T); have := rank_sup_add_rank_inf S T
  have := l (S ⊔ T); have := l S; have := l T; have := mulOneAIdentityEq h (C i) (hC i) hS hT
  change rank ((C i).subInProof_32 ι (S ⊔ T)) ≤ _
  simp only [SubAntiAntitoneCastSuccLeSuccData.valueNonnegPolynomialLe] at *
  linarith

theorem scalarColumnImageNeIff {v : ι → K} (hvImpl : v ≠ 0) (U : M.Sub Unit) : rank (M := M) (U.columnImage v) = rank U := by
  refine subInfBotEq (bot_unique fun x hx => ?_) U
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hvImpl
  have h := congrFun (show arithmeticAction M.W _ x = 0 from hx) i
  simp [arithmeticActionEqSum] at h; show x = 0; funext u; exact h.resolve_left hi

theorem scalarColumnImageIdentity_11 (d : LaxHom M N) (v : ι → K) (U : M.Sub Unit) : d.app ι (U.columnImage v) =
    (d.app Unit U).columnImage v := by
  by_cases hvImpl : v = 0
  · have h0 : ∀ {P : FiniteMassSubmoduleSystem.{0} K} (W : P.Sub Unit), W.columnImage v = ⊥ := fun W => bot_unique fun x hx => by
      obtain ⟨w, -, rfl⟩ := scalarColumnImageIff.1 hx; show _ = 0; funext i; simp [hvImpl]
    rw [h0, h0, d.subEqBot_9]
  exact (aEqB_4 (d.map_le _ U)
      ((le_of_eq (by rw [← columnImage, ← columnImage, scalarColumnImageNeIff hvImpl, d.rank_app, d.rank_app, scalarColumnImageNeIff hvImpl])))).symm

section Sum

variable {d : LaxHom M N}
  (sup : ∀ S T : M.Sub ι, SubalgebraEndTopIntIdemData a b S → SubalgebraEndTopIntIdemData a b T → d.app ι (S ⊔ T) = d.app ι S ⊔ d.app ι T)

include sup

theorem scalarColumnImageIdentity_12 {κ : Type} [Fintype κ] (v : κ → ι → K) {U : κ → M.Sub Unit}
    (hU : ∀ i, L2Filtration.PairingsCancelAt a b (U i)) :
    SubalgebraEndTopIntIdemData a b (⨆ i, (U i).columnImage (v i) : M.Sub ι) ∧
      d.app ι (⨆ i, (U i).columnImage (v i)) = ⨆ i, ((d.app Unit (U i)).columnImage (v i) : N.Sub ι) := by
  classical
  have key : ∀ s : Finset κ, SubalgebraEndTopIntIdemData a b (s.sup fun i => (U i).columnImage (v i)) ∧
      d.app ι (s.sup fun i => (U i).columnImage (v i)) = s.sup fun i =>
          ((d.app Unit (U i)).columnImage (v i) : N.Sub ι) := by
    intro s; induction s using Finset.induction_on with
    | empty => exact ⟨subInProof_142, d.subEqBot_9⟩
    | insert j s hj ih =>
      rw [Finset.sup_insert, Finset.sup_insert]
      exact ⟨(scalarColumnImage_2 _ (hU j)).submoduleEqTop ih.1, by rw [sup _ _ (scalarColumnImage_2 _ (hU j)) ih.1, ih.2, scalarColumnImageIdentity_11]⟩
  simpa only [← Finset.sup_univ_eq_iSup] using key Finset.univ

end Sum

section submoduleCompletion

variable {d : LaxHom M N} {a' : N.F} (grImpl : TopComapBoundLowIdentityCastSuccLe d a a') (h : L2Filtration.IsOpposite a b)

include grImpl h

theorem topDistIdentityEq : d.mapFiltration b = a' := by
  have h' := d.supComm h (grImpl.distIdentity_6 (by
    rw [show a ⊞₂ b = 0 from h, matrixEqZero, h.matrixIdentity_61 (L2Filtration.IsOpposite.constSmul h)]; ring))
  exact grImpl.topInProof.equivEqZero (grImpl.comapBound b) grImpl.topInProof.constSmulConst (Eq.trans h'.symm (Eq.symm grImpl.topInProof.symm))

theorem topMatrixIdentityEq {y : M.F} (hy : L2Filtration.PairingsCancelOnSteps a b y) : d.mapFiltration (y ⊞₂ b) = d.mapFiltration y ⊞₂ a' := by
  rw [d.continuousContinuousEq (by rw [topDistIdentityEq grImpl h, grImpl.topInProof.matrixIdentity_61 (grImpl.comapBound y), grImpl.lowIdentity, h.matrixIdentity_61 hy]),
    topDistIdentityEq grImpl h]

end submoduleCompletion

theorem submoduleSystemSub_7 {a b b' : M.F} (h : L2Filtration.IsOpposite a b) (h' : L2Filtration.IsOpposite a b')
    {ρ κ κ' : Type} [Fintype ρ] [Fintype κ]
    [Fintype κ'] (x : κ → M.F) (y : κ' → M.F) (hx : ∀ i, L2Filtration.PairingsCancelOnSteps a b (x i) ∧ L2Filtration.PairingsCancelOnSteps a b' (x i))
    (hy : ∀ k, L2Filtration.PairingsCancelOnSteps a b (y k) ∧ L2Filtration.PairingsCancelOnSteps a b' (y k)) (v : κ → ρ → K) (v' : κ' → ρ → K)
    (α : κ → ℝ) (β : κ' → ℝ) :
    rank (M := M) ((⨆ i, columnImage (v i) ((x i).step (α i))) ⊔ (⨆ k, columnImage (v' k) ((y k ⊞₂ b).step (β k)))) =
    rank (M := M) ((⨆ i, columnImage (v i) ((x i).step (α i))) ⊔
             (⨆ k, columnImage (v' k) ((y k ⊞₂ b').step (β k)))) := by
  obtain ⟨N, d, a', grImpl, sup⟩ := existsSub_8 a
  have side : ∀ c, L2Filtration.IsOpposite a c → (∀ i, L2Filtration.PairingsCancelOnSteps a c (x i)) → (∀ k, L2Filtration.PairingsCancelOnSteps a c (y k)) →
      rank (M := M) ((⨆ i, columnImage (v i) ((x i).step (α i))) ⊔
               (⨆ k, columnImage (v' k) ((y k ⊞₂ c).step (β k)))) =
      rank (M := N) ((⨆ i, columnImage (v i) ((d.mapFiltration (x i)).step (α i))) ⊔
        (⨆ k, columnImage (v' k) ((d.mapFiltration (y k) ⊞₂ a').step (β k)))) := by
    intro c hc hxc hyc
    have hX := scalarColumnImageIdentity_12 (sup c hc ρ) v (U := fun i => (x i).step (α i)) fun i => hxc i _
    have hY := scalarColumnImageIdentity_12 (sup c hc ρ) v' (U := fun k => (y k ⊞₂ c).step (β k))
      fun k => hc.stepInProof (hyc k) hc.constSmulConst _
    rw [← d.rank_app, sup c hc ρ _ _ hX.1 hY.1, hX.2, hY.2]
    congr 2; exact iSup_congr fun k => by rw [← topMatrixIdentityEq grImpl hc (hyc k), LaxHom.stepEqApp]
  rw [side b h (fun i => (hx i).1) (fun k => (hy k).1), side b' h' (fun i => (hx i).2)
      (fun k => (hy k).2)]

end ArithmeticProofFramework.ResidueGeometry.CastLEProdNonnegTheory

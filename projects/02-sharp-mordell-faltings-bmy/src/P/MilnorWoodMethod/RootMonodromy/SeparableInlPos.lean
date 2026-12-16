import P.MilnorWoodMethod.RootMonodromy.BirationalData

noncomputable section

open Set Filter Topology Metric Polynomial

namespace Arithmetic.MilnorWood.RootMonodromy
open Arithmetic.MilnorWood.Order Arithmetic.MilnorWood.TranspositionSystems

variable {k d L : ℕ} {u₀ : ComputableIrreducibleCondition k d} {a : ℕ → ℝ} {β : ℕ → ℂ}

private lemma sEqT_6 (ha : StrictMono a) {x : ℝ} {s t : ℕ} (hs : x ∈ Ioo (a s) (a (s + 1)))
    (ht : x ∈ Icc (a t) (a (t + 1))) : s = t := by
  rcases lt_trichotomy s t with h | h | h
  · have : a (s + 1) ≤ a t := ha.monotone h
    linarith [hs.2, ht.1]
  · exact h
  · have : a (t + 1) ≤ a s := ha.monotone h
    linarith [hs.1, ht.2]

private lemma inlLt (h : SubalgebraEndTopIntIdemData u₀ L a β) {x y : ℝ} {t : ℕ} (hx : x ∈ Icc (a t) (a (t + 1)))
    (hreg : ¬CoeffEvalCondition u₀ x y) : t < L ∧ (⟨x, y⟩ : ℂ) = β t := by
  obtain ⟨s, hs, he⟩ := h.2.2 ⟨x, y⟩ (Or.inl hreg)
  have hreImpl := h.2.1 s hs
  rw [← he] at hreImpl
  obtain rfl := sEqT_6 h.1 hreImpl hx
  exact ⟨hs, he⟩

private lemma separableInl (hP : TopBotFinrankBoundBotData) (hk : 0 < k) (h : SubalgebraEndTopIntIdemData u₀ L a β) {T : ℂ}
    (hT : ∀ t < L, T ≠ β t) : u₀.InlLeadCondition T := by
  obtain ⟨-, -, hu⟩ := hP k d hk
  obtain ⟨-, -, -, hbrImpl, -⟩ := hu u₀
  have hsep : (u₀.F T).Separable := by
    by_contra hs
    obtain ⟨t, ht, rfl⟩ := h.2.2 T (Or.inl hs)
    exact hT t ht rfl
  have oneLeExpExp : ¬(orderEqLeadingCoeff u₀.2).IsRoot T := by
    intro hr
    obtain ⟨t, ht, rfl⟩ := h.2.2 T (Or.inr hr)
    exact hT t ht rfl
  exact ⟨k, hbrImpl T hsep, by rw [rootMultiplicity_eq_zero oneLeExpExp, zero_add]⟩

private lemma cardIdentity_173 (hO : FrameIooCondition) (hk : 0 < k) (S : Frame k d) (h : SubalgebraEndTopIntIdemData u₀ L a β) {t : ℕ}
    (ht : t < L) : IntegralIdentityLogCondition u₀ (a t) (a (t + 1)) ((β t).im + 1) ∧
      u₀.CardConnectedComponentsCondition (β t) (Nat.card (Quot fun v w => S.M u₀ (a t) (a (t + 1)) ((β t).im + 1) v = w)) := by
  have hreImpl := h.2.1 t ht
  have hab : a t ≤ a (t + 1) := (h.1 (Nat.lt_succ_self t)).le
  have hvImpl : ∀ y, CoeffEvalCondition u₀ (a t) y ∧ CoeffEvalCondition u₀ (a (t + 1)) y := by
    intro y
    constructor
    · by_contra hr
      have he : a t = (β t).re := by simpa using congrArg Complex.re (inlLt h ⟨le_rfl, hab⟩ hr).2
      linarith [hreImpl.1]
    · by_contra hr
      have he : a (t + 1) = (β t).re := by
        simpa using congrArg Complex.re (inlLt h ⟨hab, le_rfl⟩ hr).2
      linarith [hreImpl.2]
  have hadm : ∀ c, c ≠ (β t).im → IntegralIdentityLogCondition u₀ (a t) (a (t + 1)) c := by
    intro c hc
    refine ⟨hab, hvImpl, fun x hx => ?_⟩
    by_contra hr
    exact hc (by simpa using congrArg Complex.im (inlLt h hx hr).2)
  obtain ⟨c, hlowImpl, hc⟩ := ((S.low u₀).and (eventually_lt_atBot (β t).im)).exists
  have honeImpl := hO k d S u₀ (a t) (a (t + 1)) c ((β t).im + 1) (β t) hk hreImpl ⟨hc, by linarith⟩ (by
    intro x hx y hxy
    by_contra hr
    have he := (inlLt h hx hr).2
    have h1 : x = (β t).re := by simpa using congrArg Complex.re he
    have h2 : y = (β t).im := by simpa using congrArg Complex.im he
    rcases hxy with hxy | ⟨-, hy⟩
    · exact hxy h1
    · exact hy h2)
  rw [hlowImpl _ _ (hadm c hc.ne), inv_one, mul_one] at honeImpl
  exact ⟨hadm _ (by linarith), honeImpl.1⟩

private lemma prodIdentity_139 {n : ℕ} {p : ℂ[X]} (hm : p.Monic) (hn : p.natDegree = n) :
    ∃ y : Fin n → ℂ, p = ∏ i, (X - C (y i)) := by
  obtain ⟨l, hl⟩ : ∃ l : List ℂ, (l : Multiset ℂ) = p.roots := ⟨_, Multiset.coe_toList _⟩
  have hlen : l.length = n := by
    rw [← Multiset.coe_card, hl, IsAlgClosed.card_roots_eq_natDegree, hn]
  subst hlen
  refine ⟨fun i => l[i.1], ?_⟩
  have hmapImpl := List.ofFn_getElem_eq_map l (fun a => X - C a)
  rw [← List.prod_ofFn, hmapImpl]
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm IsAlgClosed.card_roots_eq_natDegree, ← hl]
  rw [Multiset.map_coe, Multiset.prod_coe]

private lemma univEqRootMultiplicity {n : ℕ} {y y' z : Fin n → ℂ} {p q : ℂ[X]} {P : ℂ → Prop}
    [DecidablePred P] {c : ℂ} (hp : p = ∏ i, (X - C (y i))) (hq : q = ∏ i, (X - C (y' i)))
    (hz : q = ∏ i, (X - C (z i))) (hP : ∀ j, P (y' j) ↔ y j = c) :
    (Finset.univ.filter fun i => P (z i)).card = p.rootMultiplicity c := by
  classical
  have hroots : ∀ f : Fin n → ℂ, (∏ i, (X - C (f i))).roots = Finset.univ.val.map f := by
    intro f
    have : (∏ i, (X - C (f i))) = ((Finset.univ.val.map f).map fun a => X - C a).prod := by
      rw [Multiset.map_map]
      rfl
    rw [this, roots_multiset_prod_X_sub_C]
  have h1 : (Finset.univ.filter fun i => P (z i)).card = Multiset.countP P (Finset.univ.val.map z) := by
    rw [Multiset.countP_map]
    rfl
  have h2 : Multiset.countP P (Finset.univ.val.map y') = Multiset.count c (Finset.univ.val.map y) := by
    rw [Multiset.countP_map, Multiset.count_map]
    congr 1
    exact Multiset.filter_congr fun j _ => (hP j).trans eq_comm
  rw [h1, ← hroots z, ← hz, hq, hroots y', h2, ← hroots y, ← hp, count_roots]

private lemma mEqN_3 {u : ComputableIrreducibleCondition k d} {T : ℂ} {m n : ℕ} (hm : u.CardConnectedComponentsCondition T m)
    (hn : u.CardConnectedComponentsCondition T n) : m = n := by
  obtain ⟨r, hr⟩ := (hm.and hn).exists
  exact hr.1.symm.trans hr.2

private lemma expBound_14 (h : SubalgebraEndTopIntIdemData u₀ L a β) : ∃ δ > 0,
    (∀ t < L, a t + δ < (β t).re ∧ (β t).re + δ < a (t + 1)) ∧ δ < 1 := by
  have logHeightLeFinrank : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (∀ t ∈ Finset.range L, a t + δ < (β t).re ∧ (β t).re + δ < a (t + 1)) ∧ δ < 1 := by
    refine ((eventually_all_finset _).2 fun t ht => ?_).and ?_
    · have hb := h.2.1 t (Finset.mem_range.1 ht)
      filter_upwards [nhdsWithin_le_nhds
        ((eventually_lt_nhds (sub_pos.2 hb.1)).and (eventually_lt_nhds (sub_pos.2 hb.2)))] with δ hδ
      exact ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
    · exact nhdsWithin_le_nhds (eventually_lt_nhds one_pos)
  obtain ⟨δ, hδ, hValueNonneg⟩ := (logHeightLeFinrank.and self_mem_nhdsWithin).exists
  exact ⟨δ, hValueNonneg, fun t ht => hδ.1 t (Finset.mem_range.2 ht), hδ.2⟩

theorem separableInlPos : ArithmeticCondition_364 := by
  intro countPMap argumentInProof_26 depInProof_137 interInProof_6 hOne k d Q u₀ L a β hCutEqMin
  refine ⟨fun T hT => separableInl depInProof_137 Q.pos hCutEqMin hT, ?_⟩
  obtain ⟨δ, hδ, hAddStrictBound_2, hδ1⟩ := expBound_14 hCutEqMin
  have hball : ∀ s < L, ∀ w ∈ ball (β s) δ, w.re ∈ Ioo (a s) (a (s + 1)) ∧ w.im < (β s).im + 1 := by
    intro s hs w hw
    rw [mem_ball, dist_eq_norm] at hw
    have h1 := (abs_le.1 (Complex.abs_re_le_norm (w - β s)))
    have h2 := (abs_le.1 (Complex.abs_im_le_norm (w - β s)))
    simp only [Complex.sub_re, Complex.sub_im] at h1 h2
    obtain ⟨ha1Impl, ha2Impl⟩ := hAddStrictBound_2 s hs
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  obtain ⟨hmonic, hdegImpl, -, -, valuationAlgebraMap_5⟩ := argumentInProof_26 (d + 2) u₀.2
  obtain ⟨y, hy⟩ := prodIdentity_139 hmonic hdegImpl
  have hcol := fun t (ht : t < L) => cardIdentity_173 hOne Q.pos Q.S hCutEqMin ht
  have hloc : ∀ᶠ u in 𝓝 u₀, ∀ t ∈ Finset.range L, IntegralIdentityLogCondition u (a t) (a (t + 1)) ((β t).im + 1) ∧
      Q.S.M u (a t) (a (t + 1)) ((β t).im + 1) = Q.S.M u₀ (a t) (a (t + 1)) ((β t).im + 1) :=
    (eventually_all_finset _).2 fun t ht =>
      (interInProof_6 k (d + 2) Q.S u₀ _ _ _ Q.pos (hcol t (Finset.mem_range.1 ht)).1).2.2
  refine ⟨_, ((continuous_snd.tendsto u₀).eventually (valuationAlgebraMap_5 y hy δ hδ)).and hloc, fun u hu => ?_⟩
  obtain ⟨⟨y', hy', hyy'⟩, hM⟩ := hu
  classical
  set z := Q.R.y u.aevalIdentity_17
  have hZcLeLog_2 : orderEqLeadingCoeff u.1.2 = ∏ i, (X - C (z i)) := Q.R.prod u.aevalIdentity_17
  have hInrIdentity_7 : ∀ j, ∃ s < L, y j = β s := fun j => hCutEqMin.2.2 _ (Or.inr (by
    rw [hy, IsRoot, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)))
  have hZEqSubtype : ∀ i, ∃ j, z i = y' j := by
    intro i
    have hr : (∏ j, (X - C (y' j))).IsRoot (z i) := by
      rw [← hy', hZcLeLog_2, IsRoot, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [IsRoot, eval_prod, Finset.prod_eq_zero_iff] at hr
    obtain ⟨j, -, hj⟩ := hr
    exact ⟨j, by simpa [sub_eq_zero] using hj⟩
  have hBallIdentity_13 : ∀ j, ∃ s < L, y j = β s ∧ y' j ∈ ball (β s) δ := by
    intro j
    obtain ⟨s, hs, hysImpl⟩ := hInrIdentity_7 j
    refine ⟨s, hs, hysImpl, ?_⟩
    rw [mem_ball, dist_eq_norm, ← hysImpl]
    exact (norm_le_pi_norm (y' - y) j).trans_lt hyy'
  have huniq : ∀ s < L, ∀ t, ∀ w ∈ ball (β s) δ, w.re ∈ Ioo (a t) (a (t + 1)) → s = t := by
    intro s hs t w hw hwt
    exact (sEqT_6 hCutEqMin.1 hwt (Ioo_subset_Icc_self (hball s hs w hw).1)).symm
  have hBallEqBy_3 : ∀ i, ∃ s, s < L ∧ z i ∈ ball (β s) δ := by
    intro i
    obtain ⟨j, hj⟩ := hZEqSubtype i
    obtain ⟨s, hs, -, hb⟩ := hBallIdentity_13 j
    exact ⟨s, hs, hj ▸ hb⟩
  choose col hCircleMap_6 hcolB using hBallEqBy_3
  have hColIdentity_2 : ∀ t < L, ∀ i, col i = t ↔ z i ∈ ball (β t) δ := by
    intro t ht i
    constructor
    · rintro rfl
      exact hcolB i
    · intro hb
      exact huniq _ (hCircleMap_6 i) t _ (hcolB i) (hball t ht _ hb).1
  have hS : ∀ t < L, (Finset.univ.filter fun i => col i = t) =
      Q.R.at u {T | T.re ∈ Ioo (a t) (a (t + 1)) ∧ T.im < (β t).im + 1} := by
    intro t ht
    ext i
    simp only [LamCountableCondition.at, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    constructor
    · rintro rfl
      exact hball _ (hCircleMap_6 i) _ (hcolB i)
    · rintro ⟨h1, -⟩
      exact huniq _ (hCircleMap_6 i) t _ (hcolB i) h1
  refine ⟨col, ⟨fun i j hij => ?_, fun i => ⟨hCircleMap_6 i, (hball _ (hCircleMap_6 i) _ (hcolB i)).1⟩⟩, fun t ht => ?_⟩
  · by_contra hlt'
    have hlt := not_le.1 hlt'
    have hle := (Q.R.sorted u.aevalIdentity_17).monotone hij
    rw [Prod.Lex.toLex_le_toLex] at hle
    have hreImpl : (z i).re ≤ (z j).re := by
      rcases hle with hle | ⟨hle, -⟩
      · exact hle.le
      · exact hle.le
    have hi := (hball _ (hCircleMap_6 i) _ (hcolB i)).1
    have hj := (hball _ (hCircleMap_6 j) _ (hcolB j)).1
    have : a (col j + 1) ≤ a (col i) := hCutEqMin.1.monotone hlt
    linarith [hi.1, hj.2]
  have hcard : (Finset.univ.filter fun i => col i = t).card = (orderEqLeadingCoeff u₀.2).rootMultiplicity (β t) := by
    rw [Finset.filter_congr fun i _ => hColIdentity_2 t ht i]
    refine univEqRootMultiplicity (P := (· ∈ ball (β t) δ)) hy hy' hZcLeLog_2 fun j => ?_
    obtain ⟨s, hs, hysImpl, hb⟩ := hBallIdentity_13 j
    constructor
    · intro hjtImpl
      obtain rfl := huniq s hs t _ hb (hball t ht _ hjtImpl).1
      exact hysImpl
    · intro hjtImpl
      rw [← hjtImpl, hysImpl]
      exact hb
  have hrel : (fun v w => Q.S.M u₀ (a t) (a (t + 1)) ((β t).im + 1) v = w) =
      fun v w => subalgebraMatrixInl (Q.ε u) v (cardLeAdd (Finset.univ.filter fun i => col i = t)) = w := by
    funext v w
    obtain ⟨hA, hMatrixDistinct⟩ := hM t (Finset.mem_range.2 ht)
    rw [← hMatrixDistinct, (Q.edges u).2.2 _ _ _ v hA, hS t ht]
  have hbrImpl : u₀.CardConnectedComponentsCondition (β t) (cardQuotInProof_2 (Q.ε u) (Finset.univ.filter fun i => col i = t)) := by
    unfold cardQuotInProof_2
    rw [← hrel]
    exact (hcol t ht).2
  refine ⟨hcard, hbrImpl, ?_⟩
  rw [← countPMap.arithmeticCondition_12 d (Fin k) (Q.ε u) _ (Q.edges u).1.1, Fintype.card_fin, hcard]
  constructor
  · rintro ⟨n, hn, hnk⟩
    rwa [mEqN_3 hbrImpl hn]
  · intro hk
    exact ⟨_, hbrImpl, hk⟩

end Arithmetic.MilnorWood.RootMonodromy

import P.MilnorWoodMethod.RootMonodromy.Curves
import P.MilnorWoodMethod.RootMonodromy.Separable
import P.MilnorWoodMethod.RootMonodromy.DistStrictBound

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace Arithmetic.MilnorWood.MarkedCurves.InjectiveElimCondition
open Arithmetic.MilnorWood.Order Arithmetic.MilnorWood.TranspositionSystems Arithmetic.MilnorWood.RootMonodromy Complex IfConstSubsetOrSubsetTheory

variable {k d n : ℕ}


private lemma subBound_32 {E : Set ℝ} (hE : E.Finite) (c : ℝ) :
    ∃ δ > 0, ∀ s ∈ E, s ≠ c → δ ≤ |s - c| := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hE.sdiff (t := {c})).isClosed.isOpen_compl c
    (fun hc => hc.2 rfl)
  refine ⟨δ, hδ, fun s hs hscImpl => ?_⟩
  by_contra hlt
  exact hball (show s ∈ ball c δ by rw [mem_ball, Real.dist_eq]; exact lt_of_not_ge hlt) ⟨hs, hscImpl⟩

private lemma insertEqGen_2 {D : ℕ} {P : Finset (Fin D)} {i : Fin D} (hP : ∀ j ∈ P, j < i) :
    cardLeAdd (insert i P) = cardLeAdd P * gen i := by
  have key : ∀ l : List (Fin D), l.Pairwise (· < ·) → i ∈ l →
      l.filter (· ∈ insert i P) = l.filter (· ∈ P) ++ [i] := by
    intro l hl hi
    induction l with
    | nil => simp at hi
    | cons a l ih =>
      rw [List.pairwise_cons] at hl
      rcases List.mem_cons.1 hi with rfl | hi'
      · have h1 : l.filter (· ∈ insert i P) = [] := List.filter_eq_nil_iff.2 fun x hx => by
          have := hl.1 x hx
          simp only [Finset.mem_insert, decide_eq_true_eq, not_or]
          exact ⟨this.ne', fun h => absurd (hP x h) (not_lt.2 this.le)⟩
        have h2 : l.filter (· ∈ P) = [] := List.filter_eq_nil_iff.2 fun x hx => by
          have := hl.1 x hx
          simp only [decide_eq_true_eq]
          exact fun h => absurd (hP x h) (not_lt.2 this.le)
        have h3 : i ∉ P := fun h => lt_irrefl _ (hP i h)
        rw [List.filter_cons, List.filter_cons, h1, h2]
        simp [h3]
      · have hai : a ≠ i := (hl.1 i hi').ne
        rw [List.filter_cons, List.filter_cons, ih hl.2 hi']
        by_cases ha : a ∈ P <;> simp [ha, hai]
  simp only [cardLeAdd, matrixNeNatAbs]
  rw [key _ (List.pairwise_lt_finRange D) (List.mem_finRange i)]
  simp

private lemma distIff_2 (hW : ForAllDataGenCondition) (hJImpl : ContinuousAllCondition) (hP : TopBotFinrankBoundBotData) (Q : AllAllEqColData k d n)
    (u : AtTopMeasureCondition k (d + 2) n) {β₀ : ℂ} {r ρ : ℝ} {P : ℂ → Prop} (hr : 0 < r)
    (hsep : ∀ z z', P z → P z' → z ≠ z' → 3 * ρ ≤ dist z z')
    (hreg : ∀ T : ℂ, T.re ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) → T ∉ ball β₀ (r / 4) →
      (u.1.1.F T).Separable)
    (valuationAlgebraMap_5 : ∀ T ∈ ball β₀ r, ∀ Y, (u.1.1.F T).IsRoot Y → ∃ z, P z ∧ dist Y z < ρ)
    (hpts : ∀ p, (Q.R'.y (Q.all u) p).re ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) →
      Q.R'.y (Q.all u) p ∈ ball β₀ (r / 4))
    (p : Fin (d + n + 2)) (hp : Q.R'.y (Q.all u) p ∈ ball β₀ (r / 4)) (j : Fin k) {z : ℂ} (hz : P z) :
    dist (Q.S.Y (matrixGeneralLinearGroup (Q.ε' u p) j) (u.1.1, β₀.re - r / 2, β₀.im - r / 2)) z < ρ ↔
      dist (Q.S.Y j (u.1.1, β₀.re - r / 2, β₀.im - r / 2)) z < ρ := by
  classical
  have hk : 0 < k := Q.pos
  have hCommuteIdentity_2 := ((hJImpl k d n Q).2 u).2.2
  have hAddIdentity_44 := hW (d + n) (Fin k) (Q.ε' u)
  have hSubEqBy_3 : ∀ {T : ℂ} {s : ℝ}, T ∈ ball β₀ s → -s < T.re - β₀.re ∧ T.re - β₀.re < s := by
    intro T s h
    rw [mem_ball, Complex.dist_eq] at h
    exact abs_lt.1 (lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (T - β₀)) h)
  have hSubEqBy_8 : ∀ {T : ℂ} {s : ℝ}, T ∈ ball β₀ s → -s < T.im - β₀.im ∧ T.im - β₀.im < s := by
    intro T s h
    rw [mem_ball, Complex.dist_eq] at h
    exact abs_lt.1 (lt_of_le_of_lt (by simpa using Complex.abs_im_le_norm (T - β₀)) h)
  have hlowImpl : ∀ x, β₀.re - r / 2 ≤ x → x ≤ β₀.re + r / 2 → (∀ τ, CoeffEvalCondition u.1.1 x τ) →
      Q.S.M u.1.1 (β₀.re - r / 2) x (β₀.im - r / 2) = 1 := by
    intro x hAx hxB hxl
    have hadm : IntegralIdentityLogCondition u.1.1 (β₀.re - r / 2) x (β₀.im - r / 2) := by
      refine ⟨hAx, fun τ => ⟨?_, hxl τ⟩, fun x' hx' => ?_⟩
      · refine hreg _ ⟨le_rfl, by simp only; linarith⟩ fun hm => ?_
        have := (hSubEqBy_3 hm).1
        simp only at this
        linarith
      · refine hreg _ ⟨hx'.1, le_trans hx'.2 hxB⟩ fun hm => ?_
        have := (hSubEqBy_8 hm).1
        simp only at this
        linarith
    have key : ∀ S : Finset (Fin (d + n + 2)), (∀ q ∈ S, (Q.R'.y (Q.all u) q).re ∈
        Ioo (β₀.re - r / 2) x ∧ (Q.R'.y (Q.all u) q).im < β₀.im - r / 2) → cardLeAdd S = 1 := by
      intro S hS
      have : S = ∅ := Finset.eq_empty_of_forall_notMem fun q hq => by
        obtain ⟨h1, h2⟩ := hS q hq
        have hb := hpts q ⟨h1.1.le, by linarith [h1.2]⟩
        have := (hSubEqBy_8 hb).1
        linarith
      subst this
      simp [cardLeAdd, matrixNeNatAbs]
    ext v
    rw [hCommuteIdentity_2 _ _ _ v hadm, key _ fun q hq => by simpa using hq, (hAddIdentity_44 v).2.1]
    rfl
  have hfin : {T | ¬(u.1.1.F T).Separable}.Finite := ((hP k (d + 2) hk).2.2 u.1.1).2.1
  set univFilter_12 : Set ℂ := {T | ¬(u.1.1.F T).Separable} ∪ range (Q.R'.y (Q.all u)) with hYLeS
  have matroidIsBaseIff : univFilter_12.Finite := hfin.union (finite_range _)
  set c := (Q.R'.y (Q.all u) p).re with hc
  set e := (Q.R'.y (Q.all u) p).im with he
  obtain ⟨δ, hδ, hMatrixBound⟩ := subBound_32 (matroidIsBaseIff.image Complex.re) c
  obtain ⟨η, hη, hMatrixBound_10⟩ := subBound_32 (matroidIsBaseIff.image Complex.im) e
  set δ' := min (δ / 2) (r / 8) with hLe_2
  set η' := min (η / 2) (r / 8) with existsCongr
  have hValueNonneg_5 : 0 < δ' := lt_min (by linarith) (by linarith)
  have hLtMinIdentity_2 : 0 < η' := lt_min (by linarith) (by linarith)
  have hOneBound_50 : δ' ≤ δ / 2 := min_le_left _ _
  have hLeDivIffIdentity_2 : δ' ≤ r / 8 := min_le_right _ _
  have hInvMulCancelIdentity : η' ≤ η / 2 := min_le_left _ _
  have hLeTransIdentity_105 : η' ≤ r / 8 := min_le_right _ _
  have hSeparable := hSubEqBy_3 hp
  have hFilterCons := hSubEqBy_8 hp
  have hUnivFilter_4 : ∀ T ∈ univFilter_12, |T.re - c| < δ → T.re = c := by
    intro T hT hlt
    by_contra hNeInProof
    have := hMatrixBound _ ⟨T, hT, rfl⟩ hNeInProof
    linarith
  have hUnivFilter : ∀ T ∈ univFilter_12, |T.im - e| < η → T.im = e := by
    intro T hT hlt
    by_contra hNeInProof
    have := hMatrixBound_10 _ ⟨T, hT, rfl⟩ hNeInProof
    linarith
  have hLogBound_36 : ∀ x, x ≠ c → |x - c| < δ → ∀ τ, CoeffEvalCondition u.1.1 x τ := by
    intro x hxc hDistEqTransLe τ
    by_contra hT
    exact hxc (hUnivFilter_4 ⟨x, τ⟩ (Or.inl hT) hDistEqTransLe)
  have hadm : ∀ h, h ≠ e → |h - e| < η → IntegralIdentityLogCondition u.1.1 (c - δ') (c + δ') h := by
    intro h hHLeExp hMulNonneg_6
    refine ⟨by linarith, fun τ => ⟨hLogBound_36 _ (by linarith) ?_ τ, hLogBound_36 _ (by linarith) ?_ τ⟩, fun x _ => ?_⟩
    · rw [show c - δ' - c = -δ' by ring, abs_neg, abs_of_pos hValueNonneg_5]; linarith
    · rw [show c + δ' - c = δ' by ring, abs_of_pos hValueNonneg_5]; linarith
    · by_contra hT
      exact hHLeExp (hUnivFilter ⟨x, h⟩ (Or.inl hT) hMulNonneg_6)
  have hA0Impl : IntegralIdentityLogCondition u.1.1 (c - δ') (c + δ') (e - η') :=
    hadm _ (by linarith) (by rw [show e - η' - e = -η' by ring, abs_neg, abs_of_pos hLtMinIdentity_2]; linarith)
  have hA1 : IntegralIdentityLogCondition u.1.1 (c - δ') (c + δ') (e + η') :=
    hadm _ (by linarith) (by rw [show e + η' - e = η' by ring, abs_of_pos hLtMinIdentity_2]; linarith)
  have hinj : Function.Injective (Q.R'.y (Q.all u)) := fun q q' h =>
    (Q.R'.sorted (Q.all u)).injective (by simp only [h])
  have hcol : ∀ q, (Q.R'.y (Q.all u) q).re ∈ Ioo (c - δ') (c + δ') → (Q.R'.y (Q.all u) q).re = c :=
    fun q hq => hUnivFilter_4 _ (Or.inr ⟨q, rfl⟩) (abs_sub_lt_iff.2 ⟨by linarith [hq.2], by linarith [hq.1]⟩)
  have hsplit : ∀ S₁ S₀ : Finset (Fin (d + n + 2)),
      (∀ q, q ∈ S₁ ↔ (Q.R'.y (Q.all u) q).re ∈ Ioo (c - δ') (c + δ') ∧ (Q.R'.y (Q.all u) q).im < e + η') →
      (∀ q, q ∈ S₀ ↔ (Q.R'.y (Q.all u) q).re ∈ Ioo (c - δ') (c + δ') ∧ (Q.R'.y (Q.all u) q).im < e - η') →
      cardLeAdd S₁ = cardLeAdd S₀ * gen p := by
    intro S₁ S₀ h1 h0
    have hlt : ∀ q ∈ S₀, q < p := by
      intro q hq
      obtain ⟨hq1Impl, hq2Impl⟩ := (h0 q).1 hq
      apply (Q.R'.sorted (Q.all u)).lt_iff_lt.1
      exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨hcol q hq1Impl, by simp only; linarith⟩)
    have hinsImpl : S₁ = insert p S₀ := by
      ext q
      rw [Finset.mem_insert, h1, h0]
      constructor
      · rintro ⟨hq1Impl, hq2Impl⟩
        by_cases hqe : (Q.R'.y (Q.all u) q).im = e
        · exact Or.inl (hinj (Complex.ext (hcol q hq1Impl) hqe))
        · refine Or.inr ⟨hq1Impl, ?_⟩
          by_contra hgeImpl
          have h3 := hMatrixBound_10 _ ⟨_, Or.inr ⟨q, rfl⟩, rfl⟩ hqe
          have h4 : |(Q.R'.y (Q.all u) q).im - e| < η := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
          linarith
      · rintro (rfl | ⟨hq1Impl, hq2Impl⟩)
        · exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
        · exact ⟨hq1Impl, by linarith⟩
    rw [hinsImpl, insertEqGen_2 hlt]
  have hM : ∀ v, Q.S.M u.1.1 (c - δ') (c + δ') (e + η') v =
      matrixGeneralLinearGroup (Q.ε' u p) (Q.S.M u.1.1 (c - δ') (c + δ') (e - η') v) := by
    intro v
    rw [hCommuteIdentity_2 _ _ _ v hA1, hCommuteIdentity_2 _ _ _ v hA0Impl, hsplit _ _ (fun q => ?_) (fun q => ?_),
      (((hAddIdentity_44 v).2.2.2.2 _).1 _).1, ((hAddIdentity_44 _).2.2.2.1 p).1]
    · simp
    · simp
  have hx : β₀.re - r / 2 ≤ c - δ' := by linarith
  have hx' : c + δ' ≤ β₀.re + r / 2 := by linarith
  have e1 := distIff Q.S u.1.1 hr hsep hreg valuationAlgebraMap_5 hlowImpl hx hx' hA1
    ⟨by linarith, by linarith⟩ ((Q.S.M u.1.1 (c - δ') (c + δ') (e - η')).symm j) hz
  have e0 := distIff Q.S u.1.1 hr hsep hreg valuationAlgebraMap_5 hlowImpl hx hx' hA0Impl
    ⟨by linarith, by linarith⟩ ((Q.S.M u.1.1 (c - δ') (c + δ') (e - η')).symm j) hz
  rw [hM, Equiv.apply_symm_apply] at e1
  rw [Equiv.apply_symm_apply] at e0
  exact e1.trans e0.symm

private lemma indexEqCard {a : ℕ → ℝ} (ha : StrictMono a) {x : ℝ} {s t : ℕ} (hs : x ∈ Ioo (a s) (a (s + 1)))
    (ht : x ∈ Ioo (a t) (a (t + 1))) : s = t := by
  rcases lt_trichotomy s t with h | h | h
  · have : a (s + 1) ≤ a t := ha.monotone (Nat.succ_le_of_lt h)
    linarith [hs.2, ht.1]
  · exact h
  · have : a (t + 1) ≤ a s := ha.monotone (Nat.succ_le_of_lt h)
    linarith [hs.1, ht.2]

private lemma existsMatrix_18 {L : ℕ} {a : ℕ → ℝ} {β : ℕ → ℂ} (hreImpl : ∀ t < L, (β t).re ∈ Ioo (a t) (a (t + 1))) :
    ∃ δ > 0, ∀ t < L, a t + δ < (β t).re ∧ (β t).re + δ < a (t + 1) := by
  have logHeightLeFinrank : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t ∈ Finset.range L, a t + δ < (β t).re ∧ (β t).re + δ < a (t + 1) := by
    refine (eventually_all_finset _).2 fun t ht => ?_
    have h := hreImpl t (Finset.mem_range.1 ht)
    have hm : (0 : ℝ) < min ((β t).re - a t) (a (t + 1) - (β t).re) := lt_min (by linarith [h.1]) (by linarith [h.2])
    filter_upwards [Ioo_mem_nhdsGT hm] with δ hδ
    exact ⟨by linarith [hδ.2, min_le_left ((β t).re - a t) (a (t + 1) - (β t).re)],
      by linarith [hδ.2, min_le_right ((β t).re - a t) (a (t + 1) - (β t).re)]⟩
  obtain ⟨δ, h1, h2⟩ := (logHeightLeFinrank.and self_mem_nhdsWithin).exists
  exact ⟨δ, h2, fun t ht => h1 t (Finset.mem_range.2 ht)⟩

private lemma subLeDist_36 (T β : ℂ) : |T.re - β.re| ≤ dist T β := by
  rw [Complex.dist_eq, ← Complex.sub_re]
  exact Complex.abs_re_le_norm _

private lemma subLeDist_37 (T β : ℂ) : |T.im - β.im| ≤ dist T β := by
  rw [Complex.dist_eq, ← Complex.sub_im]
  exact Complex.abs_im_le_norm _

private lemma oneIdentity_437 {D : ℕ} (S : Finset (Fin D)) (h : S = ∅) : cardLeAdd S = 1 := by
  subst h
  simp [cardLeAdd, matrixNeNatAbs]

private lemma continuousGtEval_5 (i : Fin n) :
    Continuous fun w : TopologicalSpaceCarrier k d n => (w.1.F (w.2 i).1).eval (w.2 i).2 := by
  simp only [AddOfLeftResultantEqZeroIffTheory.evalEqSum_4]
  fun_prop

private lemma colIdentity_19 (fieldEqCorollaries : CurvesImpl) (hJImpl : ContinuousAllCondition) (Q : AllAllEqColData k d n)
    {u₀ : TopologicalSpaceCarrier k (d + 2) n} {L : ℕ} {a : ℕ → ℝ} {β : ℕ → ℂ} (hCutEqMin : SubalgebraEndTopIntIdemData u₀.1 L a β)
    (hptImpl : ∀ i, ∃ t < L, (u₀.2 i).1 = β t) {δ : ℝ} (hδ : 0 < δ)
    (hAddStrictBound_2 : ∀ t < L, a t + δ < (β t).re ∧ (β t).re + δ < a (t + 1)) {t : ℕ} (ht : t < L) :
    ∀ᶠ w in 𝓝 u₀, ∀ (u : AtTopMeasureCondition k (d + 2) n), u.1 = w → ∀ col i i',
      MonotoneColCondition (Q.R'.y (Q.all u)) L a col → col (Q.m u i) = t → col (Q.m u i') = t →
      ∀ v ∈ Q.ε' u (Q.m u i), ∀ g ∈ intermediateFieldGt {p | col p = t}, subalgebraMatrixInl (Q.ε' u) v g ∈ Q.ε' u (Q.m u i') →
        u₀.2 i = u₀.2 i' := by
  have hk : 0 < k := Q.pos
  have hP : TopBotFinrankBoundBotData := fieldEqCorollaries.nestedInProof_2
  have hW : ForAllDataGenCondition := fieldEqCorollaries.orderFilter.cardEqPos
  set β₀ := β t with hβ₀
  set P : ℂ → Prop := fun z => (u₀.1.F β₀).IsRoot z with hPdef
  have hfin : {z | P z}.Finite :=
    Polynomial.finite_setOfPred_isRoot (((hP k (d + 2) hk).2.2 u₀.1).1 β₀).1.ne_zero
  obtain ⟨ρ, hρ, hsep⟩ := existsMonicEvalEval hfin
  have hroots := isRootStrictBound fieldEqCorollaries.nestedInProof hk u₀.1 β₀ hρ
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hroots
  obtain ⟨pa, hpa, pb, hpb, hpab⟩ := hroots
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff_ball.1 hpb
  set r := min r₁ δ with hr
  have hr0 : 0 < r := lt_min hr₁ hδ
  have hMinLeRightIdentity_5 : r ≤ r₁ := min_le_left _ _
  have hAevalEqNeZero : r ≤ δ := min_le_right _ _
  set ε₀ := min (min (r / 4) δ) ρ with hε₀
  have hLtMinIdentity_9 : 0 < ε₀ := lt_min (lt_min (by linarith) hδ) hρ
  have hε₁ : ε₀ ≤ r / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hε₂ : ε₀ ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have hENNRealIdentity_6 : ε₀ ≤ ρ := min_le_right _ _
  have E1Impl : ∀ᶠ w : TopologicalSpaceCarrier k (d + 2) n in 𝓝 u₀, pa w.1 := (continuous_fst.tendsto u₀).eventually hpa
  have E2 : ∀ᶠ w : TopologicalSpaceCarrier k (d + 2) n in 𝓝 u₀, ∀ T : ℂ, T.re ∈ Icc (a t) (a (t + 1)) →
      T ∉ ball β₀ (r / 4) → (w.1.F T).Separable :=
    (continuous_fst.tendsto u₀).eventually (iccBall hP hk hCutEqMin t (by linarith))
  have E3 : ∀ᶠ w : TopologicalSpaceCarrier k (d + 2) n in 𝓝 u₀, ∀ i, dist (w.2 i) (u₀.2 i) < ε₀ :=
    eventually_all.2 fun i => ((((continuous_apply i).comp continuous_snd).tendsto u₀).eventually
      (ball_mem_nhds _ hLtMinIdentity_9)).mono fun w hw => mem_ball.1 hw
  have SubPairwiseCondition : ∀ᶠ w : TopologicalSpaceCarrier k (d + 2) n in 𝓝 u₀, ∀ i, (w.1.F (w.2 i).1).IsRoot (w.2 i).2 →
      (u₀.1.F (u₀.2 i).1).IsRoot (u₀.2 i).2 := by
    refine eventually_all.2 fun i => ?_
    by_cases h0 : (u₀.1.F (u₀.2 i).1).IsRoot (u₀.2 i).2
    · exact Eventually.of_forall fun _ _ => h0
    · have h0Impl : (u₀.1.F (u₀.2 i).1).eval (u₀.2 i).2 ≠ 0 := h0
      exact ((continuousGtEval_5 (k := k) (d := d + 2) i).continuousAt.eventually_ne h0Impl).mono
        fun w hw hr => absurd hr hw
  filter_upwards [E1Impl, E2, E3, SubPairwiseCondition] with w h1 h2 h3 h4
  intro u huw col i i' hcol hi hi' v hvImpl g hg hd
  subst huw
  have hA : a t + δ < β₀.re ∧ β₀.re + δ < a (t + 1) := hAddStrictBound_2 t ht
  have hfst : ∀ i₀, dist (u.1.2 i₀).1 (u₀.2 i₀).1 < ε₀ := fun i₀ => by
    have := h3 i₀
    rw [Prod.dist_eq] at this
    exact lt_of_le_of_lt (le_max_left _ _) this
  have hsnd : ∀ i₀, dist (u.1.2 i₀).2 (u₀.2 i₀).2 < ε₀ := fun i₀ => by
    have := h3 i₀
    rw [Prod.dist_eq] at this
    exact lt_of_le_of_lt (le_max_right _ _) this
  have hmarkImpl : ∀ i₀, (Q.R'.y (Q.all u) (Q.m u i₀)).re ∈ Ioo (a t) (a (t + 1)) →
      (u₀.2 i₀).1 = β₀ ∧ (u.1.2 i₀).1 ∈ ball β₀ (r / 4) := by
    intro i₀ hreImpl
    obtain ⟨s, hs, constantZeroNumberField⟩ := hptImpl i₀
    have hd1Impl := subLeDist_36 (u.1.2 i₀).1 (u₀.2 i₀).1
    have hds := hAddStrictBound_2 s hs
    rw [constantZeroNumberField] at hd1Impl
    have hinImpl : (u.1.2 i₀).1.re ∈ Ioo (a s) (a (s + 1)) := by
      have := hfst i₀
      rw [constantZeroNumberField] at this
      constructor <;> linarith [abs_lt.1 (lt_of_le_of_lt hd1Impl (lt_of_lt_of_le this hε₂))]
    rw [(Q.point u i₀).1] at hreImpl
    have hst : s = t := indexEqCard hCutEqMin.1 hinImpl hreImpl
    rw [hst] at constantZeroNumberField
    refine ⟨constantZeroNumberField, ?_⟩
    rw [mem_ball]
    have := hfst i₀
    rw [constantZeroNumberField] at this
    exact lt_of_lt_of_le this hε₁

  have hpts : ∀ p, (Q.R'.y (Q.all u) p).re ∈ Ioo (a t) (a (t + 1)) → Q.R'.y (Q.all u) p ∈ ball β₀ (r / 4) := by
    intro p hreImpl
    by_cases hj : p ∈ range (Q.j u)
    · obtain ⟨i₀, rfl⟩ := hj
      rw [Q.branch u i₀] at hreImpl ⊢
      by_contra hb
      exact (Q.edges u.aevalEqAlgebraMap).2.1 i₀ (h2 _ (Ioo_subset_Icc_self hreImpl) hb)
    · obtain ⟨i₀, rfl⟩ := (Q.cover u p).1 hj
      have := (hmarkImpl i₀ hreImpl).2
      rwa [(Q.point u i₀).1]
  have hsq : ∀ x, x ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) → x ∈ Ioo (a t) (a (t + 1)) := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hreg : ∀ T : ℂ, T.re ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) → T ∉ ball β₀ (r / 4) →
      (u.1.1.F T).Separable := fun T hT hb => h2 T (Ioo_subset_Icc_self (hsq _ hT)) hb
  have hAllMemIcc : ∀ p, (Q.R'.y (Q.all u) p).re ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) →
      Q.R'.y (Q.all u) p ∈ ball β₀ (r / 4) := fun p hp => hpts p (hsq _ hp)
  have valuationAlgebraMap_5 : ∀ T ∈ ball β₀ r, ∀ Y, (u.1.1.F T).IsRoot Y → ∃ z, P z ∧ dist Y z < ρ :=
    fun T hT Y hY => hpab h1 (hball T (ball_subset_ball hMinLeRightIdentity_5 hT)) Y hY
  have hlowImpl : ∀ x, β₀.re - r / 2 ≤ x → x ≤ β₀.re + r / 2 → (∀ τ, CoeffEvalCondition u.1.1 x τ) →
      Q.S.M u.1.1 (β₀.re - r / 2) x (β₀.im - r / 2) = 1 := by
    intro x hx1 hx2 hxl
    have hadm : IntegralIdentityLogCondition u.1.1 (β₀.re - r / 2) x (β₀.im - r / 2) := by
      refine ⟨hx1, fun τ => ⟨?_, hxl τ⟩, fun x' hx' => ?_⟩
      · refine hreg _ ⟨le_rfl, by linarith⟩ fun hb => ?_
        have := subLeDist_36 ⟨β₀.re - r / 2, τ⟩ β₀
        rw [mem_ball] at hb
        simp only [sub_sub_cancel_left, abs_neg] at this
        rw [abs_of_pos (by linarith)] at this
        linarith
      · refine hreg _ ⟨hx'.1, hx'.2.trans hx2⟩ fun hb => ?_
        have := subLeDist_37 ⟨x', β₀.im - r / 2⟩ β₀
        rw [mem_ball] at hb
        simp only [sub_sub_cancel_left, abs_neg] at this
        rw [abs_of_pos (by linarith)] at this
        linarith
    refine Equiv.ext fun v => ?_
    rw [((hJImpl k d n Q).2 u).2.2 _ _ _ v hadm, oneIdentity_437 _ (Finset.eq_empty_of_forall_notMem fun p hp => ?_)]
    · simpa using (hW (d + n) (Fin k) (Q.ε' u) v).2.1
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hb := hAllMemIcc p ⟨hp.1.1.le, hp.1.2.le.trans hx2⟩
      have := subLeDist_37 (Q.R'.y (Q.all u) p) β₀
      rw [mem_ball] at hb
      linarith [(abs_lt.1 (lt_of_le_of_lt this hb)).1, hp.2]
  have hsub : ∀ g ∈ intermediateFieldGt ({p | col p = t} : Finset (Fin (d + n + 2))), ∀ j z, P z →
      (dist (Q.S.Y (subalgebraMatrixInl (Q.ε' u) j g) (u.1.1, β₀.re - r / 2, β₀.im - r / 2)) z < ρ ↔
        dist (Q.S.Y j (u.1.1, β₀.re - r / 2, β₀.im - r / 2)) z < ρ) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨p, hp, rfl⟩ := hx
      intro j z hz
      rw [((hW (d + n) (Fin k) (Q.ε' u) j).2.2.2.1 p).1]
      refine distIff_2 hW hJImpl hP Q u hr0 hsep hreg valuationAlgebraMap_5 hAllMemIcc p ?_ j hz
      have hcp : col p = t := by simpa using hp
      apply hpts
      have := (hcol.2 p).2
      rwa [hcp] at this
    | one =>
      intro j z hz
      rw [(hW (d + n) (Fin k) (Q.ε' u) j).2.1]
    | mul x y _ _ hx hy =>
      intro j z hz
      rw [(((hW (d + n) (Fin k) (Q.ε' u) j).2.2.2.2 x).1 y).1, hy _ _ hz, hx _ _ hz]
    | inv x _ hx =>
      intro j z hz
      have e : subalgebraMatrixInl (Q.ε' u) (subalgebraMatrixInl (Q.ε' u) j x⁻¹) x = j := by
        rw [← (((hW (d + n) (Fin k) (Q.ε' u) j).2.2.2.2 x⁻¹).1 x).1, inv_mul_cancel,
          (hW (d + n) (Fin k) (Q.ε' u) j).2.1]
      have := hx (subalgebraMatrixInl (Q.ε' u) j x⁻¹) z hz
      rw [e] at this
      exact this.symm
  obtain ⟨-, idealInProof_6, hviImpl, hOneDivIdentity_3⟩ := (Q.point u i)
  obtain ⟨-, hPoint_10, hPoint_7, hPoint_9⟩ := (Q.point u i')
  have hAllEqBy : (Q.R'.y (Q.all u) (Q.m u i)).re ∈ Ioo (a t) (a (t + 1)) := by
    have := (hcol.2 (Q.m u i)).2
    rwa [hi] at this
  have hAllEqBy_2 : (Q.R'.y (Q.all u) (Q.m u i')).re ∈ Ioo (a t) (a (t + 1)) := by
    have := (hcol.2 (Q.m u i')).2
    rwa [hi'] at this
  obtain ⟨hTi, hbiImpl⟩ := hmarkImpl i hAllEqBy
  obtain ⟨ncardInProof_7, hCastLEEqLeIffValLeVal⟩ := hmarkImpl i' hAllEqBy_2
  have hv' : v = idealInProof_6 := by
    rw [hOneDivIdentity_3] at hvImpl
    simpa using hvImpl
  have hd' : subalgebraMatrixInl (Q.ε' u) v g = hPoint_10 := by
    rw [hPoint_9] at hd
    simpa using hd
  have hPi : P (u₀.2 i).2 := by
    have := h4 i (u.2.2.1 i).2.2
    rwa [hTi] at this
  have hValuationEqBy_17 : P (u₀.2 i').2 := by
    have := h4 i' (u.2.2.1 i').2.2
    rwa [ncardInProof_7] at this
  have r1 := distStrictBound_3 Q.S u.1.1 hk hr0 hP hsep hreg valuationAlgebraMap_5 hlowImpl hbiImpl hviImpl hPi
    ((hsnd i).trans_le hENNRealIdentity_6)
  have r2 := distStrictBound_3 Q.S u.1.1 hk hr0 hP hsep hreg valuationAlgebraMap_5 hlowImpl hCastLEEqLeIffValLeVal hPoint_7 hValuationEqBy_17
    ((hsnd i').trans_le hENNRealIdentity_6)
  have addBound := (hsub g hg idealInProof_6 _ hPi).2 r1
  rw [← hv', hd'] at addBound
  have hz : (u₀.2 i).2 = (u₀.2 i').2 := by
    by_contra hNeInProof
    have h5 := hsep _ _ hPi hValuationEqBy_17 hNeInProof
    have h6Impl := dist_triangle_left (u₀.2 i).2 (u₀.2 i').2 (Q.S.Y hPoint_10 (u.1.1, β₀.re - r / 2, β₀.im - r / 2))
    linarith
  exact Prod.ext (hTi.trans ncardInProof_7.symm) hz

theorem curvesCondition_20 : CurvesCondition_11 := by
  intro fieldEqCorollaries _ hJImpl _ k d n Q u₀ L a β hFinrankBoundBound
  obtain ⟨hCutEqMin, hptImpl⟩ := hFinrankBoundBound
  obtain ⟨δ, hδ, hAddStrictBound_2⟩ := existsMatrix_18 hCutEqMin.2.1
  refine ⟨_, (eventually_all_finset (Finset.range L)).2 fun t ht =>
    colIdentity_19 fieldEqCorollaries hJImpl Q hCutEqMin hptImpl hδ hAddStrictBound_2 (Finset.mem_range.1 ht), ?_⟩
  intro u hu col t i i' hcol hi hi' v hvImpl g hg hd
  have ht : t < L := hi ▸ (hcol.2 (Q.m u i)).1
  exact hu t (Finset.mem_range.2 ht) u rfl col i i' hcol hi hi' v hvImpl g hg hd

end Arithmetic.MilnorWood.MarkedCurves.InjectiveElimCondition

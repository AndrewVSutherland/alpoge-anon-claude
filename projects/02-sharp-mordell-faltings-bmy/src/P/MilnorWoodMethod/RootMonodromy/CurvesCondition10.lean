import P.MilnorWoodMethod.RootMonodromy.Curves

open Set Filter Topology Metric Equiv Arithmetic.MilnorWood.Order Arithmetic.MilnorWood.TranspositionSystems Arithmetic.MilnorWood.RootMonodromy

namespace Arithmetic.MilnorWood.MarkedCurves.InjectiveElimCondition

variable {k d n : ℕ}

private theorem subBound_32 {S : Set ℝ} (hS : S.Finite) (c : ℝ) :
    ∃ δ > 0, ∀ s ∈ S, s ≠ c → δ ≤ |s - c| := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hS.subset (sdiff_subset (t := {c}))).isClosed.isOpen_compl c
    (fun hc => hc.2 rfl)
  refine ⟨δ, hδ, fun s hs hscImpl => ?_⟩
  by_contra hlt
  exact hball (show s ∈ ball c δ by rw [mem_ball, Real.dist_eq]; exact lt_of_not_ge hlt) ⟨hs, hscImpl⟩

private theorem insertEqGen {D : ℕ} {P : Finset (Fin D)} {i : Fin D} (hP : ∀ j ∈ P, j < i) :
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

private theorem mulIdentity_613 (cardEqPos : ForAllDataGenCondition) {D : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    {ε ε' : Fin (D + 2) → Sym2 V} {g g' h h' : Order.DualNumberInProof (D + 2)} (hg : ∀ v, subalgebraMatrixInl ε' v g' = subalgebraMatrixInl ε v g)
    (hh : ∀ v, subalgebraMatrixInl ε' v h' = subalgebraMatrixInl ε v h) (v : V) : subalgebraMatrixInl ε' v (g'⁻¹ * h') = subalgebraMatrixInl ε v (g⁻¹ * h) := by
  have mul : ∀ (e : Fin (D + 2) → Sym2 V) w g h, subalgebraMatrixInl e w (g * h) = subalgebraMatrixInl e (subalgebraMatrixInl e w g) h :=
    fun e w g h => (((cardEqPos D V e w).2.2.2.2 g).1 h).1
  have one : ∀ (e : Fin (D + 2) → Sym2 V) w, subalgebraMatrixInl e w 1 = w := fun e w => (cardEqPos D V e w).2.1
  have inj : ∀ x y, subalgebraMatrixInl ε x g = subalgebraMatrixInl ε y g → x = y := by
    intro x y hxy
    have hx : subalgebraMatrixInl ε (subalgebraMatrixInl ε x g) g⁻¹ = x := by rw [← mul, mul_inv_cancel, one]
    have hy : subalgebraMatrixInl ε (subalgebraMatrixInl ε y g) g⁻¹ = y := by rw [← mul, mul_inv_cancel, one]
    rw [← hx, ← hy, hxy]
  have key : subalgebraMatrixInl ε' v g'⁻¹ = subalgebraMatrixInl ε v g⁻¹ := by
    apply inj
    have e1 : subalgebraMatrixInl ε (subalgebraMatrixInl ε' v g'⁻¹) g = v := by rw [← hg, ← mul, inv_mul_cancel, one]
    have e2 : subalgebraMatrixInl ε (subalgebraMatrixInl ε v g⁻¹) g = v := by rw [← mul, inv_mul_cancel, one]
    rw [e1, e2]
  rw [mul, mul, hh, key]

open Classical in
private theorem allIdentity_4 (cross : FrameIccCondition) (edges : ContinuousAllCondition) (Q : AllAllEqColData k d n)
    (u : AtTopMeasureCondition k (d + 2) n) {a b h : ℝ} (hadm : IntegralIdentityLogCondition u.1.1 a b h)
    (hbdImpl : ∀ p, (Q.R'.y (Q.all u) p).re ≠ a ∧ (Q.R'.y (Q.all u) p).re ≠ b ∧ (Q.R'.y (Q.all u) p).im ≠ h) :
    ∀ᶠ u' in 𝓝 u, ∀ v, subalgebraMatrixInl (Q.ε' u') v (Q.R'.K (Q.all u) (Q.all u')
      (cardLeAdd {p | (Q.R'.y (Q.all u) p).re ∈ Ioo a b ∧ (Q.R'.y (Q.all u) p).im < h})) =
      subalgebraMatrixInl (Q.ε' u) v (cardLeAdd {p | (Q.R'.y (Q.all u) p).re ∈ Ioo a b ∧ (Q.R'.y (Q.all u) p).im < h}) := by
  have hallImpl : Continuous Q.all := (edges k d n Q).1
  have edgeInProof_7 := fun w => ((edges k d n Q).2 w).2.2
  set out : Set ℂ := {T | T.re < a} ∪ {T | b < T.re} ∪ {T | h < T.im} with hout
  set P : Finset (Fin (d + n + 2)) := {p | (Q.R'.y (Q.all u) p).re ∈ Ioo a b ∧ (Q.R'.y (Q.all u) p).im < h}
    with hP
  have hoff : ∀ j, j ∉ P → Q.R'.y (Q.all u) j ∈ out := by
    intro j hj
    obtain ⟨ha, hb, hh⟩ := hbdImpl j
    simp only [hP, Finset.mem_filter, Finset.mem_univ, true_and, mem_Ioo, not_and, not_lt] at hj
    simp only [hout, mem_union, mem_ofPred_eq]
    by_cases h1 : (Q.R'.y (Q.all u) j).re < a
    · exact Or.inl (Or.inl h1)
    by_cases h2 : b < (Q.R'.y (Q.all u) j).re
    · exact Or.inl (Or.inr h2)
    have hinImpl : a < (Q.R'.y (Q.all u) j).re ∧ (Q.R'.y (Q.all u) j).re < b :=
      ⟨lt_of_le_of_ne (not_lt.1 h1) (Ne.symm ha), lt_of_le_of_ne (not_lt.1 h2) hb⟩
    exact Or.inr (lt_of_le_of_ne (hj hinImpl) (Ne.symm hh))
  have hbo : IsOpen {T : ℂ | T.re ∈ Ioo a b ∧ T.im < h} :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_lt Complex.continuous_im continuous_const)
  have hIsOpenIdentity : IsOpen out :=
    ((isOpen_lt Complex.continuous_re continuous_const).union
      (isOpen_lt continuous_const Complex.continuous_re)).union
      (isOpen_lt continuous_const Complex.continuous_im)
  have hdisj : ∀ T ∈ out, ¬(T.re ∈ Ioo a b ∧ T.im < h) := by
    intro T hT hT'
    simp only [hout, mem_ofPred_eq, mem_union, mem_Ioo] at hT hT'
    rcases hT with (hT | hT) | hT <;> linarith [hT'.1.1, hT'.1.2, hT'.2]
  have ht : ∀ p, Tendsto (fun w : AtTopMeasureCondition k (d + 2) n => Q.R'.y (Q.all w) (Q.R'.π (Q.all u) (Q.all w) p)) (𝓝 u)
      (𝓝 (Q.R'.y (Q.all u) p)) := fun p => (Q.R'.isOpenMemTarget (Q.all u) p).comp (hallImpl.tendsto u)
  have E1Impl : ∀ᶠ w in 𝓝 u, ∀ p, (p ∈ P → Q.R'.y (Q.all w) (Q.R'.π (Q.all u) (Q.all w) p) ∈
      {T : ℂ | T.re ∈ Ioo a b ∧ T.im < h}) ∧
      (p ∉ P → Q.R'.y (Q.all w) (Q.R'.π (Q.all u) (Q.all w) p) ∈ out) := by
    refine eventually_all.2 fun p => Eventually.and ?_ ?_
    · by_cases hp : p ∈ P
      · have hp' : Q.R'.y (Q.all u) p ∈ {T : ℂ | T.re ∈ Ioo a b ∧ T.im < h} := by
          simpa [hP] using hp
        exact ((ht p).eventually_mem (hbo.mem_nhds hp')).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' hp
    · by_cases hp : p ∈ P
      · exact Eventually.of_forall fun _ h' => absurd hp h'
      · exact ((ht p).eventually_mem (hIsOpenIdentity.mem_nhds (hoff p hp))).mono fun _ h' _ => h'
  have E2 : ∀ᶠ w in 𝓝 u, ∀ p q, (Q.R'.y (Q.all u) q).re < (Q.R'.y (Q.all u) p).re →
      (Q.R'.y (Q.all w) (Q.R'.π (Q.all u) (Q.all w) q)).re <
        (Q.R'.y (Q.all w) (Q.R'.π (Q.all u) (Q.all w) p)).re := by
    refine eventually_all.2 fun p => eventually_all.2 fun q => ?_
    by_cases hpq : (Q.R'.y (Q.all u) q).re < (Q.R'.y (Q.all u) p).re
    · exact (((Complex.continuous_re.tendsto _).comp (ht q)).eventually_lt
        ((Complex.continuous_re.tendsto _).comp (ht p)) hpq).mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ h' => absurd h' hpq
  have hcont : Continuous fun w : AtTopMeasureCondition k (d + 2) n => w.1.1 := continuous_fst.comp continuous_subtype_val
  have E3 := (hcont.tendsto u).eventually ((cross k (d + 2) Q.S u.1.1 a b h Q.pos hadm).2.2)
  filter_upwards [E1Impl, E2, E3] with w h1 h2 h3 v
  have hat : ({p | (Q.R'.y (Q.all w) p).re ∈ Ioo a b ∧ (Q.R'.y (Q.all w) p).im < h} : Finset _) =
      P.map (Q.R'.π (Q.all u) (Q.all w)).toEmbedding := by
    ext j
    rw [Finset.mem_map_equiv]
    have hj : j = Q.R'.π (Q.all u) (Q.all w) ((Q.R'.π (Q.all u) (Q.all w)).symm j) :=
      (Equiv.apply_symm_apply _ j).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hw
      by_contra hp
      have hSigmaIdentity_2 := (h1 _).2 hp
      rw [← hj] at hSigmaIdentity_2
      exact hdisj _ hSigmaIdentity_2 hw
    · intro hp
      have := (h1 _).1 hp
      rwa [← hj] at this
  have hlowImpl : Q.R'.K (Q.all u) (Q.all w) (cardLeAdd P) =
      cardLeAdd (P.map (Q.R'.π (Q.all u) (Q.all w)).toEmbedding) := by
    refine Q.R'.low _ _ P fun p hp q hq hqp => (Q.R'.sorted (Q.all w)).lt_iff_lt.1 ?_
    refine Prod.Lex.toLex_lt_toLex.2 (Or.inl (h2 p q ?_))
    have hlex := (Q.R'.sorted (Q.all u)).lt_iff_lt.2 hqp
    rcases Prod.Lex.toLex_lt_toLex.1 hlex with hreImpl | ⟨hreImpl, himImpl⟩
    · exact hreImpl
    · exfalso
      apply hq
      simp only [hP, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simp only at hreImpl himImpl
      exact ⟨hreImpl ▸ hp.1, lt_trans himImpl hp.2⟩
  calc subalgebraMatrixInl (Q.ε' w) v (Q.R'.K (Q.all u) (Q.all w) (cardLeAdd P))
      = subalgebraMatrixInl (Q.ε' w) v (cardLeAdd {p | (Q.R'.y (Q.all w) p).re ∈ Ioo a b ∧ (Q.R'.y (Q.all w) p).im < h}) := by
        rw [hlowImpl, hat]
    _ = Q.S.M w.1.1 a b h v := (edgeInProof_7 w a b h v h3.1).symm
    _ = Q.S.M u.1.1 a b h v := by rw [h3.2]
    _ = subalgebraMatrixInl (Q.ε' u) v (cardLeAdd P) := edgeInProof_7 u a b h v hadm

private theorem allEqGen (cardEqPos : ForAllDataGenCondition) (finsuppEqAdd : TopBotFinrankBoundBotData) (cross : FrameIccCondition) (edges : ContinuousAllCondition)
    (Q : AllAllEqColData k d n) (u : AtTopMeasureCondition k (d + 2) n) (i : Fin (d + n + 2)) :
    ∀ᶠ u' in 𝓝 u, ∀ v, subalgebraMatrixInl (Q.ε' u') v (Q.R'.K (Q.all u) (Q.all u') (gen i)) = subalgebraMatrixInl (Q.ε' u) v (gen i) := by
  classical
  set y := Q.R'.y (Q.all u) with hy
  set Z : Set ℂ := {T | ¬(u.1.1.F T).Separable} ∪ range y with spaceInProof_38
  have hZImpl : Z.Finite := (((finsuppEqAdd k (d + 2) Q.pos).2.2 u.1.1).2.1).union (finite_range y)
  have hyZ : ∀ j, y j ∈ Z := fun j => Or.inr ⟨j, rfl⟩
  have hinj : Function.Injective y := fun j j' e =>
    (Q.R'.sorted (Q.all u)).injective (by simp only [hy] at e; simp only [e])
  set c := (y i).re with hc
  set e := (y i).im with he
  obtain ⟨δ, hδ, hMatrixBound⟩ := subBound_32 (hZImpl.image Complex.re) c
  obtain ⟨η, hη, hMatrixBound_10⟩ := subBound_32 (hZImpl.image Complex.im) e
  have hcol : ∀ T ∈ Z, T.re ∈ Icc (c - δ / 2) (c + δ / 2) → T.re = c := by
    intro T hT hab
    by_contra hNeInProof
    have h1 := hMatrixBound T.re ⟨T, hT, rfl⟩ hNeInProof
    have h2 : |T.re - c| ≤ δ / 2 := abs_sub_le_iff.2 ⟨by linarith [hab.2], by linarith [hab.1]⟩
    linarith
  have mulLeAdd : ∀ T ∈ Z, |T.im - e| < η → T.im = e := by
    intro T hT hlt
    by_contra hNeInProof
    have := hMatrixBound_10 T.im ⟨T, hT, rfl⟩ hNeInProof
    linarith
  have hadm : ∀ h, |h - e| < η → h ≠ e → IntegralIdentityLogCondition u.1.1 (c - δ / 2) (c + δ / 2) h := by
    intro h hh hNeInProof
    refine ⟨by linarith, fun t => ⟨?_, ?_⟩, fun x _ => ?_⟩
    · by_contra hT
      have := hcol ⟨c - δ / 2, t⟩ (Or.inl hT) ⟨le_rfl, by linarith⟩
      simp only at this
      linarith
    · by_contra hT
      have := hcol ⟨c + δ / 2, t⟩ (Or.inl hT) ⟨by linarith, le_rfl⟩
      simp only at this
      linarith
    · by_contra hT
      exact hNeInProof (mulLeAdd ⟨x, h⟩ (Or.inl hT) hh)
  have hbdImpl : ∀ h, |h - e| < η → h ≠ e → ∀ p, (y p).re ≠ c - δ / 2 ∧ (y p).re ≠ c + δ / 2 ∧ (y p).im ≠ h := by
    intro h hh hNeInProof p
    refine ⟨fun hp => ?_, fun hp => ?_, fun hp => hNeInProof ?_⟩
    · have := hcol _ (hyZ p) (by rw [hp]; exact ⟨le_rfl, by linarith⟩)
      linarith
    · have := hcol _ (hyZ p) (by rw [hp]; exact ⟨by linarith, le_rfl⟩)
      linarith
    · rw [← hp]
      exact mulLeAdd _ (hyZ p) (by rw [hp]; exact hh)
  have h0 : |e - η / 2 - e| < η := by
    rw [show e - η / 2 - e = -(η / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith
  have h1 : |e + η / 2 - e| < η := by
    rw [show e + η / 2 - e = η / 2 by ring, abs_of_pos (by linarith)]; linarith
  have hreImpl : ∀ j, (y j).re ∈ Ioo (c - δ / 2) (c + δ / 2) → (y j).re = c :=
    fun j hj => hcol _ (hyZ j) (Ioo_subset_Icc_self hj)
  have hlt : ∀ j ∈ ({p | (y p).re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ (y p).im < e - η / 2} : Finset (Fin (d + n + 2))), j < i := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    apply (Q.R'.sorted (Q.all u)).lt_iff_lt.1
    exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨hreImpl j hj.1, by simp only; linarith [hj.2]⟩)
  have hinsImpl : ({p | (y p).re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ (y p).im < e + η / 2} : Finset (Fin (d + n + 2))) =
      insert i ({p | (y p).re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ (y p).im < e - η / 2} : Finset (Fin (d + n + 2))) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hj, hj1⟩
      by_cases hji : (y j).im = e
      · exact Or.inl (hinj (Complex.ext (hreImpl j hj) hji))
      · refine Or.inr ⟨hj, ?_⟩
        by_contra hgeImpl
        exact hji (mulLeAdd _ (hyZ j) (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩))
    · rintro (rfl | ⟨hj, hj0⟩)
      · exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
      · exact ⟨hj, by linarith⟩
  have hgen : gen i = (cardLeAdd ({p | (y p).re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ (y p).im < e - η / 2} : Finset (Fin (d + n + 2))))⁻¹ *
      cardLeAdd ({p | (y p).re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ (y p).im < e + η / 2} : Finset (Fin (d + n + 2))) := by
    rw [hinsImpl, insertEqGen hlt, inv_mul_cancel_left]
  have A0Impl := allIdentity_4 cross edges Q u (hadm _ h0 (by linarith)) (hbdImpl _ h0 (by linarith))
  have A1 := allIdentity_4 cross edges Q u (hadm _ h1 (by linarith)) (hbdImpl _ h1 (by linarith))
  filter_upwards [A0Impl, A1] with w g0Impl g1 v
  rw [hgen, map_mul, map_inv]
  convert mulIdentity_613 cardEqPos g0Impl g1 v using 4

private theorem genNeOrder (cardEqPos : ForAllDataGenCondition) {D : ℕ} (i : Fin (D + 2)) : gen i ≠ (1 : Order.DualNumberInProof (D + 2)) := by
  intro h
  have L := cardEqPos D (Fin 2) (fun _ => s(0, 1)) 0
  have h1 := (L.2.2.2.1 i).1
  rw [h, L.2.1] at h1
  simp [TranspositionSystems.matrixGeneralLinearGroup] at h1

private theorem genNeOne (cardEqPos : ForAllDataGenCondition) {D : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    {ε : Fin (D + 2) → Sym2 V} {q : Fin (D + 2)} {v w : V} (c : Order.DualNumberInProof (D + 2)) (hq : ε q = s(w, w))
    (hc : subalgebraMatrixInl ε v c⁻¹ = w) : endInProof_2 ε v (c⁻¹ * gen q * c) ≠ 1 := by
  have hMulIdentity_376 : ∀ x g h, subalgebraMatrixInl ε x (g * h) = subalgebraMatrixInl ε (subalgebraMatrixInl ε x g) h ∧ endInProof_2 ε x (g * h) = endInProof_2 ε x g * endInProof_2 ε (subalgebraMatrixInl ε x g) h :=
    fun x g h => ((cardEqPos D V ε x).2.2.2.2 g).1 h
  have hw := (cardEqPos D V ε w).2.2.2.1 q
  have hDLtQ : subalgebraMatrixInl ε w (gen q) = w := by rw [hw.1, hq]; simp [TranspositionSystems.matrixGeneralLinearGroup]
  have hlq : endInProof_2 ε w (gen q) = gen q := by rw [hw.2, hq]; simp
  have honeImpl : endInProof_2 ε v c⁻¹ * endInProof_2 ε w c = 1 := by
    have := (hMulIdentity_376 v c⁻¹ c).2
    rw [inv_mul_cancel, (cardEqPos D V ε v).2.2.1, hc] at this
    exact this.symm
  have hinv : endInProof_2 ε w c = (endInProof_2 ε v c⁻¹)⁻¹ := eq_inv_of_mul_eq_one_right honeImpl
  intro h
  rw [(hMulIdentity_376 v _ c).2, (hMulIdentity_376 v c⁻¹ (gen q)).2, (hMulIdentity_376 v c⁻¹ (gen q)).1, hc, hDLtQ, hlq, hinv] at h
  apply genNeOrder cardEqPos q
  have h' := congrArg (fun t => (endInProof_2 ε v c⁻¹)⁻¹ * t * endInProof_2 ε v c⁻¹) h
  simpa [mul_assoc] using h'

private theorem allIdentity_5 (edges : ContinuousAllCondition) (Q : AllAllEqColData k d n) (u : AtTopMeasureCondition k (d + 2) n)
    (i : Fin n) : ∀ᶠ u' in 𝓝 u, Q.R'.π (Q.all u) (Q.all u') (Q.m u i) = Q.m u' i := by
  have hallImpl : Continuous Q.all := (edges k d n Q).1
  have hptImpl : Continuous fun u' : AtTopMeasureCondition k (d + 2) n => (u'.1.2 i).1 :=
    ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)).fst
  have hinj : Function.Injective (Q.R'.y (Q.all u)) := fun j j' e =>
    (Q.R'.sorted (Q.all u)).injective (by simp only [e])
  have hAlgebraMapEqBy_5 : ∀ q, q ≠ Q.m u i → ∀ᶠ u' in 𝓝 u,
      Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q) ≠ (u'.1.2 i).1 := by
    intro q hq
    have t1 := (Q.R'.isOpenMemTarget (Q.all u) q).comp (hallImpl.tendsto u)
    have t2 := hptImpl.tendsto u
    have hNeInProof : Q.R'.y (Q.all u) q ≠ (u.1.2 i).1 := by
      rw [← (Q.point u i).1]
      exact fun e => hq (hinj e)
    exact (t1.prodMk_nhds t2).eventually
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds (show (_, _) ∈ {x : ℂ × ℂ | x.1 ≠ x.2} from hNeInProof))
  have logHeightLeFinrank : ∀ᶠ u' in 𝓝 u, ∀ q, q ≠ Q.m u i →
      Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q) ≠ (u'.1.2 i).1 := by
    refine eventually_all.2 fun q => ?_
    by_cases hq : q = Q.m u i
    · exact Eventually.of_forall fun _ h => absurd hq h
    · exact (hAlgebraMapEqBy_5 q hq).mono fun _ h _ => h
  filter_upwards [logHeightLeFinrank] with u' hu'
  by_contra hNeInProof
  have hq : (Q.R'.π (Q.all u) (Q.all u')).symm (Q.m u' i) ≠ Q.m u i := by
    intro e
    apply hNeInProof
    rw [← e, Equiv.apply_symm_apply]
  apply hu' _ hq
  rw [Equiv.apply_symm_apply]
  exact (Q.point u' i).1

private theorem tendstoConditionEqV (vertex : FrameUnivCondition) (edges : ContinuousAllCondition) (Q : AllAllEqColData k d n)
    (u : AtTopMeasureCondition k (d + 2) n) (i : Fin n) (v : Fin k) (hvImpl : TendstoCondition Q.S u.1.1 (u.1.2 i) v) :
    ∀ᶠ u' in 𝓝 u, ∀ v', TendstoCondition Q.S u'.1.1 (u'.1.2 i) v' →
      subalgebraMatrixInl (Q.ε' u') v' (cardLeAdd {q | Q.R'.π (Q.all u) (Q.all u') (Q.m u i) < q ∧
        (Q.R'.π (Q.all u) (Q.all u'))⁻¹ q < Q.m u i}) = v := by
  have hallImpl : Continuous Q.all := (edges k d n Q).1
  set p := Q.m u i with hp
  set y := Q.R'.y (Q.all u) with hy
  set T := (u.1.2 i).1 with hT
  have hyp : y p = T := (Q.point u i).1
  have hinj : Function.Injective y := fun q q' e =>
    (Q.R'.sorted (Q.all u)).injective (by simp only [hy] at e; simp only [e])
  have hV := (vertex k (d + 2) Q.S u.1.1 Q.pos (u.1.2 i) (u.2.2.1 i)).2 v hvImpl
  have hright : ∀ᶠ b in 𝓝[>] T.re, ∀ q, T.re < (y q).re → b < (y q).re := by
    refine eventually_all.2 fun q => ?_
    by_cases hq : T.re < (y q).re
    · exact (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hq)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => absurd h hq
  obtain ⟨b, ⟨hbV, hbrImpl⟩, hEqInProof_35⟩ := ((hV.and hright).and self_mem_nhdsWithin).exists
  have hEqInProof_35 : T.re < b := hEqInProof_35
  have hf : Continuous fun u' : AtTopMeasureCondition k (d + 2) n => (u'.1.1, u'.1.2 i) :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val))
  have MvPolynomialCardCondition_5 := (hf.tendsto u).eventually hbV
  have ht : ∀ q, Tendsto (fun u' : AtTopMeasureCondition k (d + 2) n => Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)) (𝓝 u)
      (𝓝 (y q)) := fun q => (Q.R'.isOpenMemTarget (Q.all u) q).comp (hallImpl.tendsto u)
  have hreImpl : ∀ q, Tendsto (fun u' : AtTopMeasureCondition k (d + 2) n => (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)).re)
      (𝓝 u) (𝓝 (y q).re) := fun q => (Complex.continuous_re.tendsto _).comp (ht q)
  have himImpl : ∀ q, Tendsto (fun u' : AtTopMeasureCondition k (d + 2) n => (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)).im)
      (𝓝 u) (𝓝 (y q).im) := fun q => (Complex.continuous_im.tendsto _).comp (ht q)
  have E1Impl : ∀ᶠ u' in 𝓝 u, ∀ q q', (y q).re < (y q').re →
      (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)).re <
        (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q')).re := by
    refine eventually_all.2 fun q => eventually_all.2 fun q' => ?_
    by_cases h : (y q).re < (y q').re
    · exact ((hreImpl q).eventually_lt (hreImpl q') h).mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ h' => absurd h' h
  have E2 : ∀ᶠ u' in 𝓝 u, ∀ q q', (y q).im < (y q').im →
      (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)).im <
        (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q')).im := by
    refine eventually_all.2 fun q => eventually_all.2 fun q' => ?_
    by_cases h : (y q).im < (y q').im
    · exact ((himImpl q).eventually_lt (himImpl q') h).mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ h' => absurd h' h
  have E3 : ∀ᶠ u' in 𝓝 u, ∀ q, ((y q).re < b → (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)).re < b) ∧
      (b < (y q).re → b < (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)).re) := by
    refine eventually_all.2 fun q => Eventually.and ?_ ?_
    · by_cases h : (y q).re < b
      · exact ((hreImpl q).eventually (eventually_lt_nhds h)).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' h
    · by_cases h : b < (y q).re
      · exact ((hreImpl q).eventually (eventually_gt_nhds h)).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' h
  filter_upwards [allIdentity_5 edges Q u i, E1Impl, E2, E3, MvPolynomialCardCondition_5] with u' h0 h1 h2 h3 hw v' hv'
  set π := Q.R'.π (Q.all u) (Q.all u') with hπ
  set y' := Q.R'.y (Q.all u') with hy'
  set T' := (u'.1.2 i).1 with hT'
  have hyp' : y' (π p) = T' := by rw [h0]; exact (Q.point u' i).1
  have hB := hw (u'.2.2.1 i) v' hv'
  have hHleft : ∀ᶠ b' in 𝓝[>] T'.re, ∀ q, T'.re < (y' q).re → b' < (y' q).re := by
    refine eventually_all.2 fun q => ?_
    by_cases hq : T'.re < (y' q).re
    · exact (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hq)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => absurd h hq
  obtain ⟨b', ⟨⟨hadm, hM⟩, hPowEqBy_123⟩, hEdges_2⟩ := ((hB.and hHleft).and self_mem_nhdsWithin).exists
  have hEdges_2 : T'.re < b' := hEdges_2
  have key := ((edges k d n Q).2 u').2.2 b' b T'.im v' hadm
  refine Eq.trans ?_ (key.symm.trans hM)
  congr 2
  ext q
  obtain ⟨q0, rfl⟩ := π.surjective q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_Ioo]
  rw [show π⁻¹ (π q0) = q0 from by simp, ← hy']
  have hToLexIff : ∀ a c, a < c ↔ toLex ((y a).re, (y a).im) < toLex ((y c).re, (y c).im) :=
    fun a c => ((Q.R'.sorted (Q.all u)).lt_iff_lt).symm
  have hToLexIff_2 : ∀ a c, a < c ↔ toLex ((y' a).re, (y' a).im) < toLex ((y' c).re, (y' c).im) :=
    fun a c => ((Q.R'.sorted (Q.all u')).lt_iff_lt).symm
  rw [hToLexIff_2 (π p), hToLexIff q0 p, Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex, hyp', hyp]
  simp only
  have a1 := h1 q0 p
  have a2 := h1 p q0
  have a3 := h2 q0 p
  have a4Impl := h2 p q0
  have ackBound_2 := h3 q0
  rw [hyp', hyp] at a1 a2 a3 a4Impl
  rcases lt_trichotomy (y q0).re T.re with hr | hr | hr
  · have := a1 hr
    constructor
    · rintro ⟨h | h, _⟩ <;> [linarith; linarith [h.1]]
    · rintro ⟨⟨hb1, _⟩, _⟩
      linarith
  · rcases lt_trichotomy (y q0).im T.im with hi | hi | hi
    · have hA := a3 hi
      have hAb := ackBound_2.1 (by linarith)
      constructor
      · rintro ⟨h | h, _⟩
        · exact ⟨⟨hPowEqBy_123 _ h, hAb⟩, hA⟩
        · linarith [h.2]
      · rintro ⟨⟨hb1, _⟩, _⟩
        exact ⟨Or.inl (by linarith), Or.inr ⟨hr, hi⟩⟩
    · have e : q0 = p := hinj (by rw [hyp]; exact Complex.ext hr hi)
      subst e
      constructor
      · rintro ⟨_, h | h⟩
        · simp [hyp] at h
        · simp [hyp] at h
      · rintro ⟨⟨hb1, _⟩, _⟩
        rw [hyp'] at hb1
        linarith
    · have hA := a4Impl hi
      constructor
      · rintro ⟨_, h | h⟩
        · linarith
        · linarith [h.2]
      · rintro ⟨_, h⟩
        linarith
  · have hA := ackBound_2.2 (hbrImpl q0 hr)
    constructor
    · rintro ⟨_, h | h⟩
      · linarith
      · linarith [h.1]
    · rintro ⟨⟨_, hb2⟩, _⟩
      linarith

private theorem allNeOne (cardEqPos : ForAllDataGenCondition) (vertex : FrameUnivCondition) (edges : ContinuousAllCondition)
    (Q : AllAllEqColData k d n) (u : AtTopMeasureCondition k (d + 2) n) (i : Fin n) (v : Fin k) (hvImpl : TendstoCondition Q.S u.1.1 (u.1.2 i) v) :
    ∀ᶠ u' in 𝓝 u, endInProof_2 (Q.ε' u') v (Q.R'.K (Q.all u) (Q.all u') (gen (Q.m u i))) ≠ 1 := by
  filter_upwards [allIdentity_5 edges Q u i, tendstoConditionEqV vertex edges Q u i v hvImpl]
    with u' hπ hab
  obtain ⟨v', hv', he⟩ := (Q.point u' i).2
  rw [Q.R'.lift (Q.all u) (Q.all u') (Q.m u i)]
  refine genNeOne cardEqPos _ (w := v') (by rw [hπ]; exact he) ?_
  have L := cardEqPos (d + n) (Fin k) (Q.ε' u') v'
  rw [← hab v' hv', ← ((L.2.2.2.2 _).1 _).1, mul_inv_cancel, L.2.1]

private theorem nullConditionAll (fieldEqCorollaries : CurvesImpl) (filterTop_3 : TranspositionSystemsProof.EraseEraseData) (vertex : FrameUnivCondition)
    (edges : ContinuousAllCondition) (Q : AllAllEqColData k d n) (u : AtTopMeasureCondition k (d + 2) n) :
    ∀ᶠ u' in 𝓝 u, NullCondition (Q.R'.K (Q.all u) (Q.all u')) (Q.ε' u) (Q.ε' u') := by
  have cardEqPos := fieldEqCorollaries.orderFilter.cardEqPos
  have hVIdentity : ∀ᶠ u' in 𝓝 u, ∀ i v, subalgebraMatrixInl (Q.ε' u') v (Q.R'.K (Q.all u) (Q.all u') (gen i)) =
      subalgebraMatrixInl (Q.ε' u) v (gen i) :=
    eventually_all.2 fun i => allEqGen cardEqPos fieldEqCorollaries.nestedInProof_2 fieldEqCorollaries.nestedInProof_10 edges Q u i
  have hmonomial : ∀ᶠ u' in 𝓝 u, ∀ p, (Q.ε' u p).IsDiag → ∀ v ∈ Q.ε' u p,
      endInProof_2 (Q.ε' u') v (Q.R'.K (Q.all u) (Q.all u') (gen p)) ≠ 1 := by
    refine eventually_all.2 fun p => ?_
    by_cases hp : p ∈ range (Q.m u)
    · obtain ⟨i, rfl⟩ := hp
      obtain ⟨v0, hv0Impl, he⟩ := (Q.point u i).2
      filter_upwards [allNeOne cardEqPos vertex edges Q u i v0 hv0Impl] with u' hu' _ v hvImpl
      rw [he, Sym2.mem_iff, or_self] at hvImpl
      rw [hvImpl]
      exact hu'
    · refine Eventually.of_forall fun _ hd => absurd ((Q.cover u p).1 fun hj => ?_) hp
      obtain ⟨i, rfl⟩ := hj
      rw [((Q.extend u).1 i).1] at hd
      exact ((Q.extend u).1 i).2 hd
  filter_upwards [hVIdentity, hmonomial] with u' h1 h2
  refine filterTop_3.eraseInProof_3 (d + n) (Fin k) (Q.ε' u) _ _ (Q.ε' u') (Q.R'.lift _ _) (fun v i => ?_) h2
  rw [h1 i v, ((cardEqPos (d + n) (Fin k) (Q.ε' u) v).2.2.2.1 i).1]

private theorem nullCondition_13 (carry : PrimeDepCondition_2) (Q : AllAllEqColData k d n)
    (isOpenMemTarget : ∀ u, ∀ᶠ u' in 𝓝 u, NullCondition (Q.R'.K (Q.all u) (Q.all u')) (Q.ε' u) (Q.ε' u'))
    (x : ℝ → AtTopMeasureCondition k (d + 2) n) (φ : MulAut (Order.DualNumberInProof (d + n + 2))) (hx : Continuous x)
    (hφ : OpensDifferentiableAtToMulData Q.R'.K (Q.all ∘ x) φ) : NullCondition φ (Q.ε' (x 0)) (Q.ε' (x (2 * Real.pi))) := by
  obtain ⟨f, hf, rEqZero, hf2⟩ := hφ
  have L := carry (d + n) (Fin k)
  have valuationIff_2 : ∀ θ, ∀ᶠ θ' in 𝓝 θ, f θ' = Q.R'.K (Q.all (x θ)) (Q.all (x θ')) * f θ ∧
      NullCondition (Q.R'.K (Q.all (x θ)) (Q.all (x θ'))) (Q.ε' (x θ)) (Q.ε' (x θ')) := fun θ =>
    (hf θ).and ((hx.tendsto θ).eventually (isOpenMemTarget (x θ)))
  set A := {θ : ℝ | NullCondition (f θ) (Q.ε' (x 0)) (Q.ε' (x θ))} with hA
  have hopen : IsOpen A := isOpen_iff_mem_nhds.2 fun θ hθ => by
    filter_upwards [valuationIff_2 θ] with θ' ⟨h1, h2⟩
    show NullCondition _ _ _
    rw [h1]
    exact ((L _).2.1 _ _ hθ).2.1 _ _ h2
  have hclosed : IsClosed A := isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun θ hθ => by
    filter_upwards [valuationIff_2 θ] with θ' ⟨h1, h2⟩ hIcoMembership
    apply hθ
    have h3 := ((L _).2.1 _ _ h2).1
    have h4 := ((L _).2.1 _ _ hIcoMembership).2.1 _ _ h3
    show NullCondition _ _ _
    rwa [h1, inv_mul_cancel_left] at h4)
  have h0 : (0 : ℝ) ∈ A := by
    show NullCondition _ _ _
    rw [rEqZero]
    exact (L _).1
  have h2π : 2 * Real.pi ∈ A := (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, h0⟩).symm ▸ mem_univ _
  rw [← hf2]
  exact h2π

theorem curvesCondition_26 : CurvesCondition_6 := by
  intro fieldEqCorollaries filterTop_3 vertex edges k d n Q
  have isOpenMemTarget := fun u => nullConditionAll fieldEqCorollaries filterTop_3 vertex edges Q u
  exact ⟨isOpenMemTarget, nullCondition_13 fieldEqCorollaries.orderFilter.carry Q isOpenMemTarget⟩

end Arithmetic.MilnorWood.MarkedCurves.InjectiveElimCondition

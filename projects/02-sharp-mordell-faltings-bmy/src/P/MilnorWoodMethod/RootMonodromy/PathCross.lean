import P.MilnorWoodMethod.RootMonodromy.BirationalData

noncomputable section

open Set Filter Topology Metric Equiv

namespace Arithmetic.MilnorWood.RootMonodromy
open Arithmetic.MilnorWood.Order Arithmetic.MilnorWood.TranspositionSystems

private theorem subBound_32 {S : Set ℝ} (hS : S.Finite) (c : ℝ) :
    ∃ δ > 0, ∀ s ∈ S, s ≠ c → δ ≤ |s - c| := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hS.subset (sdiff_subset (t := {c}))).isClosed.isOpen_compl c
    (fun hc => hc.2 rfl)
  refine ⟨δ, hδ, fun s hs hscImpl => ?_⟩
  by_contra hlt
  exact hball (show s ∈ ball c δ by rw [mem_ball, Real.dist_eq]; exact lt_of_not_ge hlt) ⟨hs, hscImpl⟩

private theorem insertEqGen {d : ℕ} {P : Finset (Fin d)} {i : Fin d} (hP : ∀ j ∈ P, j < i) :
    cardLeAdd (insert i P) = cardLeAdd P * gen i := by
  have key : ∀ l : List (Fin d), l.Pairwise (· < ·) → i ∈ l →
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
  rw [key _ (List.pairwise_lt_finRange d) (List.mem_finRange i)]
  simp

private theorem mulIdentity_613 (cardEqPos : ForAllDataGenCondition) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    {ε ε' : Fin (d + 2) → Sym2 V} {g g' h h' : Order.DualNumberInProof (d + 2)} (hg : ∀ v, subalgebraMatrixInl ε' v g' = subalgebraMatrixInl ε v g)
    (hh : ∀ v, subalgebraMatrixInl ε' v h' = subalgebraMatrixInl ε v h) (v : V) : subalgebraMatrixInl ε' v (g'⁻¹ * h') = subalgebraMatrixInl ε v (g⁻¹ * h) := by
  have mul : ∀ (e : Fin (d + 2) → Sym2 V) w g h, subalgebraMatrixInl e w (g * h) = subalgebraMatrixInl e (subalgebraMatrixInl e w g) h :=
    fun e w g h => (((cardEqPos d V e w).2.2.2.2 g).1 h).1
  have one : ∀ (e : Fin (d + 2) → Sym2 V) w, subalgebraMatrixInl e w 1 = w := fun e w => (cardEqPos d V e w).2.1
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

private theorem allIdentity_4 (cross : FrameIccCondition) {k d : ℕ} (Q : SchemeBranchSmoothCurveIntegralData k (d + 2))
    (u : ValuationCondition k (d + 2)) {a b h : ℝ} (hadm : IntegralIdentityLogCondition u.1 a b h) :
    ∀ᶠ u' in 𝓝 u, ∀ v, subalgebraMatrixInl (Q.ε u') v (Q.R.K u.aevalIdentity_17 u'.aevalIdentity_17
      (cardLeAdd (Q.R.at u {T | T.re ∈ Ioo a b ∧ T.im < h}))) =
      subalgebraMatrixInl (Q.ε u) v (cardLeAdd (Q.R.at u {T | T.re ∈ Ioo a b ∧ T.im < h})) := by
  set box : Set ℂ := {T | T.re ∈ Ioo a b ∧ T.im < h} with prodMulDistribHprod
  set out : Set ℂ := {T | T.re < a} ∪ {T | b < T.re} ∪ {T | h < T.im} with hout
  set P := Q.R.at u box with hP
  have hBoxIffAevalIdentity : ∀ (w : ValuationCondition k (d + 2)) j, j ∈ Q.R.at w box ↔ Q.R.y w.aevalIdentity_17 j ∈ box := by
    intro w j
    simp [LamCountableCondition.at]
  have hUnivGtGood : ∀ j, ¬(u.1.F (Q.R.y u.aevalIdentity_17 j)).Separable := (Q.edges u).2.1
  have hoff : ∀ j, Q.R.y u.aevalIdentity_17 j ∉ box → Q.R.y u.aevalIdentity_17 j ∈ out := by
    intro j hj
    set T := Q.R.y u.aevalIdentity_17 j with hT
    have hEqInProof_37 : T.re ≠ a := by
      intro he
      apply hUnivGtGood j
      have hr : (u.1.F ⟨a, T.im⟩).Separable := (hadm.2.1 T.im).1
      rwa [show (⟨a, T.im⟩ : ℂ) = T from Complex.ext he.symm rfl] at hr
    have hEqInProof_35 : T.re ≠ b := by
      intro he
      apply hUnivGtGood j
      have hr : (u.1.F ⟨b, T.im⟩).Separable := (hadm.2.1 T.im).2
      rwa [show (⟨b, T.im⟩ : ℂ) = T from Complex.ext he.symm rfl] at hr
    simp only [prodMulDistribHprod, hout, mem_ofPred_eq, mem_union, mem_Ioo, not_and, not_lt] at hj ⊢
    by_cases h1 : T.re < a
    · exact Or.inl (Or.inl h1)
    by_cases h2 : b < T.re
    · exact Or.inl (Or.inr h2)
    have hinImpl : a < T.re ∧ T.re < b := ⟨lt_of_le_of_ne (not_lt.1 h1) (Ne.symm hEqInProof_37),
      lt_of_le_of_ne (not_lt.1 h2) hEqInProof_35⟩
    have intermediateFieldInProof_131 : T.im ≠ h := by
      intro he
      apply hUnivGtGood j
      have hr : (u.1.F ⟨T.re, h⟩).Separable := hadm.2.2 T.re ⟨hinImpl.1.le, hinImpl.2.le⟩
      rwa [show (⟨T.re, h⟩ : ℂ) = T from Complex.ext rfl he.symm] at hr
    exact Or.inr (lt_of_le_of_ne (hj hinImpl) (Ne.symm intermediateFieldInProof_131))
  have hdisj : ∀ T ∈ out, T ∉ box := by
    intro T hT hT'
    simp only [prodMulDistribHprod, hout, mem_ofPred_eq, mem_union, mem_Ioo] at hT hT'
    rcases hT with (hT | hT) | hT <;> linarith [hT'.1.1, hT'.1.2, hT'.2]
  have hbo : IsOpen box :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_lt Complex.continuous_im continuous_const)
  have hIsOpenIdentity : IsOpen out :=
    ((isOpen_lt Complex.continuous_re continuous_const).union
      (isOpen_lt continuous_const Complex.continuous_re)).union
      (isOpen_lt continuous_const Complex.continuous_im)
  have hAevalGtElim_2 : Continuous fun w : ValuationCondition k (d + 2) => w.aevalIdentity_17 :=
    (continuous_snd.comp continuous_subtype_val).subtype_mk _
  have ht : ∀ p, Tendsto (fun w : ValuationCondition k (d + 2) => Q.R.y w.aevalIdentity_17 (Q.R.π u.aevalIdentity_17 w.aevalIdentity_17 p)) (𝓝 u)
      (𝓝 (Q.R.y u.aevalIdentity_17 p)) := fun p => (Q.R.isOpenMemTarget u.aevalIdentity_17 p).comp (hAevalGtElim_2.tendsto u)
  have E1Impl : ∀ᶠ w in 𝓝 u, ∀ p, (Q.R.y u.aevalIdentity_17 p ∈ box → Q.R.y w.aevalIdentity_17 (Q.R.π u.aevalIdentity_17 w.aevalIdentity_17 p) ∈ box) ∧
      (Q.R.y u.aevalIdentity_17 p ∈ out → Q.R.y w.aevalIdentity_17 (Q.R.π u.aevalIdentity_17 w.aevalIdentity_17 p) ∈ out) := by
    refine eventually_all.2 fun p => Eventually.and ?_ ?_
    · by_cases hp : Q.R.y u.aevalIdentity_17 p ∈ box
      · exact ((ht p).eventually_mem (hbo.mem_nhds hp)).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' hp
    · by_cases hp : Q.R.y u.aevalIdentity_17 p ∈ out
      · exact ((ht p).eventually_mem (hIsOpenIdentity.mem_nhds hp)).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' hp
  have E2 : ∀ᶠ w in 𝓝 u, ∀ p q, (Q.R.y u.aevalIdentity_17 q).re < (Q.R.y u.aevalIdentity_17 p).re →
      (Q.R.y w.aevalIdentity_17 (Q.R.π u.aevalIdentity_17 w.aevalIdentity_17 q)).re < (Q.R.y w.aevalIdentity_17 (Q.R.π u.aevalIdentity_17 w.aevalIdentity_17 p)).re := by
    refine eventually_all.2 fun p => eventually_all.2 fun q => ?_
    by_cases hpq : (Q.R.y u.aevalIdentity_17 q).re < (Q.R.y u.aevalIdentity_17 p).re
    · exact (((Complex.continuous_re.tendsto _).comp (ht q)).eventually_lt
        ((Complex.continuous_re.tendsto _).comp (ht p)) hpq).mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ h' => absurd h' hpq
  have E3 := (continuous_subtype_val.tendsto u).eventually
    ((cross k (d + 2) Q.S u.1 a b h Q.pos hadm).2.2)
  filter_upwards [E1Impl, E2, E3] with w h1 h2 h3 v
  have hat : Q.R.at w box = P.map (Q.R.π u.aevalIdentity_17 w.aevalIdentity_17).toEmbedding := by
    ext j
    rw [hBoxIffAevalIdentity, Finset.mem_map_equiv, hP, hBoxIffAevalIdentity]
    have hj : j = Q.R.π u.aevalIdentity_17 w.aevalIdentity_17 ((Q.R.π u.aevalIdentity_17 w.aevalIdentity_17).symm j) := (Equiv.apply_symm_apply _ j).symm
    constructor
    · intro hw
      by_contra hp
      have hSigmaIdentity_2 := (h1 _).2 (hoff _ hp)
      rw [← hj] at hSigmaIdentity_2
      exact hdisj _ hSigmaIdentity_2 hw
    · intro hp
      have := (h1 _).1 hp
      rwa [← hj] at this
  have hlowImpl : Q.R.K u.aevalIdentity_17 w.aevalIdentity_17 (cardLeAdd P) =
      cardLeAdd (P.map (Q.R.π u.aevalIdentity_17 w.aevalIdentity_17).toEmbedding) := by
    refine Q.R.low _ _ P fun p hp q hq hqp => (Q.R.sorted w.aevalIdentity_17).lt_iff_lt.1 ?_
    refine Prod.Lex.toLex_lt_toLex.2 (Or.inl (h2 p q ?_))
    have hlex := (Q.R.sorted u.aevalIdentity_17).lt_iff_lt.2 hqp
    rcases Prod.Lex.toLex_lt_toLex.1 hlex with hreImpl | ⟨hreImpl, himImpl⟩
    · exact hreImpl
    · exfalso
      apply hq
      rw [hP, hBoxIffAevalIdentity] at hp ⊢
      simp only [prodMulDistribHprod, mem_ofPred_eq] at hp ⊢
      simp only at hreImpl himImpl
      exact ⟨hreImpl ▸ hp.1, lt_trans himImpl hp.2⟩
  calc subalgebraMatrixInl (Q.ε w) v (Q.R.K u.aevalIdentity_17 w.aevalIdentity_17 (cardLeAdd P))
      = subalgebraMatrixInl (Q.ε w) v (cardLeAdd (Q.R.at w box)) := by rw [hlowImpl, hat]
    _ = Q.S.M w.1 a b h v := ((Q.edges w).2.2 a b h v h3.1).symm
    _ = Q.S.M u.1 a b h v := by rw [h3.2]
    _ = subalgebraMatrixInl (Q.ε u) v (cardLeAdd P) := (Q.edges u).2.2 a b h v hadm

private theorem allEqGen (path : CarryLiftFlatNormalFormData) (finsuppEqAdd : TopBotFinrankBoundBotData) (cross : FrameIccCondition)
    {k d : ℕ} (Q : SchemeBranchSmoothCurveIntegralData k (d + 2)) (u : ValuationCondition k (d + 2)) (i : Fin (d + 2)) :
    ∀ᶠ u' in 𝓝 u, ∀ v, subalgebraMatrixInl (Q.ε u') v (Q.R.K u.aevalIdentity_17 u'.aevalIdentity_17 (gen i)) = subalgebraMatrixInl (Q.ε u) v (gen i) := by
  have hZImpl : {T : ℂ | ¬(u.1.F T).Separable}.Finite := ((finsuppEqAdd k (d + 2) Q.pos).2.2 u.1).2.1
  have hyZ : ∀ j, ¬(u.1.F (Q.R.y u.aevalIdentity_17 j)).Separable := (Q.edges u).2.1
  have hinj : Function.Injective (Q.R.y u.aevalIdentity_17) := fun j j' e =>
    (Q.R.sorted u.aevalIdentity_17).injective (by simp only [e])
  have mem : ∀ (O : Set ℂ) j, j ∈ Q.R.at u O ↔ Q.R.y u.aevalIdentity_17 j ∈ O := by
    intro O j
    simp [LamCountableCondition.at]
  set c := (Q.R.y u.aevalIdentity_17 i).re with hc
  set e := (Q.R.y u.aevalIdentity_17 i).im with he
  obtain ⟨δ, hδ, hMatrixBound⟩ := subBound_32 (hZImpl.image Complex.re) c
  obtain ⟨η, hη, hMatrixBound_10⟩ := subBound_32 (hZImpl.image Complex.im) e
  have hcol : ∀ T : ℂ, ¬(u.1.F T).Separable → T.re ∈ Icc (c - δ / 2) (c + δ / 2) → T.re = c := by
    intro T hT hab
    by_contra hNeInProof
    have h1 := hMatrixBound T.re ⟨T, hT, rfl⟩ hNeInProof
    have h2 : |T.re - c| ≤ δ / 2 := abs_sub_le_iff.2 ⟨by linarith [hab.2], by linarith [hab.1]⟩
    linarith
  have hadm : ∀ h, |h - e| < η → h ≠ e → IntegralIdentityLogCondition u.1 (c - δ / 2) (c + δ / 2) h := by
    intro h hh hNeInProof
    refine ⟨by linarith, fun t => ⟨?_, ?_⟩, fun x _ => ?_⟩
    · by_contra hT
      have := hcol ⟨c - δ / 2, t⟩ hT ⟨le_rfl, by linarith⟩
      simp only at this
      linarith
    · by_contra hT
      have := hcol ⟨c + δ / 2, t⟩ hT ⟨by linarith, le_rfl⟩
      simp only at this
      linarith
    · by_contra hT
      have := hMatrixBound_10 h ⟨⟨x, h⟩, hT, rfl⟩ hNeInProof
      linarith
  have A0Impl := hadm (e - η / 2) (by rw [show e - η / 2 - e = -(η / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith)
    (by linarith)
  have A1 := hadm (e + η / 2) (by rw [show e + η / 2 - e = η / 2 by ring, abs_of_pos (by linarith)]; linarith)
    (by linarith)
  have hreImpl : ∀ j, (Q.R.y u.aevalIdentity_17 j).re ∈ Ioo (c - δ / 2) (c + δ / 2) → (Q.R.y u.aevalIdentity_17 j).re = c :=
    fun j hj => hcol _ (hyZ j) (Ioo_subset_Icc_self hj)
  have hlt : ∀ j ∈ Q.R.at u {T | T.re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ T.im < e - η / 2}, j < i := by
    intro j hj
    rw [mem] at hj
    apply (Q.R.sorted u.aevalIdentity_17).lt_iff_lt.1
    exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨hreImpl j hj.1, by simp only; linarith [hj.2]⟩)
  have hinsImpl : Q.R.at u {T | T.re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ T.im < e + η / 2} =
      insert i (Q.R.at u {T | T.re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ T.im < e - η / 2}) := by
    ext j
    rw [Finset.mem_insert, mem, mem]
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨hj, hj1⟩
      by_cases hji : (Q.R.y u.aevalIdentity_17 j).im = e
      · exact Or.inl (hinj (Complex.ext (hreImpl j hj) hji))
      · refine Or.inr ⟨hj, ?_⟩
        by_contra hgeImpl
        have h1 := hMatrixBound_10 _ ⟨_, hyZ j, rfl⟩ hji
        have h2 : |(Q.R.y u.aevalIdentity_17 j).im - e| < η := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
        linarith
    · rintro (rfl | ⟨hj, hj0⟩)
      · exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
      · exact ⟨hj, by linarith⟩
  have hgen : gen i = (cardLeAdd (Q.R.at u {T | T.re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ T.im < e - η / 2}))⁻¹ *
      cardLeAdd (Q.R.at u {T | T.re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ T.im < e + η / 2}) := by
    rw [hinsImpl, insertEqGen hlt, inv_mul_cancel_left]
  filter_upwards [allIdentity_4 cross Q u A0Impl, allIdentity_4 cross Q u A1] with w h0 h1 v
  rw [hgen, map_mul, map_inv]
  exact mulIdentity_613 path.cardEqPos h0 h1 v

private theorem nullConditionAll (path : CarryLiftFlatNormalFormData) (finsuppEqAdd : TopBotFinrankBoundBotData) (cross : FrameIccCondition)
    {k d : ℕ} (Q : SchemeBranchSmoothCurveIntegralData k (d + 2)) (u : ValuationCondition k (d + 2)) :
    ∀ᶠ u' in 𝓝 u, NullCondition (Q.R.K u.aevalIdentity_17 u'.aevalIdentity_17) (Q.ε u) (Q.ε u') := by
  have hallImpl : ∀ᶠ u' in 𝓝 u, ∀ i v, subalgebraMatrixInl (Q.ε u') v (Q.R.K u.aevalIdentity_17 u'.aevalIdentity_17 (gen i)) =
      subalgebraMatrixInl (Q.ε u) v (gen i) := eventually_all.2 fun i => allEqGen path finsuppEqAdd cross Q u i
  filter_upwards [hallImpl] with u' hu'
  refine path.lift d (Fin k) (Q.ε u) _ _ _ (Q.R.lift _ _) (Q.edges u).1.1 fun v i => ?_
  rw [hu' i v, ((path.cardEqPos d (Fin k) (Q.ε u) v).2.2.2.1 i).1]

private theorem nullCondition_13 (carry : PrimeDepCondition_2) {k d : ℕ} (Q : SchemeBranchSmoothCurveIntegralData k (d + 2))
    (isOpenMemTarget : ∀ u, ∀ᶠ u' in 𝓝 u, NullCondition (Q.R.K u.aevalIdentity_17 u'.aevalIdentity_17) (Q.ε u) (Q.ε u'))
    (x : ℝ → ValuationCondition k (d + 2)) (φ : MulAut (Order.DualNumberInProof (d + 2))) (hx : Continuous x)
    (hφ : OpensDifferentiableAtToMulData Q.R.K (fun θ => (x θ).aevalIdentity_17) φ) : NullCondition φ (Q.ε (x 0)) (Q.ε (x (2 * Real.pi))) := by
  obtain ⟨f, hf, rEqZero, hf2⟩ := hφ
  have L := carry d (Fin k)
  have valuationIff_2 : ∀ θ, ∀ᶠ θ' in 𝓝 θ, f θ' = Q.R.K (x θ).aevalIdentity_17 (x θ').aevalIdentity_17 * f θ ∧
      NullCondition (Q.R.K (x θ).aevalIdentity_17 (x θ').aevalIdentity_17) (Q.ε (x θ)) (Q.ε (x θ')) := fun θ =>
    (hf θ).and ((hx.tendsto θ).eventually (isOpenMemTarget (x θ)))
  set A := {θ : ℝ | NullCondition (f θ) (Q.ε (x 0)) (Q.ε (x θ))} with hA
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

theorem pathCross : ArithmeticCondition_422 := by
  intro path finsuppEqAdd cross k d Q
  exact ⟨nullConditionAll path finsuppEqAdd cross Q,
    nullCondition_13 path.carry Q (nullConditionAll path finsuppEqAdd cross Q)⟩

end Arithmetic.MilnorWood.RootMonodromy

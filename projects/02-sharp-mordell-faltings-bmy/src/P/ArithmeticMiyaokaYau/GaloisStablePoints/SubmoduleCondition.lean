import P.ArithmeticMiyaokaYau.GaloisStablePoints.ArithmeticEffectiveFormCondition
import P.ArithmeticMiyaokaYau.GaloisStablePoints.PlaceInf

noncomputable section

namespace Arithmetic.Parshin.SlopeInequality.SubResPrimesWordData

open Module FunctionFieldCurves NumberField DynamicalSetting PluricanonicalDegree ConeFintypeDecEqLabelData schemeCondition EffectiveFormImpl
open scoped Classical

theorem yMemRange (G : ConeFintypeDecEqLabelData.DomIntegralIdentityFinFaceData) (fn : FrameRationalPointCondition) (gb : LinearIndependentSubalgebraCondition) (pi : LamFrameCondition_5) :
    ∃ c₀ : ℕ × ℕ × ℕ → ℝ, lamInProof c₀ ∧ ∀ N₀ N m r : ℕ, m * N₀ ^ 2 + N₀ ≤ N → 0 < m → ∃ A : ℝ, A = c₀ (N₀, m, r) ∧
    NumberFieldCondition_6 fun F K _ _ _ _ _ _ P => ∀ (X : Frame AlgebraicClosureCarrier K) (s : ℕ) (b : Fin s → AlgebraicClosureCarrier) (V : ℝ),
      BranchPointsPointsDimData P X b N₀ → finrank AlgebraicClosureCarrier (X.R m 0) = r → TendstoFinsetSumCondition X b N m V → NumberFieldCondition_2 fun E _ _ _ =>
        ∀ (C : SmoothCurve E) (j : C.field →+* K), SrcSubMembershipConstSrcData C j → (∀ y, P.RationalPointInProof F y → y ∈ Set.range j) →
          InfinitePlaceMatrixCondition E (Set.range j) X m (finrank ℚ E * (V + A)) := by
  obtain ⟨c, pl, ch, dl⟩ : _ ∧ _ ∧ _ ∧ _ := ⟨G.aevalEqAlgebraMap, G.place, G.valInProof_3, G.placeInProof_5⟩
  obtain ⟨c₁, t₁, pi⟩ := pi
  refine ⟨fun p => Real.log p.2.2.factorial + p.2.2 * (c₁ (p.1, p.2.1 * 2) +
    (p.1 ^ 2 * p.2.1 + 1 : ℕ) * Real.log p.1.factorial), lamInProof.lamGtAdd (lamInProof.lamGtLog (by fun_prop))
      (lamInProof.lamGtMul (by fun_prop) (lamInProof.lamGtAdd (by fun_prop) (lamInProof.lamGtMul (by fun_prop) (lamInProof.lamGtLog (by fun_prop))))),
    fun N₀ N m r hN hm => ?_⟩
  obtain ⟨A, e₁, hA, hinf⟩ := pi N₀ (m * 2) (by omega)
  set k : ℕ := N₀ ^ 2 * m + 1 with hk
  refine ⟨Real.log r.factorial + r * (A + k * Real.log N₀.factorial), by rw [e₁], ?_⟩
  clear e₁
  rintro F K _ _ _ _ _ _ n P X s b V hP hr ⟨r₀, f₀, Z, i₀, s₀, hV⟩ E _ _ _ C j hj logHeightLeNum r₁ f γ γ' hf
  obtain rfl : r = r₀ := by rw [← hr, ← s₀, finrank_span_eq_card i₀, Fintype.card_fin]
  obtain rfl : r = r₁ := by rw [← hr, ← hf.basis.2, finrank_span_eq_card hf.basis.1, Fintype.card_fin]
  have hmem : ∀ i, f i ∈ X.R m 0 := fun i => hf.basis.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  have m₀ : ∀ i, f₀ i ∈ X.R m 0 := fun i => s₀ ▸ Submodule.subset_span ⟨i, rfl⟩
  have hsum : ∀ a : Fin r → AlgebraicClosureCarrier, ∑ i, a i • f i ∈ X.R m 0 := fun a =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hmem i)
  choose M hM using fun i => (Submodule.mem_span_range_iff_exists_fun AlgebraicClosureCarrier).1 (s₀ ▸ hmem i)
  set D := (Matrix.of M).det with hDe
  have hD : D ≠ 0 := fun e => by
    obtain ⟨a, h0, ha⟩ := Matrix.exists_vecMul_eq_zero_iff.2 e
    refine h0 (funext (Fintype.linearIndependent_iff.1 hf.basis.1 a ?_))
    simp only [← hM, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [← Finset.sum_smul, show ∑ i, a i * M i l = 0 from congrFun ha l, zero_smul]
  have pd : ∀ (v : AbsoluteValue AlgebraicClosureCarrier ℝ) (Q : Fin r → PlaceImpl AlgebraicClosureCarrier K), (∀ j, (Q j).oneLeFinrank 0 X.x) →
      natDegreeEqDet v X b m f Q = v D * natDegreeEqDet v X b m f₀ Q := fun v Q hQ => by
    rw [← sumEqDet c ch.eq hP.branch v hm m₀ _ hQ]
    exact congrArg (natDegreeEqDet v X b m · Q) (funext fun i => (hM i).symm)
  obtain ⟨Z', hZ'⟩ := gb N₀ N m K X s b hP.branch hP.le hN hm r f₀ i₀ m₀
  obtain ⟨E', _, _, _, hE, hZImpl⟩ := (pl.plain E).2.1 (insert D (Z ∪ Z'))
  obtain ⟨T, hT⟩ := pl.ext E'
  obtain ⟨B⟩ := pl.below E E' T hE
  obtain ⟨g1, g2⟩ := hZ' E' fun a ha => hZImpl a (by simp [ha])
  have gp : ∀ (v : AbsoluteValue E' ℝ) (v' : AbsoluteValue AlgebraicClosureCarrier ℝ), (∀ a, v' (up a) = v a) →
      0 < placeInProof_2 v' X b N m f₀ := fun v v' h => by
    obtain ⟨δ, hδ⟩ := g2 v
    exact pos_of_mul_pos_right (one_pos.trans_eq (hδ v' h).1.symm) (v.nonneg _)
  have i1Impl : ∀ v, Real.log (B.inf v (γ (B.inf v)).det) ≤ Real.log r.factorial + r * A - Real.log (T.inf v D) +
      -Real.log (placeInProof_2 (T.inf v) X b N m f₀) := by
    intro v
    obtain ⟨σ, hσ⟩ := hT.inf v
    have h := fun Q hQ => (dl K X s b hP.branch (T.inf v) m r f (Matrix.of fun i j => up (γ (B.inf v) i j)) (Real.exp A)
      hm (Real.exp_pos _).le hmem ?_ Q hQ).1
    · have hp := InfinitePlace.pos_iff (w := B.inf v).2 (hf.inf (B.inf v)).1
      have h' := logBound_33 hp ((T.inf v).pos hD) (gp v.1 _ (T.inf_eq v)) (placeLeC (by positivity) (by positivity)
        fun Q hQ => (h Q hQ).trans_eq' (by rw [matrixEqDet_11, B.inf_eq, pd _ Q hQ, mul_assoc]))
      rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp] at h'
    intro i y hy ρ hρ hb
    simp only [Matrix.of_apply]
    set φ := ∑ j, up (γ (B.inf v) i j) • f j with hφ
    have h1 : φ ∈ Set.range j := by
      choose g hg using hf.mem
      refine ⟨∑ l, algebraMap E _ (γ (B.inf v) i l) * g l, ?_⟩
      simp only [map_sum, map_mul, hj.1, hg, hφ, Algebra.smul_def]
    have h2 := (fn E K C j hj F n P X σ m logHeightLeNum hP.rat φ h1
      ((hf.inf _).2 i σ fun a => by rw [← hσ, B.inf_eq])).2 hm
    have h3 := hinf F K n P X X s b σ hP _ ((ch.form K X).2.1 m 2 φ (hsum _)) h2 y hy ρ hρ fun l => hσ _ ▸ hb l
    have h4 : y.oneLeFinrank 0 φ := (ch.eq K X s b hP.branch m φ (hsum _) y hy fun ⟨l, hl⟩ => by
      have := hb l
      rw [hl, sub_self, map_zero] at this
      exact absurd hρ this.not_gt).1
    rw [X.hD, one_pow, mul_one, sq, y.algebraMapInProof_2 c.unfoldVAdd c.addValuationWithTop c.ratFunc c.ratFunc_2 h4 h4, map_mul, norm_mul,
      ← hσ, pow_mul] at h3
    have h5 : 1 ≤ Real.exp A := Real.one_le_exp hA
    have h6Impl : 0 ≤ T.inf v (y.val φ) * ρ ^ m := by positivity
    nlinarith
  have i2Impl : ∀ v, B.t v * Real.log (B.fin v (γ' (B.fin v)).det) ≤ -(r * k * Real.log (v (N₀.factorial : ℕ))) -
      Real.log (T.fin v D) + -Real.log (placeInProof_2 (T.fin v) X b N m f₀) := by
    intro v
    have h0 : 0 < T.fin v (N₀.factorial : ℕ) := (T.fin v).pos (Nat.cast_ne_zero.2 N₀.factorial_ne_zero)
    have hvImpl : T.fin v (N₀.factorial : ℕ) = v (N₀.factorial : ℕ) := by
      rw [← T.evalEqZero_10, up, map_natCast (algebraMap E' AlgebraicClosureCarrier)]
    obtain ⟨v', h1, h2⟩ := pl.root E (T.fin v) (B.fin v) ⟨hT.fin v, B.t v, one_pos.trans_le (B.pos v), B.evalEqZero_10 v⟩
    have h := fun Q hQ => (dl K X s b hP.branch (T.fin v) m r f (Matrix.of fun i j => up (γ' (B.fin v) i j))
      (T.fin v (N₀.factorial : ℕ) ^ k)⁻¹ hm (by positivity) hmem ?_ Q hQ).2 (hT.fin v)
    · have hp := FinitePlace.pos_iff (w := B.fin v).2 (hf.fin (B.fin v)).1
      have h' := logBound_33 (Real.rpow_pos_of_pos hp (B.t v)) ((T.fin v).pos hD) (gp v.1 _ (T.evalEqZero_10 v))
        (placeLeC (by positivity) (by positivity)
          fun Q hQ => (h Q hQ).trans_eq' (by rw [matrixEqDet_11, B.evalEqZero_10, pd _ Q hQ, mul_assoc]))
      rwa [Real.log_rpow hp, Real.log_pow, Real.log_inv, Real.log_pow, hvImpl, mul_neg, ← mul_assoc] at h'
    intro i y hy ρ hρ hb
    have h3 := ch.fin K X s b hP.branch (T.fin v) N₀ m (hT.fin v) (le_self_add.trans hP.le) _
      (hsum fun l => up (γ' (B.fin v) i l)) (fun V hV => by
        obtain ⟨a, ha, u, -, hu⟩ := (hf.fin _).2 i v' V h1 fun a => (hV a).trans (h2 a).symm
        exact ⟨a, ha, u, hu⟩) y hy ρ hρ hb
    rw [← one_div, le_div_iff₀' (by positivity)]
    exact h3
  obtain ⟨D', hD'⟩ := hZImpl D (Finset.mem_insert_self _ _)
  have s1 := (pl.sum E' T Unit (fun _ => D) fun _ => ⟨D', hD'⟩).1 fun e => hD (congrFun e ())
  simp only [ciSup_const] at s1
  have s1' : 0 ≤ finrank ℚ E' * heightImpl fun _ : Unit => D := by
    rw [← hD', ← pl.rel E' Unit fun _ => D']
    exact Height.logHeight_nonneg _
  have s2 : (Function.support fun v => -Real.log (placeInProof_2 (T.fin v) X b N m f₀)).Finite :=
    (g1 T).subset fun l hl e => hl (by simp only [e, Real.log_one, neg_zero])
  have s3Impl := (pl.plain E').2.2.2.2 _ N₀.factorial_ne_zero
  have u1 : (Function.support fun l : FinitePlace E => Real.log (l (γ' l).det)).Finite :=
    hf.unit.subset fun l hl e => hl (by simp only [e, Real.log_one])
  have primrecGtUnpair : (Function.support fun v => B.t v * Real.log (B.fin v (γ' (B.fin v)).det)).Finite :=
    (u1.biUnion fun l _ => B.fibre l).subset fun v hvImpl =>
      Set.mem_biUnion (x := B.fin v) (right_ne_zero_of_mul hvImpl) rfl
  obtain ⟨S, hS⟩ := (((primrecGtUnpair.union s1.1).union s3Impl.1).union s2).exists_finset_coe
  have e1 := B.infinitePlaceInProof_7 fun l => Real.log (l (γ l).det)
  have e2 := B.sumEqFinrank _ u1
  have e3Impl := s1.2
  have e4 := s3Impl.2
  have e5 := hV E' T fun a ha => hZImpl a (by simp [ha])
  rw [finsum_eq_sum_of_support_subset (s := S) _ (hS ▸ fun _ h => Or.inl (Or.inl (Or.inl h)))] at e2
  rw [Ext.disjointUnionImpl, finsum_eq_sum_of_support_subset (s := S) _ (hS ▸ fun _ h => Or.inl (Or.inl (Or.inr h)))] at e3Impl
  rw [finsum_eq_sum_of_support_subset (s := S) _ (hS ▸ fun _ h => Or.inl (Or.inr h))] at e4
  rw [Ext.disjointUnionImpl, finsum_eq_sum_of_support_subset (s := S) _ (hS ▸ fun _ h => Or.inr h)] at e5
  have j1Impl := Finset.sum_le_sum (s := Finset.univ) fun v _ => mul_le_mul_of_nonneg_left (i1Impl v) (Nat.cast_nonneg v.mult)
  have j2Impl := Finset.sum_le_sum (s := S) fun v _ => i2Impl v
  have hPowerSeriesGt : ∑ v : InfinitePlace E', (v.mult : ℝ) = finrank ℚ E' := by exact_mod_cast InfinitePlace.sum_mult_eq
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hPowerSeriesGt] at j1Impl
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, e4] at j2Impl
  have p1 : (0 : ℝ) < finrank ℚ E' := Nat.cast_pos.2 finrank_pos
  refine le_of_mul_le_mul_left ?_ p1
  rw [PluricanonicalDegree.integralIdentity, mul_add, ← e1, ← e2, ← mul_add, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  linarith

theorem toSubmoduleSchemeCondition_2 (G : ConeFintypeDecEqLabelData.DomIntegralIdentityFinFaceData) (sp : UnivFilterCondition.ModelCondition) (pi : LamFrameCondition_5) (lo : LamFrameCondition) : LamFrameCondition_4 := by
  have gb := hpreimageSubPlace G.aevalEqAlgebraMap G.valInProof_3.eq (valCondition_4 G.aevalEqAlgebraMap G.val) valCondition_3
  have toSubmoduleInProof_2 := schemeCondition_2 G.schemeInProof
  have tendstoGtCoeff := letIField G.aevalEqAlgebraMap G.place G.schemeInProof G.schemeInProof_5 G.detIdentityLeM G.schemeInProof_8 G.schemeInProof_3 G.schemeInProof_4 G.schemeInProof_9 toSubmoduleInProof_2
  have ex := hcompOfAlgebraMapEq G.schemeInProof G.place
  obtain ⟨c₁, t₁, lo⟩ := lo
  obtain ⟨c₂, t₂, fl⟩ := yMemRange G (schemeCondition_3 G.aevalEqAlgebraMap G.schemeInProof G.schemeInProof_5 G.schemeInProof_10 toSubmoduleInProof_2) gb pi
  obtain ⟨r₀, t₀, e₀⟩ : ∃ r₀ : ℕ × ℕ → ℕ, lamInProof r₀ ∧ ∀ w g, r₀ (w, g) = if w = 1 then g else dim g w :=
    ⟨fun p => if p.1 = 1 then p.2 else dim p.2 p.1, lamInProof.lamInProof_2 (g := fun p => p.2 + dim p.2 p.1)
      (by unfold dim; fun_prop) fun p => by split_ifs <;> omega, fun _ _ => rfl⟩
  refine ⟨fun p => max (c₁ (p.1, p.2.1, p.2.2.1, r₀ (p.2.2.1, p.2.2.2.1), p.2.2.2.2))
    (c₂ (p.1, p.2.2.1, r₀ (p.2.2.1, p.2.2.2.1))), by fun_prop, fun N₀ N w g ε hε hN hw hg => ?_⟩
  obtain ⟨A, e₁, hA⟩ := lo N₀ N w (if w = 1 then g else dim g w) ε hε hN hw
  obtain ⟨A', e₂, hA'⟩ := fl N₀ N w
    (if w = 1 then g else dim g w) hN hw
  refine ⟨max A A', by rw [e₁, e₂, ← e₀], fun F K _ _ _ _ _ _ C j hj n P X s b V hgen logHeightLeNum hP hV => ?_⟩
  clear e₁ e₂
  have hr : finrank AlgebraicClosureCarrier (X.R w 0) = if w = 1 then g else dim g w := by
    subst hgen
    split_ifs with h
    exacts [(sp.dim AlgebraicClosureCarrier K X w hg).2.1 h, (sp.dim AlgebraicClosureCarrier K X w hg).2.2 (by omega)]
  have mul : ∀ (E : Type) [Field E] [NumberField E] [Algebra F E], (finrank ℚ E : ℝ) = finrank F E * finrank ℚ F :=
    fun E _ _ _ => by exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm.trans (mul_comm _ _)
  refine ⟨fun E _ _ _ C' p hp => ?_, fun h hh => ?_⟩
  · have : Algebra.IsAlgebraic ℚ E := NumberField.isAlgebraic E
    have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
    let φ : E →ₐ[F] AlgebraicClosureCarrier := IsAlgClosed.lift
    let _ : Algebra E AlgebraicClosureCarrier := φ.toRingHom.toAlgebra
    obtain ⟨j', hj', hRationalPointUnivCard⟩ := ex F K C j hj n P logHeightLeNum E C' p (fun a => φ.commutes a) hp
    have hF : ∀ y, P.RationalPointInProof F y → y ∈ Set.range j' := fun y hy => (hRationalPointUnivCard y).1 fun γ _ => hy γ fun a => γ.commutes a
    refine (tendstoGtCoeff E K C' j' hj' X w _ (hF _ hP.rat) hw).2 fun r f γ γ' hf =>
      (hA' F K n P X s b V hP hr hV E C' j' hj' hF r f γ γ' hf).trans ?_
    rw [← mul_assoc, ← mul E]
    exact mul_le_mul_of_nonneg_left (by linarith [le_max_right A A']) (Nat.cast_nonneg _)
  obtain ⟨r, f, Z, hf, hspanImpl, hV⟩ := hV
  obtain rfl : r = if w = 1 then g else dim g w := by rw [← hr, ← hspanImpl, finrank_span_eq_card hf, Fintype.card_fin]
  obtain ⟨Z', hZ'⟩ := hA F K n P X s b f hP hf hspanImpl
  obtain ⟨E, _, _, _, hFE, hZE⟩ := (G.place.plain F).2.1 (Z ∪ Z')
  obtain ⟨T, -⟩ := G.place.ext E
  obtain ⟨γ, γ', hHZ_3, hlowImpl⟩ := hZ' E hFE (fun a ha => hZE a (by simp [ha])) T
  let _ : Algebra F E := (onePosHspan.supIdentity hFE).toAlgebra
  obtain ⟨⟨C', p, hp⟩, -⟩ := G.change F E C
  obtain ⟨j', hj', hRationalPointUnivCard⟩ := ex F K C j hj n P logHeightLeNum E C' p (onePosHspan.algebraMapIdentity_67 hFE) hp
  rw [show {y | P.RationalPointInProof E y} = Set.range j' from Set.ext hRationalPointUnivCard] at hHZ_3
  have hle := (tendstoGtCoeff E K C' j' hj' X w _ ((hRationalPointUnivCard _).1 fun γ _ => hP.rat γ fun a => γ.commutes a) hw).1 (hh E C' p hp)
    _ f γ γ' hHZ_3
  have hm := mul_le_mul_of_nonneg_left (le_max_left A A') (Nat.cast_nonneg (α := ℝ) (finrank ℚ E))
  rw [hV E T fun a ha => hZE a (by simp [ha])] at hlowImpl
  rw [mul E] at hlowImpl hm
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < finrank F E by exact_mod_cast Module.finrank_pos)
  linarith

end Arithmetic.Parshin.SlopeInequality.SubResPrimesWordData

namespace Arithmetic.EffectiveFormImpl

open Parshin Parshin.ConeFintypeDecEqLabelData

theorem submoduleCondition_22 : LocDataCondition := SlopeInequality.SubResPrimesWordData.toSubmoduleSchemeCondition_2

end Arithmetic.EffectiveFormImpl

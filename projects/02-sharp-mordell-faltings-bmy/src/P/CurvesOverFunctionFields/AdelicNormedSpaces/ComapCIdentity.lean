import P.CurvesOverFunctionFields.AdelicNormedSpaces.CutOutInWeight
import P.CurvesOverFunctionFields.AdelicNormedSpaces.ValuationIdentityIdentity

noncomputable section

namespace Arithmetic.FunctionFieldCurves.Pair.AgreeNormalIffTheory

open Module IntermediateField Arithmetic.FunctionFieldCurves
open scoped NNReal Classical

section ValuationAlgebraicIndependent

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem cIdentity_13 (σ : Ω ≃ₐ[L⟮t⟯] Ω) (x : Ω) (hx : x ∈ L⟮t⟯) : σ x = x :=
  σ.commutes (⟨x, hx⟩ : L⟮t⟯)

def comapCIdentity_2 (σ : Ω ≃ₐ[L⟮t⟯] Ω) (b : FieldPointAbsoluteValueStrictData L t) : FieldPointAbsoluteValueStrictData L t :=
  ⟨b.1.comap (σ : Ω →+* Ω), fun a ha => by
      have h := b.2.1 a ha
      simpa [cIdentity_13 σ _ (IntermediateField.algebraMap_mem _ a)] using h, by
      have ht : σ t = t := cIdentity_13 σ t (mem_adjoin_simple_self L t)
      have h := b.2.2
      simpa [ht, cIdentity_13 σ _ (IntermediateField.algebraMap_mem _ _)] using h⟩

theorem comapCIdentityIdentity (σ : Ω ≃ₐ[L⟮t⟯] Ω) (b b' : FieldPointAbsoluteValueStrictData L t) (h : b.MatrixAlgCondition σ b') : comapCIdentity_2 σ b = b' :=
  Subtype.ext (Valuation.ext fun a => (h a).symm)

theorem valueNonneg_147 (N : GenElimCondition L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω) (b : FieldPointAbsoluteValueStrictData L t) : 0 ≤ arithmeticPair N σ b := by
  unfold arithmeticPair FieldPointAbsoluteValueStrictData.mvPolynomialIdentity
  split_ifs
  · exact Real.sInf_nonneg fun x hx => hx.1.le
  · exact le_rfl

theorem xMembership_55 (hB : ElimInrCondition L t) (N : GenElimCondition L t) (x : Ω)
    (h : ∀ γ : Ω ≃ₐ[N.1] Ω, γ x = x) : x ∈ N.1 := by
  have := hB.char
  have := hB.closed
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  have : CharZero N.1 := (algebraMap N.1 Ω).charZero
  have : Algebra.IsAlgebraic N.1 Ω := ⟨fun x => (hB.alg.isAlgebraic x).tower_top N.1⟩
  have : Normal N.1 Ω := normal_iff.mpr fun x =>
    ⟨(Algebra.IsAlgebraic.isAlgebraic x).isIntegral, IsAlgClosed.splits _⟩
  have : IsGalois N.1 Ω := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  have hx := (InfiniteGalois.mem_bot_iff_fixed x).mpr h
  rw [IntermediateField.mem_bot] at hx
  obtain ⟨y, rfl⟩ := hx
  exact y.2

end ValuationAlgebraicIndependent


section GradedFamily

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}
  (C : MvPolynomialDenCondition L F t)

theorem matrixZModEqZMod (γ : Ω ≃ₐ[C.N.1] Ω) (c : Ω) (v : F) : C.ρ γ (c • v) = γ c • C.ρ γ v := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, C.heightConjectureIffRoot]

theorem singleIdentity_20 {r : ℕ} (γ : Ω ≃ₐ[C.N.1] Ω) (a : Fin r → Ω) (e : Fin r → F) :
    C.ρ γ (∑ i, a i • e i) = ∑ i, γ (a i) • C.ρ γ (e i) := by
  rw [map_sum]
  simp only [matrixZModEqZMod]

theorem qMemSubmodule_6 {r : ℕ} (N : GenElimCondition L t) (e : Fin r → F) {q : F} (hq : q ∈ totalDegreeEqAeval N e) :
    q ∈ Submodule.span Ω (Set.range e) := by
  obtain ⟨g, -, rfl⟩ := hq
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem qIdentity_36 {r : ℕ} (e : Fin r → F) (he : ∀ γ i, C.ρ γ (e i) = e i) {q : F} (hq : q ∈ totalDegreeEqAeval C.N e)
    (γ : Ω ≃ₐ[C.N.1] Ω) : C.ρ γ q = q := by
  obtain ⟨g, hg, rfl⟩ := hq
  rw [singleIdentity_20]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hgi : γ (g i) = g i := γ.commutes ⟨g i, hg i⟩
  rw [he, hgi]

theorem submoduleIff_12 (hB : ElimInrCondition L t) {r : ℕ} (e : Fin r → F) (hli : LinearIndependent Ω e)
    (he : ∀ γ i, C.ρ γ (e i) = e i) (q : F) :
    q ∈ totalDegreeEqAeval C.N e ↔ q ∈ Submodule.span Ω (Set.range e) ∧ ∀ γ, C.ρ γ q = q := by
  refine ⟨fun hq => ⟨qMemSubmodule_6 C.N e hq, qIdentity_36 C e he hq⟩, fun ⟨hq, hfix⟩ => ?_⟩
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hq
  refine ⟨a, fun i => xMembership_55 hB C.N (a i) fun γ => ?_, rfl⟩
  have h := hfix γ
  rw [singleIdentity_20] at h
  simp only [he] at h
  have h0 := Fintype.linearIndependent_iff.mp hli (fun i => γ (a i) - a i)
    (by simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self])
  exact sub_eq_zero.mp (h0 i)

theorem mulMemAdd_3 [IrreducibleSubmoduleCondition Ω F] (hL : CardInjectiveSupportMonomialPrimes) (X : Frame Ω F) {m m' : ℤ} {x y : F} (hx : x ∈ X.R m 0)
    (hy : y ∈ X.R m' 0) : x * y ∈ X.R (m + m') 0 := by
  unfold Frame.R at *
  rw [hL.placeCondition] at *
  intro P
  have h := P.algebraMapInProof_3 hL.unfoldVAdd (hx P) (hy P)
  convert h using 1
  simp only [add_zero, Finsupp.smul_apply, smul_eq_mul, add_mul]
  ring

variable {F' : Type} [Field F'] [Algebra Ω F'] (σ : Ω ≃ₐ[L⟮t⟯] Ω) (j : F ≃+* F')

theorem smulDefMapMulEq (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) (c : Ω) (v : F) :
    j (c • v) = σ c • j v := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, hj]

theorem submoduleMembership_143 (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {r : ℕ} (e : Fin r → F)
    {v : F} (hvImpl : v ∈ Submodule.span Ω (Set.range e)) : j v ∈ Submodule.span Ω (Set.range (j ∘ e)) := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hvImpl
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [smulDefMapMulEq σ j hj]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem submoduleMembership_111 (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {r : ℕ} (e : Fin r → F)
    {w : F'} (hw : w ∈ Submodule.span Ω (Set.range (j ∘ e))) : j.symm w ∈ Submodule.span Ω (Set.range e) := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hw
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  have h : a i • (j ∘ e) i = j (σ.symm (a i) • e i) := by
    rw [smulDefMapMulEq σ j hj, AlgEquiv.apply_symm_apply, Function.comp_apply]
  rw [h, RingEquiv.symm_apply_apply]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

def comapCIdentity (n : ℤ) (b : FieldPointAbsoluteValueStrictData L t) (q : F') : ℝ≥0 := C.hat n (comapCIdentity_2 σ b) (j.symm q)

theorem isSaturatedSubmoduleEq [IrreducibleSubmoduleCondition Ω F] (isSaturated : GenusConditionSubmoduleCondition) (hB : ElimInrCondition L t) (hg : 2 ≤ genusImpl Ω F) {n : ℤ} (hn : 2 ≤ n) {q : F}
    (hq : q ∈ C.X.R n 0) (γ : Ω ≃ₐ[C.N.1] Ω) (b b' : FieldPointAbsoluteValueStrictData L t) (h : b.MatrixAlgCondition γ b') :
    C.hat n b' q = C.hat n b (C.ρ γ q) := by
  obtain ⟨r, e, hs, hli, hinv, -, logHeightLeNum⟩ := (isSaturated L Ω F t hB hg C n hn).2.2.1
  rw [← hs] at hq
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hq
  rw [logHeightLeNum γ b b' h a, singleIdentity_20]
  simp only [hinv]

theorem toAddEquivInProof [IrreducibleSubmoduleCondition Ω F] (hA : NormValuationMeanVData) (isSaturated : GenusConditionSubmoduleCondition) (hB : ElimInrCondition L t) (hg : 2 ≤ genusImpl Ω F)
    (groupInProof_3 : ∃ c ∈ C.N.1, σ c ≠ c) (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {n : ℤ}
    (hn : 2 ≤ n) {r : ℕ} (e : Fin r → F) (hli : LinearIndependent Ω e) (hR : ∀ i, e i ∈ C.X.R n 0)
    (hinv : ∀ γ i, C.ρ γ (e i) = e i) :
    ValuationFilterCondition_2 C.N σ j.toAddEquiv (C.hat n) (comapCIdentity C σ j n) e where
  atTopAlgebraMap := groupInProof_3
  heightConjectureIffRoot c v := smulDefMapMulEq σ j hj c v
  conj b b' h v := by
    show C.hat n (comapCIdentity_2 σ b) (j.symm (j v)) = _
    rw [comapCIdentityIdentity σ b b' h, RingEquiv.symm_apply_apply]
  ind := hli
  spanRange_3 := (hA.degree L Ω t hB F F F).sub _ _ _ (isSaturated L Ω F t hB hg C n hn).2.1
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr hR))
  mvPolynomialDistinct γ b b' h a := by
    have hq : ∑ i, a i • e i ∈ C.X.R n 0 :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hR i)
    rw [isSaturatedSubmoduleEq C isSaturated hB hg hn hq γ b b' h, singleIdentity_20]
    simp only [hinv]
  value b v hvImpl := ((isSaturated L Ω F t hB hg C n hn).2.2.2.1 b v
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr hR) (qMemSubmodule_6 C.N e hvImpl))).2
    (qIdentity_36 C e hinv hvImpl)

end GradedFamily

section Agree

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}
  (C : MvPolynomialDenCondition L F t) {F' : Type} [Field F'] [Algebra Ω F'] (σ : Ω ≃ₐ[L⟮t⟯] Ω) (j : F ≃+* F')

theorem huHvLe (w u v : ℝ≥0) (ε : ℝ) (h : w ≤ u * v) (hu : u ≤ 1) (hvImpl : v ≤ 1)
    (hε : (u : ℝ) ≤ ε ∨ (v : ℝ) ≤ ε) : (w : ℝ) ≤ ε := by
  have hw : (w : ℝ) ≤ u * v := by exact_mod_cast h
  have hu' : (u : ℝ) ≤ 1 := by exact_mod_cast hu
  have hv' : (v : ℝ) ≤ 1 := by exact_mod_cast hvImpl
  have hu0 := u.2
  have hv0Impl := v.2
  rcases hε with h1 | h1
  · nlinarith
  · nlinarith

theorem comapCIdentityBound (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {m : ℤ} {r : ℕ}
    (e : Fin r → F) (hR : ∀ i, e i ∈ C.X.R m 0) (b : FieldPointAbsoluteValueStrictData L t) {p : F × F'}
    (hp : p ∈ tagIdentity_2 C.N σ j.toAddEquiv (C.hat m) (comapCIdentity C σ j m) e b) :
    p.1 ∈ C.X.R m 0 ∧ j.symm p.2 ∈ C.X.R m 0 ∧ C.hat m b p.1 ≤ 1 ∧ comapCIdentity C σ j m b p.2 ≤ 1 ∧
      ((p.1 ∈ totalDegreeEqAeval C.N e ∧ p.2 = j p.1) ∨
        ((C.hat m b p.1 : ℝ) ≤ Real.exp (-arithmeticPair C.N σ b) ∧
          (comapCIdentity C σ j m b p.2 : ℝ) ≤ Real.exp (-arithmeticPair C.N σ b))) := by
  have hspImpl : Submodule.span Ω (Set.range e) ≤ C.X.R m 0 :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hR)
  have hε : Real.exp (-arithmeticPair C.N σ b) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (valueNonneg_147 C.N σ b))
  rcases hp with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
  · have h2' : p.2 = j p.1 := h2
    refine ⟨hspImpl (qMemSubmodule_6 C.N e h1), ?_, h3, h4, Or.inl ⟨h1, h2'⟩⟩
    rw [h2', RingEquiv.symm_apply_apply]
    exact hspImpl (qMemSubmodule_6 C.N e h1)
  · have ha : (C.hat m b p.1 : ℝ) ≤ Real.exp (-arithmeticPair C.N σ b) :=
      le_trans (by exact_mod_cast le_sup_left) h3
    have hb : (comapCIdentity C σ j m b p.2 : ℝ) ≤ Real.exp (-arithmeticPair C.N σ b) :=
      le_trans (by exact_mod_cast le_sup_right) h3
    refine ⟨hspImpl h1, hspImpl (submoduleMembership_111 σ j hj e h2), ?_, ?_, Or.inr ⟨ha, hb⟩⟩
    · exact_mod_cast ha.trans hε
    · exact_mod_cast hb.trans hε

theorem mulMemTagIdentity [IrreducibleSubmoduleCondition Ω F] (hL : CardInjectiveSupportMonomialPrimes) (isSaturated : GenusConditionSubmoduleCondition) (hB : ElimInrCondition L t) (hg : 2 ≤ genusImpl Ω F)
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {m m' : ℤ} (hm : 2 ≤ m) (hm' : 2 ≤ m')
    {r r' r'' : ℕ} (e : Fin r → F) (e' : Fin r' → F) (e'' : Fin r'' → F) (hR : ∀ i, e i ∈ C.X.R m 0)
    (hR' : ∀ i, e' i ∈ C.X.R m' 0) (hinv : ∀ γ i, C.ρ γ (e i) = e i)
    (hinv' : ∀ γ i, C.ρ γ (e' i) = e' i) (linearIndependentE : LinearIndependent Ω e'')
    (hs'' : Submodule.span Ω (Set.range e'') = C.X.R (m + m') 0) (eInProof_5 : ∀ γ i, C.ρ γ (e'' i) = e'' i)
    (b : FieldPointAbsoluteValueStrictData L t) {p p' : F × F'}
    (hp : p ∈ tagIdentity_2 C.N σ j.toAddEquiv (C.hat m) (comapCIdentity C σ j m) e b)
    (hp' : p' ∈ tagIdentity_2 C.N σ j.toAddEquiv (C.hat m') (comapCIdentity C σ j m') e' b) :
    p * p' ∈ tagIdentity_2 C.N σ j.toAddEquiv (C.hat (m + m')) (comapCIdentity C σ j (m + m')) e'' b := by
  obtain ⟨x1, x2Impl, powBoundInProof_2, powBoundInProof_8, valuePos_6⟩ := comapCIdentityBound C σ j hj e hR b hp
  obtain ⟨y1Impl, y2, hRLeY, maxInProof, ofRealInv⟩ := comapCIdentityBound C σ j hj e' hR' b hp'
  have hmul := (isSaturated L Ω F t hB hg C m hm).2.2.2.2 m' hm'
  have hx := (hmul b p.1 x1 p'.1 y1Impl).2
  have hy := (hmul (comapCIdentity_2 σ b) (j.symm p.2) x2Impl (j.symm p'.2) y2).2
  have hx' : C.hat (m + m') b (p * p').1 ≤ C.hat m b p.1 * C.hat m' b p'.1 := hx
  have hy' : comapCIdentity C σ j (m + m') b (p * p').2 ≤ comapCIdentity C σ j m b p.2 * comapCIdentity C σ j m' b p'.2 := by
    show C.hat (m + m') (comapCIdentity_2 σ b) (j.symm (p.2 * p'.2)) ≤ _
    rw [map_mul]
    exact hy
  have hR1 : (p * p').1 ∈ C.X.R (m + m') 0 := mulMemAdd_3 hL C.X x1 y1Impl
  have hR2Impl : j.symm (p * p').2 ∈ C.X.R (m + m') 0 := by
    show j.symm (p.2 * p'.2) ∈ _
    rw [map_mul]
    exact mulMemAdd_3 hL C.X x2Impl y2
  rcases valuePos_6 with ⟨powBoundAddBoundLe, mulLePow_7⟩ | ⟨powBoundAddBoundLe, mulLePow_7⟩
  · rcases ofRealInv with ⟨hAddEqCastAdd, hMulEqCastMul⟩ | ⟨hAddEqCastAdd, hMulEqCastMul⟩
    · refine Or.inl ⟨?_, ?_, ?_, ?_⟩
      · refine (submoduleIff_12 C hB e'' linearIndependentE eInProof_5 _).mpr ⟨hs'' ▸ hR1, fun γ => ?_⟩
        show C.ρ γ (p.1 * p'.1) = p.1 * p'.1
        rw [map_mul, qIdentity_36 C e hinv powBoundAddBoundLe, qIdentity_36 C e' hinv' hAddEqCastAdd]
      · show p.2 * p'.2 = j (p.1 * p'.1)
        rw [map_mul, mulLePow_7, hMulEqCastMul]
      · exact hx'.trans (mul_le_one' powBoundInProof_2 hRLeY)
      · exact hy'.trans (mul_le_one' powBoundInProof_8 maxInProof)
    · refine Or.inr ⟨hs'' ▸ hR1, ?_, ?_⟩
      · have h := submoduleMembership_143 σ j hj e'' (hs'' ▸ hR2Impl)
        rwa [RingEquiv.apply_symm_apply] at h
      · rw [NNReal.coe_max, max_le_iff]
        exact ⟨huHvLe _ _ _ _ hx' powBoundInProof_2 hRLeY (Or.inr hAddEqCastAdd), huHvLe _ _ _ _ hy' powBoundInProof_8 maxInProof (Or.inr hMulEqCastMul)⟩
  · refine Or.inr ⟨hs'' ▸ hR1, ?_, ?_⟩
    · have h := submoduleMembership_143 σ j hj e'' (hs'' ▸ hR2Impl)
      rwa [RingEquiv.apply_symm_apply] at h
    · rw [NNReal.coe_max, max_le_iff]
      exact ⟨huHvLe _ _ _ _ hx' powBoundInProof_2 hRLeY (Or.inl powBoundAddBoundLe), huHvLe _ _ _ _ hy' powBoundInProof_8 maxInProof (Or.inl mulLePow_7)⟩

theorem tagIdentityInclusion (hB : ElimInrCondition L t) (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {m : ℤ}
    {r s : ℕ} (e : Fin r → F) (f : Fin s → F) (hR : ∀ i, e i ∈ C.X.R m 0)
    (hinv : ∀ γ i, C.ρ γ (e i) = e i) (hli : LinearIndependent Ω f)
    (hs : Submodule.span Ω (Set.range f) = C.X.R m 0) (toAddEquivInProof_2 : ∀ γ i, C.ρ γ (f i) = f i) (b : FieldPointAbsoluteValueStrictData L t) :
    tagIdentity_2 C.N σ j.toAddEquiv (C.hat m) (comapCIdentity C σ j m) e b ⊆
      tagIdentity_2 C.N σ j.toAddEquiv (C.hat m) (comapCIdentity C σ j m) f b := by
  have hspImpl : Submodule.span Ω (Set.range e) ≤ Submodule.span Ω (Set.range f) :=
    hs ▸ Submodule.span_le.mpr (Set.range_subset_iff.mpr hR)
  rintro p (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩)
  · exact Or.inl ⟨(submoduleIff_12 C hB f hli toAddEquivInProof_2 _).mpr ⟨hspImpl (qMemSubmodule_6 C.N e h1), qIdentity_36 C e hinv h1⟩,
      h2, h3, h4⟩
  · refine Or.inr ⟨hspImpl h1, ?_, h3⟩
    have h := submoduleMembership_143 σ j hj f (hspImpl (submoduleMembership_111 σ j hj e h2))
    rwa [RingEquiv.apply_symm_apply] at h

theorem bothIff (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {m : ℤ} {s : ℕ}
    (f : Fin s → F) (hs : Submodule.span Ω (Set.range f) = C.X.R m 0) (p : F × F') :
    p ∈ both Ω j.toAddEquiv f ↔ p.1 ∈ C.X.R m 0 ∧ j.symm p.2 ∈ C.X.R m 0 := by
  rw [both, Submodule.mem_prod, ← hs]
  refine and_congr_right fun _ => ⟨submoduleMembership_111 σ j hj f, fun h => ?_⟩
  have h' := submoduleMembership_143 σ j hj f h
  rwa [RingEquiv.apply_symm_apply] at h'

end Agree

end Arithmetic.FunctionFieldCurves.Pair.AgreeNormalIffTheory

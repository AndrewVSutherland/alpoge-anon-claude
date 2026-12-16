module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.UltrafilterRec
public import P.Framework.GaussianModelRealization.PartitionPaths.UniformSampleSplitting
public import P.Framework.GaussianModelRealization.GaussianModels.GramRead
public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.ProductSubmodules2

@[expose] public section

open Finset Filter Topology MeasureTheory
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.FlatRecTheory

variable {I I' : Finset BinaryIndex} {x x' : PartitionPath BinaryIndex} {j : ℕ} {E E' : Finset ℝ}

private theorem eraseInProof_11 (h : RenamingCondition_2 x E) (h' : RenamingCondition_2 x E') {e : ℝ} (he : e ∉ E') :
    RenamingCondition_2 x (E.erase e) := by
  refine ⟨fun f hf => h.1 f (mem_of_mem_erase hf), fun s t hs hst hE => ?_⟩
  by_cases hout : e < s ∨ t ≤ e
  · refine h.2 s t hs hst fun f hf => ?_
    by_cases hfe : f = e
    · exact hfe ▸ hout
    · exact hE f (mem_erase.2 ⟨hfe, hf⟩)
  push Not at hout
  obtain ⟨e', heImpl, hminImpl⟩ := ((insert t E').filter (e < ·)).exists_min_image id
    ⟨t, mem_filter.2 ⟨mem_insert_self _ _, hout.2⟩⟩
  obtain ⟨hHeeMemFilter, hee'⟩ := mem_filter.1 heImpl
  have hMemFilterIdentity_10 : e' ≤ t := hminImpl t (mem_filter.2 ⟨mem_insert_self _ _, hout.2⟩)
  have h1 : x s = x e := h.2 s e hs hout.1 fun f hf => by
    by_cases hfe : f = e
    · exact Or.inr hfe.ge
    · exact (hE f (mem_erase.2 ⟨hfe, hf⟩)).imp_right fun htf => hout.2.le.trans htf
  have h2 : x e = x e' := h'.2 e e' (hs.trans_le hout.1) hee'.le fun f hf => by
    rcases lt_or_gt_of_ne (ne_of_mem_of_not_mem hf he) with hfe | hfe
    · exact Or.inl hfe
    · exact Or.inr (hminImpl f (mem_filter.2 ⟨mem_insert_of_mem hf, hfe⟩))
  have h3 : x e' = x t := h.2 e' t (hs.trans_le (hout.1.trans hee'.le)) hMemFilterIdentity_10 fun f hf => by
    by_cases hfe : f = e
    · exact Or.inl (hfe ▸ hee')
    · exact (hE f (mem_erase.2 ⟨hfe, hf⟩)).imp_left fun hfsImpl => hfsImpl.trans_le (hout.1.trans hee'.le)
  rw [h1, h2, h3]

open Classical in
private theorem eMembership_7 (E : Finset ℝ) (h : RenamingCondition_2 x E) :
    RenamingCondition_2 x (E.filter fun e => ∀ E', RenamingCondition_2 x E' → e ∈ E') := by
  induction E using Finset.strongInduction with
  | H E ih =>
    by_cases hallImpl : ∀ e ∈ E, ∀ E', RenamingCondition_2 x E' → e ∈ E'
    · rwa [filter_true_of_mem hallImpl]
    push Not at hallImpl
    obtain ⟨e, heE, E', hEImpl, he⟩ := hallImpl
    have := ih _ (erase_ssubset heE) (eraseInProof_11 h hEImpl he)
    have hNeInProof : e ∉ E.filter fun e => ∀ E', RenamingCondition_2 x E' → e ∈ E' :=
      fun hm => he ((mem_filter.1 hm).2 E' hEImpl)
    rwa [filter_erase, erase_eq_of_notMem hNeInProof] at this

theorem diteEqLeftEMembership (h : RenamingCondition_2 x E) : RenamingCondition_2 x (singleIdentity_5 x) := by
  have hex : ∃ E, RenamingCondition_2 x E := ⟨E, h⟩
  rw [singleIdentity_5, dite_eq_left_of_eq_true (eq_true hex)]
  exact eMembership_7 _ hex.choose_spec

theorem singleIdentity_16 (hx : x.IsFinitelySupportedFiltration) : RenamingCondition_2 x (singleIdentity_5 x) :=
  diteEqLeftEMembership (existsElimInrMatrix hx).choose_spec

open Classical in
theorem eInclusion (h : RenamingCondition_2 x E) : singleIdentity_5 x ⊆ E := by
  intro e he
  rw [singleIdentity_5, dite_eq_left_of_eq_true (eq_true ⟨E, h⟩)] at he
  exact (mem_filter.1 he).2 E h

open Classical in
theorem ePosInProof {e : ℝ} (he : e ∈ singleIdentity_5 x) : 0 < e := by
  rw [singleIdentity_5] at he
  split_ifs at he with h
  · exact h.choose_spec.1 e (mem_filter.1 he).1
  · simp at he

theorem aevalIffEqTop_2 {t : ℝ} (ht : 0 < t) : (PartitionPath.zero : PartitionPath BinaryIndex) t = ⊤ := by
  simp [PartitionPath.zero, PartitionPath.F, not_le.2 ht]

theorem aevalIffEqEmpty : singleIdentity_5 PartitionPath.zero = ∅ :=
  subset_empty.1 <| eInclusion ⟨by simp, fun s t hs hst _ => by
    rw [aevalIffEqTop_2 hs, aevalIffEqTop_2 (hs.trans_le hst)]⟩

theorem aevalIffEqZero_3 : ioiLogUniv PartitionPath.zero I j = 0 := by
  rw [ioiLogUniv, setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => by
    rw [aevalIffEqTop_2 ht, logUnivEqZero]]
  simp

private theorem evalIffImage (h : RenamingCondition_2 x E) {y : ℝ} (hy : 0 < y) :
    RenamingCondition_2 (x.dilate y) (E.image (y * ·)) := by
  refine ⟨by simpa using fun e he => mul_pos hy (h.1 e he), fun s t hs hst hE => ?_⟩
  refine h.2 (s / y) (t / y) (div_pos hs hy) (div_le_div_of_nonneg_right hst hy.le) fun e he => ?_
  rcases hE (y * e) (mem_image_of_mem _ he) with h' | h'
  · exact Or.inl ((lt_div_iff₀' hy).2 h')
  · exact Or.inr ((div_le_iff₀' hy).2 h')

theorem evalIffIff_2 (hx : x.IsFinitelySupportedFiltration) {y : ℝ} (hy : 0 < y) {e : ℝ} :
    y * e ∈ singleIdentity_5 (x.dilate y) ↔ e ∈ singleIdentity_5 x := by
  have hb := evalIffImage (singleIdentity_16 hx) hy
  have hback : (x.dilate y).dilate y⁻¹ = x := by
    funext t
    simp only [PartitionPath.dilate, div_inv_eq_mul, mul_div_assoc, div_self hy.ne', mul_one]
  constructor
  · intro he
    obtain ⟨f, hf, hfe⟩ := mem_image.1 (eInclusion hb he)
    rwa [mul_left_cancel₀ hy.ne' hfe] at hf
  · intro he
    have hb' := evalIffImage (diteEqLeftEMembership hb) (inv_pos.2 hy)
    rw [hback] at hb'
    obtain ⟨f, hf, hfe⟩ := mem_image.1 (eInclusion hb' he)
    rwa [← hfe, mul_inv_cancel_left₀ hy.ne']

theorem evalIffEqMul_9 {y : ℝ} (hy : 0 < y) : ioiLogUniv (x.dilate y) I j = y * ioiLogUniv x I j := by
  have := integral_comp_mul_right_Ioi (fun t => logUniv_2 (x t) I j) 0 (inv_pos.2 hy)
  simp only [zero_mul, inv_inv, smul_eq_mul] at this
  simp only [ioiLogUniv, PartitionPath.dilate, div_eq_mul_inv, this]
  ring

theorem strictMonoEqUniv (hE : ∀ e ∈ E, 0 < e) : ∃ (n : ℕ) (e : Fin (n + 1) → ℝ),
    StrictMono e ∧ e 0 = 0 ∧ univ.image (fun α : Fin n => e α.succ) = E := by
  refine ⟨_, Fin.cons 0 (E.orderEmbOfFin rfl), Fin.strictMono_cons.2
    ⟨fun α => hE _ (orderEmbOfFin_mem _ _ _), (E.orderEmbOfFin rfl).strictMono⟩, rfl, ?_⟩
  simp [image_orderEmbOfFin_univ]

theorem valuePos_10 (j : ℕ) : 0 < derivMemW j := Real.sqrt_pos.2 (by positivity)

theorem powIdentity_43 (j : ℕ) : derivMemW j ^ 2 = 2 / 2 ^ j := Real.sq_sqrt (by positivity)

theorem tendstoGtAtTop_48 : Tendsto (fun j : ℕ => derivMemW j * (j + 1)) atTop (𝓝 0) := by
  have h := ((tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_two).comp
    (tendsto_add_atTop_nat 1)).const_mul 4
  rw [mul_zero] at h
  have h' := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at h'
  refine h'.congr fun j => ?_
  simp only [Function.comp_apply]
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by have := valuePos_10 j; positivity), mul_pow, powIdentity_43]
  push_cast
  rw [pow_succ]
  field_simp
  ring

theorem tendstoAtTop_2 : Tendsto derivMemW atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendstoGtAtTop_48
    (fun j => (valuePos_10 j).le) fun j => le_mul_of_one_le_right (valuePos_10 j).le (by simp)

theorem iteEqRightNotGeEq_2 {t : ℝ} (ht : 0 < t) : x.add x' t = x t ⊓ x' t :=
  by simp [PartitionPath.add, not_le.2 ht]

theorem unionBound (hd : Disjoint I I') (hx : TagCondition I x) (hx' : TagCondition I' x') : ∃ C : ℝ, ∀ j,
    #(I ∪ I') ≤ j → |ioiLogUniv (x.add x') (I ∪ I') j - (ioiLogUniv x I j + ioiLogUniv x' I' j)| ≤
      C * (derivMemW j * (j + 1)) := by
  obtain ⟨C, hC⟩ := subringLeLogUniv I I' hd
  have hp : (x.add x').IsFinitelySupportedFiltration := ⟨_, (hx.add hx').2⟩
  have hpos : ∀ e ∈ singleIdentity_5 x ∪ singleIdentity_5 x' ∪ singleIdentity_5 (x.add x'), 0 < e := by
    simp only [mem_union]
    rintro e ((h | h) | h) <;> exact ePosInProof h
  obtain ⟨n, e, hmono, h0, himgImpl⟩ := strictMonoEqUniv hpos
  have hb : ∀ z : PartitionPath BinaryIndex, z.IsFinitelySupportedFiltration → singleIdentity_5 z ⊆ singleIdentity_5 x ∪ singleIdentity_5 x' ∪ singleIdentity_5 (x.add x') →
      RenamingCondition_2 z (univ.image fun α : Fin n => e α.succ) := fun z hz hs =>
    himgImpl ▸ (singleIdentity_16 hz).mono hs hpos
  have hxp : x.IsFinitelySupportedFiltration := ⟨I, hx.2⟩
  have hPtsEqConnectedComponentInSubset : x'.IsFinitelySupportedFiltration := ⟨I', hx'.2⟩
  refine ⟨(∑ α : Fin n, (e α.succ - e α.castSucc)) * C / 2, fun j hj => ?_⟩
  rw [succIdentity hp e hmono h0 (hb _ hp (by intro; simp +contextual)),
    succIdentity hxp e hmono h0 (hb _ hxp (by intro; simp +contextual)),
    succIdentity hPtsEqConnectedComponentInSubset e hmono h0 (hb _ hPtsEqConnectedComponentInSubset (by intro; simp +contextual)),
    ← mul_add, ← mul_sub, ← sum_add_distrib, ← sum_sub_distrib, abs_mul,
    abs_of_pos (by have := valuePos_10 j; positivity)]
  have hstepImpl : ∀ α : Fin n, 0 ≤ e α.succ - e α.castSucc := fun α =>
    sub_nonneg.2 (hmono.monotone (Fin.castSucc_le_succ α))
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun α _ =>
    (?_ : _ ≤ (e α.succ - e α.castSucc) * (C * (j + 1)))))
      (by have := valuePos_10 j; positivity)).trans_eq (by rw [← sum_mul]; ring)
  have he0 : 0 < e α.succ := h0 ▸ hmono (Fin.succ_pos α)
  rw [← mul_add, ← mul_sub, abs_mul, abs_of_nonneg (hstepImpl α), iteEqRightNotGeEq_2 he0]
  obtain ⟨h1, h2⟩ := hC j hj _ _ (hx.2.pos _ he0) (hx'.2.pos _ he0)
  exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (hstepImpl α)

theorem recGt_2 (I : Finset BinaryIndex) (j : ℕ) (x : PartitionPath BinaryIndex) (E : Finset ℝ) :
    ImpCongrRightData (cMFieldProperties_3 I j x E) fun ω => Option.rec ω fun e => ω.lab (x e) := by
  refine ⟨fun ω => by simp [cMFieldProperties_3], fun ω z hz => ?_, fun _ _ => rfl⟩
  simp only [cMFieldProperties_3, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
  refine fun h1 h2 => hz (funext fun o => ?_)
  cases o with
  | none => exact h1
  | some e => exact h2 e

theorem normIdentity_14 (a : ℝ) : ‖(!₂[a, 0] : EuclideanPlane)‖ = |a| := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

theorem mulBoundInProof_110 {R : ℝ} (hR : 0 ≤ R) (h : ∀ e ∈ E, |e| ≤ R) :
    (cMFieldProperties_3 I j x E).idealMembership ≤ R * derivMemW j := by
  have hw := valuePos_10 j
  refine Real.iSup_le (fun l => ?_) (by positivity)
  rcases l with _ | ⟨e, he⟩
  · simp [cMFieldProperties_3, mul_nonneg hR hw.le]
  · simp only [cMFieldProperties_3, Option.elim_some, normIdentity_14, abs_mul, abs_of_pos hw]
    exact mul_le_mul_of_nonneg_right (h e he) hw.le

theorem tendstoGtAtTop_12 (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) :
    Tendsto (fun j => (cMFieldProperties_2 I j x).idealMembership) atTop (𝓝 0) := by
  have hR : 0 ≤ ∑ e ∈ singleIdentity_5 x, |e| := sum_nonneg fun _ _ => abs_nonneg _
  have h := tendstoAtTop_2.const_mul (∑ e ∈ singleIdentity_5 x, |e|)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun j => Real.iSup_nonneg fun _ => norm_nonneg _) fun j => mulBoundInProof_110 hR fun e he => ?_
  exact single_le_sum (f := fun e => |e|) (fun _ _ => abs_nonneg _) he

private theorem evalIff_74 {A : Type} {e : mvPolynomialMatrix A} {ψ} (he : ImpCongrRightData e ψ) (t : ℝ) : ImpCongrRightData (e.evalIff t) ψ :=
  ⟨he.one, he.zero, fun l z => by simp [mvPolynomialMatrix.evalIff, he.wt l z]⟩

private theorem inlInProof_43 {e : mvPolynomialMatrix (UniformDyadicSample I j)} {ψ} (he : ImpCongrRightData e ψ) (hd : ∀ l, e.d l = 0)
    (hw : e.finsuppStrictBound = 0) (l₀ : e.L) (h₀ : ∀ ω ω', ψ ω l₀ = ψ ω' l₀ → ω = ω') : e.MvPolynomialLenData :=
  ⟨zXCondition_3 he (ImpCongrRightData.subInProof_9 _) (fun l => Or.inl (hd l))
      (fun l β β' h => by rw [h () (hd l).symm]) hw.le,
    zXCondition_3 (ImpCongrRightData.subInProof_9 _) he (fun _ => Or.inl rfl)
      (fun _ β β' h => h₀ β β' (h l₀ (hd l₀))) hw.ge⟩

theorem aevalIff_13 : (cMFieldProperties_2 I j PartitionPath.zero).MvPolynomialLenData := by
  refine inlInProof_43 (recGt_2 I j _ _) (fun l => ?_) (by simp [cMFieldProperties_2, cMFieldProperties_3, aevalIffEqZero_3]) none
    fun _ _ h => h
  rcases l with _ | ⟨e, he⟩
  · rfl
  · simp [aevalIffEqEmpty] at he

theorem eqvInProof_12 : (cMFieldProperties_2 I j x).matrixGeneralLinearGroup.Eqv (cMFieldProperties_2 I j x) := by
  have hd : ∀ l, recInProof_2 ((cMFieldProperties_2 I j x).d l) = (cMFieldProperties_2 I j x).d l := by
    rintro (_ | e) <;> ext i <;> fin_cases i <;> simp [cMFieldProperties_2, cMFieldProperties_3, recInProof_2]
  have he := recGt_2 I j x (singleIdentity_5 x)
  have hf : ImpCongrRightData (cMFieldProperties_2 I j x).matrixGeneralLinearGroup fun ω => Option.rec ω fun e => ω.lab (x e) :=
    ⟨he.one, he.zero, he.wt⟩
  exact ⟨zXCondition_3 hf he (fun l => Or.inr ⟨l, (hd l).symm⟩) (fun l _ _ h => h l (hd l).symm) le_rfl,
    zXCondition_3 he hf (fun l => Or.inr ⟨l, hd l⟩) (fun l _ _ h => h l (hd l)) le_rfl⟩

theorem eqvEvalIff (hx : x.IsFinitelySupportedFiltration) {y : ℝ} (hy : 0 ≤ y) :
    (cMFieldProperties_2 I j (aevalIffEvalIff x y)).Eqv ((cMFieldProperties_2 I j x).evalIff y) := by
  have hs := evalIff_74 (recGt_2 I j x (singleIdentity_5 x)) y
  rcases hy.eq_or_lt with rfl | hy
  · have h0 : ((cMFieldProperties_2 I j x).evalIff 0).MvPolynomialLenData :=
      inlInProof_43 hs (fun _ => zero_smul _ _) (zero_mul _) none fun _ _ h => h
    rw [show aevalIffEvalIff x 0 = PartitionPath.zero by simp [aevalIffEvalIff]]
    exact ⟨Relation.ReflTransGen.trans aevalIff_13.1 h0.2,
      Relation.ReflTransGen.trans h0.1 aevalIff_13.2⟩
  rw [show aevalIffEvalIff x y = x.dilate y by simp [aevalIffEvalIff, not_le.2 hy]]
  have hA := recGt_2 I j (x.dilate y) (singleIdentity_5 (x.dilate y))
  have hm : ∀ f ∈ singleIdentity_5 (x.dilate y), f / y ∈ singleIdentity_5 x := fun f hf =>
    (evalIffIff_2 hx hy).1 (by rwa [mul_div_cancel₀ _ hy.ne'])
  have hw : (cMFieldProperties_2 I j (x.dilate y)).finsuppStrictBound = ((cMFieldProperties_2 I j x).evalIff y).finsuppStrictBound := by
    simp [cMFieldProperties_2, cMFieldProperties_3, mvPolynomialMatrix.evalIff, evalIffEqMul_9 hy]
  refine ⟨zXCondition_3 hA hs ?_ ?_ hw.le, zXCondition_3 hs hA ?_ ?_ hw.ge⟩
  · rintro (_ | ⟨f, hf⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨some ⟨f / y, hm f hf⟩, ?_⟩
      ext i; fin_cases i <;> simp [cMFieldProperties_2, cMFieldProperties_3, mvPolynomialMatrix.evalIff]; field_simp
  · rintro (_ | ⟨f, hf⟩) β β' h
    · exact h none (by simp [cMFieldProperties_2, cMFieldProperties_3, mvPolynomialMatrix.evalIff])
    · have := h (some ⟨f / y, hm f hf⟩) (by
        ext i; fin_cases i <;> simp [cMFieldProperties_2, cMFieldProperties_3, mvPolynomialMatrix.evalIff]; field_simp)
      exact this
  · rintro (_ | ⟨e, he⟩)
    · exact Or.inl (by simp [cMFieldProperties_2, cMFieldProperties_3, mvPolynomialMatrix.evalIff])
    · refine Or.inr ⟨some ⟨y * e, (evalIffIff_2 hx hy).2 he⟩, ?_⟩
      ext i; fin_cases i <;> simp [cMFieldProperties_2, cMFieldProperties_3, mvPolynomialMatrix.evalIff]; ring
  · rintro (_ | ⟨e, he⟩) β β' h
    · exact h none (by simp [cMFieldProperties_2, cMFieldProperties_3, mvPolynomialMatrix.evalIff])
    · have := h (some ⟨y * e, (evalIffIff_2 hx hy).2 he⟩) (by
        ext i; fin_cases i <;> simp [cMFieldProperties_2, cMFieldProperties_3, mvPolynomialMatrix.evalIff]; ring)
      simp only [PartitionPath.dilate, mul_div_cancel_left₀ _ hy.ne'] at this
      exact this

end ArithmeticProofFramework.FlatRealization.FlatRecTheory

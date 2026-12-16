import P.ArithmeticHyperbolicity.PluriformHeightBounds.SubmoduleNumberFieldCondition
import P.ArithmeticHyperbolicity.PluriformHeightBounds.Arithmetic

noncomputable section

open MvPolynomial Arithmetic.V Arithmetic.V.SchemeSetting NumberField Module Height
open Arithmetic.BombieriLang.SumElimCompMemUnionTheory Arithmetic.BombieriLang.LastTotalWeightTheory

namespace Arithmetic.GeneralTypeModels

theorem isAlgebraicInProof_136 {k k' K : Type} [Field k] [Field k'] [Field K] [Algebra k K] [Algebra k' K]
    (A : IntermediateField k K) (B : IntermediateField k' K) (h : ∀ y ∈ A, IsAlgebraic B y) {a : K}
    (ha : IsAlgebraic A a) : IsAlgebraic B a := by
  let φ : A →+* algebraicClosure B K := A.val.toRingHom.codRestrict _ fun y => mem_algebraicClosure_iff.2 (h y y.2)
  have h₁ : IsAlgebraic (algebraicClosure B K) a :=
    ha.ringHom_of_comp_eq φ (RingHom.id K) φ.injective (by ext; rfl)
  exact h₁.restrictScalars B

theorem genIdentityIndMap : CharZeroMvPolynomialCondition_9 := by
  classical
  intro k K _ _ _ _ p m r r' τ f t D u S T₀ hk ht hτ rEqZero hg hfaImpl hD hu' hT₀
  have frames := BombieriLang.framesInProof_4
  have isAlgebraicHaveI := BombieriLang.hleadAlgebraMap
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨hZeroLeLogHeight_10, hu, hZeroLeLogHeight_4⟩ : ∃ hZeroLeLogHeight_10 : Finset K, (∀ β, BombieriLang.matrixDependent D (u β) ≠ 0 ∧ ∀ i, u β i ∈ hZeroLeLogHeight_10) ∧
      ∀ a ∈ hZeroLeLogHeight_10, a ∈ IntermediateField.adjoin k (Set.range τ ∪ Set.range f) :=
    ⟨Finset.univ.image fun βi : Fin r' × Fin p => u βi.1 βi.2,
      fun β => ⟨(hu' β).1, fun i => Finset.mem_image.2 ⟨(β, i), Finset.mem_univ _, rfl⟩⟩, fun a ha => by
        obtain ⟨βi, -, rfl⟩ := Finset.mem_image.1 ha
        exact (hu' _).2 _⟩
  set E := IntermediateField.adjoin k (Set.range τ ∪ Set.range f)
  set arithmeticSchemeSetting : Fin r → K := fun l => algebraMap k K (t l) with htKImpl
  set gt : Fin p ⊕ Fin r → K :=
    Sum.elim (fun l : Fin p => f l.succ / f 0) fun l : Fin r => algebraMap k K (t l)
  have hfE : ∀ i, f i ∈ E := fun i => IntermediateField.subset_adjoin k _ (Or.inr ⟨i, rfl⟩)
  have hAddLeLog : ∀ a : k, algebraMap k K a ∈ E := fun a => E.algebraMap_mem a
  have ht0Impl : ∀ l, arithmeticSchemeSetting l ≠ 0 := fun l => (map_ne_zero _).mpr (ht.1.ne_zero l)
  have hfne : ∀ i, f i ≠ 0 := by
    intro i
    refine Fin.cases rEqZero (fun l hl => ?_) i
    exact hg.ne_zero l (by simp [hl])
  obtain ⟨P, ι, t₀, ext, hFIdentity_2, hLeSupLeftIdentity, ht₀, fIdentity⟩ := algebraMapEqMatrixDependent hk t ht τ f hτ hfaImpl hfne D hD
  have hu0 : ∀ β i, u β i ≠ 0 := fun β i h0 => (hu β).1 (by
    unfold BombieriLang.matrixDependent
    exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0])
  have hmem : ∀ β i, ∃ y, ι y = u β i :=
    fun β i => RingHom.mem_range.mp (hFIdentity_2 _ (hZeroLeLogHeight_4 _ ((hu β).2 i)))
  choose subInProof_14 algebraMapRatFunc_6 using hmem
  have hJImpl : ∀ β, ι (P.matrixDet (ext (subInProof_14 β))) * ∏ l, arithmeticSchemeSetting l = BombieriLang.matrixDependent D (u β) := fun β => by
    have e : (fun i => ι (subInProof_14 β i)) = u β := funext (algebraMapRatFunc_6 β)
    have := (fIdentity (subInProof_14 β)).2.2
    rwa [e] at this
  have hZeroLeLogHeight_3 : ∀ β j, ext (subInProof_14 β) j ≠ 0 := by
    intro β j h
    rcases (fIdentity (subInProof_14 β)).2.1 j with ⟨i, hi⟩ | ⟨l, hl⟩
    · exact hu0 β i (by rw [← algebraMapRatFunc_6, hi, h, map_zero])
    · exact ht0Impl l (by rw [htKImpl]; dsimp only; rw [← ht₀, hl, h, map_zero])
  have fieldRangeInProof_3 : ∀ β, P.matrixDet (ext (subInProof_14 β)) ≠ 0 :=
    fun β h => (hu β).1 (by rw [← hJImpl β, h, map_zero, zero_mul])
  obtain ⟨h₁, sublatticeSub, -, hS⟩ := isAlgebraicHaveI K (Fin r) arithmeticSchemeSetting (S.image (algebraMap k K)) (by
    intro a ha
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp ha
    exact isAlgebraicGtAlgebraMap_3 t ht c)
  have halg : ∀ y ∈ E, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range gt)) y :=
    fun y hy => isAlgebraicGtAlgebraMap t ht τ f hτ hfaImpl hg hy
  obtain ⟨h₂, ToRCondition, -, hX⟩ :=
    isAlgebraicHaveI K (Fin p ⊕ Fin r) gt (Finset.univ.image fun i => ι (P.x i)) (by
      intro a ha
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
      exact halg _ (hLeSupLeftIdentity _))
  set ε : ℝ := 1 / (2 * (m * (P.M + 1) * |ToRCondition| * p + 1)) with univErase_21
  have hε : 0 < ε := by positivity
  have hκ : m * ε * (P.M + 1) * |ToRCondition| * p ≤ 1 / 2 := by
    have e : m * ε * (P.M + 1) * |ToRCondition| * p =
        (m * (P.M + 1) * |ToRCondition| * p) / (2 * (m * (P.M + 1) * |ToRCondition| * p + 1)) := by
      rw [univErase_21]
      ring
    rw [e, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨G₂, hG₂⟩ := frames P (Fin r') (fun β => ext (subInProof_14 β)) hZeroLeLogHeight_3 fieldRangeInProof_3 ε hε
  have hByIdentity_164 : ∀ i, gt i ∈ E := by
    rintro (l | l)
    · exact E.div_mem (hfE _) (hfE _)
    · exact hAddLeLog _
  obtain ⟨hZeroLeLogHeight_9, hGE, m₁, m₂, m₃, m₄, hMaxEqLeTrans, hAevalIdentityIdentity, hSubtypeIdentity_4, hZeroLeLogHeight_6, hZeroLeLogHeight_5, hQuotientAddGroup, hZeroLeLogHeight_8, m₁₂, hMaxEqLeTrans_7, hZeroLeLogHeight_7⟩ :
      ∃ G : Finset K, (∀ a ∈ G, a ∈ E) ∧ (∀ i, f i / f 0 ∈ G) ∧ (∀ i, f i ∈ G) ∧ (f 0)⁻¹ ∈ G ∧
        hZeroLeLogHeight_10 ⊆ G ∧ (∀ β i, (u β i)⁻¹ ∈ G) ∧ (∀ β, BombieriLang.matrixDependent D (u β) ∈ G) ∧
        (∀ β, (BombieriLang.matrixDependent D (u β))⁻¹ ∈ G) ∧ (∀ β, ι (P.matrixDet (ext (subInProof_14 β))) ∈ G) ∧
        (∀ l, arithmeticSchemeSetting l ∈ G) ∧ (∀ l, (arithmeticSchemeSetting l)⁻¹ ∈ G) ∧ (∀ c ∈ S, algebraMap k K c ∈ G) ∧
        ((aeval arithmeticSchemeSetting h₁)⁻¹ ∈ G ∧ (aeval gt h₂)⁻¹ ∈ G) ∧ (∀ i, ι (P.x i) ∈ G) ∧
        ∀ g ∈ G₂, ι g ∈ G := by
    let U : Finset K := Finset.univ.image (fun i => f i / f 0) ∪ Finset.univ.image f ∪
      {(f 0)⁻¹} ∪ hZeroLeLogHeight_10 ∪ (Finset.univ.image fun βi : Fin r' × Fin p => (u βi.1 βi.2)⁻¹) ∪
      (Finset.univ.image fun β => BombieriLang.matrixDependent D (u β)) ∪
      (Finset.univ.image fun β => (BombieriLang.matrixDependent D (u β))⁻¹) ∪
      (Finset.univ.image fun β => ι (P.matrixDet (ext (subInProof_14 β)))) ∪ Finset.univ.image arithmeticSchemeSetting ∪
      (Finset.univ.image fun l => (arithmeticSchemeSetting l)⁻¹) ∪ S.image (algebraMap k K) ∪
      {(aeval arithmeticSchemeSetting h₁)⁻¹, (aeval gt h₂)⁻¹} ∪ (Finset.univ.image fun i => ι (P.x i)) ∪ G₂.image ι
    refine ⟨U, ?_⟩
    simp only [U, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨?_, fun i => by simp, fun i => by simp, by simp, fun x hx => by simp [hx],
      fun β i => ?_, fun β => by simp, fun β => by simp, fun β => by simp, fun l => by simp,
      fun l => by simp, fun c hc => ?_, by simp, fun i => by simp, fun g hg => ?_⟩
    rotate_left
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <|
        Or.inl <| Or.inr ⟨(β, i), rfl⟩
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨c, hc, rfl⟩
    · exact Or.inr ⟨g, hg, rfl⟩
    intro a ha
    simp only [or_assoc] at ha
    rcases ha with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl | ha | ⟨βi, rfl⟩ | ⟨β, rfl⟩ | ⟨β, rfl⟩ | ⟨β, rfl⟩ |
      ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨c, -, rfl⟩ | rfl | rfl | ⟨i, rfl⟩ | ⟨y, -, rfl⟩
    · exact E.div_mem (hfE _) (hfE _)
    · exact hfE _
    · exact E.inv_mem (hfE _)
    · exact hZeroLeLogHeight_4 _ ha
    · exact E.inv_mem (hZeroLeLogHeight_4 _ ((hu _).2 _))
    · rw [← hJImpl]; exact E.mul_mem (hLeSupLeftIdentity _) (E.prod_mem fun l _ => hAddLeLog _)
    · rw [← hJImpl]; exact E.inv_mem (E.mul_mem (hLeSupLeftIdentity _) (E.prod_mem fun l _ => hAddLeLog _))
    · exact hLeSupLeftIdentity _
    · exact hAddLeLog _
    · exact E.inv_mem (hAddLeLog _)
    · exact hAddLeLog _
    · exact E.inv_mem (aevalMemAdjoin E arithmeticSchemeSetting (fun l => hAddLeLog _) h₁)
    · exact E.inv_mem (aevalMemAdjoin E gt hByIdentity_164 h₂)
    · exact hLeSupLeftIdentity _
    · exact hLeSupLeftIdentity _
  have hIntermediateFieldIdentity_26 : IntermediateField.adjoin k (Set.range τ) ≤ E := IntermediateField.adjoin.mono _ _ _ Set.subset_union_left
  obtain ⟨h₃, C₃, -, hfin⟩ := isAlgebraicHaveI K (Fin p ⊕ Fin r) gt (hZeroLeLogHeight_9 ∪ T₀) fun a ha =>
    (Finset.mem_union.1 ha).elim (fun h => halg a (hGE a h)) fun h =>
      isAlgebraicInProof_136 _ _ (fun y hy => halg y (hIntermediateFieldIdentity_26 hy)) (hT₀ a h)
  refine ⟨insert (aeval gt h₃)⁻¹ (hZeroLeLogHeight_9 ∪ T₀), fun a ha => Finset.mem_insert_of_mem (Finset.mem_union_right _ ha),
    fun a ha => ?_, fun C₁ d => ?_⟩
  · rcases Finset.mem_insert.1 ha with rfl | ha
    · exact Or.inr (E.inv_mem (aevalMemAdjoin E gt hByIdentity_164 h₃))
    · exact (Finset.mem_union.1 ha).elim (fun h => Or.inr (hGE a h)) Or.inl
  obtain ⟨C₂, hC₂⟩ := hG₂ d (Set.mem_univ d)
  refine ⟨|C₃| * (d + 2 * p * (m * ε * (P.M + 1) * |ToRCondition| * (d + 1) + m * |C₂| + 2 * m +
    |C₁| * (d + S.card * |sublatticeSub| * (d + 1) + 1)) + 1), fun F _ _ z B hd hB hG₀ hq injectiveAlgebraMap_26 a ha => ?_⟩
  have hA : ∀ a ∈ hZeroLeLogHeight_9, a ∈ z.A := fun a h => hG₀ a (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
  have hAevalEqMemInsertSelf : (aeval gt h₃)⁻¹ ∈ z.A := hG₀ _ (Finset.mem_insert_self _ _)
  have hfA : ∀ i, f i ∈ z.A := fun i => hA _ (m₂ i)
  have hZeroLeLogHeight_2 : (f 0)⁻¹ ∈ z.A := hA _ m₃
  have htA : ∀ l, arithmeticSchemeSetting l ∈ z.A := fun l => hA _ (hZeroLeLogHeight_5 l)
  have hEquivEqMul : ∀ l, (arithmeticSchemeSetting l)⁻¹ ∈ z.A := fun l => hA _ (hQuotientAddGroup l)
  have hByIdentity_314 : ∀ i, gt i ∈ z.A := by
    rintro (l | l)
    · exact hA _ (m₁ l.succ)
    · exact htA l
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  obtain ⟨a', b', hH⟩ := injectiveAlgebraMap_26
  have hMatrixDetIdentity_5 : ∀ β, ι (P.matrixDet (ext (subInProof_14 β))) ∈ z.A := fun β => hA _ (hZeroLeLogHeight_6 β)
  have hfsImpl := arithmeticLeLog_3 (fun β => z.val (BombieriLang.matrixDependent D (u β)))
    (fun β => z.val (ι (P.matrixDet (ext (subInProof_14 β))))) (fun β i => z.val (u β i))
    (fun β j => z.val (ι (ext (subInProof_14 β) j))) (fun l => z.val (arithmeticSchemeSetting l))
    (fun l => valuationNeZero z (ht0Impl l) (htA l) (hEquivEqMul l))
    (fun β => valuationNeZero z (hu β).1 (hA _ (hAevalIdentityIdentity β)) (hA _ (hSubtypeIdentity_4 β)))
    (fun β i => valuationNeZero z (hu0 β i) (hA _ (m₄ ((hu β).2 i))) (hA _ (hMaxEqLeTrans β i)))
    (fun β => by
      rw [← hJImpl β, algebraMapInProof_2 z (hMatrixDetIdentity_5 β) (prodIdentity_4 z Finset.univ arithmeticSchemeSetting htA).1,
        (prodIdentity_4 z Finset.univ arithmeticSchemeSetting htA).2])
    (fun β j => by
      rcases (fIdentity (subInProof_14 β)).2.1 j with ⟨i, hi⟩ | ⟨l, hl⟩
      · exact Or.inl ⟨i, by rw [← algebraMapRatFunc_6, hi]⟩
      · exact Or.inr ⟨l, by rw [← hl, ht₀]⟩) a' b'
  have hFV := hC₂ F hd (pull ι z) (fun g hg => show ι g ∈ z.A from hA _ (hZeroLeLogHeight_7 g hg))
    (fun q => by change ι (q : P.K) ∈ z.A; rw [map_ratCast]; exact hq q) a' b'
  simp only [pullIdentity_15] at hFV
  have hv0Impl : z.val (f 0) * z.val (f 0)⁻¹ = 1 := by
    rw [← algebraMapInProof_2 z (hfA 0) hZeroLeLogHeight_2, mul_inv_cancel₀ rEqZero, valuationEqOne]
  set H := logHeight fun i => z.val (f i)
  have hgh : ∀ l : Fin p, logHeight₁ (z.val (f l.succ / f 0)) ≤ H := fun l => by
    have hgvImpl : z.val (f l.succ / f 0) = z.val (f l.succ) / z.val (f 0) := by
      rw [div_eq_mul_inv, algebraMapInProof_2 z (hfA _) hZeroLeLogHeight_2, eq_div_iff (left_ne_zero_of_mul_eq_one hv0Impl),
        mul_assoc, mul_comm (z.val (f 0)⁻¹), hv0Impl, mul_one]
    rw [hgvImpl, logHeight₁_div_eq_logHeight]
    have : ![z.val (f l.succ), z.val (f 0)] = (fun i => z.val (f i)) ∘ ![l.succ, 0] := by
      ext i
      fin_cases i <;> rfl
    rw [this]
    exact logHeight_comp_le _ _
  set submoduleZMod_30 := ∑ l, logHeight₁ (z.val (arithmeticSchemeSetting l))
  have hY : ∑ i, logHeight₁ (z.val (gt i)) ≤ p * H + submoduleZMod_30 := by
    rw [Fintype.sum_sum_type]
    have h1 : ∑ l : Fin p, logHeight₁ (z.val (f l.succ / f 0)) ≤ ∑ _l : Fin p, H :=
      Finset.sum_le_sum fun l _ => hgh l
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact add_le_add h1 le_rfl
  have hY0Impl : 0 ≤ ∑ i, logHeight₁ (z.val (gt i)) :=
    Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  have tendstoFilter_6 : 0 ≤ submoduleZMod_30 := Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  have eqnsInProof_3 : logHeight (fun i => z.val (ι (P.x i))) ≤ (P.M + 1) * |ToRCondition| * (d + p * H + submoduleZMod_30) := by
    refine (heightBound_2 _).trans ?_
    have hi : ∀ i, logHeight₁ (z.val (ι (P.x i))) ≤ |ToRCondition| * (d + p * H + submoduleZMod_30) := fun i => by
      have := hX F z hByIdentity_314 (hA _ m₁₂.2) (ι (P.x i))
        (Set.mem_insert_of_mem _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
        (hA _ (hMaxEqLeTrans_7 i))
      rw [hdR] at this
      refine this.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans ?_)
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    refine (Finset.sum_le_sum fun i _ => hi i).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hSb : ∑ c ∈ S, logHeight₁ (z.val (algebraMap k K c)) ≤ S.card * |sublatticeSub| * (d + submoduleZMod_30) := by
    have hi : ∀ c ∈ S, logHeight₁ (z.val (algebraMap k K c)) ≤ |sublatticeSub| * (d + submoduleZMod_30) := fun c hc => by
      have := hS F z htA (hA _ m₁₂.1) (algebraMap k K c)
        (Set.mem_insert_of_mem _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hc)))
        (hA _ (hZeroLeLogHeight_8 c hc))
      rw [hdR] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    refine (Finset.sum_le_sum hi).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  have hL0Impl : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  rw [hdR] at hH
  have habs := logBound_15 (logHeight_nonneg _) (Finset.sum_nonneg fun c _ => zero_le_logHeight₁ _) tendstoFilter_6
    hB hL0Impl hε.le (Nat.cast_nonneg m)
    (by positivity) (abs_nonneg ToRCondition) (abs_nonneg sublatticeSub) (Nat.cast_nonneg _) (Nat.cast_nonneg d) hH hfsImpl
    hFV eqnsInProof_3 hSb hκ
  have hfaImpl := hfin F z hByIdentity_314 hAevalEqMemInsertSelf a (by simpa using ha) (hG₀ a ha)
  rw [hdR] at hfaImpl
  have := expBound_8 hY habs hfaImpl hY0Impl (Nat.cast_nonneg p) (Nat.cast_nonneg d) tendstoFilter_6 hB hL0Impl
  convert this using 1

end Arithmetic.GeneralTypeModels

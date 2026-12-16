import P.ArithmeticHyperbolicity.PluriformHeightBounds.FramesCharZero
import P.ArithmeticHyperbolicity.PluriformHeightBounds.AlgebraMapEqMatrixDependent
import P.ArithmeticHyperbolicity.PluriformHeightBounds.ArithmeticLeLog
import P.ArithmeticHyperbolicity.PluriformHeightBounds.IsAlgebraicGtAlgebraMap

noncomputable section

open MvPolynomial Arithmetic.V Arithmetic.V.SchemeSetting NumberField Module Height

namespace Arithmetic.BombieriLang.SumElimCompMemUnionTheory

open LastTotalWeightTheory

theorem prodIdentity_4 {K F : Type} [Field K] [Field F] (z : PointImpl K F) {ι : Type} (s : Finset ι)
    (x : ι → K) (hx : ∀ i, x i ∈ z.A) :
    (∏ i ∈ s, x i) ∈ z.A ∧ z.val (∏ i ∈ s, x i) = ∏ i ∈ s, z.val (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp [z.A.one_mem], by simp [valuationEqOne z]⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact ⟨z.A.mul_mem (hx i) ih.1, by rw [algebraMapInProof_2 z (hx i) ih.1, ih.2]⟩

theorem aevalMemAdjoin {k K ι : Type} [Field k] [Field K] [Algebra k K] (E : IntermediateField k K)
    (g : ι → K) (hg : ∀ i, g i ∈ E) (h : MvPolynomial ι ℤ) : aeval g h ∈ E := by
  induction h using MvPolynomial.induction_on with
  | C a => rw [aeval_C, eq_intCast]; exact E.intCast_mem a
  | add p q hp hq => rw [map_add]; exact E.add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact E.mul_mem hp (hg i)

theorem logBound_15 {H FS logBoundSubmoduleZMod X Sc submoduleZMod_30 inrInl L ε m M₁ ofRealIdentity C₁ C₂ cs s p d : ℝ} (hH : 0 ≤ H) (hSc : 0 ≤ Sc)
    (tendstoFilter_6 : 0 ≤ submoduleZMod_30) (isPreconnectedInProof_12 : 0 ≤ inrInl) (hL : 0 ≤ L) (hε : 0 ≤ ε) (hm : 0 ≤ m) (hM : 0 ≤ M₁)
    (hcx : 0 ≤ ofRealIdentity) (hcs : 0 ≤ cs) (hs : 0 ≤ s) (hd : 0 ≤ d)
    (h1 : H ≤ m * FS + C₁ * (d + Sc + inrInl)) (h2 : FS ≤ logBoundSubmoduleZMod + 2 * submoduleZMod_30)
    (h3 : logBoundSubmoduleZMod ≤ ε * X + C₂ * (1 + L)) (h4 : X ≤ M₁ * ofRealIdentity * (d + p * H + submoduleZMod_30))
    (h5 : Sc ≤ s * cs * (d + submoduleZMod_30)) (hκ : m * ε * M₁ * ofRealIdentity * p ≤ 1 / 2) :
    H ≤ 2 * (m * ε * M₁ * ofRealIdentity * (d + 1) + m * |C₂| + 2 * m + |C₁| * (d + s * cs * (d + 1) + 1)) *
      (1 + L + submoduleZMod_30 + inrInl) := by
  have e1 : C₁ * (d + Sc + inrInl) ≤ |C₁| * (d + Sc + inrInl) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have e2 : C₂ * (1 + L) ≤ |C₂| * (1 + L) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have e3Impl : ε * X ≤ ε * (M₁ * ofRealIdentity * (d + p * H + submoduleZMod_30)) := mul_le_mul_of_nonneg_left h4 hε
  have e4 : m * FS ≤ m * (ε * (M₁ * ofRealIdentity * (d + p * H + submoduleZMod_30)) + |C₂| * (1 + L) + 2 * submoduleZMod_30) :=
    mul_le_mul_of_nonneg_left (by linarith) hm
  have e5 : |C₁| * Sc ≤ |C₁| * (s * cs * (d + submoduleZMod_30)) := mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
  have e6 : m * ε * M₁ * ofRealIdentity * p * H ≤ 1 / 2 * H := mul_le_mul_of_nonneg_right hκ hH
  have e7Impl : H ≤ 2 * (m * ε * M₁ * ofRealIdentity * (d + submoduleZMod_30) + m * |C₂| * (1 + L) + 2 * m * submoduleZMod_30 +
      |C₁| * (d + s * cs * (d + submoduleZMod_30) + inrInl)) := by linarith
  have hQ : 1 ≤ 1 + L + submoduleZMod_30 + inrInl := by linarith
  have q1Impl : d ≤ d * (1 + L + submoduleZMod_30 + inrInl) := le_mul_of_one_le_right hd hQ
  have q2Impl : d + submoduleZMod_30 ≤ (d + 1) * (1 + L + submoduleZMod_30 + inrInl) := by linarith
  have f1 : m * ε * M₁ * ofRealIdentity * (d + submoduleZMod_30) ≤ m * ε * M₁ * ofRealIdentity * ((d + 1) * (1 + L + submoduleZMod_30 + inrInl)) :=
    mul_le_mul_of_nonneg_left q2Impl (by positivity)
  have f2 : m * |C₂| * (1 + L) ≤ m * |C₂| * (1 + L + submoduleZMod_30 + inrInl) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have f3Impl : 2 * m * submoduleZMod_30 ≤ 2 * m * (1 + L + submoduleZMod_30 + inrInl) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have f4 : s * cs * (d + submoduleZMod_30) ≤ s * cs * ((d + 1) * (1 + L + submoduleZMod_30 + inrInl)) :=
    mul_le_mul_of_nonneg_left q2Impl (by positivity)
  have f5 : |C₁| * (d + s * cs * (d + submoduleZMod_30) + inrInl) ≤
      |C₁| * ((d + s * cs * (d + 1) + 1) * (1 + L + submoduleZMod_30 + inrInl)) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  linarith

theorem expBound_8 {h H Y submoduleZMod_30 inrInl L A C₃ p d : ℝ} (hY : Y ≤ p * H + submoduleZMod_30)
    (hH : H ≤ 2 * A * (1 + L + submoduleZMod_30 + inrInl)) (hh : h ≤ C₃ * (d + Y)) (hY0Impl : 0 ≤ Y) (hp : 0 ≤ p)
    (hd : 0 ≤ d) (tendstoFilter_6 : 0 ≤ submoduleZMod_30) (isPreconnectedInProof_12 : 0 ≤ inrInl) (hL : 0 ≤ L) :
    h ≤ |C₃| * (d + 2 * p * A + 1) * (1 + L + submoduleZMod_30 + inrInl) := by
  have hQ : 1 ≤ 1 + L + submoduleZMod_30 + inrInl := by linarith
  have e1 : C₃ * (d + Y) ≤ |C₃| * (d + Y) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have e2 : p * H ≤ p * (2 * A * (1 + L + submoduleZMod_30 + inrInl)) := mul_le_mul_of_nonneg_left hH hp
  have e3Impl : d ≤ d * (1 + L + submoduleZMod_30 + inrInl) := le_mul_of_one_le_right hd hQ
  have e4 : d + Y ≤ (d + 2 * p * A + 1) * (1 + L + submoduleZMod_30 + inrInl) := by linarith
  have e5 : |C₃| * (d + Y) ≤ |C₃| * ((d + 2 * p * A + 1) * (1 + L + submoduleZMod_30 + inrInl)) :=
    mul_le_mul_of_nonneg_left e4 (abs_nonneg _)
  linarith

end Arithmetic.BombieriLang.SumElimCompMemUnionTheory

namespace Arithmetic.BombieriLang

open SumElimCompMemUnionTheory LastTotalWeightTheory

theorem framesCondition_3 : FramesCondition_2 := by
  classical
  intro frames logFinrankFinrank hMemSubtype isAlgebraicHaveI k K _ _ _ _ Y Δ p m r τ f t hk ht hΔ
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨rEqZero, hg⟩ := insertDistinct_2 Δ hΔ
  obtain ⟨hτ, hfaImpl, -⟩ := logFinrankFinrank k K Y Δ p m τ f hΔ
  obtain ⟨D, r', u, G₁, hZeroLeLogHeight_10, S, C₁, hD, hu, hZeroLeLogHeight_4, injectiveAlgebraMap_26⟩ := hMemSubtype k K Y Δ p m τ f hΔ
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
    unfold matrixDependent
    exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0])
  have hmem : ∀ β i, ∃ y, ι y = u β i :=
    fun β i => RingHom.mem_range.mp (hFIdentity_2 _ (hZeroLeLogHeight_4 _ ((hu β).2 i)))
  choose subInProof_14 algebraMapRatFunc_6 using hmem
  have hJImpl : ∀ β, ι (P.matrixDet (ext (subInProof_14 β))) * ∏ l, arithmeticSchemeSetting l = matrixDependent D (u β) := fun β => by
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
        hZeroLeLogHeight_10 ⊆ G ∧ (∀ β i, (u β i)⁻¹ ∈ G) ∧ (∀ β, matrixDependent D (u β) ∈ G) ∧
        (∀ β, (matrixDependent D (u β))⁻¹ ∈ G) ∧ (∀ β, ι (P.matrixDet (ext (subInProof_14 β))) ∈ G) ∧
        (∀ l, arithmeticSchemeSetting l ∈ G) ∧ (∀ l, (arithmeticSchemeSetting l)⁻¹ ∈ G) ∧ (∀ c ∈ S, algebraMap k K c ∈ G) ∧
        ((aeval arithmeticSchemeSetting h₁)⁻¹ ∈ G ∧ (aeval gt h₂)⁻¹ ∈ G) ∧ (∀ i, ι (P.x i) ∈ G) ∧
        ∀ g ∈ G₂, ι g ∈ G := by
    let U : Finset K := Finset.univ.image (fun i => f i / f 0) ∪ Finset.univ.image f ∪
      {(f 0)⁻¹} ∪ hZeroLeLogHeight_10 ∪ (Finset.univ.image fun βi : Fin r' × Fin p => (u βi.1 βi.2)⁻¹) ∪
      (Finset.univ.image fun β => matrixDependent D (u β)) ∪
      (Finset.univ.image fun β => (matrixDependent D (u β))⁻¹) ∪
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
  obtain ⟨h₃, C₃, -, hfin⟩ := isAlgebraicHaveI K (Fin p ⊕ Fin r) gt hZeroLeLogHeight_9 fun a ha => halg a (hGE a ha)
  refine ⟨G₁, insert (aeval gt h₃)⁻¹ hZeroLeLogHeight_9, fun i => Finset.mem_insert_of_mem (m₁ i), fun d => ?_⟩
  obtain ⟨C₂, hC₂⟩ := hG₂ d (Set.mem_univ d)
  refine ⟨|C₃| * (d + 2 * p * (m * ε * (P.M + 1) * |ToRCondition| * (d + 1) + m * |C₂| + 2 * m +
    |C₁| * (d + S.card * |sublatticeSub| * (d + 1) + 1)) + 1), fun F _ _ z T hd hdec hG₀ hq hgood a ha => ?_⟩
  have hA : ∀ a ∈ hZeroLeLogHeight_9, a ∈ z.A := fun a h => hG₀ a (Finset.mem_insert_of_mem h)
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
  obtain ⟨a', b', hH⟩ := injectiveAlgebraMap_26 F z T hdec (fun a h => hA a (m₄ h)) hgood
  have hMatrixDetIdentity_5 : ∀ β, ι (P.matrixDet (ext (subInProof_14 β))) ∈ z.A := fun β => hA _ (hZeroLeLogHeight_6 β)
  have hfsImpl := arithmeticLeLog_3 (fun β => z.val (matrixDependent D (u β)))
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
    (Finset.sum_nonneg fun c _ => zero_le_logHeight₁ _) hL0Impl hε.le (Nat.cast_nonneg m)
    (by positivity) (abs_nonneg ToRCondition) (abs_nonneg sublatticeSub) (Nat.cast_nonneg _) (Nat.cast_nonneg d) hH hfsImpl
    hFV eqnsInProof_3 hSb hκ
  have hfaImpl := hfin F z hByIdentity_314 hAevalEqMemInsertSelf a (Finset.mem_insert.mp ha) (hG₀ a ha)
  rw [hdR] at hfaImpl
  have := expBound_8 hY habs hfaImpl hY0Impl (Nat.cast_nonneg p) (Nat.cast_nonneg d) tendstoFilter_6
    (Finset.sum_nonneg fun c _ => zero_le_logHeight₁ _) hL0Impl
  convert this using 1

end Arithmetic.BombieriLang

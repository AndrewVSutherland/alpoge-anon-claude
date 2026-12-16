import P.ArithmeticHyperbolicity.SpecializationHeights.ArithmeticCondition
import P.ArithmeticHyperbolicity.BirationalValuations.ValNegMapRatCast
import P.ArithmeticHyperbolicity.BirationalValuations.CastRingHom
import P.ArithmeticHyperbolicity.BirationalValuations.IsAlgebraicGtCoord

noncomputable section

open MvPolynomial Arithmetic.V Arithmetic.V.SchemeSetting NumberField Module Height

namespace Arithmetic.BombieriLang.HwxValNegTheory

theorem valueNeZero_515 {k K : Type} [Field k] [Field K] [Algebra k K] {Y : Model k K} {Δ : ModelCountSizeEqnData Y} {p m : ℕ}
    {τ : Fin p → K} {f : Fin (p + 1) → K} (h : Δ.IndependentRatiosValuationSubring m τ f) : f 0 ≠ 0 := by
  intro h0
  exact h.2.1.1 (by simp [existsSubalgebraAlgebraicIndependent, h0])

theorem logNonneg (E : Type) [Field E] [NumberField E] : 0 ≤ Real.log |(discr E : ℝ)| := by
  apply Real.log_nonneg
  have := discr_ne_zero E
  exact_mod_cast Int.one_le_abs this

end Arithmetic.BombieriLang.HwxValNegTheory

namespace Arithmetic.BombieriLang

open HwxValNegTheory CiSupLeHasFiniteMulSupportTheory

theorem algRel : ArithmeticCondition_361 := by
  intro mvPolynomialIffValuation algRel_2 alg rel affineHeightBound_3 k K _ _ _ _ Y Δ p m e τ f q c hk hSLeUniv hc hq
  classical
  have rEqZero : f 0 ≠ 0 := valueNeZero_515 hSLeUniv
  obtain ⟨r, t, ht⟩ := existsIsTranscendenceBasis_4 hk
  obtain ⟨submoduleCompletion, EvalEvalCondition, hG0Impl, hrel⟩ := rel k K Y Δ p m r τ f t hk ht hSLeUniv
  let toAffinePoint_51 : Finset K := submoduleCompletion ∪ submoduleCompletion.image (·⁻¹) ∪ EvalEvalCondition ∪ Finset.univ.image (fun i => (Y.x i)⁻¹)
  obtain ⟨submonoidInProof, g1, hG1Impl, hSubmonoid_4, hptImpl⟩ := algRel_2 k K Y toAffinePoint_51
  refine ⟨submonoidInProof * q 0, g1 + e, hG1Impl.mul (hq 0).1, ?_, ?_⟩
  · rw [map_mul, (hq 0).2]
    exact mul_ne_zero hSubmonoid_4 (mul_ne_zero hc rEqZero)
  intro F _ _ T hF
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have hAevalEqDerivation := intermediateFieldInProof_51 hk hF
  obtain ⟨r', t', ht'⟩ := existsIsTranscendenceBasis_4 hAevalEqDerivation
  obtain ⟨h, MatrixConditionCondition, listHeightLog, hA⟩ := alg F (Fin r') t' (T ∪ Finset.univ.image (fun i => algebraMap k F (t i)))
    (fun a _ => isAlgebraicGtCoord ht' a)
  choose addSubgroupInProof_2 hCr using hrel
  let B : ℕ → ℝ := fun d => max MatrixConditionCondition 0 * (d + 1)
  let C : ℕ → ℝ := fun d => max (max (addSubgroupInProof_2 d) 0 * (1 + (r + T.card) * B d)) (B d)
  let ι := {a // a ∈ EvalEvalCondition} ⊕ ({c // c ∈ T} ⊕ (Fin r ⊕ Unit))
  have hfin := affineHeightBound_3 F ι r' t' C hAevalEqDerivation ht'
  have hSuccIdentity_5 : ∀ i : Fin p, f i.succ / f 0 ∈ EvalEvalCondition := fun i => hG0Impl i.succ
  refine (hfin.image (fun σ i => σ (Sum.inl ⟨f i.succ / f 0, hSuccIdentity_5 i⟩))).subset ?_
  rintro v ⟨y, hyp, polynomialEval_19, logHeightInProof_37, hvImpl⟩
  rw [map_mul] at polynomialEval_19
  have hAevalNeLeftNeZeroOfMul_2 : aeval y submonoidInProof ≠ 0 := left_ne_zero_of_mul polynomialEval_19
  have hAevalNeRightNeZeroOfMul_4 : aeval y (q 0) ≠ 0 := right_ne_zero_of_mul polynomialEval_19
  obtain ⟨s, hsTImpl, hsk, hsx⟩ := hptImpl F y hyp hAevalNeLeftNeZeroOfMul_2
  have hy0 : y 0 ≠ 0 := by
    intro h0
    apply hyp.1
    funext i
    rw [(hsx i).2, h0, zero_mul, Pi.zero_apply]
  have hOneLeMul_4 : ∀ a ∈ submoduleCompletion, a ∈ s.A ∧ a⁻¹ ∈ s.A := fun a ha =>
    ⟨hsTImpl a (by simp [toAffinePoint_51, ha]), hsTImpl _ (by
      simp only [toAffinePoint_51, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inl (Or.inr ⟨a, ha, rfl⟩)))⟩
  have hLogHeight_9 : ∀ a ∈ EvalEvalCondition, a ∈ s.A := fun a ha => hsTImpl a (by simp [toAffinePoint_51, ha])
  have levelInProof_20 : ∀ i, (Y.x i)⁻¹ ∈ s.A := fun i => hsTImpl _ (by simp [toAffinePoint_51])
  have hqyImpl : ∀ j, aeval y (q j) = y 0 ^ e * s.val (c * f j) := fun j => by
    rw [← (hq j).2]
    exact (aevalIdentity_209 s hsk Y.x y hsx (hq j).1).2
  have hMaximalIdealIdentity : ∀ j, c * f j ∈ s.A := fun j => by
    rw [← (hq j).2]
    exact (aevalIdentity_209 s hsk Y.x y hsx (hq j).1).1
  let σ : ι → F := fun
    | Sum.inl a => s.val a.1
    | Sum.inr (Sum.inl c') => c'.1
    | Sum.inr (Sum.inr (Sum.inl i)) => algebraMap k F (t i)
    | Sum.inr (Sum.inr (Sum.inr _)) => (aeval t' h)⁻¹
  refine ⟨σ, ?_, ?_⟩
  · intro E _ _ π hπ logHeightInProof_29 hDivMulCancelIdentity_2 i
    have hL := logNonneg E
    set L := Real.log |(discr E : ℝ)|
    set d := finrank ℚ E
    set H := ∑ j, logHeight₁ (π.val (t' j))
    have hH : 0 ≤ H := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
    have hinv : (aeval t' h)⁻¹ ∈ π.A := hDivMulCancelIdentity_2 (Sum.inr (Sum.inr (Sum.inr ())))
    have hB0 : 0 ≤ B d := mul_nonneg (le_max_right _ _) (by positivity)
    have hB : ∀ X, X ≤ MatrixConditionCondition * (d + H) → X ≤ B d * (1 + L + H) := by
      intro X hX
      have h1 : MatrixConditionCondition * (d + H) ≤ max MatrixConditionCondition 0 * (d + H) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have h2 : (d : ℝ) + H ≤ (d + 1) * (1 + L + H) := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 (le_max_right MatrixConditionCondition 0)
      calc X ≤ max MatrixConditionCondition 0 * (d + H) := hX.trans h1
        _ ≤ max MatrixConditionCondition 0 * ((d + 1) * (1 + L + H)) := h3
        _ = B d * (1 + L + H) := by simp only [B]; ring
    have halg : ∀ a ∈ T ∪ Finset.univ.image (fun i => algebraMap k F (t i)), a ∈ π.A →
        logHeight₁ (π.val a) ≤ B d * (1 + L + H) := fun a ha logHeightInProof_25 =>
      hB _ (hA E π logHeightInProof_29 hinv a (Set.mem_insert_of_mem _ ha) logHeightInProof_25)
    have hBC : B d * (1 + L + H) ≤ C d * (1 + L + H) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    rcases i with ⟨a, ha⟩ | ⟨c', hc'⟩ | i | ⟨⟩
    · have hInrIdentity_16 : ∀ c ∈ T, c ∈ π.A := fun c hc => hDivMulCancelIdentity_2 (Sum.inr (Sum.inl ⟨c, hc⟩))
      have key := hCr d E (comp π s) (T.image π.val) rfl
        (fun a ha => aMembership_22 hπ (hOneLeMul_4 a ha).1 (hOneLeMul_4 a ha).2)
        (fun a ha => iffIff_2.2 ⟨hLogHeight_9 a ha, hDivMulCancelIdentity_2 (Sum.inl ⟨a, ha⟩)⟩) (algebraMapMapRatCastMem hπ hsk)
        (fun w hw => castRingHomInProof_2 mvPolynomialIffValuation Δ s hπ y T hsk hsx hy0 levelInProof_20 hInrIdentity_16 logHeightInProof_37 w
          (fun c hc => hw _ (Finset.mem_image_of_mem _ hc))) a ha
      simp only [pointEqIffIffEq, hsk] at key
      have hS1 : ∑ i, logHeight₁ (π.val (algebraMap k F (t i))) ≤ r * (B d * (1 + L + H)) := by
        have := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
          halg (algebraMap k F (t i)) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) (hDivMulCancelIdentity_2 (Sum.inr (Sum.inr (Sum.inl i))))
        simpa using this
      have hS2 : ∑ c ∈ T.image π.val, logHeight₁ c ≤ T.card * (B d * (1 + L + H)) := by
        refine (Finset.sum_image_le_of_nonneg fun _ _ => zero_le_logHeight₁ _).trans ?_
        have := Finset.sum_le_sum (s := T) fun c hc => halg c (Finset.mem_union_left _ hc) (hInrIdentity_16 c hc)
        simpa using this
      have hW : 1 + L ≤ 1 + L + H := by linarith
      have hK : 0 ≤ ((r : ℝ) + T.card) * B d := mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hB0
      have hX : 1 + L + ∑ i, logHeight₁ (π.val (algebraMap k F (t i))) + ∑ c ∈ T.image π.val, logHeight₁ c ≤
          (1 + (r + T.card) * B d) * (1 + L + H) := by nlinarith
      have hS : 0 ≤ 1 + L + ∑ i, logHeight₁ (π.val (algebraMap k F (t i))) +
          ∑ c ∈ T.image π.val, logHeight₁ c := by positivity
      calc logHeight₁ (π.val (s.val a)) ≤ addSubgroupInProof_2 d * (1 + L + ∑ i, logHeight₁ (π.val (algebraMap k F (t i))) +
            ∑ c ∈ T.image π.val, logHeight₁ c) := key
        _ ≤ max (addSubgroupInProof_2 d) 0 * (1 + L + ∑ i, logHeight₁ (π.val (algebraMap k F (t i))) +
            ∑ c ∈ T.image π.val, logHeight₁ c) := mul_le_mul_of_nonneg_right (le_max_left _ _) hS
        _ ≤ max (addSubgroupInProof_2 d) 0 * ((1 + (r + T.card) * B d) * (1 + L + H)) :=
            mul_le_mul_of_nonneg_left hX (le_max_right _ _)
        _ = max (addSubgroupInProof_2 d) 0 * (1 + (r + T.card) * B d) * (1 + L + H) := by ring
        _ ≤ C d * (1 + L + H) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · exact (halg c' (Finset.mem_union_left _ hc') (hDivMulCancelIdentity_2 (Sum.inr (Sum.inl ⟨c', hc'⟩)))).trans hBC
    · exact (halg _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) (hDivMulCancelIdentity_2 (Sum.inr (Sum.inr (Sum.inl i))))).trans hBC
    · exact (hB _ (hA E π logHeightInProof_29 hinv _ (Set.mem_insert _ _) hinv)).trans hBC
  · funext i
    have h1 := hvImpl i
    rw [hqyImpl, hqyImpl] at h1
    have hmem : f i.succ / f 0 ∈ s.A := hLogHeight_9 _ (hSuccIdentity_5 i)
    have h2 : c * f i.succ = c * f 0 * (f i.succ / f 0) := by field_simp
    rw [h2, algebraMapInProof_2 s (hMaximalIdealIdentity 0) hmem] at h1
    have hNeInProof : y 0 ^ e * s.val (c * f 0) ≠ 0 := by
      rw [← hqyImpl]
      exact hAevalNeRightNeZeroOfMul_4
    exact mul_right_cancel₀ hNeInProof (by rw [h1]; ring)

end Arithmetic.BombieriLang

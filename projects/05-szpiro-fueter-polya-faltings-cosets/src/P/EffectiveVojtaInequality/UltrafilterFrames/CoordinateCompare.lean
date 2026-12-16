module
public import P.EffectiveVojtaInequality.UltrafilterFrames.Dominates

@[expose] public section

noncomputable section
namespace Arithmetic.V.CharZeroCondition
open NumberField Height Module AbcStatement MvPolynomial

section Values
variable {K F : Type} [Field K] [Field F]

private lemma pointEq (z : PointImpl K F) {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  unfold PointImpl.val; simp [h]

private lemma valueEqZero_2 (z : PointImpl K F) : z.val 0 = 0 := by
  rw [pointEq z (zero_mem _)]; exact map_zero z.φ

private lemma valuationEqOne (z : PointImpl K F) : z.val 1 = 1 := by
  rw [pointEq z (one_mem _)]; exact map_one z.φ

private lemma valuationNeZero (z : PointImpl K F) {y : K} (hy : y ≠ 0) (h : y ∈ z.A) (h' : y⁻¹ ∈ z.A) : z.val y ≠ 0 := by
  have key : z.φ ⟨y, h⟩ * z.φ ⟨y⁻¹, h'⟩ = 1 := by
    rw [← map_mul, ← map_one z.φ]; congr 1; exact Subtype.ext (mul_inv_cancel₀ hy)
  rw [pointEq z h]; exact left_ne_zero_of_mul_eq_one key

end Values

private lemma pairMatrixEq (P : Pair) (u : Fin P.n → P.K) : matrixDet_2 P.aevalEqPolynomial u = P.matrixDet u := by
  rw [matrixDet_2, Pair.matrixDet, ← Matrix.det_transpose]; rfl

private lemma intermediateFieldGen (P : Pair) : (⊤ : IntermediateField ℚ P.K).FG := by
  classical
  exact ⟨Finset.univ.image P.x, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, P.hIntermediateFieldEqTop]⟩

private lemma valueEqZero_902 {F B ι : Type} [Field F] [NumberField F] [IsEmpty ι] (u : B → ι → F)
    (a : InfinitePlace F → B) (b : FinitePlace F → B) : infinitePlaceMult (fun _ => (1 : F)) u a b = 0 := by
  simp [infinitePlaceMult]

private lemma logNonneg_2 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F))

private lemma evalIffBound_5 (coordinate : NumberFieldLogHeightCondition_5) (P : Pair) {F : Type} [Field F] [NumberField F]
    (z : PointImpl P.K F) (i : Fin (P.M + 1)) : ht (z.val (P.x i)) ≤ evalIff P z := by
  have h0 : z.val (P.x 0) = 1 := by rw [P.x_zero, valuationEqOne]
  unfold ht evalIff
  gcongr
  exact coordinate F P.M (fun i => z.val (P.x i)) h0 i

private abbrev MatrixDetCarrier (P : Pair) (𝒰 : FramesImpl P) (X : FieldCharZeroCharZeroContractionData) (ι : P.K →+* X.K) : Type :=
  {p : 𝒰.B × (Fin X.s → Fin P.n) // matrixDet_2 X.D (ι ∘ 𝒰.u p.1 ∘ p.2) ≠ 0}

private lemma mvPolynomialDistinct_11 (𝒟 : Set ℕ) (gate : MatrixDetNumberFieldCondition 𝒟) (P : Pair) (𝒰 : FramesImpl P) (X : FieldCharZeroCharZeroContractionData)
    (ι : P.K →+* X.K) [Fintype (MatrixDetCarrier P 𝒰 X ι)] :
    ∃ subringMvPolynomial Gg : Finset X.K, (∀ y ∈ subringMvPolynomial, y ∈ X.κ) ∧ ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ, ∀ d ∈ 𝒟, ∀ c > (0 : ℝ),
      ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (z : PointImpl X.K F) (J : ℝ),
        0 < J → (∀ g ∈ Gg, g ∈ z.A) → 1 + Real.log |(discr F : ℝ)| ≤ ρ * J →
        (∀ y ∈ subringMvPolynomial, ht (z.val y) ≤ ρ * J) → (∀ g ∈ Gg, ht (z.val g) ≤ C * J) → ∀ a b,
        δ * d * J ≤ infinitePlaceMult (fun β : MatrixDetCarrier P 𝒰 X ι => z.val (matrixDet_2 X.D (ι ∘ 𝒰.u β.1.1 ∘ β.1.2)))
          (fun β i => z.val (ι (𝒰.u β.1.1 (β.1.2 i)))) a b →
        ∃ H : MvPolynomial (Fin X.s) F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ c * J) ∧
          eval (fun i => z.val (X.T i)) H = 0 := by
  rcases Nat.eq_zero_or_pos X.s with hs | hs
  · refine ⟨∅, ∅, by simp, fun δ hδ C => ⟨0, fun d _ c _ => ⟨1, one_pos, ?_⟩⟩⟩
    intro F _ _ hd z J hJImpl _ _ _ _ a b hle
    have : IsEmpty (Fin X.s) := by rw [hs]; infer_instance
    have h1 : (fun β : MatrixDetCarrier P 𝒰 X ι => z.val (matrixDet_2 X.D (ι ∘ 𝒰.u β.1.1 ∘ β.1.2))) = fun _ => 1 := by
      funext β; rw [matrixDet_2, Matrix.det_isEmpty, valuationEqOne]
    rw [h1, valueEqZero_902] at hle
    have hDPos : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
    exact absurd hle (not_le.mpr (mul_pos (mul_pos hδ hDPos) hJImpl))
  · obtain ⟨subringMvPolynomial, Gg, hAddIdentity_10, -, -, hg⟩ := gate X hs (MatrixDetCarrier P 𝒰 X ι) (fun β => ι ∘ 𝒰.u β.1.1 ∘ β.1.2)
      (fun β i => (map_ne_zero ι).mpr (𝒰.ne_zero _ _)) (fun β => β.2)
    refine ⟨subringMvPolynomial, Gg, hAddIdentity_10, fun δ hδ C => ?_⟩
    obtain ⟨e, he⟩ := hg δ hδ C
    refine ⟨e, fun d hd c hc => ?_⟩
    obtain ⟨ρ, hρ, h⟩ := he d hd c hc
    exact ⟨ρ, hρ, fun F _ _ hF z J _ hG hD hS hC a b hle => h F hF z J hG hD hS hC a b hle⟩

theorem coordinateCompare : FramesCondition_7 := by
  intro mvPolynomialDistinct coordinate compare contraction 𝒟 gate P 𝒰 ε hε γ _ X c ι T₀ hκ hT hgen
  classical
  obtain ⟨EvalEvalCondition, C0, hC0Impl, hR0Impl⟩ := mvPolynomialDistinct P.K (Fin (P.M + 1)) P.x (Finset.univ.image 𝒰.gen)
    (fun f _ => by rw [P.hIntermediateFieldEqTop]; exact IntermediateField.mem_top)
  obtain ⟨ψ, Sc, Gc, N, hContractionNeZero, -, -, hcon⟩ := contraction X P.K (intermediateFieldGen P) ι P.n P.aevalEqPolynomial T₀ hT 𝒰.B 𝒰.u 𝒰.ne_zero
    (fun a => by rw [pairMatrixEq]; exact 𝒰.valueNeZero_18 a)
  obtain ⟨subringMvPolynomial, Gg, hAddIdentity_10, hg⟩ := mvPolynomialDistinct_11 𝒟 gate P 𝒰 X ι
  obtain ⟨submonoidInProof, C1, hcomapImpl, hR1⟩ := mvPolynomialDistinct X.K γ c (Sc ∪ subringMvPolynomial) (fun f hf => by
    rw [← hκ]; rcases Finset.mem_union.1 hf with h | h
    exacts [hContractionNeZero f h, hAddIdentity_10 f h])
  obtain ⟨G2, C2Impl, submoduleMatrix_8, hR2Impl⟩ := mvPolynomialDistinct X.K (γ ⊕ 𝒰.CardCarrier) (Sum.elim c (ι ∘ 𝒰.gen)) Gg
    (fun f _ => by rw [hgen]; exact IntermediateField.mem_top)
  obtain ⟨subgroupInProof_27, hIdealIdentityNotMem, hGj⟩ : ∃ subgroupInProof_27 : Finset P.K, (∀ β i, 𝒰.u β i ∈ subgroupInProof_27) ∧ ∀ β, P.matrixDet (𝒰.u β) ∈ subgroupInProof_27 :=
    ⟨Finset.univ.image (fun q : 𝒰.B × Fin P.n => 𝒰.u q.1 q.2) ∪ Finset.univ.image (fun β => P.matrixDet (𝒰.u β)),
      fun β i => Finset.mem_union_left _ (Finset.mem_image_of_mem (fun q : 𝒰.B × Fin P.n => 𝒰.u q.1 q.2)
        (Finset.mem_univ (β, i))),
      fun β => Finset.mem_union_right _ (Finset.mem_image_of_mem (fun β => P.matrixDet (𝒰.u β))
        (Finset.mem_univ β))⟩
  set cardInProof_147 : ℝ := (Fintype.card γ : ℝ)
  set A : ℝ := C1 * (1 + cardInProof_147)
  have hA : 0 ≤ A := mul_nonneg hcomapImpl (by positivity)
  obtain ⟨e, he⟩ := hg (ε / 2) (by positivity)
    (C2Impl * (1 + cardInProof_147 + Fintype.card 𝒰.CardCarrier * (C0 * (P.M + 2))))
  refine ⟨EvalEvalCondition ∪ subgroupInProof_27 ∪ subgroupInProof_27.image (·⁻¹), Gc ∪ Gg ∪ submonoidInProof ∪ G2, e, fun d hd η hη => ?_⟩
  obtain ⟨hCoordinate_2, rankOneInProof_2, hgd⟩ := he d hd η hη
  have hA1 : 0 < A + 1 := by linarith
  have hN1 : 0 < (N : ℝ) + Sc.card * A + 1 := by positivity
  obtain ⟨ρ, kInProof, algebraMapInProof_148, algebraMapInProof_151, hLe_69⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ρ * (A + 1) ≤ hCoordinate_2 ∧
      ρ * (N + Sc.card * A + 1) ≤ ε / 2 :=
    ⟨min 1 (min (hCoordinate_2 / (A + 1)) ((ε / 2) / (N + Sc.card * A + 1))),
      lt_min one_pos (lt_min (div_pos rankOneInProof_2 hA1) (div_pos (by positivity) hN1)), min_le_left _ _,
      (le_div_iff₀ hA1).1 ((min_le_right _ _).trans (min_le_left _ _)),
      (le_div_iff₀ hN1).1 ((min_le_right _ _).trans (min_le_right _ _))⟩
  refine ⟨ρ, kInProof, ?_⟩
  intro F _ _ hF z₀ z hG₀ hG hcompat hcst hContradiction
  obtain ⟨hdisc, a, b, hab⟩ := hContradiction
  have hCoeffMemSubring : ∀ g ∈ Gc, g ∈ z.A := fun g h => hG g (by simp [h])
  have hFInProof : ∀ g ∈ Gg, g ∈ z.A := fun g h => hG g (by simp [h])
  have hG1Impl : ∀ g ∈ submonoidInProof, g ∈ z.A := fun g h => hG g (by simp [h])
  have hG2Impl : ∀ g ∈ G2, g ∈ z.A := fun g h => hG g (by simp [h])
  have hG0Impl : ∀ g ∈ EvalEvalCondition, g ∈ z₀.A := fun g h => hG₀ g (by simp [h])
  have hvalImpl : ∀ y ∈ subgroupInProof_27, y ≠ 0 → z₀.val y ≠ 0 := fun y hy hy0 => valuationNeZero z₀ hy0
    (hG₀ y (Finset.mem_union_left _ (Finset.mem_union_right _ hy)))
    (hG₀ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)))
  set s0 := evalIff P z₀ with evalIff_76
  have hDPos : (0 : ℝ) < d := by rw [← hF]; exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hLogEqS : 1 ≤ ρ * s0 := le_trans (by linarith [logNonneg_2 F]) hdisc
  have hLtOfNotGeIdentity : 0 < s0 := lt_of_not_ge fun h => by
    have := mul_nonpos_of_nonneg_of_nonpos kInProof.le h; linarith
  have hs0 : 1 ≤ s0 := by have := mul_le_mul_of_nonneg_right algebraMapInProof_148 hLtOfNotGeIdentity.le; linarith
  have hIteratedPreimageMembership : ∑ j, ht (z.val (c j)) ≤ cardInProof_147 * (ρ * s0) := by
    calc ∑ j, ht (z.val (c j)) ≤ ∑ _j : γ, ρ * s0 := Finset.sum_le_sum fun j _ => hcst j
      _ = cardInProof_147 * (ρ * s0) := by simp [cardInProof_147]
  have hS1 : ∀ f ∈ Sc ∪ subringMvPolynomial, ht (z.val f) ≤ A * (ρ * s0) := fun f hf =>
    calc ht (z.val f) ≤ C1 * (1 + ∑ j, ht (z.val (c j))) := hR1 F z hG1Impl f hf
      _ ≤ C1 * ((1 + cardInProof_147) * (ρ * s0)) := mul_le_mul_of_nonneg_left (by linarith) hcomapImpl
      _ = A * (ρ * s0) := by ring
  obtain ⟨a', b', hab'⟩ := compare F 𝒰.B (MatrixDetCarrier P 𝒰 X ι) (Fin P.n) (Fin X.s) Sc
    (fun β => z₀.val (P.matrixDet (𝒰.u β))) (fun β i => z₀.val (𝒰.u β i))
    (fun β => z.val (matrixDet_2 X.D (ι ∘ 𝒰.u β.1.1 ∘ β.1.2))) (fun β i => z.val (ι (𝒰.u β.1.1 (β.1.2 i))))
    (fun k => z.val k) (z.val ψ) N (hcon F z hCoeffMemSubring).1 (fun β => hvalImpl _ (hGj β) (𝒰.valueNeZero_18 β))
    (fun β i => hvalImpl _ (hIdealIdentityNotMem β i) (𝒰.ne_zero β i)) (fun w μ hμ hk β => by
      obtain ⟨e', hNeInProof, h1, h3⟩ := (hcon F z hCoeffMemSubring).2 w μ hμ (fun y hy => hk ⟨y, hy⟩) β
      have hj : z.val (ι (matrixDet_2 P.aevalEqPolynomial (𝒰.u β))) = z₀.val (P.matrixDet (𝒰.u β)) := by
        rw [pairMatrixEq]; exact hcompat (Sum.inr (Sum.inr β))
      refine ⟨⟨(β, e'), fun h0 => hNeInProof (by rw [h0, valueEqZero_2])⟩,
        fun i' => ⟨e' i', hcompat (Sum.inr (Sum.inl (β, e' i')))⟩, ?_, ?_⟩
      · rw [← hj]; exact h1
      · intro hw; rw [← hj]; exact h3 hw) a b
  rw [hF] at hab'
  have hlh : logHeight (fun i => z₀.val (P.x i)) = d * s0 := by
    rw [evalIff_76, evalIff, hF]; field_simp
  rw [hlh] at hab
  have hK : (N : ℝ) + ∑ k : Sc, ht (z.val k) ≤ ε / 2 * s0 := by
    have e1 : ∑ k : Sc, ht (z.val k) ≤ Sc.card * (A * (ρ * s0)) := by
      calc ∑ k : Sc, ht (z.val k) ≤ ∑ _k : Sc, A * (ρ * s0) :=
            Finset.sum_le_sum fun k _ => hS1 k (Finset.mem_union_left _ k.2)
        _ = Sc.card * (A * (ρ * s0)) := by simp
    have e2 : (N : ℝ) ≤ N * (ρ * s0) := le_mul_of_one_le_right (Nat.cast_nonneg _) hLogEqS
    have e3Impl : ((N : ℝ) + Sc.card * A) * ρ ≤ ε / 2 := by linarith
    have e4 : ((N : ℝ) + Sc.card * A) * (ρ * s0) ≤ ε / 2 * s0 := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right e3Impl hLtOfNotGeIdentity.le
    linarith
  have hfin : ε / 2 * d * s0 ≤ infinitePlaceMult (fun β : MatrixDetCarrier P 𝒰 X ι => z.val (matrixDet_2 X.D (ι ∘ 𝒰.u β.1.1 ∘ β.1.2)))
      (fun β i => z.val (ι (𝒰.u β.1.1 (β.1.2 i)))) a' b' := by
    have := mul_le_mul_of_nonneg_left hK hDPos.le
    linarith
  have hMem_27 : 0 ≤ ρ * A := mul_nonneg kInProof.le hA
  have hCoordinate : ρ ≤ hCoordinate_2 := by linarith
  have hD : 1 + Real.log |(discr F : ℝ)| ≤ hCoordinate_2 * s0 :=
    hdisc.trans (mul_le_mul_of_nonneg_right hCoordinate hLtOfNotGeIdentity.le)
  have hMulIdentity_330 : ∀ y ∈ subringMvPolynomial, ht (z.val y) ≤ hCoordinate_2 * s0 := fun y hy => by
    have := hS1 y (Finset.mem_union_right _ hy)
    have h2 : A * ρ ≤ hCoordinate_2 := by linarith
    have h4 := mul_le_mul_of_nonneg_right h2 hLtOfNotGeIdentity.le
    linarith
  have hx : ∑ k, ht (z₀.val (P.x k)) ≤ (P.M + 1) * s0 := by
    calc ∑ k, ht (z₀.val (P.x k)) ≤ ∑ _k : Fin (P.M + 1), s0 := Finset.sum_le_sum fun k _ => evalIffBound_5 coordinate P z₀ k
      _ = (P.M + 1) * s0 := by simp
  have hgen' : ∀ i, ht (z₀.val (𝒰.gen i)) ≤ C0 * (P.M + 2) * s0 := fun i =>
    calc ht (z₀.val (𝒰.gen i)) ≤ C0 * (1 + ∑ k, ht (z₀.val (P.x k))) :=
          hR0Impl F z₀ hG0Impl _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      _ ≤ C0 * ((P.M + 2) * s0) := mul_le_mul_of_nonneg_left (by linarith) hC0Impl
      _ = C0 * (P.M + 2) * s0 := by ring
  have hExpSymNonneg : ∀ g ∈ Gg, ht (z.val g) ≤ C2Impl * (1 + cardInProof_147 + Fintype.card 𝒰.CardCarrier * (C0 * (P.M + 2))) * s0 :=
    fun g hg => by
      have h1 := hR2Impl F z hG2Impl g hg
      rw [Fintype.sum_sum_type] at h1
      have h2 : ∑ i : 𝒰.CardCarrier, ht (z.val (Sum.elim c (ι ∘ 𝒰.gen) (Sum.inr i))) ≤
          Fintype.card 𝒰.CardCarrier * (C0 * (P.M + 2) * s0) := by
        calc _ ≤ ∑ _i : 𝒰.CardCarrier, C0 * (P.M + 2) * s0 := Finset.sum_le_sum fun i _ => by
              simp only [Sum.elim_inr, Function.comp_apply]; rw [hcompat i]; exact hgen' i
          _ = _ := by simp
      have h3 : ∑ j : γ, ht (z.val (Sum.elim c (ι ∘ 𝒰.gen) (Sum.inl j))) ≤ cardInProof_147 * s0 := by
        simp only [Sum.elim_inl]
        have := mul_le_mul_of_nonneg_right algebraMapInProof_148 hLtOfNotGeIdentity.le
        have hUnivIdentity_10 : 0 ≤ cardInProof_147 := by positivity
        exact hIteratedPreimageMembership.trans (mul_le_mul_of_nonneg_left (by linarith) hUnivIdentity_10)
      calc ht (z.val g) ≤ C2Impl * (1 + (∑ j : γ, ht (z.val (Sum.elim c (ι ∘ 𝒰.gen) (Sum.inl j))) +
            ∑ i : 𝒰.CardCarrier, ht (z.val (Sum.elim c (ι ∘ 𝒰.gen) (Sum.inr i))))) := h1
        _ ≤ C2Impl * ((1 + cardInProof_147 + Fintype.card 𝒰.CardCarrier * (C0 * (P.M + 2))) * s0) :=
            mul_le_mul_of_nonneg_left (by linarith) submoduleMatrix_8
        _ = _ := by ring
  exact hgd F hF z s0 hLtOfNotGeIdentity hFInProof hD hMulIdentity_330 hExpSymNonneg a' b' hfin

end Arithmetic.V.CharZeroCondition

module
public import P.FaltingsHeightBounds.SmoothPlaceValuations.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.SmoothPlaceValuations.AlgebraicIndependentMatroid2
public import P.FaltingsHeightBounds.SmoothPlaceValuations.LetISubtype
public import P.FaltingsHeightBounds.SmoothPlaceValuations.LetIToAlgebra
public import P.FaltingsHeightBounds.SmoothPlaceValuations.AlgebraicClosureAlgebraMap
public import P.FaltingsHeightBounds.SmoothPlaceValuations.Subring2

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces.ValuationFilterCondition_2
open Dual IsLocalRing
open scoped NNReal

section ZModCarrier
variable {Φ : Type} [Field Φ] (w : Valuation Φ ℝ≥0)

private theorem huHcardEqResidue_2 {x : Φ} (h : w x ≤ 1) : huHcard w x = residue w.valuationSubring ⟨x, h⟩ := dif_pos h

private theorem huHcardEqZero_2 {x : Φ} (h : ¬w x ≤ 1) : huHcard w x = 0 := dif_neg h

private theorem residueEqZero_5 {x : Φ} (h : w x ≤ 1) : huHcard w x = 0 ↔ w x < 1 := by
  rw [huHcardEqResidue_2 w h, residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]

private theorem coeffEqZero_4 : huHcard w 0 = 0 := (residueEqZero_5 w (by simp)).2 (by simp)

private theorem huHcardEqOne : huHcard w 1 = 1 := by
  rw [huHcardEqResidue_2 w (by simp)]
  exact map_one (residue w.valuationSubring)

private theorem huHcardIdentity {x y : Φ} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    huHcard w (x + y) = huHcard w x + huHcard w y := by
  rw [huHcardEqResidue_2 w hx, huHcardEqResidue_2 w hy, huHcardEqResidue_2 w ((w.map_add x y).trans (max_le hx hy))]
  exact map_add (residue w.valuationSubring) ⟨x, hx⟩ ⟨y, hy⟩

private theorem huHcardIdentity_2 {x y : Φ} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    huHcard w (x * y) = huHcard w x * huHcard w y := by
  rw [huHcardEqResidue_2 w hx, huHcardEqResidue_2 w hy, huHcardEqResidue_2 w ((w.map_mul x y).trans_le (mul_le_one' hx hy))]
  exact map_mul (residue w.valuationSubring) ⟨x, hx⟩ ⟨y, hy⟩

private theorem huHcardIdentity_6 {x : Φ} (hx : w x ≤ 1) : huHcard w (-x) = -huHcard w x := by
  rw [huHcardEqResidue_2 w hx, huHcardEqResidue_2 w (by rwa [Valuation.map_neg])]
  exact map_neg (residue w.valuationSubring) ⟨x, hx⟩

private theorem huHcardIffSub {x y : Φ} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    huHcard w x = huHcard w y ↔ w (x - y) < 1 := by
  have hxy : w (x - y) ≤ 1 := (w.map_sub x y).trans (max_le hx hy)
  rw [← residueEqZero_5 w hxy, sub_eq_add_neg, huHcardIdentity w hx (by rwa [Valuation.map_neg]), huHcardIdentity_6 w hy,
    ← sub_eq_add_neg, sub_eq_zero]

private theorem huHcardMembership {S : Set Φ} {x : Φ} (hx : x ∈ S) : huHcard w x ∈ subfieldResidueField w S := by
  by_cases h : w x ≤ 1
  · exact Subfield.subset_closure ⟨x, ⟨hx, h⟩, rfl⟩
  · rw [huHcardEqZero_2 w h]
    exact zero_mem _

end ZModCarrier

section Map
variable {F Φ : Type} [Field F] [Field Φ] (v : Valuation F ℝ≥0) (w : Valuation Φ ℝ≥0) (l : F →+* Φ)
  (hl : ∀ x, w (l x) = v x)

def valuationSubringInProof_93 : v.valuationSubring →+* w.valuationSubring where
  toFun x := ⟨l x.1, show w (l x.1) ≤ 1 by rw [hl]; exact x.2⟩
  map_one' := Subtype.ext (map_one l)
  map_mul' x y := Subtype.ext (map_mul l x.1 y.1)
  map_zero' := Subtype.ext (map_zero l)
  map_add' x y := Subtype.ext (map_add l x.1 y.1)

instance : IsLocalHom (valuationSubringInProof_93 v w l hl) := ⟨fun x hx => by
  by_contra h
  have h1 : x ∈ maximalIdeal v.valuationSubring := (mem_maximalIdeal x).2 h
  rw [Valuation.mem_maximalIdeal_iff] at h1
  have h2 : valuationSubringInProof_93 v w l hl x ∈ maximalIdeal w.valuationSubring := by
    rw [Valuation.mem_maximalIdeal_iff]
    show w (l x.1) < 1
    rw [hl]
    exact h1
  exact (mem_maximalIdeal _).1 h2 hx⟩

def residueFieldValuationSubring_4 : ResidueField v.valuationSubring →+* ResidueField w.valuationSubring :=
  ResidueField.map (valuationSubringInProof_93 v w l hl)

private theorem huHcardIdentity_12 (x : F) : residueFieldValuationSubring_4 v w l hl (huHcard v x) = huHcard w (l x) := by
  by_cases h : v x ≤ 1
  · rw [huHcardEqResidue_2 v h, huHcardEqResidue_2 w (show w (l x) ≤ 1 by rw [hl]; exact h), residueFieldValuationSubring_4,
      ResidueField.map_residue]
    rfl
  · rw [huHcardEqZero_2 v h, huHcardEqZero_2 w (by rwa [hl]), map_zero]

end Map

theorem factsInrInl (hchart : ValuationIsAlgebraicCondition) : FilterConditionFreeRingCondition_4 := by
  intro facts hPL hFG hSubmoduleLeM hSubMemIdeal hFUImpl hLP F Φ _ _ _ _ a b c s w g hab hw transcendentalAlgebraMap_9 factsInProof hprodInProof_4 hnfImpl
  classical
  obtain ⟨EvalPderivCondition, hEqInProof_37⟩ := factsInProof
  obtain ⟨inrInl, isPreconnectedInProof_12⟩ := hprodInProof_4
  have hFrameIdentity_33 : ∀ j, w (a (EvalPderivCondition j)) ≤ 1 := fun j => hEqInProof_37.frame.mem j
  have hScEqHT_2 : ∀ j, w (c (inrInl j)) ≤ 1 := fun j => isPreconnectedInProof_12.frame.mem j
  set K := subfieldResidueField w (Set.range (b : F →+* Φ)) with hK
  have hind : AlgebraicIndependent K (huHcard w ∘ a ∘ EvalPderivCondition) :=
    (letIToAlgebra_5 F Φ b w g (a ∘ EvalPderivCondition) hFrameIdentity_33).mp ((hSubmoduleLeM F F Φ a b s w hw transcendentalAlgebraMap_9).2.1 g EvalPderivCondition hEqInProof_37.algebraicIndependentIdentity)
  have hDepPos_3 : ¬AlgebraicIndependent K (huHcard w ∘ c ∘ inrInl) := fun h =>
    hnfImpl (hFG F F Φ c b s w hw g inrInl ⟨inrInl, isPreconnectedInProof_12⟩ ((letIToAlgebra_5 F Φ b w g (c ∘ inrInl) hScEqHT_2).mpr h))
  obtain ⟨κ', i, hHclosed_5, hHclosed_3, hclosed, htrImpl⟩ := algebraicIndependentMatroid_8 _ K g _ _ hind hDepPos_3
  have hHuHcardIdentity_3 : ∀ f, w (c f) ≤ 1 → huHcard w (c f) ∈ κ' := fun f hf =>
    hclosed _ (isAlgebraicInProof_10 (Subfield.closure_le.mpr hHclosed_3) (hchart F Φ c s w g inrInl isPreconnectedInProof_12 f hf))
  obtain ⟨Ω, _, _, _, w₀, l, S, hw₀, hl, hres, hS⟩ :=
    algebraicClosureAlgebraMap facts.dualInProof_30 facts.dualInProof_9 Φ s w hw
  have hl' : ∀ x, w₀ (l x) = w x := fun x => DFunLike.congr_fun hl x
  set θ := residueFieldValuationSubring_4 w w₀ (l : Φ →+* Ω) hl' with eNNRealOfReal_14
  have hθ : ∀ x, θ (huHcard w x) = huHcard w₀ (l x) := huHcardIdentity_12 w w₀ (l : Φ →+* Ω) hl'
  have hS1 : w₀ S ≤ 1 := by
    have h := hS (MvPolynomial.X 0)
    simp [MvPolynomial.support_X] at h
    exact h.le
  have hTranscendentalIdentity_2 : Transcendental (subfieldResidueField w₀ (Set.range (l : Φ →+* Ω))) (huHcard w₀ S) :=
    algebraicIndependent_unique_type_iff.mp
      ((letIToAlgebra_5 Φ Ω l w₀ 1 ![S] (fun j => by rw [Subsingleton.elim j 0]; exact hS1)).mp hS)
  have hFinrankEqLeAbsSelf : θ.fieldRange ≤ subfieldResidueField w₀ (Set.range (l : Φ →+* Ω)) := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := residue_surjective z
    have hx : residue w.valuationSubring x = huHcard w x := (huHcardEqResidue_2 w x.2).symm
    rw [hx, hθ]
    exact huHcardMembership w₀ ⟨(x : Φ), rfl⟩
  have hTranscendentalEqIsAlgebraic_2 : Transcendental θ.fieldRange (huHcard w₀ S) := fun h => hTranscendentalIdentity_2 (isAlgebraicInProof_10 hFinrankEqLeAbsSelf h)
  haveI := hres
  obtain ⟨ι, hLetISubtypeHuHcard, hAlgebraMapNeMapNeZero_3⟩ := letISubtype _ _ κ' (huHcard w (a (EvalPderivCondition i))) θ (huHcard w₀ S) htrImpl hTranscendentalEqIsAlgebraic_2
  have hMapNeZeroDistinct_5 : ∀ x, huHcard w x ∈ κ' → ι (huHcard w x) = huHcard w₀ (l x) := fun x hx => by
    rw [hLetISubtypeHuHcard _ hx, hθ]
  have hMapNeZeroIffDistinct : ∀ e, ι (huHcard w (b e)) = huHcard w₀ (l (b e)) := fun e =>
    hMapNeZeroDistinct_5 _ (hHclosed_5 (huHcardMembership w ⟨e, rfl⟩))
  let ιF : (filterInProof_3 w a).valuationSubring →+* ResidueField w₀.valuationSubring :=
    ι.comp ((residue w.valuationSubring).comp (valuationSubringInProof_93 (filterInProof_3 w a) w (a : F →+* Φ) fun _ => rfl))
  have hAevalEqBy : ∀ x : (filterInProof_3 w a).valuationSubring, w (a x) ≤ 1 := fun x => x.2
  have hAlgebraMapIdentity_50 : ∀ x : (filterInProof_3 w a).valuationSubring, ιF x = ι (huHcard w (a x)) := fun x => by
    show ι (residue _ _) = _
    rw [huHcardEqResidue_2 w (hAevalEqBy x)]
    rfl
  obtain ⟨a', hFilter_5, hFilter_7⟩ := hLP F s (filterInProof_3 w a) g Ω w₀ ιF ⟨EvalPderivCondition, hEqInProof_37⟩ hw₀
    (fun x => by rw [hAlgebraMapIdentity_50, map_eq_zero_iff ι ι.injective]; exact residueEqZero_5 w (hAevalEqBy x))
    (fun q h h' => by
      rw [hAlgebraMapIdentity_50]
      show ι (huHcard w (a (algebraMap AlgebraicClosureCarrier F q))) = _
      rw [a.commutes, ← b.commutes, hMapNeZeroIffDistinct, b.commutes, l.commutes,
        huHcardEqResidue_2 w₀ (h' : w₀ (algebraMap AlgebraicClosureCarrier Ω q) ≤ 1)])
  have hDFunLikeIdentity_4 : ∀ x, w₀ (a' x) = w (a x) := fun x => DFunLike.congr_fun hFilter_5 x
  have hHuHcardIdentity : ∀ x, w (a x) ≤ 1 → huHcard w₀ (a' x) = ι (huHcard w (a x)) := fun x hx => by
    have hx' : w₀ (a' x) ≤ 1 := by rw [hDFunLikeIdentity_4]; exact hx
    rw [huHcardEqResidue_2 w₀ hx', ← hFilter_7 x hx hx']
    exact hAlgebraMapIdentity_50 ⟨x, hx⟩
  let lb : F →+* Ω := ((l.comp b : F →ₐ[AlgebraicClosureCarrier] Ω) : F →+* Ω)
  have hRangeEqSubfield : K ≤ (subfieldResidueField w₀ (Set.range lb)).comap ι := Subfield.closure_le.mpr (by
    rintro _ ⟨x, ⟨⟨e, rfl⟩, -⟩, rfl⟩
    show ι (huHcard w (b e)) ∈ subfieldResidueField w₀ (Set.range lb)
    rw [hMapNeZeroIffDistinct]
    exact huHcardMembership w₀ ⟨e, rfl⟩)
  have hLbImpl : subfieldResidueField w₀ (Set.range lb) ≤ K.map ι := Subfield.closure_le.mpr (by
    rintro _ ⟨y, ⟨⟨e, rfl⟩, -⟩, rfl⟩
    exact ⟨huHcard w (b e), huHcardMembership w ⟨e, rfl⟩, hMapNeZeroIffDistinct e⟩)
  let submoduleZMod_8 : K →+* subfieldResidueField w₀ (Set.range lb) :=
    { toFun := fun k => ⟨ι k, hRangeEqSubfield k.2⟩, map_one' := Subtype.ext (map_one ι),
      map_mul' := fun x y => Subtype.ext (map_mul ι x.1 y.1), map_zero' := Subtype.ext (map_zero ι),
      map_add' := fun x y => Subtype.ext (map_add ι x.1 y.1) }
  have hfK : Function.Surjective submoduleZMod_8 := fun y => by
    obtain ⟨k, hk, uInProof_2⟩ := hLbImpl y.2
    exact ⟨⟨k, hk⟩, Subtype.ext uInProof_2⟩
  have hres' : huHcard w₀ ∘ a' ∘ EvalPderivCondition = ι ∘ (huHcard w ∘ a ∘ EvalPderivCondition) := funext fun j => hHuHcardIdentity _ (hFrameIdentity_33 j)
  have hExpEqCeilLtAddOne_3 : LetIToAlgebraCondition_2 (l.comp b) w₀ (a' ∘ EvalPderivCondition) := by
    refine (letIToAlgebra_5 F Ω lb w₀ g (a' ∘ EvalPderivCondition) (fun j => (hDFunLikeIdentity_4 _).trans_le (hFrameIdentity_33 j))).mpr ?_
    rw [hres']
    exact hind.ringHom_of_comp_eq submoduleZMod_8 ι hfK ι.injective (RingHom.ext fun _ => rfl)
  have hFilterIdentity_19 : ArithmeticAbelianHeightsCondition_42 s g (filterInProof_3 w₀ a') := by rw [hFilter_5]; exact ⟨EvalPderivCondition, hEqInProof_37⟩
  have hHkillIdentity : LeadInlCarrier s w₀ a' (l.comp b) := hFG F F Ω a' (l.comp b) s w₀ hw₀ g EvalPderivCondition hFilterIdentity_19 hExpEqCeilLtAddOne_3
  have hdisj : LetIToAlgebraCondition a' (l.comp b) := (hSubmoduleLeM F F Ω a' (l.comp b) s w₀ hw₀ hHkillIdentity).2.2 g hFilterIdentity_19
  obtain ⟨l', hl'a, hHl'aHdisj⟩ := ((hPL F F).2 Ω a' (l.comp b)).2.2 Φ a b hab hdisj
  have hla : ∀ x, l' (a x) = a' x := fun x => DFunLike.congr_fun hl'a x
  have hlb : ∀ x, l' (b x) = l (b x) := fun x => DFunLike.congr_fun hHl'aHdisj x
  have hw' : AlgebraMapCondition_9 s (filterInProof_3 w₀ l') :=
    ⟨fun q => by show w₀ (l' _) = _; rw [l'.commutes]; exact hw₀.1 q, fun x => hw₀.2 (l' x)⟩
  have hFilterEqBy_16 : LeadInlCarrier s (filterInProof_3 w₀ l') a b := by
    intro n x hx e
    have h1 := hHkillIdentity n x (fun q => by rw [← hla]; exact hx q) e
    show w₀ (l' (∑ i, a (x i) * b (e i))) = Finset.univ.sup fun i => w₀ (l' (b (e i)))
    simp only [map_sum, map_mul, hla, hlb]
    exact h1
  have hFilterIdentity_25 : filterInProof_3 w₀ l' = w := hFUImpl F F Φ a b s w hw g (filterInProof_3 w₀ l') hw' hab ⟨EvalPderivCondition, hEqInProof_37⟩ transcendentalAlgebraMap_9 hFilterEqBy_16
    (Valuation.ext fun x => by show w₀ (l' (a x)) = w (a x); rw [hla]; exact hDFunLikeIdentity_4 x)
    (Valuation.ext fun x => by show w₀ (l' (b x)) = w (b x); rw [hlb]; exact hl' (b x))
  have hDFunLikeIdentity_3 : ∀ y, w₀ (l' y) = w y := fun y => DFunLike.congr_fun hFilterIdentity_25 y
  obtain ⟨hfr, -⟩ := hSubMemIdeal F F Φ a b s w hw g hab ⟨EvalPderivCondition, hEqInProof_37⟩ transcendentalAlgebraMap_9
  have hgen : ∀ y ∈ Subring.closure ((a : F → Φ) '' {x | w (a x) ≤ 1} ∪ (b : F → Φ) '' {x | w (b x) ≤ 1}),
      w y ≤ 1 ∧ huHcard w₀ (l' y) = ι (huHcard w y) := by
    intro y hy
    induction hy using Subring.closure_induction with
    | mem y hy =>
      rcases hy with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · exact ⟨hx, by rw [hla]; exact hHuHcardIdentity x hx⟩
      · exact ⟨hx, by rw [hlb, hMapNeZeroIffDistinct]⟩
    | zero => exact ⟨by simp, by rw [map_zero, coeffEqZero_4 w₀, coeffEqZero_4 w, map_zero]⟩
    | one => exact ⟨by simp, by rw [map_one, huHcardEqOne w₀, huHcardEqOne w, map_one]⟩
    | add y z _ _ hy hz =>
      exact ⟨(w.map_add y z).trans (max_le hy.1 hz.1), by
        rw [map_add, huHcardIdentity w₀ ((hDFunLikeIdentity_3 y).trans_le hy.1) ((hDFunLikeIdentity_3 z).trans_le hz.1), huHcardIdentity w hy.1 hz.1,
          map_add, hy.2, hz.2]⟩
    | neg y _ hy =>
      exact ⟨by rw [Valuation.map_neg]; exact hy.1, by
        rw [map_neg, huHcardIdentity_6 w₀ ((hDFunLikeIdentity_3 y).trans_le hy.1), huHcardIdentity_6 w hy.1, map_neg, hy.2]⟩
    | mul y z _ _ hy hz =>
      exact ⟨(w.map_mul y z).trans_le (mul_le_one' hy.1 hz.1), by
        rw [map_mul, huHcardIdentity_2 w₀ ((hDFunLikeIdentity_3 y).trans_le hy.1) ((hDFunLikeIdentity_3 z).trans_le hz.1), huHcardIdentity_2 w hy.1 hz.1,
          map_mul, hy.2, hz.2]⟩
  have hint : ∀ y, w y ≤ 1 → huHcard w₀ (l' y) = ι (huHcard w y) := by
    intro y hy
    obtain ⟨n, hn, d, hd, hd1Impl, distInProof_13⟩ := hfr y (Set.mem_univ y) hy
    have hn' := hgen n hn
    have hd' := hgen d hd
    have hFderivDistinct : ι (huHcard w d) ≠ 0 := by
      rw [Ne, map_eq_zero_iff ι ι.injective, residueEqZero_5 w hd'.1, hd1Impl]
      exact lt_irrefl 1
    have h1 : huHcard w₀ (l' y) * ι (huHcard w d) = ι (huHcard w y) * ι (huHcard w d) := by
      calc huHcard w₀ (l' y) * ι (huHcard w d) = huHcard w₀ (l' y) * huHcard w₀ (l' d) := by rw [hd'.2]
        _ = huHcard w₀ (l' (y * d)) := by
          rw [map_mul, huHcardIdentity_2 w₀ ((hDFunLikeIdentity_3 y).trans_le hy) ((hDFunLikeIdentity_3 d).trans_le hd'.1)]
        _ = ι (huHcard w (y * d)) := by rw [distInProof_13]; exact hn'.2
        _ = ι (huHcard w y) * ι (huHcard w d) := by rw [huHcardIdentity_2 w hy hd'.1, map_mul]
    exact mul_right_cancel₀ hFderivDistinct h1
  have hcong : ∀ f, w (c f) ≤ 1 → w₀ (l' (c f) - l (c f)) < 1 := fun f hf => by
    rw [← huHcardIffSub w₀ ((hDFunLikeIdentity_3 _).trans_le hf) ((hl' _).trans_le hf), hint _ hf, hMapNeZeroDistinct_5 _ (hHuHcardIdentity_3 f hf)]
  refine ⟨Ω, inferInstance, inferInstance, w₀, l, l', hw₀, hl, hFilterIdentity_25, hHl'aHdisj, hcong, EvalPderivCondition i, ?_⟩
  refine (letIToAlgebra_5 F Ω ((l.comp a : F →ₐ[AlgebraicClosureCarrier] Ω) : F →+* Ω) w₀ 1 ![l' (a (EvalPderivCondition i))]
    (fun j => by rw [Subsingleton.elim j 0]; exact (hDFunLikeIdentity_3 _).trans_le (hFrameIdentity_33 i))).mpr ?_
  refine algebraicIndependent_unique_type_iff.mpr ?_
  show Transcendental _ (huHcard w₀ (l' (a (EvalPderivCondition i))))
  rw [hint _ (hFrameIdentity_33 i), hAlgebraMapNeMapNeZero_3]
  exact fun h => hTranscendentalIdentity_2 (isAlgebraicInProof_10
    (Subfield.closure_mono (Set.image_mono (by rintro y ⟨⟨x, hx⟩, hy⟩; exact ⟨⟨a x, hx⟩, hy⟩))) h)

end Arithmetic.AbelianHeights.SmoothPlaces.ValuationFilterCondition_2

namespace Arithmetic.AbelianHeights.SmoothPlaces

public theorem arithmeticAbelianHeights_170 : FilterConditionFreeRingCondition_4 := ValuationFilterCondition_2.factsInrInl ValuationFilterCondition_2.haveICharZero_3

end Arithmetic.AbelianHeights.SmoothPlaces

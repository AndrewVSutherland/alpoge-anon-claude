module
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.AdjoinRange
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.Subfield
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.OneBound
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.IsAlgebraicSubsetAdjoin

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.RelativeForm
open Arithmetic.AbelianHeights.Neron Arithmetic.AbelianHeights.Dual Arithmetic.AbelianHeights.SmoothPlaces NumberField Polynomial IntermediateField DualAdjoinLeIffTheory
open scoped NNReal ENNReal
theorem DualAdjoinLeIffTheory.valueGt_3 (hk : DualDualConditionExpansionData) (ofSymmApply : IntermediateFieldAlgebraicCondition) (hEx : IntermediateFieldAlgebraicCondition_2) (hVal : DerivationValuationCondition)
    (overInProof_24 : SubfieldCountableCondition_6) (hdInProof : AdjoinRangeCondition_11) (hFPImpl : IntermediateFieldValuationCondition) (hAdd : AddValuationCondition_2) [Algebra AlgebraicClosureCarrier ℂ]
    {K : GroundImpl} [NumberField K] {A : AbelianVariety K} {L : GroundImpl} [NumberField L] {W ι : Type} [AddCommGroup W]
    [Fintype ι] {G δ n : ℕ} (𝒞 : UniformlyEncardCondition A L W ι G δ n) {g : ℕ} {φ : A.functionField} {x : Fin g → A.functionField}
    {F : Type} [Field F] [Algebra AlgebraicClosureCarrier F] {ψ : A.functionField →+* F} {s : FieldPointAbsoluteValueStrictData}
    (hψ : IsCompositumAlgebraMapCondition (algebraMap K AlgebraicClosureCarrier) ψ) (hx : BijectiveOfRealCondition K x) (hT : PointsIntermediateFieldCondition A φ x) (w : Valuation ℂ ℝ≥0)
    (b : W) (χ : A.functionField →+* ℂ) (E : Fin G → Derivation AlgebraicClosureCarrier ℂ ℂ) (hb : 𝒞.p b (𝒞.f none) ≠ 0)
    (hu : AlgebraicIndependent AlgebraicClosureCarrier (vEqAlgebraicIndependent 𝒞.p 𝒞.f b)) (hχ : AdditiveToMulCondition (𝒞.down b) χ)
    (hw : ∀ c, w (algebraMap AlgebraicClosureCarrier ℂ c) = s.v c)
    (hwu : ∀ y, MvPolynomialBoundedDegreeCondition_4 (vEqAlgebraicIndependent 𝒞.p 𝒞.f b) y → ∃ c, w y = s.v c)
    (hn : ∀ i, s.v n * w (matrixIdentity_3 𝒞.p 𝒞.f b i) ≤ 1)
    (hE : ∀ i j, E i (vEqAlgebraicIndependent 𝒞.p 𝒞.f b j) = if i = j then 1 else 0)
    (v : Valuation F ℝ≥0) (t : ℝ≥0) (hN : ArithmeticConditionCondition s v (natDegreeIdentity AlgebraicClosureCarrier (ψ φ) (ψ ∘ x)) t) :
    s.v n ^ (4 * g) * t ≤ Finset.univ.sup fun I : Fin g → Fin G => w (valueImpl φ x χ (E ∘ I)) := by
  classical
  set u := vEqAlgebraicIndependent 𝒞.p 𝒞.f b with starProjectionInProof
  obtain ⟨⟨T, ψ', isPreconnectedInProof_12, hform, hAlgebraMap_4⟩, -⟩ := (hk.dualInProof_10 F s v g).2 _ t hN
  have hbase : ∀ (M : IntermediateField AlgebraicClosureCarrier ℂ) e, algebraMapIdentity L e ∈ M := fun M e => M.algebraMap_mem _
  set BbImpl : IntermediateField AlgebraicClosureCarrier ℂ := adjoin AlgebraicClosureCarrier (Set.range fun e : ι × ι => 𝒞.p b e.1 / 𝒞.p b e.2) with hBBound_6
  have hCountableIdentity_2 : Countable BbImpl := countableIntermediateField_2 _
  have hAdjoinRangeIdentity : ∀ y ∈ BbImpl, MvPolynomialBoundedDegreeCondition_4 u y := adjoinRange_4 𝒞 hb hu
  have hSubsetAdjoinIdentity_7 : ∀ i j, 𝒞.p b i / 𝒞.p b j ∈ BbImpl := fun i j => subset_adjoin _ _ ⟨(i, j), rfl⟩
  have hDown_8 : ∀ i, u i ∈ BbImpl := fun i => hSubsetAdjoinIdentity_7 _ _
  have hDown_6 : ∀ y, χ y ∈ BbImpl := fun y =>
    ((overInProof_24 K A L W ι G δ n 𝒞).1 BbImpl.toSubfield hCountableIdentity_2 (fun e => hbase BbImpl e)).1 b χ hχ (fun i j => hSubsetAdjoinIdentity_7 i j) y
  obtain ⟨a, w', haTImpl, hDown_9, hAsIdealEqHw⟩ := hFPImpl F s v g T BbImpl w isPreconnectedInProof_12 hCountableIdentity_2 hw fun y hy => hwu y (hAdjoinRangeIdentity y hy)
  set functionFieldInProof_20 : A.functionField →+* ℂ := (a : F →+* ℂ).comp ψ with hEvalSubringEqZero
  have hAlgebraMapIdentity_240 : functionFieldInProof_20.comp (algebraMap K A.functionField) = algebraMapIdentity K := by
    rw [hEvalSubringEqZero, RingHom.comp_assoc, hψ.1, ← RingHom.comp_assoc, AlgHom.comp_algebraMap]
  obtain ⟨Pa, hPa, -⟩ := (hk.freeRingFilterCondition K ℂ A (algebraMapIdentity K)).1 functionFieldInProof_20 hAlgebraMapIdentity_240
  set c := b - 𝒞.up Pa with hc
  have hdc : 𝒞.down c = 𝒞.down b - Pa := by rw [hc, map_sub, 𝒞.down_up]
  set Bc : IntermediateField AlgebraicClosureCarrier ℂ := adjoin AlgebraicClosureCarrier (Set.range fun e : ι × ι => 𝒞.p c e.1 / 𝒞.p c e.2) with hBc
  have hCountableIdentity_3 : Countable Bc := countableIntermediateField_2 _
  have hSubsetAdjoinIdentity_13 : ∀ i j, 𝒞.p c i / 𝒞.p c j ∈ Bc := fun i j => subset_adjoin _ _ ⟨(i, j), rfl⟩
  have hFrameIdentity_38 : ∀ y, MvPolynomialBoundedDegreeCondition_4 (a ∘ T) (functionFieldInProof_20 y) := fun y => isAlgebraicSubsetAdjoin isPreconnectedInProof_12.frame.basis a (ψ y)
  obtain ⟨hDown_12, hDown_16⟩ := algebraicIndependent_20 hx functionFieldInProof_20 hAlgebraMapIdentity_240
  have hAlgebraicIndependentIdentity_14 : AlgebraicIndependent AlgebraicClosureCarrier (Sum.elim u (a ∘ T)) := algebraicIndependentElim_5 hu BbImpl hDown_8 haTImpl
  have hAlgebraicIndependentIdentity_24 : AlgebraicIndependent BbImpl (functionFieldInProof_20 ∘ x) :=
    (hEx (Fin G) (Fin g) u (a ∘ T) BbImpl hAlgebraicIndependentIdentity_14).1 hAdjoinRangeIdentity (Fin g) (functionFieldInProof_20 ∘ x) hDown_12 fun j => hFrameIdentity_38 (x j)
  have hAlgebraicIndependentIdentity_13 : AlgebraicIndependent AlgebraicClosureCarrier (Sum.elim u (functionFieldInProof_20 ∘ x)) := algebraicIndependentElim_5 hu BbImpl hDown_8 hAlgebraicIndependentIdentity_24
  have logHeightLeNum : ∀ (t : Fin g → ℂ), (∀ y, MvPolynomialBoundedDegreeCondition_4 t (functionFieldInProof_20 y)) →
      ∀ i, IsAlgebraic (adjoin Bc (Set.range t)) (u i) := by
    intro t ht i
    have hSubfieldIdentity_34 := (overInProof_24 K A L W ι G δ n 𝒞).1 (subfieldInProof_103 Bc t) (countableSubfield_4 Bc t)
      fun e => zMemSubfield_2 t (hbase Bc e)
    have hupImpl : AlgOfSizeQuotOfSizeCondition 𝒞.p (subfieldInProof_103 Bc t) (𝒞.up Pa) :=
      hSubfieldIdentity_34.2.1 Pa functionFieldInProof_20 hPa fun y => zMemSubfield Bc (ht y)
    have hcM : AlgOfSizeQuotOfSizeCondition 𝒞.p (subfieldInProof_103 Bc t) c := fun i j => zMemSubfield_2 t (hSubsetAdjoinIdentity_13 i j)
    have hbMImpl : AlgOfSizeQuotOfSizeCondition 𝒞.p (subfieldInProof_103 Bc t) b := by
      have h := hSubfieldIdentity_34.2.2 _ _ hupImpl (hSubfieldIdentity_34.2.2 _ _ (hSubfieldIdentity_34.2.2 _ _ hcM hcM) hcM)
      rwa [show 𝒞.up Pa - ((c - c) - c) = b by rw [hc]; abel] at h
    exact subfieldIffIsAlgebraic.1 (hbMImpl _ _)
  have hdim : ∀ z : Option (Fin G) → Bc, ¬AlgebraicIndependent AlgebraicClosureCarrier z := hdInProof W ι 𝒞.p G c 𝒞.dependent
  have hAlgebraicIndependentIdentity_16 : AlgebraicIndependent Bc (a ∘ T) := (hEx (Fin G) (Fin g) u (a ∘ T) Bc hAlgebraicIndependentIdentity_14).2 hdim (logHeightLeNum _ hFrameIdentity_38)
  have hAlgebraicIndependentIdentity_33 : AlgebraicIndependent Bc (functionFieldInProof_20 ∘ x) :=
    (hEx (Fin G) (Fin g) u (functionFieldInProof_20 ∘ x) Bc hAlgebraicIndependentIdentity_13).2 hdim (logHeightLeNum _ hDown_16)
  have hD : ∀ k : Fin g, ∃ D : Derivation AlgebraicClosureCarrier ℂ ℂ, (∀ y ∈ Bc, D y = 0) ∧
      ∀ j, D ((a ∘ T) j) = if k = j then 1 else 0 := fun k => (ofSymmApply (Fin g) (a ∘ T)).1 Bc _ hAlgebraicIndependentIdentity_16
  choose D hDrestrict hbalanced using hD
  obtain ⟨hAlgebraMapEqSubOfLeft, hOptionEquivLeftEqBy, hDown_15⟩ := hT.1 Pa functionFieldInProof_20 hPa
  have hAlgebraMapIdentity_212 : hAlgebraMapEqSubOfLeft.comp (algebraMap K A.functionField) = algebraMapIdentity K := ((hk.freeRingFilterCondition K ℂ A (algebraMapIdentity K)).2.1 _ _ hOptionEquivLeftEqBy).1
  have hDown_3 : ∀ y, MvPolynomialBoundedDegreeCondition_4 (a ∘ T) (hAlgebraMapEqSubOfLeft y) := fun y => intermediateFieldIff_4.1 <|
    (adjoin_le_iff.2 (by rintro _ ⟨z, rfl⟩; exact intermediateFieldIff_4.2 (hFrameIdentity_38 z))) (hDown_15 y)
  have hAlgebraicIndependentIdentity_34 : AlgebraicIndependent BbImpl (hAlgebraMapEqSubOfLeft ∘ x) := (hEx (Fin G) (Fin g) u (a ∘ T) BbImpl hAlgebraicIndependentIdentity_14).1 hAdjoinRangeIdentity (Fin g) (hAlgebraMapEqSubOfLeft ∘ x)
    (algebraicIndependent_20 hx hAlgebraMapEqSubOfLeft hAlgebraMapIdentity_212).1 fun j => hDown_3 (x j)
  obtain ⟨hZeroGe_5, hXInProof, -, -⟩ := hT.2 (-Pa) (𝒞.down b) hAlgebraMapEqSubOfLeft χ BbImpl hOptionEquivLeftEqBy hχ hDown_6 hAlgebraicIndependentIdentity_34
  have hDownEqSubEqNegAdd : AdditiveToMulCondition (𝒞.down c) hZeroGe_5 := by rw [hdc, sub_eq_neg_add]; exact hXInProof
  have hDown_4 : ∀ y, hZeroGe_5 y ∈ Bc := fun y =>
    ((overInProof_24 K A L W ι G δ n 𝒞).1 Bc.toSubfield hCountableIdentity_3 (fun e => hbase Bc e)).1 c hZeroGe_5 hDownEqSubEqNegAdd (fun i j => hSubsetAdjoinIdentity_13 i j) y
  obtain ⟨ζ, hζ, -, hPolynomialNeFindSpec⟩ := hT.2 Pa (𝒞.down c) functionFieldInProof_20 hZeroGe_5 Bc hPa hDownEqSubEqNegAdd hDown_4 hAlgebraicIndependentIdentity_33
  have hDown : ζ = χ := by
    rw [show Pa + 𝒞.down c = 𝒞.down b by rw [hdc]; abel] at hζ
    exact ((hk.freeRingFilterCondition K ℂ A (algebraMapIdentity K)).2.1 _ _ hχ).2 ζ hζ
  have hLtInProof_10 := hPolynomialNeFindSpec D fun k y => hDrestrict k _ (hDown_4 y)
  rw [hDown] at hLtInProof_10
  have hValuationBound := ((hVal AlgebraicClosureCarrier F g (ψ φ) (ψ ∘ x) (a : F →+* ℂ) D w' 1).1 fun k e => by simp).1 ψ' T hform
  have hdetImpl : valueImpl ψ' T (a : F →+* ℂ) D = a ψ' := by
    have h1 : (Matrix.of fun k j => D k (a (T j))) = 1 := by
      ext k j
      simpa [Matrix.one_apply] using hbalanced k j
    simp [valueImpl, h1]
  have hValueIdentity_15 : w' (valueImpl φ x χ D) = t := by
    have h : valueImpl φ x functionFieldInProof_20 D = a ψ' := hValuationBound.trans hdetImpl
    rcases hLtInProof_10 with h' | h' <;> rw [h', h] <;> simp [hDown_9, hAlgebraMap_4]
  have hsvImpl : s.v n ≠ 0 := (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 𝒞.ne)
  have hDown_7 : w' (n : ℂ) = s.v n := by
    rw [← map_natCast (algebraMap AlgebraicClosureCarrier ℂ) n, hAsIdealEqHw _ (BbImpl.algebraMap_mem _), hw]
  have h3 : ∀ i, w' n * w' (𝒞.p b i) ≤ w' (𝒞.p b (𝒞.f none)) := by
    intro i
    have hr : 𝒞.p b i = matrixIdentity_3 𝒞.p 𝒞.f b i * 𝒞.p b (𝒞.f none) := (div_mul_cancel₀ _ hb).symm
    rw [hr, map_mul, ← mul_assoc, hDown_7, hAsIdealEqHw (matrixIdentity_3 𝒞.p 𝒞.f b i) (hSubsetAdjoinIdentity_7 i _)]
    calc s.v n * w (matrixIdentity_3 𝒞.p 𝒞.f b i) * w' (𝒞.p b (𝒞.f none)) ≤ 1 * w' (𝒞.p b (𝒞.f none)) := by
          gcongr; exact hn i
      _ = _ := one_mul _
  set MatrixFrameConeData : Subfield ℂ := (a : F →+* ℂ).fieldRange ⊓ subfieldInProof_103 BbImpl (a ∘ T) with hOneLePow
  have hCountableEqBy_2 : Countable MatrixFrameConeData := by
    have := countableSubfield_4 BbImpl (a ∘ T)
    exact Function.Injective.countable (f := fun z : MatrixFrameConeData => (⟨z.1, (Subfield.mem_inf.1 z.2).2⟩ : subfieldInProof_103 BbImpl (a ∘ T)))
      fun z z' h => Subtype.ext (by simpa using congrArg Subtype.val h)
  have hSubfieldIdentity_30 := ((overInProof_24 K A L W ι G δ n 𝒞).1 MatrixFrameConeData hCountableEqBy_2 fun e => Subfield.mem_inf.2
    ⟨⟨algebraMap AlgebraicClosureCarrier F (algebraMap L AlgebraicClosureCarrier e), by simp⟩, zMemSubfield_2 _ (hbase BbImpl e)⟩).2.1 Pa functionFieldInProof_20 hPa
    fun y => Subfield.mem_inf.2 ⟨⟨ψ y, rfl⟩, zMemSubfield BbImpl (hFrameIdentity_38 y)⟩
  have hsum : 𝒞.up Pa + c = b := by rw [hc]; abel
  have haddImpl : ∀ k i, w' n ^ 4 * w' (D k (u i)) ≤ 1 := by
    intro k i
    have h := hAdd W ι 𝒞.p n (𝒞.up Pa) c (𝒞.f none) w' (D k) 𝒞.fourNeZeroFwd 𝒞.ne (𝒞.valueNeZero_53 _) (𝒞.valueNeZero_53 _)
      (fun i j hij => by
        obtain ⟨y, hy⟩ := (Subfield.mem_inf.1 (hSubfieldIdentity_30 i j)).1
        rw [← hy] at hij ⊢
        refine oneBound_238 isPreconnectedInProof_12.frame a w' hDown_9 (D k) (fun j => ?_) y (by simpa [hDown_9] using hij)
        rw [show a (T j) = (a ∘ T) j from rfl, hbalanced k j]
        split_ifs <;> simp)
      (fun i j => hDrestrict k _ (hSubsetAdjoinIdentity_13 i j)) (by rw [hsum]; exact h3) (𝒞.f (some i))
    rw [hsum] at h
    exact h
  set β : ℝ≥0 := (s.v n ^ 4)⁻¹ with hβ
  have hcc : ∀ k i, w' (D k (u i)) ≤ β := by
    intro k i
    have h := haddImpl k i
    rw [hDown_7] at h
    rw [hβ, NNReal.le_inv_iff_mul_le (pow_ne_zero _ hsvImpl), mul_comm]
    exact h
  have hchain : ∀ k j, D k (χ (x j)) = ∑ i, D k (u i) * E i (χ (x j)) := by
    intro k j
    have h0 := ((ofSymmApply (Fin G) u).2 (D k - ∑ i, D k (u i) • E i) _ (hAdjoinRangeIdentity _ (hDown_6 (x j)))).1 fun j' => by
      simp [hE, Finset.sum_ite_eq']
    simpa [sub_eq_zero] using h0
  have hFunctionFieldIdentity := (hVal K A.functionField g φ x χ D w' β).2 G E (fun k i => D k (u i)) hcc hchain
  have hDown_5 : ∀ i y, E i (χ y) ∈ BbImpl := fun i y =>
    ((ofSymmApply (Fin G) u).2 (E i) (χ y) (hAdjoinRangeIdentity _ (hDown_6 y))).2 BbImpl
      (fun j => ⟨hDown_8 j, by rw [hE]; split_ifs; exacts [one_mem _, zero_mem _]⟩) (hDown_6 y)
  have hValueEqBy_2 : ∀ I : Fin g → Fin G, valueImpl φ x χ (E ∘ I) ∈ BbImpl := by
    intro I
    refine mul_mem (hDown_6 φ) ?_
    have h : (Matrix.of fun k j => (E ∘ I) k (χ (x j))) =
        (algebraMap BbImpl ℂ).mapMatrix (Matrix.of fun k j => (⟨_, hDown_5 (I k) (x j)⟩ : BbImpl)) := by
      ext; rfl
    rw [h, ← RingHom.map_det]
    exact SetLike.coe_mem _
  have hsup : (Finset.univ.sup fun I : Fin g → Fin G => w' (valueImpl φ x χ (E ∘ I))) =
      Finset.univ.sup fun I : Fin g → Fin G => w (valueImpl φ x χ (E ∘ I)) :=
    Finset.sup_congr rfl fun I _ => hAsIdealEqHw _ (hValueEqBy_2 I)
  rw [hValueIdentity_15, hsup] at hFunctionFieldIdentity
  calc s.v n ^ (4 * g) * t ≤ s.v n ^ (4 * g) * (β ^ g * _) := by gcongr
    _ = _ := by rw [← mul_assoc, hβ, inv_pow, ← pow_mul, mul_inv_cancel₀ (pow_ne_zero _ hsvImpl), one_mul]

theorem tangentInProof_2 : DualDualConditionExpansionData → IntermediateFieldAlgebraicCondition → IntermediateFieldAlgebraicCondition_2 → DerivationValuationCondition → SubfieldCountableCondition_6 → AdjoinRangeCondition_11 → IntermediateFieldValuationCondition →
    AddValuationCondition_2 → TangentImpl := by
  intro hk ofSymmApply hEx hVal overInProof_24 hdInProof hFPImpl hAdd
  unfold TangentImpl FunctionFieldAlgebraMapCondition GroundNumberFieldCondition_29
  intro _ K _ A L _ W ι _ _ G δ n 𝒞 g φ x F _ _ ψ s hψ hx hT w b χ E hb hu hχ hw hwu hn hE
  rw [valuationInProof_3, ENNReal.mul_iSup]
  refine iSup_le fun v => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun t => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hN => ?_
  exact_mod_cast DualAdjoinLeIffTheory.valueGt_3 hk ofSymmApply hEx hVal overInProof_24 hdInProof hFPImpl hAdd 𝒞 hψ hx hT w b χ E hb hu hχ hw hwu hn hE v t hN

end Arithmetic.AbelianHeights.RelativeForm

import P.CanonicalClassInequality.NodeLengthInequality.Frames
import P.CanonicalClassInequality.NodalReduction.ScaleFrame
import P.CanonicalClassInequality.IntersectionPairing.DValuationSurjective

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

variable {L Ω F K : Type} [Field L] [Field Ω] [Field F] [Field K] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem comapIffValuation_5 (V : ValuationSubring F) {a b : F} (hb : b ≠ 0) : V.valuation a ≤ V.valuation b ↔ a / b ∈ V := by
  rw [← V.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa using hb))]

theorem comapIffValuation_18 (V : ValuationSubring K) (f : F →+* K) (a b : F) :
    (V.comap f).valuation a ≤ (V.comap f).valuation b ↔ V.valuation (f a) ≤ V.valuation (f b) := by
  by_cases hb : b = 0
  · simp [hb]
  · rw [comapIffValuation_5 _ hb, comapIffValuation_5 _ (by simpa using hb), ValuationSubring.mem_comap, map_div₀]

theorem comapIffValuation_16 (V : ValuationSubring K) (f : F →+* K) (a b : F) :
    (V.comap f).valuation a = (V.comap f).valuation b ↔ V.valuation (f a) = V.valuation (f b) := by
  simp only [le_antisymm_iff, comapIffValuation_18]

theorem supEqComap (V : ValuationSubring K) (f : F →+* K) {ι : Type} (s : Finset ι) (g : ι → F) :
    ∃ a, (a = 0 ∨ ∃ i ∈ s, a = g i) ∧ s.sup (fun i => (V.comap f).valuation (g i)) = (V.comap f).valuation a ∧
      s.sup (fun i => V.valuation (f (g i))) = V.valuation (f a) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨0, .inl rfl, by simp [bot_eq_zero], by simp [bot_eq_zero]⟩
  obtain ⟨i, hi, h⟩ := s.exists_max_image (fun i => V.valuation (f (g i))) hs
  exact ⟨g i, .inr ⟨i, hi, rfl⟩,
    le_antisymm (Finset.sup_le fun j hj => (comapIffValuation_18 V f _ _).2 (h j hj))
      (Finset.le_sup (f := fun i => (V.comap f).valuation (g i)) hi),
    le_antisymm (Finset.sup_le h) (Finset.le_sup (f := fun i => V.valuation (f (g i))) hi)⟩

theorem valuationIff_18 (V : ValuationSubring F) (s : Finset F) (a : F) :
    a ∈ weierstrassPIdentity s V ↔ V.valuation a ≤ s.sup V.valuation := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx => exact Finset.le_sup hx
    | zero => simp
    | add x y _ _ hx hy => exact (V.valuation.map_add x y).trans (max_le hx hy)
    | smul c x _ hx =>
      have : c • x = (c : F) * x := rfl
      rw [this, map_mul]
      exact (mul_le_of_le_one_left' (V.valuation_le_one c)).trans hx
  · intro h
    rcases s.eq_empty_or_nonempty with rfl | hs
    · have : a = 0 := by simpa [bot_eq_zero] using h
      simp [this]
    obtain ⟨i, hi, e⟩ := s.exists_mem_eq_sup hs V.valuation
    obtain ⟨c, rfl⟩ := (V.valuation_le_iff _ _).1 (e ▸ h)
    exact Submodule.smul_mem _ c (Submodule.subset_span hi)

theorem submoduleMembership_6 {W : Type} [AddCommGroup W] [Module F W] {V : ValuationSubring F} {U : Submodule V W} {c : F}
    (hc : c ∈ V) {w : W} (hw : w ∈ U) : c • w ∈ U := U.smul_mem ⟨c, hc⟩ hw

theorem vEqPlace_2 {V : ValuationSubring F} (h : ∀ a, algebraMap Ω F a ∈ V) : V = ⊤ ∨ ∃ y : PlaceImpl Ω F, y.R = V :=
  (em _).imp id fun h' => ⟨⟨V, h, h'⟩, rfl⟩

theorem valuationIffValuationIdentity [IrreducibleSubmoduleCondition Ω F] (hC : CardInjectiveSupportMonomialPrimes) (y : PlaceImpl Ω F) {a b : F} (hb : b ≠ 0) :
    y.R.valuation a ≤ y.R.valuation b ↔ y.oneLeFinrank (y.valuationIdentity b) a := by
  rw [comapIffValuation_5 _ hb, hC.placeCondition_2]
  by_cases ha : a = 0
  · simp [ha, PlaceImpl.oneLeFinrank]
  · rw [y.valuationIdentityIff ha, y.valuationIdentityIff (div_ne_zero ha hb), y.valuationIdentityIdentity_2 hC.unfoldVAdd ha hb, sub_nonneg]

theorem overInProof_7 {b : FieldPointAbsoluteValueStrictData L t} {V : ValuationSubring F} (h : ValuationConditionConjCondition b.1 V) : Over L Ω V :=
  fun c => h _ (b.algebraMapLeOne_2 c)

theorem hNNInProof {p q : FieldPointAbsoluteValueStrictData L t → Prop} (h : CharZeroIsHomogeneousCondition p) (hpq : ∀ b, p b → q b) : CharZeroIsHomogeneousCondition q :=
  let ⟨a, h0, ha⟩ := h
  ⟨a, h0, fun b hb => hpq b (ha b hb)⟩

theorem inductionOnEmptyMem_2 (aevalEqZero : BothOffVData L t) {ι : Type} (s : Finset ι) {p : ι → FieldPointAbsoluteValueStrictData L t → Prop}
    (h : ∀ i ∈ s, CharZeroIsHomogeneousCondition (p i)) : CharZeroIsHomogeneousCondition fun b => ∀ i ∈ s, p i b := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert i s _ ih =>
    exact hNNInProof (aevalEqZero.both _ _ (h i (by simp)) (ih fun j hj => h j (by simp [hj]))) fun b hb => by
      simpa using hb

theorem oneNeZeroMem (aevalEqZero : BothOffVData L t) (s : Finset Ω) :
    CharZeroIsHomogeneousCondition fun b : FieldPointAbsoluteValueStrictData L t => ∀ a ∈ s, b.1 a ≤ 1 ∧ (a ≠ 0 → b.1 a = 1) :=
  inductionOnEmptyMem_2 aevalEqZero s fun a _ => by
    by_cases h : a = 0
    · exact ⟨1, one_ne_zero, by simp [h]⟩
    · exact ⟨a, h, fun b hb => ⟨hb.le, fun _ => hb⟩⟩

theorem existsMeanFinite (k : SchemeBranchSmoothCurveIntegralData) (h : ElimInrCondition L t) {p : FieldPointAbsoluteValueStrictData L t → Prop} (hp : CharZeroIsHomogeneousCondition p) : ∃ b, p b := by
  obtain ⟨s, hs⟩ := (k.meanInProof h).finite GenElimCondition.numberFieldEqOne p hp
  obtain ⟨hc, π, hπ, hs', -⟩ := (k.meanInProof h).maximalIdealEqLog GenElimCondition.numberFieldEqOne
  obtain ⟨P, hP⟩ := @Infinite.exists_notMem_finset _ (@k.aevalEqAlgebraMap.ratFunc_8 L _ _ _ _ hc) (s.image π)
  obtain ⟨b, rfl⟩ := hπ P
  exact ⟨b, (hs b).resolve_right fun ⟨b', hb', e⟩ => hP (Finset.mem_image.2 ⟨b', hb', ((hs' b b').2 e).symm⟩)⟩

def finitePlaceLeInfinitePlace {N N' : GenElimCondition L t} (h : N.1 ≤ N'.1) (γ : Ω ≃ₐ[N'.1] Ω) : Ω ≃ₐ[N.1] Ω :=
  { γ.toRingEquiv with commutes' := fun a => γ.commutes ⟨a.1, h a.2⟩ }

theorem arithmeticEq {N N' : GenElimCondition L t} (h : N.1 ≤ N'.1) (γ : Ω ≃ₐ[N'.1] Ω) (a : Ω) : finitePlaceLeInfinitePlace h γ a = γ a := rfl

theorem submoduleEqDep (aevalEqZero : BothOffVData L t) {ι : Type} (s : Finset ι) (N : ι → GenElimCondition L t) (N₀ : GenElimCondition L t)
    (A : Finset Ω) : ∃ N' : GenElimCondition L t, N₀.1 ≤ N'.1 ∧ (∀ i ∈ s, (N i).1 ≤ N'.1) ∧ (∀ a ∈ A, a ∈ N'.1) ∧
      IsGalois L⟮t⟯ N'.1 := by
  have : ∃ N₁ : GenElimCondition L t, N₀.1 ≤ N₁.1 ∧ ∀ i ∈ s, (N i).1 ≤ N₁.1 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨N₀, le_rfl, by simp⟩
    | insert i s _ ih =>
      obtain ⟨N₁, h0, h1⟩ := ih
      have := N₁.2
      have := (N i).2
      refine ⟨⟨N₁.1 ⊔ (N i).1, inferInstance⟩, h0.trans le_sup_left, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact le_sup_right
      · exact (h1 j hj).trans le_sup_left
  obtain ⟨N₁, h0, h1⟩ := this
  obtain ⟨N', h2, h3, h4⟩ := aevalEqZero.level N₁ A
  exact ⟨N', h0.trans h2, fun i hi => (h1 i hi).trans h2, h3, h4⟩

def toFunMatrixZMod {ρ : ℕ} (κ : Fin ρ → Ω) : submoduleAddSubmonoid F ρ →ₗ[F] F × F where
  toFun := matrixZMod κ
  map_add' g g' := by simp [matrixZMod, Finset.sum_add_distrib]
  map_smul' c g := by simp [matrixZMod, Finset.mul_sum]

theorem matrixZModIdentity_6 {ρ : ℕ} (κ : Fin ρ → Ω) (g : submoduleAddSubmonoid F ρ) : toFunMatrixZMod κ g = matrixZMod κ g := rfl

end Arithmetic.Parshin.CanonicalClassInequality

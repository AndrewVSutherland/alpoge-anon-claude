import P.ArithmeticMiyaokaYau.BranchFrames.Tangent2
import P.ArithmeticMiyaokaYau.BranchFrames.Box

noncomputable section

namespace Arithmetic.Parshin.DataImpl

open Module FunctionFieldCurves IntermediateField SpecialisationHeights UnivFilterCondition Filter DynamicalSetting Val
open scoped Classical NNReal

theorem algebraMapDistinct_3 {k K : Type} [Field k] [Field K] [Algebra k K] (X : Frame k K) (c : k) :
    X.x ≠ algebraMap k K c := fun h => by
  have := X.hD
  rw [h, Derivation.map_algebraMap] at this
  exact zero_ne_one this

theorem addBound_45 {n₀ n₁ w : ℕ} (h₀ : 2 ≤ n₀) (h₁ : 2 ≤ n₁) (hw : w ∈ toNNRealIdentity n₀ n₁) :
    2 ≤ w ∧ w ≤ 2 * n₀ + n₁ + 1 := by
  simp only [toNNRealIdentity, Finset.mem_insert, Finset.mem_singleton] at hw
  omega

theorem AtTopMeasureCondition.mono {k K : Type} [Field k] [Field K] [Algebra k K] {X : Frame k K} {s w w' L : ℕ} (h : AtTopMeasureCondition X s w L)
    (hw : w' ≤ w) : AtTopMeasureCondition X s w' L := by
  have : s * w' * asIdealEqP X ≤ s * w * asIdealEqP X := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw)
  unfold AtTopMeasureCondition at *
  omega

theorem BijectiveOfRealCondition.zModIff {k K : Type} [Field k] [Field K] [Algebra k K] {X : Frame k K} {w r : ℕ} {f : Fin r → K}
    (h : BijectiveOfRealCondition X w f) (i : Fin r) : f i ∈ X.R w 0 := h.2 ▸ Submodule.subset_span ⟨i, rfl⟩

theorem submoduleEqLinearMap (sp : UnivFilterCondition.ModelCondition) {k K : Type} [Field k] [Field K] [Algebra k K] [IrreducibleSubmoduleCondition k K] (X : Frame k K)
    {g : ℕ} (hg : genusImpl k K = g) (h2 : 2 ≤ g) :
    (∃ f : Fin g → K, BijectiveOfRealCondition X 1 f) ∧ ∀ w ≥ 2, ∃ f : Fin (dim g w) → K, BijectiveOfRealCondition X w f := by
  subst hg
  have aux (w r : ℕ) (h : finrank k (X.R w 0) = r) : ∃ f : Fin r → K, BijectiveOfRealCondition X w f := by
    have := (sp.dim k K X w h2).1
    let e := finBasisOfFinrankEq k (X.R w 0) h
    refine ⟨fun i => e i, e.linearIndependent.map' (X.R w 0).subtype (Submodule.ker_subtype _), ?_⟩
    have := congrArg (Submodule.map (X.R w 0).subtype) e.span_eq
    rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top] at this
  exact ⟨aux 1 _ ((sp.dim k K X 1 h2).2.1 rfl), fun w hw => aux w _ ((sp.dim k K X w h2).2.2 hw)⟩

variable {I : Type} {U : Ultrafilter I} {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀] [Algebra k₀ F₀]
  [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i}
  {σ : ∀ i, PlaceImpl k₀ F₀ → PlaceImpl k (F i)} {X₀ : Frame k₀ F₀} {X : ∀ i, Frame k (F i)}

theorem valuationBoundIdentity_13 (hσ : SubringIsHomogeneousOneData U φ Φ σ) {r M : ℕ} (Q : Fin M → PlaceImpl k₀ F₀) (f : Fin r → F₀) :
    ∀ᶠ i in U, valuationBound_9 (fun j => σ i (Q j)) (fun j => Φ i (f j)) = (valuationBound_9 Q f).map (φ i) := by
  filter_upwards [eventually_all.mpr fun a => eventually_all.mpr fun j => hσ.val (Q j) (f a)] with i h
  ext a j
  exact h a j

theorem filterUpwardsEventuallyAllGt (hσ : SubringIsHomogeneousOneData U φ Φ σ) (hX : ∀ᶠ i in U, (X i).x = Φ i X₀.x) {M : ℕ} (Q : Fin M → PlaceImpl k₀ F₀) :
    ∀ᶠ i in U, (fun j => (σ i (Q j)).val (X i).x) = fun j => φ i ((Q j).val X₀.x) := by
  filter_upwards [eventually_all.mpr fun j => hσ.val (Q j) X₀.x, hX] with i h1 h2
  rw [h2]
  exact funext h1

theorem filterUpwardsAevalIff (h : FilterNatCastData (U : Filter I) (B := fun _ => k) φ) :
    ∀ᶠ i in U, ∀ (p : Prop) [Decidable p], φ i (if p then 1 else 0) = if p then 1 else 0 := by
  filter_upwards [h.one, h.aevalIff] with i h1 h2 p _
  split_ifs
  exacts [h1, h2]

theorem rangeFilterUpwards (h : FilterNatCastData (U : Filter I) (B := fun _ => k) φ) {s : ℕ} (b : Fin s → k₀) (n : ℕ) :
    ∀ᶠ i in U, ((n : k) ∉ Set.range fun j => φ i (b j)) ↔ (n : k₀) ∉ Set.range b := by
  filter_upwards [h.natCast n, eventually_all.mpr fun j => h.valuationIff_9 (b j) n] with i h1 h2
  rw [← h1]
  exact not_congr (exists_congr h2)

theorem castInProof_7 (hl : subfieldInProof_3 U φ Φ) (z : F₀) (l l' : ℕ) : ∀ᶠ i in U, Φ i (l' + (z - l)⁻¹) = l' + (Φ i z - l)⁻¹ := by
  filter_upwards [hl.hom.add l' (z - l)⁻¹, hl.hom.fderivIdentity (z - l), hl.hom.intermediateFieldGt z l, hl.hom.natCast l, hl.hom.natCast l']
    with i h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5]

variable [IrreducibleSubmoduleCondition k₀ F₀] [∀ i, IrreducibleSubmoduleCondition k (F i)]

theorem totalDegreeBound_4 (sp : UnivFilterCondition.ModelCondition) (hl : subfieldInProof_3 U φ Φ) (hX : ∀ᶠ i in U, (X i).x = Φ i X₀.x) :
    ∀ᶠ i in U, asIdealEqP (X i) = asIdealEqP X₀ := by
  filter_upwards [sp.degree I U k₀ F₀ k F φ Φ hl X₀.x (algebraMapDistinct_3 X₀), hX] with i h1 h2
  rw [asIdealEqP, h2]
  exact h1.2

theorem rangeIdentity_33 (sp : UnivFilterCondition.ModelCondition) (hl : subfieldInProof_3 U φ Φ) (hσ : SubringIsHomogeneousOneData U φ Φ σ) (hX : ∀ᶠ i in U, (X i).x = Φ i X₀.x)
    {s M L : ℕ} {b : Fin s → k₀} {Q : Fin M → PlaceImpl k₀ F₀} (h : Set.range Q = normLePow X₀ b L) :
    ∀ᶠ i in U, (Set.range fun j => σ i (Q j)) = normLePow (X i) (fun j => φ i (b j)) L := by
  filter_upwards [((sp.prodEqCard I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ).2.2 s b L).2] with i hi
  rw [hi, ← h, ← Set.range_comp]
  rfl

end Arithmetic.Parshin.DataImpl

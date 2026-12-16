import P.ArithmeticMiyaokaYau.FunctionDegrees.SubmoduleEqZero
noncomputable section
namespace Arithmetic.EffectiveFormImpl.ParamUnusedSectionVarsTheory
open FunctionFieldCurves Module
set_option linter.unusedSectionVars false

section
variable {K : Type} [Field K] [Algebra ℂ K] [IrreducibleSubmoduleCondition ℂ K]

theorem valueNeZero_581 (L : CardInjectiveSupportMonomialPrimes) (X : Frame ℂ K) (P : PlaceImpl ℂ K) {u : K} (hu : P.valuationIdentity u = 1) :
    X.D u ≠ 0 := by
  intro h0
  obtain ⟨D, hD⟩ := L.frameCondition ℂ K u (tNeAlgebraMap L P hu)
  have e := L.derivationCondition ℂ K D X.D u hD
  have h1 := X.hD
  rw [e, h0, zero_smul] at h1
  simp at h1

theorem powIff_20 (L : CardInjectiveSupportMonomialPrimes) (X : Frame ℂ K) (P : PlaceImpl ℂ K) {u t : K} (hu : P.valuationIdentity u = 1)
    (ht : P.valuationIdentity t = 1) (w : ℕ) (φ : K) : P.oneLeFinrank 0 (φ / X.D u ^ w) ↔ P.oneLeFinrank 0 (φ / X.D t ^ w) := by
  by_cases toOverBaseChange : φ = 0
  · simp [toOverBaseChange, PlaceImpl.oneLeFinrank]
  · have du := pow_ne_zero w (valueNeZero_581 L X P hu)
    have dt := pow_ne_zero w (valueNeZero_581 L X P ht)
    have e : P.valuationIdentity (X.D u) = P.valuationIdentity (X.D t) := by
      have := L.ratFunc_9 ℂ K X P u hu
      have := L.ratFunc_9 ℂ K X P t ht
      omega
    rw [valuationIff_3 P (div_ne_zero toOverBaseChange du), valuationIff_3 P (div_ne_zero toOverBaseChange dt), valuationIdentityIdentity_2 L P toOverBaseChange du,
      valuationIdentityIdentity_2 L P toOverBaseChange dt, orderIdentity_3 L P (valueNeZero_581 L X P hu), orderIdentity_3 L P (valueNeZero_581 L X P ht), e]

theorem existsFrame (L : CardInjectiveSupportMonomialPrimes) (fd : ArithmeticEffectiveFormCondition_4) : ∃ X : Frame ℂ K, toNatInProof ℂ X.x ≤ 2 * genusImpl ℂ K + 1 := by
  have := L.ratFunc_8 ℂ K
  obtain ⟨P⟩ : Nonempty (PlaceImpl ℂ K) := inferInstance
  obtain ⟨t, htd, ht⟩ := (fd ℂ K).param P
  obtain ⟨D, hD⟩ := L.frameCondition ℂ K t (tNeAlgebraMap L P ht)
  exact ⟨⟨t, D, hD⟩, htd⟩

theorem linearIndependentIdentity_6 (L : CardInjectiveSupportMonomialPrimes) (fd : ArithmeticEffectiveFormCondition_4) (X : Frame ℂ K) {g : ℕ} (hg : genusImpl ℂ K = g) :
    ∃ φ : Fin g → K, LinearIndependent ℂ φ ∧
      Submodule.span ℂ (Set.range φ) = X.R ((1 : ℕ) : ℤ) 0 := by
  rw [Nat.cast_one]
  have : FiniteDimensional ℂ (X.R 1 0) := L.ratFunc_5 ℂ K _
  have hr : finrank ℂ (X.R 1 0) = g := ((fd ℂ K).rank X).trans hg
  refine ⟨fun i => (Module.finBasisOfFinrankEq ℂ (X.R 1 0) hr i : K),
    (Module.finBasisOfFinrankEq ℂ (X.R 1 0) hr).linearIndependent.map' (X.R 1 0).subtype
      (Submodule.ker_subtype _), ?_⟩
  have e : Set.range (fun i => (Module.finBasisOfFinrankEq ℂ (X.R 1 0) hr i : K)) =
      (X.R 1 0).subtype '' Set.range (Module.finBasisOfFinrankEq ℂ (X.R 1 0) hr) := by
    rw [← Set.range_comp]
    rfl
  rw [e, Submodule.span_image, (Module.finBasisOfFinrankEq ℂ (X.R 1 0) hr).span_eq, Submodule.map_top,
    Submodule.range_subtype]

theorem linearIndependentIdentity_4 (L : CardInjectiveSupportMonomialPrimes) (fd : ArithmeticEffectiveFormCondition_4) (g : ℕ) : genusImpl ℂ K = g ↔ ∃ X : Frame ℂ K,
    ∃ φ : Fin g → K, LinearIndependent ℂ φ ∧ Submodule.span ℂ (Set.range φ) = X.R ((1 : ℕ) : ℤ) 0 := by
  constructor
  · intro hg
    obtain ⟨X, -⟩ := existsFrame L fd (K := K)
    exact ⟨X, linearIndependentIdentity_6 L fd X hg⟩
  · rintro ⟨X, φ, hi, hs⟩
    rw [Nat.cast_one] at hs
    rw [← (fd ℂ K).rank X, ← hs, finrank_span_eq_card hi, Fintype.card_fin]

end

theorem fMemSubmodule_15 {K : Type} [Field K] [Algebra ℂ K] {J : Type} (v : J → K) (M : Submodule ℂ K) :
    Submodule.span ℂ (Set.range v) = M ↔
      (∀ j, v j ∈ M) ∧ ∀ f, f ∈ M → f ∈ Submodule.span ℂ (Set.range v) := by
  constructor
  · intro h
    refine ⟨fun j => ?_, fun f hf => ?_⟩
    · rw [← h]
      exact Submodule.subset_span ⟨j, rfl⟩
    · rw [h]
      exact hf
  · rintro ⟨h1, h2⟩
    exact le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 h1)) fun f hf => h2 f hf

variable {Γ : EtaleCoordinates} {C : ∀ π, Γ.X π → FieldAlgTopParData} {φ : ∀ π x, (C π x).K}

theorem submoduleGt_50 (L : CardInjectiveSupportMonomialPrimes) (dl : PureEtaleCoordinatesSubmoduleData) (fd : ArithmeticEffectiveFormCondition_4) (kl : ModelConditionSubmonoidEndLamParData) (pb : SubmonoidEndSubmoduleEtaleData)
    {X : ∀ π x, Frame ℂ (C π x).K} {w : Γ.P → ℕ} (hc : submonoidEnd Γ C)
    (hX : LamToNatCondition Γ C fun π x => (X π x).x) (mapDomainEqDegree : lamInProof w) (hφ : LamToNatCondition Γ C φ) :
    submoduleInProof_43 Γ fun π x => φ π x ∈ (X π x).R (w π) 0 := by
  obtain ⟨g, tg, hg⟩ := kl.modelCondition hc
  refine submoduleInProof_43.congr ?_ fun π x => (fd ℂ _).mem (X π x) (w π) (φ π x)
  refine submoduleGt_20 dl pb hc fun Γ' ρ P hP => ?_
  have hc' := hc.pull ρ
  refine kl.complexInProof_2 (fun π => 2 * g (ρ.par π) + 1) hc' ((lamGtAdd_5 tg).comp ρ.powDvdIdeal) ?_ fun Γ'' ρ' u hu =>
    dl.and (submoduleEqOne_3 L dl fd kl pb (hc'.pull ρ') (hP.pull ρ') hu)
      (submoduleGt_79 L dl kl pb (hc'.pull ρ') (hP.pull ρ') (kl.div (hc'.pull ρ') ((hφ.pull ρ).pull ρ')
        (kl.pow (hc'.pull ρ') (kl.aevalEqPolynomial (hc'.pull ρ') ((hX.pull ρ).pull ρ') hu)
          ((mapDomainEqDegree.comp ρ.powDvdIdeal).comp ρ'.powDvdIdeal))))
  rintro π x u ⟨hu, h⟩
  obtain ⟨t, htd, ht⟩ := (fd ℂ _).param (P π x)
  have hg' : genusImpl ℂ (ρ.expMemC C π x).K ≤ g (ρ.par π) := hg (ρ.par π) (ρ.pt x)
  exact ⟨t, htd.trans (by omega), ht, (powIff_20 L _ _ hu ht _ _).1 h⟩

theorem submoduleIdentity_127 (L : CardInjectiveSupportMonomialPrimes) (dl : PureEtaleCoordinatesSubmoduleData) (fd : ArithmeticEffectiveFormCondition_4) (kl : ModelConditionSubmonoidEndLamParData) (pb : SubmonoidEndSubmoduleEtaleData)
    {J : Γ.P → Type} {φ' : ∀ π x, J π → (C π x).K} {X : ∀ π x, Frame ℂ (C π x).K} {w : Γ.P → ℕ}
    (hc : submonoidEnd Γ C) (hX : LamToNatCondition Γ C fun π x => (X π x).x) (mapDomainEqDegree : lamInProof w) (hJImpl : FormsNcardCondition J)
    (hφ : ComapDistinctCondition_2 Γ C J φ') :
    submoduleInProof_43 Γ fun π x => Submodule.span ℂ (Set.range (φ' π x)) = (X π x).R (w π) 0 := by
  obtain ⟨ex, existsValuationBoundOut, hex⟩ := hX.1
  obtain ⟨g, tg, hg⟩ := kl.modelCondition hc
  refine submoduleInProof_43.congr ?_ fun π x => fMemSubmodule_15 (φ' π x) ((X π x).R (w π) 0)
  refine dl.and (dl.encodeInProof hJImpl fun Γ' ρ j =>
    submoduleGt_50 L dl fd kl pb (hc.pull ρ) (hX.pull ρ) (mapDomainEqDegree.comp ρ.powDvdIdeal) (hφ.denumerableIdentity ρ j)) ?_
  refine kl.complexInProof (fun π => w π * (2 * g π + 2 * ex π)) hc
    (mapDomainEqDegree.mul (((lamInProof.const 2).mul tg).add ((lamInProof.const 2).mul existsValuationBoundOut))) ?_ fun Γ' ρ f hf =>
      dl.imp (submoduleGt_50 L dl fd kl pb (hc.pull ρ) (hX.pull ρ) (mapDomainEqDegree.comp ρ.powDvdIdeal) hf)
        (kl.span (hc.pull ρ) (hJImpl.comp ρ.powDvdIdeal) (hφ.pull ρ) hf)
  intro π x h f hf
  exact h f (((fd ℂ _).form (X π x) (w π) f hf).trans
    (Nat.mul_le_mul_left _ (by have := hg π x; have : toNatInProof ℂ (X π x).x ≤ ex π := hex π x; omega))) hf

theorem submoduleIdentity_147 (L : CardInjectiveSupportMonomialPrimes) (dl : PureEtaleCoordinatesSubmoduleData) (fd : ArithmeticEffectiveFormCondition_4) (kl : ModelConditionSubmonoidEndLamParData) (pb : SubmonoidEndSubmoduleEtaleData)
    {g : Γ.P → ℕ} (hc : submonoidEnd Γ C) (lamInProof_114 : lamInProof g) : submoduleInProof_43 Γ fun π x => genusImpl ℂ (C π x).K = g π := by
  obtain ⟨gb, hModelCondition, hgb⟩ := kl.modelCondition hc
  refine submoduleInProof_43.congr ?_ fun π x => linearIndependentIdentity_4 L fd (g π)
  refine kl.submonoidEndLam (fun π => 2 * gb π + 1) hc (lamGtAdd_5 hModelCondition) ?_ fun Γ' ρ X hX => ?_
  · rintro π x X ⟨φ, hi, hs⟩
    have hgen := (linearIndependentIdentity_4 L fd (g π)).2 ⟨X, φ, hi, hs⟩
    obtain ⟨X', hX'⟩ := existsFrame L fd (K := (C π x).K)
    exact ⟨X', hX'.trans (by have := hgb π x; omega), linearIndependentIdentity_6 L fd X' hgen⟩
  · obtain ⟨ex, existsValuationBoundOut, hex⟩ := hX.1
    have hc' := hc.pull ρ
    refine kl.ex (W := fun π => Fin (g (ρ.par π))) (fun π => 2 * gb (ρ.par π) + 2 * ex π) hc'
      ((((lamInProof.const 2).mul hModelCondition).comp ρ.powDvdIdeal).add ((lamInProof.const 2).mul existsValuationBoundOut)) ?_ fun Γ'' ρ' φ hφ =>
        dl.and (kl.indep (hc'.pull ρ') (FormsNcardCondition.fin ((lamInProof_114.comp ρ.powDvdIdeal).comp ρ'.powDvdIdeal)) hφ)
          (submoduleIdentity_127 L dl fd kl pb (w := fun _ => 1) (hc'.pull ρ') (hX.pull ρ') (.const 1)
            (FormsNcardCondition.fin ((lamInProof_114.comp ρ.powDvdIdeal).comp ρ'.powDvdIdeal)) hφ)
    rintro π x φ ⟨hi, hs⟩
    refine ⟨φ, fun j => ?_, hi, hs⟩
    have hj : φ j ∈ (X π x).R ((1 : ℕ) : ℤ) 0 := by
      rw [← hs]
      exact Submodule.subset_span ⟨j, rfl⟩
    have := (fd ℂ _).form (X π x) 1 (φ j) hj
    have : genusImpl ℂ (ρ.expMemC C π x).K ≤ gb (ρ.par π) := hgb (ρ.par π) (ρ.pt x)
    have : toNatInProof ℂ (X π x).x ≤ ex π := hex π x
    omega

end Arithmetic.EffectiveFormImpl.ParamUnusedSectionVarsTheory

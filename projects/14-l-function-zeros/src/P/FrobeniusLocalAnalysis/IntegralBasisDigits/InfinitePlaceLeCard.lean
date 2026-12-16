module

public import P.GaloisResidueFamilies.DepthFamilyConstruction.Depth
public import P.GaloisResidueFamilies.DepthFamilyConstruction.ValCastOfLtValLt
public import P.GaloisResidueFamilies.DepthFamilyConstruction.InfinitePlaceLeCard
public import P.GaloisResidueFamilies.DepthFamilyConstruction.InjectiveGt
public import P.GaloisPrimeEstimates.ModulusChanges.ModModOfDvd

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {D : Type} [Fintype D] [DecidableEq D]

theorem zModIff_12 {Ω M : ℕ} [NeZero Ω] [NeZero M] (X : MixedSampleSpace → expIdentity D (Ω * M)) :
    IsUniformLocal X ↔ IsUniformLocal (pairVariables (fun o j => (((X o j).val : ℕ) : ZMod Ω)) (fun o j => (((X o j).val / Ω : ℕ) : ZMod M))) := by
  have hb := ModModOfDvdValNatCastTheory.bijectiveGtAdjoinMembership D Ω M (q := Ω * M) rfl
  constructor
  · intro hX
    exact ModModOfDvdValNatCastTheory.equivOfBijective_2 hX hb
  · intro h
    let e := Equiv.ofBijective _ hb
    have h2 := ModModOfDvdValNatCastTheory.equivOfBijective_2 h e.symm.bijective
    convert h2 using 1
    funext o
    exact (e.symm_apply_apply (X o)).symm

theorem expIdentityLeCard_11 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) (X : MixedSampleSpace → expIdentity D q₁)
    (hX : IsUniformLocal X) : ∃ (Θ : Type) (_ : Fintype Θ) (W : MixedSampleSpace → Θ) (f : expIdentity D q₁ → Θ → expIdentity D q₂),
      Indep X W ∧ IsUniformLocal (fun o => f (X o) (W o)) ∧
        eventProbability (fun o => ∃ j, (f (X o) (W o) j).val ≠ (X o j).val) ≤ Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  obtain ⟨Θ, hΘ, hNeInProof, f, hf⟩ := MeasureRealIUnionFintypeLeValCastTheory.cardBound_202 (D := D) h
  obtain ⟨W, hW, hi⟩ := ArithmeticProofFramework.ResidueGeometry.isRatLeSqrt Θ hX.1
  have indepInProof_38 : IsUniformLocal (pairVariables X W) := ArithmeticProofFramework.ResidueGeometry.indepIff.2 ⟨hX, hW, hi.symm⟩
  obtain ⟨V, hV, hFilterIdentity⟩ := ArithmeticProofFramework.ResidueGeometry.isRatLeSqrt Unit indepInProof_38.1
  have h3 := hf X W V (ArithmeticProofFramework.ResidueGeometry.indepIff.2 ⟨indepInProof_38, hV, hFilterIdentity.symm⟩)
  exact ⟨Θ, hΘ, W, f, hi.symm, ExportDependsOnTheory.submoduleSubmoduleHA h3.1, h3.2⟩

theorem expIdentityLeCard_17 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) (X : MixedSampleSpace → expIdentity D q₂)
    (hX : IsUniformLocal X) : ∃ (Θ : Type) (_ : Fintype Θ) (W : MixedSampleSpace → Θ) (f : expIdentity D q₂ → Θ → expIdentity D q₁),
      Indep X W ∧ IsUniformLocal (fun o => f (X o) (W o)) ∧
        eventProbability (fun o => ∃ j, (f (X o) (W o) j).val ≠ (X o j).val) ≤ Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  obtain ⟨Θ, hΘ, hNeInProof, f, hf⟩ := MeasureRealIUnionFintypeLeValCastTheory.cardBound_219 (D := D) h
  obtain ⟨W, hW, hi⟩ := ArithmeticProofFramework.ResidueGeometry.isRatLeSqrt Θ hX.1
  have indepInProof_38 : IsUniformLocal (pairVariables X W) := ArithmeticProofFramework.ResidueGeometry.indepIff.2 ⟨hX, hW, hi.symm⟩
  obtain ⟨V, hV, hFilterIdentity⟩ := ArithmeticProofFramework.ResidueGeometry.isRatLeSqrt Unit indepInProof_38.1
  have h3 := hf X W V (ArithmeticProofFramework.ResidueGeometry.indepIff.2 ⟨indepInProof_38, hV, hFilterIdentity.symm⟩)
  exact ⟨Θ, hΘ, W, f, hi.symm, ExportDependsOnTheory.submoduleSubmoduleHA h3.1, h3.2⟩

theorem cardBound_140 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (f : expIdentity D q₁ → Θ → expIdentity D q₂),
      ∀ (X : MixedSampleSpace → expIdentity D q₁) (W : MixedSampleSpace → Θ) {Γ : Type} [Fintype Γ] (V : MixedSampleSpace → Γ), IsUniformLocal (pairVariables (pairVariables X W) V) →
        IsUniformLocal (pairVariables (fun o => f (X o) (W o)) V) ∧
          eventProbability (fun o => ∃ j, (f (X o) (W o) j).val ≠ (X o j).val) ≤ Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  exact MeasureRealIUnionFintypeLeValCastTheory.cardBound_202 h

theorem cardBound_120 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (f : expIdentity D q₂ → Θ → expIdentity D q₁),
      ∀ (X : MixedSampleSpace → expIdentity D q₂) (W : MixedSampleSpace → Θ) {Γ : Type} [Fintype Γ] (V : MixedSampleSpace → Γ), IsUniformLocal (pairVariables (pairVariables X W) V) →
        IsUniformLocal (pairVariables (fun o => f (X o) (W o)) V) ∧
          eventProbability (fun o => ∃ j, (f (X o) (W o) j).val ≠ (X o j).val) ≤ Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  exact MeasureRealIUnionFintypeLeValCastTheory.cardBound_219 h

theorem zModIdentity_15 {k M : ℕ} [NeZero k] [NeZero M] (E : MixedSampleSpace → expIdentity D k) (ValuationMatrixCondition : MixedSampleSpace → expIdentity D M)
    (h : IsUniformLocal (pairVariables E ValuationMatrixCondition)) :
    IsUniformLocal (fun o j => (((E o j).val + k * (ValuationMatrixCondition o j).val : ℕ) : ZMod (k * M))) ∧
      ∀ o j, (((((E o j).val + k * (ValuationMatrixCondition o j).val : ℕ) : ZMod (k * M)).val : ℕ) : ZMod k) = E o j := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hlt : ∀ (a : ZMod k) (b : ZMod M), a.val + k * b.val < k * M := by
    intro a b
    have ha := ZMod.val_lt a
    have hb := ZMod.val_lt b
    calc a.val + k * b.val < k + k * b.val := by omega
      _ = k * (b.val + 1) := by ring
      _ ≤ k * M := Nat.mul_le_mul_left _ (by omega)
  have hvalImpl : ∀ (a : ZMod k) (b : ZMod M),
      (((a.val + k * b.val : ℕ) : ZMod (k * M))).val = a.val + k * b.val :=
    fun a b => ZMod.val_cast_of_lt (hlt a b)
  have hbij : Function.Bijective (fun p : expIdentity D k × expIdentity D M =>
      (fun j => (((p.1 j).val + k * (p.2 j).val : ℕ) : ZMod (k * M)) : expIdentity D (k * M))) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun p p' hpp => ?_, ?_⟩
    · have hj : ∀ j, (p.1 j).val + k * (p.2 j).val = (p'.1 j).val + k * (p'.2 j).val := by
        intro j
        have := congrArg ZMod.val (congrFun hpp j)
        simpa only [hvalImpl] using this
      have h1 : ∀ j, (p.1 j).val = (p'.1 j).val := by
        intro j
        have := congrArg (· % k) (hj j)
        simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at this
        exact this
      have h2 : ∀ j, (p.2 j).val = (p'.2 j).val := by
        intro j
        have := congrArg (· / k) (hj j)
        simp only [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt (ZMod.val_lt _), zero_add] at this
        exact this
      exact Prod.ext (funext fun j => ZMod.val_injective _ (h1 j))
        (funext fun j => ZMod.val_injective _ (h2 j))
    · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow]
  refine ⟨ModModOfDvdValNatCastTheory.equivOfBijective_2 h hbij, fun o j => ?_⟩
  rw [hvalImpl, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

theorem indepGt_9 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} (Z : ∀ i, MixedSampleSpace → Γ i)
    (hZImpl : ∀ i, Loc (Z i)) (Θ : Type) [Fintype Θ] [Nonempty Θ] :
    ∃ W : MixedSampleSpace → Θ, IsUniformLocal W ∧ Indep (fun o i => Z i o) W := by
  obtain ⟨W, hW, hi⟩ := ArithmeticProofFramework.ResidueGeometry.isRatLeSqrt Θ (ArithmeticProofFramework.ResidueGeometry.Loc.productSubmodules hZImpl)
  exact ⟨W, hW, hi.symm⟩

theorem injectiveGt_6 {Θ Γ : Type} [Fintype Θ] [DecidableEq Θ] [Fintype Γ] [DecidableEq Γ] (W : MixedSampleSpace → Θ)
    (hW : IsUniformLocal W) (h : Θ → Γ) (hH : IsUniformLocal (fun o => h (W o))) :
    ∃ (Ξ : Type) (_ : Fintype Ξ) (C : Θ → Ξ), IsUniformLocal (pairVariables (fun o => h (W o)) (fun o => C (W o))) ∧
      Function.Injective (fun θ => (h θ, C θ)) := by
  exact DivEqOfEqMulLeftSigmaEquivProdTheory.injectiveGt_6 W hW h hH

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L}

theorem infinitePlaceLeCard {q : ℕ} [NeZero q] (X : MixedSampleSpace → expIdentity w.D q) {Δ : Type} [Fintype Δ] (Z : MixedSampleSpace → Δ)
    (hXZ : IsUniformLocal (pairVariables X Z)) (infinitePlaceInProof : Δ → 𝓞 L) {MvPolynomialCardCondition_2 : ℕ} (hB : ∀ δ, univSup_2 (w.linearIndependentMemSubmodule 1) (infinitePlaceInProof δ) ≤ MvPolynomialCardCondition_2) :
    IsUniformLocal (pairVariables (w.submoduleSubfieldZMod 1 X (infinitePlaceInProof ∘ Z)) Z) ∧
      eventProbability (fun o => w.submoduleInProof_5 1 (w.submoduleSubfieldZMod 1 X (infinitePlaceInProof ∘ Z)) o ≠ w.submoduleInProof_5 1 X o + infinitePlaceInProof (Z o)) ≤ Fintype.card w.D * MvPolynomialCardCondition_2 / q := by
  exact AddRightIndepTheory.infinitePlaceLeCard X Z hXZ infinitePlaceInProof hB

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData

module
public import P.FaltingsHeightBounds.GaussValuationExtensions.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.HclosureHcomp
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.Hconj
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.AlgebraMapToAlgebra
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.HcompAlgebraMap
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.ArithmeticAbelianHeights
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.ExistsBasisCoord
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.HnHsmul
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.ToAlgebraAlgebraMap
public import P.FaltingsHeightBounds.HeightBaseChange.AlgebraMapToAlgebra
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual.TopFormModelRegularCondition

open Module NumberField

section SubgroupCoreConditionCondition

variable {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ}

theorem mulIdentity_68 (u φ : F) (x : Fin g → F) : natDegreeIdentity L (u * φ) x = u • natDegreeIdentity L φ x := mul_smul _ _ _

theorem formNeZero [CharZero L] (hB : CharZeroMatrixCondition) {φ : F} {x : Fin g → F} (hx : AlgebraicIndependent L x)
    (hφ : φ ≠ 0) : natDegreeIdentity L φ x ≠ 0 := by
  rw [← mul_one φ, mulIdentity_68]
  exact smul_ne_zero hφ ((hB L F g x).2.1.1 hx)

end SubgroupCoreConditionCondition

variable {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra AlgebraicClosureCarrier F]
  {a : L →+* AlgebraicClosureCarrier} {ψ : K →+* F} {g : ℕ}

theorem algebraMapEqH_2 (hc : IsCompositumAlgebraMapCondition a ψ) {h : K} {c : AlgebraicClosureCarrier} (e : ψ h = algebraMap AlgebraicClosureCarrier F c) :
    ∃ l : L, algebraMap L K l = h := by
  obtain ⟨-, lin, -⟩ := hc
  have castHomIdentity_3 (x : Fin 2 → K) (hx : ∀ s t : L, algebraMap L K s * x 0 + algebraMap L K t * x 1 = 0 → s = 0 ∧ t = 0)
      (s t : AlgebraicClosureCarrier) (hst : algebraMap AlgebraicClosureCarrier F s * ψ (x 0) + algebraMap AlgebraicClosureCarrier F t * ψ (x 1) = 0) : s = 0 ∧ t = 0 := by
    letI : Algebra L K := (algebraMap L K).toAlgebra
    letI : Algebra AlgebraicClosureCarrier F := (algebraMap AlgebraicClosureCarrier F).toAlgebra
    have k := lin 2 x (Fintype.linearIndependent_iff.2 fun v hvImpl i => by
      rw [Fin.sum_univ_two] at hvImpl
      have := hx (v 0) (v 1) hvImpl
      fin_cases i
      exacts [this.1, this.2])
    have := Fintype.linearIndependent_iff.1 k ![s, t] (by rw [Fin.sum_univ_two]; exact hst)
    exact ⟨by simpa using this 0, by simpa using this 1⟩
  by_contra hn
  push_neg at hn
  have z := castHomIdentity_3 ![1, h] (fun s t hst => by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one] at hst
    by_cases ht : t = 0
    · subst ht
      exact ⟨by simpa using hst, rfl⟩
    · have t0 : algebraMap L K t ≠ 0 := by simpa using ht
      refine (hn (-s / t) ?_).elim
      rw [map_div₀, map_neg, div_eq_iff t0]
      linear_combination -hst) c (-1) (by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_one, mul_one, e, map_neg]
    ring)
  exact absurd z.2 (by simp)

theorem lamEqAlgebraMap (hM : CharZeroAlgebraMapCondition) (hc : IsCompositumAlgebraMapCondition a ψ) {φ φ' : K} {x x' : Fin g → K}
    (h : natDegreeIdentity L φ x = natDegreeIdentity L φ' x') : natDegreeIdentity AlgebraicClosureCarrier (ψ φ) (ψ ∘ x) = natDegreeIdentity AlgebraicClosureCarrier (ψ φ') (ψ ∘ x') := by
  have neg {L F : Type} [Field L] [Field F] [Algebra L F] (u : F) (y : Fin g → F) : natDegreeIdentity L (-u) y = -natDegreeIdentity L u y :=
    neg_smul _ _
  have k := (hM L K AlgebraicClosureCarrier F a ψ g 2 ![φ, -φ'] ![x, x'] hc.1).1 (by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [h, neg, add_neg_cancel])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at k
  rwa [map_neg, neg, add_neg_eq_zero] at k

theorem valueNeZero_612 (hB : CharZeroMatrixCondition) (m : TopFormModel L K g) : m.natDegreeIdentity ≠ 0 :=
  formNeZero hB m.isTranscendenceBasis.1 fun h => m.coeff_ne_zero (Subtype.ext h)

variable {φ₀ : F} {x₀ : Fin g → F}

theorem regularIffCoeff (hB : CharZeroMatrixCondition) (hA : TopFormModelCoordCondition) (hAB : RelIndexCondition_2) (hS : NumberFieldCondition_8) (hc : IsCompositumAlgebraMapCondition a ψ)
    (hspImpl : AlgebraMapCondition_16 φ₀ x₀) (m : TopFormModel L K g) : m.Regular ↔ ∃ c : AlgebraicClosureCarrier, c ≠ 0 ∧
      natDegreeIdentity AlgebraicClosureCarrier (ψ m.coeff) (ψ ∘ fun j => (m.coord j : K)) = natDegreeIdentity AlgebraicClosureCarrier (algebraMap AlgebraicClosureCarrier F c * φ₀) x₀ := by
  obtain ⟨basis, norm⟩ := (hA L K g).1 m
  have hNeInProof : (m.coeff : K) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  have base := hAB L K F a ψ hc g (m.coeff : K) (fun j => (m.coord j : K))
  have hb : BijectiveOfRealCondition AlgebraicClosureCarrier (ψ ∘ fun j => (m.coord j : K)) := base.1.1 basis
  have hn : ψ m.coeff ≠ 0 := (map_ne_zero ψ).2 hNeInProof
  have arch (σ : AlgebraicClosureCarrier →+* ℂ) :
      topFormModelCoeff σ (ψ m.coeff) (ψ ∘ fun j => (m.coord j : K)) = m.eNNReal (σ.comp a) := by
    rw [base.2 basis hNeInProof σ, norm]
  constructor
  · intro r
    obtain ⟨c, e⟩ := (hspImpl.2.2 _ _).1 ⟨hb, hn, fun σ => by rw [arch]; exact r _⟩
    refine ⟨c, fun c0 => formNeZero hB hb.1 hn ?_, e⟩
    rw [e, c0, map_zero, zero_mul]
    exact zero_smul _ _
  · rintro ⟨c, c0, e⟩ s
    obtain ⟨σ, rfl⟩ := (hS L a).2.2.1 s
    rw [← arch, (hspImpl.2.2 _ _).2 c hb hn e σ]
    have p := hspImpl.1.2.2 σ
    refine ⟨ENNReal.mul_pos ?_ p.1.ne', ENNReal.mul_lt_top (by simp) p.2⟩
    simpa using c0

theorem regularInProof_3 (hB : CharZeroMatrixCondition) (hM : CharZeroAlgebraMapCondition) (hA : TopFormModelCoordCondition) (hAB : RelIndexCondition_2) (hS : NumberFieldCondition_8)
    (hc : IsCompositumAlgebraMapCondition a ψ) (hspImpl : AlgebraMapCondition_16 φ₀ x₀) {m m' : TopFormModel L K g} {l : L} (hl : l ≠ 0)
    (e : m.natDegreeIdentity = algebraMap L K l • m'.natDegreeIdentity) (r : m'.Regular) : m.Regular := by
  obtain ⟨c, c0, e'⟩ := (regularIffCoeff hB hA hAB hS hc hspImpl m').1 r
  refine (regularIffCoeff hB hA hAB hS hc hspImpl m).2 ⟨a l * c, mul_ne_zero ((map_ne_zero a).2 hl) c0, ?_⟩
  have k := lamEqAlgebraMap hM hc (φ := (m.coeff : K)) (φ' := algebraMap L K l * m'.coeff)
    (x := fun j => (m.coord j : K)) (x' := fun j => (m'.coord j : K)) (by rw [mulIdentity_68]; exact e)
  have hl' : ψ (algebraMap L K l) = algebraMap AlgebraicClosureCarrier F (a l) := RingHom.congr_fun hc.1 l
  rw [k, map_mul, hl', mulIdentity_68, e', ← mulIdentity_68, ← mul_assoc, ← map_mul]

theorem lNeAlgebraMap (hB : CharZeroMatrixCondition) (hM : CharZeroAlgebraMapCondition) (hA : TopFormModelCoordCondition) (hAB : RelIndexCondition_2) (hS : NumberFieldCondition_8)
    (hc : IsCompositumAlgebraMapCondition a ψ) (hspImpl : AlgebraMapCondition_16 φ₀ x₀) {m m' : TopFormModel L K g} (r : m.Regular)
    (r' : m'.Regular) : ∃ l : L, l ≠ 0 ∧ m.natDegreeIdentity = algebraMap L K l • m'.natDegreeIdentity := by
  obtain ⟨c, c0, e⟩ := (regularIffCoeff hB hA hAB hS hc hspImpl m).1 r
  obtain ⟨c', hValueNonneg_32, e'⟩ := (regularIffCoeff hB hA hAB hS hc hspImpl m').1 r'
  have basis' := ((hA L K g).1 m').1
  have hne' : (m'.coeff : K) ≠ 0 := fun h => m'.coeff_ne_zero (Subtype.ext h)
  obtain ⟨h, hh, -⟩ := ((hB L K g fun j => (m'.coord j : K)).2.2 basis').1 m.natDegreeIdentity
  obtain ⟨u, hu⟩ : ∃ u, h = u * m'.coeff := ⟨h / m'.coeff, (div_mul_cancel₀ h hne').symm⟩
  have k := lamEqAlgebraMap hM hc (φ := (m.coeff : K)) (φ' := h) (x := fun j => (m.coord j : K))
    (x' := fun j => (m'.coord j : K)) hh
  have k' : algebraMap AlgebraicClosureCarrier F c • natDegreeIdentity AlgebraicClosureCarrier φ₀ x₀ = (ψ u * algebraMap AlgebraicClosureCarrier F c') • natDegreeIdentity AlgebraicClosureCarrier φ₀ x₀ := by
    rw [← mulIdentity_68, ← mulIdentity_68, ← e, mul_assoc, mulIdentity_68 (ψ u), ← e', ← mulIdentity_68, ← map_mul, ← hu]
    exact k
  have k2Impl := smul_left_injective F (formNeZero (L := AlgebraicClosureCarrier) hB hspImpl.1.1.1 hspImpl.1.2.1) k'
  obtain ⟨l, hl⟩ := algebraMapEqH_2 hc (h := u) (c := c / c') (by
    rw [map_div₀, eq_div_iff ((map_ne_zero _).2 hValueNonneg_32), ← k2Impl])
  refine ⟨l, fun analyticAtInProof => c0 ?_, ?_⟩
  · rw [analyticAtInProof, map_zero] at hl
    rw [← hl, map_zero, zero_mul] at k2Impl
    exact (map_eq_zero _).1 k2Impl
  · rw [hh, hl, hu, mulIdentity_68]
    rfl

theorem submoduleEqDep (basisInProof_18 : IntermediateFieldFiniteDimensional_4) (hc : IsCompositumAlgebraMapCondition a ψ) (S : Finset F) :
    ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (_ : IsGalois L L')
      (_ : FiniteDimensional L L') (a' : L' →+* AlgebraicClosureCarrier) (K' : Type) (_ : Field K') (_ : Algebra L' K')
      (_ : Algebra K K') (ψ' : K' →+* F), IsCompositum (algebraMap L L') (algebraMap L K) (algebraMap L' K')
        (algebraMap K K') ∧ IsCompositumAlgebraMapCondition a' ψ' ∧ (S : Set F) ⊆ Set.range ψ' := by
  obtain ⟨L₁, _, -, aevalMemSubmodule, hS⟩ := (basisInProof_18 L K F a ψ hc).1 S ∅
  let L₂ := IntermediateField.normalClosure ℚ L₁ AlgebraicClosureCarrier
  have le : L₁ ≤ L₂ := IntermediateField.le_normalClosure L₁
  haveI : NumberField L₂ := { to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ L₂).injective }
  let b : L →+* L₂ := a.codRestrict L₂.toSubfield fun x => le (aevalMemSubmodule ⟨x, rfl⟩)
  letI : Algebra L L₂ := b.toAlgebra
  have hb : (algebraMap L₂ AlgebraicClosureCarrier).comp (algebraMap L L₂) = a := by ext; rfl
  obtain ⟨⟨K', _, _, _, hK'⟩, sumMemSubmodule_2⟩ := (basisInProof_18 L K F a ψ hc).2 L₂ (algebraMap L L₂) (algebraMap L₂ AlgebraicClosureCarrier) hb
  obtain ⟨ψ', hc', -, hrange⟩ := sumMemSubmodule_2 K' hK'
  haveI : IsGalois L L₂ := IsGalois.tower_top_of_isGalois ℚ L L₂
  haveI : FiniteDimensional L L₂ := Module.Finite.of_restrictScalars_finite ℚ L L₂
  refine ⟨L₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, algebraMap L₂ AlgebraicClosureCarrier, K',
    inferInstance, inferInstance, inferInstance, ψ', hK', hc', fun y hy => ?_⟩
  rw [← RingHom.coe_fieldRange, hrange]
  exact Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono
    (show (L₁ : Set AlgebraicClosureCarrier) ⊆ Set.range (algebraMap L₂ AlgebraicClosureCarrier) from fun z hz => ⟨⟨z, le hz⟩, rfl⟩)))
    (hS hy)

end Arithmetic.AbelianHeights.Dual.TopFormModelRegularCondition

namespace Arithmetic.AbelianHeights.Dual

open TopFormModelRegularCondition

theorem hclosureHcompHnHsmul : ValuationConditionCondition_38 := by
  classical
  intro hB hM hA hAB hS basisInProof_18 L K F _ _ _ _ _ _ a ψ hc g φ₀ x₀ hspImpl
  have hHclosureHcompIdentity : NumberFieldIsGaloisCondition_34 := hclosureHcomp algebraMapToAlgebra
    (hconjInProof algebraMapToAlgebra_3 hcompAlgebraMap) arithmeticAbelianHeights_129
    existsBasisCoord_2 hnHsmul
  obtain ⟨L', _, _, _, _, _, a', K', _, _, _, ψ', hK', hc', hsub⟩ :=
    submoduleEqDep basisInProof_18 hc (insert φ₀ (Finset.univ.image x₀))
  obtain ⟨φ₁, hφ₁⟩ := hsub (Finset.mem_insert_self _ _)
  choose x₁ hx₁ using fun j => hsub (Finset.mem_insert_of_mem (Finset.mem_image_of_mem x₀ (Finset.mem_univ j)))
  have hx : ψ' ∘ x₁ = x₀ := funext hx₁
  have hHcIdentity_3 : BijectiveOfRealCondition L' x₁ := ((hAB L' K' F a' ψ' hc' g φ₁ x₁).1).2 (hx ▸ hspImpl.1.1)
  have hMapZeroDistinct_17 : φ₁ ≠ 0 := fun h => hspImpl.1.2.1 (by rw [← hφ₁, h, map_zero])
  obtain ⟨m₁, hBasis_3, hBasis_2⟩ := ((hA L' K' g).2 φ₁ x₁ hHcIdentity_3 hMapZeroDistinct_17).1
  have hRegularEqHc : m₁.Regular := (regularIffCoeff hB hA hAB hS hc' hspImpl m₁).2 ⟨1, one_ne_zero, by
    rw [map_one, one_mul, hBasis_3, hφ₁, ← hx]
    congr 1
    exact funext fun j => by simp [hBasis_2]⟩
  obtain ⟨m, hAlgebraMapHK, -⟩ := hHclosureHcompIdentity g L L' K K' (algebraMap K K') hK'
    (fun _ _ r r' => lNeAlgebraMap hB hM hA hAB hS hc' hspImpl r r')
    (fun _ _ _ analyticAtInProof e r' => regularInProof_3 hB hM hA hAB hS hc' hspImpl analyticAtInProof e r') ⟨m₁, hRegularEqHc⟩
    (toAlgebraAlgebraMap_3 g L L' K K' (algebraMap K K') hK' ⟨m₁⟩)
  refine ⟨m, hAlgebraMapHK, fun m' => ⟨fun r' => ?_, fun ⟨l, e⟩ => ?_⟩⟩
  · obtain ⟨l, -, e⟩ := lNeAlgebraMap hB hM hA hAB hS hc hspImpl r' hAlgebraMapHK
    exact ⟨l, e⟩
  · have analyticAtInProof : l ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_smul] at e
      exact valueNeZero_612 hB m' e
    exact regularInProof_3 hB hM hA hAB hS hc hspImpl analyticAtInProof e hAlgebraMapHK

end Arithmetic.AbelianHeights.Dual

module
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.Tangent2
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.RelativeForm
open SmoothPlaces _root_.Arithmetic.AbelianHeights.Dual

namespace AevalEquivFieldAlgebraMapApplyCoeTheory

theorem mapDivMulDivMulLeftEq_2 {W ι : Type} {p : W → ι → ℂ} {σ : ℂ ≃+* ℂ} {b : W} (hp : p b ≠ 0)
    (h : ArithmeticAbelianHeightsCondition_4 p σ b b) (i j : ι) : σ (p b i / p b j) = p b i / p b j := by
  obtain ⟨κ, hκ⟩ := h
  have hκ' : ∀ i, σ (p b i) = κ * p b i := fun i => by simpa using congrFun hκ i
  have hValueNonneg_22 : κ ≠ 0 := by
    rintro rfl
    exact hp (funext fun i => by simpa using hκ' i)
  rw [map_div₀, hκ', hκ', mul_div_mul_left _ _ hValueNonneg_22]

theorem addSubgroupCarrier {W ι : Type} {p : W → ι → ℂ} {B : Subfield ℂ} {σ : ℂ ≃+* ℂ} (hσ : ∀ y ∈ B, σ y = y) {b : W}
    (hp : p b ≠ 0) (hb : AlgOfSizeQuotOfSizeCondition p B b) : ArithmeticAbelianHeightsCondition_4 p σ b b := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hp
  have hLogIdentity_27 : σ (p b j) ≠ 0 := by simpa using hj
  refine ⟨σ (p b j) / p b j, funext fun i => ?_⟩
  have h := hσ _ (hb i j)
  rw [map_div₀, div_eq_div_iff hLogIdentity_27 hj] at h
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, eq_div_iff hj]
  linear_combination h

theorem aevalEquivFieldInProof (hA : SubfieldCountableCondition_4) {W ι : Type} {p : W → ι → ℂ} {B : Subfield ℂ} (hB : Countable B)
    {b : W} (hp : p b ≠ 0) (h : ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ B, σ y = y) → ArithmeticAbelianHeightsCondition_4 p σ b b) : AlgOfSizeQuotOfSizeCondition p B b :=
  fun i j => (hA B hB).2 _ fun σ hσ => mapDivMulDivMulLeftEq_2 hp (h σ hσ) i j

theorem countableInProof_18 : Countable AlgebraicClosureCarrier := by
  rw [← Cardinal.mk_le_aleph0_iff]
  refine (Algebra.IsAlgebraic.cardinalMk_le_max ℚ AlgebraicClosureCarrier).trans ?_
  simp

theorem countableIntermediateField_2 [Algebra AlgebraicClosureCarrier ℂ] {J : Type} [Finite J] (t : J → ℂ) :
    Countable (IntermediateField.adjoin AlgebraicClosureCarrier (Set.range t)) := by
  have := countableInProof_18
  rw [← Cardinal.mk_le_aleph0_iff]
  refine (IntermediateField.cardinalMk_adjoin_le AlgebraicClosureCarrier (Set.range t)).trans (max_le (max_le ?_ ?_) le_rfl)
  · exact Cardinal.mk_le_aleph0
  · exact (Set.finite_range t).countable.le_aleph0

theorem algebraMapIdentity_617 [Algebra AlgebraicClosureCarrier ℂ] (hA : SubfieldCountableCondition_4) {J : Type} [Finite J] {t u : J → ℂ} (ht : AlgebraicIndependent AlgebraicClosureCarrier t)
    (hu : AlgebraicIndependent AlgebraicClosureCarrier u) :
    ∃ σ : ℂ ≃+* ℂ, (∀ c, σ (algebraMap AlgebraicClosureCarrier ℂ c) = algebraMap AlgebraicClosureCarrier ℂ c) ∧ ∀ i, σ (t i) = u i := by
  set E := IntermediateField.adjoin AlgebraicClosureCarrier (Set.range t)
  let φ := ht.aevalEquivField.symm.trans hu.aevalEquivField
  let j : E.toSubfield →+* ℂ := (IntermediateField.val _).toRingHom.comp φ.toRingHom
  have hE : Countable E.toSubfield := countableIntermediateField_2 t
  obtain ⟨σ, hσ⟩ := (hA E.toSubfield hE).1 j
  refine ⟨σ, fun c => ?_, fun i => ?_⟩
  · have := hσ ⟨_, E.algebraMap_mem c⟩
    rw [this]
    exact congrArg Subtype.val (φ.commutes c)
  · have hX : (⟨t i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : E) =
        ht.aevalEquivField (algebraMap _ _ (MvPolynomial.X i)) :=
      Subtype.ext (by rw [ht.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X])
    have := hσ ⟨t i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
    rw [this]
    change (φ ⟨t i, _⟩ : ℂ) = u i
    rw [hX]
    simp [φ, hu.aevalEquivField_algebraMap_apply_coe]

end AevalEquivFieldAlgebraMapApplyCoeTheory

open AevalEquivFieldAlgebraMapApplyCoeTheory

theorem fixedPointsMap : DualDualConditionExpansionData → SubfieldCountableCondition_4 → SubfieldCountableCondition_6 := by
  intro k hA _ K _ A L _ W ι _ _ G δ n 𝒞
  obtain ⟨hex, hptImpl, -, hmapImpl⟩ := k.freeRingFilterCondition K ℂ A (algebraMapIdentity K)
  have fixed : ∀ (σ : ℂ ≃+* ℂ) (P : A.points (algebraMapIdentity K)) (χ : A.functionField →+* ℂ), PointsCondition σ P P → AdditiveToMulCondition P χ → (σ : ℂ →+* ℂ).comp χ = χ := by
    rintro σ P χ ⟨h, hP⟩ hχ
    have := (hmapImpl ℂ (σ : ℂ →+* ℂ) (algebraMapIdentity K) h).2 P χ hχ
    rw [hP] at this
    exact (hptImpl P χ hχ).2 _ this
  refine ⟨fun B hB hL => ⟨?_, ?_, ?_⟩, fun u hu => ?_⟩
  · intro b χ hχ hb y
    refine (hA B hB).2 _ fun σ hσ => ?_
    have hs := 𝒞.pointsConditionDown σ (fun c => hσ _ (hL c)) b b (addSubgroupCarrier hσ (𝒞.valueNeZero_53 b) hb)
    exact congrArg (fun ψ : A.functionField →+* ℂ => ψ y) (fixed σ _ χ hs hχ)
  · intro a χ hχ hB'
    refine aevalEquivFieldInProof hA hB (𝒞.valueNeZero_53 _) fun σ hσ => 𝒞.pointsCondition_5 σ (fun c => hσ _ (hL c)) a a ?_
    have hRingHomIdentity_20 : (σ : ℂ →+* ℂ).comp χ = χ := RingHom.ext fun y => hσ _ (hB' y)
    have hK : (σ : ℂ →+* ℂ).comp (algebraMapIdentity K) = algebraMapIdentity K := by
      rw [← (hptImpl a χ hχ).1, ← RingHom.comp_assoc, hRingHomIdentity_20]
    refine ⟨hK, (hex χ (hptImpl a χ hχ).1).unique ?_ hχ⟩
    simpa [hRingHomIdentity_20] using (hmapImpl ℂ (σ : ℂ →+* ℂ) (algebraMapIdentity K) hK).2 a χ hχ
  · intro b c hb hc
    refine aevalEquivFieldInProof hA hB (𝒞.valueNeZero_53 _) fun σ hσ => ?_
    have hF : ArithmeticAbelianHeightsCondition_2 σ L := fun c => hσ _ (hL c)
    exact 𝒞.hMap_96 σ hF b b c c (addSubgroupCarrier hσ (𝒞.valueNeZero_53 b) hb) (addSubgroupCarrier hσ (𝒞.valueNeZero_53 c) hc)
  · obtain ⟨b₀, χ₀, hNeInProof, hind, hχ₀⟩ := 𝒞.specIdentity
    obtain ⟨σ, algebraMapInProof_167, hσ⟩ := algebraMapIdentity_617 hA hind hu
    have hF : ArithmeticAbelianHeightsCondition_2 σ L := fun c => algebraMapInProof_167 _
    obtain ⟨b, κ, hκ⟩ := 𝒞.hMap_36 σ hF b₀
    have hκ' : ∀ i, σ (𝒞.p b₀ i) = κ * 𝒞.p b i := fun i => by simpa using congrFun hκ i
    have hHahnSeriesDistinct : σ (𝒞.p b₀ (𝒞.f none)) ≠ 0 := by simpa using hNeInProof
    have hValueNonneg_22 : κ ≠ 0 := fun h => hHahnSeriesDistinct (by rw [hκ', h, zero_mul])
    have complexInProof_10 : 𝒞.p b (𝒞.f none) ≠ 0 := fun h => hHahnSeriesDistinct (by rw [hκ', h, mul_zero])
    obtain ⟨h, hP⟩ := 𝒞.pointsConditionDown σ hF b₀ b ⟨κ, hκ⟩
    refine ⟨b, (σ : ℂ →+* ℂ).comp χ₀, complexInProof_10, funext fun i => ?_, ?_⟩
    · rw [← hσ i]
      simp only [vEqAlgebraicIndependent, matrixIdentity_3, map_div₀, hκ', mul_div_mul_left _ _ hValueNonneg_22]
    · rw [← hP]
      exact (hmapImpl ℂ (σ : ℂ →+* ℂ) (algebraMapIdentity K) h).2 _ χ₀ hχ₀

end Arithmetic.AbelianHeights.RelativeForm

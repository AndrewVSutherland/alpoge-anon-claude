import P.CurvesOverFunctionFields.AdelicNormedSpaces.CommonInterLevelVData
import P.CurvesOverFunctionFields.AdelicNormedSpaces.ValuationIdentityIdentity

noncomputable section

namespace Arithmetic.FunctionFieldCurves

open IntermediateField Module

namespace NegNegOfPosNonnegOfMulNonnegLeftTheory

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem readCondition_12 {N : GenElimCondition L t} {b b' : FieldPointAbsoluteValueStrictData L t} (h : FieldPointAbsoluteValueStrictData.ReadCondition N b b') : FieldPointAbsoluteValueStrictData.ReadCondition N b' b :=
  fun a ha => (h a ha).symm

theorem readConditionB {N : GenElimCondition L t} {b b' b'' : FieldPointAbsoluteValueStrictData L t} (h : FieldPointAbsoluteValueStrictData.ReadCondition N b b')
    (h' : FieldPointAbsoluteValueStrictData.ReadCondition N b' b'') : FieldPointAbsoluteValueStrictData.ReadCondition N b b'' :=
  fun a ha => (h a ha).trans (h' a ha)

theorem readConditionGtProd {N N' : GenElimCondition L t} (hle : N.1 ≤ N'.1) {b b' : FieldPointAbsoluteValueStrictData L t}
    (h : FieldPointAbsoluteValueStrictData.ReadCondition N' b b') : FieldPointAbsoluteValueStrictData.ReadCondition N b b' :=
  fun a ha => h a (hle ha)

theorem andCongrRightEq {N : GenElimCondition L t} {b b' : FieldPointAbsoluteValueStrictData L t} (h : FieldPointAbsoluteValueStrictData.ReadCondition N b b') :
    b.mvPolynomialIdentity N = b'.mvPolynomialIdentity N := by
  unfold FieldPointAbsoluteValueStrictData.mvPolynomialIdentity
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, hl⟩
    exact ⟨hs, w, hw, by rw [← h w hw]; exact hl⟩
  · rintro ⟨hs, w, hw, hl⟩
    exact ⟨hs, w, hw, by rw [h w hw]; exact hl⟩

def ComputableMatrixCondition (N : GenElimCondition L t) (φ : FieldPointAbsoluteValueStrictData L t → ℝ) : Prop :=
  ∀ b b', FieldPointAbsoluteValueStrictData.ReadCondition N b b' → φ b = φ b'

def ReadConditionCondition_9 (N : GenElimCondition L t) (φ : FieldPointAbsoluteValueStrictData L t → ℝ) : Prop :=
  ∃ s : Finset (FieldPointAbsoluteValueStrictData L t), ∀ b, φ b = 0 ∨ ∃ b' ∈ s, FieldPointAbsoluteValueStrictData.ReadCondition N b b'

def cexpInProof_3 (N : GenElimCondition L t) (σ : PlaceImpl L N.1 → FieldPointAbsoluteValueStrictData L t) (φ : FieldPointAbsoluteValueStrictData L t → ℝ) : ℝ :=
  ∑ᶠ P, φ (σ P) / ((σ P).mvPolynomialIdentity N * finrank L⟮t⟯ N.1)

theorem ComputableMatrixCondition.mono {N N' : GenElimCondition L t} (hle : N.1 ≤ N'.1) {φ : FieldPointAbsoluteValueStrictData L t → ℝ}
    (h : ComputableMatrixCondition N φ) : ComputableMatrixCondition N' φ :=
  fun b b' hs => h b b' (readConditionGtProd hle hs)

theorem ReadConditionCondition_9.add {N : GenElimCondition L t} {φ ψ : FieldPointAbsoluteValueStrictData L t → ℝ} (hφ : ReadConditionCondition_9 N φ)
    (hψ : ReadConditionCondition_9 N ψ) : ReadConditionCondition_9 N (φ + ψ) := by
  classical
  obtain ⟨s₁, h₁⟩ := hφ
  obtain ⟨s₂, h₂⟩ := hψ
  refine ⟨s₁ ∪ s₂, fun b => ?_⟩
  rcases h₁ b with h₁ | ⟨b', hb', hs⟩
  · rcases h₂ b with h₂ | ⟨b', hb', hs⟩
    · left; simp [h₁, h₂]
    · exact Or.inr ⟨b', Finset.mem_union_right _ hb', hs⟩
  · exact Or.inr ⟨b', Finset.mem_union_left _ hb', hs⟩

theorem ReadConditionCondition_9.smul {N : GenElimCondition L t} {φ : FieldPointAbsoluteValueStrictData L t → ℝ} (c : ℝ) (hφ : ReadConditionCondition_9 N φ) :
    ReadConditionCondition_9 N (c • φ) := by
  obtain ⟨s, h⟩ := hφ
  refine ⟨s, fun b => ?_⟩
  rcases h b with h | h
  · left; simp [h]
  · exact Or.inr h

section bInProof_8

variable {N : GenElimCondition L t} {π : FieldPointAbsoluteValueStrictData L t → PlaceImpl L N.1} {σ : PlaceImpl L N.1 → FieldPointAbsoluteValueStrictData L t}

theorem valuationDistinct_4 (hπ : SurjectiveReadConditionCondition N π) (hσ : ∀ P, π (σ P) = P) {φ : FieldPointAbsoluteValueStrictData L t → ℝ}
    (hφ : ReadConditionCondition_9 N φ) : ∃ T : Finset (PlaceImpl L N.1), ∀ P ∉ T, φ (σ P) = 0 := by
  classical
  obtain ⟨s, hs⟩ := hφ
  refine ⟨s.image π, fun P hP => ?_⟩
  rcases hs (σ P) with h | ⟨b', hb', hValuationIff⟩
  · exact h
  · exfalso
    apply hP
    rw [Finset.mem_image]
    exact ⟨b', hb', by rw [(hπ.2.1 b' (σ P)).mpr (readCondition_12 hValuationIff), hσ]⟩

theorem cexpEqFinrank {φ : FieldPointAbsoluteValueStrictData L t → ℝ} (T : Finset (PlaceImpl L N.1))
    (hT : ∀ P ∉ T, φ (σ P) = 0) :
    cexpInProof_3 N σ φ = ∑ P ∈ T, φ (σ P) / ((σ P).mvPolynomialIdentity N * finrank L⟮t⟯ N.1) := by
  unfold cexpInProof_3
  apply finsum_eq_sum_of_support_subset
  intro P hP
  by_contra h
  exact hP (by simp only [hT P h, zero_div])

theorem cexpIdentity_17 (hπ : SurjectiveReadConditionCondition N π) (hσ : ∀ P, π (σ P) = P) {φ ψ : FieldPointAbsoluteValueStrictData L t → ℝ}
    (hφ : ReadConditionCondition_9 N φ) (hψ : ReadConditionCondition_9 N ψ) :
    cexpInProof_3 N σ (φ + ψ) = cexpInProof_3 N σ φ + cexpInProof_3 N σ ψ := by
  classical
  obtain ⟨T₁, h₁⟩ := valuationDistinct_4 hπ hσ hφ
  obtain ⟨T₂, h₂⟩ := valuationDistinct_4 hπ hσ hψ
  have h₁' : ∀ P ∉ T₁ ∪ T₂, φ (σ P) = 0 := fun P hP =>
    h₁ P fun h => hP (Finset.mem_union_left _ h)
  have h₂' : ∀ P ∉ T₁ ∪ T₂, ψ (σ P) = 0 := fun P hP =>
    h₂ P fun h => hP (Finset.mem_union_right _ h)
  rw [cexpEqFinrank _ h₁', cexpEqFinrank _ h₂',
    cexpEqFinrank (φ := φ + ψ) _ fun P hP => by simp [h₁' P hP, h₂' P hP],
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Pi.add_apply, add_div]

theorem cexpIdentity_48 (hπ : SurjectiveReadConditionCondition N π) (hσ : ∀ P, π (σ P) = P) {φ : FieldPointAbsoluteValueStrictData L t → ℝ} (c : ℝ)
    (hφ : ReadConditionCondition_9 N φ) : cexpInProof_3 N σ (c • φ) = c * cexpInProof_3 N σ φ := by
  obtain ⟨T, hT⟩ := valuationDistinct_4 hπ hσ hφ
  rw [cexpEqFinrank _ hT, cexpEqFinrank (φ := c • φ) T fun P hP => by simp [hT P hP],
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_div_assoc]

theorem powIff_6 (hM : PlaceCondition_3) (hc : IrreducibleSubmoduleCondition L N.1) (hπ : SurjectiveReadConditionCondition N π) (b : FieldPointAbsoluteValueStrictData L t)
    (hu : 0 < b.mvPolynomialIdentity N) (a : N.1) : a ∈ (π b).R ↔ b.1 a ≤ 1 := by
  have := hc
  rw [hM L N.1 (π b) a]
  by_cases ha : a = 0
  · subst ha
    simp [PlaceImpl.oneLeFinrank]
  rw [PlaceImpl.valuationIdentityIff _ ha]
  have h := hπ.2.2 b a
  have ha' : (a : Ω) ≠ 0 := fun h0 => ha (Subtype.ext h0)
  have hb0Impl : (0 : ℝ) < b.1 a := by
    have : b.1 (a : Ω) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha'
    exact_mod_cast pos_iff_ne_zero.mpr this
  constructor
  · intro h0
    by_contra h1
    rw [not_le] at h1
    have hl : logLeNatAbs (b.1 a) < 0 := by
      unfold logLeNatAbs
      exact neg_neg_of_pos (Real.log_pos (by exact_mod_cast h1))
    rw [h] at hl
    have : (0 : ℝ) ≤ ((π b).valuationIdentity a : ℝ) := by exact_mod_cast h0
    nlinarith
  · intro h1
    have hl : 0 ≤ logLeNatAbs (b.1 a) := by
      unfold logLeNatAbs
      exact neg_nonneg.mpr (Real.log_nonpos hb0Impl.le (by exact_mod_cast h1))
    rw [h] at hl
    exact_mod_cast nonneg_of_mul_nonneg_left hl hu

end bInProof_8

theorem pEqQ_2 {k F : Type} [Field k] [Field F] [Algebra k F] {P Q : PlaceImpl k F}
    (h : P.R = Q.R) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

section mvPolynomialInProof_6

variable {N N' : GenElimCondition L t} [Algebra N.1 N'.1] [IsScalarTower L N.1 N'.1]
  [FiniteDimensional N.1 N'.1] {π : FieldPointAbsoluteValueStrictData L t → PlaceImpl L N.1} {π' : FieldPointAbsoluteValueStrictData L t → PlaceImpl L N'.1}

theorem placeValuationSubringEq (hM : PlaceCondition_3) (hc : IrreducibleSubmoduleCondition L N.1) (hc' : IrreducibleSubmoduleCondition L N'.1)
    (hcoe : ∀ a : N.1, ((algebraMap N.1 N'.1 a : N'.1) : Ω) = a) (hπ : SurjectiveReadConditionCondition N π)
    (hπ' : SurjectiveReadConditionCondition N' π') (b : FieldPointAbsoluteValueStrictData L t) (hu : 0 < b.mvPolynomialIdentity N) (hu' : 0 < b.mvPolynomialIdentity N') :
    (π' b).finitePlaceEqFinrank N.1 = π b := by
  apply pEqQ_2
  ext a
  simp only [PlaceImpl.finitePlaceEqFinrank, ValuationSubring.mem_comap]
  rw [powIff_6 hM hc' hπ' b hu', powIff_6 hM hc hπ b hu, hcoe]

theorem logIdentity_24 (hC : CardInjectiveSupportMonomialPrimes) (hc : IrreducibleSubmoduleCondition L N.1) (hc' : IrreducibleSubmoduleCondition L N'.1)
    (hcoe : ∀ a : N.1, ((algebraMap N.1 N'.1 a : N'.1) : Ω) = a) (hπ : SurjectiveReadConditionCondition N π)
    (hπ' : SurjectiveReadConditionCondition N' π') (b : FieldPointAbsoluteValueStrictData L t) (hu : 0 < b.mvPolynomialIdentity N) (hu' : 0 < b.mvPolynomialIdentity N') :
    (((π' b).hasDerivAtEqEta N.1 : ℕ) : ℝ) = b.mvPolynomialIdentity N / b.mvPolynomialIdentity N' := by
  have := hc
  have hbel := placeValuationSubringEq hC.placeCondition_2 hc hc' hcoe hπ hπ' b hu hu'
  have h1 := hπ'.2.2 b (algebraMap N.1 N'.1 (π b).aevalIff_4)
  have h2 := hπ.2.2 b (π b).aevalIff_4
  rw [hcoe] at h1
  rw [h1, PlaceImpl.evalIdentity_6 _ hC.ratFunc_3] at h2
  unfold PlaceImpl.hasDerivAtEqEta
  rw [hbel]
  set z := (π' b).valuationIdentity (algebraMap N.1 N'.1 (π b).aevalIff_4)
  have hz : (z : ℝ) = b.mvPolynomialIdentity N / b.mvPolynomialIdentity N' := by
    rw [eq_div_iff hu'.ne', h2]
    simp
  have hz0Impl : (0 : ℤ) ≤ z := by
    have : (0 : ℝ) ≤ z := by rw [hz]; positivity
    exact_mod_cast this
  rw [← hz, ← Int.cast_natCast, Int.toNat_of_nonneg hz0Impl]

end mvPolynomialInProof_6

theorem cexpIdentity_31 (hC : CardInjectiveSupportMonomialPrimes) (hu : ∀ (M : GenElimCondition L t) (b : FieldPointAbsoluteValueStrictData L t), 0 < b.mvPolynomialIdentity M)
    {N N' : GenElimCondition L t} [Algebra N.1 N'.1] [IsScalarTower L N.1 N'.1] [FiniteDimensional N.1 N'.1]
    (hc : IrreducibleSubmoduleCondition L N.1) (hc' : IrreducibleSubmoduleCondition L N'.1)
    (hcoe : ∀ a : N.1, ((algebraMap N.1 N'.1 a : N'.1) : Ω) = a)
    (hdegImpl : (finrank L⟮t⟯ N'.1 : ℝ) = finrank L⟮t⟯ N.1 * finrank N.1 N'.1)
    {π : FieldPointAbsoluteValueStrictData L t → PlaceImpl L N.1} {π' : FieldPointAbsoluteValueStrictData L t → PlaceImpl L N'.1} (hπ : SurjectiveReadConditionCondition N π)
    (hπ' : SurjectiveReadConditionCondition N' π') {σ : PlaceImpl L N.1 → FieldPointAbsoluteValueStrictData L t} {σ' : PlaceImpl L N'.1 → FieldPointAbsoluteValueStrictData L t}
    (hσ : ∀ P, π (σ P) = P) (hσ' : ∀ Q, π' (σ' Q) = Q) {φ : FieldPointAbsoluteValueStrictData L t → ℝ} (hfac : ComputableMatrixCondition N φ)
    (hfin : ReadConditionCondition_9 N φ) : cexpInProof_3 N' σ' φ = cexpInProof_3 N σ φ := by
  classical
  have := hc
  have := hc'
  have := N.2
  obtain ⟨T, hT⟩ := valuationDistinct_4 hπ hσ hfin
  choose S hS hsum using fun P : PlaceImpl L N.1 => hC.ratFunc_26 L N.1 N'.1 P
  have hbel : ∀ b, (π' b).finitePlaceEqFinrank N.1 = π b := fun b =>
    placeValuationSubringEq hC.placeCondition_2 hc hc' hcoe hπ hπ' b (hu N b) (hu N' b)
  have hValuationIff : ∀ Q, FieldPointAbsoluteValueStrictData.ReadCondition N (σ' Q) (σ (Q.finitePlaceEqFinrank N.1)) := fun Q => by
    apply (hπ.2.1 _ _).mp
    rw [← hbel, hσ', hσ]
  have htermImpl : ∀ Q, φ (σ' Q) / ((σ' Q).mvPolynomialIdentity N' * finrank L⟮t⟯ N'.1) =
      φ (σ (Q.finitePlaceEqFinrank N.1)) / ((σ (Q.finitePlaceEqFinrank N.1)).mvPolynomialIdentity N * finrank L⟮t⟯ N'.1) * Q.hasDerivAtEqEta N.1 := by
    intro Q
    have hr := logIdentity_24 hC hc hc' hcoe hπ hπ' (σ' Q) (hu N _) (hu N' _)
    rw [hσ'] at hr
    rw [hr, hfac _ _ (hValuationIff Q), andCongrRightEq (hValuationIff Q)]
    have h1 := (hu N (σ (Q.finitePlaceEqFinrank N.1))).ne'
    have h2 := (hu N' (σ' Q)).ne'
    have h3 : (finrank L⟮t⟯ N'.1 : ℝ) ≠ 0 := by
      rw [hdegImpl]
      have : 0 < finrank L⟮t⟯ N.1 := finrank_pos
      have : 0 < finrank N.1 N'.1 := finrank_pos
      positivity
    field_simp
  have hdisj : (T : Set (PlaceImpl L N.1)).PairwiseDisjoint S := by
    intro P _ P' _ hNeInProof
    rw [Function.onFun, Finset.disjoint_left]
    intro Q hQ hQ'
    exact hNeInProof (((hS P Q).mpr hQ).symm.trans ((hS P' Q).mpr hQ'))
  have hsupp : ∀ Q ∉ T.biUnion S, φ (σ' Q) = 0 := by
    intro Q hQ
    rw [hfac _ _ (hValuationIff Q)]
    apply hT
    intro hP
    exact hQ (Finset.mem_biUnion.mpr ⟨_, hP, (hS _ Q).mp rfl⟩)
  rw [cexpEqFinrank _ hsupp, cexpEqFinrank _ hT, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun P _ => ?_
  have hQ : ∀ Q ∈ S P, Q.finitePlaceEqFinrank N.1 = P := fun Q hQ => (hS P Q).mpr hQ
  rw [Finset.sum_congr rfl fun Q hQ' => by rw [htermImpl Q, hQ Q hQ'], ← Finset.mul_sum]
  have hs : (∑ Q ∈ S P, (Q.hasDerivAtEqEta N.1 : ℝ)) = finrank N.1 N'.1 := by exact_mod_cast hsum P
  rw [hs, hdegImpl]
  have h1 := (hu N (σ P)).ne'
  have : 0 < finrank L⟮t⟯ N.1 := finrank_pos
  have : 0 < finrank N.1 N'.1 := finrank_pos
  field_simp

theorem cexpIdentity_49 (hC : CardInjectiveSupportMonomialPrimes) (hu : ∀ (M : GenElimCondition L t) (b : FieldPointAbsoluteValueStrictData L t), 0 < b.mvPolynomialIdentity M)
    {N N' : GenElimCondition L t} (hle : N.1 ≤ N'.1) (hc : IrreducibleSubmoduleCondition L N.1) (hc' : IrreducibleSubmoduleCondition L N'.1)
    {π : FieldPointAbsoluteValueStrictData L t → PlaceImpl L N.1} {π' : FieldPointAbsoluteValueStrictData L t → PlaceImpl L N'.1} (hπ : SurjectiveReadConditionCondition N π)
    (hπ' : SurjectiveReadConditionCondition N' π') {σ : PlaceImpl L N.1 → FieldPointAbsoluteValueStrictData L t} {σ' : PlaceImpl L N'.1 → FieldPointAbsoluteValueStrictData L t}
    (hσ : ∀ P, π (σ P) = P) (hσ' : ∀ Q, π' (σ' Q) = Q) {φ : FieldPointAbsoluteValueStrictData L t → ℝ} (hfac : ComputableMatrixCondition N φ)
    (hfin : ReadConditionCondition_9 N φ) : cexpInProof_3 N' σ' φ = cexpInProof_3 N σ φ := by
  have := N.2
  have := N'.2
  let _ : Algebra N.1 N'.1 := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower L⟮t⟯ N.1 N'.1 :=
    IsScalarTower.of_algebraMap_eq fun x => ((IntermediateField.inclusion hle).commutes x).symm
  have : IsScalarTower L N.1 N'.1 := IsScalarTower.of_algebraMap_eq fun x => rfl
  have : FiniteDimensional N.1 N'.1 := FiniteDimensional.right L⟮t⟯ N.1 N'.1
  have hcoe : ∀ a : N.1, ((algebraMap N.1 N'.1 a : N'.1) : Ω) = a := fun a => rfl
  have : Module.Free L⟮t⟯ N.1 := Module.Free.of_divisionRing _ _
  have : Module.Free N.1 N'.1 := Module.Free.of_divisionRing _ _
  have hdegImpl : (finrank L⟮t⟯ N'.1 : ℝ) = finrank L⟮t⟯ N.1 * finrank N.1 N'.1 := by
    rw [← finrank_mul_finrank L⟮t⟯ N.1 N'.1, Nat.cast_mul]
  exact cexpIdentity_31 hC hu hc hc' hcoe hdegImpl hπ hπ' hσ hσ' hfac hfin

end NegNegOfPosNonnegOfMulNonnegLeftTheory

open NegNegOfPosNonnegOfMulNonnegLeftTheory in
theorem placeSurjInv : PlaceConditionCondition_4 := by
  intro hC _ hR hU hF hO L Ω _ _ _ t hb
  classical
  have hu : ∀ (N : GenElimCondition L t) (b : FieldPointAbsoluteValueStrictData L t), 0 < b.mvPolynomialIdentity N := fun N b => (hU L Ω t hb N b).1
  choose hInjBound π hπ using hR L Ω t hb
  let σ : ∀ N : GenElimCondition L t, PlaceImpl L N.1 → FieldPointAbsoluteValueStrictData L t := fun N => Function.surjInv (hπ N).1
  have hσ : ∀ N P, π N (σ N P) = P := fun N => Function.surjInv_eq (hπ N).1
  have hAevalGtElim_2 : ∀ φ, SubmoduleColIdentityCondition φ → ∀ N, ReadConditionCondition_9 N φ := fun φ hφ N =>
    hF L Ω t hb N (fun b => φ b = 0) hφ.2
  have hcmp : ∀ (N₁ N₂ : GenElimCondition L t) (φ : FieldPointAbsoluteValueStrictData L t → ℝ), ComputableMatrixCondition N₁ φ → ComputableMatrixCondition N₂ φ →
      ReadConditionCondition_9 N₁ φ → ReadConditionCondition_9 N₂ φ → cexpInProof_3 N₁ (σ N₁) φ = cexpInProof_3 N₂ (σ N₂) φ := by
    intro N₁ N₂ φ h₁ h₂ f₁ f₂
    have := N₁.2
    have := N₂.2
    let N₃ : GenElimCondition L t := ⟨N₁.1 ⊔ N₂.1, inferInstance⟩
    rw [← cexpIdentity_49 hC hu (N := N₁) (N' := N₃) le_sup_left (hInjBound N₁) (hInjBound N₃) (hπ N₁) (hπ N₃)
        (hσ N₁) (hσ N₃) h₁ f₁,
      cexpIdentity_49 hC hu (N := N₂) (N' := N₃) le_sup_right (hInjBound N₂) (hInjBound N₃) (hπ N₂) (hπ N₃)
        (hσ N₂) (hσ N₃) h₂ f₂]
  let I : (FieldPointAbsoluteValueStrictData L t → ℝ) → ℝ := fun φ =>
    if h : ∃ N, ComputableMatrixCondition N φ then cexpInProof_3 h.choose (σ h.choose) φ else 0
  have hI : ∀ N φ, ComputableMatrixCondition N φ → (∀ N', ReadConditionCondition_9 N' φ) → I φ = cexpInProof_3 N (σ N) φ := by
    intro N φ hN hfin
    have h : ∃ N, ComputableMatrixCondition N φ := ⟨N, hN⟩
    simp only [I, dite_eq_left h]
    exact hcmp _ _ _ h.choose_spec hN (hfin _) (hfin _)
  have spanUniv_33 : SmulPlaceReadConditionSInfData I := by
    refine ⟨fun φ ψ hφ hψ => ?_, fun c φ hφ => ?_, fun φ hφ h0 => ?_, fun N b => ?_⟩
    · obtain ⟨N₁, h₁⟩ := hφ.1
      obtain ⟨N₂, h₂⟩ := hψ.1
      have := N₁.2
      have := N₂.2
      let N₃ : GenElimCondition L t := ⟨N₁.1 ⊔ N₂.1, inferInstance⟩
      have h₁' : ComputableMatrixCondition N₃ φ := ComputableMatrixCondition.mono (N := N₁) le_sup_left h₁
      have h₂' : ComputableMatrixCondition N₃ ψ := ComputableMatrixCondition.mono (N := N₂) le_sup_right h₂
      rw [hI N₃ (φ + ψ) (fun b b' hs => by simp only [Pi.add_apply, h₁' b b' hs, h₂' b b' hs])
          fun M => (hAevalGtElim_2 φ hφ M).add (hAevalGtElim_2 ψ hψ M),
        hI N₃ φ h₁' (hAevalGtElim_2 φ hφ), hI N₃ ψ h₂' (hAevalGtElim_2 ψ hψ),
        cexpIdentity_17 (hπ N₃) (hσ N₃) (hAevalGtElim_2 φ hφ N₃) (hAevalGtElim_2 ψ hψ N₃)]
    · obtain ⟨N, hN⟩ := hφ.1
      rw [hI N (c • φ) (fun b b' hs => by simp only [Pi.smul_apply, hN b b' hs])
          fun M => (hAevalGtElim_2 φ hφ M).smul c,
        hI N φ hN (hAevalGtElim_2 φ hφ), cexpIdentity_48 (hπ N) (hσ N) c (hAevalGtElim_2 φ hφ N)]
    · obtain ⟨N, hN⟩ := hφ.1
      rw [hI N φ hN (hAevalGtElim_2 φ hφ)]
      exact finsum_nonneg fun P => div_nonneg (h0 _) (mul_nonneg (hu N _).le (Nat.cast_nonneg _))
    · let χ : FieldPointAbsoluteValueStrictData L t → ℝ := fun b' => if FieldPointAbsoluteValueStrictData.ReadCondition N b b' then b.mvPolynomialIdentity N else 0
      show I χ = _
      have hfac : ComputableMatrixCondition N χ := by
        intro b' b'' hs
        by_cases h : FieldPointAbsoluteValueStrictData.ReadCondition N b b'
        · simp only [χ, ite_eq_left h, ite_eq_left (readConditionB h hs)]
        · have h' : ¬FieldPointAbsoluteValueStrictData.ReadCondition N b b'' := fun h' => h (readConditionB h' (readCondition_12 hs))
          simp only [χ, ite_eq_right h, ite_eq_right h']
      have hDslopeIdentity : SubmoduleColIdentityCondition χ := by
        refine ⟨⟨N, hfac⟩, ?_⟩
        obtain ⟨a, ha, h⟩ := hO L Ω t hb N b
        exact ⟨a, ha, fun b' hb' => ite_eq_right (h b' hb')⟩
      have hT : ∀ P ∉ ({π N b} : Finset (PlaceImpl L N.1)), χ (σ N P) = 0 := by
        intro P hP
        have hs : ¬FieldPointAbsoluteValueStrictData.ReadCondition N b (σ N P) := fun hs =>
          hP (Finset.mem_singleton.mpr ((hσ N P).symm.trans (((hπ N).2.1 _ _).mpr hs).symm))
        simp only [χ, ite_eq_right hs]
      have hs : FieldPointAbsoluteValueStrictData.ReadCondition N b (σ N (π N b)) := ((hπ N).2.1 _ _).mp (hσ N _).symm
      rw [hI N χ hfac (hAevalGtElim_2 χ hDslopeIdentity), cexpEqFinrank _ hT, Finset.sum_singleton]
      simp only [χ, ite_eq_left hs]
      rw [← andCongrRightEq hs]
      have := N.2
      have h1 := (hu N b).ne'
      have h2 : (finrank L⟮t⟯ N.1 : ℝ) ≠ 0 := by
        have : 0 < finrank L⟮t⟯ N.1 := finrank_pos
        positivity
      field_simp
  unfold eNNRealLeBall
  exact Classical.epsilon_spec ⟨I, spanUniv_33⟩

end Arithmetic.FunctionFieldCurves

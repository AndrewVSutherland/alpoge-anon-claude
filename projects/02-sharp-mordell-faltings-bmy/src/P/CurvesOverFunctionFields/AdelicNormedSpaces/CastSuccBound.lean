import P.CurvesOverFunctionFields.AdelicNormedSpaces.CastSuccIdentity

noncomputable section

namespace Arithmetic.FunctionFieldCurves.SumUnivCastSuccCastSuccInjectiveTheory

open IntermediateField Module
open scoped NNReal

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V] [Module Ω V]

theorem castSuccGt {N : GenElimCondition L t} {ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0} {n : ℕ} {e : Fin (n + 1) → V}
    (h : AlgOfSizeQuotOfSizeCondition N ν e) : AlgOfSizeQuotOfSizeCondition N ν (fun i => e i.castSucc) := by
  intro γ b b' hm a
  have h1 := h γ b b' hm (Fin.snoc a 0)
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, map_zero, zero_smul,
    add_zero] at h1
  exact h1

theorem unfoldEqInProof_14 {N : GenElimCondition L t} {b b' : FieldPointAbsoluteValueStrictData L t} (h : FieldPointAbsoluteValueStrictData.ReadCondition N b b') :
    b.mvPolynomialIdentity N = b'.mvPolynomialIdentity N := by
  unfold FieldPointAbsoluteValueStrictData.mvPolynomialIdentity
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, hl⟩
    exact ⟨hs, w, hw, by rw [← h w hw]; exact hl⟩
  · rintro ⟨hs, w, hw, hl⟩
    exact ⟨hs, w, hw, by rw [h w hw]; exact hl⟩

theorem castSuccBound (valuationCondition_92 : ValuationCondition_14) (hC : CardInjectiveSupportMonomialPrimes) (hS : VSubmoduleCondition) (hB : VSpanCondition) (hb : ElimInrCondition L t)
    (hM : BothOffVData L t) (N : GenElimCondition L t) (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) {n : ℕ} (e : Fin (n + 1) → V)
    (he : LinearIndependent Ω e) (hr : AlgOfSizeQuotOfSizeCondition N ν e) (ha : SubmoduleSpanCondition_2 ν (.span Ω (Set.range e)))
    (h1 : ∀ b j, ν b (e j) ≤ 1) :
    ∃ D : EqnLocallyOpensToBaseData L N.1, 0 ≤ D.asIdealEqP ∧
      (D.asIdealEqP : ℝ) ≤ finrank L⟮t⟯ N.1 * (integralIdentity_2 ν (.span Ω (Set.range e)) -
        integralIdentity_2 ν (.span Ω (Set.range fun i : Fin n => e i.castSucc))) ∧
      ∀ x : N.1, (∃ y : Fin n → Ω, ∀ b, ν b (∑ i, y i • e i.castSucc + (x : Ω) • e (Fin.last n)) ≤ 1) →
        x ∈ pImpl L D := by
  classical
  set e' : Fin n → V := fun i => e i.castSucc with castSuccInProof_5
  obtain ⟨hInjBound, π, hsurj, hValuationIff, hordImpl, hsum, -⟩ := hM.maximalIdealEqLog N
  have := hInjBound
  have hloc : ∀ b : FieldPointAbsoluteValueStrictData L t, ∃ β : ℝ≥0, 0 < β ∧ 0 < integralIdentity Ω (ν b) e' ∧
      integralIdentity Ω (ν b) e = integralIdentity Ω (ν b) e' * β ∧
      (∀ (a : Fin n → Ω) (y : Ω), β * b.1 y ≤ ν b (∑ i, a i • e' i + y • e (Fin.last n))) ∧
      ∃ a : Fin n → Ω, ν b (∑ i, a i • e' i + e (Fin.last n)) = β := fun b =>
    castSuccIdentity_3 (valuationCondition_92 Ω V V b.1).sub (valuationCondition_92 Ω V V b.1).integralIdentityEqProd e he (ha.1 b)
  choose β hExpPosIdentity hValuationEqZeroLtIff_3 hvol hlowImpl regularOnAlgebraMap_2 using hloc
  have hValuationIdentity_6 : ∀ b b', FieldPointAbsoluteValueStrictData.ReadCondition N b b' → β b ≤ β b' := by
    intro b b' hs
    obtain ⟨γ, hγ⟩ := hM.conj N b b' hs
    obtain ⟨a, ha'⟩ := regularOnAlgebraMap_2 b'
    have h2 := hr γ b b' hγ (Fin.snoc a 1)
    have h4 : ∑ i, γ ((Fin.snoc a 1 : Fin (n + 1) → Ω) i) • e i =
        ∑ i, γ (a i) • e' i + (1 : Ω) • e (Fin.last n) := by
      rw [Fin.sum_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last, castSuccInProof_5]
    rw [castSuccIdentity_4, h4, one_smul] at h2
    have h5 := hlowImpl b (fun i => γ (a i)) 1
    rw [map_one, mul_one, one_smul] at h5
    rw [← ha', h2]
    exact h5
  have hDerivativeIdentity_6 : ∀ b b', FieldPointAbsoluteValueStrictData.ReadCondition N b b' → β b = β b' := fun b b' hs =>
    le_antisymm (hValuationIdentity_6 b b' hs) (hValuationIdentity_6 b' b fun a ha => (hs a ha).symm)
  have hAddBound_15 : ∀ b, β b ≤ 1 := by
    intro b
    have h := hlowImpl b 0 1
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add, one_smul, map_one,
      mul_one] at h
    exact h.trans (h1 b _)
  have hLogEqSqrtNonneg : ∀ b, 0 ≤ logLeNatAbs (β b) := fun b => by
    rw [← valueEqZero_15]
    exact negLeNegIffLogLeLogLe (hExpPosIdentity b) (hAddBound_15 b)
  have hκ : ∀ b, logLeNatAbs (β b) = logLeNatAbs (integralIdentity Ω (ν b) e) - logLeNatAbs (integralIdentity Ω (ν b) e') := by
    intro b
    rw [hvol b, mulBoundInProof_5 (hValuationEqZeroLtIff_3 b).ne' (hExpPosIdentity b).ne']
    ring
  have hle : Submodule.span Ω (Set.range e') ≤ Submodule.span Ω (Set.range e) :=
    Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.castSucc, rfl⟩)
  have ha' : SubmoduleSpanCondition_2 ν (Submodule.span Ω (Set.range e')) := hS L Ω t hb V V V ν _ _ ha hle
  have heImpl : LinearIndependent Ω e' := he.comp Fin.castSucc (Fin.castSucc_injective n)
  have hBe := hB L Ω t hb V V V ν (n + 1) e ha he
  have hByIdentity_242 := hB L Ω t hb V V V ν n e' ha' heImpl
  have hAevalGtElim_2 : SubmoduleColIdentityCondition fun b => logLeNatAbs (β b) := by
    rw [funext hκ]
    exact SubmoduleColIdentityCondition.map₂ hM.both (fun x y => x - y) (by simp) hBe.1 hByIdentity_242.1
  have spanUniv_33 : eNNRealLeBall (fun b => logLeNatAbs (β b)) =
      integralIdentity_2 ν (Submodule.span Ω (Set.range e)) - integralIdentity_2 ν (Submodule.span Ω (Set.range e')) := by
    rw [funext hκ, hBe.2.1, hByIdentity_242.2.1]
    exact hM.vInProof.intermediateFieldGt hM.both hBe.1 hByIdentity_242.1
  set matrixInProof_86 := Function.surjInv hsurj with matrixSurjInv
  have hBNotMemRoots : ∀ P, π (matrixInProof_86 P) = P := Function.surjInv_eq hsurj
  set placeInProof_31 : PlaceImpl L N.1 → ℝ := fun P => logLeNatAbs (β (matrixInProof_86 P)) / (matrixInProof_86 P).mvPolynomialIdentity N with placeMatrix_2
  have hfin : (Function.support placeInProof_31).Finite := by
    obtain ⟨-, halImpl⟩ := hAevalGtElim_2
    obtain ⟨s, hs⟩ := hM.finite N _ halImpl
    refine (s.image π).finite_toSet.subset fun P hP => ?_
    have hNeInProof : logLeNatAbs (β (matrixInProof_86 P)) ≠ 0 := fun h0 => hP (by simp [placeMatrix_2, h0])
    rcases hs (matrixInProof_86 P) with h0 | ⟨b', hb', hsbImpl⟩
    · exact absurd h0 hNeInProof
    · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨b', hb', ((hValuationIff _ _).2 hsbImpl).symm.trans (hBNotMemRoots P)⟩
  set ψ : PlaceImpl L N.1 →₀ ℝ := Finsupp.ofSupportFinite placeInProof_31 hfin with hDerivativeEqPow
  have hψ : ∀ P, ψ P = logLeNatAbs (β (matrixInProof_86 P)) / (matrixInProof_86 P).mvPolynomialIdentity N := fun P => rfl
  have hu : ∀ b : FieldPointAbsoluteValueStrictData L t, 0 < b.mvPolynomialIdentity N := fun b => (hM.valuationIdentity_2 N b).1
  have hCastSucc_2 : ∀ P, 0 ≤ ψ P := fun P => by
    rw [hψ]
    exact div_nonneg (hLogEqSqrtNonneg _) (hu _).le
  have hSLeUniv : ∀ b, logLeNatAbs (β b) = ψ (π b) * b.mvPolynomialIdentity N := by
    intro b
    have hs' : FieldPointAbsoluteValueStrictData.ReadCondition N (matrixInProof_86 (π b)) b := (hValuationIff _ _).1 (hBNotMemRoots (π b))
    rw [hψ, hDerivativeIdentity_6 _ _ hs', unfoldEqInProof_14 hs', div_mul_cancel₀ _ (hu b).ne']
  have hSumEqFinrank_3 : ψ.sum (fun _ x => x) = finrank L⟮t⟯ N.1 *
      (integralIdentity_2 ν (Submodule.span Ω (Set.range e)) - integralIdentity_2 ν (Submodule.span Ω (Set.range e'))) := by
    have h := (hsum ψ).2
    have hf : (fun b => ψ (π b) * b.mvPolynomialIdentity N) = fun b => logLeNatAbs (β b) := funext fun b => (hSLeUniv b).symm
    have := N.2
    have hF : (0 : ℝ) < finrank L⟮t⟯ N.1 := by exact_mod_cast Module.finrank_pos
    rw [hf, spanUniv_33] at h
    rw [h]
    field_simp
  set D : EqnLocallyOpensToBaseData L N.1 := Finsupp.mapRange (fun x : ℝ => ⌊x⌋) Int.floor_zero ψ with denInProof_12
  refine ⟨D, ?_, ?_, ?_⟩
  · unfold EqnLocallyOpensToBaseData.asIdealEqP
    rw [denInProof_12, Finsupp.sum_mapRange_index (fun _ => rfl)]
    exact Finset.sum_nonneg fun P _ => Int.floor_nonneg.mpr (hCastSucc_2 P)
  · unfold EqnLocallyOpensToBaseData.asIdealEqP
    rw [denInProof_12, Finsupp.sum_mapRange_index (fun _ => rfl), ← hSumEqFinrank_3]
    unfold Finsupp.sum
    push_cast
    exact Finset.sum_le_sum fun P _ => Int.floor_le _
  · rintro x ⟨y, hy⟩
    rw [hC.placeCondition L N.1 D x]
    intro P
    simp only [denInProof_12, Finsupp.mapRange_apply]
    by_cases hx : x = 0
    · exact Or.inl hx
    right
    have hxb : 0 < (matrixInProof_86 P).1 (x : Ω) := (Valuation.pos_iff _).mpr (by simpa using hx)
    have hlb := (hlowImpl (matrixInProof_86 P) y x).trans (hy (matrixInProof_86 P))
    have h0 : 0 ≤ logLeNatAbs (β (matrixInProof_86 P)) + logLeNatAbs ((matrixInProof_86 P).1 (x : Ω)) := by
      rw [← mulBoundInProof_5 (hExpPosIdentity _).ne' hxb.ne', ← valueEqZero_15]
      exact negLeNegIffLogLeLogLe (mul_pos (hExpPosIdentity _) hxb) hlb
    have ho := hordImpl (matrixInProof_86 P) x
    rw [hBNotMemRoots P] at ho
    rw [ho] at h0
    rw [neg_le, Int.le_floor]
    push_cast
    rw [hψ, le_div_iff₀ (hu _)]
    linarith

end Arithmetic.FunctionFieldCurves.SumUnivCastSuccCastSuccInjectiveTheory

import P.CanonicalClassInequality.LatticeChernInequality.Count
import P.CanonicalClassInequality.LatticeChernInequality.StatementEqProofType
import P.CanonicalClassInequality.IntersectionPairing.InterBoth

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

set_option linter.unusedSectionVars false

namespace ValuationSubringValuationCondition_7

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω} {x : K}

theorem uNeFinrank (N : GenElimCondition Ω x) (y : N.1) (hy : (y : K) = x) : finrank Ω⟮y⟯ N.1 = finrank Ω⟮x⟯ N.1 := by
  have : IsScalarTower Ω N.1 K := .of_algebraMap_eq fun _ => rfl
  have h := IntermediateField.adjoin_map Ω {y} (IsScalarTower.toAlgHom Ω N.1 K)
  rw [Set.image_singleton, show IsScalarTower.toAlgHom Ω N.1 K y = x from hy] at h
  exact Algebra.finrank_eq_of_equiv_equiv ((Ω⟮y⟯.equivMap _).trans (equivOfEq h)).toRingEquiv (.refl _)
    (RingHom.ext fun _ => rfl)

theorem ackMembership (hC : CardInjectiveSupportMonomialPrimes) (hA : NormValuationMeanVData) (hLe : ProjectiveVarietiesCondition_8) (hx : ElimInrCondition Ω x) {B : IsPrimeTrdegCondition K →ₗ[ℚ] IsPrimeTrdegCondition K →ₗ[ℚ] ℝ}
    (hB : FinEffectiveFormFinsuppBundleData L t x B) {S : Finset K} (hS : rootsInProof S) :
    Inter.InterCondition_2 (fun p : FieldPointAbsoluteValueStrictData Ω x => logLeNatAbs (S.sup p.1)) (-B (ringHomBound K t) (isAlgClosedIsLocalRing K S)) := by
  have := hx.closed
  have hm := hA.mean Ω K x hx
  obtain ⟨N, -, hN, -⟩ := hm.level GenElimCondition.numberFieldEqOne S
  obtain ⟨hc, π, -, -, p1, p2, -⟩ := hm.maximalIdealEqLog N
  have : IsScalarTower Ω N.1 K := .of_algebraMap_eq fun _ => rfl
  obtain ⟨S', rfl⟩ : ∃ S' : Finset N.1, S'.image (↑) = S :=
    ⟨S.preimage (↑) Subtype.val_injective.injOn, by
      rw [Finset.image_preimage, Finset.filter_true_of_mem fun a ha => ⟨⟨a, hN a ha⟩, rfl⟩]⟩
  have hS' : rootsInProof S' := by
    obtain ⟨_, h, h0⟩ := hS
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 h
    exact ⟨s, hs, fun h => h0 (by simp [h])⟩
  have e := (hB.aevalEqAlgebraMap N.1 ⟨x, N.1.algebraMap_mem (AdjoinSimple.gen Ω x)⟩ rfl _ _ hS'.evalIffFilter).fibre
  rw [uNeFinrank N _ rfl] at e
  rw [ProjectiveVarietiesCondition_3.right hB (ReadCondition.natDegreeNeEval (D' := isAlgClosedIsLocalRing K S') fun V _ => by rw [supIdentity_11 hS, supIdentity_11 hS', Finset.sup_image]; rfl)]
  obtain ⟨s1, -, s2⟩ := (hLe Ω N.1).1 S' hS'
  obtain ⟨q1Impl, q2Impl⟩ := p2 ((-natDegreeBound Ω S').mapRange Int.cast Int.cast_zero)
  have e1 : (fun p : FieldPointAbsoluteValueStrictData Ω x => logLeNatAbs ((S'.image (↑)).sup p.1)) =
      fun p => (-natDegreeBound Ω S').mapRange Int.cast Int.cast_zero (π p) * p.mvPolynomialIdentity N := funext fun p => by
    obtain ⟨s, hs, h0, h⟩ := (s2 (π p)).2
    rw [Finsupp.mapRange_apply, Finsupp.neg_apply, ← h, ← p1]
    refine congrArg logLeNatAbs (le_antisymm (Finset.sup_le fun a ha => ?_) (Finset.le_sup (Finset.mem_image_of_mem _ hs)))
    obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
    rcases eq_or_ne a 0 with rfl | h1
    · simp
    rw [← iffUnfoldNegLeNegIff (by simpa using h0) (by simpa using h1), p1, p1, h]
    exact mul_le_mul_of_nonneg_right (Int.cast_le.2 (((π p).valuationIdentityIff h1).1 ((hC.placeCondition Ω _ _ _).1 (s1 a ha') _)))
      (hm.valuationIdentity_2 N p).1.le
  have := N.2
  have hp : (finrank Ω⟮x⟯ N.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  refine ⟨e1 ▸ q1Impl, ?_⟩
  rw [e1, q2Impl, Finsupp.sum_mapRange_index (by simp), div_eq_iff hp, neg_mul, mul_comm, isAlgClosedIsLocalRing, e, ← Int.cast_neg,
    ← EqnLocallyOpensToBaseData.mapNegEq, EqnLocallyOpensToBaseData.asIdealEqP, Finsupp.sum, Finsupp.sum, Int.cast_sum]
  rfl

theorem top [IsAlgClosed K] (v : Valuation K ℝ≥0) {S : Finset K} (hS : rootsInProof S) :
    ∃ s, s ≠ 0 ∧ v s = S.sup v ∧ v.valuationSubring.valuation s = logHeightLeFinrank_2 (isAlgClosedIsLocalRing K S) v.valuationSubring := by
  obtain ⟨s, hs, e⟩ := valuationIdentity_27 (K := K) hS v.valuationSubring
  exact ⟨s, fun h => valueNeZero_25 (isAlgClosedIsLocalRing K S) v.valuationSubring (by simp [← e, h]),
    le_antisymm (Finset.le_sup hs) (Finset.sup_le fun a ha =>
    (v.isEquiv_valuation_valuationSubring a s).2 ((valuationBound_27 hS _ ha).trans_eq e.symm)), e⟩

end ValuationSubringValuationCondition_7

theorem closedAckMembership : BaseFilterConditionCondition := by
  intro ⟨hC, hA⟩ hLe hSp L Ω K _ _ _ _ _ t x ht hx B hB D l hl
  have := hx.closed
  obtain ⟨S, T, hS, hT, e⟩ := hSp L Ω K t x ht hx D
  have h := ((ValuationSubringValuationCondition_7.ackMembership hC hA hLe hx hB hS).intermediateFieldGt (hA.mean Ω K x hx) (ValuationSubringValuationCondition_7.ackMembership hC hA hLe hx hB hT)).2
  rw [ProjectiveVarietiesCondition_3.right hB e.natDegreeNeEval, map_sub, show (fun p => logLeNatAbs (l p)) = _ from funext fun p => ?_, h]
  · ring
  obtain ⟨s, a0, a1, a2⟩ := ValuationSubringValuationCondition_7.top p.1 hS
  obtain ⟨s', b0Impl, b1Impl, b2Impl⟩ := ValuationSubringValuationCondition_7.top p.1 hT
  rw [← hl p (s / s') (by rw [e _ fun c => p.algebraMapLeOne_2 _, subIdentity_14, map_div₀, a2, b2Impl]), ← a1, ← b1Impl]
  exact (Inter.haMapMulGt p.1).evalLePow a0 b0Impl

end Arithmetic.Parshin.LatticeChernInequality

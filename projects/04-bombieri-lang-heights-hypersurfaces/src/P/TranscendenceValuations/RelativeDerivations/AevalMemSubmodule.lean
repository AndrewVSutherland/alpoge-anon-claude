import P.TranscendenceValuations.RelativeDerivations.AddSubmonoidTotalDegreeCondition
import P.TranscendenceValuations.CurvePlaces.CmpForallMemRange

set_option autoImplicit false
noncomputable section
namespace UniformPoints.PowLePowLeftLeAddSelfTheory.V
open UniformBounds
open DynamicalSetting (AlgebraicClosureCarrier)
theorem aevalMemSubmodule_2 (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (sub : UniformBounds.GeneralTypeIsAlgebraicCondition) (down : UniformBounds.SubringContainsSpecialLinear_2) (evalEqSum : UniformBounds.MatrixLogAddSubgroupCondition) (pow : UniformBounds.NumberFieldSubfieldCondition) (cmp : UniformBounds.IntermediateFieldGeneralType) (overSpec : UniformBounds.FiniteDimensionalFinrankCondition) : UniformPoints.V.AddSubmonoidTotalDegreeCondition_2 := by
  intro natDegreeBound sumIdentity_20 singleIdentity_5 en k Ω R _ _ _ _ _ _ _ _ s q d t y θ P x _ aMemIntermediateField g tb ty top p0 e le n hn
  have : Algebra.IsAlgebraic ℚ AlgebraicClosureCarrier := AlgebraicClosure.isAlgebraic ℚ
  have := zeroLocusGt k (AlgebraicClosure k)
  have c1 : Fintype.card (Fin q ⊕ Fin d) ≤ s := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  have c2 : s ≤ (s + 1) ^ (s + 1) := (Nat.le_succ s).trans (Nat.le_self_pow (Nat.succ_ne_zero s) _)
  refine rangeEqIdeal (q := AlgebraicClosureCarrier) (s := s) sub down evalEqSum pow cmp overSpec (IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosureCarrier) (M := AlgebraicClosure k)).toRingHom (le_add_self.trans le) ((ack_pos _ _).trans_le hn)
    (fun k₀ _ _ P₀ f tr l Ω₀ R₀ _ _ _ _ _ _ t₀ y₀ realInProof_3 d₀ downInProof_2 g₀ => ?_) Ω R t y θ ⟨tb.1, ty.1, top, p0, e⟩ aMemIntermediateField g
  have := zeroLocusGt AlgebraicClosureCarrier k₀
  have := zeroLocusGt k₀ Ω₀
  obtain ⟨b1Impl, b2Impl, b3Impl, b4Impl⟩ := d₀.trdegEqCardinal
  obtain ⟨D, mvPolynomialLam, -⟩ := (vEqZero Ω₀ R₀ b4Impl _ y₀ b2Impl).1
  obtain ⟨z1Impl, z2Impl, powMemAddSubmonoid, finCasesExacts⟩ := valuationLePow_7 d₀.algebraicIndependentElim d₀.top d₀.ne d₀.ev (l.trans c2)
  obtain ⟨m, m0, u, h⟩ := en k₀ ((s + 1) ^ (s + 1)) (singleIdentity_5 (sumIdentity_20 natDegreeBound) k₀ _ f (tr.trans (Nat.cast_le.2 (Nat.pow_le_pow_right (Nat.succ_pos s)
    (Fintype.card_option.trans_le (Nat.succ_le_succ c1)))))) Ω₀ R₀ _ _ t₀ y₀ D b3Impl b1Impl mvPolynomialLam downInProof_2 g₀ ⟨c1.trans c2, z1Impl, z2Impl, realInProof_3, powMemAddSubmonoid, finCasesExacts⟩
  exact ⟨m, m0, (ackBound rfl u).trans hn, h⟩
end UniformPoints.PowLePowLeftLeAddSelfTheory.V

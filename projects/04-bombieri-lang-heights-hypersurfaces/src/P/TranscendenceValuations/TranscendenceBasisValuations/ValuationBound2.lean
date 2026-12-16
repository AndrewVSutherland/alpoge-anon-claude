import P.TranscendenceValuations.DerivativeValuationBounds.RelativeInequalityAt
import P.TranscendenceValuations.TranscendenceBasisValuations.IsTranscendenceBasisValuation
set_option autoImplicit false

noncomputable section
namespace UniformBounds.IsEquivIffValLeOneFgAdjoinOfFiniteTheory
open IntermediateField ValuationHeightToolkit UniformBoundedness.ReductionModP.J Set

theorem valuationBound_5 (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (uniformBounds : UniformBounds.UpdateSubringCondition) (valuationIff : UniformBounds.RelativeInequalityAtValuation) (eta : UniformBounds.ValuationSubringPolynomialCondition) (aevalEqPolynomial : UniformBounds.SubmoduleAnalyticOnNhdCondition) (factorialBound : UniformBounds.NumberFieldFinrankCondition_2) (idealEqLog : UniformBounds.PtsTailGtCondition) : UniformBounds.IntermediateFieldIsAlgClosed := by
  intro k K L _ _ _ _ _ _ _ _ σ ι κ _ _ _ _ z D x M w g isHomogeneousIdentity axImpl al M0 g0Impl hw hg
  have matrixInProof_23 : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have submoduleZMod_8 : IntermediateFieldCharZeroCondition k K := intermediateFieldInProof_60 x isHomogeneousIdentity.fg
  obtain ⟨z₀, b₀⟩ := linearIndependentMemSubmodule K isHomogeneousIdentity.tb
  obtain ⟨D₀, f₀, -⟩ := (vEqZero k K submoduleZMod_8 σ z₀ b₀).1
  have c0 : evalInProof D (algebraMap K L ∘ z₀) ≠ 0 := ((vEqZero k L isHomogeneousIdentity.fg σ _ (up b₀)).2 z D isHomogeneousIdentity).1
  obtain ⟨e, e0, N, inlInr_2, hN⟩ := idealEqLog K L al _ (div_ne_zero g0Impl (pow_ne_zero M c0))
  refine (factorialBound k K submoduleZMod_8 σ z₀ D₀ f₀ κ x).2 axImpl (M * e) (mul_pos M0 e0) N inlInr_2 fun valuationSubringRatFunc_4 comapInProof => ?_
  obtain ⟨h, h0, h1, h2⟩ := top L valuationSubringRatFunc_4 x
  rcases valuationIff k K submoduleZMod_8 σ z₀ D₀ f₀ valuationSubringRatFunc_4 comapInProof with a | ⟨u, i, natDegreeBound, un⟩
  · obtain ⟨b, hb⟩ := valuationSubringRatFunc_4.valuation_surjective (max 1 (valuationSubringRatFunc_4.valuation N * ht x valuationSubringRatFunc_4))
    obtain ⟨u, u1, primrecGtUnpair⟩ := a b
    exact ⟨u, u1, ackMembership (mul_pos M0 e0) (le_max_left _ _) (hb.ge.trans primrecGtUnpair)⟩
  have key : ∀ O : ValuationSubring L, O.comap (algebraMap K L) = valuationSubringRatFunc_4 →
      O.valuation (g / evalInProof D (algebraMap K L ∘ z₀) ^ M) ≤ O.valuation (algebraMap K L (evalInProof D₀ u ^ M / h)) := fun O o => by
    have matrixIdentityToLieHom : IsTranscendenceBasisValuation k O (algebraMap K L ∘ u) i := ⟨up natDegreeBound.1, valuationLtOne_10 o natDegreeBound.2.1, fun P p0 p1 => valuationEqOne_5 o (natDegreeBound.2.2 P p0 p1)⟩
    obtain ⟨hFinValuationUniformBounds, -, -, -, finValuation, -⟩ := uniformBounds k L isHomogeneousIdentity.fg σ O _ i matrixIdentityToLieHom
    obtain ⟨y, algebraMapAddApply, hy⟩ := hg O hFinValuationUniformBounds
    obtain ⟨⟨D₂, f₂, -⟩, ch⟩ := vEqZero k L isHomogeneousIdentity.fg σ _ matrixIdentityToLieHom.1
    obtain ⟨D₁, f₁, -⟩ := (vEqZero k K submoduleZMod_8 σ u natDegreeBound.1).1
    rw [(ch z D isHomogeneousIdentity).2 D₂ f₂ y, evalIdentity_210 b₀ f₀.dual D u, map_mul, map_mul] at hy
    rw [map_div₀, map_div₀, map_div₀, map_pow, map_pow, map_pow]
    refine aevalIdentity_8 hy (fun l => ?_) (h2 O) ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 h0)) ((Valuation.ne_zero_iff _).2 c0)
    by_cases c : ∀ i, algebraMap K L (w l i) ∈ O
    · obtain ⟨θ, χ, t, etaleLam⟩ := hw l
      refine (evalBoundInProof_6 y fun τ => Finset.prod_le_one' fun b _ => (O.valuation_le_one_iff _).2 ?_).trans (le_max_left _ _)
      obtain ⟨δ₂, r₂⟩ := algebraMapEqSingle (D₂ (τ b))
      obtain ⟨δ₁, r₁⟩ := algebraMapEqSingle (D₁ (τ b))
      have k₁ := aevalEqPolynomial k K submoduleZMod_8 σ valuationSubringRatFunc_4 u i δ₁ natDegreeBound un fun a m _ => by
        rw [r₁]
        exact mvPolynomialIffMatrix f₁.dual valuationSubringRatFunc_4 _ a m
      rw [← r₂]
      refine eta K L O θ χ δ₂ (etaleLam O hFinValuationUniformBounds.2 c) ?_ (y b) (t.ge trivial) (algebraMapAddApply b)
      rintro _ ⟨a, rfl⟩ m
      rw [r₂, finrankBound natDegreeBound.1 f₁.dual D₂ f₂.dual, ← r₁]
      exact (zModIff o).2 (k₁ a trivial ((zModIff o).1 m))
    · exact valuationEqOne_2 o un.2.2 c ((finValuation D₂ f₂ y).2 algebraMapAddApply)
  have fin := hN valuationSubringRatFunc_4 _ key
  rw [map_div₀, map_pow, h1] at fin
  exact ⟨u, (uniformBounds k K submoduleZMod_8 σ valuationSubringRatFunc_4 u i natDegreeBound).2.1, starIdentity e0 (le_max_left _ _) fin⟩

end UniformBounds.IsEquivIffValLeOneFgAdjoinOfFiniteTheory

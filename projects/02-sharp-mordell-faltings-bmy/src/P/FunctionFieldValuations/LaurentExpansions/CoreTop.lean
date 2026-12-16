import P.FunctionFieldValuations.LaurentExpansions.Points
import P.FunctionFieldValuations.UltraproductFunctionFields.UltrafilterFunctionField

noncomputable section
namespace Arithmetic.FunctionFieldValuations.LaurentExpansions
open AlgebraicFunctionFields.V Module IntermediateField Filter KaehlerDifferential
open SmoothCurve SmoothCurve.NodalFamilyLemmas SmoothCurve.FamilyHeightBounds SubringMapsCondition

namespace DivApplyTranscendentalAlgebraMapTheory

theorem divZeroEqCommEq {𝒰 : Ultrafilter ℕ} {L : ℕ → Type} [∀ k, Field (L k)] {Ω : Type} [Field Ω] {ℓ : (∀ k, L k) →+* Ω}
    (h : SurjectiveCondition 𝒰 ℓ) (a b : ∀ k, L k) : ℓ a / ℓ b = ℓ (a / b) := by
  by_cases z : ℓ b = 0
  · rw [z, div_zero, eq_comm, h.2]
    exact ((h.2 b).1 z).mono fun k e => by rw [Pi.div_apply, e, div_zero]
  · rw [div_eq_iff z, ← map_mul, FunctionFieldEqInvOfMulEqOneRightTheory.valuationIff_9 h]
    rw [h.2, ← Ultrafilter.eventually_not] at z
    exact z.mono fun k e => (div_mul_cancel₀ _ e).symm

theorem powerSeriesIdentity_2 {K Ω : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field Ω] [Algebra K Ω]
    (δ : Derivation K Ω Ω) (M : IntermediateField K Ω) [submoduleInProof_4 K M] (t : M) (tt : Transcendental K t) :
    ∃ d : Derivation K M M, ∀ z : M, δ z = δ t * d z := by
  have f2 := finiteDimensionalInProof tt
  have bij := (locInProof_2.dimensionInProof K M ⟨t, tt, f2⟩).2.2 t ⟨tt, inferInstance⟩
  let ε := LinearEquiv.ofBijective (LinearMap.toSpanSingleton M _ (D K M t)) bij
  refine ⟨ε.symm.toLinearMap.compDer (D K M), fun z => ?_⟩
  have := congrArg (δ.compAlgebraMap M).liftKaehlerDifferential (ε.apply_symm_apply (D K M z))
  rw [show ∀ c, ε c = c • D K M t from fun _ => rfl, map_smul, Derivation.liftKaehlerDifferential_comp_D,
    Derivation.liftKaehlerDifferential_comp_D] at this
  exact this.symm.trans (mul_comm _ _)

theorem evalIff {Ω : Type} [Field Ω] {μ ν v c a b : Ω} {k : ℕ} (m : μ ≠ 0) (n : ν ≠ 0) :
    (v / c) ^ k * b / a = (μ * v / c) ^ k * (ν * b) / (μ ^ k * ν * a) := by
  rw [← mul_div_mul_left ((v / c) ^ k * b) a (mul_ne_zero (pow_ne_zero k m) n), mul_div_assoc μ, mul_pow]
  ring

end DivApplyTranscendentalAlgebraMapTheory

open DivApplyTranscendentalAlgebraMapTheory FunctionFieldEqInvOfMulEqOneRightTheory in
theorem coreTop (h : ValuationSubringData_17) : LaurentExpansions.IntermediateFieldDerivationCondition_3 := by
  intro 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hl hψ _ _ _ _ g _ M Φ d S core top
  obtain ⟨δ, hδ⟩ := h.derivationCondition_6 𝒰 E L K Ω e ℓ he hl hψ d
  obtain ⟨T, lim, tA, tB⟩ := h.valuationInProof_20 𝒰 E L K Ω e ℓ he hl hψ Φ d δ S hδ
  obtain ⟨O, u, N, spanInProof_21, hO⟩ := h.valuationInProof_21 Φ _ T.smooth
  obtain ⟨x, x1, x0, -, s, powBoundInProof_2, powBoundInProof_8⟩ := hO K Ω δ T spanInProof_21
  obtain ⟨x, rfl⟩ := hl.1 x
  have xM : ℓ x ∈ M := core.bounded N x (by
    filter_upwards [(lim.1 O).1 spanInProof_21, (lim.2 _ _).1 x1] with n a b
    obtain ⟨y, y1Impl, y2, hRLeY, -⟩ := hO _ _ _ (S n) a
    obtain rfl := toPIdentity b y1Impl
    rw [degreeEqFinrank (h.valuationInProof_17 _ _ _ _ y2).1, Nat.cast_le]
    exact (hRLeY (top n)).2)
  have := core.fn
  obtain ⟨d₀, hd⟩ := powerSeriesIdentity_2 δ M ⟨_, xM⟩
    ((transcendental_algebraMap_iff (algebraMap M Ω).injective).1 (h.valuationInProof_17 K Ω δ _ x0).1)
  have sM : (s : Set Ω) ⊆ M := fun z hz => core.closed z ((powBoundInProof_8 z hz).ringHom_of_comp_eq
    (inclusion (adjoin_simple_le_iff.2 xM)).toRingHom (RingHom.id Ω) (RingHom.injective _) rfl)
  obtain ⟨R, ν, n0, submoduleValuationSubring, arithmeticConstantTuple⟩ := h.valuationInProof_28 K Ω Φ δ T M d₀ _ (powBoundInProof_2.trans (adjoin_le_iff.2 sM)) hd
  refine ⟨d₀, R, fun i => ⟨?_, fun j v c v' c' hvImpl hc => ?_⟩⟩
  · rw [Ultrafilter.eventually_not, ← hl.2, ← tA, submoduleValuationSubring]
    simp [x0, n0]
  · push_cast
    rw [evalIff x0 n0, ← hd, ← submoduleValuationSubring, ← arithmeticConstantTuple, tA, tB, hvImpl, hc, hδ, divZeroEqCommEq hl, ← map_pow, ← map_mul, divZeroEqCommEq hl]
    rfl

end Arithmetic.FunctionFieldValuations.LaurentExpansions

import P.CurvesOverFunctionFields.FieldOfModuli.TrdegFrame
import P.CurvesOverFunctionFields.AdelicNormedSpaces.ValuationIdentityIdentity

noncomputable section

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli.FinrankLinearMapSuccNatCastTheory

open Arithmetic.FunctionFieldCurves IntermediateField Module Cardinal

variable {Ω F : Type} [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F]

omit [Algebra ℂ Ω] in
theorem existsTranscendental : ∃ x : F, Transcendental Ω x := by
  obtain ⟨x, hx, -⟩ := IrreducibleSubmoduleCondition.heightOneSpectrumEqAsIdeal (k := Ω) (F := F)
  exact ⟨x, hx⟩

omit [Algebra ℂ Ω] in
theorem toRingHomInProof_7 (i : Ω →+* Ω) (j : F ≃+* F)
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (i c)) : AlgebraMapSubmoduleCondition i j.toRingHom := by
  obtain ⟨x, hx⟩ := existsTranscendental (Ω := Ω) (F := F)
  refine ⟨hj, ?_, ⟨j.symm x, by simpa using hx⟩⟩
  exact eq_top_iff.2 fun y _ => subset_adjoin _ _ ⟨j.symm y, by simp⟩

theorem algHomToAlgHomEq {μ : Ω} (hμ : μ ∈ logBound_13 Ω F) (σ : Ω ≃ₐ[ℂ] Ω) (hσ : AbsoluteValueCastCondition F (σ : Ω → Ω)) :
    σ μ = μ := by
  have := IrreducibleSubmoduleCondition.isAlgClosedInProof (k := Ω) (F := F)
  obtain ⟨j, hj⟩ := hσ
  exact (hμ Ω F (AlgHom.id ℂ Ω) σ.toAlgHom (RingEquiv.refl F).toRingHom j.toRingHom
    (toRingHomInProof_7 _ (RingEquiv.refl F) fun _ => rfl) (toRingHomInProof_7 _ j hj)).symm

theorem valuationDistinct_4 (ihxInProof_2 : TendstoHeightPushCondition) (hS : CharZeroIntermediateFieldCondition_25) :
    ∃ s : Finset Ω, logBound_13 Ω F ≤ adjoin ℂ (s : Set Ω) := by
  have := IrreducibleSubmoduleCondition.isAlgClosedInProof (k := Ω) (F := F)
  obtain ⟨s, hs⟩ := ihxInProof_2 Ω F 0
  refine ⟨s, fun μ hμ => (hS ℂ Ω (logBound_13 Ω F) (adjoin ℂ (s : Set Ω))).2 inferInstance μ fun σ => ?_⟩
  obtain ⟨j, hj, -⟩ := hs σ.toRingEquiv fun c hc => σ.commutes ⟨c, subset_adjoin _ _ hc⟩
  exact algHomToAlgHomEq hμ (σ.restrictScalars ℂ) ⟨j, hj⟩

omit [Algebra ℂ Ω] in
theorem derivationIdentity (hL : CardInjectiveSupportMonomialPrimes) : Nonempty (Frame Ω F) := by
  obtain ⟨x, hx⟩ := existsTranscendental (Ω := Ω) (F := F)
  obtain ⟨D, hD⟩ := hL.frameCondition Ω F x fun c hc => hx (hc ▸ isAlgebraic_algebraMap c)
  exact ⟨⟨x, D, hD⟩⟩

omit [Algebra ℂ Ω] in
theorem finiteDimensionalEqGenus (hL : CardInjectiveSupportMonomialPrimes) (X : Frame Ω F) (hg : 2 ≤ genusImpl Ω F) :
    FiniteDimensional Ω (X.R 2 0) ∧ finrank Ω (X.R 2 0) = 3 * genusImpl Ω F - 3 := by
  have hdegImpl : ((2 : ℤ) • X.K + 0 : EqnLocallyOpensToBaseData Ω F).asIdealEqP = 2 * (2 * (genusImpl Ω F : ℤ) - 2) := by
    rw [add_zero, EqnLocallyOpensToBaseData.minpolyLeNatDegree, hL.ratFunc_7 Ω F X]
  refine ⟨hL.ratFunc_5 Ω F _, ?_⟩
  have h := hL.ratFunc_10 Ω F ((2 : ℤ) • X.K + 0) (by rw [hdegImpl]; omega)
  rw [hdegImpl] at h
  change finrank Ω (pImpl Ω ((2 : ℤ) • X.K + 0)) = _
  omega

theorem isIntegralDistinct_2 (hD : IntermediateFieldAdjoinCondition_3) {n : ℕ} (μ : Fin n → Ω) (hμ : AlgebraicIndependent ℂ μ) :
    ∃ d : Fin n → Derivation ℤ Ω Ω, (∀ i, ProjectiveVarietiesCondition_3 (d i)) ∧
      ∀ i j, d i (μ j) = if j = i then 1 else 0 := by
  obtain ⟨t, hst, ht⟩ := exists_isTranscendenceBasis_superset (R := ℂ) hμ.to_subtype_range
  classical
  have key : ∀ i, ∃ d' : Derivation ℤ Ω Ω, ProjectiveVarietiesCondition_3 d' ∧ ∀ j, d' (μ j) = if j = i then 1 else 0 := by
    intro i
    obtain ⟨d', ⟨h0, h1⟩, -⟩ := (hD ℂ Ω).1 t (↑) ht 0 fun b => if (b : Ω) = μ i then 1 else 0
    refine ⟨d', fun c => by simpa using h0 c, fun j => ?_⟩
    rw [show μ j = ((⟨μ j, hst ⟨j, rfl⟩⟩ : t) : Ω) from rfl, h1]
    simp [hμ.injective.eq_iff, eq_comm]
  choose d hd using key
  exact ⟨d, fun i => (hd i).1, fun i j => (hd i).2 j⟩

theorem finrankLeNcard (hL : CardInjectiveSupportMonomialPrimes) (hP : FrameDerivationCondition) (hD : IntermediateFieldAdjoinCondition_3) (hZInProof : MatrixAlgCondition) (hg : 2 ≤ genusImpl Ω F)
    {n : ℕ} (μ : Fin n → Ω) (hμ : AlgebraicIndependent ℂ μ) (hM : ∀ i, μ i ∈ logBound_13 Ω F) :
    n ≤ 3 * genusImpl Ω F - 3 := by
  obtain ⟨X⟩ := derivationIdentity (Ω := Ω) (F := F) hL
  obtain ⟨hfin, hrank⟩ := finiteDimensionalEqGenus hL X hg
  obtain ⟨-, θ, -, hθ, -, -⟩ := hP Ω F X
  obtain ⟨d, hlinImpl, hSpanGtWithLp⟩ := isIntegralDistinct_2 hD μ hμ
  by_contra hn
  have hli : ¬ LinearIndependent Ω (fun i => θ (d i)) := by
    intro h
    have := h.fintype_card_le_finrank
    rw [Module.finrank_linearMap, hrank, finrank_self] at this
    simp at this
    omega
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hli
  have hflatImpl : Flat F (∑ j, c j • d j) := (hθ _).1 (by simpa [map_sum, map_smul] using hc)
  have hSupportCard : ProjectiveVarietiesCondition_3 (∑ j, c j • d j) := fun z => by
    simp [hlinImpl _ z]
  have := hZInProof Ω F hg _ hSupportCard hflatImpl (μ i) (hM i)
  simp [hSpanGtWithLp] at this
  exact hi this

theorem trdegBound_2 (hL : CardInjectiveSupportMonomialPrimes) (hP : FrameDerivationCondition) (hD : IntermediateFieldAdjoinCondition_3) (hZInProof : MatrixAlgCondition) (hg : 2 ≤ genusImpl Ω F) :
    Algebra.trdeg ℂ (logBound_13 Ω F) ≤ (3 * genusImpl Ω F - 3 : ℕ) := by
  have : FaithfulSMul ℂ (logBound_13 Ω F) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap ℂ _).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℂ (logBound_13 Ω F)
  rw [← hs.cardinalMk_eq_trdeg]
  by_contra h
  have h' : #(Fin (3 * genusImpl Ω F - 3 + 1)) ≤ #s := by
    rw [mk_fin, Nat.cast_succ, ← succ_natCast]
    exact Order.succ_le_of_lt (not_le.1 h)
  obtain ⟨e⟩ := (le_def _ _).1 h'
  have hind := (hs.1.comp e e.injective).map' (f := (logBound_13 Ω F).val) Subtype.val_injective
  have := finrankLeNcard hL hP hD hZInProof hg _ hind fun i => (e i : logBound_13 Ω F).2
  omega

end FinrankLinearMapSuccNatCastTheory

theorem valuationDistinctTrdegBound : ArithmeticSubringConditionCondition_9 := by
  intro hL hP hD ihxInProof_2 _ hZInProof hS Ω F _ _ _ _ _ hg
  obtain ⟨s, hs⟩ := FinrankLinearMapSuccNatCastTheory.valuationDistinct_4 (Ω := Ω) (F := F) ihxInProof_2 hS
  exact ⟨(hS ℂ Ω _ _).1 hs ⟨s, rfl⟩, FinrankLinearMapSuccNatCastTheory.trdegBound_2 hL hP hD hZInProof hg⟩

end Arithmetic.FunctionFieldCurves.FieldOfModuli

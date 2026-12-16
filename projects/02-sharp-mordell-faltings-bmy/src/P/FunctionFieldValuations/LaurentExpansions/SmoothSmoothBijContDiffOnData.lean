import P.FunctionFieldValuations.GaussValuationExtensions.ContractDataAtlasLocContractData

namespace Arithmetic.FunctionFieldValuations.AevalAevalCImageSubsetNonunitsTheory
open AlgebraicFunctionFields.V IsLocalRing Module
open scoped Classical
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {m : ℕ} {Q : Fin m → valuationSubringInProof K L}
  {d : Derivation K L L} {C : Dv K L} {f η : L}

variable (W Q d C f η) in
structure SmoothSmoothBijContDiffOnData : Prop where
  powDvdIdeal : ∃ ν : ValuationSubringTranscendentalPair W f Q, ν.ContinuousOnClosedBallCondition ∧
    ∀ V ∈ isReducedCompleteOrthogonal W f, 2 * V.g - 1 + ν.rangeBound V ≤ (natDegreeBound (ResidueField W) (V.polynomialIdentity f))⁻.degree
  ne : η ≠ 0
  div : natDegreeBound K η + 16 • (C + ∑ j, mvPolynomialEqAeval (Q j)) = 2 • (natDegreeBound K f)⁻
  unit : ∀ V ∈ isReducedCompleteOrthogonal W f, V.V.valuation (η / d f ^ 16) = 1

theorem valuationEqOne_11 {U : ValuationSubring L} {x : L} (h0 : x ≠ 0) (h : x ∈ U) (h' : x⁻¹ ∈ U) : U.valuation x = 1 := by
  have := (U.valuation_le_one_iff _).2 h'
  rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 h0)] at this
  exact le_antisymm ((U.valuation_le_one_iff _).2 h) this

theorem valuationEqOne_113 {U : ValuationSubring L} {x : L} (h : MatrixAlgCondition K U x) : U.valuation x = 1 :=
  le_antisymm ((U.valuation_le_one_iff _).2 h.1) (by simpa using h.2 0)

theorem rangeBoundIdentity_7 {f' : L} {ν : ValuationSubringTranscendentalPair W f Q} {ν' : ValuationSubringTranscendentalPair W f' Q} (h : ν'.N = ν.N) (h' : ν'.logLeLogHeight = ν.logLeLogHeight)
    (V : OrderEmbOfFinCondition L W) : ν'.rangeBound V = ν.rangeBound V ∧ ν'.formallySmoothIsLocalRing V = ν.formallySmoothIsLocalRing V := by
  simp only [ValuationSubringTranscendentalPair.formallySmoothIsLocalRing, ValuationSubringTranscendentalPair.rangeBound, h, h', and_self]

variable [IsAlgClosed K] [CharZero K] [submoduleInProof_4 K L] (h : GenerateGenerateContractData) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem valuationEqOne_76 (hd : d ≠ 0) (V : OrderEmbOfFinCondition L W) {x y : L} (hx : MatrixAlgCondition K V.V x) (hy : MatrixAlgCondition K V.V y) :
    V.V.valuation (d x / d y) = 1 := by
  obtain ⟨x0, -, _, -, a⟩ := h.derive K L W hW d hd V x hx
  obtain ⟨y0Impl, -, _, -, b⟩ := h.derive K L W hW d hd V y hy
  exact valuationEqOne_11 (div_ne_zero x0 y0Impl) (b x hx.1).1 (by rw [inv_div]; exact (a y hy.1).1)

theorem powNonneg_2 (hQ : Function.Injective Q) (hg : 2 < 2 * genusImpl K L + m) :
    ∃ (f : L) (ν : ValuationSubringTranscendentalPair W f Q), ν.MatrixCondition_4 := by
  obtain ⟨f, ⟨ν⟩⟩ := h.contractInProof_3 K L W hW m Q hQ
  induction e : (isReducedCompleteOrthogonal W f).ncard using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    by_cases c : ν.MatrixCondition_4
    · exact ⟨f, ν, c⟩
    · obtain ⟨f', ⟨ν'⟩, lt⟩ := h.contract K L W hW f m Q ν hg c
      exact ih _ (e ▸ lt) f' ν' rfl

theorem existsMatrixCondition (ν : ValuationSubringTranscendentalPair W f Q) (hν : ν.MatrixCondition_4) : ∃ (f : L) (ν : ValuationSubringTranscendentalPair W f Q), ν.MatrixCondition_4 ∧ ν.ContinuousOnClosedBallCondition := by
  obtain ⟨-, ⟨c, -, -, hc⟩, mapDomainEqDegree⟩ := h.sections K L W hW f ν.tr
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  obtain ⟨n, hn⟩ := ((h.closure K L W hW f ν.tr).1.image fun V => 2 * V.g + 2 * ν.formallySmoothIsLocalRing V + 2).bddAbove
  obtain ⟨c', -, -, hc'⟩ := mapDomainEqDegree c c |n|
  obtain ⟨_, f', ν', -, e, e₁, e₂, t, -⟩ := h.adjoinIdentity K L W hW f m Q ν c' fun V hf => by
    have := (hV V).1
    have tr := ((hV V).2.2.1 f).1 hf
    have := finiteDimensionalInProof tr
    have p : (1 : ℤ) ≤ (c.E V).degree := by
      rw [hc V hf, degreeEqFinrank tr]; exact_mod_cast finrank_pos
    have := hn ⟨V, hf, rfl⟩
    rw [hc', map_add, map_zsmul, smul_eq_mul]
    have := mul_le_mul_of_nonneg_left p (abs_nonneg n)
    have := le_abs_self n
    dsimp only at *
    omega
  exact ⟨f', ν', fun V hf => by rw [(rangeBoundIdentity_7 e₁ e₂ V).2]; exact hν V (e ▸ hf), t⟩

theorem existsHDHc (hd : d ≠ 0) (hC : ValuationSubringValuationIdentity d C) (ν : ValuationSubringTranscendentalPair W f Q) (hν : ν.MatrixCondition_4) (ht : ν.ContinuousOnClosedBallCondition) :
    ∃ f η, SmoothSmoothBijContDiffOnData W Q d C f η := by
  obtain ⟨-, ⟨c, hD, hc⟩, -⟩ := h.valuationConditionIff K L W hW f m Q ν ht d C hd hC
  obtain ⟨c', -, hD', hc'⟩ := (h.sections K L W hW f ν.tr).2.2 c c 7
  have deg : ∀ V ∈ isReducedCompleteOrthogonal W f, (c'.E V).degree = 8 * (2 * V.g - 2 + ν.formallySmoothIsLocalRing V) := fun V hf => by
    rw [hc', map_add, map_zsmul, smul_eq_mul, hc V hf]; ring
  obtain ⟨η, f', ν', div, e, e₁, e₂, t, hV⟩ := h.adjoinIdentity K L W hW f m Q ν c' fun V hf => by
    have := hν V hf
    have : 0 ≤ V.g := Int.natCast_nonneg _
    rw [deg V hf]; omega
  obtain ⟨V₀, locInl⟩ := (h.closure K L W hW f ν.tr).2.1
  have hValuePos_3 : η ≠ 0 := fun z => by simpa [z] using (hV V₀ locInl).1
  have d0 := evalNeZero_4 hd ν.tr
  refine ⟨f', η * η * d f ^ 16, ⟨ν', t, fun V hf => ?_⟩, by simp [hValuePos_3, d0], ?_, fun V hf => ?_⟩
  · rw [e] at hf
    have := hν V hf
    have : ν.rangeBound V ≤ ν.formallySmoothIsLocalRing V := le_add_of_nonneg_right (Int.natCast_nonneg _)
    rw [(hV V hf).2, deg V hf, (rangeBoundIdentity_7 e₁ e₂ V).1]; omega
  · rw [← div, hD', hD, mulEqEval (mul_ne_zero hValuePos_3 hValuePos_3) (pow_ne_zero _ d0), mulEqEval hValuePos_3 hValuePos_3, ← zpow_natCast, powIdentity_28]
    module
  · rw [mul_div_assoc, ← div_pow, map_mul, map_mul, map_pow, valuationEqOne_76 h hW hd V (e ▸ hf :) hf, (hV V (e ▸ hf)).1]
    simp

theorem SmoothSmoothBijContDiffOnData.fderivIdentity (hd : d ≠ 0) (hC : ValuationSubringValuationIdentity d C) (H : SmoothSmoothBijContDiffOnData W Q d C f η) : SmoothSmoothBijContDiffOnData W Q d C f⁻¹ (η * f ^ 2) := by
  obtain ⟨ν, t, deg⟩ := H.powDvdIdeal
  obtain ⟨⟨ν', e₁, e₂, t'⟩, -⟩ := h.valuationConditionIff K L W hW f m Q ν t d C hd hC
  have e := (h.closure K L W hW f ν.tr).2.2.1
  have pairIdentity : f ≠ 0 := fun z => ν.tr (z ▸ isAlgebraic_zero)
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  refine ⟨⟨ν', t', fun V hf => ?_⟩, mul_ne_zero H.ne (pow_ne_zero _ pairIdentity), ?_, fun V hf => ?_⟩
  · rw [e] at hf
    have := (hV V).1
    have tr := ((hV V).2.2.1 f).1 hf
    rw [(rangeBoundIdentity_7 e₁ e₂ V).1, V.redIdentity_2 (valuationEqOne_113 hf), ← zpow_neg_one, powIdentity_28, neg_one_zsmul, negPart_neg,
      degreeEqFinrank_2 tr, ← degreeEqFinrank tr]
    exact deg V hf
  · rw [mulEqEval H.ne (pow_ne_zero _ pairIdentity), add_right_comm, H.div, ← zpow_neg_one, ← zpow_natCast, powIdentity_28, powIdentity_28,
      neg_one_zsmul, negPart_neg, eq_add_of_sub_eq (posPart_sub_negPart (natDegreeBound K f))]
    module
  · have hf' : V ∈ isReducedCompleteOrthogonal W f := e ▸ hf
    have d0 := evalNeZero_4 hd ν.tr
    have : η * f ^ 2 / d f⁻¹ ^ 16 = η / d f ^ 16 * f ^ 2 * (d f / d f⁻¹) ^ 16 := by
      rw [div_pow]; field_simp
    rw [this, map_mul, map_mul, map_pow, map_pow, H.unit V hf', valuationEqOne_113 hf', valuationEqOne_76 h hW hd V hf' hf]
    simp

end Arithmetic.FunctionFieldValuations.AevalAevalCImageSubsetNonunitsTheory

import P.FunctionFieldValuations.GaussValuationExtensions.ContractDataAtlasLocContractData

noncomputable section
namespace Arithmetic.FunctionFieldValuations.WithZeroIsAlgClosedTheory_3
open AlgebraicFunctionFields.V IsLocalRing

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [submoduleInProof_4 K L]
  {W : ValuationSubring K}

theorem algebraMapLtValuation_2 (h : ContractContractData) (hW : ∀ q : ℚ, (q : K) ∈ W) (b : AnalyticOnNhdSubfieldCondition L W) :
    HermiteCondition W b.ring ∧ ∀ x, ¬ MatrixAlgCondition K b.ring x ∧ (x ∈ b.ring ↔ x ∈ b.1.V ∧ b.2.1 (b.1.polynomialIdentity x) ≤ 1) ∧
      (b.ring.valuation x < 1 ↔ x ∈ b.1.V ∧ b.2.1 (b.1.polynomialIdentity x) < 1) :=
  (h.basic K L W hW).2.2.2.1 b

theorem sumEqSubmodule (h : ContractContractData) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L} (hf : Transcendental K f)
    (c : SubringResidueFieldUnitData W f) {x₀ x₁ : L} (h₀ : x₀ ∈ pImpl c.D) (h₁ : x₁ ∈ pImpl c.D) (m₀ : ∀ V ∈ isReducedCompleteOrthogonal W f, x₀ ∈ V.V)
    (m₁ : ∀ V ∈ isReducedCompleteOrthogonal W f, x₁ ∈ V.V) (mvPolynomialCondInr : ∀ b : AnalyticOnNhdSubfieldCondition L W, b.1 ∈ isReducedCompleteOrthogonal W f →
      b.2.1 (b.1.polynomialIdentity x₀) = WithZero.exp (c.E b.1 b.2) ∨ b.2.1 (b.1.polynomialIdentity x₁) = WithZero.exp (c.E b.1 b.2))
    (U : ValuationSubring L) (hU : HermiteCondition W U) (hm : ¬ MatrixAlgCondition K U f) :
    x₀ / c.t (detLog W f U) ∈ detLog W f U ∧ x₁ / c.t (detLog W f U) ∈ detLog W f U ∧
      ((x₀ / c.t (detLog W f U))⁻¹ ∈ detLog W f U ∨ (x₁ / c.t (detLog W f U))⁻¹ ∈ detLog W f U) := by
  obtain ⟨-, s2⟩ := (h.sections K L W hW f hf).1 c
  refine ⟨(s2 x₀ h₀ m₀).1 U hU hm, (s2 x₁ h₁ m₁).1 U hU hm, ?_⟩
  obtain ⟨b, hb1, hb⟩ := (h.contractInProof_2 K L W hW f hf U hU hm).1
  rw [← hb]
  obtain ⟨hOneLePow, hB⟩ := algebraMapLtValuation_2 h hW b
  have key : ∀ x, x ∈ pImpl c.D → (∀ V ∈ isReducedCompleteOrthogonal W f, x ∈ V.V) →
      b.2.1 (b.1.polynomialIdentity x) = WithZero.exp (c.E b.1 b.2) → (x / c.t (b.detLog f))⁻¹ ∈ b.detLog f := by
    intro x hx valuationBound ex
    have mem : x / c.t (b.detLog f) ∈ b.detLog f := by rw [hb]; exact (s2 x hx valuationBound).1 U hU hm
    obtain ⟨-, -, c3Impl, ofNatCond, -⟩ := (h.contractInProof K L W hW f hf) b.ring hOneLePow
    refine ofNatCond _ mem ?_
    have hu := c.unit b hb1
    have toPNeZero : b.1.polynomialIdentity (c.t (b.detLog f)) ≠ 0 := b.1.polynomialIdentityIffValuation_2.2 hu
    have wittVector_6 : b.2.1 (b.1.polynomialIdentity (c.t (b.detLog f))) = WithZero.exp (c.E b.1 b.2) := by
      rw [b.2.subtypeIdentity toPNeZero, c.closed b hb1]
    have r : b.1.polynomialIdentity (x / c.t (b.detLog f)) = b.1.polynomialIdentity x / b.1.polynomialIdentity (c.t (b.detLog f)) := b.1.redIdentity_3 (valuationBound _ hb1) hu
    have v1 : b.2.1 (b.1.polynomialIdentity (x / c.t (b.detLog f))) = 1 := by
      rw [r, map_div₀, ex, wittVector_6, div_self WithZero.exp_ne_zero]
    have normIff_3 : ¬ b.ring.valuation (x / c.t (b.detLog f)) < 1 := fun l => by
      have := ((hB _).2.2.1 l).2
      rw [v1] at this
      exact lt_irrefl _ this
    exact le_antisymm ((b.ring.valuation_le_one_iff _).2 (c3Impl mem)) (not_lt.1 normIff_3)
  rcases mvPolynomialCondInr b hb1 with e | e
  · exact .inl (key x₀ h₀ m₀ e)
  · exact .inr (key x₁ h₁ m₁ e)

theorem aboveDetLogEq (h : ContractContractData) (hW : ∀ q : ℚ, (q : K) ∈ W) {f f' : L} (hf : Transcendental K f)
    (hf' : Transcendental K f') (hl : ∀ U, HermiteCondition W U → ¬ MatrixAlgCondition K U f → f' ∈ detLog W f U ∨ f'⁻¹ ∈ detLog W f U)
    (hvImpl : ∀ V ∈ isReducedCompleteOrthogonal W f, MatrixAlgCondition K V.V f') : isReducedCompleteOrthogonal W f' = isReducedCompleteOrthogonal W f := by
  ext V
  refine ⟨fun hV => ?_, hvImpl V⟩
  by_contra hn
  have dvdRflMk := ((h.contractInProof K L W hW f hf) V.V V.above).2.2.2.2.2.2.1 hn
  have nm : ∀ x ∈ detLog W f V.V, ¬ MatrixAlgCondition K V.V x := fun x hx hmxImpl => by
    obtain ⟨a, -, ha⟩ := dvdRflMk x hx
    exact not_le.2 ha (hmxImpl.2 a)
  rcases hl V.V V.above hn with e | e
  · exact nm _ e hV
  · have := (h.closure K L W hW f' hf').2.2.1
    exact nm _ e (show V ∈ isReducedCompleteOrthogonal W f'⁻¹ by rw [this]; exact hV)

theorem detLogIdentity_8 (h : ContractContractData) (hW : ∀ q : ℚ, (q : K) ∈ W) {f f' : L} (hf : Transcendental K f)
    (hf' : Transcendental K f') (hl : ∀ U, HermiteCondition W U → ¬ MatrixAlgCondition K U f → f' ∈ detLog W f U ∨ f'⁻¹ ∈ detLog W f U)
    {U U' : ValuationSubring L} (hU : HermiteCondition W U) (hm : ¬ MatrixAlgCondition K U f) (hU' : HermiteCondition W U')
    (e : detLog W f U = detLog W f U') : detLog W f' U = detLog W f' U' :=
  (((h.contractInProof K L W hW f hf) U hU).2.2.2.2.2.2.2.2 f' hf' (hl U hU hm)).2 U' hU' e

def transfer (h : ContractContractData) (hW : ∀ q : ℚ, (q : K) ∈ W) {f f' : L} {m : ℕ} {Q : Fin m → valuationSubringInProof K L}
    (ν : ValuationSubringTranscendentalPair W f Q) (hf' : Transcendental K f') (hc : isReducedCompleteOrthogonal W f' = isReducedCompleteOrthogonal W f)
    (hl : ∀ U, HermiteCondition W U → ¬ MatrixAlgCondition K U f → f' ∈ detLog W f U ∨ f'⁻¹ ∈ detLog W f U) : ValuationSubringTranscendentalPair W f' Q where
  N := ν.N
  logLeLogHeight := ν.logLeLogHeight
  tr := hf'
  on b hb := hc ▸ ν.on b hb
  hMem_4 j := hc ▸ ν.hMem_4 j
  pair b hb := by
    obtain ⟨b', hb', ne, e⟩ := ν.pair b hb
    exact ⟨b', hb', ne, detLogIdentity_8 h hW ν.tr hf' hl (algebraMapLtValuation_2 h hW b').1 ((algebraMapLtValuation_2 h hW b').2 f).1
      (algebraMapLtValuation_2 h hW b).1 e⟩
  off := ν.off
  inj := ν.inj
  centre j := detLogIdentity_8 h hW ν.tr hf' hl (algebraMapLtValuation_2 h hW _).1 ((algebraMapLtValuation_2 h hW _).2 f).1
    ((h.basic K L W hW).2.2.2.2 (Q j)).1 (ν.centre j)
  count := by rw [hc]; exact ν.count

end Arithmetic.FunctionFieldValuations.WithZeroIsAlgClosedTheory_3

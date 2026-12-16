import P.TranscendenceValuations.FunctionFieldHeights.Congr
import P.TranscendenceValuations.FunctionFieldHeights.BPosQuotient
import P.TranscendenceValuations.FunctionFieldHeights.AdjoinNeValuation
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuationHeightToolkit
open MvPolynomial IntermediateField Filter FunctionFieldHeights
noncomputable section
variable {k Ψ Ω L ι : Type} [Field k] [Field Ψ] [Field Ω] [Field L] [Fintype ι]

theorem valuationIdentity_11 [IsAlgClosed k] [Algebra k Ω] (E : IntermediateField k Ω) [PerfectField E] (y : ι → Ω) (n : ℕ)
    (hn : algebraicIndependentEqZero k ((E : Set Ω) ∪ Set.range y) = (n + 1 : ℕ)) : ∃ s : Finset Ω, (∀ a ∈ s, a ∈ E ∧ a ≠ 0) ∧
    ∀ (y' : ι → Ω) (O : ValuationSubring Ω) (D), colLeSpan E y' = colLeSpan E y → OverValuationCondition O y' D →
      Algebra.trdeg k (MvPolynomial ι k ⧸ D) = n → (∀ a ∈ s, O.valuation a = 1) →
      (∃ a ∈ E, a ≠ 0 ∧ O.valuation a ≠ 1) → ∀ a ∈ E ⊔ adjoin k (Set.range y'),
        ∃ (r : ℕ) (b : Ω), b ∈ E ∧ O.valuation a ^ ringExpChar k ^ r = O.valuation b :=
  RingExpCharExpCharTheory.valuationIdentity_11 E y n hn

variable [IsAlgClosed k] [CharZero k]

theorem existsDenCof [Algebra k Ω] (φ : Ω →ₐ[k] Ω) (a : ι → Ω) (ha : a ≠ 0) (g : Ω) (hg : g ≠ 0) (d : ℕ) (hd : 2 ≤ d)
    [FiniteDimensional (adjoin k (totalDegreeEqAeval a)) Ω]
    (h : ∀ O : ValuationSubring Ω, Over k O → valueGroupInProof O (φ ∘ a) = valueGroupInProof O a ^ d * O.valuation g) :
    ∃ (T : EvenAevalIdentityValuationData k) (q : T.ι → Ω) (r : ℕ), T.d = d ∧ 0 < r ∧ adjoin k (totalDegreeEqAeval q) = ⊤ ∧
      (∀ (m : ℕ) (P : T.R), P.IsHomogeneous m → (P ∈ T.I ↔ aeval q P = 0)) ∧ φ ∘ q = g ^ r • T.eNNRealIdentity q ∧
      ∀ s : Ω, s ∈ Submodule.span k (Set.range q) ↔
        ∀ O : ValuationSubring Ω, Over k O → O.valuation s ≤ valueGroupInProof O a ^ r :=
  valuationLeValueGroup_3 φ a ha g hg d hd h

namespace EvenAevalIdentityValuationData
variable (S : EvenAevalIdentityValuationData k) [Algebra k Ω]
theorem powDvdIdeal : S.lamInProof := fun p hp h => absurd (Nat.cast_eq_zero.1 h) hp.ne_zero

theorem elimIdentity_45 {y : S.ι → Ω} (hy : S.GeneralPositionImpl y) (φ : S.detIdentity_2 y →ₐ[k] Ω)
    (hφ : ∀ i, φ ⟨y i, subset_adjoin _ _ ⟨i, rfl⟩⟩ = S.eNNRealIdentity y i) (s : Finset Ω) (hs : ↑s ⊆ (adjoin k (totalDegreeEqAeval y) : Set Ω))
    (hst : ∀ a : S.detIdentity_2 y, (a : Ω) ∈ s → IsAlgebraic (adjoin k (s : Set Ω)) (φ a)) :
    ∃ (Q : Quot S) (q : Q.T.ι → Ω), Q.b = 1 ∧ q ≠ 0 ∧ Q.D ≤ colLeSpan k (Sum.elim y q) ∧ algebraicIndependentEqZero k (s : Set Ω) + 1 = Q.T.n ∧
      algebraicIndependentEqZero k (totalDegreeEqAeval q) + 1 = Q.T.n ∧ ∀ a ∈ totalDegreeEqAeval q, IsAlgebraic (adjoin k (s : Set Ω)) a :=
  ChowForms.elimIdentity_45 S hy φ hφ s hs hst

theorem existsQuotElim [IsAlgClosed Ω] (w : ℕ → S.ι → Ω) (hw : ∀ u, S.subringInProof_3 (w u) ∧ w u ≠ 0 ∧ S.eNNRealIdentity (w (u + 1)) = w u)
    (mvPolynomialInProof_1019 : ∀ (e : ℕ) (P : S.R), P.IsHomogeneous e → P ∉ S.I → CompletionCondition {u | aeval (w u) P = 0})
    (s : Set ℕ) (hs : ¬ CompletionCondition s) (E : ℕ → IntermediateField k Ω) (m β : ℕ)
    (htrImpl : ∀ u ∈ s, algebraicIndependentEqZero (E u) (totalDegreeEqAeval (w u)) = m)
    (hclImpl : ∀ u ∈ s, ∀ a ∈ E u ⊔ adjoin k (totalDegreeEqAeval (w u)), IsAlgebraic (E u) a → a ∈ E u)
    (hb : ∀ u ∈ s, ∀ e, Module.rank (E u) (Submodule.span (E u)
      {a | ∃ P : S.R, P.IsHomogeneous e ∧ a = aeval (w u) P}) ≤ ((β * e + m).choose m : ℕ))
    (hle : ∀ b, CompletionCondition {u | u ∈ s ∧ u + b ∈ s ∧ ¬ E u ≤ E (u + b)}) :
    ∃ (Q : Quot S) (s' : Set ℕ), Q.m = m ∧ s' ⊆ s ∧ ¬ CompletionCondition s' ∧ ∀ u ∈ s', ∃ q : Q.T.ι → Ω, q ≠ 0 ∧
      Q.D ≤ colLeSpan k (Sum.elim (w u) q) ∧ (∀ a ∈ totalDegreeEqAeval q, IsAlgebraic (E u) a) ∧ (S.GeneralPositionImpl (w u) → totalDegreeEqAeval q ⊆ E u) :=
  ChowForms.existsQuotElim S w hw mvPolynomialInProof_1019 s hs E m β htrImpl hclImpl hb hle
end EvenAevalIdentityValuationData

namespace Quot
variable {S : EvenAevalIdentityValuationData k} (Q : Quot S)
theorem finrankEqGenus {x : S.ι → k} (hx : S.OverValuationCondition_2 x) : ∃ (A : Finset (ℕ × (Q.T.ι → k))) (n₀ : ℕ), (∀ p ∈ A, Q.T.OverValuationCondition_2 p.2) ∧
    ∀ n ≥ n₀, ∀ q : Q.T.ι → k, q ≠ 0 → Q.D ≤ colLeSpan k (Sum.elim (S.eNNRealIdentity^[n] x) q) →
      ∃ p ∈ A, ∃ (j : ℕ) (c : k), n = p.1 + Q.b * j ∧ q = c • Q.T.eNNRealIdentity^[j] p.2 :=
  IsOfFinAddOrderSubmoduleCondition.finrankEqGenus Q hx

theorem valuationIdentity_11 : ∃ C : Set (Ideal S.R), C.Finite ∧ ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (q : Q.T.ι → Ω)
    (O : ValuationSubring Ω) (D), colLeSpan k (Sum.elim y q) = Q.D → S.IsPrimeTrdegCondition D → D ∉ C → OverValuationCondition O y D →
    (∃ a ∈ adjoin k (totalDegreeEqAeval q), a ≠ 0 ∧ O.valuation a ≠ 1) →
      ValuationCondition_18 O (S.detIdentity_2 y) (adjoin k (totalDegreeEqAeval q)) ∧ ValuationCondition_18 O (adjoin k (totalDegreeEqAeval q)) (S.detIdentity_2 y) :=
  RingExpCharExpCharTheory.adjoinNeValuation Q

end Quot

end
end ValuationHeightToolkit

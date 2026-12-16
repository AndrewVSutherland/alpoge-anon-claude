import P.TranscendenceValuations.SeparableDerivations.PsiIsTranscendenceBasis
set_option autoImplicit false

noncomputable section
namespace UniformPoints.TowLtSuccSelfTheory.W
open Set UniformBounds
open ValuationHeightToolkit (valueGroupInProof)
open Fintype (card)
open UniformBoundedness.ReductionModP.J (evalInProof)
theorem padicIntIffValuation {α : Type} [Nonempty α] {S : Set α} {s : ℕ} (h : S.encard ≤ s) : ∃ f : Fin s → α, S ⊆ range f := by
  have := (finite_of_encard_le_coe h).fintype
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := S) (β := Fin s) (by
    rw [encard_eq_coe_toFinset_card, Nat.cast_le, toFinset_card] at h
    rwa [Fintype.card_fin])
  exact ⟨Function.extend g Subtype.val fun _ => Classical.arbitrary α, fun a m => ⟨g ⟨a, m⟩, g.injective.extend_apply _ _ _⟩⟩
theorem logPos_2 {κ : Type} [Fintype κ] {N : ℕ} (C : ℕ) (h : card κ ≤ N) (Q : Fin (2 ^ N * C + 1) → κ → Prop) : ∃ f : Fin (C + 1) ↪o Fin (2 ^ N * C + 1), ∀ i j, Q (f i) = Q (f j) := by
  classical
  obtain ⟨y, l⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card Q (n := C) (by
    rw [Fintype.card_fun, Fintype.card_prop, Fintype.card_fin]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right C (Nat.pow_le_pow_right two_pos h)))
  have m := fun i => (Finset.mem_filter.1 (Finset.orderEmbOfCardLe_mem _ (Nat.succ_le_of_lt l) i)).2
  exact ⟨_, fun i j => (m i).trans (m j).symm⟩
variable {k K σ ι β : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype β] {O : ValuationSubring K} {π : K}
theorem specialisesElim (un : IooCarrierCondition O π) {a w : K} (h : O.valuation a < O.valuation w) : O.valuation a ≤ O.valuation (π * w) := by
  have p := zero_le.trans_lt h
  have := un.2.2 (a / w) (by rw [map_div₀]; exact (div_lt_one₀ p).2 h)
  rwa [map_div₀, div_le_iff₀ p, ← map_mul] at this
def idealMvPolynomial_2 (D : σ → Derivation k K K) (x : ι → K) (c m : ℕ) (p : K) (U : β → K) (O : ValuationSubring K) (ρ : ℕ) : Prop :=
  ∃ π, IooCarrierCondition O π ∧ ∀ u : σ → K, (∀ j, u j ∈ O) → O.valuation (p * π ^ ρ) * (ht x O ^ c * O.valuation (evalInProof D u) ^ m) ≤ valueGroupInProof O U
theorem starIdentity {D : σ → Derivation k K K} {x : ι → K} {c m m' : ℕ} {p p' X : K} {U U' : β → K} {v : σ → K} (un : IooCarrierCondition O π) (elimInr_5 : ∀ j, v j ∈ O)
    (valuationBound : ∀ u : σ → K, (∀ j, u j ∈ O) → O.valuation (evalInProof D u) ≤ O.valuation (evalInProof D v)) (e : ht x O = O.valuation X) (up : valueGroupInProof O U ≤ O.valuation (p * (X ^ c * evalInProof D v ^ m))) (r : ℕ)
    (h : idealMvPolynomial_2 D x c m' p' U' O r) (tr : ∀ ρ < r, idealMvPolynomial_2 D x c m p U O ρ → idealMvPolynomial_2 D x c m' p' U' O ρ) :
    ∃ ρ, O.valuation (p' * π ^ ρ * (X ^ c * evalInProof D v ^ m')) ≤ valueGroupInProof O U' ∧ valueGroupInProof O U ≤ O.valuation (p * π ^ ρ * (X ^ c * evalInProof D v ^ m)) := by
  have lo : ∀ ρ, idealMvPolynomial_2 D x c m' p' U' O ρ → O.valuation (p' * π ^ ρ * (X ^ c * evalInProof D v ^ m')) ≤ valueGroupInProof O U' := fun ρ ⟨π', u', q⟩ => by
    have := q v elimInr_5
    simp only [map_mul, map_pow, e, le_antisymm (un.2.2 _ u'.2.1) (u'.2.2 _ un.2.1)] at this ⊢
    exact this
  induction r with
  | zero => exact ⟨0, lo 0 h, by rwa [pow_zero, mul_one]⟩
  | succ r ih =>
    by_cases q : idealMvPolynomial_2 D x c m p U O r
    · exact ih (tr r r.lt_succ_self q) fun ρ l => tr ρ (l.trans r.lt_succ_self)
    obtain ⟨u, valuationSubringInProof_7, l⟩ : ∃ u : σ → K, (∀ j, u j ∈ O) ∧ valueGroupInProof O U < O.valuation (p * π ^ r) * (ht x O ^ c * O.valuation (evalInProof D u) ^ m) := by
      by_contra! n
      exact q ⟨π, un, n⟩
    refine ⟨r + 1, lo _ h, Finset.sup_le fun a _ => (specialisesElim un (w := p * π ^ r * (X ^ c * evalInProof D v ^ m)) ((valuationBound_24 O U a).trans_lt (l.trans_le ?_))).trans_eq (congrArg _ (by ring))⟩
    rw [map_mul _ (p * π ^ r), map_mul _ (X ^ c), map_pow _ X, map_pow _ (evalInProof D v), e]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_left' (valuationBound u valuationSubringInProof_7) m))
end UniformPoints.TowLtSuccSelfTheory.W

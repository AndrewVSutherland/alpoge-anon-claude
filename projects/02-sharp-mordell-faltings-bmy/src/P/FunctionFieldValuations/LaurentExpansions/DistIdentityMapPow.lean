import P.FunctionFieldValuations.LaurentExpansions.Points

noncomputable section
namespace Arithmetic.FunctionFieldValuations.LaurentExpansions
open AlgebraicFunctionFields.V WithZero SmoothCurve SmoothCurve.NodalFamilyLemmas SmoothCurve.FamilyHeightBounds SubringMapsCondition
open scoped Classical

namespace DivSelfLeOneIsEquivValuationTheory
variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosed K] [submoduleInProof_4 K L] (x : valuationSubringInProof K L)

theorem evalIdentity_140 {f : L} (h : x.1 f ≤ 1) (n : ℕ) : x.ev (f ^ n) = x.ev f ^ n := by
  obtain ⟨φ, e⟩ := x.homogeneousSubmoduleEqPow
  exact (e (⟨f, h⟩ ^ n)).symm.trans ((map_pow φ _ n).trans (congrArg (· ^ n) (e ⟨f, h⟩)))

theorem uDistinctMapDivLe {d : Derivation K L L} (d0 : d ≠ 0) {τ u : L} (hτ : x.valuationIdentity τ = 1) (hu : x.valuationIdentity u = 1) :
    x.1 (d τ / d u) ≤ 1 ∧ x.ev (d τ / d u) = x.ev (τ / u) := by
  obtain ⟨u0, euImpl⟩ := uDistinct_3 x hu
  obtain ⟨du, hIsEquivValuationValuationSubring⟩ := isSeparableMapDivNe d0 x hu
  have w1Impl : x.1 (τ / u) ≤ 1 := by
    rw [map_div₀, (uDistinct_3 x hτ).2, euImpl]
    exact div_self_le_one _
  have e : d τ / d u = τ / u + u * (d (τ / u) / d u) := by
    have : d τ = d (τ / u * u) := by rw [div_mul_cancel₀ _ u0]
    rw [this, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_div, mul_div_cancel_right₀ _ du, mul_div_assoc]
  have s : x.1 (u * (d (τ / u) / d u)) < 1 := by
    rw [map_mul]
    refine mul_lt_one_of_lt_of_le ((x.valuationIdentityPos u0).1 (by omega)) ?_
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 du)), hIsEquivValuationValuationSubring]
    exact evalLeAevalIdentity d x w1Impl
  rw [e, x.addIdentity_16 w1Impl s.le, (x.valuationIff_7 s.le).2 s, add_zero]
  exact ⟨x.1.map_add_le w1Impl s.le, rfl⟩

theorem distIdentity_20 {n : ℕ} {A : Fin n → L} {a : Fin n → K} (h : InlConditionLamCondition x.1.valuationSubring A a) {i : Fin n}
    (hi : ∀ i', x.1.valuationSubring.valuation (A i') ≤ x.1.valuationSubring.valuation (A i)) :
    ∃ μ, x.1 (μ * A i) = 1 ∧ ∀ i', x.1 (μ * A i') ≤ 1 ∧ x.ev (μ * A i') = a i' := by
  obtain ⟨a0, μ, hμ⟩ := h
  have q := x.1.isEquiv_valuation_valuationSubring
  have k : ∀ i', x.1 (μ * A i') ≤ 1 ∧ x.ev (μ * A i') = a i' := fun i' =>
    have := q.lt_one_iff_lt_one.2 (hμ i')
    ⟨oneBound_38 x this, x.optionEquivLeftEqAeval this⟩
  obtain ⟨i', h'⟩ := Function.ne_iff.1 a0
  refine ⟨μ, le_antisymm (k i).1 ?_, k⟩
  have : 1 ≤ x.1 (μ * A i') := not_lt.1 fun c => h' ((k i').2.symm.trans ((x.valuationIff_7 c.le).2 c))
  refine this.trans ?_
  rw [map_mul, map_mul]
  exact mul_le_mul' le_rfl ((q _ _).2 (hi i'))

end DivSelfLeOneIsEquivValuationTheory
open DivSelfLeOneIsEquivValuationTheory

theorem distIdentityMapPow (_h : BoundedDegreeValuationSubringData) : LaurentExpansions.DerivationValuationSubringCondition_4 := by
  intro K L _ _ _ _ _ _ Φ d S x τ a b hτ ⟨t0, i₀, j₀, hi, hj, e⟩ aevalMemSubmodule normLeC
  obtain ⟨μ, μ1, hμ⟩ := distIdentity_20 x aevalMemSubmodule hi
  obtain ⟨ν, hNeInProof_2, hν⟩ := distIdentity_20 x normLeC hj
  have d0 : d ≠ 0 := fun c => t0 (by simp [c])
  have hValuePos_28 : ν ≠ 0 := fun c => by simp [c] at hNeInProof_2
  rw [← map_pow, ← map_mul] at e
  have e' := x.1.isEquiv_valuation_valuationSubring.eq_iff.2 e
  have one : x.1 (d τ ^ Φ.k * μ / ν) = 1 := by
    have : x.1 (d τ ^ Φ.k * μ / ν) * x.1 (ν * S.B j₀) = 1 := by
      rw [← map_mul, ← mul_assoc, div_mul_cancel₀ _ hValuePos_28, mul_right_comm, map_mul, ← e', ← map_mul, mul_comm, μ1]
    rwa [hNeInProof_2, mul_one] at this
  refine ⟨x.ev (d τ ^ Φ.k * μ / ν), fun c => ((x.valuationIff_7 one.le).1 c).ne one, ?_⟩
  rintro u β hu ⟨i, a0, mulEqCard⟩
  refine ⟨i, fun j => ⟨_, (mulEqCard j).2, ?_⟩⟩
  obtain ⟨r, erImpl⟩ := uDistinctMapDivLe x d0 hτ hu
  have du := (isSeparableMapDivNe d0 x hu).1
  have p1 : x.1 (d u ^ Φ.k * S.B j / S.A i * (μ * S.A i)) ≤ 1 := by
    rw [map_mul]; exact mul_le_one' (mulEqCard j).1 (hμ i).1
  have p2 : x.1 ((d τ / d u) ^ Φ.k) ≤ 1 := by rw [map_pow]; exact pow_le_one' r _
  rw [← (hν j).2, ← (hμ i).2, ← erImpl, ← evalIdentity_140 x r, ← x.searchProcedureMvPolynomial one.le (hν j).1, ← x.searchProcedureMvPolynomial (mulEqCard j).1 (hμ i).1,
    ← x.searchProcedureMvPolynomial p1 p2]
  congr 1
  rw [div_pow]
  field_simp

end Arithmetic.FunctionFieldValuations.LaurentExpansions

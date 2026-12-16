module
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.LiftCondition
import P.VarietiesOverNumberFields.RegularFunctions.LocalRing

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.LiftCondition_4
open AbcStatement NumberField Height Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl
  Arithmetic.V.SchemeSetting Variety

variable {k : Type} [Field k] [NumberField k] {V : Variety k} {q s : ℕ}

omit [NumberField k] in
theorem fNeZero {D : V.Divisor} {U : V.X.affineOpens} {f : V.K} (hU : ∃ x, x ∈ U.1)
    (hf : D.EqnCondition_3 U f) : f ≠ 0 := by
  obtain ⟨x, hx⟩ := hU
  rintro rfl
  exact (hf x hx).1 (zero_div _)

theorem powMemO_3 {A : V.Divisor} {m : ℕ} {σ : Fin (V.dim + 1) → V.K}
    (hA : A.AlgebraicIndependentDimCondition m σ) (𝒜 : V.Atlas q s) {i : Fin (q + 1)} {a : V.K}
    (ha : A.EqnCondition_3 (𝒜.U i) a) (O : ValuationSubring V.K)
    (hO : ArithmeticCondition_2 O (𝒜.t i)) (l : Fin (V.dim + 1)) : σ l * a ^ m ∈ O := by
  refine hO.fMemO_2 (((𝒜.coordinates i) _).1 fun x hx => ?_)
  have hx0 : A.eqn x ≠ 0 := A.eqnNeZero x
  have hsplit : σ l * a ^ m = σ l * A.eqn x ^ m * (a / A.eqn x) ^ m := by
    rw [div_pow, mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ (pow_ne_zero m hx0)]
  rw [hsplit]
  exact (localRingImpl x).mul_mem (hA.2.2.1 l x) ((localRingImpl x).pow_mem (ha x hx).2.1 m)

theorem algebraicIndependentGtSucc_2 {A : V.Divisor} {m : ℕ} {σ : Fin (V.dim + 1) → V.K}
    (hA : A.AlgebraicIndependentDimCondition m σ) : AlgebraicIndependent ℚ fun l : Fin V.dim => σ l.succ / σ 0 := by
  exact hA.2.2.2.restrictScalars (algebraMap ℚ k).injective

end Arithmetic.CompleteVarieties.LiftCondition_4

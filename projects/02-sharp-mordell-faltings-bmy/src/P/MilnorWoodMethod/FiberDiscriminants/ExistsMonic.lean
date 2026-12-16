import P.MilnorWoodMethod.FiberDiscriminants.EvalIdentity

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : ComputableIrreducibleCondition k d}

theorem BijectiveOfRealCondition.detIdentity_93 (hb : BijectiveOfRealCondition φ b) {h : Fin k → A} (hh : BijectiveOfRealCondition φ h) {M : Matrix (Fin k) (Fin k) ℂ[X]}
    (hM : ∀ a, h a = ∑ a', aeval φ (M a a') * b a') : ∃ c ≠ (0 : ℂ), M.det = C c := by
  obtain ⟨M', hM'⟩ := hh.isUnitEqFinsupp b
  have h1 : M' * M = 1 := by
    ext1 a a'
    refine congrFun (hb.matrixIdentity_162 (q := (M' * M) a) (q' := (1 : Matrix (Fin k) (Fin k) ℂ[X]) a) ?_) a'
    have h2 : ∑ l, aeval φ ((1 : Matrix (Fin k) (Fin k) ℂ[X]) a l) * b l = b a := by
      simp [Matrix.one_apply, apply_ite (aeval φ)]
    rw [h2, hM' a]
    simp only [hM, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  obtain ⟨c, hc, e⟩ := Polynomial.isUnit_iff.1 (Matrix.isUnit_det_of_left_inverse h1)
  exact ⟨c, hc.ne_zero, e.symm⟩

theorem IsAlgClosedCondition.ofApplyEqRange (hF : SubalgebraCoeffConditionCondition) (hA : OrderEncardCondition A γ) (hk : 0 < k) (hφ : CoeffCondition_2 k φ.1)
    (hf : CoeffCondition_2 (k + 1) f.1) {D : ℂ[X]} (hD : IsAlgClosedCondition k φ D) (hb : BijectiveOfRealCondition φ b) :
    ∃ c ≠ (0 : ℂ), ∀ T, (pts φ T).ncard = k → cardEqT φ b T = c * D.eval T := by
  obtain ⟨b₀, c, hb₀, hc, logHeightLeFinrank⟩ := hD
  obtain ⟨M, hM⟩ := hb₀.isUnitEqFinsupp b
  obtain ⟨c', hc', hdetImpl⟩ := hb₀.detIdentity_93 hb hM
  obtain ⟨G, hG⟩ := hb₀.evalIdentity_265 hk
  obtain rfl : G = C c * D := pEqQ_5 <| by
    filter_upwards [logHeightLeFinrank, ptsEqK hF hA hk hφ hf] with T h₁ h₂
    rw [← hG T h₂, h₁, eval_C_mul]
  refine ⟨c' ^ 2 * c, mul_ne_zero (pow_ne_zero _ hc') hc, fun T hT => ?_⟩
  rw [detIdentity_15 (finite_of_ncard_ne_zero (by omega)) hM, hG T hT, hdetImpl, eval_C, eval_C_mul, mul_assoc]

theorem existsMonic (hF : SubalgebraCoeffConditionCondition) (hA : OrderEncardCondition A γ) (hk : 0 < k) (hφ : CoeffCondition_2 k φ.1)
    (hf : CoeffCondition_2 (k + 1) f.1) : ∃! D : ℂ[X], D.Monic ∧ IsAlgClosedCondition k φ D := by
  obtain ⟨b, hb⟩ := (hF A γ k φ f hA hk hφ hf).1
  have logHeightLeFinrank := ptsEqK hF hA hk hφ hf
  refine existsUnique_of_exists_of_unique ?_ fun D D' ⟨hm, hD⟩ ⟨hm', hD'⟩ => ?_
  · obtain ⟨G, hG⟩ := hb.evalIdentity_265 hk
    obtain ⟨T, hT⟩ := logHeightLeFinrank.exists
    have hG0Impl : G ≠ 0 := fun e => hb.valueNeZero_71 hk hT (by rw [hG T hT, e, eval_zero])
    have hc := leadingCoeff_ne_zero.2 hG0Impl
    refine ⟨_, monic_mul_leadingCoeff_inv hG0Impl, b, G.leadingCoeff, hb, hc, logHeightLeFinrank.mono fun T hT => ?_⟩
    rw [hG T hT, eval_mul, eval_C, mul_left_comm, mul_inv_cancel₀ hc, mul_one]
  · obtain ⟨c, hc, h⟩ := hD.ofApplyEqRange hF hA hk hφ hf hb
    obtain ⟨c', -, h'⟩ := hD'.ofApplyEqRange hF hA hk hφ hf hb
    have e : C c * D = C c' * D' := pEqQ_5 <| logHeightLeFinrank.mono fun T hT => by
      rw [eval_C_mul, eval_C_mul, ← h T hT, h' T hT]
    obtain rfl : c = c' := by simpa [hm.leadingCoeff, hm'.leadingCoeff] using congrArg leadingCoeff e
    exact mul_left_cancel₀ (C_ne_zero.2 hc) e

end Arithmetic.MilnorWood.PointedCurveAlgebra

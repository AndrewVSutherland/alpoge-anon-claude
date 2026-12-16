import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition
import P.CurvesOverFunctionFields.RepartitionDuality.XEqRange

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

namespace HahnSeriesLaurentSeriesTheory.CoeRestrictApplyBasisFunReprTheory

open HahnSeriesLaurentSeriesTheory.CoeffMulSingleSingleZpowTheory

variable {k F : Type} [Field k] [Field F] [Algebra k F] (P : PlaceImpl k F)

private theorem cardEqPow {c : k} {x : F} (hx : x ∈ P.R) : c • x ∈ P.R := by
  rw [Algebra.smul_def]
  exact mul_mem (P.hAlgebraMapMemR c) hx

private noncomputable def toFunCoeff_5 (φ : F →ₐ[k] LaurentSeries k) (i : ℤ) : F →ₗ[k] k where
  toFun x := (φ x).coeff i
  map_add' x y := by rw [map_add, HahnSeries.coeff_add]
  map_smul' c x := by rw [coeffIdentity_74, RingHom.id_apply, smul_eq_mul]

private theorem rangeIdentity_23 (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    (Ψ : F →ₗ[k] F) (M : ℕ) (hkerImpl : ∀ r ∈ P.R, Ψ (z ^ M * r) = 0) {w : F} (hw : w ∈ P.R) :
    Ψ w = ∑ j ∈ Finset.range M, (φ w).coeff j • Ψ (z ^ j) := by
  obtain ⟨r, hr, he⟩ := xEqRange P φ hz hR hw M
  conv_lhs => rw [he]
  rw [map_add, hkerImpl r hr, add_zero, map_sum]
  simp only [map_smul]

theorem rangeIdentity_124 (hT : SubmoduleFiniteDimensionalCondition_2) (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    (Ψ : F →ₗ[k] F) (M : ℕ) (himgImpl : ∀ v, Ψ v ∈ P.R) (hkerImpl : ∀ r ∈ P.R, Ψ (z ^ M * r) = 0) :
    FiniteDimensionalLinearMapCondition Ψ ∧ linearMapTrace_2 Ψ = ∑ i ∈ Finset.range M, (φ (Ψ (z ^ i))).coeff i := by
  let v : Fin M → F := fun i => Ψ (z ^ (i : ℕ))
  let W : Submodule k F := Submodule.span k (Set.range v)
  have extInProof_6 : ∀ w ∈ W, w ∈ P.R := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact himgImpl _
    | zero => exact P.R.zero_mem
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul c x _ hx => exact cardEqPow P hx
  have hmemW : ∀ w ∈ P.R, Ψ w ∈ W := by
    intro w hw
    rw [rangeIdentity_23 P φ hz hR Ψ M hkerImpl hw, Finset.sum_range]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hinv : ∀ w ∈ W, Ψ w ∈ W := fun w hw => hmemW w (extInProof_6 w hw)
  have hfin : FiniteDimensional k W := FiniteDimensional.span_of_finite k (Set.finite_range v)
  have hpowImpl : ∀ u, (Ψ ^ 2) u ∈ W := by
    intro u
    rw [pow_two, Module.End.mul_apply]
    exact hmemW _ (himgImpl u)
  obtain ⟨hfp, htrImpl⟩ := hT k F Ψ W 2 hinv hfin hpowImpl
  refine ⟨hfp, ?_⟩
  rw [htrImpl]
  let ρ : W →ₗ[k] (Fin M → k) := LinearMap.pi fun i => (toFunCoeff_5 φ (i : ℕ)).comp W.subtype
  let τ : (Fin M → k) →ₗ[k] W :=
    Fintype.linearCombination k (fun i : Fin M => (⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ : W))
  have hfac : Ψ.restrict hinv = τ ∘ₗ ρ := by
    ext w
    simp only [LinearMap.coe_restrict_apply, LinearMap.comp_apply, τ, ρ,
      Fintype.linearCombination_apply, Submodule.coe_sum, Submodule.coe_smul, LinearMap.pi_apply,
      Submodule.coe_subtype]
    rw [rangeIdentity_23 P φ hz hR Ψ M hkerImpl (extInProof_6 w w.2), Finset.sum_range]
    rfl
  rw [hfac, LinearMap.trace_comp_comm', LinearMap.trace_eq_matrix_trace k (Pi.basisFun k (Fin M)),
    Matrix.trace, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
  simp only [LinearMap.comp_apply, τ, ρ, Fintype.linearCombination_apply_single,
    LinearMap.pi_apply, Submodule.coe_subtype, one_smul]
  rfl

theorem rangeIdentity_128 (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    (X Y : F →ₗ[k] F) (c M : ℕ) (hcM : c ≤ M)
    (hX : ∀ j : ℕ, X (z ^ j) ∈ P.R) (hY : ∀ j : ℕ, Y (z ^ j) ∈ P.R)
    (hY0Impl : ∀ r ∈ P.R, Y (z ^ c * r) = 0)
    (hClosedBallMembership : ∀ r ∈ P.R, ∀ i : ℕ, i < c → (φ (X (z ^ M * r))).coeff i = 0) :
    ∑ i ∈ Finset.range M, (φ (X (Y (z ^ i)))).coeff i =
      ∑ i ∈ Finset.range M, (φ (Y (X (z ^ i)))).coeff i := by
  have hMultiplicativeIdentity : ∀ m : ℕ, z ^ m ∈ P.R := fun m =>
    (hR _).2 fun i hi => by rw [coeffIdentity_131 φ hz, ite_eq_right_iff.2 fun h => by omega]
  have hright : ∀ i : ℕ, (φ (Y (X (z ^ i)))).coeff i =
      ∑ j ∈ Finset.range c, (φ (X (z ^ i))).coeff j * (φ (Y (z ^ j))).coeff i := by
    intro i
    obtain ⟨r, hr, he⟩ := xEqRange P φ hz hR (hX i) c
    conv_lhs => rw [he]
    rw [map_add, hY0Impl r hr, add_zero, map_sum, map_sum, HahnSeries.coeff_sum]
    simp only [map_smul, coeffIdentity_74]
  have hleft : ∀ i : ℕ, i < c → (φ (X (Y (z ^ i)))).coeff i =
      ∑ j ∈ Finset.range M, (φ (Y (z ^ i))).coeff j * (φ (X (z ^ j))).coeff i := by
    intro i hi
    obtain ⟨r, hr, he⟩ := xEqRange P φ hz hR (hY i) M
    conv_lhs => rw [he]
    rw [map_add, map_add, HahnSeries.coeff_add, hClosedBallMembership r hr i hi, add_zero, map_sum, map_sum,
      HahnSeries.coeff_sum]
    simp only [map_smul, coeffIdentity_74]
  have hzeroImpl : ∀ i ∈ Finset.Ico c M, (φ (X (Y (z ^ i)))).coeff i = 0 := by
    intro i hi
    have hci : c ≤ i := (Finset.mem_Ico.1 hi).1
    have : z ^ i = z ^ c * z ^ (i - c) := by rw [← pow_add, Nat.add_sub_cancel' hci]
    rw [this, hY0Impl _ (hMultiplicativeIdentity _), map_zero, map_zero, HahnSeries.coeff_zero]
  rw [← Finset.sum_range_add_sum_Ico _ hcM, Finset.sum_eq_zero hzeroImpl, add_zero,
    Finset.sum_congr rfl fun i hi => hleft i (Finset.mem_range.1 hi),
    Finset.sum_congr rfl fun i _ => hright i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

end HahnSeriesLaurentSeriesTheory.CoeRestrictApplyBasisFunReprTheory

end Arithmetic.FunctionFieldCurves

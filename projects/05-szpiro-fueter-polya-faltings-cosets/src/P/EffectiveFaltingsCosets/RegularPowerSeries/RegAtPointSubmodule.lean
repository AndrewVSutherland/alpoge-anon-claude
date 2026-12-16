module
public import P.EffectiveFaltingsCosets.RegularPowerSeries.EvalGt

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {carrierInProof_17 : Type} {ρ : carrierInProof_17 → MvPolynomial (Fin (r + 1)) k}
  (ω : MvPolynomialHomogeneousIsData_2 ρ) (o : Fin (r + 1)) {ι F : Type} [Fintype ι] [Field F]
  [Algebra k F] {T : Finset ι} {mvPolynomialInProof_19 : ι → MvPolynomial ι ℤ} {x : ι → F}
  (hx : Arithmetic.V.EffectiveForm.AevalPderivCondition T mvPolynomialInProof_19 x)
  {w : ι → MvPowerSeries T F} (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
  (hwTImpl : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
  (hw : ∀ i ∉ T, aeval w (mvPolynomialInProof_19 i) = 0) (pointSubmodule : Fin (r + 1) → ι)
include hx hw0 hwTImpl hw

omit [Fintype ι] hx hw0 hwTImpl hw in
private theorem regAtGtPointSubmodule (p : MvPolynomial (Fin (r + 1)) k) :
    RegAt x w (aeval (fun l => w (pointSubmodule l)) p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply k F (MvPowerSeries T F)]
    exact regAtAlgebraMap _
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p l hp =>
    simpa only [map_mul, MvPolynomial.aeval_X] using hp.mul (regAt (pointSubmodule l))

theorem regAtPointSubmodule (a : Fin ω.g) (t : T) :
    RegAt x w (mvPowerSeries_9 ω o w pointSubmodule a t) := by
  rw [← regAtIff]
  refine Subalgebra.sum_mem _ fun l _ => Subalgebra.mul_mem _ ?_ ?_
  · exact regAtGtPointSubmodule (x := x) (w := w) pointSubmodule _
  · exact RegAt.evalGt_2 hx hw0 hwTImpl hw (regAt (pointSubmodule l)) t

theorem regAtPointSubmodule_3 {n : ℕ} (ν : Fin n ≃ T) (I : Fin n → Fin ω.g) :
    RegAt x w (mvPowerSeries_12 ω o w pointSubmodule ν I) := by
  let M : Matrix (Fin n) (Fin n) (subalgebraMvPowerSeries x w) := Matrix.of fun i j =>
    ⟨mvPowerSeries_9 ω o w pointSubmodule (I i) (ν j), regAtPointSubmodule ω o hx hw0 hwTImpl hw pointSubmodule (I i) (ν j)⟩
  have h : mvPowerSeries_12 ω o w pointSubmodule ν I = (subalgebraMvPowerSeries x w).val M.det := by
    rw [AlgHom.map_det]
    rfl
  rw [h, ← regAtIff]
  exact SetLike.coe_mem _

theorem regAtPointSubmodule_2 {n : ℕ} (ν : Fin n ≃ T) (I₀ I : Fin n → Fin ω.g)
    (h₀ : MvPowerSeries.constantCoeff (mvPowerSeries_12 ω o w pointSubmodule ν I₀) ≠ 0) :
    RegAt x w (mvPowerSeries_14 ω o w pointSubmodule ν I₀ I) :=
  (regAtPointSubmodule_3 ω o hx hw0 hwTImpl hw pointSubmodule ν I).mul
    ((regAtPointSubmodule_3 ω o hx hw0 hwTImpl hw pointSubmodule ν I₀).fderivIdentity hw0 h₀)

end Corollaries.GeneratedCotangent

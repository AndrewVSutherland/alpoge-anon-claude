module
public import P.EffectiveFaltingsCosets.RegularPowerSeries.RegAtPointSubmodule
public import P.EffectiveFaltingsCosets.RegularPowerSeries.DerivationEqMvPowerSeries

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open MvPolynomial

variable {ι F : Type} [Fintype ι] [Field F] {T : Finset ι}
  {mvPolynomialInProof_19 : ι → MvPolynomial ι ℤ} {x : ι → F} {w : ι → MvPowerSeries T F} {r d : ℕ}
variable {k : Type} [Field k] [Algebra k F] {carrierInProof_17 : Type} {ρ : carrierInProof_17 → MvPolynomial (Fin (r + 1)) k}

omit [Fintype ι] in
private theorem aevalIdentity_665 (pointSubmodule : Fin (r + 1) → ι)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : subalgebraMvPowerSeries x w →ₐ[F] intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule) (p : MvPolynomial (Fin (r + 1)) k) :
    aeval (fun l => ψ ⟨w (pointSubmodule l), regAt (pointSubmodule l)⟩)
        (map (algebraMap k (AlgebraicClosure F)) p) =
      ψ ⟨aeval (fun l => w (pointSubmodule l)) p, regAtGtCoord pointSubmodule p⟩ := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hc : (⟨aeval (fun l => w (pointSubmodule l)) (C c), regAtGtCoord pointSubmodule (C c)⟩ :
        subalgebraMvPowerSeries x w) = algebraMap F (subalgebraMvPowerSeries x w) (algebraMap k F c) := by
      apply Subtype.ext
      simp [IsScalarTower.algebraMap_apply k F (MvPowerSeries T F)]
    rw [hc, AlgHom.commutes, map_C, aeval_C,
      IsScalarTower.algebraMap_apply k F (AlgebraicClosure F),
      ← IsScalarTower.algebraMap_apply F (AlgebraicClosure F) (intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule)]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← map_add]
    congr 1
    exact Subtype.ext (map_add _ _ _).symm
  | mul_X p n hp =>
    rw [map_mul, map_mul, hp, map_X, aeval_X, ← map_mul]
    congr 1
    apply Subtype.ext
    simp

theorem liftKaehlerDifferentialEqPoint (ω : MvPolynomialHomogeneousIsData_2 ρ) (o : Fin (r + 1))
    (hx : Arithmetic.V.EffectiveForm.AevalPderivCondition T mvPolynomialInProof_19 x) (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (hwTImpl : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (mvPolynomialInProof_19 i) = 0) (pointSubmodule : Fin (r + 1) → ι)
    (cUImpl : Fin d → T → MvPowerSeries T F) (hcU : ∀ j t, RegAt x w (cUImpl j t))
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : subalgebraMvPowerSeries x w →ₐ[F] intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule)
    (Θ : Fin d → Derivation (AlgebraicClosure F) (intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule) (intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule))
    (hΘ : ∀ j f, Θ j (ψ f) = ψ ⟨∑ t, cUImpl j t * MvPowerSeries.pderiv t (f : MvPowerSeries T F),
      regAt_2 (hcU j) fun t =>
        (regAtIff.mp f.2).evalGt_2 hx hw0 hwTImpl hw t⟩)
    (j : Fin d) (a : Fin ω.g) :
    (Θ j).liftKaehlerDifferential (∑ l, aeval (fun l => ψ ⟨w (pointSubmodule l), regAt (pointSubmodule l)⟩)
      (map (algebraMap k (AlgebraicClosure F)) (ω.c a o l)) •
        KaehlerDifferential.D (AlgebraicClosure F) (intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule)
          (ψ ⟨w (pointSubmodule l), regAt (pointSubmodule l)⟩)) =
      ψ ⟨∑ t, cUImpl j t * mvPowerSeries_9 ω o w pointSubmodule a t,
        regAt_2 (hcU j) fun t => regAtPointSubmodule ω o hx hw0 hwTImpl hw pointSubmodule a t⟩ := by
  simp_rw [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, aevalIdentity_665 pointSubmodule Φ ψ,
    hΘ, smul_eq_mul, ← map_mul, ← map_sum]
  congr 1
  apply Subtype.ext
  simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, mvPowerSeries_9, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l _ => ?_
  ring

end Corollaries.GeneratedCotangent

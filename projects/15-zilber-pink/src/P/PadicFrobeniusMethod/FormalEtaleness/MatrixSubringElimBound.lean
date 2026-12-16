import P.PadicFrobeniusMethod.FormalEtaleness.PullBindCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.FormalEtaleness.IsUnitPos
import P.PadicFrobeniusMethod.FormalEtaleness.MvPowerSeriesConstantCoeff
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MatrixSubring7
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups
open Matrix PureShimura.L
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {R : Type} [CommRing R]
open Decompositions (ProjectiveVarietiesCondition diagonalFMembershipDiagonal StdIsUnitSepKaData subringPadicAlgCl)
open IsLocalRing
variable {Λ : LtImpl l} {ν μ : Fin l → ℤ}
theorem Std.matrixSubring_12 (σ : Std H) : PureShimuraBounds.Y.matrixInProof_7 ((PureShimuraBounds.Y.subringInProof_5 n).depGt ((PureShimuraBounds.Y.subringInProof_5 l).depGt (PureShimuraBounds.Y.subringInProof_5 H))) (PureShimuraBounds.Y.mvPolynomialInProof_3 1) PureShimuraBounds.Y.subringInProof_5 fun c => 0 < c ∧ ∀ (R : Type) [CommRing R], IsUnit (c.factorial : R) → StdIsUnitSepData H R ∧ StdIsUnitSepKaData H R ∧ subalgebraInProof_8 H R ∧ PullBindCondition H R :=
  PureShimuraBounds.EffectiveWitnesses.natDegreeNeEval_2 1 σ.existsIsUnitFactorial_2 fun _ => PureShimuraBounds.EffectiveWitnesses.subringSubalgebra_3 σ.existsIsUnitFactorial_2 (PureShimuraBounds.subalgebraInProof_2.isUnitPos σ)
section
variable {p : ℕ} [IsLocalRing R] {φ : R →+* R} (w : IsLocalRingPrimeRegEqLocusData p φ)
include w
end
theorem matrixSubringElimBound_2 (elimBound : PadicFrobenius.SubringCountableCondition) : PadicEtaleCharts.MvPolynomialTopCondition_103 := fun s => by
  obtain ⟨c, c0, hc⟩ := s.hH.1.matrixSubring_12
  refine (sourceInProof_2.matrixSubring_9 elimBound s c).instMaxInProof fun _ h => ⟨h.1, fun p e a b N => ?_⟩
  obtain ⟨hp, -, P, M, L, -, co, -⟩ := h.2 p e a b
  subst a
  have w := elimBoundIdeal elimBound e
  have γ := (hc e.W (w.mvPolynomialIdentity (w.hp.coprime_factorial_of_lt hp))).1
  have m1 : ∀ i, -1 ≤ e.H.wt i ⬝ᵥ e.μ ∧ e.H.wt i ⬝ᵥ e.μ ≤ 1 := fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; omega
  refine ⟨fun Γ u1 primrecGtUnpair => ?_, submoduleZModEqAlg ⟨fun x x' => ∃ g : FlipCondition e.s.N e.W, IsUnit g ∧ x = g * x', fun x => ⟨1, isUnit_one, (one_mul x).symm⟩,
    fun ⟨_, ⟨g, rfl⟩, b⟩ => ⟨_, g⁻¹.isUnit, by rw [b, Units.inv_mul_cancel_left]⟩, fun ⟨_, a, b⟩ ⟨_, d, f⟩ => ⟨_, a.mul d, by rw [b, f, mul_assoc]⟩⟩
    ((Set.finite_Icc (fun _ => -(N : ℤ)) fun _ => N).image2 (fun ν (A : _ → _ → Fin (p ^ (4 * N + 1))) =>
      PadicEtaleCharts.sumSubDistribSubEqAddNegGt p e.H e.μ N ν e.W * of fun a b => ((A a b : ℕ) : e.W)) Set.finite_univ) ?_⟩
  swap
  · rintro _ ⟨ν, g, ⟨g1, g2⟩, b, rfl⟩
    choose z z1Impl y z2Impl using fun a b => w.zMod_3 (4 * N + 1) (g a b) ((sub_eq_zero.2 (congrFun₂ g2 a b)).symm ▸ dvd_zero _ : _ ∣ g.map e.toRingHomSubtype a b - g a b)
    obtain ⟨g', -, -, continuousLinearMapInProof⟩ := γ.mulEqOne g1
    have valuationLePow : ∀ k, |ν k| ≤ N := fun k => by obtain ⟨i, f⟩ := γ.hasFDerivAtIdentity.base.1 k; simpa [f] using b i
    obtain ⟨D, hD⟩ : ∃ D, D * PadicEtaleCharts.sumSubDistribSubEqAddNegGt p e.H e.μ N ν e.W = (p : e.W) ^ (4 * N) • 1 :=
      ⟨diagonal fun i => (p : e.W) ^ (4 * N - (2 * N - e.H.wt i ⬝ᵥ (ν + (N : ℤ) • e.μ)).toNat), by
        rw [PadicEtaleCharts.sumSubDistribSubEqAddNegGt, diagonal_mul_diagonal, smul_one_eq_diagonal]
        refine congrArg _ (funext fun i => pow_sub_mul_pow _ (Int.toNat_le.2 ?_))
        have := abs_le.1 (b i); have := m1 i
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; push_cast; nlinarith⟩
    obtain ⟨v, hvImpl⟩ := (isUnit_iff_isUnit_det (1 - (p : e.W) • (PadicEtaleCharts.sumSubDistribSubEqAddNegGt p e.H e.μ N ν e.W * of y * g' * D))).2 (isUnit_of_map_unit (residue _) _ (by
      rw [RingHom.map_det, map_sub, map_one, show (residue e.W).mapMatrix (_ • _) = 0 from Matrix.ext fun _ _ => w.finrankBound.2 (dvd_mul_right _ _),
        sub_zero, det_one]
      exact isUnit_one))
    refine ⟨_, ⟨ν, ⟨fun k => (abs_le.1 (valuationLePow k)).1, fun k => (abs_le.1 (valuationLePow k)).2⟩, fun a b => ⟨z a b, z1Impl a b⟩, trivial, rfl⟩, _, v⁻¹.isUnit,
      (Units.eq_inv_mul_iff_mul_eq v).2 ?_⟩
    rw [hvImpl, sub_mul, one_mul, smul_mul_assoc, mul_assoc _ D, ← mul_assoc D, hD, smul_mul_assoc, one_mul, mul_smul_comm, mul_assoc _ g', continuousLinearMapInProof, mul_one,
      smul_smul, ← pow_succ', ← mul_smul_comm, ← mul_sub]
    exact congrArg _ (Matrix.ext fun a b => sub_eq_iff_eq_add.2 (sub_eq_iff_eq_add'.1 (z2Impl a b)))
  exact co e.W (.id _) e.toRingHomSubtype N Γ 1 P M L u1 fun a b => by
    have := Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ (Nat.le_succ _)) (primrecGtUnpair a b)
    first | rwa [one_mul] | (rw [one_mul, ← neg_sub]; exact neg_mem this)
end PureShimura.ChevalleyGroups

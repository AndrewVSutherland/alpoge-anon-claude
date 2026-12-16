import P.PadicFrobeniusMethod.PadicCompleteAlgebras.IsRegularDetCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MatrixSubring
import P.PadicFrobeniusMethod.EffectiveSizeLevels.ExponentiationThreshold
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.ToIsHausdorffIsRegularTheory
open Matrix PadicFrobenius PadicFrobenius.FrobeniusMatrices adjoinFiniteDimensional
open Ideal (mem_span_singleton mem_span_singleton_self)
open Ideal.Quotient (mk)
variable {p : ℕ} {R S A B W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] {m : ℕ} {U V T : PadEtaleLamMvPolynomialMvPowerData p W m}
  {β : A →+* B}
def MvPolynomialTopCondition_182 : Prop := SubalgebraPrimeCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 2)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun p _ _ H μ _ _ => ∀ (A : Type) [CommRing A], IsRegularIsAdicCompleteCondition p A → PadicFrobenius.FrobeniusMatrices.TwoFamGenSymData H μ A ∧ ∀ (σ : A →+* A) N, ∀ x ∈ PeriodPairMatrixPrimData p H μ σ N,
  AddSubgroupMonoEqZeroOfNegEqZeroOf H μ x ∧ ∀ (B : Type) [CommRing B] (j : A →+* B), IsRegular (p : B) → IsRegular (x.map j).det
theorem matrixSubringInstMax_4 : MvPolynomialTopCondition_182 := fun _ _ H s => (matrixSubring_2 s).instMaxInProof fun c g => ⟨g.1, fun _ p μ hp l w A _ pa => by
  have G := (g.2 p μ hp l w).2 A _ pa.2 (mem_span_singleton_self _)
  have γ : ChevalleyGroups.TwoFamGenSymData H A := ⟨isUnit_of_mul_isUnit_left (y := 3) (by norm_num; exact G.powEqDet),
    isUnit_of_mul_isUnit_left (y := 2) (by norm_num; exact G.powEqDet), G.k, fun i hi => by
      have := congrArg (Int.castRingHom A).mapMatrix (s.expIdentity i hi)
      rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from ChevalleyGroups.derivativeEqCoeff i] at this
      rw [ChevalleyGroups.derivativeEqCoeff]; exact this⟩
  refine ⟨G, ?_⟩
  rintro σ N _ ⟨ν, k, ⟨h, -⟩, -, rfl⟩
  refine ⟨mulEqSubmodule (diagonalInProof _) (valuationSubringValuation fun i j => not_imp_comm.1 ((γ.submoduleBound_2 h).2 i j)), fun B _ j r => ?_⟩
  rw [Matrix.map_mul, det_mul, diagonalMapMapZeroEq, sumSubDistribSubEqAddNegGt, det_diagonal, Finset.prod_pow_eq_pow_sum]
  exact (r.pow _).mul (isUnitDet ((γ.lieInProof_4 h).1.map j.mapMatrix)).isRegular⟩
end PureShimura.PadicEtaleCharts.ToIsHausdorffIsRegularTheory

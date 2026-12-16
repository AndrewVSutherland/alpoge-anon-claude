import P.ResidueGeometry.WittLinearExtensions.LamSubmoduleCondition2
import P.ResidueGeometry.WittLinearExtensions.LamSubmoduleSubfield

open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

namespace LamGamCondition_3
open ResidueGeometry

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {U : Set ℝ}
  {lam : ℝ≥0}

omit [NeZero p] in
theorem matrixConditionGam_2 (ok : SubringLamCondition p (gam U) lam) (m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ) :
    IsPolarToInvariants (S.wittVectorLow (gam U) lam ι (aevalIdentity_2 (basisVec l : VectorModPow p m))) ∧
      RenamingDisjointCondition {elimBind p m ι l} (S.wittVectorLow (gam U) lam ι (aevalIdentity_2 (basisVec l : VectorModPow p m))) := by
  have e : aevalIdentity_2 (basisVec l : VectorModPow p m) = PrimePowerModules.isHomogeneousMemAlgebraMap (basisVec l) (m + 1) := by simp [aevalIdentity_2, PrimePowerModules.isHomogeneousMemAlgebraMap]
  have eqvRefl := S.eqvReflSubmoduleMatrix ok.pf (le_refl (m + 1))
  rw [e, S.lamEqWittVector (submoduleFgSpanSingleton _ _), S.wittVectorEqAdd ok.pf submoduleSubfield_7 le_rfl]
  exact ⟨eqvRefl.isCentered _ submoduleZModSubmoduleSubfield,
    (eqvRefl.eqv.aevalEqU (submoduleZModSubmoduleSubfield (ι := ι) (l := l))).renamingZIdentity (dependsOnSubmoduleSubfield (Finset.mem_singleton_self _))⟩

theorem matrixConditionGam (hU : IsOpen U) (hI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam) (m : ℕ) (ι : ℕ ↪ ℕ)
    (l : ℕ) : IsPolarToInvariants (S.wittVectorLow (gam U) lam ι (hyp (1 : stableGLModPow p m) l)) ∧
      RenamingDisjointCondition {elimBind p m ι l} (S.wittVectorLow (gam U) lam ι (hyp (1 : stableGLModPow p m) l)) :=
  ⟨(S.lamRangeImage ok (.inr (filterUpwardsEventuallyNeAtTop 1 l))).1, (lamSubmoduleSubfield p W D S U lam m ι l hU hI ok).2⟩

omit [NeZero p] in
theorem topHd {I I' : Finset MixedAlphabetIndex} (hd : Disjoint I I') (N : MatrixZModCondition W.M) (hu : RenamingDisjointCondition I N.up)
    (hd' : RenamingDisjointCondition I N.totalDegreeIffEval) {z : W.M.F} (hz : IsPolarToInvariants z) (on : RenamingDisjointCondition I' z) : L2Filtration.PairingsCancelOnSteps N.up N.totalDegreeIffEval z := by
  rw [N.topInProof.sEqStep, matrixEqZero_6 hd.symm hz on hu, matrixEqZero_6 hd.symm hz on hd', add_zero]

end LamGamCondition_3

open ResidueGeometry LamGamCondition_3 in
theorem lamHu : LamGamCondition_3 := by
  intro p _ _ W _ D S U lam m hU hI ok o _ ι N N' hu hd hu' hd'
  have ne : Disjoint ({elimBind p m ι 1} : Finset MixedAlphabetIndex) {elimBind p o ι 0} := by
    refine Finset.disjoint_singleton.2 fun e => ?_
    have := ι.injective (congrArg Prod.snd e)
    exact one_ne_zero this
  have bu := matrixConditionGam_2 S ok m ι 1
  have valuationLePow := matrixConditionGam S hU hI ok m ι 1
  have hTransLeIdentity_3 := matrixConditionGam_2 S ok o ι 0
  have sumGtNorm := matrixConditionGam S hU hI ok o ι 0
  rw [← hu, ← hd] at *
  rw [← hu', ← hd'] at *
  refine ⟨fun b => ?_, fun i j => ?_⟩
  · cases b
    exacts [N'.topInProof, N.topInProof]
  · cases i <;> cases j <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨N'.topInProof.constSmul, N'.topInProof.constSmulConst⟩
    · exact ⟨topHd ne.symm N' hTransLeIdentity_3.2 sumGtNorm.2 bu.1 bu.2, topHd ne.symm N' hTransLeIdentity_3.2 sumGtNorm.2 valuationLePow.1 valuationLePow.2⟩
    · exact ⟨topHd ne N bu.2 valuationLePow.2 hTransLeIdentity_3.1 hTransLeIdentity_3.2, topHd ne N bu.2 valuationLePow.2 sumGtNorm.1 sumGtNorm.2⟩
    · exact ⟨N.topInProof.constSmul, N.topInProof.constSmulConst⟩

end Arithmetic.AllDegreesForm.ModFibreTransportBotData

import P.SmallPlaneModels.PlaneModelReduction.OverModel

noncomputable section
namespace ExplicitBounds.PlaneModelReduction
open Arithmetic Arithmetic.PlaneModel
open NumberField Polynomial IntermediateField Module WithZero Arithmetic.D

variable {R : Type} [CommRing R]

def leftMulMatrixAdjoinRoot (g A : R[X][X]) (hg : g.Monic) : R[X][X] :=
  (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hg).basis (AdjoinRoot.mk g A)).charpoly

theorem monicInProof_10 (g A : R[X][X]) (hg : g.Monic) : (leftMulMatrixAdjoinRoot g A hg).Monic := by
  exact Matrix.charpoly_monic _

theorem natDegreeIdentity_4 [Nontrivial R] (g A : R[X][X]) (hg : g.Monic) :
    (leftMulMatrixAdjoinRoot g A hg).natDegree = g.natDegree := by
  rw [leftMulMatrixAdjoinRoot, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rfl

theorem evalEqZero_48 {S : Type} [CommRing S] (g A : R[X][X]) (hg : g.Monic)
    (ψ : R →+* S) (t y : S) (hy : g.eval₂ (eval₂RingHom ψ t) y = 0) :
    (leftMulMatrixAdjoinRoot g A hg).eval₂ (eval₂RingHom ψ t) (A.eval₂ (eval₂RingHom ψ t) y) = 0 := by
  set φ : AdjoinRoot g →+* S := AdjoinRoot.lift (eval₂RingHom ψ t) y hy
  have hφ : φ.comp (algebraMap R[X] (AdjoinRoot g)) = eval₂RingHom ψ t :=
    AdjoinRoot.lift_comp_of hy
  have hzeroImpl : aeval (AdjoinRoot.mk g A) (leftMulMatrixAdjoinRoot g A hg) = 0 := by
    apply (injective_iff_map_eq_zero
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hg).basis)).mp
      (Algebra.leftMulMatrix_injective _)
    rw [← Polynomial.aeval_algHom_apply, leftMulMatrixAdjoinRoot, Matrix.aeval_self_charpoly]
  have h := congrArg φ hzeroImpl
  rw [aeval_def, Polynomial.hom_eval₂, hφ, map_zero] at h
  simpa [φ, AdjoinRoot.lift_mk] using h

end ExplicitBounds.PlaneModelReduction

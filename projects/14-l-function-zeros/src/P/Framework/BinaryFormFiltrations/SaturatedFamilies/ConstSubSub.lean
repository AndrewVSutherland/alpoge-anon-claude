module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.Chart
import P.Framework.SubmoduleSystems.L2Filtrations.AEqTop

@[expose] public section

open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace ComapEqTruncTheory
open SubmoduleSystem.Sub FiniteMassSubmoduleSystem
open Filter (Tendsto atTop)
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (𝔟 : SaturatedFamily M)
  {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (q : Fin k → ℕ)

def matrixInProof_389 (e : ℕ) : Matrix (Σ v, Fin (q v)) (Fin e) K := fun i j => matrixInProof_66 (g i.1) (q i.1) e i.2 j

abbrev subInProof_132 (Λ : ∀ v, M.Sub (Fin (q v))) : M.Sub (Σ v, Fin (q v)) := subInProof_55 (fun v => Sigma.mk v) Λ

theorem sumIdentity_140 (Λ : ∀ v, M.Sub (Fin (q v))) : rank (subInProof_132 q Λ) = ∑ v, rank (Λ v) :=
  sumIdentity_34 (f := fun v => Sigma.mk v) ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩ Λ

theorem comapSubmoduleIdentity_36 (Λ : ∀ v, M.Sub (Fin (q v))) (e : ℕ) :
    (subInProof_132 q Λ).comap (matrixInProof_389 g q e) = ⨅ v, (Λ v).comap (matrixInProof_66 (g v) (q v) e) := by
  rw [subInProof_132, subInProof_55, FiniteMassSubmoduleSystem.comap_iInfImpl]
  refine iInf_congr fun v => ?_
  rw [SubmoduleSystem.Sub.comapEqV]
  congr 1
  ext i j
  simp [selImpl, matrixInProof_389, Matrix.mul_apply]

variable {g} (hg : ∀ v, (g v).det ≠ 0)
include hg

theorem matrixBound_164 (e : ℕ) : (𝔟.b e).map (matrixInProof_389 g q e) ≤ subInProof_132 q fun v => 𝔟.supportMemIdeal (g v) (q v) := by
  refine iffAppLe _ fun v => ?_
  change (𝔟.b e).map (matrixInProof_66 (g v) (q v) e) ≤ _
  rw [comapSubmoduleIdentity_19 (hg v)]
  exact le_iSup (fun e => ((𝔟.b e).comap (symPowMatrix (g v) e)).map (trunc K (q v) e)) e

private theorem rowNeZero (v : Fin k) : (g v 0 0, g v 0 1) ≠ 0 :=
  fun h => hg v (by simp_all [Prod.ext_iff, Matrix.det_fin_two])

theorem satMkEqZero : FamDegNatDegreeTruncData 𝔟.b (∏ v, rowPolynomial (g v) 0 ^ q v) (∑ v, q v) :=
  FamDegNatDegreeTruncData.inlMemInr _ fun v => FamDegNatDegreeTruncData.pow (FamDegNatDegreeTruncData.natDegreeNeEval 𝔟.sat (rowNeZero hg v)) (q v)

theorem prodNeZero : ∏ v, rowPolynomial (g v) 0 ^ q v ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ fun h => rowNeZero hg v <| by
    simpa [rowPolynomial, Prod.ext_iff] using And.intro (congrArg (coeff · 1) h) (congrArg (coeff · 0) h)

variable (matrixInProof_15 : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0)
include matrixInProof_15

theorem comapSubmoduleMatrix_2 (e : ℕ) (T : M.Sub (Σ v, Fin (q v))) :
    rank (M := M) (𝔟.b (e + ∑ v, q v) ⊓ T.comap (matrixInProof_389 g q _)) - rank (𝔟.b e) =
      rank (M := M) ((𝔟.b (e + ∑ v, q v)).map (matrixInProof_389 g q _) ⊓ T) := by
  have hP := satMkEqZero 𝔟 q hg
  have hkerImpl : SubmoduleSystem.Sub.comap (M := M.toSubmoduleSystem) (matrixInProof_389 g q (e + ∑ v, q v)) ⊥ =
      SubmoduleSystem.Sub.map (polyMulMatrix (∏ v, rowPolynomial (g v) 0 ^ q v) e _) ⊤ := (matrixInProof_160 g hg matrixInProof_15 q e).2
  have hlen := comapSubmoduleInfCommEq (submoduleSystemSub_5 (prodNeZero q hg) e _ hP.deg) hkerImpl
    (𝔟.b (e + ∑ v, q v) ⊓ T.comap (matrixInProof_389 g q _))
  have htop : (T.comap (matrixInProof_389 g q (e + ∑ v, q v))).comap (polyMulMatrix (∏ v, rowPolynomial (g v) 0 ^ q v) e _) = ⊤ :=
    top_unique (SubmoduleSystem.Sub.comapSubmoduleIff.1 (hkerImpl ▸ SubmoduleSystem.Sub.monotoneSetoid _ bot_le))
  rw [SubmoduleSystem.Sub.comapSubmoduleIdentity_2, SubmoduleSystem.Sub.comapSubmoduleIdentity_3, htop, inf_top_eq, hP.comap_eq e _ rfl] at hlen
  linarith

theorem tendstoGt_5 (Λ : ∀ v, M.Sub (Fin (q v))) :
    Tendsto (fun e => rank (M := M) (𝔟.b (e + ∑ v, q v) ⊓ ⨅ v, (Λ v).comap (matrixInProof_66 (g v) (q v) _)) -
      rank (𝔟.b e)) atTop (𝓝 (∑ v, rank (M := M) (𝔟.supportMemIdeal (g v) (q v) ⊓ Λ v))) := by
  set S := subInProof_132 q fun v => 𝔟.supportMemIdeal (g v) (q v)
  set A := fun e => (𝔟.b (e + ∑ v, q v)).map (matrixInProof_389 g q _)
  have hA : ∀ e, rank (A e) = rank (𝔟.b (e + ∑ v, q v)) - rank (𝔟.b e) := fun e => by
    simpa [A] using (comapSubmoduleMatrix_2 𝔟 q hg matrixInProof_15 e ⊤).symm
  have hS : rank S = ((∑ v, q v : ℕ) : ℝ) * 𝔟.rank := by simp [S, sumIdentity_140, mulIdentity_17 𝔟 (hg _), Finset.sum_mul]
  have h1 : Tendsto (fun e => rank S - rank (A e)) atTop (𝓝 0) := by
    simp_rw [hA, hS, ← sub_self (((∑ v, q v : ℕ) : ℝ) * 𝔟.rank)]
    exact tendsto_const_nhds.sub (tendstoGtAtTop_23 𝔟 _)
  have hlim : ∑ v, rank (M := M) (𝔟.supportMemIdeal (g v) (q v) ⊓ Λ v) = rank (S ⊓ subInProof_132 q Λ) := by
    rw [← sumIdentity_140]
    exact (congrArg rank (iffIffForallAndGt _ _ _)).symm
  simp_rw [← comapSubmoduleIdentity_36, comapSubmoduleMatrix_2 𝔟 q hg matrixInProof_15, hlim]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun e => rank (S ⊓ subInProof_132 q Λ) - (rank S - rank (A e)))
    (by simpa using tendsto_const_nhds.sub h1) tendsto_const_nhds (fun e => ?_) (fun e => ?_)
  · have : rank (S ⊓ subInProof_132 q Λ) - rank (A e ⊓ subInProof_132 q Λ) ≤ rank S - rank (A e) := by
      simpa only [FiniteMassSubmoduleSystem.subCardEq, inf_comm (subInProof_132 q Λ)] using
        RealValuedLattice.subLeAdd (subInProof_132 q Λ) (matrixBound_164 𝔟 q hg (e + ∑ v, q v))
    linarith
  · exact strictMono_rank.monotone (inf_le_inf_right _ (matrixBound_164 𝔟 q hg (e + ∑ v, q v)))

end ComapEqTruncTheory
end BinaryForms
end ArithmeticProofFramework

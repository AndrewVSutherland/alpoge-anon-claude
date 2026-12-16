module
public import P.GaloisGaussianGeometry.GaloisExtensionGeometry.Matrix
public import P.GaloisGaussianGeometry.GaloisExtensionGeometry.IsAlgebraic
public import P.Framework.GaussianModelRealization.GaussianModels.HSInf

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField Kronecker
namespace ZeroFreeHalfPlane.Field.CoeFinsetSumEMapTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

namespace UnivPunitEMapTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {D : Type} [Fintype D] [DecidableEq D]
  {W : Type} [AddCommGroup W] [Module ℚ W]

theorem arithmeticActionEqRepr_2 (b : Module.Basis D ℚ L) (a : L) (z : Unit × D → W) (p : Unit × D) :
    arithmeticAction W (idealMemAdjoin b (a • (1 : Matrix Unit Unit L))) z p = ∑ i : D, b.repr (a * b i) p.2 • z ((), i) := by
  rw [arithmeticActionEqSum, Fintype.sum_prod_type]
  simp [idealMemAdjoin]

theorem arithmeticActionEqRepr (b : Module.Basis D ℚ L)
    (x : (Unit × D) × (Unit × D) → W) (p : Unit × D) (σ : L ≃ₐ[ℚ] L) :
    arithmeticAction W (aevalIdentity_4 b) x (p, σ) = ∑ i : D, ∑ c : D, b.repr (σ (b c) * b i) p.2 • x (((), i), ((), c)) := by
  rw [arithmeticActionEqSum, Fintype.sum_prod_type]
  simp [aevalIdentity_4, Fintype.sum_prod_type]

theorem reprIdentity_11 (b : Module.Basis D ℚ L) (σ : L ≃ₐ[ℚ] L) (z : L) (p : D) :
    ∑ q : D, b.repr (σ (b q)) p * b.repr z q = b.repr (σ z) p := by
  symm
  conv_lhs => rw [← b.sum_repr z]
  rw [map_sum, map_sum, Finsupp.coe_finset_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_rat_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

theorem arithmeticActionIdentity_104 (b : Module.Basis D ℚ L)
    (x : (Unit × D) × (Unit × D) → W) (σ : L ≃ₐ[ℚ] L) :
    (fun r => arithmeticAction W (aevalIdentity_4 b) x (r, σ)) =
      ∑ c : D, arithmeticAction W (idealMemAdjoin b (σ (b c) • (1 : Matrix Unit Unit L))) (fun i => x (i, ((), c))) := by
  funext p
  rw [arithmeticActionEqRepr, Finset.sum_apply]
  simp only [arithmeticActionEqRepr_2]
  exact Finset.sum_comm

theorem arithmeticActionIdentity_126 (b : Module.Basis D ℚ L)
    (x : (Unit × D) × (Unit × D) → W) (σ : L ≃ₐ[ℚ] L) :
    (fun r => arithmeticAction W (aevalIdentity_4 b) x (r, σ)) =
      arithmeticAction W ((1 : Matrix Unit Unit ℚ) ⊗ₖ matrixInProof_214 b σ)
        (∑ i : D, arithmeticAction W (idealMemAdjoin b (σ.symm (b i) • (1 : Matrix Unit Unit L))) (fun k => x (((), i), k))) := by
  funext ⟨⟨⟩, p⟩
  rw [arithmeticActionEqRepr, arithmeticActionEqSum, Fintype.sum_prod_type]
  simp only [Fintype.univ_punit, Finset.sum_singleton, Finset.sum_apply, arithmeticActionEqRepr_2,
    Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, matrixInProof_214, Finset.smul_sum, smul_smul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_smul, reprIdentity_11, map_mul, AlgEquiv.apply_symm_apply, mul_comm]

end UnivPunitEMapTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

namespace UnivPunitEMapTheory

theorem matrixLeS_2 (S : h.W.M.Sub Unit) (a : L) : S.map (a • (1 : Matrix Unit Unit L)) ≤ S := by
  rw [SubmoduleSystem.Sub.iffIffConst]
  intro v hvImpl
  obtain ⟨u, hu, rfl⟩ := SubmoduleSystem.Sub.specIffTop.1 hvImpl
  rw [actIdentity, arithmeticActionEqEval]
  exact S.1.smul_mem a hu

theorem arithmeticActionMembership_7 (S : h.W.M.Sub Unit) (a : L) {z} (hz : z ∈ (h.e Unit S).1) :
    arithmeticAction _ (idealMemAdjoin h.b (a • (1 : Matrix Unit Unit L))) z ∈ (h.e Unit S).1 := by
  have hle : (h.e Unit S).map (idealMemAdjoin h.b (a • (1 : Matrix Unit Unit L))) ≤ h.e Unit S := by
    rw [← h.e_map]
    exact OrderHomClass.mono (h.e Unit) (matrixLeS_2 h S a)
  exact SubmoduleSystem.Sub.iffIffConst.1 hle (SubmoduleSystem.Sub.specIffTop.2 ⟨z, hz, rfl⟩)

end UnivPunitEMapTheory

theorem singleIdentityLeSubmoduleSystem (S T : h.W.M.Sub Unit) :
    ((h.e Unit S).rectProd (h.e Unit T)).map (aevalIdentity_4 h.b) ≤
      SubmoduleSystem.Sub.pi fun σ : L ≃ₐ[ℚ] L => h.e Unit (S ⊓ h.overSpec σ Unit T) := by
  rw [SubmoduleSystem.Sub.iffIffConst]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleSystem.Sub.specIffTop.1 hy
  obtain ⟨hcol, mulLeAdd⟩ := SubmoduleSystem.Sub.singleIdentityIff.1 hx
  refine SubmoduleSystem.Sub.submoduleSystemIff.2 fun σ => ?_
  rw [map_inf, SubmoduleSystem.Sub.subMatrixEq, h.subInProof_71]
  refine ⟨?_, ?_⟩
  · rw [UnivPunitEMapTheory.arithmeticActionIdentity_104]
    exact Submodule.sum_mem _ fun c _ => UnivPunitEMapTheory.arithmeticActionMembership_7 h S _ (hcol ((), c))
  · rw [UnivPunitEMapTheory.arithmeticActionIdentity_126]
    exact SubmoduleSystem.Sub.specIffTop.2
      ⟨_, Submodule.sum_mem _ fun i _ => UnivPunitEMapTheory.arithmeticActionMembership_7 h T _ (mulLeAdd ((), i)), rfl⟩

end ZeroFreeHalfPlane.Field.CoeFinsetSumEMapTheory

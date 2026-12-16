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

namespace UnivUnitTraceEqOfAlgEquivTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {D : Type} [Fintype D] [DecidableEq D]

theorem reprEqTrace (b : Module.Basis D ℚ L) (z : L) (i : D) :
    b.repr z i = Algebra.trace ℚ L (z * mvPolynomialDualNumber b i) := by
  have h1 : (mvPolynomialDualNumber b).traceDual = b := Module.Basis.traceDual_traceDual (b := b)
  have h2 := Module.Basis.traceDual_repr_apply (b := mvPolynomialDualNumber b) z i
  rw [h1] at h2
  rw [h2, Algebra.traceForm_apply]

theorem reprIdentity_14 (b : Module.Basis D ℚ L) (x y : L) (i : D) :
    ∑ p, b.repr (x * b p) i * b.repr y p = b.repr (x * y) i := by
  have e := congrArg (fun z => b.repr (x * z) i) (b.sum_repr y)
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul] at e
  rw [← e]
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

theorem aevalEqZero_4 (b : Module.Basis D ℚ L) (σ : L ≃ₐ[ℚ] L) (c q i : D) :
    b.repr (σ (mvPolynomialDualNumber b c) * σ (b q)) i = b.repr (σ.symm (mvPolynomialDualNumber b i) * b q) c := by
  rw [reprEqTrace, reprEqTrace]
  have : σ (mvPolynomialDualNumber b c) * σ (b q) * mvPolynomialDualNumber b i = σ (mvPolynomialDualNumber b c * b q * σ.symm (mvPolynomialDualNumber b i)) := by
    simp [map_mul]
  rw [this, Algebra.trace_eq_of_algEquiv]
  congr 1
  ring

end UnivUnitTraceEqOfAlgEquivTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem UnivUnitTraceEqOfAlgEquivTheory.matrixBound_155 (S : h.W.M.Sub Unit) (a : L) :
    (h.e Unit S).map (idealMemAdjoin h.b (a • (1 : Matrix Unit Unit L))) ≤ h.e Unit S := by
  rw [← h.e_map]
  apply OrderHomClass.mono (h.e Unit)
  rw [SubmoduleSystem.Sub.iffIffConst]
  rintro _ hx
  obtain ⟨y, hy, rfl⟩ := SubmoduleSystem.Sub.specIffTop.1 hx
  rw [actIdentity, arithmeticActionEqEval]
  exact S.1.smul_mem a hy

theorem submoduleSystemLeSingleIdentity (S T : h.W.M.Sub Unit) :
    (SubmoduleSystem.Sub.pi fun σ : L ≃ₐ[ℚ] L => h.e Unit (S ⊓ h.overSpec σ Unit T)).map (matrixInProof_314 h.b) ≤
      (h.e Unit S).rectProd (h.e Unit T) := by
  classical
  have hσ : ∀ σ : L ≃ₐ[ℚ] L, h.e Unit (S ⊓ h.overSpec σ Unit T) =
      h.e Unit S ⊓ (h.e Unit T).map ((1 : Matrix Unit Unit ℚ) ⊗ₖ matrixInProof_214 h.b σ) := fun σ => by
    rw [map_inf, h.subInProof_71]
  rw [SubmoduleSystem.Sub.iffIffConst]
  rintro _ hx
  obtain ⟨y, hy, rfl⟩ := SubmoduleSystem.Sub.specIffTop.1 hx
  rw [SubmoduleSystem.Sub.submoduleSystemIff] at hy
  have distInProof_15 : ∀ σ : L ≃ₐ[ℚ] L, (fun p => y (p, σ)) ∈ (h.e Unit S).1 := fun σ => by
    have := hy σ; rw [hσ, SubmoduleSystem.Sub.subMatrixEq] at this; exact this.1
  have hYEqSingle : ∀ σ : L ≃ₐ[ℚ] L, ∃ w ∈ (h.e Unit T).1,
      arithmeticAction _ ((1 : Matrix Unit Unit ℚ) ⊗ₖ matrixInProof_214 h.b σ) w = fun p => y (p, σ) := fun σ => by
    have := hy σ; rw [hσ, SubmoduleSystem.Sub.subMatrixEq] at this; exact SubmoduleSystem.Sub.specIffTop.1 this.2
  choose w hLamIdentity_11 hw using hYEqSingle
  rw [SubmoduleSystem.Sub.singleIdentityIff]
  constructor
  · intro k
    have hk : (fun i => arithmeticAction _ (matrixInProof_314 h.b) y (i, k)) =
        ∑ σ : L ≃ₐ[ℚ] L, arithmeticAction _ (idealMemAdjoin h.b (σ (mvPolynomialDualNumber h.b k.2) • (1 : Matrix Unit Unit L))) (fun p => y (p, σ)) := by
      funext i
      simp only [arithmeticActionEqSum, Finset.sum_apply]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun p _ => ?_
      obtain ⟨⟨⟩, i⟩ := i
      obtain ⟨⟨⟩, p⟩ := p
      simp [matrixInProof_314, idealMemAdjoin]
    rw [hk]
    exact Submodule.sum_mem _ fun σ _ =>
      UnivUnitTraceEqOfAlgEquivTheory.matrixBound_155 h S _ (SubmoduleSystem.Sub.specIffTop.2 ⟨_, distInProof_15 σ, rfl⟩)
  · rintro ⟨⟨⟩, i⟩
    have hr : (fun k => arithmeticAction _ (matrixInProof_314 h.b) y (((), i), k)) =
        ∑ σ : L ≃ₐ[ℚ] L, arithmeticAction _ (idealMemAdjoin h.b (σ.symm (mvPolynomialDualNumber h.b i) • (1 : Matrix Unit Unit L))) (w σ) := by
      funext k
      obtain ⟨⟨⟩, c⟩ := k
      simp only [arithmeticActionEqSum, Finset.sum_apply]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hyw : ∀ p, y (p, σ) = ∑ q, ((1 : Matrix Unit Unit ℚ) ⊗ₖ matrixInProof_214 h.b σ) p q • w σ q := fun p => by
        rw [← congrFun (hw σ) p, arithmeticActionEqSum]
      simp_rw [hyw, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_smul]
      congr 1
      obtain ⟨⟨⟩, q⟩ := q
      rw [Fintype.sum_prod_type]
      simp only [Fintype.univ_unit, Finset.sum_singleton, matrixInProof_314, Matrix.kroneckerMap_apply,
        Matrix.one_apply_eq, one_mul, matrixInProof_214, idealMemAdjoin, Matrix.smul_apply, smul_eq_mul, mul_one]
      rw [UnivUnitTraceEqOfAlgEquivTheory.reprIdentity_14, UnivUnitTraceEqOfAlgEquivTheory.aevalEqZero_4]
    rw [hr]
    exact Submodule.sum_mem _ fun σ _ =>
      UnivUnitTraceEqOfAlgEquivTheory.matrixBound_155 h T _ (SubmoduleSystem.Sub.specIffTop.2 ⟨_, hLamIdentity_11 σ, rfl⟩)

end ZeroFreeHalfPlane.Field.CoeFinsetSumEMapTheory

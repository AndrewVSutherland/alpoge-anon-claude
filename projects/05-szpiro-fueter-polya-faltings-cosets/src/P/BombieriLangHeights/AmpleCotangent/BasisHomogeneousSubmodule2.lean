module
public import P.BombieriLangHeights.AmpleCotangent.LogCondition

public section

noncomputable section

namespace Arithmetic.TangentFormHeights.NumberFieldMvPolynomialCondition_3

open MvPolynomial Module AmpleCotangent.HomogeneousSubmoduleIsHomogeneousTheory

namespace FinrankHomogeneousSubmoduleCondition

variable {K : Type} [Field K] {q N : ℕ}

theorem injectiveInProof_54 : Function.Injective (ArithmeticCarrier_6.finsuppEquivFunOnFinite_4 : ArithmeticCarrier_6 q N → Fin q →₀ ℕ) := by
  intro μ ν h
  apply Subtype.ext
  funext i
  apply Fin.ext
  have := congrArg (fun d : Fin q →₀ ℕ => d i) h
  simpa [ArithmeticCarrier_6.finsuppEquivFunOnFinite_4] using this

theorem degreeEqD (μ : ArithmeticCarrier_6 q N) : μ.finsuppEquivFunOnFinite_4.degree = N := by
  rw [Finsupp.degree_eq_sum]
  simpa [ArithmeticCarrier_6.finsuppEquivFunOnFinite_4] using μ.2

theorem dIdentity_30 {d : Fin q →₀ ℕ} (hd : d.degree = N) : ∃ μ : ArithmeticCarrier_6 q N, μ.finsuppEquivFunOnFinite_4 = d := by
  rw [Finsupp.degree_eq_sum] at hd
  have hle : ∀ i, d i < N + 1 := fun i =>
    Nat.lt_succ_of_le (hd ▸ Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i))
  refine ⟨⟨fun i => ⟨d i, hle i⟩, hd⟩, ?_⟩
  ext i
  simp [ArithmeticCarrier_6.finsuppEquivFunOnFinite_4]

def matrixInProof_74 : homogeneousSubmodule (Fin q) K N →ₗ[K] ArithmeticCarrier_6 q N → K where
  toFun p μ := (p : MvPolynomial (Fin q) K).coeff μ.finsuppEquivFunOnFinite_4
  map_add' p p' := by ext μ; simp
  map_smul' c p := by ext μ; simp

theorem injectiveMatrix_29 : Function.Injective (matrixInProof_74 : homogeneousSubmodule (Fin q) K N →ₗ[K] _) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  apply Subtype.ext
  ext d
  by_cases hd : d.degree = N
  · obtain ⟨μ, rfl⟩ := dIdentity_30 hd
    exact congrFun hp μ
  · exact ((mem_homogeneousSubmodule N _).1 p.2).coeff_eq_zero hd

theorem surjectiveMatrix_3 : Function.Surjective (matrixInProof_74 : homogeneousSubmodule (Fin q) K N →ₗ[K] _) := by
  intro c
  refine ⟨⟨∑ μ, monomial μ.finsuppEquivFunOnFinite_4 (c μ), ?_⟩, ?_⟩
  · refine Submodule.sum_mem _ fun μ _ => ?_
    rw [mem_homogeneousSubmodule]
    exact isHomogeneous_monomial _ (degreeEqD μ)
  · funext ν
    simp only [matrixInProof_74, LinearMap.coe_mk, AddHom.coe_mk, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single ν]
    · simp
    · intro μ _ hμ
      simp [injectiveInProof_54.ne hμ]
    · simp

def basisHomogeneousSubmodule : Basis (ArithmeticCarrier_6 q N) K (homogeneousSubmodule (Fin q) K N) :=
  Basis.ofEquivFun (LinearEquiv.ofBijective matrixInProof_74 ⟨injectiveMatrix_29, surjectiveMatrix_3⟩)

theorem reprEqMvPolynomial (p : homogeneousSubmodule (Fin q) K N) (μ : ArithmeticCarrier_6 q N) :
    basisHomogeneousSubmodule.repr p μ = (p : MvPolynomial (Fin q) K).coeff μ.finsuppEquivFunOnFinite_4 := by
  simp [basisHomogeneousSubmodule, matrixInProof_74]

theorem matrixEqToMatrix (v : ArithmeticCarrier_6 q N → homogeneousSubmodule (Fin q) K N) :
    matrixInProof_217 (fun k => (v k : MvPolynomial (Fin q) K)) = basisHomogeneousSubmodule.toMatrix v := by
  ext μ k
  rw [Basis.toMatrix_apply, reprEqMvPolynomial]
  rfl

theorem toMatrixEqLinearMap {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module K M] (b : Basis ι K M)
    (f : M →ₗ[K] M) (v : ι → M) : b.toMatrix (fun k => f (v k)) = LinearMap.toMatrix b b f * b.toMatrix v := by
  ext i k
  simp only [Basis.toMatrix_apply, Matrix.mul_apply, LinearMap.toMatrix_apply]
  calc b.repr (f (v k)) i = b.repr (f (∑ j, b.repr (v k) j • b j)) i := by rw [b.sum_repr]
    _ = ∑ j, b.repr (f (b j)) i * b.repr (v k) j := by
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
        mul_comm]

end FinrankHomogeneousSubmoduleCondition

open FinrankHomogeneousSubmoduleCondition in
theorem finrankEqCardBasisHomogeneous : FinrankHomogeneousSubmoduleCondition := by
  intro K _ q N
  refine ⟨finrank_eq_card_basis basisHomogeneousSubmodule, fun G e he => ?_⟩
  classical
  let v : ArithmeticCarrier_6 q N → homogeneousSubmodule (Fin q) K N := fun k =>
    ⟨e k, (mem_homogeneousSubmodule N _).2 (he k)⟩
  have h1 : matrixInProof_217 e = basisHomogeneousSubmodule.toMatrix v := matrixEqToMatrix v
  have h2 : (matrixInProof_217 fun k => subst G (e k)) = basisHomogeneousSubmodule.toMatrix (fun k => mvPolynomialToSumCoordinateRing G N (v k)) :=
    matrixEqToMatrix (fun k => mvPolynomialToSumCoordinateRing G N (v k))
  rw [h2, toMatrixEqLinearMap, Matrix.det_mul, LinearMap.det_toMatrix, h1]

end Arithmetic.TangentFormHeights.NumberFieldMvPolynomialCondition_3

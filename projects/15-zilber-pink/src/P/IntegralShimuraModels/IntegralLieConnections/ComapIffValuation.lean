import P.IntegralShimuraModels.IntegralLieConnections.RowMat
import P.IntegralShimuraModels.AutomorphicGradedModel.ArithmeticAction
import P.IntegralShimuraModels.AutomorphicGradedModel.MatrixEqCard

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralLieConnections.IsClosedDiagonalContinuousAtTheory
open GradedRingModels (subgroupInProof SubgroupMatRangeMatData Is AlgebraicNumbersImpl)
variable {T : subgroupInProof} {D : Dt}

theorem isAlgebraicAdjoin_2 (m : T.AlgebraicNumbersMatrixIntermediate) {x : T.X} (h : ∀ i, T.ev x (m.z i) ∈ AlgebraicNumbersImpl) (f : T.R) : T.ev x f ∈ AlgebraicNumbersImpl := by
  have hA : ∀ a ∈ m.A ⊤ ⊤, T.ev x a ∈ AlgebraicNumbersImpl := fun a ha =>
    m.powBoundInProof_5 (S := AlgebraicNumbersImpl.toSubalgebra.toSubring.comap (T.ev x : T.R →+* ℂ))
      (fun c _ => show T.ev x (algebraMap AlgebraicNumbersImpl T.R c) ∈ AlgebraicNumbersImpl from by rw [AlgHom.commutes]; exact c.2) h ha
  let φ : m.A ⊤ ⊤ →+* AlgebraicNumbersImpl := ((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict AlgebraicNumbersImpl fun a => hA a a.2
  have i : IsIntegral AlgebraicNumbersImpl (T.ev x f) := (m.isIntegralInProof_2 f).map_of_comp_eq φ (T.ev x : T.R →+* ℂ) (by ext; rfl)
  have : Algebra.IsIntegral ℚ AlgebraicNumbersImpl := Algebra.IsAlgebraic.isIntegral
  exact mem_algebraicClosure_iff'.2 (isIntegral_trans _ i)

theorem comapIffValuation_2 (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition_2) (lieClosure : F.LieClosureCondition) (mkHu : F.CardMvPolynomialCondition) {o : SubgroupMatRangeMatData T D} {C : D.BaseBaseIsAlgebraicYData} {M : ℕ} {m : T.AlgebraicNumbersMatrixIntermediate} (p : 0 < M) (d : 3 ∣ M)
    (hm : Is o 1 C M m) (x : T.X) (h : D.FiniteDimensionalStarCondition (o.pr x)) : AlgImpl x := by
  obtain ⟨a, e, hz, -⟩ := hm.aevalIdentity_18
  obtain ⟨s, hs⟩ := hz x
  obtain ⟨I, hI, -⟩ := m.imm x
  have h0 : T.ev x (m.z (I 0)) ≠ 0 := by rw [map_mul] at hI; exact left_ne_zero_of_mul hI
  have t : matrixInProof_3.algebraicIndependentEqZero (D := D) (D' := D) 1 (o.pr x) = o.pr x := by simp [matrixInProof_3.algebraicIndependentEqZero]
  rw [t] at hs
  obtain ⟨u, hu⟩ : ∃ u : ℂˣ, u.1 = (T.ev x (m.z (I 0)))⁻¹ := ⟨.mk0 _ (inv_ne_zero h0), rfl⟩
  have hq : ∀ i, T.ev (u • x) (m.z i) ∈ AlgebraicNumbersImpl := fun i => by
    have : T.ev (u • x) (m.z i) = ∏ j, (C.θ M (o.pr x) (e i j) / C.θ M (o.pr x) (e (I 0) j)) := by
      rw [show T.ev (u • x) (m.z i) = u.1 ^ 1 * T.ev x (m.z i) from m.z1Impl i u x, Finset.prod_div_distrib, hu, hs, hs]
      rw [hs] at h0
      have := left_ne_zero_of_mul h0
      have := right_ne_zero_of_mul h0
      field_simp
    rw [this]
    exact prod_mem fun j _ => AdelicGaloisAction.ShimuraDatumOperations.existsSubfieldClosure auImpl lieClosure mkHu C p d h _ _
  rintro a c ⟨j, f, -, g, -, hf, hg, n, -, k⟩
  have : c = T.ev (u • x) f / T.ev (u • x) g := by
    rw [show T.ev (u • x) f = u.1 ^ j * T.ev x f from hf u x, show T.ev (u • x) g = u.1 ^ j * T.ev x g from hg u x, ← k]
    have := u.ne_zero
    field_simp
  rw [this]
  exact mem_algebraicClosure_iff.1 (div_mem (isAlgebraicAdjoin_2 m hq f) (isAlgebraicAdjoin_2 m hq g))

end PureShimura.IntegralLieConnections.IsClosedDiagonalContinuousAtTheory

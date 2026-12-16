import P.EffectiveAbelianVarieties.RiemannForms.IsForm
import P.EffectiveAbelianVarieties.RiemannForms.ComputableMatrixCondition
import P.EffectiveAbelianVarieties.ComputableUniformBounds.FlatMapComputableGt
import P.EffectiveAbelianVarieties.RiemannForms.DegGood

namespace ExplicitAbelianVarieties

open Matrix NumberField Module BotLtDvdMulTheory AlgebraicNumberSetting ThetaConstants ThetaConstants.repEqZero subgroupInProof_3

theorem iffAddSubgroupMatrix {h : ℕ} (Ω : Matrix (Fin h) (Fin h) ℂ) (v) :
    v ∈ addSubgroupInProof_3 (matrixInProof_220 Ω) ↔ ∃ m : _ → ℤ, v = matrixInProof_410 Ω *ᵥ fun i => (m i : ℂ) := by
  let s : Fin (h * 4) ≃ Fin h × Fin 4 := finProdFinEquiv.symm
  let c := (s.sumCongr s).trans (Equiv.sumProdDistrib _ _ _).symm
  have e : fromCols (matrixInProof_220 Ω) 1 = (matrixInProof_410 Ω).submatrix id c := by
    ext a b
    obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective a
    rcases b with b | b <;> obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective b <;>
      simp [c, s, matrixInProof_220, finProdFinEquivEquiv, matrixInProof_410, blockDiagonal_apply, blockDiagonal'_apply, one_apply, ← ite_and,
        and_comm, -finProdFinEquiv_symm_apply]
  refine (c.arrowCongr (Equiv.refl ℤ)).exists_congr fun m => ?_
  change (fromCols (matrixInProof_220 Ω) 1 *ᵥ fun i => (m i : ℂ)) = v ↔ _
  rw [e, submatrix_mulVec_equiv, eq_comm]
  rfl

theorem finrankIdentity_147 {n b M : ℕ} (hM : M ≠ 0) (h8Impl : 8 ∣ M) (hn : n ≤ b) (hb : M ≤ b) :
    IntermediateFieldAlgebraicClosure_2 n fun {g} Λ => ∀ (W : Matrix (Fin g) (Fin g) ℂ) (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
      ThetaCharacteristics.K.subringMvPolynomial W → (∀ z, z ∈ addSubgroupInProof_3 W ↔ T z ∈ Λ) → ∃ (L : snocLast) (_ : NumberField L) (z : MatrixRootIntermediateFieldData g M L), z.Ω = W ∧
        finrank ℚ L ≤ factorialInProof_4 b ∧
          Real.log |(discr L : ℝ)| ≤ (towerConstImpl (factorialInProof_4 b) * (n * n.factorial + n + 1) : ℕ) := by
  rintro K _ A σ U t u hK hA good x W T hW weierstrassPIdentity
  obtain ⟨S, out, size⟩ := unionEqNumberField K n
  obtain ⟨e, ε, _, _, X, ρ, k, rfl, -, q⟩ := inlInrDet (A := comapIffValuation A) (g := GaloisIsCommMonObjOfIsProperOfTheory.dim A) (u := u)
    (N := LinearMap.toMatrix' T.toLinearMap) rfl ⟨x.1, x.2, x.3, x.4⟩ hW
    (by rw [LinearMap.det_toMatrix']; exact T.isUnit_det'.ne_zero) one_ne_zero
    (fun z o => ((weierstrassPIdentity z).2 (by rwa [LinearMap.toMatrix'_mulVec] at o)).imp fun _ => Eq.symm)
    fun a => by rw [one_smul, LinearMap.toMatrix'_mulVec]; exact (weierstrassPIdentity _).1 ⟨a, rfl⟩
  obtain ⟨L, _, y, e, deg, metricStrictBound⟩ := liftNumberField (hK.1.trans hn) (hA.trans hn) hM hb h8Impl
    (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (k.detNeAlgebraMap one_ne_zero q) (by omega) one_ne_zero
    (by omega) fun _ => k.natDegreeEqQ one_ne_zero q
  exact ⟨L, inferInstance, y, e, deg, metricStrictBound.trans (dLeFactorial hK size).2⟩

theorem computableFactorial_28 (h : ComputableMatrixCondition_8) : ComputableMatrixCondition_10 := by
  obtain ⟨H, hH, h⟩ := h
  have := computableInProof_2
  refine ⟨fun s => factorialTowerConst (H s + s) * (H s * (H s).factorial + H s + 1), by fun_prop,
    fun n M hM h8Impl K _ A σ U t u hK hA good x => ?_⟩
  obtain ⟨Ω, factor, k⟩ := h (n + M) K A σ U t u ⟨hK.1.trans le_self_add, hK.2.trans le_self_add⟩
    (hA.trans le_self_add) (fun w E c => good w E (by omega)) x
  obtain ⟨Λ, p, T, hT⟩ := k _ (finrankIdentity_147 (b := H (n + M) + (n + M)) hM h8Impl le_self_add (by omega))
  refine ⟨Ω, factor, fun W ⟨hW, N, hN, weierstrassPIdentity⟩ => ?_⟩
  obtain ⟨L, _, z, e, deg, metricStrictBound⟩ := p W ((N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).trans T.symm)
    hW fun z => by
      rw [weierstrassPIdentity, ← iffAddSubgroupMatrix, ← hT, LinearEquiv.trans_apply, T.apply_symm_apply]
      rfl
  exact ⟨L, inferInstance, z, e, (deg.trans (Nat.le_add_right _ _)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)),
    metricStrictBound.trans (Nat.cast_le.2 (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))⟩

end ExplicitAbelianVarieties

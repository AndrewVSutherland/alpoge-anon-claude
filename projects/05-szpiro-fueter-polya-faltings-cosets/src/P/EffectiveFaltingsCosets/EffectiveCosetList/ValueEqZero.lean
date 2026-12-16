module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.GCondition2
public import P.EffectiveFaltingsCosets.EffectiveCosetList.IsTranscendenceBasisGtAlgOfSize
public import P.EffectiveFaltingsCosets.EffectiveCosetList.LamIffSum

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GCondition_2

theorem valueEqZero_692 (S : UltrafilterTendstoTendstoCharZero) {g₁ g₂ : ℕ} {θ : S.k} {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {submoduleBinaryPolynomial : S.G.Point Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω} {T : Finset (Fin (S.r + 1))} (Ψ : S.MvPolynomialIsHomogeneousCondition_6 g₁ submoduleBinaryPolynomial o ξ T) {R : ℕ} (hR : R ≠ 0)
    {o' : Fin (S.r + 1)} {finiteIndexInProof : Fin (S.r + 1) → Ω} (C : IntermediateField S.E Ω) (Γ : S.CharZeroPointLamGData g₂ θ (R • submoduleBinaryPolynomial) o' finiteIndexInProof C)
    {N : ℕ} (y : Fin N → Fin (S.r + 1) → C)
    (hkill : ∀ D' : Derivation S.E C C, (∀ j l, D' (y j l) = 0) → D' = 0) (D : Derivation S.E Ω Ω)
    (hD : ∀ j l, D (algebraMap C Ω (y j l)) = 0) (l : Fin (S.r + 1)) : D (Ψ.η l) = 0 := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap S.E C).injective
  have hC : ∀ c : C, D (algebraMap C Ω c) = 0 := fun c => by
    have halg := CoprimeCoeffConditionCondition.isAlgebraicIntermediateField_14 (E := S.E) (fun symInProof : Fin N × Fin (S.r + 1) => y symInProof.1 symInProof.2) c
      fun D' hD' => by rw [hkill D' fun j l => hD' (j, l), Derivation.zero_apply]
    exact FiniteOfAlgebraicIndependentOreTheory.valueEqZero_34
      (((D.compAlgebraMap C) : Derivation S.E C Ω).restrictScalars ℚ) (x := c) (by
        rintro _ ⟨symInProof, rfl⟩
        exact hD symInProof.1 symInProof.2) halg
  have hu : ∀ i, D (algebraMap C Ω (Γ.u i)) = 0 := fun i => hC _
  have hΓ : ∀ i, ∑ b, Γ.lam i b • S.homogeneousRestrictScalars D submoduleBinaryPolynomial b = 0 := fun i => by
    have h := (Γ.kernel D).1 hu i
    rw [MemSpanSingletonSpanSingletonEqTheory.mapNsmulSmulApplyEq] at h
    simp only [Pi.smul_apply, smul_comm (Γ.lam i _) R, ← Finset.smul_sum] at h
    exact (smul_eq_zero.1 h).resolve_left hR
  have himp : ∀ v : Fin S.ω.g → S.E, (∀ i, ∑ b, Γ.lam i b * v b = 0) → ∀ i, ∑ a, Ψ.lam i a * v a = 0 := by
    intro v hvImpl
    obtain ⟨D', hD'⟩ := (Γ.constant v).1 hvImpl
    have hR' : (R : S.E) ≠ 0 := Nat.cast_ne_zero.2 hR
    have hw : ∃ D'', S.homogeneousRestrictScalars D'' submoduleBinaryPolynomial = fun a => algebraMap S.E Ω ((R : S.E)⁻¹ * v a) := by
      refine ⟨D', funext fun a => ?_⟩
      have h := congrFun hD' a
      rw [MemSpanSingletonSpanSingletonEqTheory.mapNsmulSmulApplyEq, Pi.smul_apply, nsmul_eq_mul] at h
      have hAevalAevalIdentity_2 : (R : Ω) ≠ 0 := Nat.cast_ne_zero.2 hR
      rw [map_mul, map_inv₀, map_natCast, ← h]
      field_simp
    intro i
    have h := (Ψ.frame _).2 hw i
    simp only [mul_left_comm (Ψ.lam i _), ← Finset.mul_sum] at h
    exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero hR')
  exact Ψ.hValueEqZero_4 D (CoprimeCoeffConditionCondition.sumEqZero_18 Γ.lam Ψ.lam himp _ hΓ) l

end Corollaries.LogCotangent.GCondition_2

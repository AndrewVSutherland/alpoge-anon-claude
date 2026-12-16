import P.EffectiveAbelianVarieties.RationalPeriodLattices.TorsionBound
import P.EffectiveAbelianVarieties.RationalPeriodLattices.FactorialFunProp

namespace ExplicitAbelianVarieties

open AlgebraicNumberSetting AllData ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 Matrix Module ThetaConstants ThetaConstants.repEqZero BotLtDvdMulTheory

open private valueEqZero_282 univEqENNReal from P.EffectiveAbelianVarieties.RationalPeriodLattices.FactorialFunProp

theorem indexDistinct_4 {t : ℕ} {K : GaloisIsCommMonObjOfIsProperOfTheory.snocLast} [NumberField K] (A : GaloisIsCommMonObjOfIsProperOfTheory.OverSpecGrpGaloisData K)
    (ht : GaloisIsCommMonObjOfIsProperOfTheory.dim A + finrank ℚ K ≤ t) : ∃ (Γ : _) (X : SubgroupRingAutMatrixActionData (8 * GaloisIsCommMonObjOfIsProperOfTheory.dim A) 1 Γ), Γ.index ≠ 0 ∧
      Γ.index ≤ factorialInProof_50 t ∧
        {P : GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus A | IsOfFinAddOrder P ∧ ∀ s : GaloisIsCommMonObjOfIsProperOfTheory.DualCondition K, s • P = P}.encard ≤ X.isLocalRingIdentity.encard := by
  have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
  let e := (IsAlgClosed.lift : AlgebraicNumbers →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨ε, hε⟩ := ThetaConstants.K.algebraicNumbersIdentity_2 e
  obtain ⟨_, _, X, π, k⟩ := existsNumberField (g := GaloisIsCommMonObjOfIsProperOfTheory.dim A) (comapIffValuation A) hε rfl
  obtain ⟨W, φ, l, ψ, z, lift, factor, inj⟩ := valueEqZero_282 (n := Fin (8 * GaloisIsCommMonObjOfIsProperOfTheory.dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨K₁, _, le₁, hζ, logInProof_16, -⟩ := zIdentity_5 (K := K) (ζ := ε (1 / 8)) (N := 16) (by norm_num)
    (e.injective (by
      rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul]
      exact (congrArg _ (by push_cast; ring)).trans Complex.exp_two_pi_mul_I))
  have h8Impl : (8 : ℕ) ≠ 0 := by norm_num
  have fin := E3.nsmulAddMonoidHomInProof ChartsAndUniformization.finInf (comapIffValuation A) h8Impl
  obtain ⟨L, _, le₂, logSubmatrixDet, fix⟩ := yIdentity_2
    ((DistribMulAction.toAddMonoidEnd (DualCondition K) (AllData.MatrixMvPolynomialMatrixZeroLocus (comapIffValuation A))).comp (AlgebraicNumberSetting.finrankBound le₁)) fin
    ((ChartsAndUniformization.finInf _ (comapIffValuation A) _ h8Impl).2.le.trans (Nat.pow_le_pow_right h8Impl.bot_lt
      (Nat.mul_le_mul_left 2 (le_self_add.trans ht)))) ((E3.pIdentity_2 fin).imp fun S k γ => k (AlgebraicNumberSetting.finrankBound le₁ γ))
  obtain ⟨Y, -, hY, -⟩ := z.cardIdentity (le₁.trans le₂) fun γ => lift _ ⟨(fix (AlgebraicNumberSetting.finrankBound le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩
  obtain ⟨Z, weierstrassPIdentity, hZImpl⟩ := univEqENNReal Y
  choose! a ha using k.gEqInl
  refine ⟨_, Z, submoduleMatrixDistinct.1, submoduleMatrixDistinct.2.trans (logSubmatrixDet.trans (Nat.mul_le_mul_left _ (logInProof_16.trans
    (Nat.mul_le_mul_right _ (le_add_self.trans ht))))), Set.encard_le_encard_of_injOn (f := fun P => ψ (a P))
      (fun P hP => hZImpl _ fun γ => hY γ _ _ fun i => ?_) fun P hP Q hQ h => ?_⟩
  · rcases factor i (a P) with h | h <;> rw [h]
    exacts [by rw [ha P hP.1]; exact hP.2 _, by rw [map_zero, smul_zero]]
  rw [QuotientAddGroup.eq_iff_sub_mem, weierstrassPIdentity, ← map_sub] at h
  replace h := inj _ h
  rwa [map_sub, sub_eq_zero, ha P hP.1, ha Q hQ.1] at h

end ExplicitAbelianVarieties

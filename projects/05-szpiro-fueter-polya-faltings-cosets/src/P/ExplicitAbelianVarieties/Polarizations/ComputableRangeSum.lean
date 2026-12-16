import P.ExplicitAbelianVarieties.Polarizations.ComputableFactorial
import P.ExplicitAbelianVarieties.Polarizations.DegLin

open ExplicitBounds.AbelianVarietyImpl ExplicitBounds.DimCondition ExplicitBounds.NatRecIntEquivNatTheory ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
    ExplicitBounds.BotLtDvdMulTheory
namespace ExplicitAbelianVarieties

open NumberField Module

variable {g M d m B : ℕ} {C : ℕ → ℕ}

theorem NumberFieldLogHeightCondition_4.goodAlgebraicNumbers (h : NumberFieldLogHeightCondition_4 (8 * g) M C) (hM : M ≠ 0) (h8Impl : 8 ∣ M)
    (hB : ∀ n ≤ factorialTowerConst (g + M + d), C n ≤ B) :
    NumberFieldDimCondition_6 g M d (factorialTowerConst (g + M + d)) (factorialTowerConst (g + M + d) * B) := by
  rintro K _ A S σ U t u hK rfl good x
  obtain ⟨e, rfl⟩ : ∃ e : algebraicClosureInProof →+* ℂ, e.comp (algebraMap K algebraicClosureInProof) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ algebraicClosureInProof := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K algebraicClosureInProof := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : algebraicClosureInProof →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := CompletionCondition.existsXIdentity e
  obtain ⟨_, _, X, ρ, k⟩ :=
    IsAlgClosedValuationPrimesCondition.existsNumberField_4 (g := topologicalKrullDimUnbotD A) (IsAlgClosedValuationPrimesCondition.grpProper A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, hLtTwoPowSelf, hPowIdentity_23, hPowIdentity_26⟩ :=
    IsAlgClosedValuationPrimesCondition.submoduleConditionIffSubmodule (n := Fin (8 * topologicalKrullDimUnbotD A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, P, p₁, p₂, p₃⟩ :=
    IsAlgClosedValuationPrimesCondition.matrixFromCols_6 k z.sg z₂ z₃ hPowIdentity_23 hLtTwoPowSelf hPowIdentity_26 (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  obtain ⟨L, _, y, rfl, deg, metricStrictBound⟩ :=
    grpProperLift (n := topologicalKrullDimUnbotD A + M + d) (hK.trans (by omega))
    (by omega) hM (by omega) h8Impl good z (by omega) one_ne_zero (by omega) fun γ a b => z₁ γ ⟨b, a⟩
  exact ⟨L, inferInstance, y, N, P, deg.trans le_self_add, p₁, p₂, p₃, h.le hB y deg (by
    positivity) metricStrictBound⟩

theorem NumberFieldLogHeightCondition_4.goodKer (h : NumberFieldLogHeightCondition_4 g M C) (hM : M ≠ 0) (h8Impl : 8 ∣ M) (hm : m ≠ 0)
    (hB : ∀ n ≤ factorialTowerConst (g + M + d + m), C n ≤ B) :
    NumberFieldDimCondition_3 g M d m (factorialTowerConst (g + M + d + m)) (factorialTowerConst (g + M + d + m) * B) := by
  rintro K _ A S σ U t u Ω N hK rfl good x mvPowerSeriesPderiv hN ker exp
  obtain ⟨e, ε, _, _, X, ρ, b, rfl, -, q⟩ :=
    IsAlgClosedValuationPrimesCondition.inlInrDet_2 (A := IsAlgClosedValuationPrimesCondition.grpProper A) (g := topologicalKrullDimUnbotD A)
    (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ mvPowerSeriesPderiv hN hm ker exp
  obtain ⟨L, _, y, e, deg, metricStrictBound⟩ :=
    grpProperLift (n := topologicalKrullDimUnbotD A + M + d + m) (hK.trans (by omega))
    (by omega) hM (by omega) h8Impl good (b.minpolyIdentityLinearMapGt hm q) (by omega) hm (by
      omega) fun _ => b.submoduleConditionGt_2 hm q
  exact ⟨L, inferInstance, y, e, deg.trans le_self_add, h.le hB y deg (by positivity) metricStrictBound⟩

attribute [local irreducible] Computable factorialTowerConst factorialInProof_62 factorialInProof_47 in
theorem computableRangeSum {e : ℕ → ℕ} {C : ℕ → ℕ →
    ℕ} (he : Computable e) (hC : Computable₂ C) :
    Computable (rangeSum e C) := by
  have hM := computableFactorial_2 he
  have hP : Computable fun x : ℕ × ℕ => factorialTowerConst x.2 := computableInProof_2.comp .snd
  have hB : Computable₂ (rangeSum_3 e C) :=
    IntEquivNatListReverseTheory.computableGtAdd hP (IntEquivNatListReverseTheory.computableGtMul hP
    (IntEquivNatListReverseTheory.computableGtSum_2 (IntEquivNatListReverseTheory.computableGt_14
    (IntEquivNatListReverseTheory.computableGtRange_4 (Computable.succ.comp hP)) (h := fun x n =>
      factorialInProof_62 e C x.1 n)
      ((computableFactorial_8 he hC).comp (Computable.fst.comp .fst) .snd))))
  exact IntEquivNatListReverseTheory.computableGtAdd (hB.comp (by fun_prop) (by fun_prop)) (hB.comp .fst (by
    fun_prop))

end ExplicitAbelianVarieties

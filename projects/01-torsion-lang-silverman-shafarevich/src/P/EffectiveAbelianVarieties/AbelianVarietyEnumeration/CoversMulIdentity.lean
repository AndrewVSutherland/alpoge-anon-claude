import P.EffectiveAbelianVarieties.AbelianVarietyEnumeration.PrimcodableAlgebraicNumbersCondition
import P.EffectiveAbelianVarieties.AbelianVarietyEnumeration.ExpKerCondition

namespace ExplicitAbelianVarieties

open Module NumberField GaloisIsCommMonObjOfIsProperOfTheory

theorem ElimCondition_2.computableGtFactorial {β : ℕ → ℕ} (h : ElimCondition_2 β) (r : ℕ) : ∃ H : ℕ → ℕ, Computable H ∧ (∀ n, r ≤ H n) ∧
    ∀ n, NumberFieldAlgebraicNumbersCondition_2 (β n) n fun {_ _ _ g} F => ∃ X : UniformlyEncardCondition g (H n).factorial _ _, F.ChartMvPolynomialChartAtSourceData X := by
  obtain ⟨H, hH, h⟩ := h
  refine ⟨fun n => H n + r, AlgebraicNumberSetting.affineHeightIdeal.add hH (.const r), fun _ => le_add_self, fun n K _ A e g F a b c d => ?_⟩
  obtain ⟨X, hX⟩ := h n K A e g F a b c d
  obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial (Nat.le_add_right (H n) r)
  exact ⟨{ X with
    ne_zero := Nat.factorial_ne_zero _
    exponent := fun l => by rw [hq, mul_nsmul, map_nsmul, X.exponent, nsmul_zero] }, hX⟩

attribute [local irreducible] Computable in
theorem coversMulIdentity_2 {β : ℕ → ℕ} (hβ : Computable β) (frames : NumberFieldZModCarrierCondition) (linear : NumberFieldAlgebraicNumbersCondition)
    (covers : ElimCondition_2 β) (mulIdentity_79 : ComputableEvalIdentityCondition β) (linar : NumberFieldAlgebraicNumbersCondition_4) (formallyUnramifiedLocalization : NumberFieldPrimeCondition_4)
    (liftInProof_7 : SubmoduleSpanCondition_9) : ComputableNumberFieldCondition_13 β := by
  obtain ⟨k, hk, powEqDet, covers⟩ := covers.computableGtFactorial 6
  obtain ⟨B, hB, mulIdentity_79⟩ := mulIdentity_79
  have h₁ : Computable fun n => framesInProof (β n) (k n).factorial := by
    unfold framesInProof denseInProof
    fun_prop
  have h₂ : Computable fun n => B n (framesInProof (β n) (k n).factorial) := hB.comp .id h₁
  obtain ⟨D, hD, eq⟩ : ∃ D : ℕ → ℕ, Computable D ∧ ∀ n, framesInProof_2 (β n) n (k n).factorial
      (B n (framesInProof (β n) (k n).factorial)) + n * B n (framesInProof (β n) (k n).factorial) *
        (2 * framesInProof (β n) (k n).factorial ^ 2) + B n (framesInProof (β n) (k n).factorial) = D n :=
    ⟨_, AlgebraicNumberSetting.affineHeightIdeal.add (AlgebraicNumberSetting.affineHeightIdeal.add (computableGt_41 hβ (by fun_prop) h₂) (AlgebraicNumberSetting.affineHeightIdeal.mul (AlgebraicNumberSetting.affineHeightIdeal.mul .id h₂)
      (AlgebraicNumberSetting.affineHeightIdeal.mul (.const 2) (AlgebraicNumberSetting.affineHeightIdeal.pow h₁ (.const 2))))) h₂, fun _ => rfl⟩
  obtain ⟨H, hH, eq'⟩ : ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, 3 ^ (D n * D n) = H n := ⟨_, by fun_prop, fun _ => rfl⟩
  refine ⟨fun n => (H n * H n) ^ H n * 2 ^ H n * H n ^ H n + H n + ((k n).factorial + D n + D n), by fun_prop,
    fun K _ n A hn hd metricStrictBound ⟨d₂, good⟩ => ?_⟩
  have d₁ := hd.trans (min_le_left _ _)
  have hK := And.intro (hd.trans (min_le_right _ _)) metricStrictBound
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : AlgebraicNumbers →+* ℂ := (IsAlgClosed.lift : AlgebraicNumbers →ₐ[ℚ] ℂ)
  obtain ⟨F⟩ := ((frames K).2 A e).1
  obtain ⟨X, cover⟩ := covers n K A e _ F d₁ d₂ hK good
  have k₀ := X.ne_zero
  obtain ⟨c, ω, c₀, h, low⟩ := mulIdentity_79 n (framesInProof (β n) (k n).factorial) K A e _ F d₁ d₂ hK good _
    (framesInProof (dim A) (k n).factorial) X (by unfold framesInProof denseInProof; positivity)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (mulLeMulPowLePowLeftLe (by omega) d₂)))
    ((dvd_mul_right _ _).mul_right _) cover
  obtain ⟨m, C, p, q, r, -⟩ := existsComputableNumberField frames linear linar liftInProof_7 cover d₂ hn hK.1
    ((formallyUnramifiedLocalization K n).2 fun p _ lt q => lt.not_ge
      ((Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans metricStrictBound))
    ⟨le_rfl, good⟩ c₀ h low (eq n) (eq' n)
  exact ⟨_, m, C, .trans (by decide) (Nat.factorial_dvd_factorial (powEqDet n)), p, q, r⟩

end ExplicitAbelianVarieties

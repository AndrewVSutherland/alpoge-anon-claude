import P.EffectiveAbelianVarieties.AnalyticCones.PadicAlgClEqOne
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.Inj
import P.EffectiveAbelianVarieties.AnalyticCones.ValuationSubring
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.ComplLinearMap

open AlgebraicNumberSetting AllData ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 Matrix Module
noncomputable section
namespace ThetaConstants.repEqZero

variable {K M : snocLast} {A B C : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers} {g : ℕ} {X : Ab M e ε (Fin g)}
  {π : ZmultiplesCarrier (Fin g) →+ AllData.MatrixMvPolynomialMatrixZeroLocus A}
variable {T : ZmultiplesCarrier (subringAlgebraicNumbers (Fin g)) ≃ₗ[ℚ] ZmultiplesCarrier (subringAlgebraicNumbers (Fin g))} {l : ℕ}

theorem AevalMatrixCondition.lift (h : KerIsOfFinAddOrderRangeKerData A X π) (z : AevalMatrixCondition π.ker T l) {γ : DualCondition K} (f : subgroupRingAut A ε γ) :
    ∃ c : ℕ, c ≠ 0 ∧ ∀ (N : ℕ) (U : ZmultiplesCarrier (Fin g) →ₗ[ℚ] ZmultiplesCarrier (Fin g)), c ∣ N →
      (∀ a, π (N • a) = 0 → γ • π a = π (U a) ∧
        ∀ b, π (N • b) = 0 → γ.1 (ε (subIsSymm a b)) = ε (subIsSymm (U a) (U b))) →
      ∀ a, 8 • a ∈ ChartsAndUniformization.submoduleInProof_19 _ → T.symm (toFunMapAdd_2 (fun _ : Fin 8 => U) (T a)) - a ∈ ChartsAndUniformization.submoduleInProof_19 _ := by
  obtain ⟨k₁, m, m0, k₂⟩ := h.ker
  have t := X.avImpl.matrixInProof_21 2 le_rfl
  obtain ⟨c, hc⟩ : ∃ c, c = m * (m * 8) := ⟨_, rfl⟩
  have c0 : c ≠ 0 := by rw [hc]; positivity
  refine ⟨c, c0, fun N U ⟨d, hd⟩ u a ha => ?_⟩
  have lv : ∀ {j : ℕ} {a}, j ∣ c → π (j • a) = 0 → π (N • a) = 0 := fun ⟨i, p⟩ q => by
    rw [hd, p, mul_assoc, mul_comm, mul_smul, map_nsmul, q, smul_zero]
  have l1 : ∀ {a}, π a = 0 → π (N • a) = 0 := fun q => by rw [map_nsmul, q, smul_zero]
  have u1 : ∀ {a}, π a = 0 → π (U a) = 0 := fun q => by rw [← (u _ (l1 q)).1, q, smul_zero]
  have hIsUnitEqFrame : ∀ a, π (8 • a) = 0 → π (U a - a) = 0 := fun a q => by
    rw [map_sub, ← (u _ (lv ⟨m * m, by rw [hc]; ring⟩ q)).1, f.1 _ (map_nsmul π 8 a ▸ q), sub_self]
  obtain ⟨y, hy⟩ : ∃ y : ZmultiplesCarrier (Fin g) →ₗ[ℚ] ZmultiplesCarrier (Fin g), ∀ a, y (8 • a) = U a - a :=
    ⟨(8 : ℚ)⁻¹ • (U - LinearMap.id), fun a => by
      rw [map_nsmul, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
      norm_num⟩
  convert z.keep y (fun x q => ?_) (fun x q b hb => ?_) _ ha using 1
  · refine T.injective (aEqB_76 fun i => ?_)
    rw [map_sub, T.apply_symm_apply, T.apply_symm_apply, map_sub, blockDiagonalEq, blockDiagonalEq, map_nsmul T,
      map_nsmul (continuousLinearMapProj i), hy]
  · obtain ⟨x, rfl⟩ := aIdentity_19 (m := 8) (by decide) x
    exact hy x ▸ hIsUnitEqFrame x q
  obtain ⟨x, rfl⟩ := aIdentity_19 (m := 8) (by decide) x
  have x1 : π (c • x) = 0 := by
    rw [hc, mul_smul, mul_smul]
    exact k₂ _ (aMemSubmodule_3 fun w p => by
      simpa only [linearMapIdentity, map_nsmul, LinearMap.smul_apply, smul_comm m 8] using q _ (k₂ w p))
  obtain ⟨b, rfl⟩ := aIdentity_19 c0 b
  have b1Impl : c • γ⁻¹ • π b = 0 := by rw [← smul_comm, ← map_nsmul, hb, smul_zero]
  obtain ⟨s, hs⟩ := h.gEqInl _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨c, Nat.pos_of_ne_zero c0, b1Impl⟩)
  rw [← hs, ← map_nsmul] at b1Impl
  have w1Impl : π (b - U s) = 0 := by
    rw [map_sub, ← (u _ (lv dvd_rfl b1Impl)).1, hs, smul_inv_smul, sub_self]
  obtain ⟨v, hvImpl⟩ := aIdentity_19 (m := 8) (by decide) (c • s)
  obtain ⟨z₁, e₁⟩ := NatCastPosMemZmultiplesIffTheory.zIdentity_10 (k₁ (u1 x1)) (k₁ w1Impl)
  obtain ⟨z₂, e₂⟩ := NatCastPosMemZmultiplesIffTheory.zIdentity_10 (k₁ x1) (k₁ w1Impl)
  obtain ⟨z₃, e₃⟩ := q _ (hIsUnitEqFrame v (hvImpl ▸ b1Impl))
  obtain ⟨hLtTwoPowSelf, e₄⟩ := q _ b1Impl
  have e₅ := (u x (lv dvd_rfl x1)).2 _ (l1 b1Impl)
  have e₆ : subIsSymm x (c • s) = hLtTwoPowSelf * (1 / 8) := by
    rw [← e₄, linearMapIdentity (8 • x), map_nsmul (linearMapInProof_2 _), LinearMap.smul_apply, nsmul_eq_mul, linearMapIdentity]
    ring
  rw [e₆, (NatCastPosMemZmultiplesIffTheory.mulEqPow_12 t _ _).1, map_zpow₀, f.2, ← (NatCastPosMemZmultiplesIffTheory.mulEqPow_12 t _ _).1, ← e₆] at e₅
  have e₇ : ε (subIsSymm (U x) (U (c • s)) - subIsSymm x (c • s)) = 1 := mul_right_cancel₀ (NatCastPosMemZmultiplesIffTheory.mulEqPow_12 t 0 _).2
    (by rw [← t.add, sub_add_cancel, one_mul, e₅])
  obtain ⟨hPowIdentity_23, e₈⟩ := (mulIff_33 _).1 ((X.minpolyIdentity.ex _).symm.trans (by
    rw [two_mul, t.add, e₇, one_mul, map_one]))
  have hSubIdentity_6 := congrArg (fun w => subIsSymm x (U w - w)) hvImpl
  refine ⟨z₁ - z₂ - z₃ + hPowIdentity_23, ?_⟩
  simp only [hy]
  simp only [linearMapIdentity, map_sub, map_nsmul, LinearMap.sub_apply, LinearMap.smul_apply] at e₁ e₂ e₃ e₈ hSubIdentity_6 ⊢
  simp only [nsmul_eq_mul] at e₁ e₂ e₃ e₈ hSubIdentity_6 ⊢
  push_cast at *
  linear_combination e₁ - e₂ - e₃ + e₈ - hSubIdentity_6

end ThetaConstants.repEqZero

end

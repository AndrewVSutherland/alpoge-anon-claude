import P.EffectiveAbelianVarieties.RiemannForms.Factorial
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.ComputablePredComputable
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.InlInrDet
import P.EffectiveAbelianVarieties.RiemannForms.MatrixFromCols
import P.EffectiveAbelianVarieties.ComputableUniformBounds.ComputableCondition2

namespace ExplicitAbelianVarieties

open BotLtDvdMulTheory NumberField Module Real AlgebraicNumberSetting ThetaConstants ThetaConstants.repEqZero subgroupInProof_3

def factorialTowerConst (n : ℕ) : ℕ := factorialInProof_4 n + towerConstImpl (factorialInProof_4 n)

theorem computableInProof_2 : Computable factorialTowerConst := by
  have hc : Computable factorialInProof_4 := by
    unfold factorialInProof_4
    fun_prop
  exact Primrec.nat_add.to_comp.comp hc (computableTowerConst.comp hc)

theorem NumberFieldLogHeightCondition_4.le {g M n B : ℕ} {C : ℕ → ℕ} (h : NumberFieldLogHeightCondition_4 g M C) (hB : ∀ k ≤ factorialTowerConst n, C k ≤ B) {L : snocLast}
    [NumberField L] (y : MatrixRootIntermediateFieldData g M L) (deg : finrank ℚ L ≤ factorialInProof_4 n) {s : ℝ} {a : ℤ} (hs : 0 ≤ s)
    (metricStrictBound : log |(discr L : ℝ)| ≤ towerConstImpl (factorialInProof_4 n) * (s + log |(a : ℝ)| + 1)) :
    Height.logHeight y.y ≤ (factorialTowerConst n * B : ℕ) * (s + log |(a : ℝ)| + 1) := by
  have hD (a : ℤ) : 0 ≤ log |(a : ℝ)| := log_abs (a : ℝ) ▸ log_intCast_nonneg a
  have h1 : (1 : ℝ) ≤ factorialInProof_4 n := Nat.one_le_cast.2 (finrank_pos.trans_le deg)
  rw [Nat.cast_mul, mul_comm _ (B : ℝ), mul_assoc, factorialTowerConst, Nat.cast_add]
  exact (h L y).trans (mul_le_mul (Nat.cast_le.2 (hB _ (deg.trans le_self_add)))
    (by nlinarith [mul_nonneg (factorialInProof_4 n).cast_nonneg (add_nonneg hs (hD a))]) (add_nonneg zero_le_one (hD _))
    B.cast_nonneg)

theorem computableCondition : ComputableCondition_5 := by
  refine ⟨_, computableInProof_2, ?_⟩
  rintro _ M d B C hM h8Impl h hB K _ A S σ U t u hK rfl good x
  obtain ⟨e, rfl⟩ : ∃ e : AlgebraicNumbers →+* ℂ, e.comp (algebraMap K AlgebraicNumbers) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K AlgebraicNumbers := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : AlgebraicNumbers →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := ThetaConstants.K.algebraicNumbersIdentity_2 e
  obtain ⟨_, _, X, ρ, k⟩ := existsNumberField (g := GaloisIsCommMonObjOfIsProperOfTheory.dim A) (comapIffValuation A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, hLtTwoPowSelf, hPowIdentity_23, hPowIdentity_26⟩ := aevalAevalEqEvalEval (n := Fin (8 * GaloisIsCommMonObjOfIsProperOfTheory.dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, P, p₁, p₂, p₃⟩ := matrixFromCols_3 k z.sg z₂ z₃ hPowIdentity_23 hLtTwoPowSelf hPowIdentity_26 (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  obtain ⟨L, _, y, rfl, deg, metricStrictBound⟩ := liftNumberField (n := GaloisIsCommMonObjOfIsProperOfTheory.dim A + M + d) (hK.trans (by omega))
    (by omega) hM (by omega) h8Impl good z (by omega) one_ne_zero (by omega) fun γ a b => z₁ γ ⟨b, a⟩
  exact ⟨L, inferInstance, y, N, P, deg.trans le_self_add, p₁, p₂, p₃, h.le hB y deg (by positivity) metricStrictBound⟩

theorem computableCondition_3 : ComputableCondition_13 := by
  refine ⟨_, computableInProof_2, ?_⟩
  rintro _ M d m B C hM h8Impl hm h hB K _ A S σ U t u Ω N hK rfl good x mvPowerSeriesPderiv hN ker exp
  obtain ⟨e, ε, _, _, X, ρ, b, rfl, -, q⟩ := inlInrDet (A := comapIffValuation A) (g := GaloisIsCommMonObjOfIsProperOfTheory.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ mvPowerSeriesPderiv hN hm ker exp
  obtain ⟨L, _, y, e, deg, metricStrictBound⟩ := liftNumberField (n := GaloisIsCommMonObjOfIsProperOfTheory.dim A + M + d + m) (hK.trans (by omega))
    (by omega) hM (by omega) h8Impl good (b.detNeAlgebraMap hm q) (by omega) hm (by omega) fun _ => b.natDegreeEqQ hm q
  exact ⟨L, inferInstance, y, e, deg.trans le_self_add, h.le hB y deg (by positivity) metricStrictBound⟩

end ExplicitAbelianVarieties

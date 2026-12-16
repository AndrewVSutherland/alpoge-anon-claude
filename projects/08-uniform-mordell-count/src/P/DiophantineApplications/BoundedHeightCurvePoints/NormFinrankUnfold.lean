module
public import P.DiophantineApplications.BoundedHeightCurvePoints.UniformCondition

@[expose] public section

noncomputable section

namespace Arithmetic.IsDedekindDomainHeightOneSpectrumTheory

open NumberField IsDedekindDomain Real

private theorem finitePlaceEqIdeal_7 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    FinitePlace.mk v x = (Ideal.absNorm v.asIdeal : ℝ) ^ (-vAdd v x) := by
  have hvalImpl : v.valuation F x ≠ 0 := by simpa using hx
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', vAdd, neg_neg,
    WithZeroMulInt.toNNReal_neg_apply _ hvalImpl]
  push_cast
  congr 1
  obtain ⟨k, hk⟩ : ∃ k : ℤ, WithZero.exp k = v.valuation F x := ⟨_, WithZero.exp_log hvalImpl⟩
  revert hvalImpl
  rw [← hk]
  intro hvalImpl
  rfl

theorem normFinrankUnfold : NumberFieldHeightOneSpectrum_49 := by
  intro F _ _ v x hx
  have hN : 0 ≤ normFinrank v := by
    unfold normFinrank
    exact Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).le)
  rw [finitePlaceEqIdeal_7 v hx, Real.posLog, Real.log_zpow, max_mul_of_nonneg _ _ hN,
    zero_mul]
  push_cast
  rfl

end Arithmetic.IsDedekindDomainHeightOneSpectrumTheory

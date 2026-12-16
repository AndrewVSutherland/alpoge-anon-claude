import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.EvalGtIdentity
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.ExistsHeightOneSpectrumAsIdeal

namespace AllData.AlgebraicNumbersCondition

open NumberField AlgebraicNumberSetting
variable {K : snocLast}
variable [NumberField K] {w : MatrixSubmoduleArithmeticAction K}

theorem powIdentity_254 (E : RankMatrixCondition w) {N q : ℕ} (hw : ¬ Dv w N) {g : RingAut AlgebraicNumbers} (hg : SubalgebraMatrixCondition E.e q g)
    {z : AlgebraicNumbers} (hz : z ^ N = 1) : g z = z ^ q := by
  rw [E.valuationIff_4, Int.natCast_dvd_natCast] at hw
  by_contra e
  have h1 := hg z (PadicAlgClNormedFieldTheory.normEqOne_10 hw (by rw [← map_pow, hz, map_one])).le
  rw [map_sub] at h1
  exact (PadicAlgClNormedFieldTheory.oneLeNorm_15 hw (by rw [← map_pow, ← map_pow, hz, map_one, map_one])
    (by rw [← map_pow, pow_right_comm, hz, one_pow, map_one])
    fun e' => e (E.e.injective e')).not_gt h1

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {ρ : Representation R (DualCondition K) M}
end AllData.AlgebraicNumbersCondition

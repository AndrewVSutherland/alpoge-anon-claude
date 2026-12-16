import P.ArithmeticHyperbolicity.ModelsAndBlowups.HcoefMinpolyMonic
import P.ArithmeticHyperbolicity.ModelsAndBlowups.MvPolynomial4

open Arithmetic.Hyperbolic Arithmetic.V.SchemeSetting MvPolynomial

namespace Arithmetic.Hyperbolic.NextCoeffExistsIntegralMultiplesTheory

variable {k K F : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {m : ℕ} {ξ : Fin (m + 1) → K}
  [Algebra (MvPolynomial (Fin (m + 1)) k) K] [Field F] [Algebra (MvPolynomial (Fin (m + 1)) k) F]
  [IsFractionRing (MvPolynomial (Fin (m + 1)) k) F] [Algebra F K]
  [IsScalarTower (MvPolynomial (Fin (m + 1)) k) F K] [FiniteDimensional F K]

omit [CharZero k] [Algebra k K] [IsFractionRing (MvPolynomial (Fin (m + 1)) k) F]
  [FiniteDimensional F K] in
theorem traceEqAlgebraMap_2 (q : MvPolynomial (Fin (m + 1)) k) (w : K) :
    Algebra.trace F K (algebraMap (MvPolynomial (Fin (m + 1)) k) K q * w) =
      algebraMap (MvPolynomial (Fin (m + 1)) k) F q * Algebra.trace F K w := by
  rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin (m + 1)) k) F K, ← Algebra.smul_def,
    LinearMap.map_smul, smul_eq_mul]

theorem rLeCard_3 (nextCoeffInProof : AlgebraicIndependentDominates) (hξ : AlgebraicIndependent k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin (m + 1)) k) K p = aeval ξ p)
    {ι : Type} [Fintype ι] (bv : ι → K) (Δ : MvPolynomial (Fin (m + 1)) k) (hΔ : Δ ≠ 0)
    (hSpanGtWithLp : ∀ z : K, (∀ a, Algebra.trace F K (z * bv a) ∈
      (algebraMap (MvPolynomial (Fin (m + 1)) k) F).range) →
        IsIntegral (MvPolynomial (Fin (m + 1)) k)
          (algebraMap (MvPolynomial (Fin (m + 1)) k) K Δ * z))
    {C0 : ℕ} (hC0Impl : ∀ a, ContDiffOnContinuousOnCondition k ξ C0 (bv a)) (Y : Model k K) (h : MvPolynomial (Fin (m + 1)) k)
    (listHeightLog : h ≠ 0) (hhx : ∀ b, IsIntegral (MvPolynomial (Fin (m + 1)) k)
      (algebraMap (MvPolynomial (Fin (m + 1)) k) K h * Y.x b))
    {E j i r : ℕ} (s : Fin r → K) (h0 : ∀ t, WittVectorMvPolynomialCondition k Y.x ξ E j t → t = 0)
    (hlinImpl : LinearIndependent k s) (hs : ∀ a, WittVectorMvPolynomialCondition k Y.x ξ E (j + i) (s a)) :
    r ≤ Fintype.card ι * (i * (j + i + C0 + 1) ^ m) := by
  classical
  have : Infinite k := Infinite.of_injective _ Nat.cast_injective
  have hinj := injectiveAlgebraMap_5 hξ hφ
  have hInjectiveEqAlgebraMap_3 := IsFractionRing.injective (MvPolynomial (Fin (m + 1)) k) F
  obtain ⟨a, ha⟩ := mvPolynomialDvdQ (mul_ne_zero hΔ listHeightLog)
  have hlpImpl : Prime (X 0 - C a : MvPolynomial (Fin (m + 1)) k) := primeMvPolynomial a
  have hlg : ¬ (X 0 - C a) ∣ Δ * h ^ E := by
    intro hd
    rcases hlpImpl.dvd_or_dvd hd with h1 | h1
    · exact ha (dvd_mul_of_dvd_left h1 _)
    · exact ha (dvd_mul_of_dvd_right (hlpImpl.dvd_of_dvd_pow h1) _)
  have htrImpl : ∀ w, ContDiffOnContinuousOnCondition k ξ (j + i) w → ∀ e, ∃ p : MvPolynomial (Fin (m + 1)) k,
      p.totalDegree ≤ j + i + C0 ∧ Algebra.trace F K (w * bv e) =
        algebraMap (MvPolynomial (Fin (m + 1)) k) F p :=
    fun w hw e => totalDegreeEqAlgebraMap nextCoeffInProof hξ hφ (hw.mul (hC0Impl e))
  choose p hpdeg hp using fun α => htrImpl (s α) (WittVectorMvPolynomialCondition.mvPolynomialEqAdjoin Y (hs α))
  let v : Fin r → (ι × (Fin i × (Fin m → Fin (j + i + C0 + 1))) → k) :=
    fun α etaleLam => mvPolynomialInProof_247 a i (j + i + C0) (p α etaleLam.1) etaleLam.2
  by_contra hr
  rw [not_le] at hr
  have hnot : ¬ LinearIndependent k v := by
    intro hvImpl
    have := hvImpl.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
      Fintype.card_fun] at this
    omega
  obtain ⟨c, hc, α0, hα0⟩ := Fintype.not_linearIndependent_iff.1 hnot
  have hzs : WittVectorMvPolynomialCondition k Y.x ξ E (j + i) (∑ α, algebraMap k K (c α) * s α) :=
    WittVectorMvPolynomialCondition.algebraMapInProof_64 c s hs
  have hz0Impl : ∑ α, algebraMap k K (c α) * s α ≠ 0 := by
    intro hz
    have := Fintype.linearIndependent_iff.1 hlinImpl c (by simpa [Algebra.smul_def] using hz)
    exact hα0 (this α0)
  choose primrecGtEncode traceInProof_11 hpz using htrImpl _ (WittVectorMvPolynomialCondition.mvPolynomialEqAdjoin Y hzs)
  have hFinrankEqBy_2 : ∀ c : k, algebraMap k K c = algebraMap (MvPolynomial (Fin (m + 1)) k) K (C c) :=
    fun c => by rw [hφ, aeval_C]
  have hSumIdentity_54 : ∀ e, primrecGtEncode e = ∑ α, C (c α) * p α e := by
    intro e
    apply hInjectiveEqAlgebraMap_3
    rw [← hpz e, map_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [RingHom.map_mul (algebraMap _ F), ← hp α e, hFinrankEqBy_2, mul_assoc, traceEqAlgebraMap_2]
  have hlowImpl : ∀ e, mvPolynomialInProof_247 a i (j + i + C0) (primrecGtEncode e) = 0 := by
    intro e
    funext t
    have := congrFun hc (e, t)
    rw [hSumIdentity_54 e, map_sum]
    simpa [v, C_mul', map_smul] using this
  have hdvd : ∀ e, (X 0 - C a) ^ i ∣ primrecGtEncode e := fun e => mvPolynomialDvdP (traceInProof_11 e) (hlowImpl e)
  choose q hq using hdvd
  have hAlgebraMapNeZero : algebraMap (MvPolynomial (Fin (m + 1)) k) K (X 0 - C a) ≠ 0 :=
    (map_ne_zero_iff _ hinj).2 hlpImpl.ne_zero
  set z := ∑ α, algebraMap k K (c α) * s α with algebraMapInProof_189
  set u := (algebraMap (MvPolynomial (Fin (m + 1)) k) K (X 0 - C a) ^ i)⁻¹ * z with starProjectionInProof
  have hzu : z = algebraMap (MvPolynomial (Fin (m + 1)) k) K (X 0 - C a) ^ i * u := by
    rw [starProjectionInProof, mul_inv_cancel_left₀ (pow_ne_zero _ hAlgebraMapNeZero)]
  have hIsUnitEqWittVector : IsIntegral (MvPolynomial (Fin (m + 1)) k)
      (algebraMap (MvPolynomial (Fin (m + 1)) k) K Δ * u) := by
    apply hSpanGtWithLp
    intro e
    refine ⟨q e, ?_⟩
    have h1 := hpz e
    rw [hq e, RingHom.map_mul (algebraMap _ F), hzu, mul_assoc, ← map_pow (algebraMap _ K),
      traceEqAlgebraMap_2] at h1
    exact (mul_left_cancel₀ ((map_ne_zero_iff _ hInjectiveEqAlgebraMap_3).2 (pow_ne_zero _ hlpImpl.ne_zero)) h1).symm
  have hus : WittVectorMvPolynomialCondition k Y.x ξ E j u := by
    intro b
    change ContDiffOnContinuousOnCondition k ξ j _
    refine hcoefMinpolyMonic (F := F) nextCoeffInProof hξ hφ hlpImpl (mvPolynomialEqOne_11 a) hlg (i := i) ?_ ?_
    · have := hzs b
      rw [hzu, mul_assoc] at this
      exact this
    · have : algebraMap (MvPolynomial (Fin (m + 1)) k) K (Δ * h ^ E) * (u * Y.x b ^ E) =
          (algebraMap (MvPolynomial (Fin (m + 1)) k) K Δ * u) *
            (algebraMap (MvPolynomial (Fin (m + 1)) k) K h * Y.x b) ^ E := by
        rw [map_mul, map_pow]
        ring
      rw [this]
      exact hIsUnitEqWittVector.mul ((hhx b).pow E)
  apply hz0Impl
  rw [hzu, h0 u hus, mul_zero]

end Arithmetic.Hyperbolic.NextCoeffExistsIntegralMultiplesTheory

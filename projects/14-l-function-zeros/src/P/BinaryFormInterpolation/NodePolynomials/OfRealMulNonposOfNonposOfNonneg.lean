module

public import P.BinaryFormInterpolation.NodePolynomials.Delta
public import P.BinaryFormInterpolation.NodePolynomials.RelEqENNReal
public import P.BinaryFormInterpolation.NodePolynomials.RelLeENNReal2

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial

namespace NodeInjInjectiveNodeData

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInjInjectiveNodeData A k)

def subInProof_137 (ℓ : Nat.Primes) (𝔟 : SaturatedFamily A.M) (b i : ℕ) : (A.pl ℓ).T.Sub (Fin b × Fin k) :=
  SubmoduleSystem.Sub.pi fun v => (A.realize ℓ (𝔟.supportMemIdeal (F.E.g v) b)).map (polyMulMatrix (((F.univErase v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i) b b)

theorem eNNRealLeRel_6 (ℓ : Nat.Primes) {𝔟 : SaturatedFamily A.M} (hConstBound : 𝔟.HasFiniteDegree) {b i : ℕ} (hb : 1 ≤ b) (hbiImpl : b ≤ i)
    (hi : i ≤ 2 * F.intermediateFieldFrame) {ε : ℝ} (hε : 0 < ε) : ∃ e : ℕ,
      ENNReal.ofReal (𝔟.rank * (i * b - (b : ℝ) ^ 2 / 2) * ∑ v, (padicValInt ℓ (F.metricStrictBound v) : ℝ)) ≤
        (A.pl ℓ).T.rel ((A.realize ℓ (𝔟.b e)).map (F.matrixInProof_231 b e)) (F.subInProof_137 ℓ 𝔟 b i) +
          ENNReal.ofReal (∑ v, F.padicValIntInProof_3 ℓ v * ZeroFreeHalfPlane.valuationIdentity ℓ 𝔟 (F.node v : ZMod ℓ) b) + ENNReal.ofReal ε := by
  obtain ⟨e, he⟩ := OfRealSumOfNonnegNodeTheory.relLeENNReal_9 F ℓ hConstBound hb hbiImpl hi hε
  refine ⟨e, ?_⟩
  have hU := OfRealSumOfNonnegNodeTheory.relEqENNReal_39 F ℓ 𝔟 b i
  have htriImpl := MeasuredSubmoduleSystem.relBound_2 (A.pl ℓ).T.toMeasuredSubmoduleSystem
    (SubmoduleSystem.Sub.pi fun v => A.realize ℓ (𝔟.supportMemIdeal (F.E.g v) b))
    ((A.realize ℓ (𝔟.b e)).map (F.matrixInProof_231 b e) ⊔ F.subInProof_137 ℓ 𝔟 b i) (F.subInProof_137 ℓ 𝔟 b i)
  rw [MeasuredSubmoduleSystem.relIdentity] at htriImpl
  unfold subInProof_137 at htriImpl ⊢
  rw [hU] at htriImpl
  set s : ℝ := ∑ v, (padicValInt ℓ (F.metricStrictBound v) : ℝ) with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun v _ => Nat.cast_nonneg _
  have hCastLEEqLeIffValLeVal : (b : ℝ) ≤ i := by exact_mod_cast hbiImpl
  have hb0Impl : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hq : 0 ≤ (i * b - (b : ℝ) ^ 2 / 2) := by nlinarith
  rcases lt_or_ge 𝔟.rank 0 with hr | hr
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hr.le hq) hs0)]
    exact zero_le
  · have hy : 0 ≤ 𝔟.rank * ((b : ℝ) ^ 2 / 2) * s := by positivity
    have hx : 0 ≤ 𝔟.rank * (i * b - (b : ℝ) ^ 2 / 2) * s := by positivity
    have hsum : 𝔟.rank * (i * b) * s = 𝔟.rank * (i * b - (b : ℝ) ^ 2 / 2) * s + 𝔟.rank * ((b : ℝ) ^ 2 / 2) * s := by
      ring
    rw [hsum, ENNReal.ofReal_add hx hy] at htriImpl
    have h2 := htriImpl.trans (add_le_add he le_rfl)
    have hfin : ENNReal.ofReal (𝔟.rank * ((b : ℝ) ^ 2 / 2) * s) ≠ ⊤ := ENNReal.ofReal_ne_top
    refine (ENNReal.add_le_add_iff_right hfin).1 ?_
    calc ENNReal.ofReal (𝔟.rank * (i * b - (b : ℝ) ^ 2 / 2) * s) + ENNReal.ofReal (𝔟.rank * ((b : ℝ) ^ 2 / 2) * s)
        ≤ _ := h2
      _ = _ := by ring

end NodeInjInjectiveNodeData

end ArtinLSeries.NodeInterpolation

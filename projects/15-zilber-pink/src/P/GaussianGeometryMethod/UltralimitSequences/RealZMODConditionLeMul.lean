module

public import P.GaussianGeometryMethod.UltralimitSequences.DistLePow
public import P.GaussianGeometryMethod.UltralimitSequences.TowerConstants
import P.GaussianGeometryMethod.UltralimitSequences.IndepFun
import P.GaussianGeometryMethod.UltralimitSequences.PowBound

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits

namespace UltrafilterFilterAtTopUniformOnData
variable {R : UltrafilterFilterAtTopUniformOnData} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem existsRealZMODConditionPiecewise {Z Z₂ : σ → submoduleProjectiveVarieties} {z} (h : R.LocMeasureCondition_2 Z z) (h₂ : R.LocMeasureCondition_2 Z₂ z) (Q : σ → ℕ → ℕ)
    (hQ : ∀ α, ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q α i ∧ R.J i * Q α i ≤ Real.exp (z α i))
    (hc : ∀ α, R.RealZMODCondition (Q α) (Z α) (Z₂ α)) :
    ∃ Z₃ : σ → submoduleProjectiveVarieties, (∀ α, R.RealZMODCondition (Q α) (Z α) (Z₃ α) ∧ R.RealZMODCondition (Q α) (Z₂ α) (Z₃ α)) ∧
      ∀ s : Finset σ, R.LocMeasureCondition_2 (s.piecewise Z₃ Z) z ∧ R.LocMeasureCondition_2 (s.piecewise Z₃ Z₂) z := by
  obtain ⟨C, -, hC, h1, h2⟩ := ILeSqrtOfSqLeTheory.locSubsetPiecewise h h₂ Q hQ hc Finset.univ
  exact ⟨C, fun α => ⟨hC α, ILeSqrtOfSqLeTheory.realZMODConditionV (ILeSqrtOfSqLeTheory.realZMODCondition (hc α)) (hC α)⟩,
    fun s => ⟨h1 s s.subset_univ, h2 s s.subset_univ⟩⟩

end UltrafilterFilterAtTopUniformOnData

namespace ConeActMulActionDepthData
variable {R : UltrafilterFilterAtTopUniformOnData} (W : ConeActMulActionDepthData R)

theorem realZMODConditionLeMul {σ : Type} [Fintype σ] (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop,
    ∀ (o : σ → Fin R.n) (k : σ → ℕ) {𝔖} {P : ℕ → ℕ} {z : σ → ℕ → ℝ} {Z Z₂ : σ → submoduleProjectiveVarieties},
      (∀ α, (k α : ℝ) ≤ r * T) →
      (∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subInProof i) → W.ValuationCondition 𝔖 P → (∀ α, TowerConstantsImpl R 𝔖 (z α)) →
      R.LocMeasureCondition_2 Z z → R.LocMeasureCondition_2 Z₂ z → (∀ α, R.RealZMODCondition (fun i => P i ^ k α) (Z α) (Z₂ α)) →
      dist (W.ν (.fin P) (W.K Z (elimInProof_19 o fun α => k α)))
        (W.ν (.fin P) (W.K Z₂ (elimInProof_19 o fun α => k α))) ≤ ε * r := by
  classical
  set N : ℝ := (Fintype.card σ : ℝ)
  have hη : 0 < ε / (2 * N + 1) := by positivity
  filter_upwards [ILeSqrtOfSqLeTheory.powBoundInProof_263 (32 * R.n * T * W.z2Impl) (64 * R.n ^ 2 * W.z2Impl)
    (M := √(N * (T ^ 2 * W.z2Impl))) (by positivity) hη] with r ⟨δ, hValueNonneg, hδ, he⟩
  intro o k 𝔖 P z Z Z₂ hk hP hg hz h h₂ hc
  have hJImpl := (R.hJImpl.eventually (eventually_ge_atTop 0)).filter_mono R.hU
  obtain ⟨Z₃, hc₃, hDerivativeIdentity_11⟩ := UltrafilterFilterAtTopUniformOnData.existsRealZMODConditionPiecewise h h₂ (fun α i => P i ^ k α) (fun α => by
    filter_upwards [ProbabilityTheoryMeasurableIdTheory.oneLeExp hP (h.2.1 α) ⌊r * T⌋₊, hP, hJImpl] with i hi hPi _
    have hp := (Finset.mem_filter.1 hPi).2.pos
    have := Nat.pow_le_pow_right hp (Nat.le_floor (hk α))
    exact ⟨Nat.one_le_pow _ _ hp, le_trans (by gcongr) hi.2⟩) hc
  have hs : √(N * ((r * T) ^ 2 * W.z2Impl)) = √(N * (T ^ 2 * W.z2Impl)) * r := by
    rw [show N * ((r * T) ^ 2 * W.z2Impl) = N * (T ^ 2 * W.z2Impl) * r ^ 2 by ring,
      Real.sqrt_mul' _ (by positivity), Real.sqrt_sq (by positivity)]
  have hN : 2 * N * (ε / (2 * N + 1)) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
  have := add_le_add (ILeSqrtOfSqLeTheory.distLeCard_21 W hP hg hz o k (fun s => (hDerivativeIdentity_11 s).1)
    (fun α => (hc₃ α).1) hk hValueNonneg (by linarith) (by positivity) (hs ▸ he))
    (ILeSqrtOfSqLeTheory.distLeCard_21 W hP hg hz o k (fun s => (hDerivativeIdentity_11 s).2) (fun α => (hc₃ α).2) hk hValueNonneg
    (by linarith) (by positivity) (hs ▸ he))
  exact (dist_triangle_right _ _ _).trans
    (this.trans (by nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]))

end ConeActMulActionDepthData
end ArithmeticProofFramework.Ultralimits

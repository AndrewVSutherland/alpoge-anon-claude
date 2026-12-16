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
  obtain ⟨C, -, mvPolynomialBound, hZImpl, hZNotMemLattice⟩ := ILeSqrtOfSqLeTheory.locSubsetPiecewise h h₂ Q hQ hc Finset.univ
  exact ⟨C, fun α => ⟨mvPolynomialBound α, ILeSqrtOfSqLeTheory.realZMODConditionV (ILeSqrtOfSqLeTheory.realZMODCondition (hc α)) (mvPolynomialBound α)⟩,
    fun s => ⟨hZImpl s s.subset_univ, hZNotMemLattice s s.subset_univ⟩⟩

end UltrafilterFilterAtTopUniformOnData

namespace ConeActMulActionDepthData
variable {R : UltrafilterFilterAtTopUniformOnData} (W : ConeActMulActionDepthData R)

theorem realZMODConditionLeMul {σ : Type} [Fintype σ] (T : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ r : ℕ in atTop,
    ∀ (o : σ → Fin R.n) (k : σ → ℕ) {𝔖} {P : ℕ → ℕ} {z : σ → ℕ → ℝ} {Z Z₂ : σ → submoduleProjectiveVarieties}, (∀ α, (k α : ℝ) ≤ r * T) →
      (∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subInProof i) → W.ValuationCondition 𝔖 P → (∀ α, TowerConstantsImpl R 𝔖 (z α)) → R.LocMeasureCondition_2 Z z →
      R.LocMeasureCondition_2 Z₂ z → (∀ α, R.RealZMODCondition (fun i => P i ^ k α) (Z α) (Z₂ α)) →
      dist (W.ν (.fin P) (W.K Z (elimInProof_19 o fun α => k α))) (W.ν (.fin P) (W.K Z₂ (elimInProof_19 o fun α => k α))) ≤
        ε * r := by
  classical
  have hη : 0 < ε / (2 * Fintype.card σ + 1) := by positivity
  filter_upwards [ILeSqrtOfSqLeTheory.powBoundInProof_263 (32 * R.n * T * W.z2Impl) (64 * R.n ^ 2 * W.z2Impl)
    (Real.sqrt_nonneg (Fintype.card σ * (T ^ 2 * W.z2Impl))) hη] with r ⟨δ, hValueNonneg, hδ, he⟩ o k 𝔖 P z Z Z₂ hk hP hg hz h h₂ hc
  obtain ⟨C, mvPolynomialBound, hC⟩ := UltrafilterFilterAtTopUniformOnData.existsRealZMODConditionPiecewise h h₂ _ (fun α => ProbabilityTheoryMeasurableIdTheory.oneLeExp hP (h.2.1 α) (k α)) hc
  have hLe_2 : (32 * R.n * (r * T) + 64 * R.n ^ 2) * W.z2Impl ≤ δ ^ 2 := hδ.trans_eq' (by ring)
  have scale : √(Fintype.card σ * ((r * T) ^ 2 * W.z2Impl)) = √(Fintype.card σ * (T ^ 2 * W.z2Impl)) * r := by
    rw [← Real.sqrt_sq (r.cast_nonneg (α := ℝ)), ← Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq r.cast_nonneg]
    congr 1
    ring
  rw [← scale] at he
  have left := ILeSqrtOfSqLeTheory.distLeCard_21 W hP hg hz o k (fun s => (hC s).1) (fun α => (mvPolynomialBound α).1) hk hValueNonneg hLe_2 (by positivity) he
  have right := ILeSqrtOfSqLeTheory.distLeCard_21 W hP hg hz o k (fun s => (hC s).2) (fun α => (mvPolynomialBound α).2) hk hValueNonneg hLe_2 (by positivity) he
  refine (dist_triangle_right _ _ _).trans ((add_le_add left right).trans ?_)
  calc _ = 2 * Fintype.card σ * (ε / (2 * Fintype.card σ + 1)) * r := by ring
    _ ≤ (2 * Fintype.card σ + 1) * (ε / (2 * Fintype.card σ + 1)) * r := by gcongr; linarith
    _ = ε * r := by field_simp

end ConeActMulActionDepthData
end ArithmeticProofFramework.Ultralimits

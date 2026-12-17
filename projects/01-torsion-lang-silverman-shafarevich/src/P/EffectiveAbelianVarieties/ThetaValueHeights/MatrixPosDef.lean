import P.EffectiveAbelianVarieties.ThetaValueHeights.ExplicitInequalities
import P.EffectiveAbelianVarieties.CoordinateChartHeights.ValuationIdentity
import P.EffectiveAbelianVarieties.ComplexTori.AIdentity

namespace ExplicitAbelianVarieties.ThetaHeights.RealCondition

open ThetaCharacteristics.K GaloisIsCommMonObjOfIsProperOfTheory Matrix CategoryTheory AlgebraicGeometry
open scoped ComplexOrder

variable {K : snocLast} {A : OverSpecGrpGaloisData K} {σ : K →+* ℂ} {m g : ℕ}

private def dotProductMulVecZeroIff (c : MatrixLinearIndependentCondition A.X (Fin m)) : ChartsAndUniformization.OverSpecOpensData A.X (Fin m) :=
  ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

private theorem pEqQ_26 {c : MatrixLinearIndependentCondition A.X (Fin m)} {P Q : Pt A σ} {x : Fin m → ℂ}
    (h : c.AevalIdentityCondition P.xIdentity_2 x) (k : c.AevalIdentityCondition Q.xIdentity_2 x) : P = Q :=
  Pt.ext (congrArg (·.left) (ChartsAndUniformization.OverSpecOpensData.IsHomogeneousCoordsOf.ext (dotProductMulVecZeroIff c) (P := P.hom) (Q := Q.hom) h k))

open Filter Topology in
private theorem vEqZero_27 {Λ : AddSubgroup (Fin g → ℂ)} (hΛ : DiscreteTopology Λ) {v : Fin g → ℂ}
    (hm : ∀ s : ℂ, s • v ∈ Λ) : v = 0 := by
  have o : IsOpen {s : ℂ | s • v = 0} := by
    have := (discreteTopology_iff_isOpen_singleton_zero.1 hΛ).preimage
      (f := fun s : ℂ => (⟨s • v, hm s⟩ : Λ)) (by fun_prop)
    convert this using 1
    ext s
    simp [Subtype.ext_iff]
  obtain ⟨s, hs, s0⟩ : ∃ s : ℂ, s • v = 0 ∧ s ≠ 0 :=
    have hn : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s • v = 0 := nhdsWithin_le_nhds (o.mem_nhds (by simp))
    (hn.and self_mem_nhdsWithin).exists
  exact (smul_eq_zero.1 hs).resolve_left s0

theorem matrixPosDef_5 {u : (Fin g → ℂ) →+ Pt A σ} {H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → Fin m → ℂ}
    (c : MatrixLinearIndependentCondition A.X (Fin m)) (hΛ : ComplexTori.T.PeriodPairMatrixPrimData u.ker) (aevalMemSubmodule_2 : ComplexTori.T.AddSubgroupMatrixWIdentityData u.ker H ϑ)
    (co : ∀ z, c.AevalIdentityCondition (u z).xIdentity_2 (ϑ z)) : H.PosDef := by
  have h₀ : ϑ ≠ 0 := fun e => by
    obtain ⟨j, -, hj, -⟩ := co 0
    exact hj.ne_zero (by rw [e]; rfl)
  obtain ⟨psImpl, -, hk⟩ := aevalMemSubmodule_2.aIdentity hΛ h₀
  have hu : ∀ v, H *ᵥ v = 0 → u v = 0 := fun v hvImpl => by
    have e : ϑ v = ϑ 0 := by simpa using hk v hvImpl 0
    have k : c.AevalIdentityCondition (u v).xIdentity_2 (ϑ 0) := by rw [← e]; exact co v
    rw [← map_zero u]
    exact pEqQ_26 k (co 0)
  have hvImpl : ∀ v, H *ᵥ v = 0 → v = 0 := fun v hvImpl =>
    vEqZero_27 hΛ.1 fun s => hu _ (by rw [mulVec_smul, hvImpl, smul_zero])
  exact posDef_iff_dotProduct_mulVec.2 ⟨psImpl.isHermitian, fun v v0 =>
    (psImpl.dotProduct_mulVec_nonneg v).lt_of_ne' fun e => v0 (hvImpl v (psImpl.dotProduct_mulVec_zero_iff.1 e))⟩

end ExplicitAbelianVarieties.ThetaHeights.RealCondition

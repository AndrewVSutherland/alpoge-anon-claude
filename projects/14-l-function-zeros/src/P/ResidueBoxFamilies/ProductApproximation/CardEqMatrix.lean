module

public import P.ResidueBoxFamilies.ProductApproximation.Matrix2
public import P.ResidueBoxFamilies.ProductApproximation.FinProdFinEquivMin
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.ProductApproximation.OneBound
public import P.ResidueBoxFamilies.ProductApproximation.HUSqrtNonneg

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.SExpBoundDivOneSubOfIntervalTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.CutOutInWeightImpl.LieSubNormalizerClsData ArtinLSeries.CutOutInWeightImpl.PermCondition

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}

theorem mvPolynomialGt_20 {h₀ N₂ N₃ N₄ : ℕ} (F : ℕ → ℕ) {D R o ε : ℝ}
    (s : mvPolynomialInProof_2 w sc h η
      (fun p : Fin N₄ × (((Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃) =>
        FilterExpCondition.matrixInProof_106 r (fun t : Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂) => PostCarrier.rangeFilter_10 η β r h₀ t.1) p.2.1)
      (fun p => 2 ^ F (p.2.1.2 : ℕ)) D R o ε) :
    Nonempty (mvPolynomialInProof_2 w sc h η
      (FilterExpCondition.matrixInProof_106 r fun t : Fin (PostCarrier.topEqMatrix_2 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄) => PostCarrier.rangeFilter_10 η β r h₀ t.1)
      (FilterExpCondition.artinLSeries_13 r F) D R o ε) := by
  classical
  obtain ⟨eK⟩ : Nonempty (((Φ × Fin N₂) × Fin N₃) × Fin N₄ ≃ Fin (Fintype.card Φ * N₂ * N₃ * N₄)) :=
    ⟨((((((Fintype.equivFin Φ).prodCongr (Equiv.refl (Fin N₂))).trans finProdFinEquiv).prodCongr
      (Equiv.refl (Fin N₃))).trans finProdFinEquiv).prodCongr (Equiv.refl (Fin N₄))).trans finProdFinEquiv⟩
  obtain ⟨s', -⟩ := ofApplyGt
    ({ toFun := fun a => ((eK.symm a.1.2).2, (((a.1.1, (eK.symm a.1.2).1.1), a.2), (eK.symm a.1.2).1.2))
       invFun := fun p => ((p.2.1.1.1, eK ((p.2.1.1.2, p.2.2), p.1)), p.2.1.2)
       left_inv := fun a => by simp
       right_inv := fun p => by simp } :
      (Fin (PostCarrier.topEqMatrix_2 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄)) × Fin (r + 1) ≃
        Fin N₄ × (((Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃)) s
  obtain ⟨s'', -⟩ := mvPolynomialInProof_2.existsMvPolynomial
    (P' := FilterExpCondition.matrixInProof_106 r fun t : Fin (PostCarrier.topEqMatrix_2 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄) => PostCarrier.rangeFilter_10 η β r h₀ t.1) (funext fun a => rfl) s'
  exact ⟨s''⟩

theorem cardEqMatrix_3 {h₀ N₂ N₃ N₄ : ℕ} (F : ℕ → ℕ) :
    ∑ α : (Fin (PostCarrier.topEqMatrix_2 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄)) × Fin (r + 1),
        MatrixInProof.wt (FilterExpCondition.matrixInProof_106 r (fun t : Fin (PostCarrier.topEqMatrix_2 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄) =>
          PostCarrier.rangeFilter_10 η β r h₀ t.1) α) η r 0 (FilterExpCondition.logInProof_3 η) * (F α.2 : ℝ) =
      (N₃ * N₄ : ℝ) * ∑ α : (Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
        MatrixInProof.wt (FilterExpCondition.matrixInProof_106 r (fun t : Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂) => PostCarrier.rangeFilter_10 η β r h₀ t.1) α) η r 0
          (FilterExpCondition.logInProof_3 η) * (F α.2 : ℝ) := by
  classical
  have key : ∀ (Λ' : Type) [Fintype Λ'] (G : Fin (PostCarrier.topEqMatrix_2 β r h₀) → Fin (r + 1) → ℝ),
      ∑ a : (Fin (PostCarrier.topEqMatrix_2 β r h₀) × Λ') × Fin (r + 1), G a.1.1 a.2 = (Fintype.card Λ' : ℝ) * ∑ t, ∑ l, G t l := by
    intro Λ' _ G
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Finset.mul_sum]
  have h1 := key (Fin (Fintype.card Φ * N₂ * N₃ * N₄)) (fun (t : Fin (PostCarrier.topEqMatrix_2 β r h₀)) (l : Fin (r + 1)) => MatrixInProof.wt (FilterExpCondition.matrixInProof_106 r (fun t' : Fin (PostCarrier.topEqMatrix_2 β r h₀) => PostCarrier.rangeFilter_10 η β r h₀ t') (t, l)) η r 0 (FilterExpCondition.logInProof_3 η) * (F l : ℝ))
  have h2 := key (Φ × Fin N₂) (fun (t : Fin (PostCarrier.topEqMatrix_2 β r h₀)) (l : Fin (r + 1)) => MatrixInProof.wt (FilterExpCondition.matrixInProof_106 r (fun t' : Fin (PostCarrier.topEqMatrix_2 β r h₀) => PostCarrier.rangeFilter_10 η β r h₀ t') (t, l)) η r 0 (FilterExpCondition.logInProof_3 η) * (F l : ℝ))
  refine Eq.trans h1 (Eq.trans ?_ (congrArg (fun z => (N₃ * N₄ : ℝ) * z) h2).symm)
  rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.SExpBoundDivOneSubOfIntervalTheory

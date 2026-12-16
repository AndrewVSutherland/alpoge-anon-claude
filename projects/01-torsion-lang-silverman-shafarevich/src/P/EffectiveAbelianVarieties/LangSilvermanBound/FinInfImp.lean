import P.EffectiveAbelianVarieties.LangSilvermanBound.AvoidsCenters
import P.EffectiveAbelianVarieties.CoordinateChartHeights.NumberFieldCondition
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.CoverLaw

namespace ExplicitAbelianVarieties.RelativeFormImpl

open ThetaCharacteristics.K ChartsAndUniformization Matrix GaloisIsCommMonObjOfIsProperOfTheory NumberField Height Module SubgroupRingAutMatrixActionData ThetaHeights Arithmetic.AbelianHeights.RelativeForm CategoryTheory AlgebraicGeometry
open scoped Polynomial AlgebraicGeometry

namespace AlgebraicClosureAbelianVariety

variable {K : snocLast} {A : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {m g k : ℕ} {c : MatrixLinearIndependentCondition A.X (Fin m)}
  {u : (Fin g → ℂ) →+ Pt A (e.comp (algebraMap K AlgebraicNumbers))} {Z : MatrixLinearCoverActionData c u k}

theorem actionEqY_3 {X : SubgroupRingAutMatrixActionData g k (GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K))} (hX : Z.MeasureMassUnivIntegrableData X) {σ : GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K)}
    {s : DualCondition K} (hs : ∀ z, σ.1 (e z) = e (s.1 z)) {n : ℕ} (n₀ : n ≠ 0) (h : ∀ P : MatrixMvPolynomialMatrixZeroLocus A, n • P = 0 → s • P = P)
    (y : ZmultiplesCarrier (Fin g) ⧸ X.lattice) (hy : n • y = 0) : X.action σ y = y := by
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
  have tor : n • Z.cover (existsEncArr b) = 0 := by
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← actionEq, ← (hX.periods _)]
    exact SubgroupRingAutMatrixActionData.latticeIff.2 ⟨_, (QuotientAddGroup.eq_zero_iff _).1 (by rw [QuotientAddGroup.mk_nsmul]; exact hy), rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, Pt.map A e rfl P = Z.cover (existsEncArr b) :=
    AllData.pIdentity_3 (A := ThetaConstants.repEqZero.comapIffValuation A) (AllData.isAlgebraicAlgebraicNumbers ChartsAndUniformization.finInf) rfl n₀ tor
  have fixed : s • P = P := h P (AllData.injectiveInProof_3 (ThetaConstants.repEqZero.comapIffValuation A) e rfl
    ((map_nsmul (Pt.map A e rfl) n P).trans ((congrArg (n • ·) hP).trans (tor.trans (map_zero (Pt.map A e rfl)).symm))))
  refine (hX.action σ b b).2 ?_
  change (Z.cover (existsEncArr b)).xIdentity_2 = specMapImpl (σ.1 : ℂ →+* ℂ) ≫ (Z.cover (existsEncArr b)).xIdentity_2
  rw [← hP]
  conv_lhs => rw [← fixed]
  change specMapImpl e ≫ specMapImpl (s.1 : AlgebraicNumbers →+* AlgebraicNumbers) ≫ P.xIdentity_2 = specMapImpl (σ.1 : ℂ →+* ℂ) ≫ specMapImpl e ≫ P.xIdentity_2
  symm
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (specMapImpl · ≫ P.xIdentity_2) (RingHom.ext hs)

end AlgebraicClosureAbelianVariety

theorem finInfImp : AlgebraicClosureAbelianVariety := by
  intro K _ A e m c U t u hu k Z X hX
  refine ⟨fun n n₀ => (AllData.E3.pIdentity_2 (AllData.E3.nsmulAddMonoidHomInProof ChartsAndUniformization.finInf (ThetaConstants.repEqZero.comapIffValuation A) n₀)).imp fun S hS σ hσ => ?_,
    fun w E γ σ good frob hs n y hn hy => ?_⟩
  · obtain ⟨s, hs⟩ := ComplexTori.T.existsIsAlgClosureAlgebraicNumbers e (K := K) fun z hz => σ.2 _ ⟨z, hz, rfl⟩
    exact AlgebraicClosureAbelianVariety.actionEqY_3 hX hs n₀ (hS s fun z hz => e.injective ((hs z).symm.trans (hσ z hz)))
  · have n₀ : n ≠ 0 := by
      rintro rfl
      exact hn (dvd_zero _)
    exact AlgebraicClosureAbelianVariety.actionEqY_3 hX hs n₀ (fun P hP => good γ ⟨E, frob⟩ n P (fun d => hn ((valuationIff_4 E n).1 d)) hP) y hy

end ExplicitAbelianVarieties.RelativeFormImpl

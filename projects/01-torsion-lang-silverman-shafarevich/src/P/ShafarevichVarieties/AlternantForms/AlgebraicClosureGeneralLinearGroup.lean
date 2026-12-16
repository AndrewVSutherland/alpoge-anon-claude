import P.ShafarevichVarieties.AlternantForms.DeriveConstantRatioFlowData
import P.ShafarevichVarieties.GoodReductionOfForms.NormalMinpoly

set_option autoImplicit false
namespace ProjectiveVarieties
open MvPolynomial

theorem baseInProof_3 : InrGtFlowData → SmoothHypersurfaces.CharZeroIsAlgebraicCondition → CharZeroIsAlgClosedCondition_22 → ValuationSubringMvPolynomial_3 → Base := by
  intro evalEqPow aevalEqPolynomial starIdentity_2 sl s N c d k K _ _ _ _ F hF
  have constantCoeffEqAdd := evalEqPow.aevalInProof
  obtain ⟨g, I, hg⟩ := starIdentity_2 s N c d k (AlgebraicClosure K) ⊤ (map (algebraMap K _) F) (fun _ => ValuationSubring.mem_top _) hF
  clear hF
  have hfix : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      map (σ : AlgebraicClosure K →+* AlgebraicClosure K) (map (algebraMap K (AlgebraicClosure K)) F) =
        map (algebraMap K (AlgebraicClosure K)) F := fun σ => by
    rw [map_map]
    congr 2
    ext x
    exact σ.commutes x
  generalize map (algebraMap K (AlgebraicClosure K)) F = F' at hg hfix ⊢
  have hcoImpl : ∀ (D : Derivation k (AlgebraicClosure K) (AlgebraicClosure K)) α,
      (supportMonomial_4 D (aevalInProof g.val F')).coeff α = D ((aevalInProof g.val F').coeff α) :=
    fun D => ((constantCoeffEqAdd s N _ (aevalInProof g.val F')).2.2.2.2.2.2.2.2.2 k D).1
  obtain ⟨p, τ, h1, h2⟩ := SmoothHypersurfaces.IntermediateFieldFiniteDimensional_3.logBound_13 (k := k) (K := K) (L := AlgebraicClosure K)
    (fun D y hy => ((aevalEqPolynomial k _).1 _ y).1 hy D fun _ hs => hs) (aevalInProof g.val F').support
    (fun α => (aevalInProof g.val F').coeff α) (fun D hD α _ σ => by
      have e : aevalInProof (g⁻¹ * Matrix.GeneralLinearGroup.map (σ : AlgebraicClosure K →+* AlgebraicClosure K) g).val
          (aevalInProof g.val F') = map (σ : AlgebraicClosure K →+* AlgebraicClosure K) (aevalInProof g.val F') := by
        rw [(constantCoeffEqAdd s N _ F').2.1, ← Units.val_mul, mul_inv_cancel_left, ((constantCoeffEqAdd s N _ F').2.2.2.2.2.1 _ _).1, hfix]
        rfl
      have hslImpl : CoeffAlgebraMapCondition k ⊤ (aevalInProof g.val F')
          (g⁻¹ * Matrix.GeneralLinearGroup.map (σ : AlgebraicClosure K →+* AlgebraicClosure K) g) I := by
        refine ⟨fun _ _ => ⟨ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩, fun q => ?_, ?_⟩
        · obtain ⟨a, ha⟩ := hg.2.1 q
          refine ⟨a, ?_⟩
          rw [e, coeff_map, ← ha, IsScalarTower.algebraMap_apply k K (AlgebraicClosure K)]
          exact (σ.commutes _).symm
        · rw [e, ((constantCoeffEqAdd s N _ (aevalInProof g.val F')).2.2.2.2.2.1 _ _).2.2.1]
          apply SmoothHypersurfaces.IntermediateFieldFiniteDimensional_3.valuationSubringEqOne_2
          rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, _root_.map_ne_zero]
          intro h0
          have h3 := hg.2.2
          rw [h0, map_zero] at h3
          exact zero_ne_one h3
      obtain ⟨c, -, hc⟩ := (sl s N k _ ⊤ _ _ I hslImpl fun _ => ValuationSubring.mem_top _).1 α
      have h4 := hc D
      rw [e, coeff_map] at h4
      refine Eq.trans h4 (Finset.sum_eq_zero fun β hβ => ?_)
      rw [hD β hβ, mul_zero])
  have z : ∀ α, (0 : LieSubmoduleSubmoduleCondition_2 s N (AlgebraicClosure K)).coeff α = 0 := fun _ => by simp
  refine ⟨p, τ, g, I, h1, hg, fun D => (h2 D).trans ⟨fun h => ?_, fun h α _ => ?_⟩⟩
  · refine MvPolynomial.ext _ _ fun α => (hcoImpl D α).trans (Eq.trans ?_ (z α).symm)
    by_cases hα : α ∈ (aevalInProof g.val F').support
    · exact h α hα
    · rw [notMem_support_iff.1 hα, map_zero]
  · rw [← hcoImpl, h, z]

end ProjectiveVarieties

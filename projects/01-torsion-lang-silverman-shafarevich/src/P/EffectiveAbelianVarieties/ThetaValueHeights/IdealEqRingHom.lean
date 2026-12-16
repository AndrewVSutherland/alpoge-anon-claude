import P.EffectiveAbelianVarieties.ThetaValueHeights.ExplicitInequalities
import P.EffectiveAbelianVarieties.RiemannForms.AlgebraMapAlgebraicNumbers
import P.EffectiveAbelianVarieties.CoordinateChartHeights.ValuationIdentity
import P.EffectiveAbelianVarieties.ComplexTori.Loc

namespace ExplicitAbelianVarieties.ThetaHeights.RealCondition

open ThetaCharacteristics.K GaloisIsCommMonObjOfIsProperOfTheory Matrix CategoryTheory AlgebraicGeometry
open scoped ComplexOrder

variable {K : snocLast} {A : OverSpecGrpGaloisData K} {σ : K →+* ℂ} {m g : ℕ} {U : A.X.left.Opens}

theorem kerInProof {t : Fin (dim A) → Γ(A.X.left, U)} {u : (Fin (dim A) → ℂ) →+ Pt A σ} (hu : OpensSurjSurjectiveData t u) :
    ComplexTori.T.PeriodPairMatrixPrimData u.ker :=
  AllData.allData K (ThetaConstants.repEqZero.comapIffValuation A) U t σ u ⟨hu.1, hu.2, hu.3, hu.4⟩

theorem idealEqRingHom_2 {t : Fin g → Γ(A.X.left, U)} {u : (Fin g → ℂ) →+ Pt A σ} (c : MatrixLinearIndependentCondition A.X (Fin m))
    (hu : OpensSurjSurjectiveData t u) (hΛ : ComplexTori.T.PeriodPairMatrixPrimData u.ker) :
    ∃ (H : Matrix (Fin g) (Fin g) ℂ) (ϑ : (Fin g → ℂ) → Fin m → ℂ), ComplexTori.T.AddSubgroupMatrixWIdentityData u.ker H ϑ ∧
      ∀ z, c.AevalIdentityCondition (u z).xIdentity_2 (ϑ z) := by
  classical
  have vMemLinearMap : ∀ z j, ⊤ ≤ (u z).xIdentity_2 ⁻¹ᵁ c.domain j → ev (u z).xIdentity_2 (c.domain j) (c.ratio j j) = 1 := by
    intro z j h
    rw [c.matrixIdentityEqOne j]
    simp [ev, h]
  let R : Set (Fin g → ℂ) → ((Fin g → ℂ) → Fin m → ℂ) → Prop := fun W q => ∃ j,
    W = {z | ⊤ ≤ (u z).xIdentity_2 ⁻¹ᵁ c.domain j} ∧ q = fun z i => ev (u z).xIdentity_2 (c.domain j) (c.ratio j i)
  let co : ChartsAndUniformization.OverSpecOpensData A.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩
  have hXIdentityIdentity_3 : ∀ x, ∃ j, ⊤ ≤ (u x).xIdentity_2 ⁻¹ᵁ c.domain j := fun x => by
    obtain ⟨y, j, hj, -⟩ := co.existsRelativeInequalityAt (u x).xIdentity_2
    exact ⟨j, hj⟩
  have addBound_2 : ComplexTori.T.AddSubgroupIsOpenDifferentiableOn u.ker R := by
    refine ⟨fun x => ?_, fun W q k => ?_, fun W q W' q' k k' => ?_, fun l hl W q k => ?_⟩
    · obtain ⟨j, hj⟩ := hXIdentityIdentity_3 x
      exact ⟨_, _, hj, j, rfl, rfl⟩
    · obtain ⟨j, rfl, rfl⟩ := k
      refine ⟨(hu.differentiableAtGtTop _ (c.ratio j j)).1, differentiableOn_pi.2 fun i => (hu.differentiableAtGtTop _ (c.ratio j i)).2,
        fun z hz => Filter.Eventually.frequently ?_⟩
      filter_upwards [(hu.differentiableAtGtTop _ (c.ratio j j)).1.mem_nhds hz] with y hy e
      have := congrFun e j
      rw [vMemLinearMap y j hy] at this
      exact one_ne_zero this
    · obtain ⟨j, rfl, rfl⟩ := k
      obtain ⟨j', rfl, rfl⟩ := k'
      refine ⟨fun z => ev (u z).xIdentity_2 (c.domain j') (c.ratio j' j),
        (hu.differentiableAtGtTop _ (c.ratio j' j)).2.mono Set.inter_subset_right, fun z hz => funext fun i => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul]
      exact c.ratio_mul ℂ (u z).xIdentity_2 j j' i hz.1 hz.2
    · obtain ⟨j, rfl, rfl⟩ := k
      have e : ∀ z, u (z + l) = u z := fun z => by
        rw [map_add, (AddMonoidHom.mem_ker).1 hl, add_zero]
      exact ⟨j, by ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, e], by funext z; simp only [e]⟩
  obtain ⟨H, ϑ, aevalMemSubmodule_2, hValuePos_4⟩ := addBound_2.aevalIdentity_4 hΛ
  refine ⟨H, ϑ, aevalMemSubmodule_2, fun z => ?_⟩
  obtain ⟨j, hj⟩ := hXIdentityIdentity_3 z
  obtain ⟨d, d0, hd⟩ := hValuePos_4 _ _ ⟨j, rfl, rfl⟩ z hj
  have e : ϑ z j = d := by
    rw [hd, Pi.smul_apply, smul_eq_mul, vMemLinearMap z j hj, mul_one]
  refine ⟨j, hj, e ▸ d0.isUnit, fun i => ?_⟩
  rw [e, hd, Pi.smul_apply, smul_eq_mul]

end ExplicitAbelianVarieties.ThetaHeights.RealCondition

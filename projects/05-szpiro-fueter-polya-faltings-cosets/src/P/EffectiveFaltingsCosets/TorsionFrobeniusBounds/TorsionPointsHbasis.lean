module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.MvPolynomialIsHomogeneousCondition6Mono
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.AevalEqPolynomial
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.SupportMatrixIffArithmeticAction
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.PointHp
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.AlgOfSizeGtAlgebraMap6
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.AlgOfSizeGtAlgebraMap5
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CoeffConditionMemSubmodule
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Arithmetic.V.EffectiveForm PointConditionCondition_3

theorem torsionPointsHbasis : PointConditionCondition_3 := by
  intro _ G G' hJImpl hT mDifferentiableAt hFPImpl torsionPoints_3 S g θ hS Ω _ _ _ _ _ _ P o ξ T hP hbasis
  classical
  have hG : ValuationCondition G := hJImpl.1
  have liftInProof_39 : Lift G G' := hJImpl.lift
  obtain ⟨_, hdata, -⟩ := id hS
  have hr : S.r + 1 ≤ g := hdata.2.2.2.1
  have hLe_66 : S.ω.g ≤ g := hdata.2.2.2.2.2.1
  have hupImpl : ∀ {x i : ℕ}, x ≤ G^[i] g → i ≤ 99 → x ≤ G' g := fun hx hi => liftInProof_39.le hx hi
  obtain ⟨C, ⟨Γ⟩⟩ := mDifferentiableAt S g θ hS Ω P o ξ T hP hbasis
  have : IsScalarTower S.k C Ω := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply S.k S.E Ω, IsScalarTower.algebraMap_apply S.k S.E C,
      ← IsScalarTower.algebraMap_apply S.E C Ω]
  obtain ⟨Q, η, H, δ, o', b, T', hη, hQ, hSupportMembership_2, -, hδ, hH, hdropHyp, hTotalDegreeLeS⟩ :=
    hFPImpl S (G g) θ (hS.mono (hG.valuationStrictBound_2 g).le) Ω C P o ξ Γ
  subst hδ
  set f := IsScalarTower.toAlgHom S.k C Ω
  have hQf : (S.G.map S.homogeneous f Q).SrcCompatAevalIffTgtData fun l => f (η l) := S.G.pointGtHIdentityGt S.homogeneous f hQ
  have hSmoothTransition : S.ω.AevalCondition o fun l => f (η l) :=
    ⟨hη.1, show f (η o) = 1 by rw [hη.2.1, map_one], fun i => by
      rw [← MvPolynomial.comp_aeval_apply, hη.2.2 i, map_zero]⟩
  have hSubBound_2 : ∀ l, AlgOfSize (G^[3] g) (fun t : T => ξ t) (f (η l)) := fun l =>
    algOfSizeGtAlgebraMap_3 hG hT hbasis Γ (hSupportMembership_2 l)
  obtain ⟨a, w, hw, hfix, heightLeFinrank⟩ := algOfSizeGtAlgebraMap_4 hG hT hS hP hbasis Γ
  have hAlgOfSizeIdentity_24 : ∀ l, AlgOfSize (G^[40] (G^[3] g)) w (f (η l)) := fun l =>
    heightLeFinrank _ (η l) (hG.bLePow 3 g) (hSubBound_2 l)
  obtain ⟨n, hn0Impl, hnle, hHBound⟩ := aevalEqPolynomial_5 P hw hfix hQf hAlgOfSizeIdentity_24 hH
  have hM : G^[40] (G^[3] g) ≤ G^[43] g := hG.powBoundInProof_32 40 le_rfl
  have hn : n ≤ G' g := by
    refine hupImpl (i := 45) (hnle.trans (hG.factorialLeExp (hG.derivIdealSheafIterate_pow_le hM ?_))) (by norm_num)
    exact hr.trans (hG.bLePow 43 g)
  have h2g : 2 * g ≤ G^[1] g := by simpa [two_mul] using hG.add_memInProof (i := 0) le_rfl le_rfl
  have hCardIdentity_14 : 2 * G (G g) ≤ G^[3] g := by
    simpa [two_mul] using hG.add_memInProof (i := 2) (x := G (G g)) (y := G (G g)) le_rfl le_rfl
  obtain ⟨V₁, hV₁, hτ₁⟩ := supportMatrixIffArithmeticAction torsionPoints_3 (hP.mono (by omega : g ≤ 2 * g)) (by omega : 2 * (S.r + 1) ≤ 2 * g)
  have liftInProof_38 : g ≤ G (G g) := (hG.valuationStrictBound_2 g).le.trans (hG.valuationStrictBound_2 (G g)).le
  obtain ⟨V₂, hV₂, hτ₂⟩ := supportMatrixIffArithmeticAction torsionPoints_3 (hTotalDegreeLeS.mono (by omega : G (G g) ≤ 2 * G (G g)))
    (by omega : 2 * (S.r + 1) ≤ 2 * G (G g))
  set V₃ : Finset S.E := Finset.univ.image fun ib : Fin Γ.p × Fin S.ω.g => Γ.lam ib.1 ib.2
  have hp : Γ.p ≤ G g := by have := Γ.card; omega
  have hV₃ : CardExceptionalCondition (G^[2] g) V₃ := by
    refine ⟨Finset.card_image_le.trans ?_, fun t ht => ?_⟩
    · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      exact hG.mulLeMax (i := 1) hp (hLe_66.trans (hG.bLePow 1 g))
    · obtain ⟨⟨i, c⟩, -, rfl⟩ := Finset.mem_image.1 ht
      exact (Γ.hExceptionalGtLam i c).1.mono (hG.bLePow 1 (G g))
  have hV : CardExceptionalCondition (G' g) (V₁ ∪ V₂ ∪ V₃) := by
    refine ((hV₁.mvPolynomialNeAeval_2 hV₂).mvPolynomialNeAeval_2 hV₃).mono (hupImpl (i := 7) ?_ (by norm_num))
    have e1 : G (2 * g) ≤ G^[5] g := hG.up (hG.powBoundInProof_4 h2g) (by norm_num)
    have e2 : G (2 * G (G g)) ≤ G^[5] g := hG.up (hG.powBoundInProof_4 hCardIdentity_14) (by norm_num)
    have e3Impl : G^[2] g ≤ G^[5] g := hG.powLeSize (by norm_num) le_rfl
    have e12Impl := hG.add_memInProof e1 e2
    have hAddMemIdentity_4 := hG.add_memInProof (hG.up e12Impl (le_refl 6)) (hG.up e3Impl (by norm_num : 5 ≤ 6))
    exact hAddMemIdentity_4
  have hDerivationLam : ∀ D : Derivation S.E Ω Ω, (∀ i, ∑ c, Γ.lam i c • S.homogeneousRestrictScalars D P c = 0) → ∀ l, D (f (η l)) = 0 := by
    intro D hD l
    have hu := (Γ.kernel D).2 hD
    have halg := (Γ.closure (f (η l))).1 ⟨η l, rfl⟩
    exact FiniteOfAlgebraicIndependentOreTheory.valueEqZero_34 (D.restrictScalars ℚ)
      (S := Set.range fun i => algebraMap C Ω (Γ.u i)) (by rintro _ ⟨i, rfl⟩; exact hu i) halg
  have hHbasis_14 : ∀ τ : S.E ≃ₐ[S.k] S.E, (∀ t ∈ V₁ ∪ V₂ ∪ V₃, τ t = t) → ∀ x,
      (x ∈ S.supportMatrix P ↔ S.arithmeticActionImpl τ x ∈ S.supportMatrix P) ∧ (x ∈ H ↔ S.arithmeticActionImpl τ x ∈ H) := by
    intro τ hτ x
    refine ⟨hτ₁ τ (fun t ht => hτ t (by simp [ht])) x, ?_⟩
    have h2 := hτ₂ τ (fun t ht => hτ t (by simp [ht])) x
    rwa [hH] at h2
  exact ⟨
    { H := H
      Q := S.G.map S.homogeneous f Q
      η := fun l => f (η l)
      p := Γ.p
      lam := Γ.lam
      n := n
      V := V₁ ∪ V₂ ∪ V₃
      sized := hP.mono (hupImpl (i := 0) le_rfl (by norm_num))
      basis := hbasis
      hasImpl := ⟨hSmoothTransition, hQf, fun l => (hSubBound_2 l).mono (hupImpl le_rfl (by norm_num))⟩
      hSupportMatrixEqH := hH
      sizeIdentity_3 := ⟨o', b, T', hTotalDegreeLeS.mono (hupImpl (i := 2) le_rfl (by norm_num))⟩
      le := hdropHyp
      divisibleImpl := pointHp _ hH
      index := ⟨hn0Impl, hn, hHBound⟩
      constants := ⟨hV, hp.trans (hupImpl (i := 1) le_rfl (by norm_num)), fun i c =>
        Finset.mem_union_right _ (Finset.mem_image.2 ⟨(i, c), Finset.mem_univ _, rfl⟩)⟩
      frame := Γ.constant
      hValueEqZero_4 := hDerivationLam
      ofBasisInProof := hHbasis_14 }⟩

end Corollaries.LogCotangent

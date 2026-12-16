import P.TranscendenceValuations.ComputableDegreeBounds.PreIrreducible
import P.TranscendenceValuations.ComputableDegreeBounds.AndCongrRightMapEqZero
import P.TranscendenceValuations.ComputableDegreeBounds.DepIdentity

set_option autoImplicit false
noncomputable section
namespace UniformPoints.IsTranscendenceBasisTopTheory
open MvPolynomial IntermediateField Set
open UniformBoundedness.ReductionModP.J (evalInProof)
open SmoothHypersurfaces.EffectiveFormImpl (ValCondition SubmonoidMatrixSubmoduleIdealData)

theorem uniformPoints_28 (aMemE : UniformPoints.AlgebraMapAlgCondition) (uniformPoints_13 : UniformPoints.IsAlgClosedMvPolynomialCondition_3) (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) : UniformPoints.AdjoinRangeCondition_7 := by
  intro k K _ _ cl _ _ φ ι _ y s r η n m f top tb pb
  obtain ⟨a, η', q, χ, A, B, i, v, ha, hq, hη, hContinuousOnIdentity_13, isAdicCompleteIdeal_2, cBImpl, vanishingIdealEqIdeal, z, q0, q1Impl, powIdentityMembership, submoduleMatrix_20, rtImpl, e⟩ := pb
  obtain ⟨c1, c2⟩ := aMemE k K φ ι y
  choose a₀ singleIdentity using fun l => c1 n _ (ha l)
  choose q₀ eq using fun o => c1 n _ (hq o).1
  obtain rfl : a = φ ∘ algebraMap k K ∘ a₀ := funext fun l => (singleIdentity l).symm
  obtain rfl : q = φ.comp (algebraMap k K) ∘ q₀ := funext fun o => (eq o).symm
  have starIdentity_2 : ∀ {τ : Type} (w : τ → K), Sum.elim (φ ∘ algebraMap k K ∘ a₀) (φ ∘ w) = φ ∘ Sum.elim (algebraMap k K ∘ a₀) w := fun w => funext fun o => by
    cases o <;> rfl
  have smImpl : ∀ {τ : Type} (w : τ → K) o, Sum.elim (algebraMap k K ∘ a₀) w o ∈ adjoin k (range w) := fun w =>
    Sum.rec (fun l => (adjoin k (range w)).algebraMap_mem (a₀ l)) fun j => subset_adjoin k _ (mem_range_self j)
  rw [starIdentity_2] at hq
  choose specCommRingCat_9 eη using fun o => SmoothHypersurfaces.EffectiveFormImpl.fEqFinrank.algebraMapIdentity_47 φ (hq o).2
  obtain rfl : η' = φ ∘ specCommRingCat_9 := funext fun o => (eη o).symm
  obtain ⟨χ, -, rfl⟩ := (c2 _).1 n χ hContinuousOnIdentity_13
  obtain ⟨A, -, rfl⟩ := (c2 _).1 n A isAdicCompleteIdeal_2
  obtain ⟨B, -, rfl⟩ := (c2 _).1 n B cBImpl
  rw [starIdentity_2] at hη
  have top' : adjoin k (range specCommRingCat_9) = ⊤ := top_le_iff.1 (top ▸ adjoin_le_iff.2 (range_subset_iff.2 fun o => powMemIntermediateField ((SmoothHypersurfaces.EffectiveFormImpl.fEqFinrank.isHomogeneousEqEval φ).1 (hη o)) _ (smImpl specCommRingCat_9)))
  have valuePosCastPosEq : ∀ j, ∃ w, SubmonoidMatrixSubmoduleIdealData n (Sum.elim (algebraMap k K ∘ a₀) (specCommRingCat_9 ∘ some)) (η (.inr j)) w ∧ ∀ c, v c j = φ (w (.inr c)) := fun j => by
    obtain ⟨v', h⟩ := rtImpl j
    replace h : SubmonoidMatrixSubmoduleIdealData n (φ ∘ Sum.elim (algebraMap k K ∘ a₀) (specCommRingCat_9 ∘ some)) (φ (η (.inr j))) (Sum.elim v' (v · j)) := starIdentity_2 (specCommRingCat_9 ∘ some) ▸ h
    choose w hw using SmoothHypersurfaces.EffectiveFormImpl.fEqFinrank.existsElimIdentityMapDiv φ h
    rw [← funext hw] at h
    exact ⟨w, (SmoothHypersurfaces.EffectiveFormImpl.fEqFinrank.pNeNatDegree φ).1 h, fun c => (hw (.inr c)).symm⟩
  choose w castHomEqIffEq hw using valuePosCastPosEq
  have isTranscendenceBasisInProof_33 : IsTranscendenceBasis k (specCommRingCat_9 ∘ some) := isTranscendenceBasisGt tb fun j => isAlgebraicInProof_27 (castHomEqIffEq j) _ (smImpl _)
  obtain ⟨D, isHomogeneousIdentity, -⟩ := (vEqZero k K (show (⊤ : IntermediateField k K).FG from top ▸ fg_adjoin_of_finite (finite_range η)) (Fin r) _ isTranscendenceBasisInProof_33).1
  have argInProof : (Matrix.of v).det = φ (evalInProof D (η ∘ .inr)) := by
    rw [evalInProof, RingHom.map_det]
    congr 1
    ext c j
    refine (hw j c).trans (congrArg φ (mvPolynomialAevalEq_2 (castHomEqIffEq j) (D c) (.inr c) (Sum.rec (fun l => ?_) fun b => ?_)))
    · exact ((D c).map_algebraMap (a₀ l)).trans (if_neg Sum.inr_ne_inl).symm
    · exact (isHomogeneousIdentity.dual c b).trans (if_congr Sum.inr_injective.eq_iff.symm rfl rfl)
  rw [pderiv_map, depIdentity_36] at q1Impl
  rw [depIdentity_36] at q0 powIdentityMembership
  rw [aevalIdentity_11] at z
  rw [aevalIdentity_11, aevalIdentity_11, argInProof, Function.comp_apply, ← map_pow, ← map_mul, ← map_mul, ← map_mul] at e
  let _ : Algebra k ℂ := (φ.comp (algebraMap k K)).toAlgebra
  exact ⟨specCommRingCat_9, q₀, χ, A, B, i, D, top', isHomogeneousIdentity, ((uniformPoints_13 k ℂ _).1 cl χ).1 vanishingIdealEqIdeal, (map_eq_zero φ).1 z, (map_eq_zero _).1 q0, (map_ne_zero _).1 q1Impl, (map_ne_zero _).1 powIdentityMembership,
    (map_eq_zero (φ.comp (algebraMap k K))).1 submoduleMatrix_20, φ.injective e⟩
end UniformPoints.IsTranscendenceBasisTopTheory

import P.MixedShimuraVarieties.MixedSiegelBounds.HImageDisjoint
import P.MixedShimuraVarieties.MixedSiegelBounds.ToColsToBlocksFromBlocks

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.matrixInProof_45
open SiegelModularVarieties Matrix OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3 OptimalSubvarieties.LT.ReindexApplyFromBlocksTheory Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g₁ r₁ g r : ℕ}

theorem lieDefMulIdentityEq (A A' : matrixSymplecticGroup (g₁ + r₁) ℚ) (B B' : matrixSymplecticGroup (g + r) ℚ) : ⁅rootMultiplicityEqD A B, rootMultiplicityEqD A' B'⁆ = rootMultiplicityEqD ⁅A, A'⁆ ⁅B, B'⁆ := by
  rw [Ring.lie_def, mulIdentity_100, mulIdentity_100, subIdentity_20]; rfl
theorem subDep_9 (h4 : DetMatrixCondition) {s : Pt (g₁ + r₁)} {T : Pt (g + r)} (h : boundedDegreeMembership s T ∈ detEqUniv _ _)
    (P : matrixSymplecticGroup (g₁ + r₁) ℚ → matrixSymplecticGroup (g + r) ℚ → Prop) (p0 : P 0 0)
    (pa : ∀ A B A' B', P A B → P A' B' → P (A + A') (B + B') ∧ P ⁅A, A'⁆ ⁅B, B'⁆)
    (psImpl : ∀ (c : ℚ) A B, P A B → P (c • A) (c • B)) (subringInProof_22 : ∀ f : ℂ →ₗ[ℚ] ℚ, P ((grImpl s).map f) ((grImpl T).map f)) :
    ∀ Z ∈ subDep (boundedDegreeMembership s T), ∃ A B, P A B ∧ Z = rootMultiplicityEqD A B := by
  let 𝔥 : Lie ((g₁ + g) + (r₁ + r)) :=
    { carrier := {Z | ∃ A B, P A B ∧ Z = rootMultiplicityEqD A B}
      zero_mem' := ⟨0, 0, p0, addEqZero_6.symm⟩
      add_mem' := by
        rintro _ _ ⟨A, B, a, rfl⟩ ⟨A', B', b, rfl⟩
        exact ⟨_, _, (pa _ _ _ _ a b).1, addIdentity_98 ..⟩
      smul_mem' := by
        rintro c _ ⟨A, B, a, rfl⟩
        exact ⟨_, _, psImpl c _ _ a, matrixSmulApplyEq ..⟩
      lie_mem' := by
        rintro _ _ ⟨A, B, a, rfl⟩ ⟨A', B', b, rfl⟩
        exact ⟨_, _, (pa _ _ _ _ a b).2, lieDefMulIdentityEq ..⟩ }
  have k : subDep (boundedDegreeMembership s T) ≤ 𝔥 := sInf_le (toCMemIntegralBound.2 fun f => ⟨_, _, subringInProof_22 f, by
    rw [addIffEq h4 s T h, surjectiveMapApplyEq _ f.map_zero]⟩)
  exact fun Z hZImpl => k hZImpl

theorem negEqOfAddEqZeroRightAddIdentityEq (s : Pt (g₁ + r₁)) (T : Pt (g + r)) (A : matrixSymplecticGroup (g₁ + r₁) ℂ) (B : matrixSymplecticGroup (g + r) ℂ) :
    ev (boundedDegreeMembership s T) (rootMultiplicityEqD A B) = boundedDegreeMembership (ev s A) (ev T B) := by
  have h : -boundedDegreeMembership s T = boundedDegreeMembership (-s) (-T) := neg_eq_of_add_eq_zero_right (by
    rw [addIdentity_231, add_neg_cancel, add_neg_cancel, reindexIdentity_2, fromBlocks_zero]; rfl)
  simp only [optionEquivLeftEqAeval, h, toBlocksIdentity, mulIdentity_441, addIdentity_231]
theorem finrankIdentity_58 {V W X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] (U : Submodule ℂ X) (π : X →ₗ[ℂ] V) (ι : W →ₗ[ℂ] X) (hι : Function.Injective ι)
    (K : Submodule ℂ W) (h : U ⊓ LinearMap.ker π = K.map ι) : finrank ℂ U = finrank ℂ (U.map π) + finrank ℂ K := by
  rw [← LinearMap.finrank_range_add_finrank_ker (π.domRestrict U), LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    (Submodule.equivMapOfInjective ι hι K).finrank_eq, ← h, ← Submodule.finrank_map_subtype_eq U,
    Submodule.map_comap_subtype]
def powIdentity_2 (g₁ r₁ g r : ℕ) : Pt (g₁ + r₁) × Pt (g + r) →ₗ[ℂ] Pt ((g₁ + g) + (r₁ + r)) where
  toFun p := boundedDegreeMembership p.1 p.2
  map_add' p q := (addIdentity_231 ..).symm
  map_smul' c p := by
    show reindex _ _ _ = reindex _ _ (c • fromBlocks p.1 0 0 p.2)
    rw [fromBlocks_smul, smul_zero, smul_zero]; rfl
def valuationEqOne_3 (g₁ r₁ g r : ℕ) : Pt ((g₁ + g) + (r₁ + r)) →ₗ[ℂ] Pt (g₁ + r₁) where
  toFun X := X.submatrix (fun i => elimBoxEq g₁ r₁ g r (.inl i)) fun i => elimBoxEq g₁ r₁ g r (.inl i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem aIdentity_182 (a : Pt (g₁ + r₁)) (b : Pt (g + r)) : valuationEqOne_3 g₁ r₁ g r (boundedDegreeMembership a b) = a := by
  ext i j
  show boundedDegreeMembership a b (elimBoxEq g₁ r₁ g r (.inl i)) (elimBoxEq g₁ r₁ g r (.inl j)) = a i j
  simp [boundedDegreeMembership]

theorem boundBoundZeroMem (l : submoduleFrame) : AddSubgroupCondition_8 := by
  intro g₁ r₁ g r s hs T hT
  have h := (addIff_5 s T).2 ⟨hs, hT⟩
  have ad := ((l.extInProof_3 _ _).2.2 _ h).1
  obtain ⟨𝔨, k1Impl, k2Impl, k3⟩ := boundBound_2 l.extInProof_9 _ s T ad
  refine ⟨𝔨, k1Impl, k2Impl, ?_⟩
  have a := subDep_9 l.extInProof_9 h (fun A _ => A ∈ subDep s) (zero_mem _)
    (fun _ _ _ _ a b => ⟨add_mem a b, LieSubalgebra.lie_mem _ a b⟩) (fun c _ _ a => LieSubalgebra.smul_mem _ c a)
    (toCMemIntegralBound.1 ((l.extInProof_3 _ _).2.2 _ hs).1.2.2)
  have e : ∀ A B, ev (boundedDegreeMembership s T) (toC (rootMultiplicityEqD A B)) = boundedDegreeMembership (ev s (toC A)) (ev T (toC B)) :=
    fun A B => toCIdentity_7 A B ▸ negEqOfAddEqZeroRightAddIdentityEq s T _ _
  let 𝔥 : Lie (g₁ + r₁) :=
    { carrier := {A | ∃ B, rootMultiplicityEqD A B ∈ subDep (boundedDegreeMembership s T)}
      zero_mem' := ⟨0, by rw [addEqZero_6]; exact zero_mem _⟩
      add_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, by rw [← addIdentity_98]; exact add_mem a b⟩
      smul_mem' := fun c _ ⟨_, a⟩ => ⟨_, by rw [← matrixSmulApplyEq]; exact LieSubalgebra.smul_mem _ c a⟩
      lie_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, by rw [← lieDefMulIdentityEq]; exact LieSubalgebra.lie_mem _ a b⟩ }
  have b : subDep s ≤ 𝔥 := sInf_le (toCMemIntegralBound.2 fun f => ⟨(grImpl T).map f, by
    rw [← surjectiveMapApplyEq _ f.map_zero, ← addIffEq l.extInProof_9 s T h]; exact toCMemIntegralBound.1 ad.2.2 f⟩)
  have c : (evalEqCoeff (subDep (boundedDegreeMembership s T)) (boundedDegreeMembership s T)).map (valuationEqOne_3 g₁ r₁ g r) = evalEqCoeff (subDep s) s := by
    rw [evalEqCoeff, Submodule.map_span, evalEqCoeff]
    refine congrArg _ (Set.Subset.antisymm ?_ ?_)
    · rintro _ ⟨_, ⟨Z, hZImpl, rfl⟩, rfl⟩
      obtain ⟨A, B, a1, rfl⟩ := a Z hZImpl
      exact ⟨A, a1, ((congrArg _ (e A B)).trans (aIdentity_182 _ _)).symm⟩
    · rintro _ ⟨A, hA, rfl⟩
      obtain ⟨B, hB⟩ := b hA
      exact ⟨_, ⟨_, hB, rfl⟩, (congrArg _ (e A B)).trans (aIdentity_182 _ _)⟩
  have d : evalEqCoeff (subDep (boundedDegreeMembership s T)) (boundedDegreeMembership s T) ≤ LinearMap.range (powIdentity_2 g₁ r₁ g r) := Submodule.span_le.2 (by
    rintro _ ⟨Z, hZImpl, rfl⟩
    obtain ⟨A, B, -, rfl⟩ := a Z hZImpl
    exact ⟨(_, _), (e A B).symm⟩)
  have := finrankIdentity_58 (evalEqCoeff (subDep (boundedDegreeMembership s T)) (boundedDegreeMembership s T)) (valuationEqOne_3 g₁ r₁ g r) (powIdentity_2 g₁ r₁ g r ∘ₗ LinearMap.inr ℂ _ _)
    (fun x y h => (fromBlocks_inj.1 ((reindex _ _).injective h)).2.2.2) (evalEqCoeff 𝔨 T) (le_antisymm (fun X ⟨x1, x2Impl⟩ => by
      obtain ⟨⟨u, v⟩, rfl⟩ := d x1
      obtain rfl : u = 0 := (aIdentity_182 u v).symm.trans x2Impl
      exact ⟨v, (k3 v).2 x1, rfl⟩) (by
      rintro _ ⟨v, hvImpl, rfl⟩
      exact ⟨(k3 v).1 hvImpl, aIdentity_182 0 v⟩))
  rw [c] at this
  exact this

end OptimalSubvarieties.matrixInProof_45

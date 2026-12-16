import P.MixedShimuraVarieties.DatumProducts.AddIffEq
import P.MixedShimuraVarieties.DatumProducts.EquivSumSumSumComm2
import P.MixedShimuraVarieties.MixedShimuraData.AevalIdentity
import P.MixedShimuraVarieties.LieAlgebraLifts.Nonnegative2
import P.SiegelModularVarieties.LieNormalizers.MulIdentityToC

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3
open Matrix Complex SiegelModularVarieties OptimalSubvarieties.LT.ReindexApplyFromBlocksTheory
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {G g₁ r₁ g r : ℕ}

section
variable {R : Type} [CommRing R]
theorem aEqB_2 {M N : matrixSymplecticGroup ((g₁ + g) + (r₁ + r)) R}
    (h : ∀ u v, M (equivSumSumSumComm g₁ r₁ g r u) (equivSumSumSumComm g₁ r₁ g r v) = N (equivSumSumSumComm g₁ r₁ g r u) (equivSumSumSumComm g₁ r₁ g r v)) : M = N := by
  ext x y
  obtain ⟨u, rfl⟩ := (equivSumSumSumComm g₁ r₁ g r).surjective x
  obtain ⟨v, rfl⟩ := (equivSumSumSumComm g₁ r₁ g r).surjective y
  exact h u v
variable (A A' : matrixSymplecticGroup (g₁ + r₁) R) (B B' : matrixSymplecticGroup (g + r) R)
theorem addIdentity_98 : rootMultiplicityEqD A B + rootMultiplicityEqD A' B' = rootMultiplicityEqD (A + A') (B + B') := aEqB_2 fun u v => by
  simp only [Matrix.add_apply, fromBlocksIdentity_7]
  rcases u with u | u <;> rcases v with v | v <;> simp
theorem subIdentity_20 : rootMultiplicityEqD A B - rootMultiplicityEqD A' B' = rootMultiplicityEqD (A - A') (B - B') := aEqB_2 fun u v => by
  simp only [Matrix.sub_apply, fromBlocksIdentity_7]
  rcases u with u | u <;> rcases v with v | v <;> simp
theorem matrixSmulApplyEq (c : R) : c • rootMultiplicityEqD A B = rootMultiplicityEqD (c • A) (c • B) := aEqB_2 fun u v => by
  simp only [Matrix.smul_apply, fromBlocksIdentity_7]
  rcases u with u | u <;> rcases v with v | v <;> simp
theorem addEqZero_6 : rootMultiplicityEqD (0 : matrixSymplecticGroup (g₁ + r₁) R) (0 : matrixSymplecticGroup (g + r) R) = 0 := by
  rw [reindexIdentity_4, fromBlocks_zero]; rfl
theorem addEqOne_6 : rootMultiplicityEqD (1 : matrixSymplecticGroup (g₁ + r₁) R) (1 : matrixSymplecticGroup (g + r) R) = 1 := by
  rw [reindexIdentity_4, fromBlocks_one, reindex_apply, submatrix_one_equiv]
variable {A A' B B'}
theorem aIdentity_17 (h : rootMultiplicityEqD A B = rootMultiplicityEqD A' B') : A = A' ∧ B = B' :=
  have := fromBlocks_inj.1 ((reindex _ _).injective h)
  ⟨this.1, this.2.2.2⟩
theorem iffMatrixOneApply : SubringIsHomogeneousOneData (rootMultiplicityEqD A B) ↔ SubringIsHomogeneousOneData A ∧ SubringIsHomogeneousOneData B := by
  have hJImpl : (J (Fin ((g₁ + g) + (r₁ + r))) R) = rootMultiplicityEqD (J (Fin (g₁ + r₁)) R) (J (Fin (g + r)) R) := aEqB_2 fun u v => by
    rw [fromBlocksIdentity_7]
    rcases u with ((a | a) | (a | a)) <;> rcases v with ((b | b) | (b | b)) <;>
      simp [inlIdentity_23, inlEqInr, inrEqInl, inrIdentity_12, Matrix.J, one_apply, (elimBoxEq g₁ r₁ g r).injective.eq_iff]
  rw [SubringIsHomogeneousOneData, hJImpl, reindexIdentityTransposeReindexEq, mulIdentity_100, mulIdentity_100, addIdentity_98, ← addEqZero_6]
  exact ⟨aIdentity_17, fun h => congrArg₂ rootMultiplicityEqD h.1 h.2⟩
theorem lowIffInl (B : matrixSymplecticGroup (g + r) R) (c : R) (j : Fin r) : B *ᵥ low R g j = c • low R g j ↔
    ∀ y, B y (.inl (Fin.natAdd g j)) = if y = .inl (Fin.natAdd g j) then c else 0 := by
  simp [funext_iff, mulVec, dotProduct, low, Pi.single_apply]
theorem lowIff_2 (c : R) : (∀ j, rootMultiplicityEqD A B *ᵥ low R (g₁ + g) j = c • low R (g₁ + g) j) ↔
    (∀ j, A *ᵥ low R g₁ j = c • low R g₁ j) ∧ ∀ j, B *ᵥ low R g j = c • low R g j := by
  simp only [lowIffInl]
  rw [Fin.forall_fin_add]
  refine and_congr (forall_congr' fun j => ?_) (forall_congr' fun j => ?_)
  · rw [← inlEqNatAdd, ← inlIdentity_23, (equivSumSumSumComm g₁ r₁ g r).surjective.forall, Sum.forall]
    simp [-Sum.forall, fromBlocksIdentity_7]
  · rw [← inrEqNatAdd, ← inrEqInl, (equivSumSumSumComm g₁ r₁ g r).surjective.forall, Sum.forall]
    simp [-Sum.forall, fromBlocksIdentity_7]
end

theorem toCMemIntegralBound {𝔩 : Lie G} {X : matrixSymplecticGroup G ℂ} : X ∈ integralBound 𝔩 ↔ ∀ f : ℂ →ₗ[ℚ] ℚ, X.map f ∈ 𝔩 :=
  ModelSequenceOfBlowupsCondition.aevalIdentityIffValuationBound (U := 𝔩.toSubmodule)
theorem toCIdentity_7 (A : matrixSymplecticGroup (g₁ + r₁) ℚ) (B : matrixSymplecticGroup (g + r) ℚ) : toC (rootMultiplicityEqD A B) = rootMultiplicityEqD (toC A) (toC B) :=
  surjectiveMapApplyEq _ Rat.cast_zero A B

def ev (T : Pt G) : matrixSymplecticGroup G ℂ →ₗ[ℂ] Pt G where
  toFun M := matrixInProof_36 T * M * matrixInProof_37 T
  map_add' M N := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c M := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl
theorem integralBoundIdentity_3 (𝔩 : Lie G) (T : Pt G) : evalEqCoeff 𝔩 T = (integralBound 𝔩).map (ev T) := by
  rw [evalEqCoeff, integralBound, Submodule.map_span, ← Set.image_comp]; rfl
theorem optionEquivLeftEqAeval (T : Pt G) (M : matrixSymplecticGroup G ℂ) :
    ev T M = M.toBlocks₁₁ * T + M.toBlocks₁₂ + -T * (M.toBlocks₂₁ * T + M.toBlocks₂₂) := by
  show matrixInProof_36 T * M * matrixInProof_37 T = _
  conv_lhs => rw [← fromBlocks_toBlocks M]
  rw [Matrix.mul_assoc, matrixInProof_37, matrixInProof_36, fromBlocks_mul_fromRows, fromCols_mul_fromRows]
  simp only [Matrix.mul_one, Matrix.one_mul]
theorem negEqOfAddEqZeroRightAddNegCancelEq (s : Pt (g₁ + r₁)) (T : Pt (g + r)) (B : matrixSymplecticGroup (g + r) ℂ) :
    ev (boundedDegreeMembership s T) (rootMultiplicityEqD 0 B) = boundedDegreeMembership 0 (ev T B) := by
  have h : -boundedDegreeMembership s T = boundedDegreeMembership (-s) (-T) := neg_eq_of_add_eq_zero_right (by
    rw [addIdentity_231, add_neg_cancel, add_neg_cancel, reindexIdentity_2, fromBlocks_zero]; rfl)
  conv_rhs => rw [← (ev s).map_zero]
  simp only [optionEquivLeftEqAeval, h, toBlocksIdentity, mulIdentity_441, addIdentity_231]

theorem proj {T : Pt G} {K : matrixSymplecticGroup G ℂ} (h1 : K * matrixInProof_37 T = I • matrixInProof_37 T) (h2 : matrixInProof_36 T * K = -I • matrixInProof_36 T) (Z : matrixSymplecticGroup G ℂ) :
    ev T ((1 + I • K) * Z * (1 - I • K)) = (4 : ℂ) • ev T Z ∧ (ev T Z = 0 → (1 + I • K) * Z * (1 - I • K) = 0) := by
  constructor
  · have a1 : matrixInProof_36 T * (1 + I • K) = (2 : ℂ) • matrixInProof_36 T := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, h2, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, two_smul]
    have a2 : (1 - I • K) * matrixInProof_37 T = (2 : ℂ) • matrixInProof_37 T := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, h1, smul_smul, I_mul_I, neg_one_smul, sub_neg_eq_add, two_smul]
    show matrixInProof_36 T * ((1 + I • K) * Z * (1 - I • K)) * matrixInProof_37 T = (4 : ℂ) • (matrixInProof_36 T * Z * matrixInProof_37 T)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, a1, Matrix.mul_assoc, a2, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    norm_num
  · intro (h : matrixInProof_36 T * Z * matrixInProof_37 T = 0)
    have a1 : (1 + I • K) * matrixInProof_37 T = 0 := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, h1, smul_smul, I_mul_I, neg_one_smul, add_neg_cancel]
    have a2 : matrixInProof_36 T * (1 - I • K) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, h2, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, sub_self]
    generalize 1 + I • K = M at a1
    generalize 1 - I • K = N at a2
    have b1Impl : M = M.toCols₁ * matrixInProof_36 T := by
      rw [← fromCols_toCols M, matrixInProof_37, fromCols_mul_fromRows, Matrix.mul_one] at a1
      rw [matrixInProof_36, mul_fromCols, Matrix.mul_one, Matrix.mul_neg, ← eq_neg_of_add_eq_zero_right a1, fromCols_toCols]
    have b2Impl : N = matrixInProof_37 T * N.toRows₂ := by
      rw [← fromRows_toRows N, matrixInProof_36, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul, add_neg_eq_zero] at a2
      rw [matrixInProof_37, fromRows_mul, Matrix.one_mul, ← a2, fromRows_toRows]
    rw [b1Impl, b2Impl, ← Matrix.mul_assoc, Matrix.mul_assoc M.toCols₁, Matrix.mul_assoc M.toCols₁, h, Matrix.mul_zero,
      Matrix.zero_mul]

theorem boundBound_2 (h4 : DetMatrixCondition) (𝔥 : Lie ((g₁ + g) + (r₁ + r))) (s : Pt (g₁ + r₁)) (T : Pt (g + r)) (h : IntegralIdentityLogCondition 𝔥 (boundedDegreeMembership s T)) :
    ∃ 𝔨, SubSubmoduleCondition 𝔨 T ∧ submoduleSubmodule 𝔨 T = {T' | IntegralIdentityLogCondition 𝔥 (boundedDegreeMembership s T')} ∧ ∀ Δ, Δ ∈ evalEqCoeff 𝔨 T ↔ boundedDegreeMembership 0 Δ ∈ evalEqCoeff 𝔥 (boundedDegreeMembership s T) := by
  let 𝔨 : Lie (g + r) :=
    { carrier := {B | rootMultiplicityEqD (0 : matrixSymplecticGroup (g₁ + r₁) ℚ) B ∈ 𝔥}
      zero_mem' := show rootMultiplicityEqD 0 0 ∈ 𝔥 by rw [addEqZero_6]; exact zero_mem 𝔥
      add_mem' := fun {A B} hA hB => by
        have := 𝔥.add_mem hA hB
        rwa [addIdentity_98, add_zero] at this
      smul_mem' := fun c A hA => by
        have := 𝔥.smul_mem c hA
        rwa [matrixSmulApplyEq, smul_zero] at this
      lie_mem' := fun {A B} hA hB => by
        have := 𝔥.lie_mem hA hB
        rwa [Ring.lie_def, mulIdentity_100, mulIdentity_100, subIdentity_20, sub_self] at this }
  have hk : ∀ B, B ∈ integralBound 𝔨 ↔ rootMultiplicityEqD 0 B ∈ integralBound 𝔥 := fun B => by
    rw [toCMemIntegralBound, toCMemIntegralBound]
    refine forall_congr' fun f => ?_
    rw [surjectiveMapApplyEq _ f.map_zero, Matrix.map_zero _ f.map_zero]; rfl
  obtain ⟨hs, hT⟩ := (addIff_5 s T).1 h.1
  have hg := addIffEq h4 s T h.1
  have colIdentity : ∀ Z ∈ integralBound 𝔥, grImpl (boundedDegreeMembership s T) * Z - Z * grImpl (boundedDegreeMembership s T) ∈ integralBound 𝔥 := fun Z hZImpl => by
    have := subringConditionYPairCondition.valueEqZero_49 𝔥 _ h.2.2 Z hZImpl
    rwa [subringConditionYPairCondition.cardIdentityIdentity_4] at this
  refine ⟨𝔨, ⟨hT, fun B hB => ?_, fun B hB => (hk _).2 ?_⟩, Set.ext fun T' => ?_, fun Δ => ?_⟩
  · obtain ⟨a1, c, a2⟩ := h.2.1 _ hB
    exact ⟨(iffMatrixOneApply.1 a1).2, c, ((lowIff_2 c).1 a2).2⟩
  · have := colIdentity _ ((hk (toC B)).1 (Submodule.subset_span ⟨B, hB, rfl⟩))
    rwa [hg, mulIdentity_100, mulIdentity_100, subIdentity_20, mul_zero, zero_mul, sub_self] at this
  · have e : boundedDegreeMembership s T' ∈ detEqUniv _ _ → (grImpl T' - grImpl T ∈ integralBound 𝔨 ↔ grImpl (boundedDegreeMembership s T') ∈ integralBound 𝔥) := fun h' => by
      rw [hk, ← sub_self (grImpl s), ← subIdentity_20, ← hg, ← addIffEq h4 s T' h', (integralBound 𝔥).sub_mem_iff_left h.2.2]
    exact ⟨fun h' => have := (addIff_5 s T').2 ⟨hs, h'.1⟩; ⟨this, h.2.1, (e this).1 h'.2⟩,
      fun h' => ⟨((addIff_5 s T').1 h'.1).2, (e h'.1).2 h'.2.2⟩⟩
  · rw [integralBoundIdentity_3, integralBoundIdentity_3]
    refine ⟨?_, fun ⟨Z, hZImpl, e⟩ => ?_⟩
    · rintro ⟨B, hB, rfl⟩
      exact ⟨_, (hk B).1 hB, negEqOfAddEqZeroRightAddNegCancelEq s T B⟩
    obtain ⟨B, rfl⟩ : ∃ B, ev T B = Δ := ⟨fromBlocks 0 Δ 0 0, by simp [optionEquivLeftEqAeval]⟩
    obtain ⟨a1, a2, a3⟩ := subringConditionYPairCondition.matrixIdentity_332 h4 h.1
    obtain ⟨b1Impl, b2Impl, -⟩ := subringConditionYPairCondition.matrixIdentity_332 h4 hT
    have c1 := (proj a1 a2 (Z - rootMultiplicityEqD 0 B)).2 (by rw [map_sub, e, negEqOfAddEqZeroRightAddNegCancelEq, sub_self])
    have c2 : (1 + I • grImpl (boundedDegreeMembership s T)) * Z * (1 - I • grImpl (boundedDegreeMembership s T)) ∈ integralBound 𝔥 := by
      have := sub_mem ((integralBound 𝔥).smul_mem I (colIdentity Z hZImpl)) ((integralBound 𝔥).smul_mem (2 : ℂ)⁻¹ (colIdentity _ (colIdentity Z hZImpl)))
      generalize grImpl (boundedDegreeMembership s T) = K at a3 this
      have a4Impl : ∀ Y, K * (K * Y) = -Y := fun Y => by rw [← mul_assoc, a3, neg_one_mul]
      convert this using 1
      simp only [mul_sub, sub_mul, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
        I_mul_I, mul_assoc, a3, a4Impl, mul_neg]
      module
    rw [mul_sub _ Z, sub_mul, sub_eq_zero] at c1
    rw [c1, hg, ← addEqOne_6, matrixSmulApplyEq, addIdentity_98, subIdentity_20, mulIdentity_100, mulIdentity_100, mul_zero, zero_mul, ← hk] at c2
    refine ⟨_, (integralBound 𝔨).smul_mem (4 : ℂ)⁻¹ c2, ?_⟩
    rw [map_smul, (proj b1Impl b2Impl B).1, inv_smul_smul₀ (by norm_num : (4 : ℂ) ≠ 0)]

theorem detEqFromCols (h4 : DetMatrixCondition) {X : Pt ((g₁ + g) + (r₁ + r))} (hX : X ∈ detEqUniv (g₁ + g) (r₁ + r)) {Y : matrixSymplecticGroup (g₁ + r₁) ℂ}
    {Y' : matrixSymplecticGroup (g + r) ℂ} (h : grImpl X = rootMultiplicityEqD Y Y') : ∃ s T, X = boundedDegreeMembership s T := by
  obtain ⟨Z, hZImpl⟩ := GrpOverDetCondition.T.matrixIdentity_644 (h4 _ _ X hX).1 (h4 _ _ X hX).1 (a := rootMultiplicityEqD (fromBlocks 1 0 0 1) (fromBlocks 0 0 0 0))
    (by rw [h, mulIdentity_100, mulIdentity_100]; simp)
  have h0 : boundedDegreeMembership (0 : Pt (g₁ + r₁)) (0 : Pt (g + r)) = 0 := by rw [reindexIdentity_2, fromBlocks_zero]; rfl
  rw [← fromBlocks_toBlocks (rootMultiplicityEqD _ _), matrixInProof_37, fromBlocks_mul_fromRows, fromRows_mul, fromRows_ext_iff] at hZImpl
  simp only [toBlocksIdentity, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, h0,
    Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add] at hZImpl
  obtain ⟨h1, rfl⟩ := hZImpl
  obtain ⟨W, rfl⟩ := (reindex (elimBoxEq g₁ r₁ g r) (elimBoxEq g₁ r₁ g r)).surjective X
  rw [reindexIdentity_2, reindex_apply, reindex_apply, submatrix_mul_equiv, submatrix_mul_equiv, ← reindex_apply,
    ← reindex_apply] at h1
  have h2 := (reindex (elimBoxEq g₁ r₁ g r) (elimBoxEq g₁ r₁ g r)).injective h1
  rw [← fromBlocks_toBlocks W, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at h2
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one, Matrix.one_mul, add_zero] at h2
  refine ⟨W.toBlocks₁₁, W.toBlocks₂₂, congrArg _ ?_⟩
  conv_lhs => rw [← fromBlocks_toBlocks W, h2.2.1, ← h2.2.2.1]

theorem normLeRep (h4 : DetMatrixCondition) (𝔮 𝔟 lieInProof_139 : Lie (g + r)) (hP : ∀ A ∈ 𝔮, LowLieCondition A) (hn : 𝔮 ≤ 𝔟.normalizer) (hq : lieInProof_139 ≤ 𝔮) :
    ∃ 𝔥 : Lie ((g + g) + (r + r)), ∀ X, IntegralIdentityLogCondition 𝔥 X ↔ ∃ T T', X = boundedDegreeMembership T T' ∧ IntegralIdentityLogCondition 𝔮 T ∧ IntegralIdentityLogCondition lieInProof_139 T' ∧ T' ∈ submoduleSubmodule 𝔟 T := by
  have z : ∀ A ∈ 𝔮, ∀ B ∈ 𝔮, ∀ j, (A * B - B * A) *ᵥ low ℚ g j = 0 := fun A hA B hB j => by
    obtain ⟨-, c, a⟩ := hP A hA
    obtain ⟨-, d, b⟩ := hP B hB
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, a, b, mulVec_smul, mulVec_smul, a, b, smul_comm, sub_self]
  let 𝔥 : Lie ((g + g) + (r + r)) :=
    { carrier := {M | ∃ A ∈ 𝔮, ∃ A' ∈ lieInProof_139, A' - A ∈ 𝔟 ∧ (∀ j, A' *ᵥ low ℚ g j = A *ᵥ low ℚ g j) ∧ M = rootMultiplicityEqD A A'}
      zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp, fun _ => rfl, addEqZero_6.symm⟩
      add_mem' := by
        rintro _ _ ⟨A, a1, A', a2, a3, a4Impl, rfl⟩ ⟨B, b1Impl, B', b2Impl, b3Impl, b4Impl, rfl⟩
        exact ⟨_, add_mem a1 b1Impl, _, add_mem a2 b2Impl, add_sub_add_comm A' B' A B ▸ add_mem a3 b3Impl,
          fun j => by rw [add_mulVec, add_mulVec, a4Impl, b4Impl], addIdentity_98 ..⟩
      smul_mem' := by
        rintro c _ ⟨A, a1, A', a2, a3, a4Impl, rfl⟩
        exact ⟨_, 𝔮.smul_mem c a1, _, lieInProof_139.smul_mem c a2, smul_sub c A' A ▸ 𝔟.smul_mem c a3,
          fun j => by rw [smul_mulVec, smul_mulVec, a4Impl], matrixSmulApplyEq ..⟩
      lie_mem' := by
        rintro _ _ ⟨A, a1, A', a2, a3, a4Impl, rfl⟩ ⟨B, b1Impl, B', b2Impl, b3Impl, b4Impl, rfl⟩
        refine ⟨_, 𝔮.lie_mem a1 b1Impl, _, lieInProof_139.lie_mem a2 b2Impl, ?_,
          fun j => (z _ (hq a2) _ (hq b2Impl) j).trans (z _ a1 _ b1Impl j).symm, by
            rw [Ring.lie_def, mulIdentity_100, mulIdentity_100, subIdentity_20]; rfl⟩
        have := sub_mem ((𝔟.mem_normalizer_iff _).1 (hn a1) _ b3Impl) ((𝔟.mem_normalizer_iff _).1 (hn (hq b2Impl)) _ a3)
        convert this using 1
        simp only [Ring.lie_def]
        noncomm_ring }
  refine ⟨𝔥, fun X => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨Y, a1, Y', a2, a3, a4Impl⟩ : ∃ Y ∈ integralBound 𝔮, ∃ Y' ∈ integralBound lieInProof_139, Y' - Y ∈ integralBound 𝔟 ∧ grImpl X = rootMultiplicityEqD Y Y' := by
      refine Submodule.span_induction (p := fun M _ => ∃ Y ∈ integralBound 𝔮, ∃ Y' ∈ integralBound lieInProof_139, Y' - Y ∈ integralBound 𝔟 ∧ M = rootMultiplicityEqD Y Y')
        ?_ ⟨0, zero_mem _, 0, zero_mem _, by simp, addEqZero_6.symm⟩ ?_ ?_ h.2.2
      · rintro _ ⟨_, ⟨A, a1, A', a2, a3, -, rfl⟩, rfl⟩
        exact ⟨_, Submodule.subset_span ⟨A, a1, rfl⟩, _, Submodule.subset_span ⟨A', a2, rfl⟩,
          Submodule.subset_span ⟨_, a3, Matrix.map_sub _ Rat.cast_sub _ _⟩, toCIdentity_7 A A'⟩
      · rintro _ _ _ _ ⟨A, a1, A', a2, a3, rfl⟩ ⟨B, b1Impl, B', b2Impl, b3Impl, rfl⟩
        exact ⟨_, add_mem a1 b1Impl, _, add_mem a2 b2Impl, add_sub_add_comm A' B' A B ▸ add_mem a3 b3Impl, addIdentity_98 ..⟩
      · rintro c _ _ ⟨A, a1, A', a2, a3, rfl⟩
        exact ⟨_, (integralBound 𝔮).smul_mem c a1, _, (integralBound lieInProof_139).smul_mem c a2, smul_sub c A' A ▸ (integralBound 𝔟).smul_mem c a3, matrixSmulApplyEq ..⟩
    obtain ⟨T, T', rfl⟩ := detEqFromCols h4 h.1 a4Impl
    obtain ⟨rfl, rfl⟩ := aIdentity_17 ((addIffEq h4 T T' h.1).symm.trans a4Impl)
    obtain ⟨b1Impl, b2Impl⟩ := (addIff_5 T T').1 h.1
    exact ⟨T, T', rfl, ⟨b1Impl, hP, a1⟩, ⟨b2Impl, fun A hA => hP A (hq hA), a2⟩, b2Impl, a3⟩
  · rintro ⟨T, T', rfl, a1, a2, a3⟩
    have hm := (addIff_5 T T').2 ⟨a1.1, a2.1⟩
    refine ⟨hm, ?_, toCMemIntegralBound.2 fun f => ⟨_, toCMemIntegralBound.1 a1.2.2 f, _, toCMemIntegralBound.1 a2.2.2 f,
      Matrix.map_sub f f.map_sub (grImpl T') (grImpl T) ▸ toCMemIntegralBound.1 a3.2 f, fun j => ?_, by
        rw [addIffEq h4 T T' hm, surjectiveMapApplyEq _ f.map_zero]⟩⟩
    · rintro _ ⟨A, b1Impl, A', b2Impl, -, b4Impl, rfl⟩
      obtain ⟨c1, c, c2⟩ := hP A b1Impl
      exact ⟨iffMatrixOneApply.2 ⟨c1, (hP A' (hq b2Impl)).1⟩, c, (lowIff_2 c).2 ⟨c2, fun j => (b4Impl j).trans (c2 j)⟩⟩
    · have e : ∀ T ∈ detEqUniv g r, (grImpl T).map f *ᵥ low ℚ g j = f (-I) • low ℚ g j := fun T hT =>
        (lowIffInl _ _ j).2 fun y => by
          rw [Matrix.map_apply, (lowIffInl _ _ j).1 ((((h4 g r T hT).2.1 _).2 rfl).2.2 j), apply_ite f, map_zero]
      rw [e T a1.1, e T' a2.1]

theorem boundBound_7 (hL2 : SiegelModularVarieties.TendstoFilterCondition) (h2 : CharZeroSymplecticGroupCondition) (h3 : MorGtIsSymmCondition) (h4 : DetMatrixCondition) : LieCondition := fun _ _ _ _ =>
  ⟨fun s T => ⟨addIff_5 s T, fun c => addIffAddCases c s T, addIffEq h4 s T⟩, baseVarEqArithmeticAction_2 hL2 h2 h3, boundBound_2 h4,
    fun 𝔮 𝔟 lieInProof_139 hP _ => normLeRep h4 𝔮 𝔟 lieInProof_139 hP⟩

end OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3

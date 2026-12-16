import P.MixedShimuraVarieties.JacobiForms.CastAddToC
import P.MixedShimuraVarieties.JacobiForms.SubLieCondition
import P.MixedShimuraVarieties.CutOutByForms.DimSubfield
import P.MixedShimuraVarieties.JacobiForms.MaxLeRange

set_option autoImplicit false
noncomputable section
namespace MixedShimura.T
open Matrix Complex PureShimura PureShimura.L PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition OptimalSubvarieties.LT.ReindexApplyFromBlocksTheory SubmoduleFinAttributeCandData
open SiegelModularVarieties (matrixSymplecticGroup Pt)
open OptimalSubvarieties (boundedDegreeMembership detEqUniv detNeAlgebraMap submoduleMatrix_6 distBound_6)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {𝔲 : OptimalSubvarieties.Sub r}

def primrecGtUnpair (𝔲 : OptimalSubvarieties.Sub r) : OptimalSubvarieties.Sub (r + r) := (𝔲.prod 𝔲).map (bkImpl ℚ finSumFinEquiv).toLinearMap
theorem isSymmInProof_12 (subIsSymm : ∀ S ∈ 𝔲, S.IsSymm) : ∀ S ∈ primrecGtUnpair 𝔲, S.IsSymm := by
  rintro _ ⟨S, ⟨u, v⟩, rfl⟩
  exact (IsSymm.fromBlocks (subIsSymm _ u) transpose_zero (subIsSymm _ v)).submatrix _
theorem submoduleMatrixIff_9 {S : Pt (r + r)} : S ∈ submoduleMatrix_6 ℂ (primrecGtUnpair 𝔲) ↔ ∃ P ∈ submoduleMatrix_6 ℂ 𝔲, ∃ Q ∈ submoduleMatrix_6 ℂ 𝔲, S = bkImpl ℂ finSumFinEquiv (P, Q) := ⟨fun h => by
  obtain ⟨P, u, rfl⟩ := (Submodule.span_le (p := ((submoduleMatrix_6 ℂ 𝔲).prod (submoduleMatrix_6 ℂ 𝔲)).map (bkImpl ℂ finSumFinEquiv).toLinearMap)).2 (by
    rintro _ ⟨_, ⟨S, ⟨u, v⟩, rfl⟩, rfl⟩
    exact ⟨(_, _), ⟨Submodule.subset_span ⟨_, u, rfl⟩, Submodule.subset_span ⟨_, v, rfl⟩⟩, (matrixMapSubEq S _ Rat.cast_zero).symm⟩) h
  exact ⟨_, u.1, _, u.2, rfl⟩, by
  rintro ⟨P, u, Q, v, rfl⟩
  exact OptimalSubvarieties.ModelSequenceOfBlowupsCondition.aevalIdentityIffValuationBound.2 fun f => ⟨(_, _), ⟨OptimalSubvarieties.ModelSequenceOfBlowupsCondition.aevalIdentityIffValuationBound.1 u f, OptimalSubvarieties.ModelSequenceOfBlowupsCondition.aevalIdentityIffValuationBound.1 v f⟩, (matrixMapSubEq (P, Q) _ f.map_zero).symm⟩⟩
theorem distBoundIdentity_23 (P Q : Pt r) : distBound_6 (g + g) (bkImpl ℂ finSumFinEquiv (P, Q)) = boundedDegreeMembership (distBound_6 g P) (distBound_6 g Q) := by
  ext a b
  obtain ⟨a, rfl⟩ := (OptimalSubvarieties.elimBoxEq g r g r).surjective a
  obtain ⟨b, rfl⟩ := (OptimalSubvarieties.elimBoxEq g r g r).surjective b
  rw [boundedDegreeMembership, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases a with a | a <;> rcases b with b | b <;> obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective a <;>
    obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective b <;>
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, inlEqCastAdd, inlEqNatAdd, inrEqCastAdd, inrEqNatAdd, distBound_6, reindexIdentity, reindex_apply, submatrix_apply,
      finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply]
section
variable (l : OptimalSubvarieties.submoduleFrame) (subIsSymm : ∀ S ∈ 𝔲, S.IsSymm) {T T' : Pt (g + r)} (h : T ∈ detEqUniv g r)
include l subIsSymm h
theorem submoduleSubmoduleIff_2 (h' : T' ∈ detEqUniv g r) {Y} : Y ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap (g + g) (primrecGtUnpair 𝔲)) (boundedDegreeMembership T T') ↔
    ∃ Z ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲) T, ∃ Z' ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲) T', Y = boundedDegreeMembership Z Z' := by
  rw [OptimalSubvarieties.C.submoduleSubmoduleEqSubmodule l (isSymmInProof_12 subIsSymm) ((addIff_5 _ _).2 ⟨h, h'⟩), OptimalSubvarieties.C.submoduleSubmoduleEqSubmodule l subIsSymm h, OptimalSubvarieties.C.submoduleSubmoduleEqSubmodule l subIsSymm h']
  constructor
  · rintro ⟨S, s, rfl⟩
    obtain ⟨P, u, Q, v, rfl⟩ := submoduleMatrixIff_9.1 s
    exact ⟨_, ⟨P, u, rfl⟩, _, ⟨Q, v, rfl⟩, by rw [distBoundIdentity_23, addIdentity_231]⟩
  · rintro ⟨_, ⟨P, u, rfl⟩, _, ⟨Q, v, rfl⟩, rfl⟩
    exact ⟨_, submoduleMatrixIff_9.2 ⟨P, u, Q, v, rfl⟩, by rw [distBoundIdentity_23, addIdentity_231]⟩
theorem subfieldInProof_56 {𝔨 : SiegelModularVarieties.Lie (g + r)} (s : OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲) T ⊆ OptimalSubvarieties.submoduleSubmodule 𝔨 T) : detNeAlgebraMap g 𝔲 ≤ 𝔨 := fun A a => by
  obtain ⟨S, u, rfl⟩ := ((l.extInProof_7 g r).2.2.1 𝔲 A).1 a
  obtain ⟨m, w⟩ := s ((OptimalSubvarieties.C.submoduleSubmoduleEqSubmodule l subIsSymm h).ge ⟨_, Submodule.subset_span ⟨S, u, rfl⟩, rfl⟩)
  obtain ⟨-, b, -, c⟩ := (l.extInProof_8 g r).1 T h
  obtain ⟨-, c1, c2, c3Impl, -⟩ := (l.extInProof_8 g r).2.1 (OptimalSubvarieties.rankLeMinpoly T) h.2 (OptimalSubvarieties.morGt T) _ (b.add ((subIsSymm S u).map (Rat.cast : ℚ → ℂ)))
  rw [← c] at c1 c2 c3Impl
  have e : OptimalSubvarieties.grImpl (T + distBound_6 g (S.map Rat.cast)) = OptimalSubvarieties.grImpl T + (2 * I) • OptimalSubvarieties.toC (OptimalSubvarieties.analyticAtIdentity 0 0 0 S) := by
    rw [(l.extInProof_9 g r _ m).2.2.1, (l.extInProof_9 g r _ h).2.2.1, c1, c2, c3Impl, show OptimalSubvarieties.toC _ = _ from OptimalSubvarieties.subringConditionYPairCondition.mulIdentitySurjectiveEq (Rat.castHom ℂ) _ _ _ _,
      ((l.extInProof_7 g r).1 ℂ _ _ _ _ _ _ _ _ _).1, map_zero, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _), mul_zero, smul_zero,
      smul_zero, add_zero, add_zero, add_zero, smul_add, add_sub_right_comm]
    rfl
  rw [e, add_sub_cancel_left, Submodule.smul_mem_iff _ (mul_ne_zero two_ne_zero I_ne_zero)] at w
  obtain ⟨f, hf⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
  convert OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3.toCMemIntegralBound.1 w f using 1
  exact Matrix.ext fun i j => (LinearMap.congr_fun hf _).symm
end

variable {B : SubmoduleFinAttributeCandData g} {B₂ : SubmoduleFinAttributeCandData (g + g)} (e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n)
abbrev jjImpl (p z : B.P r) : B₂.P (r + r) := (boundedDegreeMembership p.1 z.1, degreeOfEqMinpoly e p.2 z.2)
variable {e} (a : SubmoduleFrameSubalgebraEmbGraphData) (y : SubgroupZModSpanIdentityDerivation) (valuationLtOne_3 : SubgroupZModCondition_2 e) {p z : B.P r} {l : B₂.L (r + r)}
include valuationLtOne_3
theorem arithmeticMemR_2 : jjImpl e p z ∈ B₂.X (r + r) ↔ p ∈ B.X r ∧ z ∈ B.X r := (and_congr (addIff_5 _ _) (valuationLtOne_3.2.1 _ _)).trans and_and_and_comm
theorem pMembership_16 (h : IntegralIdentityLogCondition l (jjImpl e p z)) : p ∈ B.X r ∧ z ∈ B.X r := (arithmeticMemR_2 valuationLtOne_3).1 ⟨h.1.1, (filterMembership B₂ h.1.1).1 h.2.1⟩
include a
theorem vIdentity_2 {E₂ : Dt} {e₂} (p₂ : SubgroupZModCondition_2 (E := E₂) e₂) (s : B₂.E.Sub l.2) : ∃ G, ∀ p z, IntegralIdentityLogCondition l (jjImpl e p z) ↔ KeepKeepData B B e₂ l.1 G p z := by
  obtain ⟨b, -, m⟩ := arithmeticActionSubring.rangeInclusionIdentity B.singleIdentity_6
  obtain ⟨b₂, -, m₂⟩ := arithmeticActionSubring.rangeInclusionIdentity B₂.singleIdentity_6
  obtain ⟨Λ, h⟩ := existsMatrix_8 valuationLtOne_3 p₂ m m m₂
  refine ⟨l.2.comap (Λ.map Int.cast).mulVecLin, fun p z => and_congr_right fun u => ?_⟩
  obtain ⟨m1, prodEqMul⟩ := (addIff_5 _ _).1 u.1
  refine and_congr ((filterMembership B₂ u.1).trans ((valuationLtOne_3.2.1 _ _).trans ((p₂.2.1 _ _).trans (and_congr (filterMembership B m1) (filterMembership B prodEqMul))).symm))
    (and_congr (iff_of_true s fun v c w d => Submodule.mem_comap.2 (by rw [mulVecLin_apply, h.colIdentity]; exact s _ c _ d)) ?_)
  rw [h.filterInProof_4 a.l m1 prodEqMul, ← matrixCast_4]
  exact submoduleIffMatrix.symm
theorem baseVarIdentity_2 (lv : F.CanonicalHeightsImpl) (m : p ∈ B.X r) {γ} (u : OptimalSubvarieties.baseVarInProof γ) {δ} (v : δ ∈ B.D.subMembership 3) :
    ∃ γ', OptimalSubvarieties.baseVarInProof γ' ∧ ∃ δ' ∈ B₂.D.subMembership 3, ∀ w ∈ B.X r, jjImpl e p (valuationStrictBound γ δ w) = valuationStrictBound γ' δ' (jjImpl e p w) := by
  obtain ⟨γ', i, -, j⟩ := (a.l.lieCondition g r g r).2.1 1 γ (fun _ => one_mulVec _) u
  refine ⟨γ', i, _, (subMembershipIff_2 valuationLtOne_3 lv dvd_rfl _).2 ⟨1, one_mem _, δ, v, rfl⟩, fun w k => Prod.ext ?_ ?_⟩
  · exact ((j _ m.1 _ k.1).trans (congrArg (boundedDegreeMembership · _) (OptimalSubvarieties.arithmeticActionEqEval _))).symm
  · exact ((arithmeticActionEqElimBound 1 δ p.2 w.2).trans (congrArg (elimBound_2 e · (arithmeticAction δ w.2)) (TorCondition.arithmeticActionEqEval p.2))).symm
variable (subIsSymm : ∀ S ∈ 𝔲, S.IsSymm)
include y subIsSymm
omit valuationLtOne_3 y in
theorem submoduleSubmoduleMembership_7 {𝔥} (u : detNeAlgebraMap (g + g) (primrecGtUnpair 𝔲) ≤ 𝔥) (T T' : Pt (g + r)) (h : OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 (boundedDegreeMembership T T')) :
    ∀ Z ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲) T, ∀ Z' ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲) T', OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 (boundedDegreeMembership Z Z') := fun Z c Z' d => h.submoduleSubmoduleIff.1 (OptimalSubvarieties.submoduleSubmoduleInclusion u _
  ((submoduleSubmoduleIff_2 a.l subIsSymm ((addIff_5 _ _).1 h.1).1 ((addIff_5 _ _).1 h.1).2).2 ⟨Z, c, Z', d, rfl⟩))
theorem ringHomBound (h : IntegralIdentityLogCondition l (jjImpl e p z)) (u : detNeAlgebraMap (g + g) (primrecGtUnpair 𝔲) ≤ l.1) : ∃ k, SubSubmoduleCondition k z ∧ detNeAlgebraMap g 𝔲 ≤ k.1 ∧ submoduleSubmodule k z = {w | IntegralIdentityLogCondition l (jjImpl e p w)} := by
  obtain ⟨E₂, e₂, p₂⟩ := y.pd B.E B.E
  obtain ⟨G, q⟩ := vIdentity_2 a valuationLtOne_3 p₂ h.2.2.1
  obtain ⟨𝔨, k1Impl, k2Impl, -⟩ := (a.l.lieCondition g r g r).2.2.1 _ _ _ h.1
  obtain ⟨t1, t2, t3Impl⟩ := ((q p z).1 h).2
  obtain ⟨m1, prodEqMul⟩ := (p₂.2.1 _ _).1 t1
  have c : ∀ w, w ∈ submoduleInProof_2 (G.comap (toFunElimBound ℚ e₂ ∘ₗ LinearMap.inr ℚ _ _)) ↔ elimBound_2 e₂ 0 w ∈ submoduleInProof_2 G := fun w =>
    toRMemSubmodule.trans (Iff.trans (forall_congr' fun φ => by
      rw [show φ ∘ elimBound_2 e₂ 0 w = elimBound_2 e₂ 0 (φ ∘ w) from (elimBoundIdentity_5 0 w φ).trans (congrArg (elimBound_2 e₂ · _) (funext fun _ => φ.map_zero))]; rfl) toRMemSubmodule.symm)
  refine ⟨(𝔨, G.comap (toFunElimBound ℚ e₂ ∘ₗ LinearMap.inr ℚ _ _)), ⟨k1Impl, prodEqMul, fun v i w j => ?_, fun w j => (c _).2 ?_⟩,
    subfieldInProof_56 a.l subIsSymm k1Impl.1 fun T t => k2Impl.ge (submoduleSubmoduleMembership_7 a subIsSymm u _ _ h.1 _ (OptimalSubvarieties.yMemSubmoduleSubmodule _ (pMembership_16 valuationLtOne_3 h).1.1) T t), Set.ext fun w => Iff.trans
      (and_congr (k2Impl ▸ Iff.rfl) (and_congr ((p₂.2.1 _ _).trans (and_iff_right m1)).symm (((c _).trans ?_).trans (and_iff_right t2).symm)))
      (q p w).symm⟩
  · have := t2 (elimBound_2 e₂ 0 v) i (elimBound_2 e₂ 0 w) j
    rwa [elimBoundIdentity_2 p₂, mulVec_zero] at this
  · have : ad E₂.L ℝ (elimBound_2 e₂ _ _) *ᵥ elimBound_2 e₂ 0 _ ∈ submoduleInProof_2 G := lieSub_2 t2 (elimBound_2 e₂ _ _) t3Impl _ ((c _).1 (submoduleMembership j))
    rwa [elimBoundIdentity_2 p₂, mulVec_zero] at this
  · rw [show elimBound_2 e₂ 0 (B.filterInProof_4 w - B.filterInProof_4 z) = elimBound_2 e₂ (B.filterInProof_4 p) (B.filterInProof_4 w) - elimBound_2 e₂ (B.filterInProof_4 p) (B.filterInProof_4 z) by rw [elimBoundIdentity_4, sub_self]]
    exact (submoduleInProof_2 G).sub_mem_iff_left t3Impl
theorem addIff_31 (mapDomainEqDegree : MeasurableSpaceMeasureCondition) {S} : DifferentiableExpSubmoduleDimData M 𝔲 p S ↔ ∃ l z, IntegralIdentityLogCondition l (jjImpl e p z) ∧ detNeAlgebraMap (g + g) (primrecGtUnpair 𝔲) ≤ l.1 ∧ S = fixedFieldMemIcc M {w | IntegralIdentityLogCondition l (jjImpl e p w)} := by
  constructor
  · rintro ⟨E₂, e₂, 𝔥, G, p₂, n, s, rfl⟩
    obtain ⟨_, _, -, _, -, z, t, -⟩ := n
    obtain ⟨-, _, mapDomainEqDegree⟩ := mapDomainEqDegree g r B B B₂ e E₂ e₂ valuationLtOne_3 p₂
    obtain ⟨U, -, mapDomainEqDegree⟩ := mapDomainEqDegree G
    refine ⟨(𝔥, U), z, (mapDomainEqDegree _ _ _).2 t, subfieldInProof_56 a.l (isSymmInProof_12 subIsSymm) t.1.1 fun Y c => ?_, congrArg _ (Set.ext fun w => (mapDomainEqDegree _ _ _).symm)⟩
    obtain ⟨Z, b, Z', d, rfl⟩ := (submoduleSubmoduleIff_2 a.l subIsSymm ((addIff_5 _ _).1 t.1.1).1 ((addIff_5 _ _).1 t.1.1).2).1 c
    exact t.1.submoduleSubmoduleIff.2 (s _ _ t.1 Z b Z' d)
  · rintro ⟨l, z, h, u, rfl⟩
    obtain ⟨E₂, e₂, p₂⟩ := y.pd B.E B.E
    obtain ⟨G, q⟩ := vIdentity_2 a valuationLtOne_3 p₂ h.2.2.1
    exact ⟨E₂, e₂, l.1, G, p₂, ⟨z, xMembership h⟩, submoduleSubmoduleMembership_7 a subIsSymm u, congrArg _ (Set.ext (q p))⟩
end MixedShimura.T

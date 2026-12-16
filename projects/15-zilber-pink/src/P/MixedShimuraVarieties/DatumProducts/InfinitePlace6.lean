import P.MixedShimuraVarieties.DatumProducts.FrameCondition
import P.MixedShimuraVarieties.MixedCaseAssembly.IndBij

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace MixedShimura.NumberFieldValuationCondition_2
open PureShimura MvPolynomial Finset
theorem _root_.ModSpecTheory.infinitePlaceInProof_23 {infinitePlaceInProof : ℕ} (lb : ModSpecTheory.FrameCondition infinitePlaceInProof) (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (wp : AdelicGaloisAction.SubgroupZModCondition_3) (wz : AdelicGaloisAction.SubgroupSubmoduleCondition_2) (st : SiegelModularVarieties.SubgroupOverCondition) (j2Impl : SiegelModularVarieties.SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (matrixInProof_8 : SiegelModularVarieties.SequenceOfBlowupsCondition.SubmoduleSymCondition) (isHomogeneousIdentity : SymplecticEmbeddingZilberPink.MatrixIsHomogeneousCondition) :
    ModSpecTheory.InfinitePlaceSubgroupZModCondition infinitePlaceInProof := fun g M ⟨m0, l⟩ r 𝔲 𝒟 maxLeMaxRightMap B κ _ θ 𝒯 b W c => by
  classical
  obtain ⟨_, _, G⟩ := lb.good g M ⟨m0, l⟩
  obtain ⟨Λ, k, n, H, t, ht, H0, w⟩ := AdelicGaloisAction.arithmeticActionSubring.spanBoundGt a.G.f.submoduleMatrix_17 st a.G.f.conjInProof_40 j2Impl matrixInProof_8 isHomogeneousIdentity x.existsIdealSpan x.lv B.singleIdentity_6 maxLeMaxRightMap G.maxIdentity
  obtain ⟨k', w'⟩ := AdelicGaloisAction.DeprecatedSepTheory.existsSubMembership_4 x.loc b m0 maxLeMaxRightMap
  obtain ⟨_, w⟩ := wp _ _ _ _ B.prodIdentity_2 _ _ _ _ _ _ _ _ _ w w'
  obtain ⟨T, s, e⟩ := wz _ _ _ _ _ _ w W ⟨c.1, Set.Subset.antisymm (fun _ ⟨γ, u, v⟩ => c.2.le ⟨γ, ((x.lv _ 3).1 γ).2 ((((x.lv _ M).1 γ).1 u).imp_right
    fun o i j => (Int.natCast_dvd_natCast.2 maxLeMaxRightMap).trans (o i j)), v⟩)
    fun z u => ⟨1, one_mem _, z, u, by simp [arithmeticAction]⟩⟩
  have X : ∀ q ∈ B.X r, B.π (OptimalSubvarieties.rankLeMinpoly q.1) ∈ B.DsImpl.X := fun q u => B.singleIdentity_6.2.2.2.2.1.1 u.1.2
  refine ⟨{f ∈ _ | ∀ q ∈ B.X r, B.filterInProof_4 q ∈ W → f q = 0}, Set.sep_subset _ _, Set.ext fun p => and_congr_right fun u =>
    ⟨fun v f o => o.2 p u v, fun v => e.ge ⟨(B.prodIdentity_2.2.1 _ _).2 ⟨X p u, u.2⟩, fun f o => ?_⟩⟩⟩
  obtain ⟨d, P, hP, -, rfl⟩ := s o
  obtain ⟨γ, m, g0Impl, g1⟩ := 𝒟.gen p.1 u.1 (univ.image fun c => Finsupp.single (none, c) 1) (by
    simp [OptimalSubvarieties.DegreeSumCondition, OptimalSubvarieties.inlIdentity])
  choose j hj using fun c => g1 _ (mem_image_of_mem _ (mem_univ c))
  obtain ⟨i₀, i0⟩ := Function.ne_iff.1 (b.model.ne _ u.2)
  obtain ⟨a₀, a0⟩ := Function.ne_iff.1 (𝒟.model.ne _ u.1)
  have k1Impl : ∀ q ∈ B.X r, ∀ c, ∏ l, 𝒟.θ q.1 (j c l) = SiegelModularVarieties.spanBound M (OptimalSubvarieties.rankLeMinpoly q.1) c * γ.prod fun k e => OptimalSubvarieties.co M q.1 k ^ e := fun q u c => by
    rw [← (((a.b.hB1 g r).1 _ u.1).2.2.2 M (none, c)).2]
    exact (Finsupp.prod_finsetSum_index (fun _ => pow_zero _) fun _ => pow_add _).trans (by
      rw [← hj, Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ => pow_add _]; simp)
  have k2Impl : ∀ q ∈ B.X r, (H (B.π (OptimalSubvarieties.rankLeMinpoly q.1)) ^ k') ^ d * eval (SubmoduleFinAttributeCandData.intermediateFieldIdentity 𝒟.θ θ q) (aeval (fun I : (Fin k' → Fin n → _) × (Fin k → κ) =>
      ((∏ i, ∏ l, ∏ o, .X (j (I.1 i l) o, i₀)) * ∏ i, .X (a₀, I.2 i) : MvPolynomial _ ℂ)) P) =
      ((((γ.prod fun k e => OptimalSubvarieties.co M q.1 k ^ e) * θ q.2 i₀ ^ m) ^ n) ^ k' * 𝒟.θ q.1 a₀ ^ k) ^ d * eval (AdelicGaloisAction.intermediateFieldIdentity B.e (fun x (I : Fin k' → Fin n → _) =>
        ∏ i, H x * ∏ l : Fin n, SiegelModularVarieties.spanBound M (t x) (I i l)) (fun x (I : Fin k → κ) => ∏ i, θ x (I i)) (B.filterInProof_4 q)) P := fun q u => by
    rw [show ∀ x G, eval x (aeval G P) = eval (fun I => eval x (G I)) P from fun _ _ => eval₂Hom_bind₁ _ _ _ _, ← hsmImpl hP, ← hsmImpl hP]
    refine congrArg (eval · P) (funext fun I => ?_)
    simp [SubmoduleFinAttributeCandData.intermediateFieldIdentity, AdelicGaloisAction.intermediateFieldIdentity, SubmoduleFinAttributeCandData.filterInProof_4, AdelicGaloisAction.degreeOfEqMinpoly, prod_mul_distrib, k1Impl q u, show (t fun i => B.π (OptimalSubvarieties.rankLeMinpoly q.1) i) = OptimalSubvarieties.rankLeMinpoly q.1 from ht _ u.1.2]
    ring
  generalize hQ : (aeval _ P : MvPolynomial (Fin 𝒟.n × κ) ℂ) = Q at k2Impl
  have q0 : eval (SubmoduleFinAttributeCandData.intermediateFieldIdentity 𝒟.θ θ p) Q = 0 := v (fun q => eval (SubmoduleFinAttributeCandData.intermediateFieldIdentity 𝒟.θ θ q) Q) ⟨⟨_, Q, hQ ▸ hP.aeval _ fun I => (isHomogeneousInProof_18 fun _ => isHomogeneousInProof_18 fun _ =>
    isHomogeneousInProof_18 fun _ => isHomogeneous_X _ _).mul (isHomogeneousInProof_18 fun _ => isHomogeneous_X _ _), fun _ => trivial, rfl⟩, fun q u z => (mul_eq_zero.1
      ((k2Impl q u).trans (mul_eq_zero_of_right _ ((e.le z).2 _ o)))).resolve_left (pow_ne_zero _ (pow_ne_zero _ (H0 _ (X q u))))⟩
  exact (mul_eq_zero.1 ((k2Impl p u).symm.trans (mul_eq_zero_of_right _ q0))).resolve_left (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _
    (pow_ne_zero _ (mul_ne_zero (prod_ne_zero_iff.2 fun k v => pow_ne_zero _ (g0Impl k v)) (pow_ne_zero _ i0)))) (pow_ne_zero _ a0)))
end MixedShimura.NumberFieldValuationCondition_2
end

import P.MixedShimuraVarieties.MixedLieSubalgebras.LieSub
import P.MixedShimuraVarieties.CutOutByForms.SubmoduleCompletion
import P.MixedShimuraVarieties.MixedSiegelBounds.SubringConditionSubmoduleSubmodule
import P.MixedShimuraVarieties.MixedSiegelBounds.RecThreePos
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree

set_option autoImplicit false
noncomputable section
namespace MixedShimura.NumberFieldFinrankCondition_4
open PureShimura SubmoduleFinAttributeCandData
open SiegelModularVarieties (IdealIndRenameBindData Pt)
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast rtImpl ht simpAllOneNeZero subNeIffGt closedBallMembership)
open PureShimuraBounds (IsAlgebraicSubringCondition A ContainsSpecialLinearImpl casesZero)
open OptimalSubvarieties (ElimInlCondition_2)
open Module (finrank)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {𝔲 : OptimalSubvarieties.Sub r} {B : SubmoduleFinAttributeCandData g}

theorem neIffMulDivMulRight_2 {κ κ' : Type} [Fintype κ] [Fintype κ'] {x : κ → ℂ} {x' : κ' → ℂ} (h : x' ≠ 0) {d t}
    (a : MixedSiegelBounds.NumberFieldFinrankCondition_4 (rtImpl fun i : κ × κ' => x i.1 * x' i.2) d t) : MixedSiegelBounds.NumberFieldFinrankCondition_4 (rtImpl x) d t := by
  obtain ⟨j, t0⟩ := Function.ne_iff.1 h
  obtain ⟨k, _, y, hd, hy, hh⟩ := a
  exact ⟨k, _, fun i => y ((i.1, j), (i.2, j)), hd, fun i => (hy _).trans (mul_div_mul_right _ _ t0),
    le_trans (div_le_div_of_nonneg_right ((Finset.sum_map Finset.univ ⟨fun i : κ × κ => ((i.1, j), (i.2, j)), fun a b e =>
      Prod.ext (congrArg (·.1.1) e) (congrArg (·.2.1) e)⟩ fun i => Height.logHeight₁ (y i)).ge.trans
        (Finset.sum_le_univ_sum_of_nonneg fun _ => Height.zero_le_logHeight₁ _)) (Nat.cast_nonneg _)) hh⟩
theorem aevalIdentity_906 (a : SubmoduleFrameSubalgebraEmbGraphData) (b : LieCanonicalHeightsAddBoundGraphData) (S : EvenAevalIdentityValuationData) (hu : OptimalSubvarieties.ThetaGaloisOrbits.IsSymmSubCondition 𝔲) {p : B.P r} {T N N₁} (pm : p ∈ B.X r) (subgroupInProof : T ∈ OptimalSubvarieties.submoduleSubmodule (OptimalSubvarieties.detNeAlgebraMap g 𝔲) p.1)
    (sz : OptimalSubvarieties.TotalDegreeCondition (OptimalSubvarieties.detNeAlgebraMap g 𝔲 ⊔ closedBallMembership ⊥ T) N) (n2Impl : B.E.LieMvPolynomialCondition (B.E.lieMvPolynomial (B.filterInProof_4 p)) N₁) : EncArrTopEncData M (aevalIdentity_2 M 𝔲 p) (N + N₁) := by
  have e1 : B.filterInProof_4 (T, p.2) = B.filterInProof_4 p := by
    obtain ⟨s, -, rfl⟩ := (((a.l.extInProof_3 g r).2.2 _ pm.1).2.2.2.2.2 𝔲 hu).2.2.2.le subgroupInProof
    exact congrArg (fun τ => AdelicGaloisAction.degreeOfEqMinpoly B.e (B.π τ) p.2) (Matrix.ext fun i j => by simp [OptimalSubvarieties.rankLeMinpoly, OptimalSubvarieties.distBound_6])
  obtain ⟨U, u1, primrecGtUnpair, wittVector⟩ := (((TorCondition.mulIdentityAndCongrRight b.lv b.addBound_3 b.dimInProof_3 b.mulVecLinArithmeticAction b.alg _ 3 _ _ _ three_pos dvd_rfl (Z.subringInProof.b3Impl (S.C B.E)) rfl).2 _ (filterMembership_2 pm)).2.2 _).1 n2Impl
  obtain ⟨w1Impl, w2Impl⟩ := submoduleSubmoduleInclusion_2 a.l hu pm.1 subgroupInProof (OptimalSubvarieties.ThetaGaloisOrbits.lieBound a.l OptimalSubvarieties.ThetaGaloisOrbits.subInProof_68 subgroupInProof.1).1 le_rfl
  have submoduleExpSym := ((b.dimInProof_3 _ _ _ (SubmoduleCondition_4.submoduleSubmoduleIdentity (b.addBound_3 _ _ _ (SubmoduleCondition_4.submoduleSubmoduleIdentity u1)).2.2.2.2.1)).2.1 U (SubmoduleCondition_4.submoduleSubmoduleIdentity u1)
    fun y m => ⟨m.1, SubmoduleCondition_4.submoduleBound (sInf_le u1.2) m.2⟩).2 primrecGtUnpair.le
  refine ⟨(_, U), (T, p.2), ⟨w1Impl, e1 ▸ u1⟩, ⟨OptimalSubvarieties.prodLeDegree sz (by omega), N₁, by omega, wittVector⟩, ?_⟩
  simp only [aevalIdentity_2, submoduleSubmodule, lieInProof_2, w2Impl, submoduleExpSym, e1]
theorem finrankBound_101 (fl : PureShimuraBounds.K.ContainsSpecialLinearNcardCondition) {R : ℕ} (b : ContainsSpecialLinearImpl R) (k : snocLast) [NumberField k] : ∃ (K : snocLast) (_ : NumberField K), k ≤ K ∧
    (∀ z, IsAlgebraicSubringCondition R z → z ∈ K) ∧ finrank ℚ K ≤ finrank ℚ k * A 1 R := by
  obtain ⟨-, -, ζ, -, isIntegralInProof, ez, -, totalDegreeEqElim⟩ := fl R {z | IsAlgebraicSubringCondition R z} b fun _ u => u
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {z : ℂ | IsAlgebraicSubringCondition R z}) :=
    ez ▸ IntermediateField.adjoin.finiteDimensional isIntegralInProof.tower_top
  haveI := OptimalSubvarieties.EffectiveLieBounds.existsNumberFieldFinrank (IntermediateField.adjoin ℚ {z : ℂ | IsAlgebraicSubringCondition R z})
  exact ⟨k ⊔ _, OptimalSubvarieties.EffectiveLieBounds.existsNumberFieldFinrank _, le_sup_left, fun z u => le_sup_right (a := k) (IntermediateField.subset_adjoin ℚ {z : ℂ | IsAlgebraicSubringCondition R z} u),
    (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul_left _ totalDegreeEqElim.1)⟩
theorem powBoundInProof_1447 {b c e : ℕ} (factorialBoundIdentity : ContainsSpecialLinearImpl b) (h : e ≤ b) (h' : c ≤ A 1 b) : ∃ n ≤ A 20 b, ∀ X : ℝ, 2 ≤ X →
    0 ≤ X ^ e + b * (X * c) ^ b ∧ X ^ e + b * (X * c) ^ b ≤ X ^ n :=
  have : b ≤ b := le_rfl
  ((ElimInlCondition_2.idImpl.pow e).add ((ElimInlCondition_2.const b).mul ((ElimInlCondition_2.idImpl.mul (ElimInlCondition_2.const c)).pow b))).matrixAckMembership (by
    repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity)

theorem keySubalgebra (a : SubmoduleFrameSubalgebraEmbGraphData) (b : LieCanonicalHeightsAddBoundGraphData) (fl : PureShimuraBounds.K.ContainsSpecialLinearNcardCondition) (X : OptimalSubvarieties.ThetaValueBounds.Ext) (idealIdentity : MixedSiegelBounds.SubringSubCondition_2) (lc : MixedSiegelBounds.L.SubringNumberFieldCondition_4) : MixedShimuraBounds.RelationTransGenCondition MixedShimuraBounds.SubringFilterCondition MixedShimuraBounds.ContainsSpecialLinearCondition_3 := by
  intro F S pxImpl mk g M lv i f R h p pm d t ar
  replace pm : p ∈ i.B.X i.r := pm
  have grImpl := pxImpl.grImpl.tosubmoduleCompletion
  have hAckBound : 65536 ≤ R := h.2.1.1
  have bindEqAlgebraMap : ContainsSpecialLinearImpl (F R) := hAckBound.trans (MixedShimuraBounds.rStrictBound grImpl R).le
  have expLeNorm : PureShimuraBounds.subringInProof 3 R := ⟨three_pos, dvd_rfl, by omega⟩
  have n1 := i.𝒟.model.ne _ pm.1
  have n2Impl := ((S.C i.B.D).base M lv.1
    ((Nat.dvd_factorial three_pos (le_trans (by omega) (SiegelOptimalBounds.rBound 8 (g + 65536)))).trans lv.2)).1.model.ne _ pm.2
  obtain ⟨N, n, T, subgroupInProof, sz⟩ := MixedSiegelBounds.L.rBoundContainsSpecialLinear_3 a.G a.l a.b X a.h0 idealIdentity lc g M
    ⟨lv.1, (Nat.factorial_dvd_factorial (SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe (by norm_num) _)).trans lv.2⟩ _ _ i.𝒟 R h.1 p.1 pm.1 d t (neIffMulDivMulRight_2 n2Impl ar)
  obtain ⟨k, _, y, hd, hy, hh⟩ := ar
  obtain ⟨K, _, k1Impl, k2Impl, k3⟩ := finrankBound_101 fl bindEqAlgebraMap k
  obtain ⟨h1, h2⟩ := neIffMulDivMulRight n1 n2Impl (P := (· ∈ k)) fun j => Set.mem_of_eq_of_mem (hy j).symm (y j).2
  obtain ⟨N₁, c1, c2⟩ := pxImpl.ofRealIdentity _ _ 3 R h.2.2.2.1 (pxImpl.notBallCountable _) expLeNorm _ _ (filterMembership_2 pm) (degEqZero K fun j => sMemIntermediateField a.G K fun σ s => by
    have q : ∀ {κ : Type} {v : κ → ℂ}, v ≠ 0 → (∀ i, rtImpl v i ∈ k) → IdealIndRenameBindData (fun i => σ (v i)) v := fun n u =>
      simpAllOneNeZero (fun z => n (funext fun i => by simpa using congrFun z i)) (funext fun i => (s _ (k1Impl (u i))).symm.trans (map_div₀ σ _ _))
    obtain ⟨u, hu⟩ := mk g M lv i f R h σ (fun z u => s z (k2Impl z u)) p p ⟨pm, pm, symplecticGroupSymplecticDet σ (q n1 h1) (q n2Impl h2)⟩
    exact (congrFun (subNeIffGt (((S.C i.B.E).ex 3 σ three_pos dvd_rfl (s _ (k2Impl _ (pxImpl.nm.nm _ 3 R h.2.2.2.1 expLeNorm).ζ))).2 _ _ _ hu
      ((S.C i.B.E).wf _ _ _ _ hu).2.2.1)) j).symm)
  refine ⟨N + N₁, ?_, aevalIdentity_906 a b S i.𝒟.symm pm subgroupInProof sz c2⟩
  obtain ⟨m, m1, prodEqMul⟩ := powBoundInProof_1447 bindEqAlgebraMap ((MixedShimuraBounds.ackBound_13 (k := 45) (by omega) (by omega)).trans
    ((MixedShimuraBounds.monotoneIterateOfIdLeLtAckRightLe_2 (m := 1) (n := 9) (by omega) R).trans (grImpl.le R))) le_rfl
  have t0 : 0 ≤ t := (OptimalSubvarieties.ThetaGaloisOrbits.valueNonneg_2 y).trans hh
  have d0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have c3Impl : (N₁ : ℝ) ≤ F R * (d * A 1 (F R)) ^ F R := by
    exact_mod_cast c1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (k3.trans (Nat.mul_le_mul_right _ hd)) _))
  have x2Impl : (2 : ℝ) ≤ d + t + 2 := le_add_of_nonneg_left (add_nonneg d0 t0)
  rw [Nat.cast_add]
  exact (add_le_add n (c3Impl.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg d0 (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right t0).trans (le_add_of_nonneg_right zero_le_two)) (Nat.cast_nonneg _)) _)
      (Nat.cast_nonneg _)))).trans ((prodEqMul _ x2Impl).2.trans (pow_le_pow_right₀ (one_le_two.trans x2Impl) (m1.trans (PureShimuraBounds.ValInvImpTheory.leRflSuccLe grImpl (by decide)))))
end MixedShimura.NumberFieldFinrankCondition_4

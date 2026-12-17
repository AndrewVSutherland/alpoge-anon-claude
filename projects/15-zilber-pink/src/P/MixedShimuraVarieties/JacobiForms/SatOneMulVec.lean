import P.MixedShimuraVarieties.JacobiForms.IsSaturated
import P.MixedShimuraVarieties.MixedSiegelBounds.DistLeAddSpec
import P.PureShimuraVarieties.ShimuraDatumOperations.MulIdentityAndCongrRight
import P.PureShimuraVarieties.ShimuraDatumOperations.ResidualByPow
import P.PureShimuraVarieties.HermitianSymmetricDomains.OneSymmTransSelf

set_option autoImplicit false
noncomputable section
namespace MixedShimura.EvalPderivCondition
open PureShimura SubmoduleFinAttributeCandData Matrix PureShimura.AdelicGaloisAction.ShimuraDatumOperations

theorem mulVecLinIff (x : LieCanonicalHeightsAddBoundGraphData) {D : Dt} {γ : memPts D.n} (h : γ ∈ D.subMembership 1) (U : CoeffConstantZeroCondition D.n) (y : MatrixMvPolynomialCondition D.n ℝ) :
    D.IntegralIdentityLogCondition U y ↔ D.IntegralIdentityLogCondition (U.map (algebraMapIffMul γ).mulVecLin) (arithmeticAction γ y) := by
  have f : ∀ γ ∈ D.subMembership 1, ∀ U y, D.IntegralIdentityLogCondition U y → D.IntegralIdentityLogCondition (U.map (algebraMapIffMul γ).mulVecLin) (arithmeticAction γ y) := fun γ h U y a =>
    let n := (TorCondition.algebraicIndependentEqZero x.lv x.mulVecLinArithmeticAction (((x.lv D 1).1 γ).1 h).1 (TorCondition.submoduleSpanInduction a)).1
    ⟨n.1, n.2.1, TorCondition.arithmeticActionMemSubmodule a.2.2⟩
  have i : algebraMapIffMul γ⁻¹ * algebraMapIffMul γ = 1 := (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans (by
    rw [γ.inv_mul]; exact Matrix.map_one _ (map_zero _) (map_one _))
  refine ⟨f γ h U y, fun a => ?_⟩
  have := f _ (inv_mem h) _ _ a
  rwa [AdelicGaloisAction.arithmeticActionIdentity_2, ← Submodule.map_comp, ← mulVecLin_mul, i, mulVecLin_one, Submodule.map_id] at this

theorem satOneMulVec (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (y : SubgroupZModSpanIdentityDerivation) (t : BaseVarSubMembershipCondition) : SubMembershipSubgroupZModCondition := by
  intro g r B 𝔲 E₂ e₂ 𝔥 G γ δ hδ pd hγ sat
  obtain ⟨m1, prodEqMul, -⟩ := a.l.lieCondition g r g r
  obtain ⟨β, b1Impl, -, b2Impl⟩ := prodEqMul 1 γ (fun _ => one_mulVec _) hγ
  obtain ⟨lieInProof_140, cjImpl⟩ := OptimalSubvarieties.existsDerivation a.G β 𝔥
  have k : ∀ s, ∀ T ∈ OptimalSubvarieties.detEqUniv g r, OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 (OptimalSubvarieties.boundedDegreeMembership s T) ↔ OptimalSubvarieties.IntegralIdentityLogCondition lieInProof_140 (OptimalSubvarieties.boundedDegreeMembership s (SiegelModularVarieties.arithmeticActionImpl γ.1 T)) := fun s T hT => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := ((OptimalSubvarieties.traceDivisibility a.G a.l b1Impl cjImpl).2.2 _ h.1).2.1 h
      rwa [b2Impl s ((m1 _ _).1.1 h.1).1 T hT, OptimalSubvarieties.arithmeticActionEqEval] at this
    · have s0 := ((m1 _ _).1.1 h.1).1
      have e := b2Impl s s0 T hT
      rw [OptimalSubvarieties.arithmeticActionEqEval] at e
      have := ((OptimalSubvarieties.traceDivisibility a.G a.l (OptimalSubvarieties.baseVarInProof_3 a.l b1Impl) (OptimalSubvarieties.derivationInProof_5 β cjImpl)).2.2 _ h.1).2.1 h
      rwa [← e, OptimalSubvarieties.arithmeticActionIdentity_2 a.G a.l b1Impl ((m1 _ _).1.2 ⟨s0, hT⟩)] at this
  have i := OptimalSubvarieties.baseVarInProof_3 a.l hγ
  have k' : ∀ s, ∀ T ∈ OptimalSubvarieties.detEqUniv g r, OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 (OptimalSubvarieties.boundedDegreeMembership s (SiegelModularVarieties.arithmeticActionImpl γ⁻¹.1 T)) ↔ OptimalSubvarieties.IntegralIdentityLogCondition lieInProof_140 (OptimalSubvarieties.boundedDegreeMembership s T) := fun s T hT => by
    have := OptimalSubvarieties.arithmeticActionIdentity_2 a.G a.l i hT
    rw [inv_inv] at this
    rw [k s _ (OptimalSubvarieties.arithmeticActionMembership a.G a.l i hT), this]
  obtain ⟨η, h1, -, h2, -⟩ := (t g r B).1 γ hγ δ hδ
  obtain ⟨ε, e⟩ := (y.lp _ _ _ e₂ pd).2.1 1 η
  have ac : ∀ p q, arithmeticAction ε (AdelicGaloisAction.degreeOfEqMinpoly e₂ p q) = AdelicGaloisAction.degreeOfEqMinpoly e₂ p (arithmeticAction η q) := fun p q => by rw [arithmeticActionIdentity_36 e, TorCondition.arithmeticActionEqEval]
  have l1 : ε ∈ E₂.subMembership 1 := Subgroup.subset_closure ⟨⟨fun z => by
    obtain ⟨c, d, rfl⟩ := uIdentity_2 e₂ z
    rw [e, surjectiveMulVecEq, pd.1, pd.1, eIdentity_5, eIdentity_5, h1.1, Units.val_one, one_mulVec, one_mul, mul_one], Set.Subset.antisymm (by
      rintro _ ⟨z, u, rfl⟩
      obtain ⟨p, q, rfl⟩ := uIdentity_2 e₂ z
      rw [ac]
      exact (pd.2.1 _ _).2 (((pd.2.1 p q).1 u).imp_right (TorCondition.aevalMemO h1))) fun z u => by
      obtain ⟨p, q, rfl⟩ := uIdentity_2 e₂ z
      obtain ⟨q, v, rfl⟩ := h1.2.ge ((pd.2.1 p q).1 u).2
      exact ⟨_, (pd.2.1 p q).2 ⟨((pd.2.1 _ _).1 u).1, v⟩, ac p q⟩⟩, fun _ _ => one_dvd _⟩
  refine ⟨lieInProof_140, G.map (algebraMapIffMul ε).mulVecLin, fun T T' h Z u Z' u' => ?_, fun p z hz => and_congr (k _ _ hz.1) ?_⟩
  · have n := ((m1 _ _).1.1 h.1).2
    exact (k' Z Z' u'.1).1 (sat T _ ((k' T T' n).2 h) Z u _ (((OptimalSubvarieties.traceDivisibility a.G a.l i ((a.l.extInProof_20 g r _
      ((a.l.extInProof_10 g r).2.2.1 _ i).1).2.1 𝔲)).2.2 T' n).2.2.1.le ⟨Z', u', rfl⟩))
  · rw [mulVecLinIff x l1, ac, (h2 z hz).2]
end MixedShimura.EvalPderivCondition

import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.StabEqv
import P.PureShimuraVarieties.ShimuraDatumOperations.HconnMulKroneckerMul
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord

set_option autoImplicit false
noncomputable section
namespace PureShimura.MonodromyBounds.FderivRestrictScalarsSubAddTheory
open Matrix Complex PureShimura.H PureShimura.MonodromyFramework PureShimura.MonodromyFramework.intermediateFieldInProof_13 PureShimura.L Kronecker
open SiegelModularVarieties.SequenceOfBlowupsCondition (U1Impl U2Impl matrixInProof_35 matrixIdentity_78)

def pull {g g₀ : MatrixMvPolynomialMatrixZeroLocus} {p : Type} [Fintype p] [DecidableEq p] (R : MatrixSubmodulePosIsConnectedData g₀ p) (π : submoduleAddSubmonoid g →* submoduleAddSubmonoid g₀) (f : submoduleInProof_9 g → submoduleInProof_9 g₀)
    (a : AnalyticOnNhd ℂ f g.X) (m : ∀ v ∈ g.X, f v ∈ g₀.X ∧ ∀ γ, f (submoduleInProof_13 γ v) = submoduleInProof_13 (π γ) (f v)) : MatrixSubmodulePosIsConnectedData g p where
  ρ := R.ρ.comp π
  K v := R.K (f v)
  H v := R.H (f v)
  analyticAtGtPolynomial := ⟨fun i j v h => (R.analyticAtGtPolynomial.1 i j _ (m v h).1).comp (a v h).restrictScalars,
    fun i j v h => (R.analyticAtGtPolynomial.2 i j _ (m v h).1).comp (a v h).restrictScalars⟩
  pos v h := ⟨(R.pos _ (m v h).1).1, fun w => by
    have h3 := (a v h).differentiableAt
    rw [matrixIdentity_78 (fun i j => (R.analyticAtGtPolynomial.2 i j _ (m v h).1).differentiableAt) (h3.restrictScalars ℝ),
      matrixIdentity_78 (fun i j => (R.analyticAtGtPolynomial.1 i j _ (m v h).1).differentiableAt) (h3.restrictScalars ℝ), (R.pos _ (m v h).1).2,
      h3.fderiv_restrictScalars ℝ]
    exact congrArg (fun z => _ * matrixInProof_35 ℝ R.K _ z) ((fderiv ℂ f v).map_smul I w).symm⟩
  inv γ v h := by rw [(m v h).2]; exact R.inv (π γ) _ (m v h).1
  matrixEqFinitePlace β h h' := R.matrixEqFinitePlace (f ∘ β) (a.comp h h') fun _ hu => (m _ (h' hu)).1

theorem continuousOnIdentity (subringInProof_26 : BasisDifferentiableCondition) (subgroupZMod_3 : SubringSubmoduleConditionCondition) {D : Dt} {g : MatrixMvPolynomialMatrixZeroLocus} (R : PrImpl D g) (j : Bool) : ContinuousOn (R.pt j) g.X ∧
    ∃ H : MatrixSubmodulePosIsConnectedData g (Fin D.n), (∀ γ, H.ρ γ = (R.ρ j γ).1.1) ∧ ∀ v ∈ g.X, H.K v = (2 : ℝ) • ad D.L ℝ (R.pt j v) := by
  obtain ⟨c, hc⟩ := subringInProof_26 D
  obtain ⟨a, ρ, TotalDegreeValuationSubringCondition, matrixInProof_24, aMemIntermediateField, h₁, h₂⟩ := hc 3
  obtain ⟨H, r1, r2⟩ := subgroupZMod_3 D c 3 a ρ TotalDegreeValuationSubringCondition matrixInProof_24 h₁ h₂ aMemIntermediateField
  obtain ⟨l, hl⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  have b := fun v h => c.bij.2 _ (R.mem j v h).1
  have analyticAtGtPolynomial : AnalyticOnNhd ℂ (fun v => c.cd (R.pt j v)) g.X := AnalyticOnNhd.congr g.op
    (fun v h => ((LinearMap.toContinuousLinearMap l).analyticAt _).comp (R.analyticAtGtPolynomial j v h)) fun v h =>
      (congrArg l (b v h).2.2.symm).trans (LinearMap.congr_fun hl _)
  exact ⟨(c.analyticAtGtPolynomial.1.continuousOn.comp analyticAtGtPolynomial.continuousOn fun v h => (b v h).1).congr fun v h => (b v h).2.1.symm,
    pull H (R.ρ j) _ analyticAtGtPolynomial fun v h => ⟨(b v h).1, fun γ => ((if_pos (b v h).1).trans ((aMemIntermediateField.1 _ _).1.trans (by
      rw [(b v h).2.1, (R.mem j v h).2]))).symm⟩, fun γ => r1 _, fun v h => (r2 _).trans (by rw [(b v h).2.1])⟩

variable {D : Dt}
theorem adjoinLeSubmodule {φ : Module.End ℝ (FlipCondition D.n ℝ)} {Λ : Set (FlipCondition D.n ℤ)} (h : ∀ y ∈ Λ, φ (spanInsert y) ∈ submoduleInProof_67 Λ) : Stab φ Λ :=
  fun _ m => (Submodule.span_le (p := (submoduleInProof_67 Λ).comap φ)).2 (Set.image_subset_iff.2 h) m
theorem arithmeticActionIdentity_9 (γ : memPts D.n) (y : MatrixMvPolynomialCondition D.n ℝ) : matrixInProof_4 (algebraMapIffMul γ) *ᵥ y = arithmeticAction γ y :=
  congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem powIdentity_46 (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (c2 : F.C2Impl) {B : Set (MatrixMvPolynomialCondition D.n ℝ)} {U : CoeffConstantZeroCondition D.n}
    (n : B.Nonempty) (h : ∀ y ∈ B, D.SubSubmoduleCondition U y ∧ B ⊆ D.submoduleSubmodule U y) :
    ∃ Z, (∀ y ∈ B, y - Z ∈ submoduleInProof_2 U) ∧ ∀ γ ∈ D.subMembership 3, arithmeticAction γ '' B = B → arithmeticAction γ Z = Z := by
  obtain ⟨y, m⟩ := n
  obtain ⟨W, w1Impl, w2Impl⟩ : ∃ W, IsLeast {V | ∀ y ∈ B, D.SubSubmoduleCondition V y ∧ B ⊆ D.submoduleSubmodule V y} W :=
    ⟨sInf _, fun z k => ⟨⟨(h z k).1.1, subSInf fun V a => (a z k).1.2.1, fun x b => submoduleIff_9.2 fun V a =>
      (a z k).1.2.2 x (sInf_le a b)⟩, fun x b => ⟨(h x b).1.1, submoduleIff_9.2 fun V a => ((a z k).2 b).2⟩⟩,
      fun _ => sInf_le⟩
  obtain ⟨V, v1, v2, v3⟩ := (dimInProof_2 D W y).1 (w1Impl y m).1
  obtain ⟨a, a1, a2⟩ := (addBound_3 D V y v2.1).2.2.1
  refine ⟨y - a, fun z k => ?_, fun γ g e => ?_⟩
  · rw [← sub_add]
    exact add_mem ((h y m).2 k).2 (submoduleIff_2.2 (v1.trans (w2Impl h)) a1)
  have k := fun z b => mulVecLinArithmeticAction D D _ W z ((lv D 3).2 γ (((lv D 3).1 γ).1 g).1) (w1Impl z b).1
  simp only [show (matrixInProof_4 (algebraMapIffMul γ)).mulVec = arithmeticAction γ from funext (arithmeticActionIdentity_9 γ)] at k
  have q := Submodule.eq_of_le_of_finrank_le (w2Impl (a := W.map (algebraMapIffMul γ).mulVecLin) fun z b => by
    obtain ⟨z', b', rfl⟩ := e.ge b
    exact ⟨(k z' b').1, e.ge.trans ((Set.image_mono (w1Impl z' b').2).trans (k z' b').2.1.le)⟩) (Submodule.finrank_map_le _ _)
  have f := (c2 D V y γ g v2 (by
    rw [v3, (k y m).2.1, ← q]
    exact Set.ext fun x => and_congr_right fun _ => by
      rw [← sub_add_sub_cancel x (arithmeticAction γ y) y, (submoduleInProof_2 W).add_mem_iff_left ((w1Impl y m).2 (e.le ⟨y, m, rfl⟩)).2])).2
  exact (arithmeticActionIdentity_9 γ _).symm.trans ((submoduleIff (W := LinearMap.eqLocus (matrixInProof_4 (algebraMapIffMul γ)).mulVecLin .id)).2
    (fun z b => (matrixIdentity_8 _ z).trans (congrArg isAdicCompleteIdeal (f z b))) a2)

theorem evalEqZero_3 (u1 : U1Impl) (primrecGtUnpair : U2Impl) (subgroupZMod_3 : SubringSubmoduleConditionCondition) : SymCondition_3 := by
  intro lv addBound_3 dimInProof_2 mulVecLinArithmeticAction c2 subringInProof_26 _ key mon D g R d e _ _ h S Γ evalEqFderiv con four
  have valuationBound : ∀ p ∈ S, p.2.1 ∈ g.X := fun p m => (evalEqFderiv.mem p m).2 1 (one_mem Γ)
  choose addBound_2 H r1 r2 using continuousOnIdentity subringInProof_26 subgroupZMod_3 R
  have caImpl : Continuous (ad D.L ℝ) := (matrixInProof_14 D.L ℝ).continuous_of_finiteDimensional
  have mv : ∀ (γ : Γ), ∀ p ∈ S, ∀ j, R.pt j (p.1, inrIdentity γ.1 p.2).2.1 = arithmeticAction (rangeInclusion R Γ j γ).1 (R.pt j p.2.1) :=
    fun γ p m j => (R.mem j _ (valuationBound p m)).2 γ
  refine ⟨fun τ m => ⟨m.2, fun γ => ⟨map_mem_closure (f := fun (τ : Bool → MatrixMvPolynomialCondition D.n ℝ) j => arithmeticAction (rangeInclusion R Γ j γ).1 (τ j))
    (continuous_pi fun j => continuous_const.matrix_mulVec (continuous_apply j)) m.1 ?_, fun j =>
      (((lv D 3).1 _).1 (rangeInclusion R Γ j γ).2).1.2.le ⟨_, m.2 j, rfl⟩⟩⟩, (con.isPreconnected.image _ (continuousOn_pi.2 fun j =>
        (addBound_2 j).comp (continuous_fst.comp continuous_snd).continuousOn valuationBound)).subset_closure (Set.subset_inter subset_closure
        (Set.image_subset_iff.2 fun p m j => (R.mem j _ (valuationBound p m)).1)) Set.inter_subset_left,
    fun j γ => four γ γ.2 j, fun i j Λ lieLeNorm τ m τ' m' => adjoinLeSubmodule fun y k => ?_, ?_⟩
  · rintro _ ⟨p, m, rfl⟩
    exact ⟨_, evalEqFderiv.intermediateFieldAlgebraicNumbers γ γ.2 p m, funext (mv γ p m)⟩
  · refine (submoduleInProof_67 Λ).closed_of_finiteDimensional.closure_subset (map_mem_closure₂ (f := fun τ τ' : Bool → MatrixMvPolynomialCondition D.n ℝ =>
      ad D.L ℝ (τ j - τ' j) * spanInsert y - spanInsert y * ad D.L ℝ (τ i - τ' i)) (by unfold Function.uncurry; fun_prop) m.1 m'.1 ?_)
    rintro _ ⟨p, a, rfl⟩ _ ⟨q, b, rfl⟩
    obtain ⟨R', s1, s2⟩ : ∃ R' : MatrixSubmodulePosIsConnectedData g (Fin D.n × Fin D.n), (∀ γ, R'.ρ γ = (H j).ρ γ ⊗ₖ ((H i).ρ γ⁻¹)ᵀ) ∧
        ∀ v, R'.K v = (H j).K v ⊗ₖ (1 : FlipCondition D.n ℝ)ᵀ + (1 : FlipCondition D.n ℝ) ⊗ₖ (-(H i).K v)ᵀ :=
      ⟨supportLeCard (H j) (evalIdentity_3 u1 primrecGtUnpair (H i)), fun γ => rfl, fun v => by rw [transpose_one]; rfl⟩
    have kkImpl := key g d e h S Γ evalEqFderiv con _ R' (Submodule.span ℤ
      ((fun (z : FlipCondition D.n ℤ) (y : Fin D.n × Fin D.n) => z y.1 y.2) '' Λ)) (fun γ c z t => (Submodule.span_le (p :=
        (Submodule.span ℤ ((fun (z : FlipCondition D.n ℤ) (y : Fin D.n × Fin D.n) => z y.1 y.2) '' Λ)).comap
          (R'.ρ γ).mulVecLin)).2 (by
        rintro _ ⟨z, t, rfl⟩
        refine Submodule.subset_span ⟨_, lieLeNorm ⟨γ, c⟩ z t, funext fun x => ?_⟩
        rw [mulVecLin_apply, s1, r1, r1, map_inv]
        exact (mulIdentity_417 _ _ z x).symm) t) p a q b _ (Submodule.subset_span ⟨y, k, rfl⟩)
    refine ((submoduleInProof_67 Λ).smul_mem_iff (two_ne_zero' ℝ)).1 (mMemSubmodule Λ (fun z => z) ?_)
    convert kkImpl using 1
    refine funext fun x => Eq.symm ?_
    show ((R'.K p.2.1 - R'.K q.2.1) *ᵥ fun x : Fin D.n × Fin D.n => spanInsert y x.1 x.2) x = _
    simp only [s2, sub_mulVec, add_mulVec, Pi.sub_apply, Pi.add_apply, mulIdentity_417, fun j => r2 j _ (valuationBound p a),
      fun j => r2 j _ (valuationBound q b), subIdentity, mul_one, one_mul, mul_neg, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  obtain ⟨U, t1, t2⟩ := mon D g R d e h S Γ false evalEqFderiv con
  obtain ⟨Z, z1Impl, z2Impl⟩ := powIdentity_46 lv addBound_3 dimInProof_2 mulVecLinArithmeticAction c2 (con.nonempty.image _) fun y m => (t1 y m).imp_left And.left
  refine ⟨Z, fun γ => z2Impl _ (rangeInclusion R Γ false γ).2 (Set.Subset.antisymm ?_ ?_), fun Λ lieLeNorm τ m => adjoinLeSubmodule fun y k => ?_⟩
  · rintro _ ⟨_, ⟨p, m, rfl⟩, rfl⟩
    exact ⟨_, evalEqFderiv.intermediateFieldAlgebraicNumbers γ γ.2 p m, mv γ p m false⟩
  · rintro _ ⟨p, m, rfl⟩
    refine ⟨_, ⟨_, evalEqFderiv.intermediateFieldAlgebraicNumbers _ γ⁻¹.2 p m, mv γ⁻¹ p m false⟩, ?_⟩
    rw [map_inv, arithmeticAction, arithmeticAction, mulVec_mulVec]
    exact (congrArg (· *ᵥ _) (idealIdentityIdentity _).1).trans (one_mulVec _)
  refine (submoduleIff (W := (submoduleInProof_67 Λ).comap ((LinearMap.mulRight ℝ (spanInsert y) - LinearMap.mulLeft ℝ (spanInsert y)) ∘ₗ matrixInProof_14 D.L ℝ))).2
    (fun x a => ?_) ((submoduleInProof_2 U).closed_of_finiteDimensional.closure_subset (map_mem_closure
      (f := fun τ : Bool → MatrixMvPolynomialCondition D.n ℝ => τ false - Z) (by fun_prop) m.1 ?_))
  · obtain ⟨n, c, γ, g1, g2⟩ := t2 x a
    have q : ∀ M : FlipCondition D.n ℤ, (Rat.castHom ℝ).mapMatrix (M.map Int.cast) = (Int.castRingHom ℝ).mapMatrix M :=
      fun M => Matrix.ext fun _ _ => Rat.cast_intCast _
    have := congrArg (Rat.castHom ℝ).mapMatrix (g2 (y.map Int.cast))
    simp only [map_sub, map_mul, map_sum, map_rat_smul, q] at this
    show ad D.L ℝ (isAdicCompleteIdeal x) * spanInsert y - spanInsert y * ad D.L ℝ (isAdicCompleteIdeal x) ∈ submoduleInProof_67 Λ
    rw [matrixIdentity_12]
    refine (congrArg (· ∈ submoduleInProof_67 Λ) this).mpr (sum_mem fun i _ => Submodule.smul_of_tower_mem _ _
      (sub_mem ?_ (Submodule.subset_span ⟨y, k, rfl⟩)))
    obtain ⟨δ, b, e⟩ := g1 i
    rw [← map_mul, ← map_mul, ← e]
    exact Submodule.subset_span ⟨_, lieLeNorm ⟨δ, b⟩ y k, rfl⟩
  · rintro _ ⟨p, m, rfl⟩
    exact z1Impl _ ⟨p, m, rfl⟩

end PureShimura.MonodromyBounds.FderivRestrictScalarsSubAddTheory

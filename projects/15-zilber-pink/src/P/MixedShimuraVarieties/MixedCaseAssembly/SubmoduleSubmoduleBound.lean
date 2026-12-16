import P.MixedShimuraVarieties.CutOutByForms.DimSubfield
import P.PureShimuraVarieties.GeneralPosition.ToFunLie

set_option autoImplicit false
noncomputable section
namespace MixedShimura
open PureShimura PureShimura.L Matrix Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {D : Dt} {U V : CoeffConstantZeroCondition D.n} {y y' : MatrixMvPolynomialCondition D.n ℝ} {γ : memPts D.n}
theorem subDep_7 (h : D.SubSubmoduleCondition U y) : ∀ a ∈ D.subDep y, ∀ x ∈ U, ad D.L ℚ a *ᵥ x ∈ U := by
  let N : CoeffConstantZeroCondition D.n :=
    { carrier := {a | ∀ x ∈ U, ad D.L ℚ a *ᵥ x ∈ U}
      add_mem' := fun a b x u => by rw [addIdentity_2, add_mulVec]; exact add_mem (a x u) (b x u)
      zero_mem' := fun x _ => by rw [valueEqZero, zero_mulVec]; exact zero_mem _
      smul_mem' := fun c _ a x u => by rw [matrixMapSmulEq, smul_mulVec]; exact U.smul_mem c (a x u) }
  suffices D.subDep y ≤ N from fun a u => this u
  refine sInf_le (show D.Sub N ∧ y ∈ submoduleInProof_2 N from ⟨fun a u b v x w => ?_, toRMemSubmodule.2 fun φ x w => ?_⟩)
  · rw [mulIdentity_3, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]; exact sub_mem (u _ (v x w)) (v _ (u x w))
  · rw [← matrixIdentityMapNegEq]; exact toRMemSubmodule.1 (h.2.2 x w) φ
theorem matrixEqArithmeticAction (γ : memPts D.n) (y : MatrixMvPolynomialCondition D.n ℝ) : matrixInProof_4 (algebraMapIffMul γ) *ᵥ y = arithmeticAction γ y := by
  have : matrixInProof_4 (algebraMapIffMul γ) = γ.1.map (Int.cast : ℤ → ℝ) := by ext i j; simp [matrixInProof_4, algebraMapIffMul]
  rw [this]; rfl
theorem submoduleSubmoduleInclusion_4 (h : U ≤ V) : D.submoduleSubmodule U y ⊆ D.submoduleSubmodule V y := fun _ a => ⟨a.1, submoduleIff_2.2 h a.2⟩
variable (x : LieCanonicalHeightsAddBoundGraphData)
include x
theorem minpolyIdentityBound_5 (h : D.SubSubmoduleCondition U y) (h' : D.SubSubmoduleCondition V y) (s : D.submoduleSubmodule U y ⊆ D.submoduleSubmodule V y) : D.minpolyIdentity U y ≤ D.minpolyIdentity (U ⊓ V) y :=
  ((x.dimInProof_3 D U y h).2.1 _ (submoduleIdentityMulVecLinApply h h') fun _ a => ⟨a.1, by rw [submoduleIdentity_4]; exact ⟨a.2, (s a).2⟩⟩).1
theorem existsIsUnitFactorial_3 (h : D.SubSubmoduleCondition U y) (h' : D.SubSubmoduleCondition V y) (s : D.minpolyIdentity U y ≤ D.minpolyIdentity (U ⊓ V) y) : D.submoduleSubmodule U y ⊆ D.submoduleSubmodule V y :=
  (((x.dimInProof_3 D _ y (submoduleIdentityMulVecLinApply h h')).2.1 U h (submoduleSubmoduleInclusion_4 inf_le_left)).2 s).ge.trans (submoduleSubmoduleInclusion_4 inf_le_right)
omit x in
theorem existsIsLocalRingIsUnit (h : D.SubSubmoduleCondition U y) (h' : D.SubSubmoduleCondition V y) (s : D.minpolyIdentity U y ≤ D.minpolyIdentity (U ⊓ V) y) : submoduleInProof_2 U ⊓ D.pp y ≤ submoduleInProof_2 V :=
  (Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (submoduleIff_2.2 inf_le_left))
    (by rw [finrankEqMinpolyIdentity h, finrankEqMinpolyIdentity (submoduleIdentityMulVecLinApply h h')]; omega)).ge.trans (inf_le_left.trans (submoduleIff_2.2 inf_le_right))
theorem mulVecLinArithmeticAction_3 (g : PureShimura.ArithmeticActionCondition_2 D.L D.y₀ γ) (h : D.SubSubmoduleCondition U y) : D.SubSubmoduleCondition (U.map (algebraMapIffMul γ).mulVecLin) (arithmeticAction γ y) ∧
    arithmeticAction γ '' D.submoduleSubmodule U y = D.submoduleSubmodule (U.map (algebraMapIffMul γ).mulVecLin) (arithmeticAction γ y) ∧ D.minpolyIdentity (U.map (algebraMapIffMul γ).mulVecLin) (arithmeticAction γ y) = D.minpolyIdentity U y ∧
    D.subDep (arithmeticAction γ y) = (D.subDep y).map (algebraMapIffMul γ).mulVecLin ∧ (D.valuationPrimes U y → D.valuationPrimes (U.map (algebraMapIffMul γ).mulVecLin) (arithmeticAction γ y)) := by
  have := x.mulVecLinArithmeticAction D D _ U y ((x.lv D 1).2 γ g) h
  rwa [show (matrixInProof_4 (algebraMapIffMul γ)).mulVec = arithmeticAction γ from funext (matrixEqArithmeticAction γ)] at this
theorem arithmeticActionIdentity_38 (g : PureShimura.ArithmeticActionCondition_2 D.L D.y₀ γ) (h : y ∈ D.X) : D.sd (arithmeticAction γ y) = D.sd y := by
  obtain ⟨-, -, a, b, -⟩ := mulVecLinArithmeticAction_3 x g (submoduleSpanInduction (subDep_2 h))
  rw [Dt.sd, b, a]; rfl
omit x in
theorem mulVecLinEqU (γ : memPts D.n) (U : CoeffConstantZeroCondition D.n) : (U.map (algebraMapIffMul γ).mulVecLin).map (algebraMapIffMul γ⁻¹).mulVecLin = U := by
  rw [← Submodule.map_comp, ← mulVecLin_mul, show algebraMapIffMul γ⁻¹ * algebraMapIffMul γ = 1 from (idealIdentityIdentity (R := ℚ) γ).2, mulVecLin_one, Submodule.map_id]
theorem mulVecLinInProof_6 (continuousLinearMapProj : MonodromyBounds.MatrixContainsSpecialLinearCondition) (g : γ ∈ D.subMembership 3) (h : D.SubSubmoduleCondition U y) {n : ℕ} (d : D.MatrixSubmoduleCondition U n) : D.MatrixSubmoduleCondition (U.map (algebraMapIffMul γ).mulVecLin) n := by
  obtain ⟨v, hvImpl⟩ := ((x.addBound_3 D U y h).2.1 n).1 d
  exact ((x.addBound_3 D _ _ (mulVecLinArithmeticAction_3 x (((x.lv D 3).1 γ).1 g).1 h).1).2.1 n).2 ⟨_, ((continuousLinearMapProj D).choose_spec U y n v h hvImpl).2.2 γ g⟩
theorem arithmeticActionInProof_10 (continuousLinearMapProj : MonodromyBounds.MatrixContainsSpecialLinearCondition) (g : γ ∈ D.subMembership 3) {c : ℝ} (h : H.MatrixDerivationCondition D y c) : H.MatrixDerivationCondition D (arithmeticAction γ y) c := by
  obtain ⟨U, X, a1, a2, a3, a4Impl, ackBound_2⟩ := h
  obtain ⟨-, -, -, b1Impl, b2Impl⟩ := mulVecLinArithmeticAction_3 x (((x.lv D 3).1 γ).1 g).1 a2.1
  exact ⟨_, X, fun e => a1 (by rw [← mulVecLinEqU γ U, e, Submodule.map_bot]), b2Impl a2, b1Impl ▸ Submodule.map_mono a3, mulVecLinInProof_6 x continuousLinearMapProj g a2.1 a4Impl, ackBound_2⟩
theorem supLeLeSupLeft (continuousLinearMapProj : MonodromyBounds.MatrixContainsSpecialLinearCondition) (D : Dt) (N : ℕ) : ∃ N', ∀ (U V : CoeffConstantZeroCondition D.n) y, D.SubSubmoduleCondition U y → D.SubSubmoduleCondition V y → D.SubSubmoduleCondition (U ⊔ V) y →
    (∃ n ≤ N, D.MatrixSubmoduleCondition U n) → (∃ n ≤ N, D.MatrixSubmoduleCondition V n) → ∃ n ≤ N', D.MatrixSubmoduleCondition (U ⊔ V) n := by
  classical
  obtain ⟨c, PP, c0, hr⟩ := x.red D
  have f := PP.finite_toSet.biUnion fun P _ => (Set.finite_Iic N).biUnion fun n _ => x.find D P c n c0
  obtain ⟨N', hN⟩ := ((f.prod f).image fun p => if h : ∃ n, D.MatrixSubmoduleCondition (p.1 ⊔ p.2) n then h.choose else 0).bddAbove
  refine ⟨N', fun U V y a b s ⟨n, n1, n2Impl⟩ ⟨m, m1, prodEqMul⟩ => ?_⟩
  obtain ⟨γ, g, P, p, r⟩ := hr y a.1
  have g' := (((x.lv D 3).1 γ).1 g).1
  have s' := (mulVecLinArithmeticAction_3 x g' s).1
  have e := (x.addBound_3 D _ _ s').1
  have d := mulVecLinInProof_6 x continuousLinearMapProj (inv_mem g) s' e.choose_spec
  rw [mulVecLinEqU] at d
  refine ⟨_, hN ⟨(U.map (algebraMapIffMul γ).mulVecLin, V.map (algebraMapIffMul γ).mulVecLin), ⟨Set.mem_biUnion p (Set.mem_biUnion n1 ⟨mulVecLinInProof_6 x continuousLinearMapProj g a n2Impl, _, r, (mulVecLinArithmeticAction_3 x g' a).1⟩),
    Set.mem_biUnion p (Set.mem_biUnion m1 ⟨mulVecLinInProof_6 x continuousLinearMapProj g b prodEqMul, _, r, (mulVecLinArithmeticAction_3 x g' b).1⟩)⟩, ?_⟩, d⟩
  simp only [← Submodule.map_sup, dif_pos e]
theorem submoduleSubmoduleLtMinpoly (continuousLinearMapProj : MonodromyBounds.MatrixContainsSpecialLinearCondition) (oneLtLog : AdelicGaloisAction.MvPolynomialSubgroupCondition) (D : Dt) (N c : ℕ) : ∃ N', ∀ (U : CoeffConstantZeroCondition D.n) y y' t, D.SubSubmoduleCondition U y →
    D.submoduleSubmodule U y ⊆ D.submoduleSubmodule (D.subDep y) y → y' ∈ D.submoduleSubmodule U y → AdelicGaloisAction.IntermediateFieldMatrixSubmoduleData D U t y' → (∃ n ≤ N, D.MatrixSubmoduleCondition U n) → H.MatrixDerivationCondition D y' c →
      ∃ V, D.SubSubmoduleCondition V y ∧ D.submoduleSubmodule V y ⊆ D.submoduleSubmodule (D.subDep y) y ∧ D.minpolyIdentity U y < D.minpolyIdentity V y ∧ ∃ n ≤ N', D.MatrixSubmoduleCondition V n := by
  obtain ⟨N', hN⟩ := supLeLeSupLeft x continuousLinearMapProj D (max N c)
  refine ⟨N', fun U y y' t h s w p ⟨n, n1, n2Impl⟩ ⟨V, m, v0, v1, v2, v3, gLePow⟩ => ?_⟩
  have h' := subAddCancelAddMulVec h w
  have nm := submoduleSpanInduction (subDep_2 h.1)
  have am := ((x.dimInProof_5 D _ y).1 (subDep_2 h.1)).1 y' (s w)
  have zModMatrix : V ≤ D.subDep y := v2.trans (sInf_le ⟨am.2.1, am.2.2⟩)
  have k : D.SubSubmoduleCondition (U ⊔ V) y' := by
    refine ⟨w.1, fun a ha b hb => ?_, fun a ha => ?_⟩
    · obtain ⟨a, a1, a', a2, rfl⟩ := Submodule.mem_sup.1 ha
      obtain ⟨b, b1Impl, b', b2Impl, rfl⟩ := Submodule.mem_sup.1 hb
      rw [addIdentity_2, add_mulVec, mulVec_add, mulVec_add, mulVecDotProductEq a b']
      exact add_mem (Submodule.mem_sup_left (add_mem (h.2.1 a a1 b b1Impl) (neg_mem (subDep_7 h' b' (v2 b2Impl) a a1))))
        (add_mem (Submodule.mem_sup_left (subDep_7 h' a' (v2 a2) b b1Impl)) (Submodule.mem_sup_right (v1.1.2.1 a' a2 b' b2Impl)))
    · obtain ⟨a, a1, a', a2, rfl⟩ := Submodule.mem_sup.1 ha
      rw [addIdentity_26, mulVec_add, submoduleIdentity_9]
      exact Submodule.add_mem_sup (h'.2.2 a a1) (v1.1.2.2 a' a2)
  have k' : D.SubSubmoduleCondition (U ⊔ V) y := subAddCancelAddMulVec k ⟨h.1, submoduleIff_2.2 le_sup_left (by simpa using neg_mem w.2)⟩
  refine ⟨_, k', coordSubset x.hc x.coe k' nm fun z hz => ?_, not_le.1 fun le => v0 ?_,
    hN U V y' h' v1.1 k ⟨n, le_max_of_le_left n1, n2Impl⟩ ⟨m, le_max_of_le_right (by exact_mod_cast gLePow), v3⟩⟩
  · obtain ⟨a, a1, b, b1Impl, rfl⟩ := Submodule.mem_sup.1 (submoduleIdentity_9.le hz.1)
    rw [← neg_mem_iff, ← mulVecLinApplyMulVecMulVecEq h.1 hz.2, mulVec_add, mulVec_add]
    exact add_mem (existsIsLocalRingIsUnit h nm (minpolyIdentityBound_5 x h nm s) ⟨wMembership h.2.2 _ (wMembership h.2.2 a a1), _, rfl⟩)
      (wMembership nm.2.2 _ (wMembership nm.2.2 b (submoduleIff_2.2 zModMatrix b1Impl)))
  · have e := ((x.dimInProof_3 D U y' h').2.1 _ k (submoduleSubmoduleInclusion_4 le_sup_left)).2 (((minpolyIdentityBound_2 k' w.1).trans le).trans (minpolyIdentityBound_2 h' h.1))
    have valuationIff_5 := ((x.dimInProof_2 D V y').2 v1).2.2 U y' h' ((submoduleSubmoduleInclusion_4 le_sup_right).trans e.ge)
    have algebraMapIdentity_3 := cenIff.1 ((((oneLtLog D).2 y' w.1).1 _).2 (p.2 _ p.1 (valueEqZero_5 _)))
    refine le_bot_iff.1 (v1.2 ⊥ (fun a _ b hb => by rw [show b = 0 from hb, mulVec_zero]; exact zero_mem _) fun z hz => ?_)
    have : ad D.L ℝ y' *ᵥ z = 0 := wMembership (W := ⊥) (fun a ha => p.2 a (valuationIff_5 ha) (algebraMapIdentity_3 a (v2 ha))) z hz.1
    rw [← neg_mem_iff, ← mulVecLinApplyMulVecMulVecEq w.1 hz.2, this, mulVec_zero]; exact zero_mem _
end

section
open OptimalSubvarieties SiegelModularVarieties
variable {g r M : ℕ} {𝔩 𝔨 𝔪 : Lie (g + r)} {T : Pt (g + r)} (a : SubmoduleFrameSubalgebraEmbGraphData)
theorem normalizerBound (l : submoduleFrame) (𝔲 : Sub r) (h : ∀ A ∈ 𝔩, LowLieCondition A) : 𝔩 ≤ (detNeAlgebraMap g 𝔲).normalizer := fun A hA => by
  obtain ⟨a1, a2, a3, -⟩ := l.extInProof_7 g r
  obtain ⟨b, c, hc⟩ := h A hA
  obtain ⟨a, v, S, b1Impl, -, rfl⟩ := (a2 ℚ A (-c)).1 ⟨b, by simpa using hc⟩
  refine (LieSubalgebra.mem_normalizer_iff _ _).2 fun B hB => ?_
  obtain ⟨S', b2Impl, rfl⟩ := (a3 𝔲 B).1 hB
  exact (a3 𝔲 _).2 ⟨_, 𝔲.smul_mem (2 * c) b2Impl, ((a1 ℚ (-c) 0 0 a 0 v 0 S S').2.2.2.2 b1Impl (by simp [SubringIsHomogeneousOneData])).trans (by simp [bkImpl])⟩
theorem submoduleSpanMonoLe_2 (h : 𝔩 ≤ 𝔨) (T : Pt (g + r)) : evalEqCoeff 𝔩 T ≤ evalEqCoeff 𝔨 T := Submodule.span_mono (Set.image_mono h)
include a
theorem submoduleSubmoduleIff_6 (h : OptimalSubvarieties.SubSubmoduleCondition 𝔩 T) (h' : OptimalSubvarieties.SubSubmoduleCondition 𝔨 T) : OptimalSubvarieties.submoduleSubmodule 𝔩 T ⊆ OptimalSubvarieties.submoduleSubmodule 𝔨 T ↔ evalEqCoeff 𝔩 T ≤ evalEqCoeff 𝔨 T := by
  obtain ⟨-, -, e, i, -⟩ := (a.l.extInProof_12 g r 𝔩 T h).2.2.2.1 𝔨 h'
  rw [i]
  show finrank ℂ (evalEqCoeff 𝔩 T) ≤ finrank ℂ (evalEqCoeff (𝔩 ⊓ 𝔨) T) ↔ _
  rw [e]
  exact ⟨fun u => (Submodule.eq_of_le_of_finrank_le inf_le_left u).ge.trans inf_le_right, fun u => by rw [inf_eq_left.2 u]⟩
theorem submoduleSubmoduleInclusion_2 (h : OptimalSubvarieties.SubSubmoduleCondition 𝔩 T) (h' : OptimalSubvarieties.SubSubmoduleCondition 𝔨 T) (n : 𝔨 ≤ 𝔩.normalizer) (m : OptimalSubvarieties.SubSubmoduleCondition 𝔪 T) (s : OptimalSubvarieties.submoduleSubmodule 𝔩 T ⊆ OptimalSubvarieties.submoduleSubmodule 𝔪 T)
    (s' : OptimalSubvarieties.submoduleSubmodule 𝔨 T ⊆ OptimalSubvarieties.submoduleSubmodule 𝔪 T) : OptimalSubvarieties.submoduleSubmodule (𝔩 ⊔ 𝔨) T ⊆ OptimalSubvarieties.submoduleSubmodule 𝔪 T := by
  obtain ⟨-, -, e, -, i⟩ := (a.l.extInProof_12 g r 𝔩 T h).2.2.2.1 𝔨 h'
  obtain ⟨i1Impl, i2Impl⟩ := i n
  have i3Impl : finrank ℂ (evalEqCoeff (𝔩 ⊔ 𝔨) T) + finrank ℂ (evalEqCoeff (𝔩 ⊓ 𝔨) T) = finrank ℂ (evalEqCoeff 𝔩 T) + finrank ℂ (evalEqCoeff 𝔨 T) := i2Impl
  have i4Impl := Submodule.finrank_sup_add_finrank_inf_eq (evalEqCoeff 𝔩 T) (evalEqCoeff 𝔨 T)
  rw [e] at i3Impl
  exact (submoduleSubmoduleIff_6 a i1Impl m).2 ((Submodule.eq_of_le_of_finrank_le (sup_le (submoduleSpanMonoLe_2 le_sup_left T) (submoduleSpanMonoLe_2 le_sup_right T)) (by omega)).ge.trans
    (sup_le ((submoduleSubmoduleIff_6 a h m).1 s) ((submoduleSubmoduleIff_6 a h' m).1 s')))
theorem arithmeticActionInProof_8 {𝔲 : Sub r} (subIsSymm : ThetaGaloisOrbits.IsSymmSubCondition 𝔲) {γ : submoduleAddSubmonoid (g + r)} (i : baseVarInProof γ) {c : ℕ} (h : ThetaGaloisOrbits.SubValuationSubringCondition 𝔲 c T) : ThetaGaloisOrbits.SubValuationSubringCondition 𝔲 c (SiegelModularVarieties.arithmeticActionImpl γ.1 T) := by
  obtain ⟨𝔫, n1, n2Impl, toNNRealSubmodule, powBoundInProof_3⟩ := h
  obtain ⟨hAckBound_7, c1⟩ := existsDerivation a.G γ 𝔫
  obtain ⟨t1, -, t2⟩ := traceDivisibility a.G a.l i c1
  obtain ⟨t3Impl, -, univPiFinset, -⟩ := t2 T n1.1
  have ltOfLeOfNeSubAddCancel := ((traceDivisibility a.G a.l i (derivationLie a.G a.l i 𝔲 n1.1)).2.2 T n1.1).2.2.1
  have powBoundInProof_10 := ((traceDivisibility a.G a.l i ((a.l.extInProof_20 g r _ ((a.l.extInProof_10 g r).2.2.1 γ i).1).2.1 𝔲)).2.2 T n1.1).2.2.1
  refine ⟨hAckBound_7, t3Impl n1, by rw [← univPiFinset, ← ltOfLeOfNeSubAddCancel]; exact Set.image_mono n2Impl, fun u => toNNRealSubmodule fun Z z => ?_, t1 c powBoundInProof_3⟩
  obtain ⟨Z', z1Impl, z2Impl⟩ := powBoundInProof_10.ge (u (univPiFinset.le ⟨Z, z, rfl⟩))
  rwa [← arithmeticActionIdentity_2 a.G a.l i z.1, ← z2Impl, arithmeticActionIdentity_2 a.G a.l i z1Impl.1]
theorem submoduleSubmoduleBound (g r N c : ℕ) : ∃ N', ∀ (𝔮 𝔫 lieInProof_139 : Lie (g + r)) (𝔲 subInProof_23 : Sub r) T T', ThetaGaloisOrbits.IsSymmSubCondition 𝔲 → ThetaGaloisOrbits.IsSymmSubCondition subInProof_23 → LieSubNormalizerClsData 𝔮 𝔫 lieInProof_139 subInProof_23 → detNeAlgebraMap g 𝔲 ≤ 𝔫 → OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 T →
    OptimalSubvarieties.SubSubmoduleCondition 𝔫 T → T' ∈ OptimalSubvarieties.submoduleSubmodule 𝔫 T → OptimalSubvarieties.IntegralIdentityLogCondition lieInProof_139 T' → OptimalSubvarieties.submoduleSubmodule 𝔫 T ⊆ OptimalSubvarieties.submoduleSubmodule (lieInProof_2 𝔲 T) T → TotalDegreeCondition 𝔫 N → ThetaGaloisOrbits.SubValuationSubringCondition subInProof_23 c T' →
      ∃ 𝔪, OptimalSubvarieties.SubSubmoduleCondition 𝔪 T ∧ detNeAlgebraMap g 𝔲 ≤ 𝔪 ∧ OptimalSubvarieties.submoduleSubmodule 𝔪 T ⊆ OptimalSubvarieties.submoduleSubmodule (lieInProof_2 𝔲 T) T ∧ OptimalSubvarieties.minpolyIdentity 𝔫 T < OptimalSubvarieties.minpolyIdentity 𝔪 T ∧ TotalDegreeCondition 𝔪 N' := by
  obtain ⟨c₀, c0, red⟩ := a.G.red g
  obtain ⟨𝒩, f, hN⟩ := (a.l.conjInProof_2 g r).2.1 c₀ (max N c) c0
  choose z hz using (a.l.conjInProof_2 g r).1
  obtain ⟨N', b⟩ := ((f.prod f).image fun p => z (p.1 ⊔ p.2 ⊓ p.1.normalizer)).bddAbove
  refine ⟨N', fun 𝔮 𝔫 lieInProof_139 𝔲 subInProof_23 T T' subIsSymm hLogInProof_6 s u aMembership n w pInProof_2 valuationLtOne sz ⟨𝔨, k1Impl, k2Impl, k3, k4⟩ => ?_⟩
  have LieSubmoduleSubmoduleCondition := a.l.extInProof_12 g r
  have LieSubmoduleCondition := (a.l.extInProof_3 g r).2.2
  obtain ⟨n', w1Impl, w2Impl⟩ := (LieSubmoduleSubmoduleCondition 𝔫 T n).2.1 T' w
  obtain ⟨γ, i, hr⟩ := (a.l.extInProof_8 g r).2.2.2.2.2.2 c₀ red T' w.1
  have i' := baseVarInProof_3 a.l i
  have back : ∀ 𝔩, OptimalSubvarieties.SubSubmoduleCondition 𝔩 T' → TotalDegreeCondition 𝔩 (max N c) → ∃ hMkInProof ∈ 𝒩, ∃ hLamSubmodule, numberFieldHeight (derivationInProof γ⁻¹.1) hMkInProof hLamSubmodule ∧ OptimalSubvarieties.SubSubmoduleCondition hMkInProof (SiegelModularVarieties.arithmeticActionImpl γ.1 T') ∧
      OptimalSubvarieties.submoduleSubmodule hMkInProof (SiegelModularVarieties.arithmeticActionImpl γ.1 T') = SiegelModularVarieties.arithmeticActionImpl γ.1 '' OptimalSubvarieties.submoduleSubmodule 𝔩 T' ∧ ∀ 𝔲, detNeAlgebraMap g 𝔲 ≤ 𝔩 → detNeAlgebraMap g 𝔲 ≤ hMkInProof := fun 𝔩 h z => by
    obtain ⟨lieInProof_138, c1⟩ := existsDerivation a.G γ 𝔩
    obtain ⟨t1, t2, t3Impl⟩ := traceDivisibility a.G a.l i c1
    obtain ⟨hMkInProof, m, -, x1, x2Impl, powBoundInProof_2⟩ := (hN _ _ hr (t1 _ z)).2 ((t3Impl T' w.1).1 h)
    exact ⟨hMkInProof, m, _, (existsDerivation a.G γ⁻¹ hMkInProof).choose_spec, x1, x2Impl.trans (t3Impl T' w.1).2.2.1.symm, fun 𝔲 e => powBoundInProof_2 𝔲 (t2 𝔲 e)⟩
  obtain ⟨hHQDistinct, m1, -, -, x1, x2Impl, powBoundInProof_2⟩ := back 𝔫 n' (prodLeDegree sz (le_max_left _ _))
  obtain ⟨modelLie, prodEqMul, -, -, y1Impl, y2, -⟩ := back 𝔨 k1Impl (prodLeDegree k4 (le_max_right _ _))
  have u1 : detNeAlgebraMap g subInProof_23 ≤ 𝔫 := s.le.2.2.2.trans inf_le_right
  have am := (LieSubmoduleCondition T n.1).2.2.2.2.2 𝔲 subIsSymm |>.1
  have am' := am.submoduleSubmoduleIff.1 (valuationLtOne w)
  have weightInProof := ((LieSubmoduleSubmoduleCondition _ T (am.inlEqMvPolynomial a.l)).2.1 T' (valuationLtOne w)).2.1
  have km : OptimalSubvarieties.submoduleSubmodule 𝔨 T' ⊆ OptimalSubvarieties.submoduleSubmodule (lieInProof_2 𝔲 T) T' := k2Impl.trans (by
    rw [lieInProof_2, sup_comm]
    exact submoduleSubmoduleInclusion_2 a ((LieSubmoduleCondition T' w.1).2.2.2.2.2 subInProof_23 hLogInProof_6).2.1 ((LieSubmoduleCondition T' w.1).1.inlEqMvPolynomial a.l) (normalizerBound a.l subInProof_23 (LieSubmoduleCondition T' w.1).1.2.1) (am'.inlEqMvPolynomial a.l)
      ((submoduleSubmoduleInclusion u1 _).trans (by rw [w1Impl, weightInProof]; exact valuationLtOne)) (submoduleSubmoduleInclusion (am'.subDepLeU a.l) _))
  have mulIdentity_16 : OptimalSubvarieties.SubSubmoduleCondition (modelLie ⊓ hHQDistinct.normalizer) (SiegelModularVarieties.arithmeticActionImpl γ.1 T') ∧ OptimalSubvarieties.submoduleSubmodule modelLie (SiegelModularVarieties.arithmeticActionImpl γ.1 T') ⊆ OptimalSubvarieties.submoduleSubmodule (modelLie ⊓ hHQDistinct.normalizer) (SiegelModularVarieties.arithmeticActionImpl γ.1 T') := by
    obtain ⟨𝔭, p1, p2⟩ := (a.l.extInProof_3 g r).2.1
    have ap := (p2 _ x1.1).1.normalizerInProof a.l x1
    obtain ⟨e1, e2, -⟩ := (LieSubmoduleSubmoduleCondition modelLie _ y1Impl).2.2.2.1 _ (ap.inlEqMvPolynomial a.l)
    rw [← inf_assoc, inf_eq_left.2 (show modelLie ≤ 𝔭 from fun A h => (p1 A).2 (y1Impl.2.1 A h))] at e1 e2
    refine ⟨e1, e2.ge.trans' (Set.subset_inter subset_rfl ?_)⟩
    rw [y2]
    refine (Set.image_mono k2Impl).trans (((traceDivisibility a.G a.l i (derivationLie a.G a.l i subInProof_23 w.1)).2.2 T' w.1).2.2.1.le.trans (submoduleSubmoduleInclusion (sup_le (ap.subDepLeU a.l) ?_) _))
    exact le_inf (fun A h => (p1 A).2 (x1.2.1 A (powBoundInProof_2 _ u1 h))) ((powBoundInProof_2 _ u1).trans hHQDistinct.le_normalizer)
  have evalEqOne := (((LieSubmoduleSubmoduleCondition hHQDistinct _ x1).2.2.2.1 _ mulIdentity_16.1).2.2.2.2 inf_le_right).1
  obtain ⟨𝔪, c1⟩ := existsDerivation a.G γ⁻¹ (hHQDistinct ⊔ modelLie ⊓ hHQDistinct.normalizer)
  obtain ⟨t1, t2, t3Impl⟩ := traceDivisibility a.G a.l i' c1
  obtain ⟨univPiFinset, -, ltOfLeOfNeSubAddCancel, -⟩ := t3Impl _ x1.1
  rw [arithmeticActionIdentity_2 a.G a.l i w.1] at univPiFinset ltOfLeOfNeSubAddCancel
  have up : ∀ 𝔩, SiegelModularVarieties.arithmeticActionImpl γ.1 '' OptimalSubvarieties.submoduleSubmodule 𝔩 T' ⊆ OptimalSubvarieties.submoduleSubmodule (hHQDistinct ⊔ modelLie ⊓ hHQDistinct.normalizer) (SiegelModularVarieties.arithmeticActionImpl γ.1 T') → OptimalSubvarieties.submoduleSubmodule 𝔩 T' ⊆ OptimalSubvarieties.submoduleSubmodule 𝔪 T' :=
    fun 𝔩 h Z z => ltOfLeOfNeSubAddCancel.le ⟨_, h ⟨Z, z, rfl⟩, arithmeticActionIdentity_2 a.G a.l i z.1⟩
  have s1 := up 𝔫 (x2Impl.ge.trans (submoduleSubmoduleInclusion le_sup_left _))
  have s2 := up 𝔨 (y2.ge.trans (mulIdentity_16.2.trans (submoduleSubmoduleInclusion le_sup_right _)))
  obtain ⟨q1Impl, q2Impl, q3Impl⟩ := (LieSubmoduleSubmoduleCondition 𝔪 T' (univPiFinset evalEqOne)).2.1 T (s1 (w1Impl.ge (yMemSubmoduleSubmodule _ n.1)))
  refine ⟨𝔪, q1Impl, t2 _ ((powBoundInProof_2 _ u).trans le_sup_left), ?_, not_le.1 fun le => k3 ?_, prodLeDegree (t1 _ (hz _)) (b ⟨(hHQDistinct, modelLie), ⟨m1, prodEqMul⟩, rfl⟩)⟩
  · obtain ⟨submoduleInProof_681, c2⟩ := existsDerivation a.G γ (lieInProof_2 𝔲 T)
    obtain ⟨r1, -, r2, -⟩ := (traceDivisibility a.G a.l i c2).2.2 T' w.1
    have := submoduleSubmoduleInclusion_2 a x1 mulIdentity_16.1 inf_le_right (r1 (am'.inlEqMvPolynomial a.l)) (by rw [x2Impl, ← r2, w1Impl, weightInProof]; exact Set.image_mono valuationLtOne)
      ((submoduleSubmoduleInclusion inf_le_left _).trans (by rw [y2, ← r2]; exact Set.image_mono km))
    rw [q2Impl, ← weightInProof, ← ltOfLeOfNeSubAddCancel]
    rintro _ ⟨Z, z1Impl, rfl⟩
    obtain ⟨Z', z2Impl, rfl⟩ := r2.ge (this z1Impl)
    rwa [arithmeticActionIdentity_2 a.G a.l i z2Impl.1]
  · have e1 := minpolyIdentityBound_3 a.l n' (univPiFinset evalEqOne) s1
    have e2 := ((LieSubmoduleSubmoduleCondition 𝔪 T' (univPiFinset evalEqOne)).2.2.2.1 𝔫 n').2.2.2.1.2 (by rw [inf_comm]; omega)
    rw [← (a.l.conjInProof_7 g r _ _ _ 𝔲 subInProof_23 T T' s u aMembership w pInProof_2).2.2]
    exact Set.subset_inter ((s2.trans e2).trans w1Impl.le) (k2Impl.trans (submoduleSubmoduleInclusion (sup_le (pInProof_2.subDepLeU a.l) (s.le.2.2.2.trans inf_le_left)) _))
end
end MixedShimura

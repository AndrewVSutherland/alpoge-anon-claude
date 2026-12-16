import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.SubalgebraSubmodule

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.SplitTorusWeights
open Matrix PureShimura.L PureShimura.ChevalleyGroups PadicFrobenius PadicFrobenius.K PadicFrobenius.A Complex
open PureShimura.LT.A hiding idealEqFinrank singleIdentity_4 castEqMatrix injectiveInProof_12 
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Decompositions (subMemSubmodule logBound_4)
open matrixInProof_3 (idealEqFinrank algebraicIndependentEqZero DenEqvCondition DisjointRenamingCondition)
open PureShimuraBounds.subalgebraInProof_2 (analyticAtEqSum existsSubgroupNatAbs existsSubgroupIsUnit submoduleEqM_2 detIdentity_27 natAbsNeZero mvPolynomialNeOne subgroupInProof_65 subgroupInProof_64 subgroupInProof_67)
theorem _root_.PureShimuraBounds.subalgebraInProof_2.etaleLam (w : SubringCountableCondition) : PureShimuraBounds.subalgebraInProof_2.SubgroupTopCondition_3 (PureShimuraBounds.subalgebraInProof_2.submoduleInProof_12 · 32) ElimInrBindCondition rfl := fun D C g selImpl R₀ rootSubalgebra_2 => by
  have hT := analyticAtEqSum rootSubalgebra_2.1
  choose b hb using g.hH.1.base.1
  have u1 : ∀ (t : Fin g.l → _) Q Q', (MatrixStdSurjectiveProjectionData g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) → (MatrixStdSurjectiveProjectionData g.H g.H₀ Q' ∧ ∀ j, Q' (b j) (t j) = 1) → Q = Q' :=
    fun t Q Q' a a' => a.1.toPIdentity a'.1 hb a.2 a'.2
  have primrecGtUnpair : ∀ (t : Fin g.l → _) Q (σ : valuationSubringArithmeticAction), (MatrixStdSurjectiveProjectionData g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) → MatrixStdSurjectiveProjectionData g.H g.H₀ (Q.map σ) ∧ ∀ j, Q.map σ (b j) (t j) = 1 :=
    fun t Q σ a => ⟨a.1.map σ, fun j => (congrArg σ (a.2 j)).trans (map_one σ)⟩
  obtain ⟨c₁, _, h₁⟩ := submoduleEqM_2 w (fun (t : Fin g.l → _) Q => MatrixStdSurjectiveProjectionData g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) fun t Q a =>
    subgroupInProof_65 rootSubalgebra_2.logHeightLeFinrank_2 rootSubalgebra_2.2.2.1 hT.1 a.1 hb a.2
  obtain ⟨c₂, _, h₂⟩ := submoduleEqM_2 w (fun (t : Fin g.l → _) (S : Matrix (Fin D.n) (Fin g.s.N) ℂ) =>
      ∃ Q, (MatrixStdSurjectiveProjectionData g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) ∧ Q * S = 1 ∧ subalgebraInProof_5 g.H₀.L (S * Q))
    fun t S ⟨Q, a, c, d⟩ => subgroupInProof_64 rootSubalgebra_2.2.2.1 hT.1 a.1 (subgroupInProof_65 rootSubalgebra_2.logHeightLeFinrank_2 rootSubalgebra_2.2.2.1 hT.1 a.1 hb a.2) c d
  obtain ⟨c₃, _ : c₃ ≤ PureShimuraBounds.subalgebraInProof_2.submoduleInProof_12 R₀ 31, -, h₃⟩ := PureShimuraBounds.subalgebraInProof_2.degreeEqPow w D C g selImpl R₀ rootSubalgebra_2
  refine ⟨c₁ + c₂ + c₃ + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT rootSubalgebra_2
  refine And.right (a := True) ⟨trivial, fun p _ e u l => ?_⟩
  have s : mvPolynomialInProof_2 e := ⟨w, mulNonsingInvIsUnitIffIsUnitDet D C e.tosubgroupInProof_12, (h₃ p e u (by omega)).1⟩
  subst u
  obtain ⟨-, -, -, -, ⟨i, ci, -⟩, -⟩ := e.oneLtLog.idealIdentity_2
  obtain ⟨a, ha, x, E, on⟩ := e.matrixInProof_50.cover 1 D.y₀ (Nat.coprime_one_left p) ⟨i, ci⟩
  obtain ⟨g, g1, f, q, t, ht⟩ := s.d.existsNumberFieldFinrank onePosMvPolynomial_2 ((matrixIffFrame (s := e.tosubmoduleInProof_7)).1 (a.fr x _ E on).2.1) hb
  obtain ⟨Q, hQ⟩ := h₁ p e.toLoc (by omega) t _ ⟨q, ht⟩
  obtain ⟨S', e1, cd⟩ := q.freeAlgebraLePow
  obtain ⟨S, rfl⟩ := h₂ p e.toLoc (by omega) t S' ⟨_, ⟨q, ht⟩, e1, cd⟩
  obtain ⟨P, P', p1, p2⟩ := s.P
  have hF : padicIntDistinct e (Q * P') = g * E := by rw [mulIdentity_33, p2, show padicIntDistinct e Q = _ from hQ, Matrix.mul_assoc, s.d.r, Matrix.mul_one]
  have sF := u1 t _ _ (primrecGtUnpair t _ e.v.σ ⟨q, ht⟩) ⟨q, ht⟩
  obtain ⟨g', g2, e2⟩ := Decompositions.mulEqOne (mvPolynomialInProof_10 e.hH.1).1.toTwoFamGenSymData g1
  have hE : E = g' * padicIntDistinct e (Q * P') := by rw [hF, ← Matrix.mul_assoc, mul_eq_one_comm.1 e2, Matrix.one_mul]
  rw [← hF] at f q e1 cd sF
  refine ⟨Q * P', ?_⟩
  clear hF hQ ht h₁ h₂ h₃ u1 primrecGtUnpair
  generalize Q * P' = F at *
  obtain ⟨V, sigmaInProof⟩ := q.sigmaInProof
  obtain ⟨dl, ν', u', kLeFinrank, mu⟩ := s.evalGtIdentity f q sigmaInProof
  refine ⟨⟨matrixIffFrame.2 f, injectiveInProof_11 ?_, fun a m => s.d.zModMulVecMulVecMem q (M.comapIdentityMemIntegralBound (submoduleMembership m))⟩, ⟨P * S, injectiveInProof_11 ?_, fun d α hk => ?_⟩, fun L a' m x y E' o => ?_, dl,
    fun N τ ⟨h, t, hk, m, z⟩ => ?_, fun N ν valuationLePow => ?_⟩
  · rw [Matrix.map_mul, s.mvPolynomialPolynomial_3.1] at sF
    rw [← Matrix.mul_one (padicIntDistinct e F), ← s.d.r, ← Matrix.mul_assoc, ← sF, Matrix.mul_assoc, s.d.r, Matrix.mul_one]
    exact Matrix.ext fun i j => submoduleIdentity_142 _ _
  · rw [mulIdentity_33, mulIdentity_33, p1, ← Matrix.mul_assoc]
    exact e1.trans (Matrix.map_one _ (map_zero (submoduleInProof_37 e.toLoc)) (map_one (submoduleInProof_37 e.toLoc))).symm
  · have c := cd.cjImpl s.d.valGt s.d.r
    rw [mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, s.d.r, Matrix.mul_one, ← Matrix.mul_assoc] at c
    rw [mulIdentity_33, mulIdentity_33, p1]
    rw [Matrix.mul_assoc] at e1
    change Commute _ (e.P₀ * S.map (submoduleInProof_37 e.toLoc) * padicIntDistinct e F)
    generalize e.P₀ * S.map (submoduleInProof_37 e.toLoc) = T at *
    have k : ∀ d β, DenEqvCondition D D d β → T * padicIntDistinct e F * idealEqFinrank β * (T * padicIntDistinct e F) = T * padicIntDistinct e F * idealEqFinrank β := fun d β hk => ext_iff_mulVec.2 fun x => by
      have := (f.ker _).2 (valueEqZero_259 hk ((f.ker ((T * padicIntDistinct e F) *ᵥ x - x)).1 (by
        rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, e1, Matrix.one_mul, sub_self])))
      rw [mulVec_sub, mulVec_sub, sub_eq_zero] at this
      simp only [← mulVec_mulVec] at this ⊢
      rw [this]
    have k1Impl := k _ _ (mulOneMatrix one_pos)
    have k2Impl := k _ _ hk
    have k3 := k _ _ (addIff hk)
    rw [singleIdentity_4, mul_one] at k1Impl
    generalize T * padicIntDistinct e F = π at *
    have := subalgebraInProof_5.aevalIff (detNeZero D.mem) (fun y => (c.cjImpl (matrixInProof_422 hk) (mulEqOne_7 hk) y).sub_left (c y)) (by
      linear_combination (norm := noncomm_ring) idealEqFinrank α * π * mulEqOne_15 hk * π * idealEqFinrank α⁻¹ + idealEqFinrank α * k1Impl * idealEqFinrank α⁻¹ - idealEqFinrank α * k3 - k2Impl * idealEqFinrank α⁻¹ - π * mulEqOne_7 hk + k1Impl)
    change idealEqFinrank α * π = π * idealEqFinrank α
    linear_combination (norm := noncomm_ring) this * idealEqFinrank α - idealEqFinrank α * π * mulEqOne_15 hk
  · obtain ⟨g₂, prodEqMul, rfl⟩ := e.matrixInProof_50.withLpEqStar _ _ a ha a' m _ _ _ _ _ _ on o
    exact ⟨_, mul_mem prodEqMul g2, by rw [Matrix.mul_assoc, ← hE]⟩
  · obtain ⟨ν, u, dg⟩ := s.ringHomEqSupport hk t.2.1
    have valuationLePow : ∀ i, |e.H.wt i ⬝ᵥ V *ᵥ ν| ≤ N := fun i => let ⟨j, a⟩ := q.row i; sigmaInProof.inlIdentity_2 a ν ▸ s.valuationLePow dg hk j
    obtain ⟨t', t1, t2⟩ := dg.fin sigmaInProof s.d.un kLeFinrank mu valuationLePow
    exact ⟨s.existsMvPolynomialAeval dg t (M.submoduleEqIntegralBound ▸ m) z, _, t', t1, valuationLePow, t2⟩
  · obtain ⟨measureInProof_22, rfl, z, y, co, z'⟩ := q.lift sigmaInProof ν
    have m := (s.d.aevalIff_3 _).2 (neg_mem co.1)
    obtain ⟨τ, t⟩ := e.oneLtLog.mvPolynomialEqLam _ (M.submoduleEqIntegralBound ▸ m) fun x l o a => by
      obtain ⟨j, r⟩ := Function.ne_iff.1 (show e.P₀⁻¹ *ᵥ x ≠ 0 from fun r => o (by rw [← s.d.zMod_7 x, r, mulVec_zero]))
      have := congrFun (congrArg (e.P₀⁻¹ *ᵥ ·) a) j
      simp only [← fderivIdentityEvalEq, s.d.valGt.fderivIdentity s.d.r _ _, s.d.mvPolynomialInProof_3, coeffGtIdentity (neg_mem co.1), mulVec_smul, Pi.smul_apply, smul_eq_mul] at this
      exact ⟨_, by rw [← mul_right_cancel₀ r this, map_neg, co.2, ← Int.cast_neg]⟩
    obtain ⟨j, hk⟩ := t.1
    obtain ⟨ν, u, dg⟩ := s.ringHomEqSupport hk t.2.1
    obtain rfl : ν = measureInProof_22 := baseSubmoduleEq s.d.σ fun j => (s.val dg t m (by rw [s.d.mvPolynomialInProof_3, map_neg, co.2, ← Int.cast_neg])).trans (neg_neg _)
    obtain ⟨t', t1, t2⟩ := dg.fin sigmaInProof s.d.un kLeFinrank mu valuationLePow
    refine ⟨τ, t', t1, ⟨_, t, s.existsDetNatAbs dg hk fun j => ?_, M.submoduleEqIntegralBound ▸ m, fun x a => ?_⟩, t2⟩
    · by_cases! o : ∃ i, (padicIntDistinct e F * e.P₀) i j ≠ 0
      · exact o.elim fun i a => sigmaInProof.inlIdentity_2 a ν ▸ valuationLePow i
      · rw [z j (funext fun i => by simpa using o i)]; simp
    · rw [← s.d.zMod_7 x, ← fderivIdentityEvalEq, ← s.d.valGt, map_neg, LinearMap.neg_apply, z' _ (by rw [← mulVec_mulVec, s.d.zMod_7, (f.ker x).2 a]), neg_zero, mulVec_zero]
end PureShimura.PadicEtaleCharts.SplitTorusWeights
namespace PureShimura.PadicEtaleCharts.SplitTorusWeights
open Matrix PureShimura.L PureShimura.ChevalleyGroups PadicFrobenius PadicFrobenius.K PadicFrobenius.A Complex IsLocalRing Filter
open PureShimura.LT.A hiding idealEqFinrank singleIdentity_4 castEqMatrix injectiveInProof_12 
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Decompositions (subMemSubmodule logBound_4)
open matrixInProof_3 (idealEqFinrank algebraicIndependentEqZero DenEqvCondition DisjointRenamingCondition)
open PureShimuraBounds.subalgebraInProof_2 (analyticAtEqSum existsSubgroupNatAbs existsSubgroupIsUnit submoduleEqM_2 detIdentity_27 natAbsNeZero mvPolynomialNeOne subgroupInProof_65 subgroupInProof_64 subgroupInProof_67)
theorem _root_.PureShimuraBounds.subalgebraInProof_2.subalgebraSubmodule_2 (w : SubringCountableCondition) : PureShimuraBounds.subalgebraInProof_2.SubgroupTopCondition_3 (PureShimuraBounds.subalgebraInProof_2.submoduleInProof_12 · 33) logBound_19 rfl := fun D C g selImpl R₀ rootSubalgebra_2 => by
  have hT := analyticAtEqSum rootSubalgebra_2.1
  have valuationSubringInProof_3 := GMemOfEqOfMemTheory.impIsPrime w
  have mulIdentity_5 := GMemOfEqOfMemTheory.comapIdentityCastHom arrIdentity
  have starIdentity_2 := SplitTorusWeights.selImpl
  have rk := isUnitIffIsUnitDetMulVecMulVec arrIdentity
  classical
  have d := mulNonsingInvIsUnitIffIsUnitDet D C g
  choose! op m ν hc using fun o (f : g.H₀.wt o ≠ 0) => d.σ.existsTop_2 f
  choose h hh using fun o => existsMvPolynomialValuationBound d.σ (ν o)
  obtain ⟨c₁, _, h₁⟩ := submoduleEqM_2 w (fun (J : Finset _) π => subalgebraInProof_5 g.H.L π ∧ ∀ i, g.H.wt i ≠ 0 → π *ᵥ evalIdentity i = if i ∈ J then evalIdentity i else 0)
    fun J π a => subgroupInProof_67 rootSubalgebra_2.logHeightLeFinrank_2 hT.1 g.hH.1 a.1 a.2
  obtain ⟨c₂, _ : c₂ ≤ PureShimuraBounds.subalgebraInProof_2.submoduleInProof_12 R₀ 31, -, h₂⟩ := PureShimuraBounds.subalgebraInProof_2.degreeEqPow w D C g selImpl R₀ rootSubalgebra_2
  obtain ⟨c₃, _ : c₃ ≤ PureShimuraBounds.subalgebraInProof_2.submoduleInProof_12 R₀ 32, -, h₃⟩ := PureShimuraBounds.subalgebraInProof_2.idealEqLog w D C g selImpl R₀ rootSubalgebra_2
  obtain ⟨ν₁, c₄, _, h₄⟩ := mvPolynomialNeOne rootSubalgebra_2.2.2.1 hT.1 d.σ hc
  obtain ⟨diagonalInProof_6, _, -, h₅, -⟩ := existsSubgroupNatAbs d.σ rootSubalgebra_2.2.2.1 hT.1
  refine ⟨c₁ + c₂ + c₃ + c₄ + diagonalInProof_6 + 8, by beta_reduce; omega, by omega, ?_⟩
  clear hT rootSubalgebra_2
  refine And.right (a := True) ⟨trivial, fun p _ e u l F etaleLam i f isHomogeneousIdentity => ?_⟩
  obtain ⟨a1, a2⟩ := h₂ p e u (by omega)
  have nm : matrixInProof_2 e := h₃ p e u (by omega)
  subst u
  have t : mvPolynomialInProof_2 e := ⟨w, d, a1⟩
  replace d := t.d
  replace h₄ := fun a b => h₄ a b _ p e.v.hp.1 (by omega) (residueEqZero_3 w e.toLoc)
  have fr := (matrixIffFrame (s := e.tosubmoduleInProof_7)).1 etaleLam.fr.1
  have q := d.matrixIffValGt fr etaleLam.fr.2.2
  obtain ⟨V, sigmaInProof⟩ := q.sigmaInProof
  obtain ⟨k, a₀⟩ := q.row i
  have f₀ := q.countableInProof a₀ f
  obtain ⟨s, r, flipCondition, rangeLeStar⟩ := d.fixedFieldMemIcc (fun o f => (starIdentity_2 D _ _ _ _ selImpl d o f).2) ⟨d.σ, hc, hh, by simp, by simp⟩ f₀
  obtain ⟨⟨σ₁, notBallCountable⟩, W, w1Impl, w2Impl, submoduleExpSym⟩ := starIdentity_2 D _ _ _ _ selImpl d k f₀
  obtain ⟨k₁, r₁⟩ := d.existsSubalgebra σ₁ k
  have f₁ := (d.sj σ₁).valueNeZero_45 r₁ f₀
  obtain ⟨T, rNeDistBound, hT⟩ := rk D _ _ _ _ s op m ν h k₁ d r f₁ (fun z => notBallCountable (by rw [d.evalIdentityIdentity_25 r₁ f₀, map_smul, z, smul_zero])) fun a =>
    (rangeLeStar a).trans ⟨fun ⟨_, u⟩ => ⟨_, d.subalgebraInProof_79 u (d.subalgebraInProof_67 r₁ f₀) f₁⟩, fun ⟨_, u⟩ => ⟨_, d.subalgebraInProof_79 u r₁ f₀⟩⟩
  obtain ⟨π, cd, isUnitInProof_122, hVNotMem, hDetBoundMulVecLin⟩ := continuousLinearMapProj (detBound e.hH.1) (W := W.map (padicIntDistinct e F).mulVecLin) (by
    rintro x _ ⟨y, u, rfl⟩
    obtain ⟨x, rfl⟩ := fr.surjectiveMulVec x
    exact ⟨_, w1Impl x y u, fr.lm x y⟩)
  obtain ⟨π, rfl⟩ := h₁ p e.toLoc (by omega) (Finset.univ.filter fun j => π *ᵥ evalIdentity j = evalIdentity j) π ⟨cd, fun j u => by
    split_ifs with a
    · exact (Finset.mem_filter.1 a).2
    have b := hVNotMem _ (isUnitInProof_122 (evalIdentity j))
    conv_lhs at b => rw [cd.scalarColumnImage e.hH.1 u, mulVec_smul]
    exact by_contra fun z => a (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [cd.scalarColumnImage e.hH.1 u, smul_left_injective ℂ z (b.trans (one_smul _ _).symm), one_smul]⟩)⟩
  have valuationLtOne_3 : ∀ j a, submoduleInProof_37 e.toLoc ((π *ᵥ Pi.single j 1) a) = (π.map (submoduleInProof_37 e.toLoc) *ᵥ evalIdentity j) a := fun j a => by simp
  have traceEqZero : subalgebraValuationSubring e.H π i := ⟨injectiveInProof_11 ((mulIdentity_33 _ _).trans (ext_iff_mulVec.2 fun x => (mulVec_mulVec _ _ _).symm.trans (hVNotMem _ (isUnitInProof_122 x)))),
    fun y => injectiveInProof_11 (by
      rw [mulIdentity_33, mulIdentity_33, show padicIntDistinct e (ad e.H.L e.W y) = ad e.H.L ℂ (submoduleInProof_37 e.toLoc ∘ y) from Matrix.ext fun a b =>
        show submoduleInProof_37 e.toLoc _ = _ by simp [ad, Matrix.sum_apply]]
      exact (cd _).eq), funext fun a => injectiveSubmodule e.toLoc (by
        rw [valuationLtOne_3, hVNotMem _ ((Submodule.smul_mem_iff _ a₀).1 ⟨_, w2Impl, (mulVec_mulVec _ _ _).trans (q.scalarColumnImage a₀ f)⟩)]
        by_cases b : a = i <;> simp [b])⟩
  obtain ⟨isOfFinOrderInProof_8, z1Impl, z2Impl⟩ := (valuationSubringInProof_3.2 p e.toLoc (by omega)).2.2
  obtain ⟨two, mapDomainEqDegree⟩ := (residue_ne_zero_iff_isUnit (2 : e.W)).1 (by
    simpa [map_ofNat] using valueNeZero_142 e.v.hp.1 (residueEqZero_3 w e.toLoc) two_ne_zero (by omega))
  have cardIdentity_2 : ∀ (j : ℤ), residue e.W (two ^ j).1 = 2 ^ j ∧ e.toRingHomSubtype (two ^ j).1 = (two ^ j).1 := fun j =>
    ⟨by rw [← map_ofNat (residue e.W) 2, ← mapDomainEqDegree]; exact (congrArg Units.val (map_zpow (Units.map (residue e.W : e.W →* ResidueField e.W)) two j)).trans
          (Units.val_zpow_eq_zpow_val _ _),
      congrArg Units.val ((map_zpow (Units.map (e.toRingHomSubtype : e.W →* e.W)) two j).trans (congrArg (· ^ j) (Units.ext (by simp [mapDomainEqDegree, map_ofNat]))))⟩
  obtain ⟨y, mLeN, g, g1, ζ, ε, y1Impl, y2, e1, e2⟩ := t.comapEqValuation r rangeLeStar flipCondition valuationSubringInProof_3 (by omega) (fun o u => (h₅ (r.arithmeticActionIdentity_3 o (r.rtImpl o u))).trans_lt (by omega))
    (fun o => if o = k then isOfFinOrderInProof_8 else two ^ (e.H₀.wt o ⬝ᵥ ν₁)) (fun o => if o = k then -1 else 1) (fun o u => by
      split_ifs
      · exact ⟨by simpa using z1Impl, fun z => ((z2Impl 4 fun a => by have := Int.le_of_dvd four_pos a; omega).map (residue e.W)).ne_zero (by
          simp [zpow_ofNat, z])⟩
      have : mvPolynomialInProof_9 e.H₀ ν (o, op o, ∅, 1) = (4 : ℤ) • e.H₀.wt o := by rw [mvPolynomialInProof_9, (r.arithmeticActionIdentity_3 o (r.rtImpl o u)).existsCharZeroIsAlgClosed, Finset.sum_empty]; module
      exact ⟨by simpa using (cardIdentity_2 _).2, fun z => h₄ _ (this ▸ smul_ne_zero four_ne_zero (r.rtImpl o u)) (by
        rw [← z, (cardIdentity_2 _).1, ← zpow_natCast, ← _root_.zpow_mul, mul_comm]; exact congrArg _ (this ▸ smul_dotProduct _ _ _))⟩) a2
  obtain ⟨θ₁, u₁, -, b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow, -⟩ := t.polynomialMvPolynomial r rangeLeStar flipCondition hT nm (measureInProof_22 := (2 : ℤ) • ν₁ - ∑ o ∈ s, (e.H₀.wt o ⬝ᵥ ν₁) • ν o) (fun a σ u => by
    obtain ⟨o, v, b⟩ := (rangeLeStar a).2 ⟨σ, u⟩
    have : e.H₀.wt o ⬝ᵥ ((2 : ℤ) • ν₁ - ∑ o ∈ s, (e.H₀.wt o ⬝ᵥ ν₁) • ν o) = 0 := by
      rw [dotProduct_sub, dotProduct_sum, Finset.sum_eq_single_of_mem o v fun o' a b => by rw [dotProduct_smul, r.inlIdentity_2 v a b.symm, smul_zero],
        dotProduct_smul, dotProduct_smul, (r.arithmeticActionIdentity_3 o (r.rtImpl o v)).two, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
    rcases b with rfl | rfl
    exacts [this, by rw [(r.arithmeticActionIdentity_3 o (r.rtImpl o v)).existsCharZeroIsAlgClosed, neg_dotProduct, this, neg_zero]]) (b := two) (by simp [mapDomainEqDegree, map_ofNat])
  obtain ⟨s1, s2, s3Impl⟩ := totalDegreeEqAeval_2 w e.toLoc r flipCondition (by omega) h₄ (ε := ε) (ζ := ζ) b2Impl (fun v => ((residueIffSub_2 w e.toLoc).2 (b3Impl v)).trans (cardIdentity_2 _).1) b4Impl z2Impl
    (fun o u b => by simpa [b, (cardIdentity_2 _).1] using e1 o u) (by simpa using e1 k flipCondition)
  have γ := (mvPolynomialInProof_10 d.σ).1
  obtain ⟨g', g2, gg⟩ := Decompositions.invInv γ.toTwoFamGenSymData g1
  have le : U e.H₀ e.w.V.toSubring {v | ∃ a σ, subalgebraInProof_9 e.P₀ σ a k ∧ e.H₀.wt a = v} ≤ G e.H₀ ⊤ e.w.V.toSubring :=
    monotoneLe fun i a _ _ c => leSupRightMvPolynomialMem a (AddSubgroup.mem_top _) c
  have lm := d.valGt.mul (matrixIff_3.2 (γ.lieInProof_4 (le g1)).2)
  have pp : e.P₀ * g * (g' * e.P₀⁻¹) = 1 := Decompositions.mulEqOne_6 d.r gg
  have hMulEqSubEqZero := mul_eq_one_comm.1 pp
  have aevalMemSubmodule := fun σ => totalDegreeEqAeval r lm pp (fun o => Units.map (submoduleInProof_37 e.toLoc : e.W →* ℂ) (ζ o)) fun o u => by simpa using e2 σ o u
  rw [show diagonal _ = padicIntDistinct e (logBound_4 e.H₀ fun j => ∏ o ∈ s, ζ o ^ ν o j) by
    rw [logBoundIdentity_7, logBound_4]; simp only [map_prod, map_zpow, prodIdentity_43]] at aevalMemSubmodule
  have ra' : ∀ σ : valuationSubringArithmeticAction, (e.P₀ * g * padicIntDistinct e (logBound_4 e.H₀ (u₁ * fun j => ∏ o ∈ s, ζ o ^ ν o j)) * (g' * e.P₀⁻¹)).map σ =
      e.P₀ * g * padicIntDistinct e (logBound_4 e.H₀ (u₁ * fun j => ∏ o ∈ s, ζ o ^ ν o j)) * (g' * e.P₀⁻¹) := fun σ => by
    rw [← Decompositions.logBoundIdentity, mulIdentity_33, ← mul_assoc (_ * g), mul_assoc _ g, ← (pointSubmoduleLePow g g1).eq, ← mul_assoc e.P₀, ← b1Impl, mul_assoc (idealEqFinrank θ₁), mul_assoc (idealEqFinrank θ₁),
      mul_assoc (idealEqFinrank θ₁), Matrix.map_mul, aevalMemSubmodule, show (idealEqFinrank θ₁).map σ = idealEqFinrank θ₁ from Matrix.ext fun i j => map_ratCast σ (θ₁ i j)]
  generalize (u₁ * fun j => ∏ o ∈ s, ζ o ^ ν o j) = u at *
  have c := t.existsNeZeroInjective (A := e.w.V.toSubring) (submoduleMembership_59 e.toLoc)
  have i2Impl : IsUnit (2 : e.w.V.toSubring) := map_ofNat e.ι 2 ▸ (mapDomainEqDegree ▸ two.isUnit).map e.ι
  have en : ∀ u i j, (e.P₀ * g * padicIntDistinct e (logBound_4 e.H₀ u) * (g' * e.P₀⁻¹)) i j ∈ e.w.V.toSubring := fun u =>
    normLeCard (normLeCard (normLeCard c.1 (aMembership_3 i2Impl (le g1))) fun _ _ => submoduleMembership_59 e.toLoc _) (normLeCard (aMembership_3 i2Impl (le g2)) c.2)
  obtain ⟨θ', t1, t2, t3Impl⟩ := mulIdentity_5 D p e.w _ _ y mLeN e.v.hp.1 (matrixIff_3.1 ((lm.mul (matrixIff_3.2 (logBoundIdentity_7 e.H₀ u ▸ Decompositions.logBound_51 _))).mul (lm.fderivIdentity pp))) (by
    rw [mul_assoc, mul_assoc, mul_assoc (_ * g), ← mul_assoc (g' * _), hMulEqSubEqZero, one_mul, ← mul_assoc (padicIntDistinct e _), ← mulIdentity_33, Decompositions.logBoundEqOne,
      show padicIntDistinct e (1 : FlipCondition D.n e.W) = 1 from map_one (submoduleInProof_37 e.toLoc).mapMatrix, one_mul, pp]) ra' (by
    rw [y1Impl, mulVec_mulVec _ e.P₀, ← mulVec_mulVec _ _ (g' * _), mulVec_mulVec _ (g' * _), hMulEqSubEqZero, one_mulVec, ← mulVec_mulVec, logBoundIdentity_7,
      logBoundEqX (d.caImpl (M.comapIdentityMemIntegralBound e.factorialBound.1.2.2))]) fun i j => ⟨en u i j, en u⁻¹ i j⟩
  obtain ⟨g₀, continuousLinearMapInProof, subgroupInProof_2⟩ := q.mulIdentity_50 (monotoneLe (fun i a b _ _ => submonoidSubsetClosureMem_2 a b (Subring.mem_top _)) g2)
  have decayLog : g₀ * padicIntDistinct e F = padicIntDistinct e F * (e.P₀ * (g' * e.P₀⁻¹)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, subgroupInProof_2, Matrix.mul_assoc, Matrix.mul_assoc, d.r, Matrix.mul_one]
  have fderivEqAdd : ∀ u, padicIntDistinct e F * e.P₀ * padicIntDistinct e (logBound_4 e.H₀ u) = padicIntDistinct e (logBound_4 e.H fun k => subMemSubmodule u (V k)) * (padicIntDistinct e F * e.P₀) := fun u => by
    rw [logBoundIdentity_7, logBoundIdentity_7, sigmaInProof.logBound_4]
    exact congrArg (logBound_4 e.H · * _) (funext fun k => Units.ext (unitsIdentity_2 _ _ _).symm)
  obtain ⟨i', m', ν', ci⟩ := e.hH.1.existsTop_2 f
  clear h₁ h₂ h₃ h₄ a1 a2 e1 e2 aevalMemSubmodule ra' en c b1Impl b2Impl b3Impl b4Impl pointSubmoduleLePow cardIdentity_2 hc hh
  refine ⟨T, θ', fun j => (subMemSubmodule u (e.H.wt j ᵥ* V)).1, π, y, ⟨mLeN, toRMemSubmodule.2 fun φ => ?_⟩, g₀, continuousLinearMapInProof, rNeDistBound, traceEqZero, ⟨t2, t3Impl, matrixIffFrame.2 (fr.cjImpl ((mvPolynomialInProof_10 e.hH.1).1.lieInProof_4 continuousLinearMapInProof)
    (matrixIff_3.1 (lm.mul (d.valGt.fderivIdentity d.r))) (by rw [mul_assoc, ← mul_assoc _ e.P₀, d.natDegreeEqQ, one_mul, pp]) (by simp only [y1Impl, ← mulVec_mulVec]) decayLog), ?_,
      fun a b ne => ?_, fun a z => by simp [z, Decompositions.oneIdentity_16], fun a => ?_⟩, ⟨i, traceEqZero, by simpa only [← sigmaInProof i k a₀] using s3Impl⟩, fun ν₂ b kroneckerMapEqTrace constantCoeffEqAdd => ?_⟩
  · convert toCMemIntegralBound.1 (hT ▸ y2) (φ.comp (reLm.restrictScalars ℚ)) using 1
    exact funext fun j => by simp [comapIdentity]
  · rw [decayLog, t1, Matrix.mul_assoc, mul_assoc, mul_assoc (_ * g), ← mul_assoc (g' * _), hMulEqSubEqZero, one_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, fderivEqAdd]
    simp only [logBound_4, prodZpowProdCommGt, Matrix.mul_assoc]
  · obtain ⟨a', x1⟩ := q.row a
    obtain ⟨b', x2Impl⟩ := q.row b
    simpa only [← sigmaInProof _ _ x1, ← sigmaInProof _ _ x2Impl] using s2 a' b' fun z => ne (q.xIdentityCountableEq x1 x2Impl z)
  · obtain ⟨b, x1⟩ := e.hH.1.rangeMembership_9 ci ⟨a, rfl⟩
    refine ⟨b, ?_, Fin.ext (Int.natCast_inj.1 ?_)⟩
    · beta_reduce
      rw [s1, x1, subIdentity_40, sub_vecMul, smul_vecMul, ← sigmaInProof i k a₀, ← dotProduct_mulVec, q.evalEqFderiv sigmaInProof a₀ ci (r.arithmeticActionIdentity_3 k f₀)]
    · rw [← e.hH.2.2, ← e.hH.2.2, x1, singleIdentity_24, isHomogeneousIdentity, mul_zero, sub_zero]
  obtain ⟨measureInProof_22, rfl, x1, -⟩ := q.lift sigmaInProof ν₂
  obtain ⟨θ, v, v1, v2, v3, gLePow, -, isDedekindDomainHeightOneSpectrum, v6, hCardEqCardFin⟩ := t.polynomialMvPolynomial r rangeLeStar flipCondition hT nm (measureInProof_22 := measureInProof_22) (fun a σ u => by
    have x0 := (sigmaInProof.inlIdentity_2 a₀ measureInProof_22).trans kroneckerMapEqTrace.1
    rcases submoduleExpSym σ with ⟨o, z, x2Impl, powBoundInProof_2⟩ | x2Impl
    · obtain rfl := d.iEqK_2 u (d.subalgebraInProof_32 powBoundInProof_2) f₀
      exact x2Impl.elim (fun x2Impl => x2Impl ▸ x0) fun x2Impl => by rw [Decompositions.eqNegOfAddEqZeroRightNegDotProductEq x2Impl, x0, neg_zero]
    by_cases! o : ∃ j, (padicIntDistinct e F * e.P₀) j a ≠ 0
    · obtain ⟨j, o⟩ := o
      refine (sigmaInProof.inlIdentity_2 o measureInProof_22).trans (kroneckerMapEqTrace.2 j (funext fun b => injectiveSubmodule e.toLoc ((valuationLtOne_3 j b).trans ((congrFun (hDetBoundMulVecLin _ ?_) b).trans (map_zero _).symm))))
      rintro _ ⟨z, powBoundInProof_2, rfl⟩
      have := fr.lm (S σ (e.P₀ *ᵥ evalIdentity k)) z
      rw [x2Impl z powBoundInProof_2, mulVec_zero, d.evalIdentityIdentity_25 u f₀, mulVec_smul, mulVec_mulVec, q.scalarColumnImage o (q.valueNeZero_45 o ((d.sj σ).valueNeZero_45 u f₀)), smul_smul, map_smul,
        LinearMap.smul_apply] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (mul_ne_zero u o)
    · exact x1 a (funext fun j => by simpa using o j)) constantCoeffEqAdd
  refine ⟨θ, _, tendstoGtAtTop_2 (u := fun k => subMemSubmodule v (V k)) fun k => outMembership v3 _, v1, ?_, fun a a' => ?_, injectiveInProof_12 ?_, v6, hCardEqCardFin⟩
  · rw [← Matrix.mul_one (_ * idealEqFinrank θ), ← d.r, ← Matrix.mul_assoc, Matrix.mul_assoc _ (idealEqFinrank θ), v2, ← Matrix.mul_assoc, fderivEqAdd, mulIdentity_33, Matrix.mul_assoc,
      Matrix.mul_assoc, d.r, Matrix.mul_one]
  · rw [logBound_4, SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, diagonal_sub, diagonal_apply, pow_one, Ideal.mem_span_singleton]
    split_ifs
    exacts [by rw [prodZpowProdCommGt, dotProduct_mulVec]; exact gLePow _, dvd_zero _]
  · have x2Impl : idealEqFinrank θ = e.P₀ * padicIntDistinct e (logBound_4 e.H₀ v) * e.P₀⁻¹ := by rw [← v2, mul_assoc, d.r, mul_one]
    have powBoundInProof_2 : Commute (padicIntDistinct e (logBound_4 e.H₀ v)) (padicIntDistinct e (logBound_4 e.H₀ u)) := by
      change _ * _ = _ * _
      rw [← mulIdentity_33, ← mulIdentity_33, Decompositions.logBoundIdentity, Decompositions.logBoundIdentity, mul_comm]
    have powBoundInProof_8 := (((isDedekindDomainHeightOneSpectrum g g1).mul_right powBoundInProof_2).mul_right (isDedekindDomainHeightOneSpectrum g' g2)).eq
    rw [castEqMatrix, castEqMatrix, t1, x2Impl]
    linear_combination (norm := noncomm_ring) e.P₀ * powBoundInProof_8 * e.P₀⁻¹            + e.P₀ * padicIntDistinct e (logBound_4 e.H₀ v) * d.natDegreeEqQ * g * padicIntDistinct e (logBound_4 e.H₀ u) * g' * e.P₀⁻¹ -
      e.P₀ * g * padicIntDistinct e (logBound_4 e.H₀ u) * g' * d.natDegreeEqQ * padicIntDistinct e (logBound_4 e.H₀ v) * e.P₀⁻¹
end PureShimura.PadicEtaleCharts.SplitTorusWeights

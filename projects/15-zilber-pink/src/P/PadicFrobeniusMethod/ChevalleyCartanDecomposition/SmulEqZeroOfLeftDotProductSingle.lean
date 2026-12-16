import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.LocCondition
import P.IntegralShimuraModels.MaximalSpecialFiniteness.ToBilinApplyToBilin

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.SplitTorusWeights
open Matrix PureShimura.L PureShimura.LT.A matrixInProof_3.TopAdjoinIUnionTheory Complex Submodule
open Top (submoduleInProof_22)
variable {D : Dt} {E : Top.dualNumber} {p : submoduleInProof_22 D E} (a : p.ForAllDataInProof) (j : Fin p.m)
include a

theorem singleIdentity_110 (σ l) : ∃ ρ, (p.P j).μ ρ = (p.P j).μ σ - p.A j *ᵥ Pi.single l ((p.P j).μ σ l) :=
  a j σ _ ⟨_, .s 0 l .z, by simp⟩
theorem valueNeZero_34 (l) : ∃ σ, (p.P j).μ σ l ≠ 0 := by
  obtain ⟨-, subIsSymm, -, σ, h⟩ := p.mulEqPow_2 j
  refine Set.eq_univ_iff_forall.1 ((p.P j).aevalIff_3.1.con {l | ∃ σ, (p.P j).μ σ l ≠ 0} ((Function.ne_iff.1 h).imp fun _ u => ⟨σ, u⟩) ?_) l
  rintro i ⟨σ, u⟩ k d
  obtain ⟨ρ, e⟩ := singleIdentity_110 a j σ i
  by_contra! z
  simp only [Set.mem_setOf_eq, not_exists, not_not] at z
  simpa [z, u, d, show p.A j k i = p.A j i k from congrFun₂ subIsSymm i k] using congrFun e k
theorem valueNeZero_541 {v} (h : v ≠ 0) : ∃ σ, v ⬝ᵥ (p.P j).μ σ ≠ 0 := by
  by_contra! z
  obtain ⟨l, u⟩ := valueNeZero_143 (p.P j) h
  obtain ⟨σ, w⟩ := valueNeZero_34 a j l
  obtain ⟨ρ, e⟩ := singleIdentity_110 a j σ l
  have := z ρ
  rw [e, dotProduct_sub, z, dotProduct_mulVec, dotProduct_single, zero_sub, neg_eq_zero, mul_eq_zero] at this
  exact this.elim (Int.cast_ne_zero.1 u) w
theorem xMembership_12 {x} (h : ∀ σ, B D.L (S σ (comapIdentity D.y₀)) x = 0) : x ∈ T p := (coeffIff p).2 fun j τ i => by
  obtain ⟨q, R⟩ := cardEqNatDegree D.mem (eqOrNeExactsMem p j)
  have t := triImpl (p.P j)
  obtain ⟨c, e⟩ := R.line _ _ (B D.L (S τ.symm x) ((p.P j).e i)) (by simp) (singleInProof_14 _ i) (t.e0 i) ⟨eqOrNeExactsMem p j _ _ (submoduleMembership_5 i), fun l => by
    obtain ⟨σ, w⟩ := valueNeZero_34 a j l
    obtain ⟨ρ, e⟩ := singleIdentity_110 a j σ l
    replace e : ∀ i, ((p.P j).μ ρ i : ℂ) = (p.P j).μ σ i - p.A j i l * (p.P j).μ σ l := fun i => by
      rw [e, Pi.sub_apply, mulVec, dotProduct_single, Int.cast_sub, Int.cast_mul]
    have y : ∀ (σ : valuationSubringArithmeticAction) v (m : ℤ), B D.L (comapIdentity D.y₀) (S σ v) = (I * m) • S σ v → B D.L (S σ.symm (-I • comapIdentity D.y₀)) v = (m : ℂ) • v :=
      fun σ v m u => by
        rw [← xIdentity_12 σ v, ← mulVecDotProductEq_2, map_smul, LinearMap.smul_apply, u, smul_smul, mapMulMulVecEq, neg_mul, ← mul_assoc, I_mul_I]; simp
    have ye := fun σ i => y σ _ _ (torsionPoints (p.P j) σ i)
    have depGtSubring := fun σ i => y σ _ (-(p.P j).μ σ i) ((hdfImpl (p.P j) p.cm σ i).trans (by simp))
    have k : ∀ v ∈ W (p.P j), B D.L (S σ.symm (-I • comapIdentity D.y₀) - S ρ.symm (-I • comapIdentity D.y₀) - ((p.P j).μ σ l : ℂ) • differentiableAtGtIntegral (p.P j) l) v = 0 :=
      iffSubmoduleMemIInf_3.1 (valueNonneg_61 submoduleMembership_18 fun i => by
        simp only [mem_bot, map_sub, map_smul (B D.L), LinearMap.sub_apply, LinearMap.smul_apply, ye, depGtSubring, t.he, t.relIndexIdentity, smul_smul, ← sub_smul,
          Int.cast_neg, e]
        exact ⟨smul_eq_zero_of_left (by ring) _, smul_eq_zero_of_left (by ring) _⟩)
    have z : ∀ σ : valuationSubringArithmeticAction, B D.L (S σ (-I • comapIdentity D.y₀)) (S τ.symm x) = 0 := fun σ => by
      rw [evenRankSingleEq, symmApplyApplyApplySymmApplyEq, mapMulMulVecEq, map_smul, LinearMap.smul_apply, h, smul_zero, map_zero]
    have k1Impl := k _ (eqOrNeExactsMem p j (S τ.symm x) _ (submoduleMembership_5 i))
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, evalInProof (S _ (-I • comapIdentity D.y₀)), z, ye, map_zero, LinearMap.zero_apply,
      zero_add, ← sub_smul, sub_eq_zero, e] at k1Impl
    rw [sub_sub_cancel, mul_comm, mul_smul] at k1Impl
    rw [single_one_vecMul]
    exact smul_right_injective _ (Int.cast_ne_zero.2 w : ((p.P j).μ σ l : ℂ) ≠ 0) k1Impl.symm⟩
  exact ⟨τ c, by rw [← mapMulMulVecEq, e, mulVecDotProductEq_2, xIdentity_8]⟩
omit a
variable {𝔱 : CoeffConstantZeroCondition D.n} {l : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData D.n l} {P : FlipCondition D.n ℂ} (m : AlgebraicNumbersMatrixIntermediate D 𝔱 H P) {o : Fin D.n}
include m
theorem AlgebraicNumbersMatrixIntermediate.i1Impl (z) : P *ᵥ P⁻¹ *ᵥ z = z := by rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det P).1 m.un), one_mulVec]
theorem AlgebraicNumbersMatrixIntermediate.ijImpl {x y} (h : P *ᵥ x = P *ᵥ y) : x = y := mulVec_injective_iff_isUnit.2 m.un h
theorem AlgebraicNumbersMatrixIntermediate.isPullbackSpec (x y) : P *ᵥ B H.L x y = B D.L (P *ᵥ x) (P *ᵥ y) := by rw [fderivIdentityEvalEq, fderivIdentityEvalEq, mulVec_mulVec, m.hm, ← mulVec_mulVec]
theorem AlgebraicNumbersMatrixIntermediate.algebraMapNeZero (i) : P *ᵥ evalIdentity i ≠ 0 := fun u => evalIdentityNeZero_3 (m.ijImpl (u.trans (mulVec_zero P).symm))
theorem AlgebraicNumbersMatrixIntermediate.evalIdentityDistinct (starIdentitySubEqAddNeg : H.wt o ≠ 0) (σ) : ∃ i, ∃ c : ℂ, c ≠ 0 ∧ S σ (P *ᵥ evalIdentity o) = c • P *ᵥ evalIdentity i := by
  have u : P *ᵥ (P⁻¹ * P.map σ) *ᵥ evalIdentity o = S σ (P *ᵥ evalIdentity o) := by
    rw [← mulVec_mulVec, m.i1Impl, mulVecDotProductEq_5, show S σ (evalIdentity o) = evalIdentity o from funext fun i => show σ (evalIdentity o i) = _ by simp [Pi.single_apply, apply_ite σ]]
  obtain ⟨i, v⟩ : ∃ i, (P⁻¹ * P.map σ) i o ≠ 0 := by
    by_contra! z
    rw [mulVec_single_one, show col _ o = 0 from funext z, mulVec_zero] at u
    exact valueNeZero_22 (m.algebraMapNeZero o) u.symm
  exact ⟨i, _, v, by rw [← u, (m.sj σ).scalarColumnImage v ((m.sj σ).valueNeZero_45 v starIdentitySubEqAddNeg), mulVec_smul]⟩
include a
theorem xMembershipComapIdentityMem {h} (u : h ∈ MatrixConditionCondition H) : P *ᵥ h ∈ T p := xMembership_12 a fun σ => by
  have : S σ (comapIdentity D.y₀) ∈ integralBound 𝔱 := integralBoundLeLinearMap (V := (integralBound 𝔱).comap (S σ)).2 (fun v w => show S σ (LT.A.idealEqFinrank v) ∈ integralBound 𝔱 by
    rw [show S σ (LT.A.idealEqFinrank v) = LT.A.idealEqFinrank v from funext fun i => map_ratCast σ _]; exact integralBoundIff.2 w) (comapIdentityIffSubmodule.2 m.factorialBound.1.2.2)
  rw [← m.i1Impl (S σ _)] at this ⊢
  rw [← m.isPullbackSpec, valueEqZero_151 m.σ ((m.aevalIff_3 _).1 this) u, mulVec_zero]
theorem mulVecZeroMatrixMem {t} (u : t ∈ T p) : P⁻¹ *ᵥ t ∈ MatrixConditionCondition H :=
  xMembership_18 m.σ fun h v => m.ijImpl (by rw [m.isPullbackSpec, m.i1Impl, valueEqZero_345 (xMembershipComapIdentityMem a m v) u, mulVec_zero])
theorem matrixEqSum_37 (τ : valuationSubringArithmeticAction) {h} (u : h ∈ MatrixConditionCondition H) : ∃ c : _ → ℂ, ∀ w x, matrixInProof_3.TopAdjoinIUnionTheory.arithmeticRoth (p.P j) w x →
    B D.L (P *ᵥ h) (S τ x) = τ (∑ k, w k * c k) • S τ x :=
  (sumIdentity_313 (coeffIffXIdentity p τ.symm _ (xMembershipComapIdentityMem a m u)) j).imp fun c e w x v => by rw [evenRankSingleEq, e w x v, mapMulMulVecEq]
theorem expGt_5 (starIdentitySubEqAddNeg : H.wt o ≠ 0) : ∃ j τ w x, w ≠ 0 ∧ matrixInProof_3.TopAdjoinIUnionTheory.arithmeticRoth (p.P j) w x ∧ P *ᵥ evalIdentity o = S τ x := by
  by_contra! z
  obtain ⟨V, hV⟩ : ∃ V : Submodule ℂ (MatrixMvPolynomialCondition D.n ℂ), ∀ y, y ∈ V ↔ (P⁻¹ *ᵥ y) o = 0 :=
    ⟨LinearMap.ker ((LinearMap.proj o).comp P⁻¹.mulVecLin), fun _ => Iff.rfl⟩
  have := (hV _).1 (all p (fun j τ y u => span_le (p := comap (S τ) V).2 (by
    rintro y (⟨i, rfl⟩ | ⟨-, w, finsuppStrictBound, -, v⟩)
    · exact (hV _).2 (mulVecZeroMatrixMem a m (coeffIffXIdentity p τ _ (coeffIffSubmoduleMembershipMem p j i)) o starIdentitySubEqAddNeg)
    refine (hV (S τ y)).2 (by_contra fun d => ?_)
    obtain ⟨c, e⟩ := mem_span_singleton.1 (evalIdentityMemW m.σ (W := ℂ ∙ P⁻¹ *ᵥ S τ y) (fun h u _ s => by
      obtain ⟨c, rfl⟩ := mem_span_singleton.1 s
      obtain ⟨b, e⟩ := matrixEqSum_37 a j m τ u
      exact mem_span_singleton.2 ⟨c * τ (∑ k, w k * b k), m.ijImpl (by
        rw [m.isPullbackSpec, mulVec_smul, mulVec_smul, m.i1Impl, map_smul, e w _ v, smul_smul])⟩) (mem_span_singleton_self _) d starIdentitySubEqAddNeg)
    exact z j τ w (τ.symm c • y) finsuppStrictBound ⟨smul_mem _ _ v.1, fun i => by rw [map_smul, v.2, smul_comm]⟩ (by
      rw [← e, mulVec_smul, m.i1Impl, mapMulMulVecEq, τ.apply_symm_apply])) ((cardEqNatDegree D.mem (eqOrNeExactsMem p j)).choose_spec.span u)) (P *ᵥ evalIdentity o))
  rw [m.ijImpl (m.i1Impl _)] at this
  simp at this
theorem valuationInProof_9 {τ w x y i} {c : ℂ} (wxImpl : matrixInProof_3.TopAdjoinIUnionTheory.arithmeticRoth (p.P j) w x) (wyImpl : matrixInProof_3.TopAdjoinIUnionTheory.arithmeticRoth (p.P j) (-w) y) (e : P *ᵥ evalIdentity o = S τ x) (v : c ≠ 0)
    (u : S τ y = c • P *ᵥ evalIdentity i) : H.wt o + H.wt i = 0 := funext fun r => Int.cast_injective (α := ℂ) (by
  obtain ⟨h, h1, h2⟩ := existsMvPolynomialValuationBound m.σ (Pi.single r 1)
  obtain ⟨c, b⟩ := matrixEqSum_37 a j m τ h1
  have b1Impl := b _ _ wxImpl
  have b2Impl := b _ _ wyImpl
  rw [← e, ← m.isPullbackSpec, evalIdentityEqCoeffGt h1, mulVec_smul, h2] at b1Impl
  rw [u, map_smul, ← m.isPullbackSpec, evalIdentityEqCoeffGt h1, mulVec_smul, h2, smul_comm] at b2Impl
  replace b1Impl := smul_left_injective ℂ (m.algebraMapNeZero o) b1Impl
  replace b2Impl := smul_left_injective ℂ (smul_ne_zero v (m.algebraMapNeZero i)) b2Impl
  simp only [dotProduct_single, mul_one, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, map_neg] at b1Impl b2Impl
  rw [Pi.add_apply, Int.cast_add, b1Impl, b2Impl, add_neg_cancel, Pi.zero_apply, Int.cast_zero])
omit a m

theorem selImpl : ValuationSubringTranscendental := fun D 𝔱 l H P ⟨E, p, a⟩ m o starIdentitySubEqAddNeg => by
  obtain ⟨j, τ, w, x, finsuppStrictBound, wxImpl, e⟩ := expGt_5 a m starIdentitySubEqAddNeg
  have x0 : x ≠ 0 := fun u => m.algebraMapNeZero o (by rw [e, u, map_zero])
  obtain ⟨ρ, d⟩ := valueNeZero_541 a j finsuppStrictBound
  refine ⟨⟨τ.symm.trans ρ, ?_⟩, (W (p.P j)).comap (S τ.symm), fun y z u => ?_, ?_, fun σ => ?_⟩
  · rw [e, ← symmApplyApplyApplySymmApplyEq, xIdentity_12, wxImpl.torsionPoints p.cm]
    exact smul_ne_zero (mul_ne_zero I_ne_zero (Int.cast_ne_zero.2 d)) (valueNeZero_22 x0)
  · rw [mem_comap, mulVecDotProductEq_2]
    exact eqOrNeExactsMem p j _ _ u
  · rw [mem_comap, e, xIdentity_12]
    exact wxImpl.1
  obtain ⟨χ, s⟩ : ∃ χ, S σ (P *ᵥ evalIdentity o) = S τ (S χ x) := ⟨(τ.trans σ).trans τ.symm, by rw [e, ← symmApplyApplyApplySymmApplyEq τ.symm, xIdentity_8, symmApplyApplyApplySymmApplyEq]⟩
  by_cases q : valuationSubringInProof E χ (.refl ℂ)
  swap
  · refine .inr fun z u => ?_
    have := (triImpl (p.P j)).mvPolynomialNeAeval (p.mulEqPow_2 j).1 q wxImpl.1 (mem_comap.1 u)
    rw [s, ← xIdentity_8 τ z, ← mulVecDotProductEq_2]
    exact (congrArg (S τ) this).trans (map_zero _)
  refine .inl ((triToSubmoduleMap (P := p.P j) p.cm q).elim (fun k => ?_) fun k => ?_)
  · obtain ⟨c, u⟩ := (cardEqNatDegree D.mem (eqOrNeExactsMem p j)).choose_spec.line w x _ finsuppStrictBound wxImpl x0 (k w x wxImpl)
    exact ⟨o, τ c, .inl rfl, by rw [s, ← u, mapMulMulVecEq, e]⟩
  obtain ⟨i, c, v, u⟩ := m.evalIdentityDistinct starIdentitySubEqAddNeg σ
  exact ⟨i, c, .inr (valuationInProof_9 a j m wxImpl (k w x wxImpl) e v (s.symm.trans u)), u⟩

end PureShimura.PadicEtaleCharts.SplitTorusWeights

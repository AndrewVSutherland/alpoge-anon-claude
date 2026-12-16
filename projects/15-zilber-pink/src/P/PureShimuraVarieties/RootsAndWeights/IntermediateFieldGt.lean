import P.PureShimuraVarieties.RootsAndWeights.AevalEqRange
import P.PureShimuraVarieties.AdelicGaloisAction.MulDistinct

set_option autoImplicit false
noncomputable section
namespace PureShimura.LT.A
open Matrix PureShimura.L PureShimura.Lie Complex
open PureShimura.MinusculeWeights (subringInProof_27 PrimrecConstCondition DiagonalMvPolynomialCondition ringHomEqSupport inlGtInr fderivEqAdd mvPolynomialInProof_2 subgroupEquiv_3 subringInProof_5 SingleSubmoduleCondition subringInProof artinLSeriesFilter AdImpl GeneralTypeIsAlgebraicCondition)
open PureShimura.W (aevalIff_2 matrixInProof_6 TrdegOverCondition_2)
open PureShimura.InvariantKernel (matrixInProof_8)

section
variable {n r : ℕ} {L : LieLattice n} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ}
theorem valuationBound_5 (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) {V : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)} (h : ∀ σ, ∀ v ∈ V, S σ v ∈ V) : ∃ U : CoeffConstantZeroCondition n, integralBound U = V := by
  classical
  have lt : ∀ {u v : MatrixMvPolynomialCondition n ℂ} {k}, (∀ i, v i = 0 → u i = 0) → v k ≠ 0 → u k = 0 →
      (Finset.univ.filter fun i => u i ≠ 0).card < (Finset.univ.filter fun i => v i ≠ 0).card := fun {u v k} a b c =>
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i d => by simpa using mt (a i) (by simpa using d)).2
      ⟨k, by simpa using b, by simpa using c⟩)
  have ex : ∀ v ∈ V, ∀ k, v k ≠ 0 → ∃ w j, idealEqFinrank w ∈ V ∧ idealEqFinrank w j = 1 ∧ ∀ i, v i = 0 → idealEqFinrank w i = 0 := fun v => by
    induction hn : (Finset.univ.filter fun i => v i ≠ 0).card using Nat.strong_induction_on generalizing v with | _ s ih =>
    subst hn
    intro m k d
    have z : ∀ i, v i = 0 → ((v k)⁻¹ • v) i = 0 := fun i a => by simp [a]
    have o : ((v k)⁻¹ • v) k = 1 := inv_mul_cancel₀ d
    have m' := V.smul_mem (v k)⁻¹ m
    generalize (v k)⁻¹ • v = u at *
    by_cases! c : ∀ ρ i, (S ρ u - u) i = 0
    · choose q hq using fun i => aIdentity_6 a2 (c := u i) fun ρ => sub_eq_zero.1 (c ρ i)
      obtain rfl : idealEqFinrank q = u := funext hq
      exact ⟨q, k, m', o, z⟩
    · obtain ⟨ρ, j, c⟩ := c
      have z' : ∀ i, v i = 0 → (S ρ u - u) i = 0 := fun i a => show ρ (u i) - u i = 0 by simp [z i a]
      obtain ⟨w, j, a, b, e⟩ := ih _ (lt z' d (show ρ (u k) - u k = 0 by simp [o])) _ rfl (sub_mem (h ρ u m') m') j c
      exact ⟨w, j, a, b, fun i f => e i (z' i f)⟩
  refine ⟨(V.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _), le_antisymm (Submodule.span_le.2 (by
    rintro _ ⟨x, a, rfl⟩; exact a)) fun v => ?_⟩
  induction hn : (Finset.univ.filter fun i => v i ≠ 0).card using Nat.strong_induction_on generalizing v with | _ s ih =>
  subst hn
  intro m
  by_cases! c : ∀ k, v k = 0
  · rw [show v = 0 from funext c]; exact zero_mem _
  obtain ⟨k, c⟩ := c
  obtain ⟨w, j, a, b, e⟩ := ex v m k c
  rw [← sub_add_cancel v (v j • idealEqFinrank w)]
  exact add_mem (ih _ (lt (k := j) (fun i f => by simp [f, e i f]) (fun f => one_ne_zero (b.symm.trans (e j f))) (by simp [b])) _ rfl
    (sub_mem m (V.smul_mem _ a))) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, a, rfl⟩))
theorem ConstVarSaturationData.ofFnTorUnits {e f : Fin r → MatrixMvPolynomialCondition n ℂ} {c : Fin r → ℂ} (t : ConstVarSaturationData L E A e f c) (cm : FiniteDimensionalStarCondition E) (aevalIff_3 : TwoNegPosLieSubalgebraData A ∧ 0 < r) (F : BaseBaseInjAckData L E e f)
    {J : MatrixMvPolynomialCondition n ℝ} {μ : valuationSubringArithmeticAction → Fin r → ℤ} (h : ∀ σ i, B L (comapIdentity J) (S σ (e i)) = (I * μ σ i) • S σ (e i)) {U : CoeffConstantZeroCondition n}
    (s : Lie.Sub L (integralBound U)) (m : ∀ σ i, S σ (e i) ∈ integralBound U) (g : ∀ W, (∀ σ, ∀ x ∈ submoduleInProof_24 L e f, S σ x ∈ W) → integralBound U ≤ W) :
    ∃ P : IntermediateFieldMatrixSubmoduleData L J E A U, P.FullImpl ∧ P.μ = μ := by
  refine ⟨⟨e, f, c, μ, aevalIff_3, fun i => ⟨t.e0 i, fun k => ⟨t.toSubmoduleInProof_2 i k, t.memSupportIffCoeffSum i k⟩, t.starIdentity_2 i⟩, fun i j =>
    ⟨(t.he i j).trans (Int.cast_smul_eq_zsmul ℂ _ _), t.efImpl i j⟩, h, fun σ i j => ?_, ⟨⟨s, m⟩,
    fun W w => g W fun σ x a => wMembership_8 w.1 (fun i => ⟨w.2 σ i, by
      rw [t.SubringMonoCondition]; exact W.smul_mem _ (w.2 _ i)⟩) a⟩, fun W w1Impl w2Impl σ i j => (F σ).elim
    (fun p => powBoundInProof_71 w1Impl w2Impl (submoduleMembership_11 (t.submoduleMembership_20 cm p (submoduleMembership_5 i)) (submoduleMembership_5 j))) fun p => Set.mem_of_eq_of_mem (p i j).1 W.zero_mem⟩, F, rfl⟩
  show B L (S σ (B L (e i) (f i))) (B L (e j) (f j)) = 0
  by_cases p : valuationSubringInProof E σ (.refl ℂ)
  · rcases valuationSubringInProof.starIdentity cm p.symm with k | k
    · rw [((t.toSubmoduleInProof_2 i).colIdentity (t.memSupportIffCoeffSum i)).congr k]; exact t.prodMemF i j
    · rw [((t.toSubmoduleInProof_2 i).colIdentity (t.memSupportIffCoeffSum i)).conj k, show S cjImpl (S (.refl ℂ) (B L (e i) (f i))) = _ from t.mvPolynomialPolynomial_2 i, map_neg, LinearMap.neg_apply,
        t.prodMemF, neg_zero]
  · exact t.mvPolynomialNeAeval F p (submoduleMembership_11 (submoduleMembership_5 i) (submoduleMembership_9 i)) (submoduleMembership_11 (submoduleMembership_5 j) (submoduleMembership_9 j))
end

variable {D : Dt} {J : MatrixMvPolynomialCondition D.n ℝ} {E : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : valuationSubringArithmeticAction → ι → ℤ}
  {𝔪 submoduleInProof_681 : Submodule ℂ (PrimrecConstCondition ι)} {ρ : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] PrimrecConstCondition ι} {U : Finset ι} {t : FlipCondition D.n ℚ} (R : subringInProof_27 D J E h ν 𝔪 ρ) (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2)
  (l : subringInProof E h ν 𝔪 submoduleInProof_681 U)
include R a2 l
theorem xMemIntegralBound_5 : ∃ (V : CoeffConstantZeroCondition D.n) (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : IntermediateFieldMatrixSubmoduleData D.L J E A V), P.FullImpl ∧ Aᵀ = A ∧ 2 ≤ r ∧
    (∃ σ, P.μ σ ≠ 0) ∧ (∀ v, v ∈ integralBound V ↔ ∀ σ, ρ (S σ v) ∈ submoduleInProof_681) ∧ ∀ x ∈ KInProof E ρ, ρ x ∈ submoduleInProof_681 → x ∈ integralBound V := by
  have cm := R.mem.2.1
  obtain ⟨r, A, e, c, μ, g1, g2, continuousLinearMapInProof, subgroupInProof_2, decayLog, liftExistsNatGe, ⟨impLieMem, subDep_3⟩, finrankPosTransLe⟩ := l.gen
  choose x x1 x2Impl using fun i => xIdentity_68 R (l.smImpl.2.1 (subDep_3 i).1)
  choose y y1Impl y2 using fun i => xIdentity_68 R (l.smImpl.2.1 (subDep_3 i).2)
  have t : ConstVarSaturationData D.L E A x y c := ⟨fun i => (liftExistsNatGe i).1, fun i z => (liftExistsNatGe i).2.1 (by rw [← x2Impl, z, map_zero]),
    fun i => subalgebraInProof_95 R a2 (x1 i) (by rw [x2Impl]; exact (liftExistsNatGe i).2.2.1), fun i => subalgebraInProof_95 R a2 (y1Impl i) (by rw [y2]; exact fun p q => (liftExistsNatGe i).2.2.1 q p),
    fun i => xEqY_33 R (impLeftValuationSubringMem valuationSubringRefl (x1 i)) (Submodule.smul_mem _ _ (y1Impl i)) (yIdentity_26 R (by
      rw [map_smul, x2Impl, y2, mul_smul_comm]; exact (liftExistsNatGe i).2.2.2.1)),
    fun i j => xEqY_33 R (impRightMulIdentityMem R _ (x1 i)) (Submodule.smul_mem _ _ (x1 i)) (by
      rw [mulIdentity_353 R, mulIdentity_353 R, map_smul, x2Impl, x2Impl, y2, Int.cast_smul_eq_zsmul]; exact ((liftExistsNatGe i).2.2.2.2.2 j).2),
    fun i j d => xEqY_33 R (impRightMulIdentityMem R _ (y1Impl j)) (zero_mem _) (by rw [mulIdentity_353 R, x2Impl, y2, (((liftExistsNatGe i).2.2.2.2.2 j).1 d).2, sub_self, map_zero])⟩
  have F : ∀ σ, ¬ valuationSubringInProof E σ (.refl ℂ) → ∀ u ∈ KInProof E ρ, ∀ v ∈ KInProof E ρ, B D.L (S σ u) v = 0 := fun σ p u a v b =>
    xEqY_33 R (impRightMulIdentityMem R _ b) (zero_mem _) (by rw [mulIdentity_353 R, (valuationSubringIff_4.1 a σ).resolve_left p]; simp)
  have constantCoeffEqAdd : Lie.Sub D.L (submoduleInProof_681.comap ρ) := fun u a v b => Submodule.mem_comap.2 (by rw [colIdentity, R.lie]; exact impLieMem _ a _ b)
  have w1Impl : submoduleInProof_24 D.L x y ≤ KInProof E ρ := powBoundInProof_71 (fun u _ v b => impRightMulIdentityMem R u b) fun i => ⟨x1 i, y1Impl i⟩
  have w2Impl : submoduleInProof_24 D.L x y ≤ submoduleInProof_681.comap ρ := powBoundInProof_71 constantCoeffEqAdd fun i => ⟨Submodule.mem_comap.2 (by rw [x2Impl]; exact (subDep_3 i).1),
    Submodule.mem_comap.2 (by rw [y2]; exact (subDep_3 i).2)⟩
  have submoduleExpSym : ∀ u ∈ KInProof E ρ, ρ u ∈ submoduleInProof_681 → u ∈ submoduleInProof_24 D.L x y := fun u a b => by
    obtain ⟨v, c, d⟩ := finrankPosTransLe (a := (submoduleInProof_24 D.L x y).map ρ) ⟨by
      rintro _ ⟨u, a, rfl⟩ _ ⟨v, b, rfl⟩
      exact ⟨_, submoduleMembership_11 a b, mulIdentity_353 R u v⟩, fun i => ⟨⟨_, submoduleMembership_5 i, x2Impl i⟩, _, submoduleMembership_9 i, y2 i⟩⟩ b
    rwa [← xEqY_33 R (w1Impl c) a d]
  have mv : ∀ v, v ∈ ⨅ σ : valuationSubringArithmeticAction, (submoduleInProof_681.comap ρ).comap (S σ) ↔ ∀ σ, ρ (S σ v) ∈ submoduleInProof_681 := fun v => by
    simp only [Submodule.mem_iInf, Submodule.mem_comap]
  obtain ⟨V, hV⟩ := valuationBound_5 a2 fun τ v a => (mv _).2 fun σ => (mv v).1 a (τ.trans σ)
  rw [← hV] at mv
  have submoduleInProof_20 : ∀ u ∈ submoduleInProof_24 D.L x y, u ∈ integralBound V := fun u a => (mv u).2 fun σ => (valuationSubringIff_4.1 (w1Impl a) σ).elim (fun p => w2Impl (t.submoduleMembership_20 cm p a))
    fun z => by rw [z]; exact zero_mem _
  obtain ⟨P, p1, rfl⟩ := t.ofFnTorUnits cm ⟨⟨t.two, fun i j d => (((liftExistsNatGe i).2.2.2.2.2 j).1 d).1, ⟨1, fun _ => one_pos, by
      rwa [show diagonal 1 = (1 : Matrix (Fin r) (Fin r) ℤ) from rfl, mul_one]⟩, subgroupInProof_2⟩, by omega⟩
    (fun σ => (em _).imp_right fun p i j => ⟨F σ p _ (x1 i) _ (x1 j), F σ p _ (x1 i) _ (y1Impl j)⟩) (J := J) (μ := μ) (fun σ i => by
      rw [← xIdentity_8 σ (comapIdentity J), ← mulVecDotProductEq_2, xEqY_33 R (impRightMulIdentityMem R (S σ.symm (comapIdentity J)) (x1 i)) (Submodule.smul_mem _ (σ.symm (I * μ σ i)) (x1 i)) ((R.torsionPoints σ _).trans (by
        rw [map_smul, x2Impl, (liftExistsNatGe i).2.2.2.2.1, map_mul, map_intCast, mul_smul, Int.cast_smul_eq_zsmul])), mapMulMulVecEq, σ.apply_symm_apply])
    (U := V) (fun u a v b => (mv _).2 fun σ => lieSub_7 constantCoeffEqAdd σ u ((mv u).1 a σ) v ((mv v).1 b σ)) (fun σ i => integralBoundMembership_3 σ _ (submoduleInProof_20 _ (submoduleMembership_5 i)))
    fun W a v b => by
      obtain ⟨T, hT⟩ := sumIdentity_181 R
      choose u u1 primrecGtUnpair using fun σ : valuationSubringArithmeticAction => xIdentity_68 R (R.ran (S σ.symm v))
      rw [powIdentity_87 R (x := v) (y := ∑ σ ∈ T, S σ (u σ)) fun τ => ?_]
      · exact sum_mem fun σ _ => a σ _ (submoduleExpSym _ (u1 σ) (by rw [primrecGtUnpair]; exact (mv v).1 b _))
      obtain ⟨σ, -, p, e⟩ := hT τ
      have := valueEqZero_351 R p (x := S σ.symm v - u σ) (by rw [map_sub, primrecGtUnpair, sub_self])
      rwa [map_sub, map_sub, sub_eq_zero, ← e u u1, ← symmApplyApplyApplySymmApplyEq τ σ, xIdentity_8] at this
  exact ⟨V, r, A, P, p1, g2, g1, decayLog, mv, fun u a b => submoduleInProof_20 u (submoduleExpSym u a b)⟩
omit a2 in
theorem submoduleEqMatrix_5 (a : AdImpl ρ (fderivEqAdd U) t) (i : D.subsemiringDep D t) (j : aevalIff_2 t J = J) {V : CoeffConstantZeroCondition D.n} (mv : ∀ v, v ∈ integralBound V ↔ ∀ σ, ρ (S σ v) ∈ submoduleInProof_681)
    (s : Lie.Sub D.L (integralBound V)) (matrixCons : ∀ v ∈ integralBound V, B D.L (comapIdentity J) v ∈ integralBound V) : {x ∈ hermitianDomain D.L J | x - J ∈ submoduleInProof_2 V} = W.subgroupRingAut D (matrixInProof_6 t) := by
  have hJImpl := yMemPts R.mem.1
  have hb : MvPolynomialIsHomogeneousCondition D.L (matrixInProof_6 t) := Top.U.SubalgebraMatrixCondition_2.ofRealIdentity_3 ℝ i.2.2.1
  replace j : matrixInProof_6 t *ᵥ J = J := j
  rw [W.subgroupRingAut, ← connectedComponentInEqPtsEq R.mem.1]
  refine Set.ext fun x => and_congr_right fun b => ⟨fun c => ?_, fun c => ?_⟩
  · rw [← sub_left_inj (a := J)]
    refine ((congrArg _ j.symm).trans (mulVec_sub _ _ _).symm).trans (injectiveComapIdentity ((comapIdentityEqMatrix t _).trans (powIdentity_87 R fun σ => ?_)))
    rw [matrixIdentity_297, ← mul_one (ρ _), ← l.toPArithmeticAction.inv.1, ← mul_assoc, a, mulIff_17.2 (l.smImpl.2.2 _ ((mv _).1 (comapIdentityIffSubmodule.2 c) σ)), mul_assoc, l.toPArithmeticAction.inv.1,
      mul_one]
  obtain ⟨v, d, rfl⟩ := (isClosedIdentity hJImpl).1.le b
  have e : matrixInProof_6 t *ᵥ v = v := (subIff_25 hJImpl d (U := LinearMap.eqLocus (matrixInProof_6 t).mulVecLin .id) (fun u (f : matrixInProof_6 t *ᵥ u = u) w
    (g : matrixInProof_6 t *ᵥ w = w) => (hb.colIdentity u w).trans (by rw [f, g]; rfl)) fun w (g : matrixInProof_6 t *ᵥ w = w) => (hb.colIdentity J w).trans
    (by rw [j, g]; rfl)).1 (show matrixInProof_6 t *ᵥ (primrecGtUnpair_2 D.L J v - J) = primrecGtUnpair_2 D.L J v - J by rw [mulVec_sub, c, j])
  refine (subIff_25 hJImpl d (fun u f w g => comapIdentityIffSubmodule.1 (by rw [colIdentity, comapIdentityIdentity_3]; exact s _ (comapIdentityIffSubmodule.2 f) _ (comapIdentityIffSubmodule.2 g))) fun w g =>
    comapIdentityIffSubmodule.1 (by rw [comapIdentityIdentity_3]; exact matrixCons _ (comapIdentityIffSubmodule.2 g))).2 (comapIdentityIffSubmodule.1 ((mv _).2 fun σ =>
      l.subMembership σ.symm _ (R.ran _) (comapIdentity_22 R d.1 σ.symm) (mulIff_17.1 ?_)))
  rw [← a, ← matrixIdentity_297, ← comapIdentityEqMatrix, show aevalIff_2 t v = v from e]
omit R l
theorem intermediateFieldGt : GeneralTypeIsAlgebraicCondition := fun D J E ι _ _ h ν 𝔪 ρ R submoduleInProof_681 U t l a i j factorialBoundIdentity => by
  have hJImpl := yMemPts R.mem.1
  obtain ⟨V, r, A, P, p1, p2, p3Impl, ⟨σ₀, primrecGtPair⟩, mv, natDegreeEqQ⟩ := xMemIntegralBound_5 R a2 l
  obtain ⟨m, L', φ, J', h', ⟨-, z, -, im, ⟨q, q0, hq⟩, P', e1, e2⟩, inj, hm, hj, coeffIffRange⟩ := fullEqMatrix hJImpl P
  obtain ⟨α, k1Impl, k2Impl⟩ : ∃ α : Matrix (Fin D.n) (Fin m) ℚ, matrixInProof_49 φ = matrixInProof_8 α ∧ matrixInProof_65 φ = matrixInProof_4 α := ⟨φ.map Int.cast,
    Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, Matrix.ext fun _ _ => (Rat.cast_intCast _).symm⟩
  rw [k1Impl] at inj hm hj coeffIffRange
  rw [k2Impl] at z im hq
  have measurableGtMvPolynomial : J' ∈ hermitianDomain L' J' := mem_connectedComponentIn h'
  have R' : subringInProof_27 ⟨m, L', J', h'⟩ J' E h ν submoduleInProof_681 (ρ ∘ₗ (matrixInProof_8 α).mulVecLin) := ⟨⟨measurableGtMvPolynomial, R.mem.2.1, l.smImpl.1, R.mem.2.2.2⟩,
    fun x y => (congrArg ρ (hm x y)).trans (mulIdentity_353 R _ _), fun k => singleIdentitySumMem R (x := matrixInProof_8 α *ᵥ Pi.single k 1) (by
      rw [← singleIdentity_4, ← matrixIdentity_333]; exact subalgebraInProof_76 _), fun x => by have := diagonalEqZero_2 R (matrixInProof_8 α *ᵥ x); rwa [matrixIdentity_297] at this,
    fun x b => inj ((R.inj _ fun σ => (congrArg ρ (matrixIdentity_297 α σ x)).trans (b σ)).trans (mulVec_zero _).symm),
    fun x => (mv _).1 ((coeffIffRange _).2 ⟨x, rfl⟩) (.refl ℂ), fun X b => by
      obtain ⟨x, c, rfl⟩ := xIdentity_68 R (l.smImpl.2.1 b)
      obtain ⟨x, rfl⟩ := (coeffIffRange x).1 (natDegreeEqQ x c b)
      exact ⟨x, rfl, fun σ => (valuationSubringIff_4.1 c σ).imp_right (congrArg ρ (matrixIdentity_297 α σ x)).symm.trans⟩, fun σ x => by
      have := comapIdentityEqMul R σ (matrixInProof_8 α *ᵥ S σ x)
      rwa [← hj, matrixIdentity_297, matrixIdentity_297, mulVecDotProductEq_2, xIdentity_12] at this⟩
  have mapDomainEqDegree : ∀ (ω : FlipCondition D.n ℚ) (ω' : FlipCondition m ℚ) (f : ℂ), (∀ x, ρ (matrixInProof_8 ω *ᵥ x) = f • ρ x) →
      (∀ x, ρ (matrixInProof_8 α *ᵥ matrixInProof_8 ω' *ᵥ x) = f • ρ (matrixInProof_8 α *ᵥ x)) → ω * α = α * ω' := fun ω ω' f b c =>
    ext_iff_mulVec.2 fun v => injectiveInProof_12 (powIdentity_87 R fun σ => by simp only [← mulVec_mulVec, matrixIdentity_333, matrixIdentity_297, b, c])
  have qs : ∀ {k} (q : ℚ) (x : MatrixMvPolynomialCondition k ℂ), matrixInProof_8 (q • 1 : FlipCondition k ℚ) *ᵥ x = (q : ℂ) • x := fun q => linearMapCongrFunEq_4 (f := mulVecLin _)
    (g := (q : ℂ) • .id) fun v => (matrixIdentity_333 _ v).symm.trans (by rw [smul_mulVec, one_mulVec]; exact funext fun _ => Rat.cast_mul _ _)
  refine ⟨⟨m, L', J', h'⟩, α, J - aevalIff_2 α J', J', ⟨⟨⟨fun (b : J' = 0) => primrecGtPair (funext fun k => ?_), (Top.U.posOfNeZeroMem P' h').2⟩,
    (LinearMap.finrank_range_of_inj (f := α.mulVecLin) fun x y e => injectiveInProof_12 (inj ((matrixIdentity_333 α x).symm.trans
      ((congrArg idealEqFinrank e).trans (matrixIdentity_333 α y))))).trans (Module.finrank_fin_fun ℚ), fun x => ⟨ext_iff_mulVec.2 fun y => injectiveInProof_12 (by
        simp only [← mulVec_mulVec, mulVecDotProductEq_4, matrixIdentity_333 α, hm]), by rw [← matrixIdentity_8, mulVec_mulVec]; erw [z]; exact zero_mulVec _⟩⟩,
    (Set.image_congr fun y _ => ?_).trans (im.trans (submoduleEqMatrix_5 R l a i j mv P.gen.1.1 fun v b => ?_)), ⟨fun ω b => ?_, fun ω b => ?_⟩,
    q, q0, Matrix.ext fun u v => Rat.cast_injective (α := ℝ) ?_⟩, add_sub_cancel _ _, ?_,
    ⟨J', measurableGtMvPolynomial, E, r, A, P', R.mem.2.1, e2 p1, p2, p3Impl⟩, R'⟩
  · refine endIdentity (x := S σ₀ (P'.e k)) ?_ (valueNeZero_22 ((triImpl P').e0 k))
    rw [← e1, ← torsionPoints, show comapIdentity J' = 0 from congrArg comapIdentity b]; simp
  · rw [mulVec_sub, add_sub, add_sub, add_comm]; rfl
  · obtain ⟨x, rfl⟩ := (coeffIffRange v).1 b
    exact (coeffIffRange _).2 ⟨_, hj x⟩
  · obtain ⟨f, c, d, e⟩ := starEqMatrix R b
    exact (matEqMul R' a2 c d).imp fun ω' g => ⟨g.1, mapDomainEqDegree ω ω' f e g.2⟩
  · obtain ⟨f, c, d, e⟩ := starEqMatrix R' b
    exact (matEqMul R a2 c d).imp fun ω' g => ⟨g.1, mapDomainEqDegree ω' ω f g.2 e⟩
  · simpa [mul_apply, isKillingDistinct, matrixInProof_4, Rat.smul_def] using congrFun (congrFun hq u) v
  · obtain ⟨ω, b, nb⟩ := factorialBoundIdentity
    obtain ⟨f, c, d, e⟩ := starEqMatrix R b
    obtain ⟨v, hvImpl⟩ := valueNeZero_51 R'
    refine (matEqMul R' a2 c d).imp fun ω' g => ⟨g.1, fun q u => nb q (ext_iff_mulVec.2 fun w => injectiveInProof_12 (powIdentity_87 R fun σ => ?_))⟩
    have := g.2 (idealEqFinrank v)
    rw [u, qs, map_smul] at this
    rw [matrixIdentity_333, matrixIdentity_333, matrixIdentity_297, matrixIdentity_297, e, qs, map_smul, smul_left_injective ℂ hvImpl this]

end PureShimura.LT.A

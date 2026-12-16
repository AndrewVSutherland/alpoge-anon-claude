import P.SpecialClosureComplexity.AuxiliaryModularForms.UpdateSelfUpdate
import P.IntegralShimuraModels.FrobeniusCongruences.BaseConditionClosedCondition
import P.PureShimuraVarieties.HermitianSymmetricDomains.MinpolyIdentityLie

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.SpecialClosureComplexity.BallDifferentiableOnCondition
open Matrix Complex Filter Topology Metric PureShimura.E.IsRegularIsAdicCompleteCondition PureShimura.Z.subringInProof PureShimura.GaloisActionOnPoints.K
open PureShimura.L (idealIdentity idealIdentityIdentity_2 idealIdentityIdentity idealIdentityEqOne lieInProof_3 lieInProof_6 canonicalHeights injMatrix)
open PureShimura.E (subfieldInProof_2 subringInProof_13 canonicalHeights_3)
open PureShimura.SubgroupZModCondition (isAlgebraicIff MvPolynomialIsHomogeneousCondition_2)
open PureShimura.H (valuationStrictBound)
open PureShimura.AdelicGaloisAction (arithmeticActionIdentity_2 submoduleResidueField)
open PureShimura.AutomorphicForms (BasisAevalIdentityCondition StarCastGtCondition)
open PureShimura.AutomorphicForms.P (subalgebraInProof_6 arithmeticActionIdentity arithmeticActionEqEval)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
open SiegelModularVarieties.F (isHomogeneousIdentity)
variable {l M N N' : ℕ} {D : Dt} {α β : FlipCondition D.n ℚ} {γ γ' : memPts D.n} {B T W : Set (MatrixMvPolynomialCondition D.n ℝ)} {g : FlipCondition D.n ℝ} {U : CoeffConstantZeroCondition D.n}
  {b y : MatrixMvPolynomialCondition D.n ℝ}

theorem comapEqValuation (ir : D.MvPolynomialEvalCondition_6 B) (m : b ∈ B) (mvPolynomialBound_3 : B ⊆ D.X) {𝒞 : Set (Set (MatrixMvPolynomialCondition D.n ℝ))} (fin : 𝒞.Finite)
    (cl : ∀ Y ∈ 𝒞, SiegelModularVarieties.F.ClosedImpl D.X D.castGtDet Y) (h : ∀ f ∈ D.castGtDet, (∀ x ∈ ⋃₀ 𝒞, f x = 0) → ∀ x ∈ B, f x = 0) :
    ∃ Y ∈ 𝒞, B ⊆ Y := by
  induction 𝒞, fin using Set.Finite.induction_on with
  | empty => exact absurd (h 1 (subalgebraInProof_6 D).one_mem (by simp) b m) one_ne_zero
  | @insert Y 𝒞 _ _ ih =>
    by_cases s : B ⊆ Y
    · exact ⟨Y, Set.mem_insert _ _, s⟩
    obtain ⟨x, p, q⟩ := Set.not_subset.1 s
    obtain ⟨f', a, c, d⟩ := (isClosedIffTop.1 (cl Y (Set.mem_insert _ _))).2 x (mvPolynomialBound_3 p) q
    exact (ih (fun Z u => cl Z (Set.mem_insert_of_mem _ u)) fun f u v => (ir f' f a.1 u.1 (h _ ((subalgebraInProof_6 D).mul_mem a u) fun x w =>
      mul_eq_zero.2 (((Set.sUnion_insert _ _).le w).imp (c x) (v x)))).resolve_left fun z => d (z x p)).imp
        fun Z u => ⟨Set.mem_insert_of_mem _ u.1, u.2⟩
def proveClosedDistanceConstraints (T : Set (MatrixMvPolynomialCondition D.n ℝ)) : Set (MatrixMvPolynomialCondition D.n ℝ) := {x ∈ D.X | ∀ f ∈ {f ∈ D.castGtDet | ∀ y ∈ T, f y = 0}, f x = 0}
theorem yMemProveClosedDistanceConstraints (h : y ∈ D.X) (m : y ∈ T) : y ∈ proveClosedDistanceConstraints T := ⟨h, fun _ a => a.2 y m⟩
theorem algebraicClosureBound (h : SiegelModularVarieties.F.ClosedImpl D.X D.castGtDet W) (s : T ⊆ W) : proveClosedDistanceConstraints T ⊆ W := fun x m => by_contra fun n =>
  let ⟨f, a, b, c⟩ := (isClosedIffTop.1 h).2 x m.1 n; c (m.2 f ⟨a, fun y u => b y (s u)⟩)
theorem impSubset (h : SiegelModularVarieties.F.ClosedImpl D.X {f | ∃ k, D.subringInProof_4 N k f} W) : submoduleResidueField D N W := by
  obtain ⟨a, c⟩ := isClosedIffTop.1 h
  refine ⟨isClosedIffTop.2 ⟨a, fun y m n => (c y m n).imp fun f e => ⟨e.1.choose_spec.1, e.2⟩⟩, Set.Subset.antisymm ?_ fun _ => xMembership⟩
  rintro _ ⟨γ, u, y, m, rfl⟩
  by_contra n
  obtain ⟨f, ⟨k, p⟩, q, r⟩ := c _ (addSubgroupMembership u (a m)) n
  exact r (valueEqZero_335 (Γ := D.subMembership N) p a q _ ⟨γ, u, y, m, rfl⟩)
theorem subMembershipInclusion (h : B ⊆ D.X) : fixedFieldMemIcc (D.subMembership N) B ⊆ D.X := by rintro _ ⟨γ, u, y, m, rfl⟩; exact addSubgroupMembership u (h m)
theorem arithmeticActionMemSubMembership (u : γ ∈ D.subMembership N) (m : y ∈ fixedFieldMemIcc (D.subMembership N) B) : arithmeticAction γ y ∈ fixedFieldMemIcc (D.subMembership N) B :=
  let ⟨δ, v, x, p, e⟩ := m; ⟨γ * δ, mul_mem u v, x, p, by rw [e, arithmeticActionIdentity]⟩
theorem mulIdentity_948 : (algebraMapIffMul γ * α * algebraMapIffMul γ')⁻¹ = algebraMapIffMul γ'⁻¹ * α⁻¹ * algebraMapIffMul γ⁻¹ := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, mul_assoc, show (algebraMapIffMul γ)⁻¹ = algebraMapIffMul γ⁻¹ from inv_eq_right_inv (idealIdentityIdentity γ).1,
    show (algebraMapIffMul γ')⁻¹ = algebraMapIffMul γ'⁻¹ from inv_eq_right_inv (idealIdentityIdentity γ').1]
theorem inlInrMemPts (γ γ' : memPts D.n) (h : MvPolynomialIsHomogeneousCondition_2 N α) : MvPolynomialIsHomogeneousCondition_2 N (algebraMapIffMul γ * α * algebraMapIffMul γ') := by
  obtain ⟨inlInr_2, d, A, A', a, a'⟩ := h
  have k : ∀ (γ γ' : memPts D.n) {A α}, isAlgebraicIff A = (N : ℚ) • α → isAlgebraicIff (γ.1 * A * γ'.1) = (N : ℚ) • (algebraMapIffMul γ * α * algebraMapIffMul γ') := fun γ γ' A α e => by
    rw [← smul_mul_assoc, ← mul_smul_comm, ← e]
    exact (map_mul (idealEqTop _) _ _).trans (congrArg (· * _) (map_mul (idealEqTop _) _ _))
  have z : ∀ γ : memPts D.n, (algebraMapIffMul γ).det ≠ 0 := fun γ => (isUnit_det_of_right_inverse (idealIdentityIdentity γ).1).ne_zero
  exact ⟨inlInr_2, by rw [det_mul, det_mul]; exact mul_ne_zero (mul_ne_zero (z γ) d) (z γ'), _, _, k γ γ' a,
    (k γ'⁻¹ γ⁻¹ a').trans (congrArg _ mulIdentity_948.symm)⟩
theorem mulVecLinIdentity_5 (i : D.subsemiringDep D α) (U : CoeffConstantZeroCondition D.n) : (U.map α⁻¹.mulVecLin).map α.mulVecLin = U ∧
    (U.map α.mulVecLin).map α⁻¹.mulVecLin = U := by
  simp only [← Submodule.map_comp, ← mulVecLin_mul, mul_nonsing_inv _ (isUnitDet_4 i), nonsing_inv_mul _ (isUnitDet_4 i),
    mulVecLin_one, Submodule.map_id, and_self]
theorem uEqTop (i : D.subsemiringDep D α) : (U.map α.mulVecLin = ⊥ → U = ⊥) ∧ (U.map α.mulVecLin = ⊤ → U = ⊤) :=
  ⟨fun e => by rw [← (mulVecLinIdentity_5 i U).2, e, Submodule.map_bot], fun e => top_unique (by
    rw [← (mulVecLinIdentity_5 i U).2, e]; exact (mulVecLinIdentity_5 i ⊤).2.ge.trans (Submodule.map_mono le_top))⟩
section
variable [Fact l.Prime] {ε : FlipCondition D.n ℚ_[l]} {j : ℕ}
theorem lamImp_2 {A A' : Set (FlipCondition D.n ℚ)} (h : lamInProof_5 (l := l) A') (k : ∀ α ∈ A, ∃ γ γ', algebraMapIffMul γ * α * algebraMapIffMul γ' ∈ A') : lamInProof_5 (l := l) A :=
  h.imp fun j a α m => by
    obtain ⟨γ, γ', e⟩ := k α m
    have := inlInrMemPts γ⁻¹ γ'⁻¹ (a _ e)
    rwa [mul_assoc, mul_assoc _ (algebraMapIffMul γ'), show algebraMapIffMul γ' * algebraMapIffMul γ'⁻¹ = 1 from (idealIdentityIdentity γ').1, mul_one, ← mul_assoc,
      show algebraMapIffMul γ⁻¹ * algebraMapIffMul γ = 1 from (idealIdentityIdentity γ).2, one_mul] at this
theorem normBoundInProof_230 (h : γ ∈ D.subMembership (M * l ^ j)) : ‖idealEqFinrank ℚ_[l] (algebraMapIffMul γ) - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ j ∧ ‖idealEqFinrank ℚ_[l] (algebraMapIffMul γ)‖ ≤ 1 := by
  have z : ∀ A : FlipCondition D.n ℤ, ‖idealEqFinrank ℚ_[l] (idealEqTop _ A)‖ ≤ 1 := fun A => (normLeHouse zero_le_one).2 fun p q =>
    (congrArg norm (Rat.cast_intCast _)).trans_le (Padic.norm_int_le_one _)
  obtain ⟨_, ⟨S, rfl⟩, e⟩ := addIdentity_85 (AdelicGaloisAction.expSym_4 (dvd_mul_left _ M) (zModEqOne h))
  refine ⟨?_, z _⟩
  rw [show algebraMapIffMul γ = _ from e, map_add, map_one, add_sub_cancel_left, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[l], norm_smul,
    Nat.cast_pow, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (z S)
theorem mulMemSubfield (h : γ ∈ D.subMembership (M * l ^ j)) (h' : γ' ∈ D.subMembership (M * l ^ j)) (a : α ∈ subfieldInProof_2 D l M) : algebraMapIffMul γ * α * algebraMapIffMul γ' ∈ subfieldInProof_2 D l M :=
  mulIdentity_96 (mulIdentity_96 (subfieldMembership (Fact.out : l.Prime).pos (AdelicGaloisAction.subMembershipLePow (dvd_mul_right _ _) h)) a)
    (subfieldMembership (Fact.out : l.Prime).pos (AdelicGaloisAction.subMembershipLePow (dvd_mul_right _ _) h'))
theorem mulMembership_56 (p : valuationSubringInProof D ε) (h : γ ∈ D.subMembership (M * l ^ (j + 1))) (h' : γ' ∈ D.subMembership (M * l ^ (j + 1))) (a : α ∈ subfieldCanonicalHeights D M ε) :
    algebraMapIffMul γ * α * algebraMapIffMul γ' ∈ subfieldCanonicalHeights D M ε := by
  have e1 := (normLeHouse zero_le_one).2 p.2
  have k : ∀ γ ∈ D.subMembership (M * l ^ (j + 1)), ∀ γ' ∈ D.subMembership (M * l ^ (j + 1)), ∀ α, MvPolynomialCardCondition_2 1 (ε + (1 - ε) * canonicalHeights_3 α) →
      MvPolynomialCardCondition_2 1 (ε + (1 - ε) * canonicalHeights_3 (algebraMapIffMul γ * α * algebraMapIffMul γ')) := fun γ h γ' h' α a => by
    obtain ⟨n1, n2Impl⟩ := normBoundInProof_230 h
    obtain ⟨toNNRealSubmodule, powBoundInProof_3⟩ := normBoundInProof_230 (inv_mem h)
    have i : idealEqFinrank ℚ_[l] (algebraMapIffMul γ) * idealEqFinrank ℚ_[l] (algebraMapIffMul γ⁻¹) = 1 := by rw [← map_mul, show algebraMapIffMul γ * algebraMapIffMul γ⁻¹ = 1 from (idealIdentityIdentity γ).1, map_one]
    have hm : L.MvPolynomialIsHomogeneousCondition D.L (idealEqFinrank ℚ_[l] (algebraMapIffMul γ)) := mapMatrixInProof_3 _ (subsemiringDep_4 h).2.2.1
    change MvPolynomialCardCondition_2 1 (ε + (1 - ε) * idealEqFinrank ℚ_[l] _)
    rw [map_mul, map_mul]
    generalize idealEqFinrank ℚ_[l] (algebraMapIffMul γ) = G, idealEqFinrank ℚ_[l] (algebraMapIffMul γ⁻¹) = G' at n1 n2Impl toNNRealSubmodule powBoundInProof_3 i hm
    have i' := mul_eq_one_comm.1 i
    have c := GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.subalgebraMatrix.specIdentity_2 (D := D) (S := ε) (T := G' * ε * G) (fun x => (p.1.2.1 x).symm) fun x => by
      rw [mul_assoc (G' * ε), hm x, ← mul_assoc (G' * ε), mul_assoc G' ε (ad _ _ _), p.1.2.1, ← mul_assoc G', hm.fderivIdentity i,
        mulVec_mulVec, i', one_mulVec]
      simp only [mul_assoc]
    have s : G' * ε * G * (G' * ε * G) = G' * ε * G := by
      rw [mul_assoc _ G, ← mul_assoc G, ← mul_assoc G, i, one_mul, ← mul_assoc, mul_assoc G', p.1.1]
    have d : ‖ε - G' * ε * G‖ < 1 := by
      rw [show ε - G' * ε * G = -((G' - 1) * ε + G' * (ε * (G - 1))) by noncomm_ring, norm_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt ((max_le ((finrankEqProd e1 _).trans toNNRealSubmodule) ((nlImpl powBoundInProof_3 _).trans
        ((nlImpl e1 _).trans n1))).trans_lt (pow_lt_one₀ (norm_nonneg _) residueIffSub j.succ_ne_zero))
    have z : ε = G' * ε * G := by
      generalize G' * ε * G = ε' at c s d
      have := normBoundInProof_42 (w := -((ε - ε') * (ε - ε'))) (by rw [norm_neg]; exact (nlImpl d.le _).trans_lt d) (ε - ε')
      rw [show (ε - ε') * (ε - ε') = ε - ε * ε' - ε * ε' + ε' by rw [mul_sub, sub_mul, sub_mul, p.1.1, s, ← c]; abel,
        show -(ε - ε * ε' - ε * ε' + ε') * (ε - ε') = -(ε - ε') by
          simp only [neg_mul, mul_sub, sub_mul, add_mul, mul_assoc, p.1.1, s, ← c]
          rw [← mul_assoc, p.1.1]; abel, add_neg_cancel, norm_zero] at this
      exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
    have z' : ε * G = G * ε := (congrArg (G * ·) z).symm ▸ by
      beta_reduce
      rw [← mul_assoc, ← mul_assoc, i, one_mul]
    rw [show (1 - ε) * (G * idealEqFinrank ℚ_[l] α * idealEqFinrank ℚ_[l] (algebraMapIffMul γ')) = G * ((ε + (1 - ε) * idealEqFinrank ℚ_[l] α + -ε) * idealEqFinrank ℚ_[l] (algebraMapIffMul γ')) by
      rw [add_neg_cancel_comm]; simp only [← mul_assoc, sub_mul, mul_sub, one_mul, mul_one, z']]
    exact (normLeHouse zero_le_one).1 ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le e1 ((nlImpl n2Impl _).trans ((finrankEqProd (normBoundInProof_230 h').2 _).trans
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((normLeHouse zero_le_one).2 a) ((norm_neg _).trans_le e1)))))))
  exact ⟨mulMemSubfield h h' a.1, k γ h γ' h' α a.2.1, by rw [mulIdentity_948]; exact k _ (inv_mem h') _ (inv_mem h) _ a.2.2⟩
theorem generalPosition_17 (p : valuationSubringInProof D ε) (h : γ ∈ D.subMembership (M * l ^ (j + 1))) (m : y ∈ D.X) (a : GeneralPositionImpl D M ε (arithmeticAction γ y)) : GeneralPositionImpl D M ε y :=
  ⟨m, lamImp_2 a.2.1 fun α u => ⟨γ, γ⁻¹, mulMembership_56 p h (inv_mem h) u.1, show valuationStrictBound D _ _ = _ by
    rw [mulIdentity_18, mulIdentity_18, arithmeticActionIdentity_13, arithmeticActionIdentity_13, arithmeticActionIdentity_2, show valuationStrictBound D α y = y from u.2]⟩, fun U t n n' => lamImp_2 (a.2.2 _
      (arithmeticActionIdentity_13 γ y ▸ (injMatrix D D _ U y (subsemiringDep_4 h) t.1).2.2.2.2 t) (mt (uEqTop (subsemiringDep_4 h)).1 n) (mt (uEqTop (subsemiringDep_4 h)).2 n'))
    fun α u => ⟨γ, γ⁻¹, mulMembership_56 p h (inv_mem h) u.1, by
      rw [← Submodule.map_comp, ← mulVecLin_mul, mul_assoc, show algebraMapIffMul γ⁻¹ * algebraMapIffMul γ = 1 from (idealIdentityIdentity γ).2, mul_one, mulVecLin_mul,
        Submodule.map_comp, u.2]⟩⟩
theorem subMembershipInclusion_2 (c : M.Coprime l) (M0 : 0 < M) (M3Impl : 3 ∣ M * l ^ j) (s : ∀ x, ad D.L ℚ x ∈ Submodule.span ℚ
    {A | ∃ γ, (γ ∈ D.subMembership (M * l ^ j) ∧ ∀ y ∈ B, arithmeticAction γ y ∈ B) ∧ A = isAlgebraicIff γ.1 - 1}) :
    ∃ j₀, ∀ i, fixedFieldMemIcc (D.subMembership (M * l ^ (j + j₀))) B ⊆ fixedFieldMemIcc (D.subMembership (M * l ^ i)) B := by
  have le : Subgroup.closure {γ ∈ D.subMembership (M * l ^ j) | ∀ y ∈ B, arithmeticAction γ y ∈ B} ≤ D.subMembership (M * l ^ j) :=
    (Subgroup.closure_le _).2 fun _ a => a.1
  obtain ⟨ε, e, H⟩ := E.ContinuousOnPiNormIntLeOneTheory.idealMembership_2 D l _ (le.trans (AdelicGaloisAction.subMembershipLePow M3Impl)) fun x => Submodule.span_mono
    (fun A => Exists.imp fun γ => And.imp_left fun a => Subgroup.subset_closure a) (s x)
  obtain ⟨j₀, h0⟩ := (evalEqZero_8 (l := l) (‖(l : ℚ_[l])‖ ^ j) e).exists
  refine ⟨j₀, fun i => ?_⟩
  haveI : NeZero (M * l ^ i) := ⟨mul_ne_zero M0.ne' (pow_ne_zero _ (Fact.out : l.Prime).ne_zero)⟩
  have st : ∀ γ ∈ Subgroup.closure {γ ∈ D.subMembership (M * l ^ j) | ∀ y ∈ B, arithmeticAction γ y ∈ B}, ∀ y ∈ fixedFieldMemIcc (D.subMembership (M * l ^ i)) B,
      arithmeticAction γ y ∈ fixedFieldMemIcc (D.subMembership (M * l ^ i)) B := fun γ a => by
    induction a using Subgroup.closure_induction with
    | mem γ a =>
      rintro _ ⟨δ, u, y, m, rfl⟩
      exact ⟨_, mulMemSubMembership a.1 u, _, a.2 y m, by rw [← arithmeticActionIdentity, ← arithmeticActionIdentity, inv_mul_cancel_right]⟩
    | one => exact fun y m => by rwa [arithmeticActionEqEval]
    | mul γ δ _ _ p q => exact fun y m => by rw [arithmeticActionIdentity]; exact p _ (q y m)
    | inv γ a p =>
      obtain ⟨r, tendstoGtAtTop, hr⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite
        (Units.map (Int.castRingHom (ZMod (M * l ^ i))).mapMatrix.toMonoidHom γ))
      rw [← map_pow, ← map_one (Units.map (Int.castRingHom (ZMod (M * l ^ i))).mapMatrix.toMonoidHom)] at hr
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero tendstoGtAtTop.ne'
      intro y m
      rw [show γ⁻¹ = (γ ^ (r + 1))⁻¹ * γ ^ r by group, arithmeticActionIdentity]
      refine arithmeticActionMemSubMembership (inv_mem (subMembershipMembership_2 (pow_mem (le a) _) (AdelicGaloisAction.expSymIffCastRingHom.2 (congrArg Units.val hr)))) ?_
      clear hr tendstoGtAtTop
      induction r with
      | zero => rwa [pow_zero, arithmeticActionEqEval]
      | succ r ih => rw [pow_succ', arithmeticActionIdentity]; exact p _ ih
  rintro _ ⟨δ, u, y, m, rfl⟩
  obtain ⟨γ, a, d⟩ := H (idealEqFinrank ℚ_[l] (algebraMapIffMul δ)) ⟨(δ.isUnit.map (idealEqTop _)).map _, mapMatrixInProof_3 _ (subsemiringDep_4 u).2.2.1⟩ ((normIff_3 e).1
    ((normBoundInProof_230 u).1.trans_lt (by rwa [pow_add, mul_comm]))) _ (pow_pos (tendstoGtAtTop (l := l)) i)
  rw [← inv_mul_cancel_right δ γ, arithmeticActionIdentity]
  refine arithmeticActionMemSubMembership ((subMembershipIff (valuationLePow_9 u) (valuationLePow_9 (le a))).2 (AdelicGaloisAction.isSymmInProof fun p q => ?_)) (st γ a y (xMembership m))
  rw [Nat.cast_mul, Nat.cast_pow]
  exact (Nat.isCoprime_iff_coprime.2 c).pow_right.mul_dvd (AdelicGaloisAction.expSym_2 (AdelicGaloisAction.expSym_4 (dvd_mul_right _ _) (zModEqOne (le a)))
    (AdelicGaloisAction.isSymmInProof (AdelicGaloisAction.expSym_4 (dvd_mul_right _ _) (zModEqOne u))) p q) (natDegreeBound (le_of_eq_of_le (congrArg norm ((Int.cast_sub _ _).trans
      (congrArg₂ _ (Rat.cast_intCast _).symm (Rat.cast_intCast _).symm))) (d p q).le))
end

variable (cn : BasisAevalIdentityCondition) (c : MatrixIsOpenConvexIsConnectedData D)
include c
theorem closedMembership_2 (a : StarCastGtCondition D g) (h : SiegelModularVarieties.F.ClosedImpl D.X D.castGtDet W) : SiegelModularVarieties.F.ClosedImpl D.X D.castGtDet {x ∈ D.X | g *ᵥ x ∈ W} :=
  isClosedIffTop.2 ⟨fun _ m => m.1, fun y m n => let ⟨_, p, q, r⟩ := (isClosedIffTop.1 h).2 _ (a.2 y m) fun z => n ⟨m, z⟩
    ⟨_, bijMulVecLinMem lieInProof_3 lieInProof_6 c a p, fun x u => q _ u.2, r⟩⟩
theorem proveClosedDistanceConstraints_4 {T' : Set (MatrixMvPolynomialCondition D.n ℝ)} (a : StarCastGtCondition D g) (h : ∀ y ∈ T, g *ᵥ y ∈ proveClosedDistanceConstraints T') (m : y ∈ proveClosedDistanceConstraints T) : g *ᵥ y ∈ proveClosedDistanceConstraints T' :=
  ⟨a.2 y m.1, fun f p => m.2 _ ⟨bijMulVecLinMem lieInProof_3 lieInProof_6 c a p.1, fun x u => (h x u).2 f p⟩⟩
include cn
theorem proveClosedDistanceConstraintsSub (h : B ⊆ D.X) : submoduleResidueField D N (proveClosedDistanceConstraints (fixedFieldMemIcc (D.subMembership N) B)) := ⟨⟨_, fun _ a => a.1, rfl⟩, Set.Subset.antisymm (by
  rintro _ ⟨γ, u, y, m, rfl⟩
  exact proveClosedDistanceConstraints_4 c (idealIdentity_7 cn u) (fun x v => yMemProveClosedDistanceConstraints (addSubgroupMembership u (subMembershipInclusion h v)) (arithmeticActionMemSubMembership u v)) m) fun _ => xMembership⟩
theorem closedSubmoduleSubmodule (addBound_3 : F.LieSubmoduleCondition) (h : D.SubSubmoduleCondition U y) : SiegelModularVarieties.F.ClosedImpl D.X D.castGtDet (D.submoduleSubmodule U y) := isClosedIffTop.2 ⟨fun _ m => m.1, fun x m n => by
  have e := (addBound_3 D U y h).2.2.2.2.2.1
  obtain ⟨φ, p, q⟩ := Submodule.exists_le_ker_of_notMem (mt (e x m).2 n)
  refine ⟨fun x => φ (D.co y x), ?_, fun x u => q ((e x u.1).1 u), p⟩
  obtain ⟨a, a', r, r', u, rfl⟩ := Z.submonoidCondition.mulIdentity_64 h.1
  obtain ⟨C, _, valuationLePow, -⟩ := (cn D).2.2.2.2
  obtain ⟨μ, hμ⟩ : ∃ μ : MatrixMvPolynomialCondition D.n ℂ →L[ℂ] ℂ, ∀ v, μ v = φ (a.map ofReal *ᵥ v) :=
    ⟨(φ ∘ₗ (a.map ofReal).mulVecLin).toContinuousLinearMap, fun _ => rfl⟩
  exact AutomorphicForms.P.powGtMem (bijMulVecLinMem lieInProof_3 lieInProof_6 c r' (f := fun x => μ (D.co D.y₀ x)) ⟨⟨μ, μ.differentiableOn, fun _ _ => rfl⟩,
    ‖μ‖ * C, 0, fun x m => by rw [pow_zero, mul_one]; exact μ.le_opNorm_of_le (valuationLePow x m).2.2.2.2⟩) fun x m => by
      beta_reduce
      rw [hμ, ← HeckeWronskians.Q.ofRealIdentity_19 r.1, mulVec_mulVec x, u, one_mulVec]⟩
theorem arithmeticActionMembership_16 (inlInr_2 : 0 < N') (ir : D.MvPolynomialEvalCondition_6 B) (m : b ∈ B) (mvPolynomialBound_3 : B ⊆ D.X) (a : StarCastGtCondition D g) (cl : submoduleResidueField D N' W)
    (h : ∀ x ∈ B, g *ᵥ x ∈ proveClosedDistanceConstraints (fixedFieldMemIcc (D.subMembership N) W)) : ∃ γ ∈ D.subMembership N, ∀ x ∈ B, arithmeticAction γ (g *ᵥ x) ∈ W := by
  obtain ⟨Q, _, r, r1, r2, -⟩ := effectiveFaltingsIffRoot inlInr_2 le_rfl (le_refl (D.subMembership N))
  have a' := ((cn D).2.1 g a).1
  obtain ⟨_, ⟨q, rfl⟩, s⟩ := comapEqValuation ir m mvPolynomialBound_3 (Set.finite_range fun q => {x ∈ D.X | g *ᵥ x ∈ {x ∈ D.X | idealIdentity ℝ (r q) *ᵥ x ∈ W}})
    (Set.forall_mem_range.2 fun q => closedMembership_2 c a (closedMembership_2 c (idealIdentity_7 cn (r1 q)) cl.1)) fun f p z x u => by
      have := (h x u).2 _ ⟨bijMulVecLinMem lieInProof_3 lieInProof_6 c a' p, fun y v => z _ (by
        have mLeN := subMembershipInclusion (isClosedIffTop.1 cl.1).1 v
        obtain ⟨δ, d, w, toSubmoduleInProof_3, rfl⟩ := v
        obtain ⟨q, e⟩ := r2 _ (inv_mem d)
        refine ⟨_, ⟨q, rfl⟩, a'.2 _ mLeN, ?_⟩
        rw [mulVec_mulVec, mul_nonsing_inv _ a.1.1, one_mulVec]
        exact ⟨mLeN, cl.2.le ⟨_, inv_mem e, w, toSubmoduleInProof_3, (arithmeticActionIdentity _ _ _).symm.trans (congrArg (arithmeticAction · w) (by group))⟩⟩)⟩
      beta_reduce at this
      rwa [mulVec_mulVec, nonsing_inv_mul _ a.1.1, one_mulVec] at this
  exact ⟨r q, r1 q, fun x u => (s u).2.2⟩
omit c

theorem isBoundedAtImInftyGtModularForm (ch : MonodromyFramework.BasisDifferentiableCondition) (boundedDegreePolynomial : SubringBaseCondition) (subringInProof_18 : CharZeroFamCondition_2) (al : CharZeroFamCondition) (fpImpl : TorCondition) (xEqZero : H.EqZeroOfAbsDerivLeMulAbsSelfOfEqTheory.BaseConditionClosedCondition) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition)
    (fkImpl : F.IsCompactRelBoundCondition) (valuationLePow : GaloisActionOnPoints.ExistsPowMemOfRelIndexNeZeroNeOrEqTheory.AnalyticOnNhdMetricCondition) (ta : PrimeCoprimeCondition_2) (bu : NormedFieldSubmonoidCondition) (id : ContainsSpecialLinearCardCondition) : NatAbsCondition_2 := by
  intro D l _ M ε s M3Impl cp d pl y j W ge mvPolynomialInProof_9 my toExtInProof
  obtain ⟨c, -⟩ := ch D
  have M0 : 0 < M := by omega
  have inlInr_2 : ∀ i, 0 < M * l ^ i := fun i => mul_pos M0 (pow_pos (Fact.out : l.Prime).pos i)
  have onePoint_2 := d.trans (mul_dvd_mul_left M (dvd_pow_self l j.succ_ne_zero))
  obtain ⟨_, θ, 𝒯, hB⟩ := boundedDegreePolynomial D _ (inlInr_2 _) onePoint_2
  obtain ⟨K, G⟩ := existsSubMembership hB
  have subringInProof_18 := subringInProof_18 D _ _ θ 𝒯 (inlInr_2 _) onePoint_2 hB
  have cW := impSubset mvPolynomialInProof_9.1
  have hFibIdentity := (isClosedIffTop.1 cW.1).1
  have up : ∀ Y, SiegelModularVarieties.F.ClosedImpl D.X (isHomogeneousIdentity θ) Y → SiegelModularVarieties.F.ClosedImpl D.X {f | ∃ k, D.subringInProof_4 (M * l ^ (j + 1)) k f} Y := fun Y =>
    Exists.imp fun T => And.imp_left fun a f m => by
      obtain ⟨k, P, p, -, rfl⟩ := a m
      exact ⟨_, starRingEndEqPadicAlgCl G.grImpl G.minpolyIdentity.2.2 p⟩
  have hW : SiegelModularVarieties.F.Subvariety D.X (isHomogeneousIdentity θ) W := ⟨(subringInProof_18 W).2 cW, mvPolynomialInProof_9.2.1, fun Y Z p q => mvPolynomialInProof_9.2.2 Y Z (up Y p) (up Z q)⟩
  have evalEqFderiv : ∀ h ∈ isHomogeneousIdentity θ, (∃ y ∈ W, h y ≠ 0) → ∀ Z, SiegelModularVarieties.F.ClosedImpl D.X (isHomogeneousIdentity θ) Z → (∀ y ∈ W, h y ≠ 0 → y ∈ Z) → W ⊆ Z :=
    fun h p ⟨y, q, r⟩ Z u v => (hW.2.2 Z {x ∈ D.X | ∀ f ∈ ({h} : Set _), f x = 0} u ⟨_, Set.singleton_subset_iff.2 p, rfl⟩
      fun x m => (ne_or_eq (h x) 0).imp (v x m) fun k => ⟨hFibIdentity m, fun f e => e ▸ k⟩).resolve_right fun k => r ((k q).2 h rfl)
  have om : ∀ {B T : Set (MatrixMvPolynomialCondition D.n ℝ)} {N}, B ⊆ T → fixedFieldMemIcc (D.subMembership N) B ⊆ fixedFieldMemIcc (D.subMembership N) T := fun e x ⟨γ, p, y, q, r⟩ => ⟨γ, p, y, e q, r⟩
  have step : ∀ B b, D.MvPolynomialEvalCondition_6 B → b ∈ B → B ⊆ W → ∀ α : FlipCondition D.n ℚ, (∃ j' W', submoduleInProof_32 D (M * l ^ (j + 1 + j')) W' ∧
      fixedFieldMemIcc (D.subMembership (M * l ^ (j + 1))) W' = W ∧ valuationStrictBound D α '' W' ⊆ W) → ∃ γ ∈ D.subMembership (M * l ^ (j + 1)), ∀ x ∈ B, valuationStrictBound D (α * algebraMapIffMul γ) x ∈ W :=
    fun B b ir m le α ⟨j', W', p, q, r⟩ => (arithmeticActionMembership_16 cn c (inlInr_2 _) ir m (le.trans hFibIdentity) (comapIdentity_6 subsemiringDep_6) (impSubset p.1) fun x u =>
      Set.mem_of_eq_of_mem (nIdentity_2 x) (yMemProveClosedDistanceConstraints (hFibIdentity (le u)) (q.ge (le u)))).imp fun γ e => ⟨e.1, fun x u =>
        r ⟨_, e.2 x u, by rw [mulIdentity_18, arithmeticActionIdentity_13, show matrixInProof_4 1 *ᵥ x = x from nIdentity_2 x]⟩⟩
  obtain ⟨B, h, U, b1Impl, b2Impl, b3Impl, b4Impl, ir, phiInProof, Γ, -, 𝓡, st, idealSpan, cardIdentityEqZero⟩ := xEqZero D _ _ θ 𝒯 (inlInr_2 _) onePoint_2 hB W hW
  obtain ⟨-, -, b, submoduleInProof_8, -⟩ := b4Impl _ b3Impl.choose_spec.1 b3Impl.choose_spec.2
  obtain ⟨t, sub, lc⟩ := phiInProof b submoduleInProof_8
  have mvPolynomialBound_3 := b1Impl.trans hFibIdentity
  have least : ∀ U' y', B ⊆ D.submoduleSubmodule U' y' → D.submoduleSubmodule U b ⊆ D.submoduleSubmodule U' y' := fun U' y' le x m => ⟨m.1, by_contra fun n => by
    obtain ⟨φ, p, q⟩ := Submodule.exists_le_ker_of_notMem n
    obtain ⟨z, u, e⟩ := H.EqZeroOfAbsDerivLeMulAbsSelfOfEqTheory.xEqExp dimInProof_3 t.1 m
    have := cardIdentityEqZero (fun x => (φ (x - y') : ℝ)) (Set.mem_of_eq_of_mem (funext fun x => by
        rw [LinearMap.pi_apply_eq_sum_univ]; simp [comapIdentity]) (sum_mem fun i (_ : i ∈ Finset.univ) => mul_mem (sub_mem (idealSpan i)
      (𝓡.algebraMap_mem (y' i))) (𝓡.algebraMap_mem (φ fun j => if i = j then 1 else 0 : ℝ)))) b
      (fun γ v => ofReal_eq_zero.2 (q (le (st γ v b submoduleInProof_8)).2)) b submoduleInProof_8 z u 1 (one_mem _)
    rw [arithmeticActionEqEval, ← e] at this
    exact p (ofReal_eq_zero.1 this)⟩
  have one : ∀ α U' y', D.subsemiringDep D α → D.SubSubmoduleCondition U' y' → (∀ x ∈ B, valuationStrictBound D α x ∈ fixedFieldMemIcc (D.subMembership (M * l ^ (j + 1))) (D.submoduleSubmodule U' y')) →
      ∃ γ ∈ D.subMembership (M * l ^ (j + 1)), D.submoduleSubmodule U b ⊆ valuationStrictBound D (algebraMapIffMul γ * α)⁻¹ '' D.submoduleSubmodule U' y' ∧ U ≤ U'.map (algebraMapIffMul γ * α)⁻¹.mulVecLin :=
    fun α U' y' i n e => by
    obtain ⟨_, ⟨_, ⟨-, γ, u, rfl⟩, rfl⟩, le⟩ := comapEqValuation ir submoduleInProof_8 mvPolynomialBound_3 ((((fkImpl D U' y' n).1 _ Set.inter_subset_right
      ((isCompact_closedBall (valuationStrictBound D α b) 1).inter_right (lieInProof_3 _ _ _ D.mem).2.2.2.1)).subset (Set.sep_subset _ fun Y =>
        ∃ γ ∈ D.subMembership (M * l ^ (j + 1)), Y = arithmeticAction γ '' D.submoduleSubmodule U' y')).image fun Y => {x ∈ D.X | matrixInProof_4 α *ᵥ x ∈ Y}) (by
      rintro _ ⟨_, ⟨-, γ, u, rfl⟩, rfl⟩
      obtain ⟨_, p, q⟩ := mapDomainEqDegree u n
      exact closedMembership_2 c (comapIdentity_6 i) (q ▸ closedSubmoduleSubmodule cn c addBound_3 p)) fun f p z => lc f p.1 (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((continuous_const.matrix_mulVec continuous_id :
        Continuous (valuationStrictBound D α)).continuousAt.preimage_mem_nhds (closedBall_mem_nhds (valuationStrictBound D α b) one_pos))] with x p q
      obtain ⟨γ, u, w, toSubmoduleInProof_3, r⟩ := e x p
      exact z x ⟨_, ⟨_, ⟨⟨⟨γ, (((canonicalHeights D _).1 γ).1 u).1, rfl⟩, _, ⟨w, toSubmoduleInProof_3, r.symm⟩, q, subsemiringDepMemOfEqOfMemMem i (mvPolynomialBound_3 p)⟩, γ, u, rfl⟩, rfl⟩,
        mvPolynomialBound_3 p, w, toSubmoduleInProof_3, r.symm⟩)
    have i' := subsemiringDep_2 (subsemiringDep_4 (inv_mem u)) i
    obtain ⟨p, q, -⟩ := injMatrix D D _ U' y' (subsemiringDep_3 i') n
    have k := least _ _ fun x v => q.le (let ⟨w, toSubmoduleInProof_3, r⟩ := (le v).2; ⟨w, toSubmoduleInProof_3, show valuationStrictBound D _ w = x by
      rw [← arithmeticActionIdentity_2 γ w, r, ← arithmeticActionIdentity_13, show matrixInProof_4 α *ᵥ x = valuationStrictBound D α x from rfl, ← mulIdentity_18, ← mulIdentity_18, mul_assoc,
        nonsing_inv_mul _ (isUnitDet_4 i'), nIdentity_2]⟩)
    exact ⟨γ⁻¹, inv_mem u, k.trans q.ge, ((dimInProof_2 D U b).2 t).2.2 _ _ p k⟩
  by_cases top : U = ⊤
  · obtain ⟨B₁, h₁, U₁, c1, c2, c3Impl, ofNatCond, hInlInrOnePoint, dvdRflAlg, finsuppAntidiagIffDegree⟩ := fpImpl D _ _ θ 𝒯 (inlInr_2 _) onePoint_2 hB W hW
    obtain ⟨-, -, b₁, m₁, -⟩ := ofNatCond _ c3Impl.choose_spec.1 c3Impl.choose_spec.2
    obtain ⟨γ, u, -, le⟩ := one 1 U₁ b₁ subsemiringDep_6 (dvdRflAlg _ m₁).1.1 fun x v => Set.mem_of_eq_of_mem (nIdentity_2 x) (evalEqFderiv _ c2 c3Impl _
      (al D _ _ θ 𝒯 (inlInr_2 _) onePoint_2 hB _ _ (dvdRflAlg _ m₁).1.1).1.1 (fun y p q => om (dvdRflAlg _ m₁).2 (ofNatCond y p q)) (b1Impl v))
    obtain rfl := (uEqTop (subsemiringDep_3 (subsemiringDep_2 (subsemiringDep_4 u) subsemiringDep_6))).2 (top_unique (top.ge.trans le))
    obtain ⟨j₀, dp⟩ := subMembershipInclusion_2 (B := B₁) cp M0 onePoint_2 fun x => by
      obtain ⟨m, a, γ, p, e⟩ := finsuppAntidiagIffDegree x trivial
      rw [e]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ i, p i, rfl⟩)
    have x1 := c1.trans hFibIdentity
    have cl := proveClosedDistanceConstraintsSub cn c (N := M * l ^ (j + 1 + j₀)) x1
    have s1 : ∀ x ∈ B₁, x ∈ proveClosedDistanceConstraints (fixedFieldMemIcc (D.subMembership (M * l ^ (j + 1 + j₀))) B₁) := fun x v => yMemProveClosedDistanceConstraints (x1 v) (xMembership v)
    refine lamImp_2 (lamInProof_45 valuationLePow ta bu id s M0 cp (onePoint_2.trans (mul_dvd_mul_left M (pow_dvd_pow l (Nat.le_add_right _ _)))) cl
      ⟨_, s1 _ m₁⟩ fun e => toExtInProof (hFibIdentity.antisymm (e.ge.trans (algebraicClosureBound cW.1 ((dp _).trans ((om c1).trans cW.2.le)))))) fun α m => ?_
    obtain ⟨γ, u, e⟩ := step B₁ b₁ hInlInrOnePoint m₁ c1 α m.2
    obtain ⟨γ', u', e'⟩ := arithmeticActionMembership_16 cn c (inlInr_2 _) hInlInrOnePoint m₁ x1 (comapIdentity_6 (subsemiringDep_2 (subsemiringDep_8 m.1.1) (subsemiringDep_4 u))) cl fun x v => evalEqFderiv _ c2 c3Impl _
      ((subringInProof_18 _).2 (proveClosedDistanceConstraintsSub cn c (isClosedIffTop.1 cl.1).1)) (fun y p q => yMemProveClosedDistanceConstraints (hFibIdentity p) (om s1 (ofNatCond y p q))) (e x v)
    have un := mulMemSubfield u' u m.1.1
    replace e' : ∀ x ∈ B₁, valuationStrictBound D (algebraMapIffMul γ' * α * algebraMapIffMul γ) x ∈ proveClosedDistanceConstraints (fixedFieldMemIcc (D.subMembership (M * l ^ (j + 1 + j₀))) B₁) := fun x v => by
      rw [mul_assoc, mulIdentity_18, arithmeticActionIdentity_13]; exact e' x v
    refine ⟨γ', γ, un, Set.image_subset_iff.2 fun x v => proveClosedDistanceConstraints_4 c (comapIdentity_6 (subsemiringDep_8 un)) (fun y p => ?_) v⟩
    generalize algebraMapIffMul γ' * α * algebraMapIffMul γ = β at un e'
    obtain ⟨i, hi⟩ := (evalEqZero_8 (l := l) (‖idealEqFinrank ℚ_[l] β‖ * ‖idealEqFinrank ℚ_[l] β⁻¹‖) (pow_pos (tendstoGtAtTop (l := l)) (j + 1 + j₀))).exists
    obtain ⟨δ, o, w, toSubmoduleInProof_3, rfl⟩ := dp i p
    have uβ := isUnitDet_4 (subsemiringDep_8 un)
    obtain ⟨δ', o', e1⟩ := canonicalHeights_37 cp (mulIdentity_96 (mulIdentity_96 un (show algebraMapIffMul δ ∈ subfieldInProof_2 D l M from subfieldMembership (Fact.out : l.Prime).pos
        (AdelicGaloisAction.subMembershipLePow (dvd_mul_right _ _) o))) (arithmeticActionEqPow un)) (j := j + 1 + j₀) (by
      rw [show idealEqFinrank ℚ_[l] (β * algebraMapIffMul δ * β⁻¹) - 1 = idealEqFinrank ℚ_[l] β * ((idealEqFinrank ℚ_[l] (algebraMapIffMul δ) - 1) * idealEqFinrank ℚ_[l] β⁻¹) by
        rw [sub_mul, mul_sub, one_mul, ← map_mul _ β β⁻¹, mul_nonsing_inv _ uβ, map_one, map_mul, map_mul, mul_assoc]]
      exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        (normBoundInProof_230 o).1 (norm_nonneg _))) (norm_nonneg _)).trans ((mul_left_comm _ _ _).trans_le hi.le)))
    exact cl.2.le ⟨δ', o', _, e' w toSubmoduleInProof_3, show valuationStrictBound D β _ = _ by
      rw [← arithmeticActionIdentity_13, ← arithmeticActionIdentity_13, ← mulIdentity_18, ← mulIdentity_18, e1, nonsing_inv_mul_cancel_right _ _ uβ]⟩
  have hAsIdealIdentity := evalEqFderiv _ b2Impl b3Impl _ (al D _ _ θ 𝒯 (inlInr_2 _) onePoint_2 hB _ _ t.1).1.1 fun y p q => om sub (b4Impl y p q)
  obtain ⟨γ₀, u₀, y₀, m₀, rfl⟩ := hAsIdealIdentity my
  replace ge := generalPosition_17 pl u₀ m₀.1 ge
  have key : ∀ α ∈ subfieldCanonicalHeights D M ε, (∃ j' W', submoduleInProof_32 D (M * l ^ (j + 1 + j')) W' ∧ fixedFieldMemIcc (D.subMembership (M * l ^ (j + 1))) W' = W ∧
      valuationStrictBound D α '' W' ⊆ W) → ∃ γ' γ, algebraMapIffMul γ' * α * algebraMapIffMul γ ∈ subfieldCanonicalHeights D M ε ∧ valuationStrictBound D (algebraMapIffMul γ' * α * algebraMapIffMul γ) y₀ ∈ D.submoduleSubmodule U b ∧
        U.map (algebraMapIffMul γ' * α * algebraMapIffMul γ).mulVecLin = U := fun α m a => by
    obtain ⟨γ, u, e⟩ := step B b ir submoduleInProof_8 b1Impl α a
    obtain ⟨γ', u', p, q⟩ := one _ U b (subsemiringDep_2 (subsemiringDep_8 m.1) (subsemiringDep_4 u)) t.1 fun x v => hAsIdealIdentity (e x v)
    have i := subsemiringDep_8 (mulMemSubfield u' u m.1)
    rw [← mul_assoc] at p q
    obtain ⟨w, toSubmoduleInProof_3, e⟩ := p m₀
    exact ⟨γ', γ, mulMembership_56 pl u' u m, by rwa [← e, ← mulIdentity_18, mul_nonsing_inv _ (isUnitDet_4 i), nIdentity_2],
      (congrArg _ (Submodule.eq_of_le_of_finrank_le q (Submodule.finrank_map_le _ _))).trans (mulVecLinIdentity_5 i U).1⟩
  by_cases bot : U = ⊥
  · have e : ∀ x ∈ D.submoduleSubmodule U b, x = b := fun x v => sub_eq_zero.1 ((L.submoduleIff (W := ⊥)).2 (fun a p => by
      rw [show a = 0 from bot.le p]; exact funext fun _ => Rat.cast_zero) v.2)
    exact lamImp_2 ge.2.1 fun α m => (key α m.1 m.2).imp fun _ => Exists.imp fun _ a => ⟨a.1, (e _ a.2.1).trans (e _ m₀).symm⟩
  · exact lamImp_2 (ge.2.2 U (((dimInProof_2 D U b).2 t).1 _ m₀) bot top) fun α m => (key α m.1 m.2).imp fun _ =>
      Exists.imp fun _ a => ⟨a.1, a.2.2⟩

end PureShimura.SpecialClosureComplexity.BallDifferentiableOnCondition

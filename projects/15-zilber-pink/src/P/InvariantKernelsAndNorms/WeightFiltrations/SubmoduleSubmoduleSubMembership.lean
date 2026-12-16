import P.PureShimuraVarieties.GaloisActionOnPoints.EvalEqProdRootsGrw
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord
import P.InvariantKernelsAndNorms.WeightFiltrations.SubMembershipArithmeticAction

set_option autoImplicit false
noncomputable section
namespace PureShimura.AutomorphicForms.Y
open Matrix Complex Filter Topology Metric
open PureShimura.N (IsUnitCondition ComapIdentitySubmoduleCondition SubfieldCountableCondition)
open PureShimura.N.AddEqOfEqSubTransposePowTheory (mulAssocMulNonsingInvCancelLeft)
open PureShimura.AutomorphicForms.P (mvPolynomialEqSum mulEqArithmeticAction)
open PureShimura.L (idealIdentity idealIdentityIdentity idealIdentityIdentity_2 idealIdentityIdentity_5)
variable {D : Dt} {γ : memPts D.n}

theorem arithmeticActionIdentity_4 (γ δ : memPts D.n) (x : MatrixMvPolynomialCondition D.n ℝ) : arithmeticAction γ (arithmeticAction δ x) = arithmeticAction (γ * δ) x :=
  (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ x) (idealIdentityIdentity_2 γ δ).symm)
theorem arithmeticActionEqX_3 (x : MatrixMvPolynomialCondition D.n ℝ) : arithmeticAction 1 x = x := (congrArg (· *ᵥ x) L.idealIdentityEqOne).trans (one_mulVec x)
theorem arithmeticActionMembership_3 (h : ArithmeticActionCondition_2 D.L D.y₀ γ) {x : MatrixMvPolynomialCondition D.n ℝ} (hx : x ∈ D.X) : arithmeticAction γ x ∈ D.X := h.2.subset ⟨x, hx, rfl⟩
theorem mulIdentity_1051 (h : ArithmeticActionCondition_2 D.L D.y₀ γ) (Z : MatrixMvPolynomialCondition D.n ℂ) : D.e2 (adjoinEqA D γ *ᵥ Z) * adjoinEqA D γ = adjoinEqA D γ * D.e2 Z := by
  have e : ad D.L ℂ (adjoinEqA D γ *ᵥ Z) * adjoinEqA D γ = adjoinEqA D γ * ad D.L ℂ Z := ((mulEqArithmeticAction h).1.2 Z).symm
  rw [Dt.e2, Dt.e2, add_mul, add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, sq, sq, mul_assoc, e, ← mul_assoc,
    e, one_mul, mul_one, mul_assoc]
theorem sumEqIdealIdentity (R : Type) [CommRing R] (γ : memPts D.n) {m : ℕ} (N : Fin m → MatrixMvPolynomialCondition D.n ℤ) (z : Fin m → R) :
    (∑ j, z j • fun i => ((γ.1 *ᵥ N j) i : R)) = idealIdentity R γ *ᵥ ∑ j, z j • fun i => (N j i : R) := by
  rw [mulVec_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [mulVec_smul]; congr 1; exact funext fun i => RingHom.map_mulVec (Int.castRingHom R) γ.1 (N j) i
theorem subringExtSubring (auImpl : SubfieldCountableCondition) (h : ArithmeticActionCondition_2 D.L D.y₀ γ) (a : D.IsCompactIndLinearIndependentYData) (z : Fin a.m → ℂ) {x y : MatrixMvPolynomialCondition D.n ℝ} (hx : x ∈ D.X)
    (t : D.subringInProof_7 (a.subringExt z) x y) : IsUnitCondition D (D.e2 (adjoinEqA D γ *ᵥ a.subringExt z)) ∧ D.subringInProof_7 (adjoinEqA D γ *ᵥ a.subringExt z) (arithmeticAction γ x) (arithmeticAction γ y) := by
  have a1 : IsUnitCondition D (D.e2 (adjoinEqA D γ *ᵥ a.subringExt z)) := by
    rw [← mul_nonsing_inv_cancel_right (adjoinEqA D γ) (D.e2 _) (mulEqArithmeticAction h).1.1, mulIdentity_1051 h]
    exact mulAssocMulNonsingInvCancelLeft (mulAssocMulNonsingInvCancelLeft (mulEqArithmeticAction h).1 (subringExt_2 auImpl a z)) (N.AddEqOfEqSubTransposePowTheory.mulEqLie (mulEqArithmeticAction h).1 (mul_nonsing_inv _ (mulEqArithmeticAction h).1.1))
  exact ⟨a1, (mulIdentity_6 auImpl hx (mulEqArithmeticAction h).1 ((mulEqArithmeticAction h).2.2 x hx) a1).2
    (mulIdentity_1051 h _ ▸ (mulIdentity_6 auImpl hx (subringExt_2 auImpl a z) t (mulEqArithmeticAction h).1).1 ((mulEqArithmeticAction h).2.2 y t.1))⟩
theorem applySymmApplyUnfoldEq (auImpl : SubfieldCountableCondition) (h : ArithmeticActionCondition_2 D.L D.y₀ γ) (a : D.IsCompactIndLinearIndependentYData) {z : Fin a.m → ℂ} (hz : ∀ j, 0 ≤ (z j).im)
    {x y : MatrixMvPolynomialCondition D.n ℝ} (hx : x ∈ D.X) (t : D.subringInProof_7 (adjoinEqA D γ *ᵥ a.subringExt z) (arithmeticAction γ x) y) : ∃ y', D.subringInProof_7 (a.subringExt z) x y' ∧ y = arithmeticAction γ y' :=
  (a.pos z hz x hx).imp fun _ t' => ⟨t', (trdegIdentity auImpl (arithmeticActionMembership_3 h hx) (subringExtSubring auImpl h a z hx t').1 t).symm.trans
    (trdegIdentity auImpl (arithmeticActionMembership_3 h hx) (subringExtSubring auImpl h a z hx t').1 (subringExtSubring auImpl h a z hx t').2)⟩
def arithmeticActionImage (auImpl : SubfieldCountableCondition) (h : ArithmeticActionCondition_2 D.L D.y₀ γ) (a : D.IsCompactIndLinearIndependentYData) : D.IsCompactIndLinearIndependentYData where
  m := a.m
  N j := γ.1 *ᵥ a.N j
  K := arithmeticAction γ '' a.K
  existsValuationSubringAlgebraMap := ⟨a.existsValuationSubringAlgebraMap.1.image (continuous_const.matrix_mulVec continuous_id), Set.image_subset_iff.2 fun _ m => arithmeticActionMembership_3 h (a.existsValuationSubringAlgebraMap.2 m)⟩
  ind := a.ind.map' γ.1.mulVecLin (LinearMap.ker_eq_bot.2 (mulVec_injective_of_isUnit γ.isUnit))
  mvPolynomialNeAeval i j k := ⟨by rw [mulVec_mulVec, ← h.1, ← mulVec_mulVec, (a.mvPolynomialNeAeval i j k).1, mulVec_zero], γ.isUnit.mul_right_cancel (by
    rw [mul_assoc, ← h.1, ← mul_assoc, mul_assoc _ _ γ.1, ← h.1, ← mul_assoc, ← h.1, mul_assoc γ.1, mul_assoc γ.1,
      (a.mvPolynomialNeAeval i j k).2, mul_zero, zero_mul])⟩
  pos z hz x hx := by
    obtain ⟨x', m, rfl⟩ := h.2.superset hx
    obtain ⟨y, t⟩ := a.pos z hz x' m
    exact ⟨_, by rw [sumEqIdealIdentity]; exact (subringExtSubring auImpl h a z m t).2⟩
  valuationLePow := by
    obtain ⟨B, hB⟩ := a.valuationLePow
    refine ⟨‖LinearMap.toContinuousLinearMap (idealIdentity ℝ γ).mulVecLin‖ * B, ?_⟩
    rintro t ht _ ⟨x, hx, rfl⟩ y tr
    rw [sumEqIdealIdentity] at tr ⊢
    obtain ⟨y, t', rfl⟩ := applySymmApplyUnfoldEq auImpl h a (z := fun j => I * t j) (fun j => by simpa using ht j) (a.existsValuationSubringAlgebraMap.2 hx) tr
    exact (congrArg _ (mulVec_add _ _ _).symm).trans_le (((LinearMap.toContinuousLinearMap (idealIdentity ℝ γ).mulVecLin).le_opNorm
      _).trans (mul_le_mul_of_nonneg_left (hB t ht x hx y t') (norm_nonneg _)))
theorem subringExtIdentity (auImpl : SubfieldCountableCondition) (h : ArithmeticActionCondition_2 D.L D.y₀ γ) (a : D.IsCompactIndLinearIndependentYData) (z : Fin a.m → ℂ) :
    (arithmeticActionImage auImpl h a).subringExt z = adjoinEqA D γ *ᵥ a.subringExt z := sumEqIdealIdentity ℂ γ a.N z
theorem idealInProof_40 (auImpl : SubfieldCountableCondition) (cn : BasisAevalIdentityCondition) (subringInProof_501 : SubalgebraCastGtCondition) (h : ArithmeticActionCondition_2 D.L D.y₀ γ) (h' : ArithmeticActionCondition_2 D.L D.y₀ γ⁻¹) {a : D.IsCompactIndLinearIndependentYData} {k f}
    (l : SubmoduleCondition a k f) : SubmoduleCondition (arithmeticActionImage auImpl h a) k (idealInProof D γ⁻¹ k f) := by
  obtain ⟨ε, ε0, l⟩ := l
  obtain ⟨-, C, c, hC⟩ := (subringInProof_501 D).2.1 (adjoinEqA D γ⁻¹)
  obtain ⟨R, hR⟩ := (arithmeticActionImage auImpl h a).existsValuationSubringAlgebraMap.1.isBounded.exists_norm_le
  refine ⟨ε / ((|C| + 1) * (1 + |R|) ^ c) ^ k, by positivity, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ z y hz t
  have b : ‖D.castGt (adjoinEqA D γ⁻¹) (arithmeticAction γ x)‖ ≤ (|C| + 1) * (1 + |R|) ^ c := (hC _ (arithmeticActionMembership_3 h (a.existsValuationSubringAlgebraMap.2 hx))).trans (by
    gcongr
    exacts [(le_abs_self C).trans (le_add_of_nonneg_right zero_le_one), (hR _ ⟨x, hx, rfl⟩).trans (le_abs_self R)])
  have c1 := ((cn D).1 _ (subringExt_2 auImpl _ z) _ (arithmeticActionMembership_3 h (a.existsValuationSubringAlgebraMap.2 hx)) y t).2.1 (adjoinEqA D γ⁻¹)
  have c2 := ((cn D).1 _ (mulEqArithmeticAction h').1 _ (arithmeticActionMembership_3 h (a.existsValuationSubringAlgebraMap.2 hx)) _ ((mulEqArithmeticAction h').2.2 _ (arithmeticActionMembership_3 h (a.existsValuationSubringAlgebraMap.2 hx)))).2.1
    (D.e2 (a.subringExt z))
  have n0 := norm_pos_iff.2 ((cn D).1 _ (mulEqArithmeticAction h').1 _ t.1 _ ((mulEqArithmeticAction h').2.2 _ t.1)).1
  rw [subringExtIdentity auImpl h a z] at t c1 ⊢
  obtain ⟨y, t', rfl⟩ := applySymmApplyUnfoldEq auImpl h a hz (a.existsValuationSubringAlgebraMap.2 hx) t
  rw [← mulIdentity_1051 h', mulVec_mulVec, show adjoinEqA D γ⁻¹ * adjoinEqA D γ = 1 from (idealIdentityIdentity γ).2, one_mulVec, c2, arithmeticActionIdentity_4, inv_mul_cancel,
    arithmeticActionEqX_3] at c1
  rw [idealInProof, arithmeticActionIdentity_4, inv_mul_cancel, arithmeticActionEqX_3, norm_div, norm_pow, le_div_iff₀ (pow_pos n0 k), mul_assoc, ← mul_pow,
    ← norm_mul, mul_comm (D.castGt _ _), ← c1, norm_mul, mul_pow ‖_‖, div_mul_eq_mul_div, div_le_iff₀ (by positivity), ← mul_assoc]
  exact mul_le_mul (l x hx z y hz t') (pow_le_pow_left₀ (norm_nonneg _) b k) (pow_nonneg (norm_nonneg _) k)
    (norm_nonneg _)

def SubmoduleSubmoduleSubMembership : Prop := ∀ (D : Dt) (M : ℕ) U y, 0 < M → D.SubSubmoduleCondition U y → ∃ 𝒞 : Set D.IsCompactIndLinearIndependentYData, 𝒞.Finite ∧
  (∀ x ∈ D.submoduleSubmodule U y, ∃ γ ∈ D.subMembership M, ∃ a ∈ 𝒞, arithmeticAction γ x ∈ a.set) ∧
  ∀ a ∈ 𝒞, a.K ⊆ D.submoduleSubmodule U y ∧ (∀ j, zeroLocusGt (a.N j) ∈ U) ∧ ∃ k f, 0 < k ∧ D.subringInProof_4 M k f ∧ SubmoduleCondition a k f
theorem redSubMembership (red : SubmoduleIsHomogeneousCondition) (auImpl : SubfieldCountableCondition) (lv : F.CanonicalHeightsImpl) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (submoduleInProof_37 : F.RelBoundSubmoduleSubmoduleCondition) (cn : BasisAevalIdentityCondition) (subringInProof_501 : SubalgebraCastGtCondition) (bp : SubmoduleSubmoduleSubringCondition) : SubmoduleSubmoduleSubMembership := by
  intro D M U y M0 h
  obtain ⟨c, PP, c0, red⟩ := red D
  have ia := fun γ : D.subMembership 3 => (((lv D 3).1 γ.1).1 γ.2).1
  have ib := fun γ (g : γ ∈ D.subMembership 3) => (((lv D 3).1 γ⁻¹).1 (inv_mem g)).1
  have q : ∀ γ : memPts D.n, (matrixInProof_4 (algebraMapIffMul γ)).mulVec = arithmeticAction γ := fun γ => by
    rw [show matrixInProof_4 (algebraMapIffMul γ) = idealIdentity ℝ γ by ext; simp [matrixInProof_4, algebraMapIffMul]]; rfl
  have mapDomainEqDegree := fun γ : D.subMembership 3 => mulVecLinArithmeticAction D D _ U y ((lv D 3).2 _ (ia γ)) h
  choose 𝒞 f1 f2 f3Impl using fun p : memPts D.n × D.subMembership 3 => bp D M p.1 c _ _ M0 c0 (mapDomainEqDegree p.2).1
  have : NeZero M := ⟨M0.ne'⟩
  obtain ⟨T, T1, T2Impl, SpanBoundArithmeticActionCondition⟩ := Set.Finite.exists_subset_finite_image_eq
    (s := {p : memPts D.n × D.subMembership 3 | p.1 ∈ PP ∧ (arithmeticAction p.2.1 '' D.submoduleSubmodule U y ∩ {x | D.KillingFormToSubmoduleCondition p.1 c x}).Nonempty})
    (f := fun p => (p.1, arithmeticAction p.2.1 '' D.submoduleSubmodule U y, idealIdentity (ZMod M) p.2.1)) ((PP.finite_toSet.prod ((PP.finite_toSet.biUnion
      fun P _ => submoduleInProof_37 D P c U y c0 h).prod Set.finite_univ)).subset (Set.image_subset_iff.2 fun p m =>
        ⟨m.1, Set.mem_biUnion m.1 ⟨⟨_, ia p.2, rfl⟩, m.2⟩, trivial⟩)) subset_rfl
  refine ⟨⋃ p ∈ T, arithmeticActionImage auImpl (ib _ p.2.2) '' 𝒞 p, T2Impl.biUnion fun p _ => (f1 p).image _, fun x hx => ?_, fun a m => ?_⟩
  · obtain ⟨γ, g, P, hP, r⟩ := red x hx.1
    obtain ⟨p, hp, e⟩ := SpanBoundArithmeticActionCondition.ge ⟨(P, ⟨γ, g⟩), ⟨hP, _, ⟨x, hx, rfl⟩, r⟩, rfl⟩
    obtain ⟨rfl, e1, e2⟩ : p.1 = P ∧ arithmeticAction p.2.1 '' D.submoduleSubmodule U y = arithmeticAction γ '' D.submoduleSubmodule U y ∧ idealIdentity (ZMod M) p.2.1 = idealIdentity (ZMod M) γ := by
      simpa only [Prod.mk.injEq] using e
    obtain ⟨a, ha, t, t0, x', m, tr⟩ := f2 p (arithmeticAction γ x) (by rw [← (mapDomainEqDegree p.2).2.1, q, e1]; exact ⟨x, hx, rfl⟩) r
    refine ⟨p.2.1⁻¹ * γ, ((lv D M).1 _).2 ⟨ia ⟨_, mul_mem (inv_mem p.2.2) g⟩, fun i j =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_⟩, _,
      Set.mem_biUnion hp ⟨a, ha, rfl⟩, t, t0, _, ⟨x', m, rfl⟩, ?_⟩
    · have := idealIdentityIdentity_2 (R := ZMod M) p.2.1⁻¹ γ
      rw [← e2, (idealIdentityIdentity _).2, ← L.idealIdentityEqOne] at this
      rw [Matrix.sub_apply, Int.cast_sub]; exact sub_eq_zero.2 (congrFun (congrFun this i) j)
    · rw [← arithmeticActionIdentity_4]
      exact (congrArg (D.subringInProof_7 · _ _) (subringExtIdentity auImpl (ib _ p.2.2) a _)).mpr (subringExtSubring auImpl (ib _ p.2.2) a _ (a.existsValuationSubringAlgebraMap.2 m) tr).2
  · obtain ⟨p, -, a, ha, rfl⟩ := Set.mem_iUnion₂.1 m
    obtain ⟨b1Impl, b2Impl, k, f, mvPolynomialInProof, hf, l⟩ := f3Impl p a ha
    refine ⟨?_, fun j => ?_, k, _, mvPolynomialInProof, ((subringInProof_501 D).2.2 _ k f (ib _ (inv_mem p.2.2))).2.1 M hf,
      idealInProof_40 auImpl cn subringInProof_501 _ (ib _ (inv_mem p.2.2)) l⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨x', hx', rfl⟩ := (mapDomainEqDegree p.2).2.1.ge (b1Impl hx)
      rwa [q, arithmeticActionIdentity_4, inv_mul_cancel, arithmeticActionEqX_3]
    · obtain ⟨x, hx, e⟩ := b2Impl j
      have : zeroLocusGt ((arithmeticActionImage auImpl (ib _ p.2.2) a).N j) = idealIdentity ℚ p.2.1⁻¹ *ᵥ zeroLocusGt (a.N j) :=
        funext fun i => RingHom.map_mulVec (Int.castRingHom ℚ) _ (a.N j) i
      rwa [this, ← e, show (algebraMapIffMul p.2.1).mulVecLin x = idealIdentity ℚ p.2.1 *ᵥ x from rfl, mulVec_mulVec, (idealIdentityIdentity _).2, one_mulVec]
theorem inlBoth (h : SubmoduleSubmoduleSubMembership) : IntermediateFieldAdjoinCondition.SubMembershipArithmeticAction := fun D M M0 _ => by
  obtain ⟨𝒞, a, b, c⟩ := h D M ⊤ D.y₀ M0 ⟨mvPolynomialEqSum, fun _ _ _ _ => trivial, fun _ _ => L.yMemSubmodule⟩
  exact ⟨𝒞, a, fun y hy => b y ⟨hy, L.yMemSubmodule⟩, fun x hx => (c x hx).2.2⟩

end PureShimura.AutomorphicForms.Y

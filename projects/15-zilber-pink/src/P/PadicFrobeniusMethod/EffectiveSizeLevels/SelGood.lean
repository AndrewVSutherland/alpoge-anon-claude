import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.MapInvRfl
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MatrixSubringCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MvPolynomialTopCondition4
import P.PadicFrobeniusMethod.EffectiveSizeLevels.TopMatrixCondition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius
open Matrix Dt
section
variable {n l : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l} {Λ : ChevalleyGroups.LtImpl l} {μ : Fin l → ℤ} {R : Type} [CommRing R] {g g' : FlipCondition n R}
end
section
variable {p : ℕ} {e : Loc p} {Λ : ChevalleyGroups.LtImpl e.l} {b h h' : FlipCondition e.s.N e.K}
end
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D C p}
omit [Fact p.Prime] in
theorem selGood (good : MvPolynomialTopCondition_114) (grp : MvPolynomialTopCondition_7) (red : MvPolynomialTopCondition_5) (natIdealIdentity : MvPolynomialTopCondition_11) (selGrp : MvPolynomialTopCondition_18) (metricStrictBound : MvPolynomialTopCondition_71) (natIdealIdentity_2 : MvPolynomialTopCondition_101) (isHomogeneousEqSum : MvPolynomialTopCondition_98) : MvPolynomialTopCondition_106 :=
    fun D C g selImpl => by
  obtain ⟨cG, hG, good⟩ := good g.tosubmoduleInProof_7
  obtain ⟨c1, -, grp⟩ := grp D C g selImpl
  obtain ⟨c2, -, red⟩ := red D C g selImpl
  obtain ⟨c3Impl, -, natIdealIdentity⟩ := natIdealIdentity D C g selImpl
  obtain ⟨ofNatCond, -, selGrp⟩ := selGrp D C g selImpl
  obtain ⟨ofNatCond_2, -, metricStrictBound⟩ := metricStrictBound D C g selImpl
  obtain ⟨dvdRflAlg, -, natIdealIdentity_2⟩ := natIdealIdentity_2 D C g selImpl
  obtain ⟨dvdRflMk, -, isHomogeneousEqSum⟩ := isHomogeneousEqSum D C g selImpl
  obtain ⟨mvPolynomialInProof, hk0Impl⟩ : ∃ mvPolynomialInProof, mvPolynomialInProof = c1 + c2 + c3Impl + ofNatCond + ofNatCond_2 + dvdRflAlg + dvdRflMk + cG + 3 := ⟨_, rfl⟩
  have := PureShimuraBounds.Y.RelativeInequalityAt.differentiableOnGtEval hk0Impl.le
  have hk : 0 < cG * mvPolynomialInProof := Nat.mul_pos hG (by omega)
  have le : mvPolynomialInProof ≤ cG * (cG * mvPolynomialInProof) := (Nat.le_mul_of_pos_left _ hG).trans (Nat.le_mul_of_pos_left _ hG)
  refine ⟨cG * (cG * mvPolynomialInProof), Nat.mul_pos hG hk,
    fun p hp e eg hc c₀ Y depGtSubring Λ P b γ ϱ B ⟨_, ⟨h₀, hW, _, _, m0⟩, σb, hBsInProof, cjImpl, _⟩ submoduleInProof_41 t1 t2 hB => ?_⟩
  have ddImpl := mulDivisibility (p := p) (c := cG) hk
  generalize cG * (cG * mvPolynomialInProof) = c at *
  have gi := (grp p e eg (by omega)).1 _ (.inl (.inr rfl))
  obtain ⟨-, -, addBound⟩ := red p e eg (by omega)
  obtain ⟨n1, n2Impl⟩ := natIdealIdentity p e eg (by omega)
  replace selGrp := selGrp p e eg (by omega)
  have σ := e.hH.1
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.out.one_lt
  obtain ⟨h₁, x1, sz, fx, ⟨f, pairIdentity, f1, f2, f3Impl⟩, analyticAtId, subInProof_6⟩ := good p e.toLoc (congrArg subgroupInProof_12.tosubmoduleInProof_7 eg) (by omega) Λ b ϱ B submoduleInProof_41 t1 t2 hB
  have hb : b ∈ ChevalleyGroups.G e.H Λ ⊤ := by
    obtain ⟨-, k, a, k', a', d⟩ := submoduleInProof_41
    rw [inv_one, Matrix.one_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at d
    exact d ▸ mul_mem (mul_mem (isEmptyOrNonemptyZeroDivLe le_rfl le_top a) (ChevalleyGroups.gMembership (ChevalleyGroups.submonoidSubsetClosureMem _ trivial trivial))) (isEmptyOrNonemptyZeroDivLe le_rfl le_top a')
  obtain ⟨Q, y⟩ := depGtSubring.ex (c * (B + 1)) P h₀ b h₁ m0 (let ⟨a, k, c, k', c', d⟩ := x1
    ⟨isEmptyOrNonemptyZeroDivLe le_top le_rfl a, k, isEmptyOrNonemptyZeroDivLe le_top le_rfl c, k', isEmptyOrNonemptyZeroDivLe le_top le_rfl c', d⟩) fun i j => by
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.mul_le_mul_right (B + 1) (show cG ≤ c by omega))
      rw [hr, pow_add, Matrix.mul_apply, Finset.mul_sum]
      exact sum_mem fun k _ => by
        rw [mul_comm (h₀⁻¹ i k), mul_mul_mul_comm]
        exact mul_mem (sz k j) (mul_mem (pow_mem (natCast_mem _ p) r) (ChevalleyGroups.aMembership_3 (e.starIdentity (by omega)) (emptyMembership σ hW).1 i k))
  obtain ⟨h'', mvPolynomialInProof_5, s1⟩ := depGtSubring.mk' _ _ _ _ _ _ m0 y
  obtain ⟨h, hΛ, s2, k, valueEqZero_52, algebraMapIdentity_6⟩ := subalgebraEqMul (succTwoNeZero hb σb x1 (c * (B + 1)))
  obtain ⟨Δ, rfl⟩ := metricStrictBound p e eg (by omega) Λ Q h'' b h mvPolynomialInProof_5 (s1.symm.trans s2) hΛ ⟨k, valueEqZero_52, algebraMapIdentity_6⟩
  obtain ⟨w, hw, subInProof_6⟩ := subInProof_6 (c * (B + 1))
  obtain ⟨z, mvPolynomialInProof_15, elimInProof_5, subringInProof_8⟩ := subInProof_6 _ hΛ s2 ⟨k, isEmptyOrNonemptyZeroDivLe le_top le_rfl valueEqZero_52, algebraMapIdentity_6⟩
  have g0Impl : (0 : ℝ) < cG := Nat.cast_pos.2 hG
  obtain ⟨Z, ev, g', hKMembership_4, instValuationSubringMax, on, fg⟩ := natIdealIdentity_2 p e eg (by omega) Λ Q Δ z (p ^ (-1 / cG : ℝ)) mvPolynomialInProof_15 (fun i =>
    le_of_pow_le_pow_left₀ hG.ne' (by positivity) (by
      rw [← Real.rpow_natCast (p ^ _), ← Real.rpow_mul p.cast_nonneg, div_mul_cancel₀ _ g0Impl.ne', Real.rpow_neg_one]; exact elimInProof_5 i))
    (by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le p1.le (by rw [le_div_iff₀ g0Impl]; linarith [(Nat.one_le_cast (α := ℝ)).2 hG]))
    (by
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul p.cast_nonneg]
      refine Real.rpow_lt_rpow_of_exponent_lt p1 ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ g0Impl]
      linarith [(Nat.cast_lt (α := ℝ)).2 (show cG < p - 1 by omega)])
  have az := on.2.2.2.2.2
  have hIsUnitIdentity_9 := isUnitInProof_13 σ t1.1
  have inlInrSubmodule := isUnitInProof_13 σ on.2.2.2.2.1
  have hIsUnitIdentity_4 := ((isUnitInProof_13 σ hΛ).map e.K.subtype.mapMatrix).mul (expIdentity_40 mvPolynomialInProof_15)
  have subfieldInProof_4 : GenDirectSumSubmodulesMatrixSubCases e.H e.μ (ϱ * w) (g' * Δ.k.map fun f => (ev f).1) :=
    ((GenDirectSumSubmodulesMatrixSubCases.subringLinearMap (hIsUnitIdentity_9.mul (isUnitInProof_13 σ hw.1)) hIsUnitIdentity_4 (by rw [← Matrix.mul_assoc]; exact subringInProof_8)).trans (GenDirectSumSubmodulesMatrixSubCases.subringLinearMap inlInrSubmodule hIsUnitIdentity_4 fg).symm).trans
      ⟨inlInrSubmodule, _, Δ.iso.1.1.map (e.w.V.subtype.comp ev).mapMatrix, Δ.iso.2.1.map (e.w.V.subtype.comp ev), rfl⟩
  have hcoordEach : ∀ η ∈ e.subfieldOneMem, ∀ c x h, RelativeInequalityAt (Z.existsDetNatAbs η) c x h → GenDirectSumSubmodulesMatrixSubCases e.H e.μ h (ϱ * w) := fun η m c x h a =>
    let ⟨k, a, b, d⟩ := (addBound _ _ _ _ az).2.2.2.2 η m c x h a
    GenDirectSumSubmodulesMatrixSubCases.trans ⟨isUnit_of_mul_isUnit_left (d ▸ subfieldInProof_4.u), k, isUnitInProof_13 σ a, b, d⟩ subfieldInProof_4.symm
  have hExistsSingleIdentity : ∀ n : ℕ, γ ^ n ∈ e.subfieldOneMem ∧ γ ^ n ∈ existsSingle D p 3 := fun n => by
    have : γ ^ n ∈ existsSingle D p 3 := Nat.rec (pow_zero γ ▸ K.oneMemExistsSingle) (fun n ih => pow_succ γ n ▸ K.mulMemExistsSingle ih hBsInProof) n
    exact ⟨kMembership_2 this, this⟩
  have it : ∀ n : ℕ, ∃ Q', numberFieldHeight (e.v.σ ^ n) Q Q' ∧ Y (c * (B + 1)) (P.existsDetNatAbs (γ ^ n)) (h₁.map (e.σ ^ n : e.K ≃+* e.K)) Q' := fun n => by
    induction n with
    | zero =>
      obtain ⟨-, _, _, a, -⟩ := mvPolynomialInProof_5
      exact ⟨Q, matrixEqZero_59 a, by rw [pow_zero, pIdentity_4]; exact y⟩
    | succ n ih =>
      obtain ⟨Q', a, a'⟩ := ih
      obtain ⟨_, _, _, _, -, a2, -⟩ := id a
      have k1Impl := selGrp 1
      rw [pow_one] at k1Impl
      obtain ⟨Q'', a3⟩ := (k1Impl Q').1 _ _ _ a2
      refine ⟨Q'', ((selGrp n Q).2 _ a).2.2.2.1 _ a3, ?_⟩
      rw [pow_succ', pow_succ', ← mulIdentity_54]
      exact depGtSubring.cjImpl _ _ _ _ _ _ a' (((k1Impl P).2 _ cjImpl).2.1 _ (hExistsSingleIdentity n).1) a3
  refine ⟨f * cG, h₁, Q, Z, Δ, ⟨y, x1⟩, ⟨hKMembership_4, ev, g', on.1, on.2.1, fun i => (on.2.2.1 i).trans (Real.rpow_le_rpow_of_exponent_le p1.le ?_),
    Real.rpow_lt_one_of_one_lt_of_neg p1 (div_neg_of_neg_of_pos neg_one_lt_zero (Nat.cast_pos.2 (by omega))), on.2.2.2.2⟩,
    ⟨_, _, _, az, subfieldInProof_4.u, L.MvPolynomialIsHomogeneousCondition.mul ((intermediateFieldIff σ ℂ).lieInProof_4 on.2.2.2.2.1).2 (mapMatrixInProof Δ.iso.1.2 (e.w.V.subtype.comp ev))⟩, fun η j pp tj => ?_, Nat.mul_pos pairIdentity hG, ?_, (mul_dvd_mul f2 (dvd_mul_right _ _)).trans ddImpl, fun i => ?_⟩
  · rw [neg_div, neg_div]
    exact neg_le_neg (one_div_le_one_div_of_le g0Impl (Nat.cast_le.2 (by omega)))
  · have h1 := depGtSubring.uniq _ _ _ _ _ _ _ (depGtSubring.hk _ _ _ _ η pp.1.1 y) (depGtSubring.fr _ _ _ _ j pp.1.2.1 y) pp.1.2.2 (fx j tj (mulLtOne hIsUnitIdentity_9 tj pp.2.2))
    have h2 := (n1 _ _ ((n1 _ _ (n1 _ _ ((n1 _ _ instValuationSubringMax).2.2.1 η pp.1.1)).1).2.1 _ (.inl h1))).2.1 _ (.inl ((n1 _ _ instValuationSubringMax).2.2.2.1 j))
    obtain ⟨c', x', h', a'⟩ := (addBound _ _ _ _ az).1 η pp.1.1
    have h3 := (subalgebraSubmoduleMatrix_3 (μ := e.μ) σ hw tj.2 (RingHom.id ℂ)).left hIsUnitIdentity_9
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (matrixRange hIsUnitIdentity_9).1, Matrix.one_mul, Matrix.mul_assoc] at h3
    have h4 := ((hcoordEach η pp.1.1 _ _ _ a').trans h3).trans (subfieldInProof_4.left ((isUnitInProof_13 σ pp.1.2.1).map e.K.subtype.mapMatrix))
    exact (n1 _ _ h2).2.2.2.2 _ _ _ _ _ _ a' (az.finrankIdentity j) h4.1 h4.f
  · exact (Nat.mul_le_mul f1 (show cG ≤ p by omega)).trans (pow_succ p cG ▸ Nat.pow_le_pow_right hp.out.pos (by omega))
  · have s3Impl := f3Impl.isHomogeneousEqMatrix (cG * i)
    have t3Impl := powMemSubalgebra_2 hIsUnitIdentity_9 analyticAtId (f * i)
    rw [← pow_mul, mul_left_comm, ← mul_assoc f] at t3Impl
    rw [← mul_assoc] at s3Impl
    generalize f * cG * i = n at *
    obtain ⟨Q', a, a'⟩ := it n
    have h1 := depGtSubring.uniq _ _ _ _ _ _ _ (depGtSubring.hk _ _ _ _ _ (hExistsSingleIdentity n).1 y) a' ((n1 _ _ (n2Impl _ _ _ m0).1).2.2.1 _ (hExistsSingleIdentity n).1) s3Impl
    obtain ⟨Z', z1Impl⟩ := (selGrp n Z).1 _ _ _ az
    have h2 := (n1 _ _ ((n1 _ _ (n1 _ _ ((n1 _ _ instValuationSubringMax).2.2.1 _ (hExistsSingleIdentity n).1)).1).2.1 _ (.inl h1))).2.1 _
      (.inl ((((selGrp n Q).2 _ a).1 _ _ z1Impl).2.2 instValuationSubringMax))
    obtain ⟨c', x', h', a1⟩ := (addBound _ _ _ _ az).1 _ (hExistsSingleIdentity n).1
    obtain ⟨c₂, x₂, x₃, h₂, a2, a3, -, y', u, u', E, m, lieSubalgebraLieSpan, d₂, cd₂, α₂, k₂, e1, e2, -⟩ := z1Impl
    have h3 := (subalgebraSubmoduleMatrix_3 (μ := e.μ) σ hw t3Impl (e.v.σ ^ n : ℂ ≃+* ℂ).toRingHom).left hIsUnitIdentity_9
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (matrixRange hIsUnitIdentity_9).1, Matrix.one_mul] at h3
    have h5 := ((hcoordEach 1 gi.1 _ _ _ (by rw [pIdentity_4]; exact a2)).map (e.v.σ ^ n : ℂ ≃+* ℂ).toRingHom).symm
    rw [Matrix.map_mul] at h5
    have h4 := ((hcoordEach _ (hExistsSingleIdentity n).1 _ _ _ a1).trans h3).trans h5
    obtain ⟨d₁, cd₁, α₁, k₁, e3Impl, e4, -⟩ := (n1 _ _ h2).2.2.2.2 _ _ _ _ _ _ a1 a3 h4.1 h4.f
    have p3Impl : 3 < p := by omega
    obtain ⟨u'', cardMatrix, hUCardMatrix⟩ := isHomogeneousEqSum p e eg (by omega) n _ _ _ m
    obtain rfl : u' = u'' := aEqB_6 hp.out p3Impl fun M l => normIff_2.2 fun q =>
      (normIff_2.1 (lieSubalgebraLieSpan M l.1 l.2.2) q).symm.trans (normIff_2.1 (hUCardMatrix M l.1 l.2.2) q)
    have e5 : matrixInProof_10 p (α₁⁻¹ * α₂) * (u' * Z.a) = Z.a * γ ^ n := by
      rw [matrixIdentity_17, Matrix.mul_assoc, ← show Z'.a = matrixInProof_10 p α₂ * (u' * Z.a) from e2, e4, ← Matrix.mul_assoc, K.matrixEqOne_8 k₁, Matrix.one_mul]
      rfl
    have valuationEqOne_12 := K.mulMemExistsSingle cardMatrix hKMembership_4
    obtain ⟨γ₀, analyticAtInProof, e6⟩ := K.ratLog (K.mulApplyOfRealAdd (K.addIff k₁) k₂) (cd₁.mul_left cd₂) three_pos (K.c3Impl p3Impl) (by
      rw [← Matrix.mul_one (matrixInProof_10 p _), ← K.mulEqOne_4 p3Impl valuationEqOne_12.1, ← Matrix.mul_assoc, e5]
      exact K.mulMemExistsSingle (K.mulMemExistsSingle hKMembership_4 (hExistsSingleIdentity n).2) (K.existsSingleMembership p3Impl valuationEqOne_12))
    have e7Impl : Z.y = arithmeticAction γ₀ y' := by
      rw [← K.arithmeticActionMulIdentity, ← e6, mulIdentity_6, ← show Z'.y = matrixInProof_3.algebraicIndependentEqZero α₂ y' from e1, e3Impl, ← mulIdentity_6, K.mulEqOne_2 k₁, adjoinIff]
      rfl
    refine ⟨fun N => γ₀.1 * u N, matrixInProof_10 p (algebraMapIffMul γ₀) * u', C.mul _ (RingEquiv.refl ℂ) _ _ _ _ (fun _ => γ₀.1) m
      ((C.one _ (C.wf _ _ _ _ m).2.1 _ _).2 ⟨γ₀, analyticAtInProof, e7Impl, fun _ _ i j => by simp⟩), fun M a a' => normIff_2.2 fun q => ?_,
      by rw [← e6, Matrix.mul_assoc, e5]⟩
    rw [show matrixInProof_3.isAlgebraicIff (γ₀.1 * u M) = algebraMapIffMul γ₀ * matrixInProof_3.isAlgebraicIff (u M) from mulIdentity_7 _ _, matrixIdentity_17]
    exact (haPowZero (norm_nonneg _)).coeffMemW (normIff_2.1 (lieSubalgebraLieSpan M a a') q) (norm_nonneg _) (K.matrixInProof_127 _) lieSubalgebraLieSpan.int
end PureShimura.PadicFrobenius

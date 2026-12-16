import P.SpecialClosureComplexity.HilbertFunctionBounds.MulMemCancelLeftSubsetRfl
import P.SpecialClosureComplexity.HilbertFunctionBounds.ZeroLocusEvalRename
import P.PureShimuraVarieties.DerivativeEstimates.ArithmeticActionIdentity
import P.PureShimuraVarieties.DerivativeEstimates.BijPowLePowOfLeOne
import P.InvariantKernelsAndNorms.WeightFiltrations.SubmoduleSubmoduleSubMembership
import P.PureShimuraVarieties.HermitianSymmetricDomains.SummableGtExp

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.SpecialClosureComplexity.BallDifferentiableOnCondition
open MvPolynomial hiding funext
open Matrix Complex Filter Topology Metric PureShimura.Z.subringInProof PureShimura.GaloisActionOnPoints.K
open PureShimura.L (idealIdentity lieInProof_3 lieInProof_6 canonicalHeights)
open PureShimura.AdelicGaloisAction (subMembershipLePow arithmeticActionIdentity_2)
open PureShimura.AutomorphicForms (BasisAevalIdentityCondition StarCastGtCondition)
open PureShimura.AutomorphicForms.P (subalgebraInProof_6 arithmeticActionIdentity)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
open PureShimura.GaloisActionOnPoints (idealInProof)
open PureShimura.W (RankMatrixCondition)
open SiegelModularVarieties.F (isHomogeneousIdentity totalDegreeEqAeval existsDifferentiableOnMetric)
variable {D : Dt} {M w r Δ k : ℕ} {x y : MatrixMvPolynomialCondition D.n ℝ} {V : CoeffConstantZeroCondition D.n} {z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} {f F : MatrixMvPolynomialCondition D.n ℝ → ℂ} {g : FlipCondition D.n ℝ}
  {B : Set (MatrixMvPolynomialCondition D.n ℝ)} {β β' γ : memPts D.n}

theorem genEqAdjoin (h : D.GeneralPositionImpl B x) (g : γ ∈ D.subMembership 3) (b : β ∈ D.subMembership 3) (m : arithmeticAction γ x ∈ arithmeticAction β '' B) : arithmeticAction β '' B = arithmeticAction γ '' B := by
  obtain ⟨y, n, e⟩ := m
  rw [← mul_inv_cancel_left β γ, L.arithmeticActionIdentity, h.2 _ (mul_mem (inv_mem b) g) (by rwa [arithmeticActionIdentity, ← e, arithmeticActionIdentity_2])]
theorem isClosedSubmoduleSubmodule_2 : IsClosed (D.submoduleSubmodule V y) := (lieInProof_3 _ _ _ D.mem).2.2.2.1.inter
  ((submoduleInProof_2 V).closed_of_finiteDimensional.preimage (continuous_sub_right y))
theorem valueNeZero_12 (E : RankMatrixCondition D 3 w z Δ) (m : y ∈ D.X) : z y ≠ 0 := fun e => (E.spanBoundLeK y m).elim fun a h => h.1 (by rw [e, dotProduct_zero])
theorem matrixLeC (E : RankMatrixCondition D 3 w z Δ) (M0 : 0 < M) (h : D.subringInProof_4 M (w * k) f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k :=
  let ⟨_, a, b, c⟩ := E.int M k f M0 h
  (normBoundInProof_91 a fun m => (b m).1).imp fun _ e => ⟨e.1, fun y m => e.2 _ _ (valueNeZero_12 E m) (c y m)⟩
theorem detLog (fkImpl : PureShimura.F.IsCompactRelBoundCondition) (h : D.SubSubmoduleCondition V y) (ge : D.GeneralPositionImpl (D.submoduleSubmodule V y) x) :
    ∀ᶠ x' in 𝓝 x, x' ∈ fixedFieldMemIcc (D.subMembership 3) (D.submoduleSubmodule V y) → x' ∈ D.submoduleSubmodule V y := by
  have fin := ((fkImpl D V y h).1 _ Set.inter_subset_right ((isCompact_closedBall x 1).inter_right
    (lieInProof_3 _ _ _ D.mem).2.2.2.1)).subset (Set.sep_subset _ fun Y => IsClosed Y ∧ x ∉ Y)
  filter_upwards [closedBall_mem_nhds x one_pos, (eventually_all_finite fin).2 fun Y m =>
    m.2.1.isOpen_compl.eventually_mem m.2.2] with _ a b ⟨γ, u, x', m, e⟩
  by_contra n
  obtain ⟨U, -, c⟩ := mapDomainEqDegree u h
  refine b (arithmeticAction γ '' D.submoduleSubmodule V y) ⟨⟨⟨γ, (((canonicalHeights D 3).1 γ).1 u).1, rfl⟩, _, ⟨x', m, e.symm⟩, a, e ▸ addSubgroupMembership u m.1⟩,
    c ▸ isClosedSubmoduleSubmodule_2, fun s => n ?_⟩ ⟨x', m, e.symm⟩
  exact ((genEqAdjoin ge (one_mem _) u (by rwa [AutomorphicForms.P.arithmeticActionEqEval])).trans (L.arithmeticActionEqEval _)).le ⟨x', m, e.symm⟩
theorem elimInProof_7 (red : SubmoduleIsHomogeneousCondition) (submoduleInProof_37 : PureShimura.F.RelBoundSubmoduleSubmoduleCondition) (arrGt : PureShimura.F.IsOpenSubmoduleSubmoduleCondition) (dimInProof_3 : PureShimura.F.LieSubmoduleSubmoduleCondition) (boundedDegreePolynomial : SubringBaseCondition) (al : CharZeroFamCondition) (h : D.SubSubmoduleCondition V y) :
    ∃ j, ∃ χ ∈ finiteDimensionalAdjoin D (D.subMembership 3) j, (∃ x ∈ D.submoduleSubmodule V y, χ x ≠ 0) ∧ ∀ x ∈ D.submoduleSubmodule V y, χ x ≠ 0 → D.GeneralPositionImpl (D.submoduleSubmodule V y) x := by
  obtain ⟨y₀, -, ge⟩ := arrGt D V y _ h isOpen_univ ⟨y, trivial, yMemSubmoduleSubmodule_2 h.1⟩
  obtain ⟨c, PP, c0, red⟩ := red D
  have fin := (PP.finite_toSet.biUnion fun P _ => submoduleInProof_37 D P c V y c0 h).subset
    (Set.sep_subset _ fun Y => ∃ β ∈ D.subMembership 3, Y = arithmeticAction β '' D.submoduleSubmodule V y)
  obtain ⟨j, χ, a, b, e⟩ := equivLeCard (grImpl D (D.subMembership 3)) (y := y₀) (((fin.prod fin).subset (Set.sep_subset _ fun p => p.1 ≠ p.2 ∧
      (p.1 ∩ p.2).Nonempty)).image fun p => fixedFieldMemIcc (D.subMembership 3) (p.1 ∩ p.2)) (by
    rintro _ ⟨⟨_, _⟩, ⟨⟨⟨-, β, u, rfl⟩, -, β', u', rfl⟩, ne, x, m, m'⟩, rfl⟩
    have n : y₀ ∉ fixedFieldMemIcc (D.subMembership 3) (arithmeticAction β '' D.submoduleSubmodule V y ∩ arithmeticAction β' '' D.submoduleSubmodule V y) := fun ⟨γ, v, x', s, e⟩ => ne
      ((genEqAdjoin ge (inv_mem v) u (by rw [e, arithmeticActionIdentity_2]; exact s.1)).trans
        (genEqAdjoin ge (inv_mem v) u' (by rw [e, arithmeticActionIdentity_2]; exact s.2)).symm)
    obtain ⟨U, a, e⟩ := mapDomainEqDegree u h
    obtain ⟨U', a', e'⟩ := mapDomainEqDegree u' h
    dsimp only at m m' ⊢
    rw [e] at m
    rw [e'] at m'
    rw [e, e', ← TorCondition.matrixIdentity_28 m.2, ← TorCondition.matrixIdentity_28 m'.2, show D.submoduleSubmodule U x ∩ D.submoduleSubmodule U' x = D.submoduleSubmodule (U ⊓ U') x from Set.ext fun s => by
      simp only [Dt.submoduleSubmodule, L.submoduleIdentity_4, Set.mem_inter_iff, Set.mem_setOf_eq, Submodule.mem_inf]; tauto] at n ⊢
    exact subMembershipNeZero boundedDegreePolynomial al three_pos dvd_rfl (L.submoduleIdentityMulVecLinApply ((dimInProof_3 D _ _ a).1 x m).1 ((dimInProof_3 D _ _ a').1 x m').1) ge.1.1 n)
  refine ⟨j, χ, a, ⟨y₀, ge.1, e⟩, fun x m n => ⟨m, fun γ u s => by_contra fun ne => n (b x ?_)⟩⟩
  obtain ⟨β, v, P, p, q⟩ := red x m.1
  have k : ∀ β' ∈ D.subMembership 3, arithmeticAction β x ∈ arithmeticAction β' '' D.submoduleSubmodule V y → arithmeticAction β' '' D.submoduleSubmodule V y ∈ {Y ∈ ⋃ P ∈ (PP : Set (memPts D.n)),
      D.relBound_6 (D.submoduleSubmodule V y) {x | D.KillingFormToSubmoduleCondition P c x} | ∃ β ∈ D.subMembership 3, Y = arithmeticAction β '' D.submoduleSubmodule V y} := fun β' v' t =>
    ⟨Set.mem_biUnion p ⟨⟨β', (((canonicalHeights D 3).1 β').1 v').1, rfl⟩, _, t, q⟩, β', v', rfl⟩
  have t : arithmeticAction β x ∈ arithmeticAction (β * γ⁻¹) '' D.submoduleSubmodule V y := ⟨_, s, by rw [arithmeticActionIdentity, arithmeticActionIdentity_2]⟩
  refine ⟨_, ⟨(_, _), ⟨⟨k β v ⟨x, m, rfl⟩, k _ (mul_mem v (inv_mem u)) t⟩, fun e => ne ?_, _, ⟨x, m, rfl⟩, t⟩, rfl⟩,
    β⁻¹, inv_mem v, _, ⟨⟨x, m, rfl⟩, t⟩, (arithmeticActionIdentity_2 β x).symm⟩
  have : arithmeticAction (γ * β⁻¹) '' (arithmeticAction β '' D.submoduleSubmodule V y) = arithmeticAction (γ * β⁻¹) '' (arithmeticAction (β * γ⁻¹) '' D.submoduleSubmodule V y) := congrArg _ e
  rwa [← L.arithmeticActionIdentity, ← L.arithmeticActionIdentity, inv_mul_cancel_right, show γ * β⁻¹ * (β * γ⁻¹) = 1 by group, L.arithmeticActionEqEval] at this

theorem evalLeK (cn : BasisAevalIdentityCondition) (matrixInProof_30 : AutomorphicForms.IsCompactIsOpenCondition) (c : MatrixIsOpenConvexIsConnectedData D) (E : RankMatrixCondition D 3 w z Δ) (M0 : 0 < M) (a : D.IsCompactIndLinearIndependentYData) (aevalMemSubmodule : StarCastGtCondition D g)
    (fx : ∀ j, g *ᵥ isAdicCompleteIdeal (zeroLocusGt (a.N j)) = isAdicCompleteIdeal (zeroLocusGt (a.N j))) {k' f'} (mvPolynomialInProof : 0 < k') (h' : D.subringInProof_4 M k' f') (lo : AutomorphicForms.SubmoduleCondition a k' f')
    (h : D.subringInProof_4 M (w * k) f) : ∃ C : ℝ, ∀ x ∈ a.set, ‖idealInProof D g (w * k) f x‖ ≤ C * ‖z x‖ ^ k := by
  have toXInProof := a.existsValuationSubringAlgebraMap.1.image (continuous_const.matrix_mulVec continuous_id : Continuous (g *ᵥ ·))
  have kX : (g *ᵥ ·) '' a.K ⊆ D.X := Set.image_subset_iff.2 fun x m => aevalMemSubmodule.2 x (a.existsValuationSubringAlgebraMap.2 m)
  obtain ⟨η, hValuePos_3, O, -, hMatrix_33, -, ext⟩ := matrixInProof_30 D M a _ M0 toXInProof kX
  obtain ⟨Θ, analyticAtGtPolynomial, e, -⟩ := ext _ f h
  obtain ⟨C₁, h1⟩ := ((isCompact_closedBall 0 1).prod (toXInProof.image_of_continuousOn (((L.continuousContinuous D).1 _ AutomorphicForms.P.mvPolynomialEqSum).1.mono kX))
    ).exists_bound_of_continuousOn (analyticAtGtPolynomial.continuousOn.mono (Set.prod_mono (closedBall_subset_ball
      (Real.one_lt_exp_iff.2 (by positivity))) hMatrix_33))
  obtain ⟨C₂, h2⟩ := a.existsValuationSubringAlgebraMap.1.exists_bound_of_continuousOn (((AutomorphicForms.P.continuousOnGtFderiv c (AutomorphicForms.P.castGtMembership cn (g.map ofReal)).1).mono
    a.existsValuationSubringAlgebraMap.2).inv₀ fun x m => (castGtDistinct cn aevalMemSubmodule (a.existsValuationSubringAlgebraMap.2 m)).1)
  obtain ⟨C₃, c3Impl, h3⟩ := matrixLeC E M0 (mul_comm k' w ▸ subringGtPow h' w)
  obtain ⟨ε, ε0, lo⟩ := lo
  refine ⟨C₁ * (C₂ ^ (w * k) * (C₃ / ε ^ w + 1) ^ k), ?_⟩
  rintro x ⟨t, t0, x₀, m, tr⟩
  have m0 := a.existsValuationSubringAlgebraMap.2 m
  have im : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
  have aE := AutomorphicForms.Y.subringExt_2 L.comapIdentityConnectedComponentIn a fun j => I * t j
  have aG := Z.submonoidCondition.ofRealInProof aevalMemSubmodule.1
  have cm : g.map ofReal * D.e2 (a.subringExt fun j => I * t j) = D.e2 (a.subringExt fun j => I * t j) * g.map ofReal := by
    have := Z.submonoidCondition.mulIdentity_309 aG (mul_nonsing_inv _ aG.1) (a.subringExt fun j => I * t j)
    rw [show g.map ofReal *ᵥ a.subringExt (fun j => I * t j) = a.subringExt fun j => I * t j by
      rw [Dt.IsCompactIndLinearIndependentYData.subringExt, mulVec_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mulVec_smul, show (fun i => (a.N j i : ℂ)) = comapIdentity (isAdicCompleteIdeal (zeroLocusGt (a.N j))) from funext fun i => by simp [comapIdentity, isAdicCompleteIdeal, zeroLocusGt],
        ← L.comapIdentityEqOfReal, fx]] at this
    exact (nonsing_inv_mul_cancel_right _ _ aG.1).symm.trans (congrArg (· * _) ((mul_assoc _ _ _).trans this.symm))
  have t1 := (AutomorphicForms.Y.mulIdentity_6 L.comapIdentityConnectedComponentIn m0 aE tr aG).1 (Z.submonoidCondition.ofRealInProof_2 aevalMemSubmodule tr.1)
  have j1Impl := ((cn D).1 _ aE _ m0 _ tr).2.1 (g.map ofReal)
  rw [cm] at t1 j1Impl
  rw [(castGtDistinct cn aevalMemSubmodule m0).2] at j1Impl
  have e1 := e _ (aevalMemSubmodule.2 _ m0) (hMatrix_33 ⟨_, ⟨x₀, m, rfl⟩, rfl⟩) _ _ (fun j => (neg_lt_zero.2 hValuePos_3).trans_le (im j))
    ((AutomorphicForms.Y.mulIdentity_6 L.comapIdentityConnectedComponentIn m0 aG (Z.submonoidCondition.ofRealInProof_2 aevalMemSubmodule m0) aE).2 t1)
  have b1Impl := h1 (fun j => SiegelModularVarieties.ex (I * t j / (2 * M)), D.co D.y₀ (g *ᵥ x₀)) ⟨mem_closedBall_zero_iff.2
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (Z.idealMvPolynomial_2.normEqExp_6 M (t j)).trans_le (Real.exp_le_one_iff.2
      (neg_nonpos.2 (by have := t0 j; positivity)))), _, ⟨x₀, m, rfl⟩, rfl⟩
  have b3Impl := (pow_le_pow_left₀ (by positivity) (lo x₀ m _ x im tr) w).trans ((norm_pow _ _).ge.trans (h3 x tr.1))
  have b4Impl : ‖D.castGt (D.e2 (a.subringExt fun j => I * t j)) x₀‖ ^ w ≤ (C₃ / ε ^ w + 1) * ‖z x‖ := by
    have p : 0 ≤ C₃ / ε ^ w := by positivity
    refine le_of_pow_le_pow_left₀ mvPolynomialInProof.ne' (by positivity) ?_
    rw [mul_pow, ← le_div_iff₀' (by positivity), pow_right_comm, mul_div_right_comm] at b3Impl
    rw [mul_pow]
    exact b3Impl.trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
      (le_self_pow₀ (le_add_of_nonneg_left p) mvPolynomialInProof.ne')) (by positivity))
  unfold idealInProof
  rw [← e1, mul_div_assoc, ← div_pow, (div_eq_div_iff (castGtDistinct cn aevalMemSubmodule tr.1).1 (castGtDistinct cn aevalMemSubmodule m0).1).2 (j1Impl.trans (mul_comm _ _)),
    div_eq_inv_mul, norm_mul, norm_pow, norm_mul, mul_pow, mul_assoc, mul_assoc, ← mul_pow (C₃ / ε ^ w + 1), pow_mul ‖D.castGt _ x₀‖]
  exact mul_le_mul b1Impl (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h2 x₀ m) _) (pow_le_pow_left₀ (by positivity) b4Impl k)
    (by positivity) (pow_nonneg ((norm_nonneg _).trans (h2 x₀ m)) _)) (by positivity) ((norm_nonneg _).trans b1Impl)

def PosSubmoduleEquivTendstoLocallyData (M w k : ℕ) (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) (B : Set (MatrixMvPolynomialCondition D.n ℝ)) (F : MatrixMvPolynomialCondition D.n ℝ → ℂ) : Prop := F ∈ D.castGtDet ∧
  (∀ γ ∈ D.subMembership M, arithmeticAction γ '' B = B → ∀ y ∈ D.X, F (arithmeticAction γ y) = D.castGt (γ.1.map Int.cast) y ^ (w * k) * F y) ∧
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x, D.GeneralPositionImpl B x → ‖F x‖ ≤ C * ‖z x‖ ^ k
theorem existsNumberFieldFinrank (cn : BasisAevalIdentityCondition) (matrixInProof_30 : AutomorphicForms.IsCompactIsOpenCondition) (isUnitComap : AutomorphicForms.Y.SubmoduleSubmoduleSubMembership) (injectiveIdentity : AutomorphicForms.MinpolyIdentitySliceCondition) (c : MatrixIsOpenConvexIsConnectedData D) (E : RankMatrixCondition D 3 w z Δ) (M0 : 0 < M) (M3Impl : 3 ∣ M)
    (n : D.SubSubmoduleCondition V y) (aevalMemSubmodule : StarCastGtCondition D g) (fx : ∀ v ∈ submoduleInProof_2 V, g *ᵥ v = v)
    (cm : ∀ γ ∈ D.subMembership 3, arithmeticAction γ '' D.submoduleSubmodule V y = D.submoduleSubmodule V y → g * idealIdentity ℝ γ = idealIdentity ℝ γ * g) (h : D.subringInProof_4 M (w * k) f) :
    PosSubmoduleEquivTendstoLocallyData M w k z (D.submoduleSubmodule V y) (idealInProof D g (w * k) f) := by
  have law := fun γ (u : γ ∈ D.subMembership M) s x (m : x ∈ D.X) => idealEqCastGt_2 cn aevalMemSubmodule aevalMemSubmodule u (cm γ (subMembershipLePow M3Impl u) s) (h.2 γ u) m
  obtain ⟨𝒞, fin, evalEqFderiv, lo⟩ := isUnitComap D M V y M0 n
  choose! C hC using fun a (m : a ∈ 𝒞) => show ∃ C : ℝ, ∀ x ∈ a.set, ‖idealInProof D g (w * k) f x‖ ≤ C * ‖z x‖ ^ k from
    let ⟨_, b, _, _, mvPolynomialInProof, h', l⟩ := lo a m; evalLeK cn matrixInProof_30 c E M0 a aevalMemSubmodule (fun j => fx _ (L.submoduleMembership (b j))) mvPolynomialInProof h' l h
  obtain ⟨C₀, h0⟩ := (fin.image C).bddAbove
  refine ⟨idealMembership_4 cn lieInProof_3 lieInProof_6 c aevalMemSubmodule h.1, law, max C₀ 0, le_max_right _ _, fun x ge => ?_⟩
  obtain ⟨γ, u, a, m, s⟩ := evalEqFderiv x ge.1
  have b := (hC a m _ s).trans (mul_le_mul_of_nonneg_right ((h0 ⟨a, m, rfl⟩).trans (le_max_left _ 0)) (by positivity))
  obtain ⟨t, -, x₀, m0, tr⟩ := s
  obtain ⟨_, _, -, -, injectiveIdentity, -⟩ := injectiveIdentity D a V y n (lo a m).2.1
  rw [law γ u (ge.2 γ (subMembershipLePow M3Impl u) (injectiveIdentity _ _ _ ((lo a m).1 m0) tr)) x ge.1.1, show z (arithmeticAction γ x) = D.castGt (γ.1.map Int.cast) x ^ w • z x from
    funext fun i => (E.isHomogeneousIdentity i).2 γ (subMembershipLePow M3Impl u) x ge.1.1, norm_mul, norm_smul, mul_pow, pow_mul, norm_pow, mul_left_comm] at b
  exact le_of_mul_le_mul_left b (pow_pos (norm_pos_iff.2 (pow_ne_zero _
    (AutomorphicForms.P.valuationSubringValuation cn (((canonicalHeights D M).1 γ).1 u).1 ge.1.1).1)) k)

theorem evalIdentity_110 (minpolyIdentity : MonodromyFramework.CharZeroCardCondition) (natDegreeEqQ : Z.CardAlgOfSizeCondition) (ry : Z.IdealMvPolynomialCondition_28) (ib : Z.IdealMvPolynomialCondition_7) (k2Impl : SiegelModularVarieties.F.ModelClosedConditionCondition_2) (boundedDegreePolynomial : SubringBaseCondition) (al : CharZeroFamCondition) (fkImpl : PureShimura.F.IsCompactRelBoundCondition)
    (c : MatrixIsOpenConvexIsConnectedData D) (E : RankMatrixCondition D 3 w z Δ) (M0 : 0 < M) (M3Impl : 3 ∣ M) (n : D.SubSubmoduleCondition V y) (ir : MvPolynomialIsHomogeneousCondition_14 (finiteDimensionalAdjoin D (D.subMembership M)) (D.submoduleSubmodule V y)) {j χ y₀}
    (c1 : χ ∈ finiteDimensionalAdjoin D (D.subMembership M) j) (y0Impl : y₀ ∈ D.submoduleSubmodule V y) (c2 : χ y₀ ≠ 0) (c3Impl : ∀ x ∈ D.submoduleSubmodule V y, χ x ≠ 0 → D.GeneralPositionImpl (D.submoduleSubmodule V y) x)
    (h : PosSubmoduleEquivTendstoLocallyData M w k z (D.submoduleSubmodule V y) F) : ∃ j, ∃ H ∈ finiteDimensionalAdjoin D (D.subMembership M) j, ∃ G ∈ finiteDimensionalAdjoin D (D.subMembership M) (j + w * k), (∃ x ∈ D.submoduleSubmodule V y, H x ≠ 0) ∧
      ∃ P : Polynomial (MvPolynomial (Fin r) ℂ), P.Monic ∧ ∀ x ∈ D.submoduleSubmodule V y, H x ≠ 0 → G x = F x * H x ∧
        ∀ t : ℂ, P.eval₂ (eval (t • z x)) (t ^ k * F x) = 0 := by
  obtain ⟨_, θ, 𝒯, b⟩ := boundedDegreePolynomial D M M0 M3Impl
  obtain ⟨K, G⟩ := existsSubMembership b
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero G.minpolyIdentity.2.1.ne'
  obtain ⟨-, -, -, -, differentiableAtGtTop⟩ := minpolyIdentity D c
  obtain ⟨hF, law, C, C0, valuationLePow⟩ := h
  have mvPolynomialBound_3 : D.submoduleSubmodule V y ⊆ D.X := fun _ a => a.1
  have lc := fun x => detLog (x := x) fkImpl n
  have mvPolynomialInProof_9 := (al D M _ θ 𝒯 M0 M3Impl b V y n).1
  generalize D.submoduleSubmodule V y = B at *
  have valuationSubringValuation : ∀ i, (z · i) ∈ finiteDimensionalAdjoin D (D.subMembership M) w := fun i => baseSubMembershipSubset (subMembershipLePow M3Impl) (E.isHomogeneousIdentity i)
  have aevalMemSubmodule_2 := G.minpolyIdentity.2.2
  obtain ⟨c₀, n0⟩ := Function.ne_iff.1 (b.model.ne _ (mvPolynomialBound_3 y0Impl))
  obtain ⟨i₀, n1⟩ := Function.ne_iff.1 (valueNeZero_12 E (mvPolynomialBound_3 y0Impl))
  obtain ⟨T, hT, n2Impl⟩ := b.model.aevalIdentity_3 _ (mvPolynomialBound_3 y0Impl)
  obtain ⟨⟨pr, hz, -⟩, k2Impl⟩ := ((k2Impl _ _ _ θ 𝒯 b.model).2 c₀).imp (fun a => a _ mvPolynomialInProof_9 ⟨y₀, xMembership y0Impl, n0⟩) fun a =>
    (a (existsDifferentiableOnMetric θ c₀ (fixedFieldMemIcc (D.subMembership M) B)) (vanishingIdeal_anti_mono (Set.image_mono fun x m => ⟨(isClosedIffTop.1 mvPolynomialInProof_9.1).1 m.1, m.2⟩))).1
  rw [hz] at k2Impl
  have isHomogeneousDvdCastRingHom : ∀ x ∈ B, θ x c₀ ≠ 0 → totalDegreeEqAeval θ c₀ x ∈ zeroLocus ℂ (existsDifferentiableOnMetric θ c₀ (fixedFieldMemIcc (D.subMembership M) B)) := fun x m a p q =>
    q _ ⟨x, ⟨xMembership m, a⟩, rfl⟩
  have toP : ∀ j, ∀ f ∈ finiteDimensionalAdjoin D (D.subMembership M) ((K + 1) * j), ∃ p : MvPolynomial _ ℂ, p.IsHomogeneous j ∧
      ∀ x ∈ D.X, eval (totalDegreeEqAeval θ c₀ x) p = (θ x c₀)⁻¹ ^ j * f x := fun j f a =>
    (G.full j f a).imp fun p q => ⟨q.1, fun x m => by rw [intermediateFieldIdentity_7, mvPolynomialIdentity_11 q.1, q.2 x m]⟩
  obtain ⟨p, -, hp⟩ := toP j _ (mul_comm j (K + 1) ▸ finrankEqSubmodule G.grImpl c1 (K + 1))
  choose A a1 a2 using fun i => toP w _ (mul G.grImpl (finrankEqSubmodule G.grImpl (valuationSubringValuation i₀) K) (valuationSubringValuation i) (by ring))
  obtain ⟨l, hl⟩ : ∃ l : MatrixMvPolynomialCondition D.n ℝ → ℂ, ∀ x, l x = (θ x c₀)⁻¹ ^ w * z x i₀ ^ K := ⟨_, fun _ => rfl⟩
  replace a2 : ∀ x ∈ D.X, (fun i => eval (totalDegreeEqAeval θ c₀ x) (A i)) = l x • z x := fun x m => funext fun i => by
    rw [a2 i x m, ← mul_assoc, ← hl]; rfl
  have pts : ∀ u ∈ zeroLocus ℂ (existsDifferentiableOnMetric θ c₀ (fixedFieldMemIcc (D.subMembership M) B)), eval u (p * ∏ i ∈ T, MvPolynomial.X i) ≠ 0 →
      ∃ x, D.GeneralPositionImpl B x ∧ θ x c₀ ≠ 0 ∧ totalDegreeEqAeval θ c₀ x = u := fun u m a => by
    simp only [map_mul, map_prod, eval_X, mul_ne_zero_iff] at a
    obtain ⟨_, ⟨γ, v, x, s, rfl⟩, e, rfl⟩ := k2Impl u m ⟨T, hT, a.2⟩
    have q := arithmeticActionInProof_2 b v (mvPolynomialBound_3 s)
    rw [invNeZeroDivEqInvMul q, hp x (mvPolynomialBound_3 s)] at a
    exact ⟨x, c3Impl x s (ne_zero_pow K.succ_ne_zero (right_ne_zero_of_mul a.1)), (parNeZero q c₀).1 e, (invNeZeroDivEqInvMul q).symm⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : _ → ℂ, ∀ x, D.GeneralPositionImpl B x → θ x c₀ ≠ 0 → ∀ x' ∈ B, θ x' c₀ ≠ 0 → totalDegreeEqAeval θ c₀ x' = totalDegreeEqAeval θ c₀ x →
      Φ (totalDegreeEqAeval θ c₀ x) = l x' ^ k * F x' := by
    choose! σ s1 s2 s3Impl using fun u (h : ∃ x, D.GeneralPositionImpl B x ∧ θ x c₀ ≠ 0 ∧ totalDegreeEqAeval θ c₀ x = u) => h
    refine ⟨fun u => l (σ u) ^ k * F (σ u), fun x a a' x' m m' e => ?_⟩
    have t1 := s1 _ ⟨x, a, a', rfl⟩
    obtain ⟨γ, v, rfl⟩ := (b.sep _ (mvPolynomialBound_3 t1.1) _ (mvPolynomialBound_3 m)).1 (lamInProof_9 (s2 _ ⟨x, a, a', rfl⟩) m'
      (congrFun (e.trans (s3Impl _ ⟨x, a, a', rfl⟩).symm)))
    beta_reduce
    generalize σ (totalDegreeEqAeval θ c₀ x) = s at *
    have e1 : θ (arithmeticAction γ s) c₀ = _ * θ s c₀ := (aevalMemSubmodule_2 c₀).2 γ v s (mvPolynomialBound_3 t1.1)
    have e2 : z (arithmeticAction γ s) i₀ = _ * z s i₀ := (valuationSubringValuation i₀).2 γ v s (mvPolynomialBound_3 t1.1)
    have J0Impl := ne_zero_pow K.succ_ne_zero (left_ne_zero_of_mul (e1.symm.trans_ne m'))
    rw [law γ v (t1.2 γ (subMembershipLePow M3Impl v) m) s (mvPolynomialBound_3 t1.1), ← mul_assoc, pow_mul, ← mul_pow, hl, hl, e1, e2]
    generalize D.castGt (γ.1.map Int.cast) s = J at J0Impl
    congr 2
    rw [mul_inv, mul_pow, mul_pow, inv_pow (J ^ (K + 1)), pow_right_comm J (K + 1), pow_succ (J ^ w)]
    have := pow_ne_zero w J0Impl
    generalize J ^ w = J' at this
    field_simp
  have sumGtNorm : ∀ x, D.GeneralPositionImpl B x → θ x c₀ ≠ 0 → ‖Φ (totalDegreeEqAeval θ c₀ x)‖ ≤ C * ‖fun i => eval (totalDegreeEqAeval θ c₀ x) (A i)‖ ^ k := fun x a a' => by
    rw [hΦ x a a' x a.1 a' rfl, a2 x (mvPolynomialBound_3 a.1), norm_mul, norm_pow, norm_smul, mul_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (valuationLePow x a) (by positivity)
  obtain ⟨C', hC'⟩ := evalLeSupport a1
  obtain ⟨α, β, hValuePos_27, hβ⟩ := ry _ _ (p * ∏ i ∈ T, MvPolynomial.X i) Φ (w * k) (C * C' ^ k) pr (fun q => by
      have : eval (totalDegreeEqAeval θ c₀ y₀) (p * ∏ i ∈ T, MvPolynomial.X i) = 0 := isHomogeneousDvdCastRingHom y₀ y0Impl n0 _ q
      simp only [map_mul, map_prod, eval_X, hp _ (mvPolynomialBound_3 y0Impl)] at this
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero n0)) (pow_ne_zero _ c2)) (Finset.prod_ne_zero_iff.2 fun i s =>
        div_ne_zero (Finset.prod_ne_zero_iff.1 n2Impl i s) n0) this) fun u m a => by
    obtain ⟨x, s1, s2, rfl⟩ := pts u m a
    refine ⟨(sumGtNorm x s1 s2).trans (by
      rw [mul_assoc, pow_mul, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hC' _) k) C0), ?_⟩
    obtain ⟨v, mv, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = x := ⟨_, (c.bij.2 x (mvPolynomialBound_3 s1.1)).1, (c.bij.2 x (mvPolynomialBound_3 s1.1)).2.1⟩
    obtain ⟨ψ, p1, p2, p3Impl⟩ := natDegreeEqQ D M _ θ 𝒯 M0 M3Impl b c c₀ v mv s2
    have analyticAtGtPolynomial := fun f (o : D.OpensDifferentiableAtToMulData f) => (differentiableAtGtTop f).1 o v mv
    have t := p1.continuousAt.tendsto
    rw [p2.self_of_nhds] at t
    refine ⟨fun u => l (c.pt (ψ u)) ^ k * F (c.pt (ψ u)), AnalyticAt.comp_of_eq (g := fun v => l (c.pt v) ^ k * F (c.pt v))
      (by simp only [hl]; exact (((((analyticAtGtPolynomial _ (aevalMemSubmodule_2 c₀).1.1).inv s2).pow w).mul ((analyticAtGtPolynomial _ (valuationSubringValuation i₀).1.1).pow K)).pow k).mul (analyticAtGtPolynomial _ hF.1))
      p1 p2.self_of_nhds, ?_⟩
    filter_upwards [p3Impl, (continuous_eval _).continuousAt.eventually_ne a, t.eventually (c.op.1.eventually_mem mv),
      t.eventually ((analyticAtGtPolynomial _ (aevalMemSubmodule_2 c₀).1.1).continuousAt.eventually_ne s2),
      ((c.analyticAtGtPolynomial.1 v mv).continuousAt.tendsto.comp t).eventually (lc _ s1)] with u q1Impl q2Impl q3Impl q4Impl q5 q6
    obtain ⟨x, r1, r2, rfl⟩ := pts u q6 q2Impl
    have e := q1Impl ⟨x, mvPolynomialBound_3 r1.1, r2, rfl⟩
    obtain ⟨γ, o, e'⟩ := (b.sep _ (mvPolynomialBound_3 r1.1) _ (c.bij.1 _ q3Impl).1).1 (lamInProof_9 r2 q4Impl (congrFun e))
    exact hΦ x r1 r2 _ (q5 ⟨γ, subMembershipLePow M3Impl o, x, r1.1, e'⟩) q4Impl e
  obtain ⟨Q, q1Impl, q2Impl⟩ := evalEqZero_7 (a := α) (k := k) ib pr hValuePos_27 A C0 fun u m a => by
    obtain ⟨x, s1, s2, rfl⟩ := pts u m (hβ u m a).1
    exact (hβ _ m a).2 ▸ sumGtNorm x s1 s2
  obtain ⟨mulIdentity_60, fa, b1Impl, b2Impl⟩ := hmgImpl G.grImpl aevalMemSubmodule_2 c₀ α
  obtain ⟨mulIdentity, fb, b3Impl, b4Impl⟩ := hmgImpl G.grImpl aevalMemSubmodule_2 c₀ β
  have hH := mul G.grImpl (finrankEqSubmodule G.grImpl (aevalMemSubmodule_2 c₀) (mulIdentity_60 + 1)) (finrankEqSubmodule G.grImpl (valuationSubringValuation i₀) (K * k + 1)) rfl
  refine ⟨_, _, mul G.grImpl b3Impl hH rfl, _, mul G.grImpl b1Impl (mul G.grImpl (finrankEqSubmodule G.grImpl (aevalMemSubmodule_2 c₀) (mulIdentity + 1 + w * k)) (valuationSubringValuation i₀) rfl) (by ring),
    by_contra fun s => (ir.2 _ _ _ b3Impl _ hH fun x m => by_contra fun e => s ⟨x, m, e⟩).elim (fun e => hValuePos_27 ?_)
      fun e => mul_ne_zero (pow_ne_zero _ n0) (pow_ne_zero _ n1) (e y₀ y0Impl), Q, q1Impl, fun x m a => ?_⟩
  · rintro _ ⟨x, ⟨m, a⟩, rfl⟩
    exact (mul_eq_zero.1 ((b4Impl x a).symm.trans (valueEqZero_335 b3Impl mvPolynomialBound_3 e x m))).resolve_left (pow_ne_zero _ a)
  obtain ⟨oneMemPow, powBoundInProof, oneBound⟩ := (mul_ne_zero_iff.1 a).imp_right mul_ne_zero_iff.1
  replace powBoundInProof := ne_zero_pow (Nat.succ_ne_zero _) powBoundInProof
  replace oneBound := ne_zero_pow (Nat.succ_ne_zero _) oneBound
  replace oneMemPow := right_ne_zero_of_mul ((b4Impl x powBoundInProof).symm.trans_ne oneMemPow)
  obtain ⟨tendstoGtAtTop, e⟩ := hβ _ (isHomogeneousDvdCastRingHom x m powBoundInProof) oneMemPow
  obtain ⟨x', r1, r2, addBound⟩ := pts _ (isHomogeneousDvdCastRingHom x m powBoundInProof) tendstoGtAtTop
  replace e := ((hΦ x' r1 r2 x m powBoundInProof addBound.symm).symm.trans (congrArg Φ addBound)).trans e
  have analyticAtInProof : l x ≠ 0 := (hl x).trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero powBoundInProof)) (pow_ne_zero _ oneBound))
  refine ⟨?_, fun t => ?_⟩
  · beta_reduce
    rw [b2Impl x powBoundInProof, b4Impl x powBoundInProof, ← (eq_div_iff oneMemPow).1 e, hl, mul_pow, ← pow_mul, ← pow_mul, inv_pow, pow_add _ _ (w * k)]
    have := pow_ne_zero (w * k) powBoundInProof
    generalize θ x c₀ ^ (w * k) = s at this
    field_simp
    ring
  · have := q2Impl _ (isHomogeneousDvdCastRingHom x m powBoundInProof) oneMemPow (t / l x)
    rwa [← e, a2 x (mvPolynomialBound_3 m), smul_smul, ← mul_assoc, ← mul_pow, div_mul_cancel₀ _ analyticAtInProof] at this

theorem traceMemSpan (cn : BasisAevalIdentityCondition) (ch : MonodromyFramework.BasisDifferentiableCondition) (minpolyIdentity : MonodromyFramework.CharZeroCardCondition) (matrixInProof_30 : AutomorphicForms.IsCompactIsOpenCondition) (isUnitComap : AutomorphicForms.Y.SubmoduleSubmoduleSubMembership) (injectiveIdentity : AutomorphicForms.MinpolyIdentitySliceCondition) (red : SubmoduleIsHomogeneousCondition) (boundedDegreePolynomial : SubringBaseCondition) (al : CharZeroFamCondition)
    (addBound_3 : PureShimura.F.LieSubmoduleCondition) (dimInProof_3 : PureShimura.F.LieSubmoduleSubmoduleCondition) (dimInProof_2 : PureShimura.F.LieValuationPrimesCondition) (c2 : PureShimura.F.C2Impl) (submoduleInProof_37 : PureShimura.F.RelBoundSubmoduleSubmoduleCondition) (fkImpl : PureShimura.F.IsCompactRelBoundCondition) (arrGt : PureShimura.F.IsOpenSubmoduleSubmoduleCondition) (ex : AdelicGaloisAction.SubmoduleSubmoduleSubmoduleCondition) (k2Impl : SiegelModularVarieties.F.ModelClosedConditionCondition_2)
    (natDegreeEqQ : Z.CardAlgOfSizeCondition) (ry : Z.IdealMvPolynomialCondition_28) (ib : Z.IdealMvPolynomialCondition_7) (dg : BinaryPolynomialIsAlgClosedCondition) (ind : BallAlgebraicIndependentCondition) : BaseVarSubMembershipCondition := by
  intro D w r z Δ M V y y₁ d E M0 M3Impl n m dl
  classical
  obtain ⟨c, -⟩ := ch D
  have z0 : ∀ Y ∈ submoduleInProof_2 (D.cenImpl V), ∀ v ∈ submoduleInProof_2 V, ad D.L ℝ Y *ᵥ v = 0 := fun Y a v b => by
    rw [L.mulVecDotProductEq, L.submoduleIff_4.1 a v b, neg_zero]
  have e0 : ∀ v ∈ submoduleInProof_2 V, ad D.L ℝ y₁ *ᵥ v = ad D.L ℝ y *ᵥ v := fun v b => sub_eq_zero.1 (by
    rw [← sub_mulVec, ← L.subIdentity, z0 _ m.2 v b])
  have n1 : D.SubSubmoduleCondition V y₁ := ⟨m.1, n.2.1, fun x a => by rw [e0 _ (L.submoduleMembership a)]; exact n.2.2 x a⟩
  have mvPolynomialInProof : ∀ {y y₁}, D.SubSubmoduleCondition V y → (∀ v ∈ submoduleInProof_2 V, ad D.L ℝ y₁ *ᵥ v = ad D.L ℝ y *ᵥ v) → submoduleInProof_2 V ⊓ D.pp y ≤ submoduleInProof_2 V ⊓ D.pp y₁ :=
    fun n e v a => ⟨a.1, neg_mem_iff.1 ⟨_, (e _ (L.wMembership n.2.2 v a.1)).trans (L.mulVecLinApplyMulVecMulVecEq n.1 a.2)⟩⟩
  have em : D.minpolyIdentity V y = D.minpolyIdentity V y₁ := by rw [Dt.minpolyIdentity, Dt.minpolyIdentity, (mvPolynomialInProof n e0).antisymm (mvPolynomialInProof n1 fun v b => (e0 v b).symm)]
  obtain ⟨Y, hMap_4, hMap_6⟩ := (ex D _ y₁ ((dimInProof_3 D _ y (addBound_3 D V y n).2.2.2.1).1 y₁ m).1 y).1 ⟨n.1, by
    rw [← neg_sub]; exact neg_mem m.2⟩
  have aevalMemSubmodule : StarCastGtCondition D (NormedSpace.exp (ad D.L ℝ Y)) := L.expMembership_2 D Y
  have fx : ∀ v ∈ submoduleInProof_2 V, NormedSpace.exp (ad D.L ℝ Y) *ᵥ v = v := fun v b => by
    rw [(N.AddMonoidHomLeftExpContinuousTheory.isNilpotentIdentity.1 _ _).1 0 v ((z0 Y hMap_4 v b).trans (zero_smul ℝ v).symm), Real.exp_zero, one_smul]
  have cm : ∀ γ ∈ D.subMembership 3, arithmeticAction γ '' D.submoduleSubmodule V y₁ = D.submoduleSubmodule V y₁ →
      NormedSpace.exp (ad D.L ℝ Y) * idealIdentity ℝ γ = idealIdentity ℝ γ * NormedSpace.exp (ad D.L ℝ Y) := fun γ u s => by
    obtain ⟨V₀, le, t, e⟩ := (dimInProof_2 D V y₁).1 n1
    have a := L.idealIdentityIdentity_3 (((canonicalHeights D 3).1 γ).1 u).1 Y
    rw [show idealIdentity ℝ γ *ᵥ Y = Y from (L.submoduleIff (W := LinearMap.eqLocus (idealIdentity ℝ γ).mulVecLin .id)).2 (fun v b =>
      (congrArg (· *ᵥ isAdicCompleteIdeal v) (matrixEqArithmeticAction γ)).symm.trans ((L.matrixIdentity_8 _ v).trans (congrArg isAdicCompleteIdeal ((c2 D V₀ y₁ γ u t (by rwa [e])).2 v
        (L.cenIff.2 fun x q => L.cenIff.1 b x (le q)))))) hMap_4] at a
    exact (Commute.exp_right a).symm
  generalize NormedSpace.exp (ad D.L ℝ Y) = g at hMap_6 aevalMemSubmodule fx cm
  have ir := (addBound_3 D V y₁ n1).2.2.2.2.2.2.2.1
  have hFinSuccEquivIdentity : MvPolynomialIsHomogeneousCondition_14 (finiteDimensionalAdjoin D (D.subMembership M)) _ := mulEqZeroImp ir ⟨_, yMemSubmoduleSubmodule_2 m.1⟩
  obtain ⟨j, χ, c1, ⟨y₀, y0Impl, c3Impl⟩, ofNatCond⟩ := elimInProof_7 red submoduleInProof_37 arrGt dimInProof_3 boundedDegreePolynomial al n1
  obtain ⟨δ, -, le, -, -, last⟩ := submoduleSubmoduleDistinct dg ind addBound_3 E ⟨M0, M3Impl, le_rfl, subMembershipLePow M3Impl⟩ n1 dl
  obtain ⟨-, -, -, finsuppStrictBound, wd⟩ := E.pos
  refine fun k => sumDistinctLtSuccOfLe (existsEqAddOneOfNeZeroNe_3 (grImpl D _) (mulEqZeroImp (addBound_3 D V y n).2.2.2.2.2.2.2.1 ⟨_, yMemSubmoduleSubmodule_2 n.1⟩) finsuppStrictBound
    (m := δ * (k + 1) ^ D.minpolyIdentity V y₁) fun f hf => ?_) subset_rfl subset_rfl (em ▸ Nat.mul_le_mul_right _ (le.trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))))
  have existsNumberFieldFinrank := fun i => existsNumberFieldFinrank cn matrixInProof_30 isUnitComap injectiveIdentity c E M0 M3Impl n1 aevalMemSubmodule fx cm (hf i)
  choose j H h1 G h2 h3 P h4 h5 using fun i => evalIdentity_110 minpolyIdentity natDegreeEqQ ry ib k2Impl boundedDegreePolynomial al fkImpl c E M0 M3Impl n1 hFinSuccEquivIdentity (baseSubMembershipSubset (subMembershipLePow M3Impl) c1) y0Impl c3Impl ofNatCond (existsNumberFieldFinrank i)
  have hH := inlMemInr (grImpl D _) Finset.univ fun i _ => h1 i
  have H0 : ∀ s : Finset _, ¬ ∀ x ∈ D.submoduleSubmodule V y₁, ∏ i ∈ s, H i x = 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => exact fun a => one_ne_zero (a y₀ y0Impl)
    | insert i s b ih =>
      simp only [Finset.prod_insert b]
      exact fun a => (hFinSuccEquivIdentity.2 _ _ _ (h1 i) _ (inlMemInr (grImpl D _) s fun i _ => h1 i) a).elim
        (fun a => (h3 i).elim fun x q => q.2 (a x q.1)) ih
  have e1 : ∀ i, ∀ x ∈ D.submoduleSubmodule V y₁, ∏ i, H i x ≠ 0 → G i x * ∏ l ∈ Finset.univ.erase i, H l x =
      idealInProof D g (w * k) (f i) x * ∏ i, H i x := fun i x q a => by
    rw [(h5 i x q (Finset.prod_ne_zero_iff.1 a i (Finset.mem_univ _))).1, mul_assoc,
      Finset.mul_prod_erase _ (fun l => H l x) (Finset.mem_univ i)]
  obtain ⟨a, a0, ha⟩ := last k _ (fun i x => G i x * ∏ l ∈ Finset.univ.erase i, H l x) _ hH
    (by_contra fun s => H0 _ fun x q => by_contra fun e => s ⟨x, q, e⟩) fun i => ⟨mul (grImpl D _) (h2 i)
      (inlMemInr (grImpl D _) _ fun l _ => h1 l) (by rw [add_right_comm, Finset.add_sum_erase _ j (Finset.mem_univ i)]), P i, h4 i,
      fun x q t s => by
        beta_reduce
        rw [e1 i x q s, ← mul_assoc, mul_div_cancel_right₀ _ s]
        exact (h5 i x q (Finset.prod_ne_zero_iff.1 s i (Finset.mem_univ _))).2 t⟩
  have e2 := (ir _ _ (AutomorphicForms.P.sumIdentity_5 Finset.univ fun i => (subalgebraInProof_6 D).smul_mem (existsNumberFieldFinrank i).1 (a i)).1 hH.1.1 fun x q =>
    (eq_or_ne (∏ i, H i x) 0).elim (mul_eq_zero_of_right _) fun s => (Finset.sum_mul _ _ _).trans
      ((Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).trans (congrArg _ (e1 i x q s).symm)).trans (ha x q))).resolve_right (H0 _)
  refine ⟨a, a0, fun x q => ?_⟩
  have u := aevalMemSubmodule.1.1
  have q1Impl := ((cn D).2.1 g aevalMemSubmodule).1.2 x q.1
  have e3Impl : g *ᵥ g⁻¹ *ᵥ x = x := by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
  have := e2 (g⁻¹ *ᵥ x) ⟨q1Impl, by
    rw [mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 u) (show g *ᵥ (g⁻¹ *ᵥ x - y₁) = g *ᵥ (x - y) by
      rw [fx _ q.2, mulVec_sub, e3Impl, ← hMap_6])]
    exact q.2⟩
  simp only [Pi.smul_apply, smul_eq_mul, idealInProof, e3Impl, mul_div_assoc', ← Finset.sum_div] at this
  exact (div_eq_zero_iff.1 this).resolve_right (pow_ne_zero _ (castGtDistinct cn aevalMemSubmodule q1Impl).1)

end PureShimura.SpecialClosureComplexity.BallDifferentiableOnCondition

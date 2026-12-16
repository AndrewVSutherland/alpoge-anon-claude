import P.PureShimuraBounds.CanonicalModels.MonotoneIterateOfIdLeVal
import P.PureShimuraBounds.ModelsAndOptimalHeights.ValuationLtOne
import P.PureShimuraBounds.CanonicalModels.ArithmeticAction
import P.PureShimuraVarieties.GaloisActionOnPoints.OfRealHomMulVecInjective
import P.PureShimuraVarieties.GaloisActionOnPoints.SubgroupSubMembershipCondition

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.CanonicalModels.ContinuousIdMapMatrixApplyTheory
open PureShimura PureShimuraBounds.K Matrix Filter Topology
variable {D : Dt} {R : ℕ}
theorem logLeFinrank : {p : FlipCondition D.n ℂ | p * p = p ∧ ∀ x, ad D.L ℂ x * p = p * ad D.L ℂ x}.Countable := by
  have : SecondCountableTopology (FlipCondition D.n ℂ) := inferInstanceAs (SecondCountableTopology (Fin D.n → Fin D.n → ℂ))
  have := (discreteTopology_subtype_iff (S := {p : FlipCondition D.n ℂ | p * p = p ∧ ∀ x, ad D.L ℂ x * p = p * ad D.L ℂ x})).2 fun p ⟨a, b⟩ => by
    have k : Continuous fun x : FlipCondition D.n ℂ => (1 - (x - p) * (x - p)).det :=
      (continuous_const.sub ((continuous_id.sub continuous_const).matrix_mul (continuous_id.sub continuous_const))).matrix_det
    refine inf_principal_eq_bot.2 (eventually_nhdsWithin_iff.2 (((k.continuousAt (x := p)).eventually_ne (y := 0) (by simp)).mono
      fun x n m ⟨a', b'⟩ => m (sub_eq_zero.1 (((isUnit_iff_isUnit_det _).2 n.isUnit).mul_left_eq_zero.1 ?_))))
    have c : p * x = x * p := GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.subalgebraMatrix.specIdentity_2 b b'
    have e1 : x * (x * p) = x * p := by rw [← mul_assoc, a']
    have e2 : p * (x * p) = x * p := by rw [← c, ← mul_assoc, a]
    simp only [mul_sub, sub_mul, mul_one, a, a', c, e1, e2]
    abel
  exact Set.countable_coe_iff.1 (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)
theorem submoduleCardGt_2 (h : mvPowerSeries_3 D R) {p : FlipCondition D.n ℂ} (a : p * p = p) (b : ∀ x, ad D.L ℂ x * p = p * ad D.L ℂ x) (i j) : IsAlgebraicSubringCondition (A 4 R) (p i j) := by
  have : submoduleInProof_25 (cardGt h.1) D.L 0 := ⟨h.2.1⟩
  have d : ElimCardValuationSubringCondition (A 1 R) fun q : Unit × FlipCondition D.n ℂ => q.2 * q.2 = q.2 ∧ ∀ x, ad D.L ℂ x * q.2 = q.2 * ad D.L ℂ x := addSubmonoidImp h.1
  have c : contDiffAtEqFderiv ℂ (FlipCondition D.n ℂ) ≤ A 1 R := containsSpecialLinearIntermediate h.1 _
  have r : SubmoduleMatrixCondition ℂ (A 2 (A 1 R)) () p := ((ForAllDataInProof.intermediateFieldInProof_10 Unit _ _ ((sAImpl h.1).factorialBoundIdentity 1) (Nat.zero_le _) c _ d () () p ⟨a, b⟩).2 logLeFinrank).1
  rw [addIdentity_20] at r
  have t : MvPolynomialMatrixCondition ℂ (A 1 (A 3 R)) p := ForAllDataInProof.algebraicIndependentAlgebraic_2.1 Unit _ _ ((sAImpl h.1).factorialBoundIdentity 3) (Nat.zero_le _) (c.trans (monotoneIterateOfIdLeLtAckRightLe_2 (by omega) R)) _ _ (·.elim) r
  rw [addIdentity_20] at t
  exact t (i, j, ())
theorem ofRealHomInProof_2 (h : mvPowerSeries_3 D R) {k : Type} [Field k] (f : k →+* ℂ) {p : FlipCondition D.n k} (c : GaloisActionOnPoints.EqLocusMemConsSelfTheory.subalgebraMatrix p) (i j) : IsAlgebraicSubringCondition (A 4 R) (p i j) :=
  P.memLiftsLiftsIffCoeffLifts f (submoduleCardGt_2 h (c.map f).id (fun x => ((c.map f).r x).trans ((c.map f).l x).symm) i j)
theorem ofRealHomInProof_3 (epsilonMulVecMulVec : GaloisActionOnPoints.OfRealCondition) : SubringAevalIffCondition_2 (A 20) := fun _ R _ h e i j => impOfNatLe (ofRealHomInProof_2 h Complex.ofRealHom (GaloisActionOnPoints.EventuallyMemNhdsWithinIffEqOrNeTheory.ofRealIdentity_6 epsilonMulVecMulVec e) i j) (monotoneIterateOfIdLeLtAckRightLe_2 (by omega) R)

theorem rel {ι τ : Type} [Fintype ι] (b : ContainsSpecialLinearImpl R) (l : Fintype.card (Option ι) ≤ R) (w : Option ι → τ → ℚ) (hw : ∀ o t, IsAlgebraicSubringCondition R (w o t))
    {c : ι → ℚ} (e : ∀ t, ∑ j, c j * w (some j) t = w none t) :
    ∃ c : ι → ℚ, (∀ t, ∑ j, c j * w (some j) t = w none t) ∧ ∀ j, ∃ z : ℤ, ((A 1 R).factorial : ℚ) * c j = z := by
  have u : ∀ x : Option ι → ℚ, (∀ l ∈ Set.range fun t o => (w o t : ℂ), l ⬝ᵥ (fun i => (x i : ℂ)) = 0) ↔
      ∀ t, w none t * x none + ∑ j, w (some j) t * x (some j) = 0 := fun x => Set.forall_mem_range.trans (forall_congr' fun t => by
    rw [dotProduct, Fintype.sum_option]; norm_cast)
  obtain ⟨x, ⟨x1, x2Impl⟩, powBoundInProof_2⟩ := (ForAllDataInProof.intermediateFieldSubalgebraGt_2 (Option ι) R (Set.range fun t o => (w o t : ℂ)) b l (by
    rintro _ ⟨t, rfl⟩ o; exact P.algebraMapIff_2 (Rat.castHom ℂ) (hw o.1 t))).2 (.X none) (by
      rw [MvPolynomial.totalDegree_X]; exact le_trans (by norm_num) b) ⟨fun o => o.elim (-1) c, (u _).2 fun t => by
        simp only [Option.elim, mul_comm (w _ t), e]; ring, by simp⟩
  rw [MvPolynomial.eval_X, Rat.cast_ne_zero] at powBoundInProof_2
  choose y hy using fun o => (⟨_, (Rat.den_eq_one_iff _).1 (x2Impl o).1⟩ : ∃ z : ℤ, (z : ℚ) = x o)
  refine ⟨fun j => -x (some j) / x none, fun t => ?_, fun j => ?_⟩
  · refine mul_right_cancel₀ powBoundInProof_2 ?_
    rw [eq_neg_of_add_eq_zero_left ((u x).1 x1 t), Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  · have a := (x2Impl none).2
    rw [← hy] at a powBoundInProof_2
    have a' : |y none| ≤ A 1 R := by exact_mod_cast a
    obtain ⟨q, hq⟩ := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 (Int.cast_ne_zero.1 powBoundInProof_2))
      (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le a'))))
    refine ⟨-(q * y (some j)), ?_⟩
    show _ * (-x (some j) / x none) = _
    rw [← Int.cast_natCast, hq, ← hy none, ← hy (some j)]
    push_cast
    field_simp
theorem submoduleBound_102 {n b : ℕ} {Γ : Subgroup (memPts n)} (nb : n ≤ b) (b0Impl : 1 ≤ b) (gen : Γ ≤ Subgroup.closure {γ ∈ Γ | subringMvPolynomial b γ}) :
    Submodule.span ℚ ((fun γ => algebraMapIffMul γ - 1) '' (Γ : Set (memPts n))) ≤
      Submodule.span ℚ ((fun γ => algebraMapIffMul γ - 1) '' {γ ∈ Γ | ∀ i j, |γ.1 i j| ≤ ((b * b) ^ (n * n + 1) : ℕ)}) := by
  obtain ⟨W, hW⟩ : ∃ W : ℕ → Submodule ℚ (FlipCondition n ℚ), ∀ k, W k =
    Submodule.span ℚ ((fun γ => algebraMapIffMul γ - 1) '' {γ ∈ Γ | ∀ i j, |γ.1 i j| ≤ ((b * b) ^ (k + 1) : ℕ)}) := ⟨_, fun _ => rfl⟩
  have finsuppAntidiagIffDegree : Monotone W := fun k l q => by
    rw [hW, hW]
    exact Submodule.span_mono (Set.image_mono fun γ m => ⟨m.1, fun i j => (m.2 i j).trans
      (Int.ofNat_le.2 (Nat.pow_le_pow_right (Nat.mul_pos b0Impl b0Impl) (Nat.succ_le_succ q)))⟩)
  obtain ⟨k, k1Impl, k2Impl⟩ : ∃ k ≤ n * n, W (k + 1) ≤ W k := by_contra fun z => by
    have a : ∀ k ≤ n * n + 1, k ≤ Module.finrank ℚ (W k) := fun k => k.rec (fun _ => Nat.zero_le _) fun k ih l =>
      (ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (finsuppAntidiagIffDegree k.le_succ) fun q => z ⟨k, by omega, q⟩))
    have := (a _ le_rfl).trans (Submodule.finrank_le _)
    simp [Module.finrank_matrix] at this
  have st : ∀ s ∈ Γ, (∀ i j, |s.1 i j| ≤ b) → ∀ γ, algebraMapIffMul γ - 1 ∈ W k → algebraMapIffMul (s * γ) - 1 ∈ W k := fun s m q γ x => by
    have s1 : algebraMapIffMul s - 1 ∈ W k := finsuppAntidiagIffDegree k.zero_le (by
      rw [hW]
      exact Submodule.subset_span ⟨s, ⟨m, fun i j => (q i j).trans (Int.ofNat_le.2 (by simpa using Nat.le_mul_self b))⟩, rfl⟩)
    have id : ∀ γ, algebraMapIffMul (s * γ) - 1 = algebraMapIffMul s * (algebraMapIffMul γ - 1) + (algebraMapIffMul s - 1) := fun γ => by
      rw [show algebraMapIffMul (s * γ) = algebraMapIffMul s * algebraMapIffMul γ from L.idealIdentityIdentity_2 _ _, mul_sub, mul_one, sub_add_sub_cancel]
    have : W k ≤ (W k).comap (LinearMap.mulLeft ℚ (algebraMapIffMul s)) := (hW k).trans_le (Submodule.span_le.2 (by
      rintro _ ⟨δ, ⟨d1, d2⟩, rfl⟩
      refine (Submodule.add_mem_iff_left _ s1).1 ((id δ).subst (motive := (· ∈ W k)) (k2Impl ?_))
      rw [hW]
      refine Submodule.subset_span ⟨s * δ, ⟨mul_mem m d1, fun i j => ?_⟩, rfl⟩
      rw [Units.val_mul, mul_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun l _ => (abs_mul _ _).trans_le
        (mul_le_mul (q i l) (d2 l j) (abs_nonneg _) (Nat.cast_nonneg _))).trans ?_)
      rw [Finset.card_fin, nsmul_eq_mul, pow_succ' (b * b) (k + 1), ← mul_assoc]
      exact_mod_cast Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ nb)))
    rw [id]
    exact add_mem (this x) s1
  rw [← hW]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨γ, m, rfl⟩
  refine finsuppAntidiagIffDegree k1Impl (Subgroup.closure_induction_left (p := fun γ _ => algebraMapIffMul γ - 1 ∈ W k) ?_ (fun s a γ _ => st s a.1 (fun i j => (a.2 i j).1) γ)
    (fun s a γ _ => st _ (inv_mem a.1) (fun i j => (a.2 i j).2) γ) (gen m))
  rw [show algebraMapIffMul (1 : memPts n) = 1 from L.idealIdentityEqOne, sub_self]
  exact zero_mem _
open GaloisActionOnPoints in
theorem casesZero_3 (addBound_3 : F.LieSubmoduleCondition) (valuationLePow : ExistsPowMemOfRelIndexNeZeroNeOrEqTheory.AnalyticOnNhdMetricCondition) (epImpl : IsAlgebraicSubringCondition_2) (epsilonMulVecMulVec : OfRealCondition) (el : IsAlgebraicSubDepCondition) (fx : CharZeroIsAlgClosedCondition) (mapDomainEqDegree : InjectiveSubringMonomialCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (lieClosure : F.LieClosureCondition)
    (h : mvPowerSeries_3 D R) (gen : SubMembershipSubgroupCondition D 3 R) {e} (he : SubmoduleSpanCondition_4 D e) : ∃ N₀, 0 < N₀ ∧ N₀ ≤ A 7 R ∧ MapTraceIntCastEqIntCastIffDvdSubTheory.ValMulIsPreconnectedConnectedTheory.SubgroupSubMembershipCondition_2 D e N₀ := by
  obtain ⟨V, t, s, sp⟩ := valuationLePow D 3 three_pos dvd_rfl
  obtain ⟨π, p, coeffIffRange⟩ := MapTraceIntCastEqIntCastIffDvdSubTheory.inlGtInr addBound_3 epImpl epsilonMulVecMulVec he t s
  have r1 : 1 ≤ R := le_trans (by norm_num) h.1
  obtain ⟨g, g1, g2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ
    ((fun γ => algebraMapIffMul γ - 1) '' {γ ∈ D.subMembership 3 | ∀ i j, |γ.1 i j| ≤ ((R * R) ^ (D.n * D.n + 1) : ℕ)})
  have hEqInProof_40 := fun i => (Submodule.mem_span_range_iff_exists_fun ℚ).1 (g2.ge (submoduleBound_102 h.2.1.1 r1 gen.1 (sp _ (coeffIffRange (Pi.single i 1)))))
  have matrixIdentity_5 := (Submodule.finrank_le (Submodule.span ℚ ((fun γ => algebraMapIffMul γ - 1) '' {γ ∈ D.subMembership 3 | ∀ i j, |γ.1 i j| ≤
    ((R * R) ^ (D.n * D.n + 1) : ℕ)}))).trans_eq (show _ = D.n * D.n by simp [Module.finrank_matrix])
  choose γ gcdInProof_2 gcdInProof_3 using g1
  have : submoduleInProof_25 (cardGt h.1) D.L 0 := ⟨h.2.1⟩
  have n1 : D.n * D.n + 1 ≤ A 1 R := containsSpecialLinearIntermediate h.1 _
  have n2Impl : (R * R) ^ (D.n * D.n + 1) ≤ A 1 R := containsSpecialLinearIntermediate h.1 _
  have toNNRealSubmodule : IsAlgebraicSubringCondition (A 1 R) (isKillingDistinct D.L ℂ).det := impOfNatLe (K.integralBound (K := ℂ) (cardGt h.1) 99 (b := (isKillingDistinct D.L ℂ).det) (by decide) ()) (cardGtMvPolynomial h.1 99)
  have totalDegreeEqElim : ∀ (S : Type) [CommRing S], (isKillingDistinct D.L S).det = ((isKillingDistinct D.L ℤ).det : ℤ) := fun S _ => (Int.cast_det (isKillingDistinct D.L ℤ)).symm
  have powBoundInProof_3 := ((ForAllDataInProof.denIsIntegral _ _ toNNRealSubmodule).2.2.2.2.2.2 ((isKillingDistinct D.L ℤ).det : ℤ) ((totalDegreeEqElim ℂ).trans (Rat.cast_intCast _).symm)).2
  rw [Rat.num_intCast] at powBoundInProof_3
  have b4Impl : ContainsSpecialLinearImpl (A 4 R) := (sAImpl h.1).factorialBoundIdentity 4
  have addLePow : ∀ i a b, IsAlgebraicSubringCondition (A 5 R) (ad D.L ℚ (π *ᵥ Pi.single i 1) a b) := fun i a b => by
    have : submoduleInProof_25 (cardGt b4Impl) D.L 0 := ⟨(ofNatLeSubsemiringDep h (rBound_3 4 R)).2.1⟩
    have : CsImpl ℚ (cardGt b4Impl) π 0 := .sNeMass (ofRealHomInProof_2 h (Rat.castHom ℂ) p.ce)
    exact impOfNatLe (K.integralBound (K := ℚ) (cardGt b4Impl) 99 (b := ad D.L ℚ (π *ᵥ Pi.single i 1)) (by decide) (a, b, ())) ((cardGtMvPolynomial b4Impl 99).trans_eq (addIdentity_20 1 4 R))
  have mulLePow_4 : ∀ j a b, IsAlgebraicSubringCondition (A 5 R) (g j a b) := fun j a b => by
    have b1Impl : ContainsSpecialLinearImpl (A 1 R) := (sAImpl h.1).factorialBoundIdentity 1
    have : ∀ x y, mulIdentity (cardGt b1Impl) ((γ j).1 x y).natAbs 0 := fun x y => .mulIdentityNatAbs (((gcdInProof_2 j).2 x y).trans (Int.ofNat_le.2 n2Impl))
    have : mulIdentity (cardGt b1Impl) D.n 0 := ⟨h.2.1.1.trans (rBound_3 1 R)⟩
    rw [← gcdInProof_3]
    exact impOfNatLe (K.integralBound (K := ℚ) (cardGt b1Impl) 99 (b := ((γ j).1.map (Int.cast : ℤ → ℚ) - 1 : FlipCondition D.n ℚ)) (by decide) (a, b, ()))
      (((cardGtMvPolynomial b1Impl 99).trans_eq (addIdentity_20 1 1 R)).trans (monotoneIterateOfIdLeLtAckRightLe_2 (by omega) R))
  have k : ∀ i, ∃ c : _ → ℚ, ∑ j, c j • g j = ad D.L ℚ (π *ᵥ Pi.single i 1) ∧ ∀ j, ∃ z : ℤ, ((A 6 R).factorial : ℚ) * c j = z := fun i => by
    obtain ⟨c, hc⟩ := hEqInProof_40 i
    obtain ⟨c', c1, c2⟩ := rel (R := A 5 R) ((sAImpl h.1).factorialBoundIdentity 5) (by
      rw [Fintype.card_option, Fintype.card_fin]; exact (Nat.succ_le_succ matrixIdentity_5).trans (n1.trans (monotoneIterateOfIdLeLtAckRightLe_2 (by omega) R)))
      (fun o (t : Fin D.n × Fin D.n) => o.elim (ad D.L ℚ (π *ᵥ Pi.single i 1)) g t.1 t.2) (fun o t => o.rec (addLePow i _ _) fun j => mulLePow_4 j _ _)
      (c := c) fun t => (Matrix.sum_apply _ _ _ fun j => c j • g j).symm.trans (congrFun₂ hc t.1 t.2)
    rw [addIdentity_20] at c2
    exact ⟨c', Matrix.ext fun a b => (Matrix.sum_apply _ _ _ _).trans (c1 (a, b)), c2⟩
  choose c c1 z c2 using k
  have d0 : (isKillingDistinct D.L ℚ).det ≠ 0 := L.detNeZero D.mem
  have inlInr_2 : 0 < (A 6 R).factorial * ((isKillingDistinct D.L ℤ).det.natAbs * (isKillingDistinct D.L ℤ).det.natAbs) :=
    Nat.mul_pos (Nat.factorial_pos _) (mul_self_pos.2 (Int.natAbs_ne_zero.2 (Int.cast_ne_zero.1 (totalDegreeEqElim ℚ ▸ d0))))
  refine ⟨_, inlInr_2, ?_, MapTraceIntCastEqIntCastIffDvdSubTheory.ValMulIsPreconnectedConnectedTheory.powerSeriesMulPos epImpl epsilonMulVecMulVec el fx mapDomainEqDegree dimInProof_2 lieClosure t s p coeffIffRange (g := fun _ => g) (γ := fun _ => γ) c1 (fun _ j => (gcdInProof_2 j).1)
    (fun _ => gcdInProof_3) inlInr_2 (C := fun i j => (z i j * (isKillingDistinct D.L ℤ).det) • (isKillingDistinct D.L ℤ).adjugate) fun i j => ?_⟩
  · have phiInProof : ContainsSpecialLinearImpl (A 6 R) := (sAImpl h.1).factorialBoundIdentity 6
    have : mulIdentity (cardGt phiInProof) (isKillingDistinct D.L ℤ).det.natAbs 0 := .mulIdentityNatAbs (powBoundInProof_3.trans (Int.ofNat_le.2 (monotoneIterateOfIdLeLtAckRightLe_2 (j := 1) (k := 6) (by omega) R)))
    exact (containsSpecialLinearIntermediate phiInProof _).trans_eq (addIdentity_20 1 6 R)
  · rw [map_zsmul, RingHom.map_adjugate, show (Int.castRingHom ℚ).mapMatrix (isKillingDistinct D.L ℤ) = isKillingDistinct D.L ℚ from rfl, inv_def, Ring.inverse_eq_inv',
      smul_smul, ← Int.cast_smul_eq_zsmul ℚ, Nat.cast_mul, ← Int.cast_natCast (_ * _), Int.natAbs_mul_self, Int.cast_mul, Int.cast_mul,
      ← c2, ← totalDegreeEqElim ℚ]
    congr 1
    field_simp

end PureShimuraBounds.CanonicalModels.ContinuousIdMapMatrixApplyTheory

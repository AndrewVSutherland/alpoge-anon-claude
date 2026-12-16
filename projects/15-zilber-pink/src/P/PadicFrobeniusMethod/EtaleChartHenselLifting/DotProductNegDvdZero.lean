import P.PadicFrobeniusMethod.EtaleChartHenselLifting.SubmoduleSubmonoidEnd

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.IsOpenConvexCondition
open Matrix PadicFrobenius PadicFrobenius.FrobeniusMatrices
open PureShimura.FrobeniusLifts (PadEtaleLamValuationBoundLeData valuationBound_17 elimMono_2 flatInProof_2 spanInProof_3 atomBound spanInProof_2 flatStarIdentity Et cEqZero)
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Ideal (span mem_span_singleton mem_span_singleton_self)
variable {n l m m' p N k : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ Λ' : ChevalleyGroups.LtImpl l} {R R' A B W : Type} [CommRing R] [CommRing R']
  [CommRing A] [CommRing B] [CommRing W] {a : HasDerivAtCondition n m R} {b : HasDerivAtCondition n m' R'} {x x' : R →+* A} {φ : A →+* A} {g g' G G' Y Γ : FlipCondition n A}
  {Z Z' : MatrixMvPolynomialCondition n A}

variable (H μ) in
def Dv (s : ℤ) (c : A) (g : FlipCondition n A) : Prop := ∀ i j, s ≤ H.wt i ⬝ᵥ μ - H.wt j ⬝ᵥ μ → c ∣ g i j
variable {s : ℤ} {c : A} {u : FlipCondition n A} {ν : Fin l → ℤ}
theorem Dv.matrixIdentity_5 (f : AddSubgroupMonoEqZeroOfNegEqZeroOf H (-μ) g) (h : Dv H μ s c g') : Dv H μ s c (g * g') := fun i j q => by
  rw [Matrix.mul_apply]
  refine Finset.dvd_sum fun r _ => ?_
  by_cases e : g i r = 0
  · rw [e, zero_mul]; exact dvd_zero _
  · have := mt (f i r) e
    rw [dotProduct_neg, dotProduct_neg] at this
    exact (h r j (by omega)).mul_left _
theorem Dv.matrixInProof_6 (h : Dv H μ s c g) (f : AddSubgroupMonoEqZeroOfNegEqZeroOf H (-μ) g') : Dv H μ s c (g * g') := fun i j q => by
  rw [Matrix.mul_apply]
  refine Finset.dvd_sum fun r _ => ?_
  by_cases e : g' r j = 0
  · rw [e, mul_zero]; exact dvd_zero _
  · have := mt (f r j) e
    rw [dotProduct_neg, dotProduct_neg] at this
    exact (h i r (by omega)).mul_right _
theorem Dv.add (h : Dv H μ s c g) (h' : Dv H μ s c g') : Dv H μ s c (g + g') := fun i j q => (h i j q).add (h' i j q)
theorem valuationIff (f : AddSubgroupMonoEqZeroOfNegEqZeroOf H (-μ) g) : Dv H μ 1 c g := fun i j q => by
  rw [f i j (by simp only [dotProduct_neg]; omega)]; exact dvd_zero c
theorem Dv.zMembership (P : IsRegularIsAdicCompleteCondition p A) (h : ∀ k, Dv H μ 1 ((p : A) ^ k) g) : AddSubgroupMonoEqZeroOfNegEqZeroOf H (-μ) g := fun i j q => by
  have := P.2
  refine cEqZero (I := idealValuationSubring p A) fun k => ?_
  rw [dotProduct_neg, dotProduct_neg] at q
  rw [Ideal.span_singleton_pow, mem_span_singleton]; exact h k i j (by omega)
theorem Dv.subAddCancelZMembership (P : IsRegularIsAdicCompleteCondition p A) (h : ∀ k, Dv H μ 1 ((p : A) ^ k) (g - 1)) : AddSubgroupMonoEqZeroOfNegEqZeroOf H (-μ) g :=
  sub_add_cancel g 1 ▸ Dv.zMembership P fun k => (h k).add (valuationIff (diagonalInProof _))
theorem powDivisibility_57 (d : KillKillData A) (h : (p : A) ^ k ∣ c) : (p : A) ^ k ∣ d c := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨d z, by rw [← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]⟩
theorem mvPowerSeriesIffCoeff (f : A →+* B) (h : (p : A) ^ k ∣ c) : (p : B) ^ k ∣ f c := by simpa using map_dvd f h
theorem subDotProductDvdZero (P : IsRegularIsAdicCompleteCondition p A) (z : SubmoduleCondition H μ Λ Z) : AddSubgroupMonoEqZeroOfNegEqZeroOf H (-μ) (ex H Z) ∧ Dv H μ 0 c (ex H Z - 1) := by
  have h : ∀ c, Dv H μ 0 c (ad H.L A Z) := fun c i j q => by
    rw [show ad H.L A Z i j = 0 from by_contra fun e => by
      have : _ ⬝ᵥ μ = -1 := TwoFamGenSymData.lo z i j e
      rw [sub_dotProduct] at this; omega]
    exact dvd_zero c
  have h' : ∀ c, Dv H μ 0 c (ex H Z - 1) := fun c => by
    rw [ex, add_assoc, add_sub_cancel_left, sq]
    exact (h c).add fun i j q => ((h c).matrixInProof_6 (Dv.zMembership P fun _ i j q => h _ i j (by omega)) i j q).mul_left _
  exact ⟨Dv.subAddCancelZMembership P fun _ i j q => h' _ i j (by omega), h' c⟩
theorem isIntegralToSubring (ok : a.SubringLamCondition p H μ Λ) (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) {u : FlipCondition n R} (hu : DerivationSubmoduleDiagonalCondition H (ChevalleyGroups.evalGt ⊤ μ) u) (e : a.G = derivationSubmodule p H μ R * u)
    (s0 : 0 ≤ s) (k : ℕ) (h : ∀ i, Dv H μ s ((p : R) ^ k) (u.map (a.d i))) (i) : Dv H μ s ((p : R) ^ k) (ad H.L R (a.A i)) := by
  induction k generalizing i with
  | zero => exact fun _ _ _ => (pow_zero (p : R)).symm ▸ one_dvd _
  | succ k ih =>
    have ih := ih fun i a b q => (pow_dvd_pow _ k.le_succ).trans (h i a b q)
    choose r hr using fun j => show (p : R) ∣ a.d i (a.φ (a.t j)) by
      obtain ⟨v, hvImpl⟩ := mem_span_singleton.1 (ok.pad.2 (a.t j))
      rw [sub_eq_iff_eq_add.1 hvImpl, map_add, Derivation.leibniz_pow, ← nsmul_eq_mul, map_nsmul, ← smul_add, nsmul_eq_mul]
      exact dvd_mul_right _ _
    have f := ok.flat i
    rw [e, PureShimura.FrobeniusLifts.addSubgroupLam.mulEqAdd_6, show (derivationSubmodule p H μ R).map (a.d i) = 0 by ext; simp [derivationSubmodule, diagonal_apply, apply_ite (a.d i)], zero_mul, zero_add,
      mul_assoc, ← mul_add, PureShimura.FrobeniusLifts.sumIdentity_176 (x := a.φ), ← derivationSubmoduleIdentity_5 hu, ← mul_assoc] at f
    simp only [hr, mul_smul, ← Finset.smul_sum, smul_mul_assoc (p : R) _ u] at f
    have hM := Dv.matrixInProof_6 (s := s) (g := ∑ j, r j • (ad H.L R (a.A j)).map a.φ) (fun b c q => by
      rw [Matrix.sum_apply]; exact Finset.dvd_sum fun j _ => (mvPowerSeriesIffCoeff a.φ (ih j b c q)).mul_left _) (subMembership.1 hu).2.2
    rw [← nonsing_inv_mul_cancel_left u (ad H.L R (a.A i)) (analyticAtGtDet hu)]
    refine .matrixIdentity_5 (insertDistinct (subMembership.1 hu).2.2 (analyticAtGtDet hu)) fun b c q => (dvd_add_right (h i b c q)).1 ?_
    have f := congrFun (congrFun f b) c
    have := abs_le.1 (w b)
    rw [derivationSubmodule, diagonal_mul, mul_diagonal, show (1 - H.wt c ⬝ᵥ μ).toNat = (H.wt b ⬝ᵥ μ - H.wt c ⬝ᵥ μ).toNat + (1 - H.wt b ⬝ᵥ μ).toNat by
      omega, pow_add, ← mul_assoc, mul_comm] at f
    rw [← Matrix.add_apply, (ok.pad.1.1.pow _).2 f, pow_succ']
    exact (mul_dvd_mul_left _ (hM b c q)).mul_right _
theorem matrixNeZero (f : ∀ i, AddSubgroupMonoEqZeroOfNegEqZeroOf H (-μ) (ad H.L R (a.A i))) (h : ∀ i, Dv H μ s ((p : R) ^ k) (ad H.L R (a.A i))) (w) :
    (AddSubgroupMonoEqZeroOfNegEqZeroOf H (-μ) (supportMemIdeal H a w) ∧ ∀ d : KillKillData R, Dv H μ s ((p : R) ^ k) ((supportMemIdeal H a w).map d)) ∧
      (w ≠ [] → Dv H μ s ((p : R) ^ k) (supportMemIdeal H a w)) := by
  induction w with
  | nil => exact ⟨⟨diagonalInProof _, fun d => by rw [supportMemIdeal, mulOneValuationLe]; exact fun _ _ _ => dvd_zero _⟩, fun c => (c rfl).elim⟩
  | cons i w ih =>
    have z := (ih.1.2 (a.d i)).add (.matrixIdentity_5 ih.1.1 (h i))
    exact ⟨⟨fun b c q => by rw [supportMemIdeal, Matrix.add_apply, Matrix.map_apply, ih.1.1 b c q, map_zero, mulEqSubmodule ih.1.1 (f i) b c q, add_zero],
      fun d b c q => powDivisibility_57 d (z b c q)⟩, fun _ => z⟩
theorem andFilter_2 (t : PrimrecPrimrecRelCondition H a (idealValuationSubring p A) x x' Y) (h : ∀ w ≠ [], Dv H μ s ((p : R) ^ k) (supportMemIdeal H a w)) : Dv H μ s ((p : A) ^ k) (Y - 1) := by
  intro i j e
  obtain ⟨q, q1Impl, q2Impl⟩ := t.2
  obtain ⟨M, u, v⟩ := ((q2Impl k).and (Filter.eventually_gt_atTop 0)).exists
  have u := u i j
  rw [Ideal.span_singleton_pow, mem_span_singleton, ← Finset.add_sum_erase _ _ (a := 0) (by simp [v]), show q 0 = 1 by simpa using q1Impl 0,
    show ((List.finRange m).flatMap fun i => List.replicate ((0 : Fin m → ℕ) i) i) = [] by simp, supportMemIdeal,
    Matrix.map_one _ (map_zero x) (map_one x), one_smul, ← sub_sub, Matrix.sub_apply, Matrix.sum_apply] at u
  exact (dvd_sub_left (Finset.dvd_sum fun J hJImpl => (mvPowerSeriesIffCoeff x (h _ (fun c => Finset.ne_of_mem_erase hJImpl (funext fun r =>
    List.replicate_eq_nil_iff r |>.1 (List.flatMap_eq_nil_iff.1 c r (List.mem_finRange r)))) i j e)).mul_left _)).1 u
theorem mulEqLinearMap (h : affineHeightIdeal p k g 1) (h' : affineHeightIdeal p k g' 1) : affineHeightIdeal p k (g * g') 1 := fun i j => by
  rw [← sub_add_sub_cancel _ (1 * g'), ← sub_mul, one_mul, Matrix.add_apply, Matrix.mul_apply]
  exact add_mem (sum_mem fun r _ => Ideal.mul_mem_right _ _ (h i r)) (h' i j)
theorem matrixMapOne_2 (h : affineHeightIdeal p k g 1) (f : A →+* B) : affineHeightIdeal p k (g.map f) 1 := fun i j => by
  rw [← Matrix.map_one f (map_zero f) (map_one f), ← Matrix.map_sub _ (map_sub f)]
  exact mem_span_singleton.2 (mvPowerSeriesIffCoeff f (mem_span_singleton.1 (h i j)))
theorem negNeZeroPowIdentity (z : SubmoduleCondition H μ Λ Z) : SubmoduleCondition H μ Λ (-Z) := fun i e => z i (neg_ne_zero.1 e)
theorem powIdentity_410 (z : SubmoduleCondition H μ Λ Z) (c : A) : SubmoduleCondition H μ Λ (c • Z) := fun i e => z i (right_ne_zero_of_mul e)
theorem submoduleSubmonoidEnd.subalgebraEqDerivationSubmodule (K : submoduleSubmonoidEnd p H μ) (ok : a.SubringLamCondition p H μ ⊤) (P : IsRegularIsAdicCompleteCondition p A) (s : InjInjectivePadicValNatData p H μ k a.G) (f : repEqZero p H a φ x G) :
    ∃ Z u, SubmoduleCondition H μ ⊤ Z ∧ DerivationSubmoduleDiagonalCondition H (ChevalleyGroups.evalGt ⊤ μ) u ∧ affineHeightIdeal p k u 1 ∧ G = derivationSubmodule p H μ A * ex H Z * u := by
  obtain ⟨u, u1, primrecGtUnpair, wittVector⟩ := s
  obtain ⟨Y, t, rfl⟩ := f
  have E := K.valuationLtOne P
  have c1 := fun k => isIntegralToSubring ok E.w u1 wittVector zero_le_one k fun i => valuationIff fun b c q =>
    (congrArg (a.d i) ((subMembership.1 u1).2.2 b c q)).trans (map_zero _)
  have f := fun i => Dv.zMembership ok.pad.1 (c1 · i)
  have y0Impl := andFilter_2 t fun w => (matrixNeZero f (isIntegralToSubring ok E.w u1 wittVector le_rfl k fun i b c _ => by
    rw [← sub_zero (u.map _), ← mulOneValuationLe (a.d i), ← Matrix.map_sub _ (map_sub _)]
    exact powDivisibility_57 (a.d i) (mem_span_singleton.1 (primrecGtUnpair b c))) w).2
  obtain ⟨y2, hRLeY⟩ := K.subalgebraIdeal ok P t
  obtain ⟨Z, ⟨z, z1Impl⟩, -⟩ := E.existsIdealQuotient P.1 (arithmeticEqMvPolynomial P) y2 (PureShimura.FrobeniusLifts.low hRLeY)
  obtain ⟨e1, e0⟩ := subDotProductDvdZero P (powIdentity_410 z p)
  have hm := subMembership.2 ⟨addMemIsUnitNonsingInvIff y2 (E.submoduleIsUnitIffIsUnitDet (powIdentity_410 z p)), z1Impl, mulEqSubmodule (Dv.subAddCancelZMembership P fun k => andFilter_2 t fun w => (matrixNeZero f (c1 k) w).2) e1⟩
  have m1 := (y0Impl.matrixInProof_6 e1).add e0
  have prodEqMul : Y * ex H ((p : A) • Z) * ex H ((p : A) • -Z) = Y := by
    rw [mul_assoc, ← E.addEqMul (powIdentity_410 z p) (powIdentity_410 (negNeZeroPowIdentity z) p), smul_neg, add_neg_cancel, TwoFamGenSymData.oneIdentity, mul_one]
  rw [sub_mul, one_mul, sub_add_sub_cancel] at m1
  generalize Y * ex H ((p : A) • Z) = v at z1Impl hm m1 prodEqMul
  refine ⟨_, _, E.memSetOfAddDotProduct (subMembership.1 hm).1 (subMembership.1 hm).2.2 (negNeZeroPowIdentity z), addMemIsUnitNonsingInvIff hm (aevalIdentity_7 u1 x), mulEqLinearMap (fun i j => ?_) (matrixMapOne_2 primrecGtUnpair x), ?_⟩
  · obtain q | q := lt_or_ge (H.wt i ⬝ᵥ μ) (H.wt j ⬝ᵥ μ)
    · rw [Matrix.sub_apply, z1Impl i j q, show (1 : FlipCondition n A) i j = 0 from diagonalInProof _ i j q, sub_zero]; exact zero_mem _
    · exact mem_span_singleton.2 (m1 i j (by omega))
  · rw [wittVector, Matrix.map_mul, derivationSubmoduleIdentity, ← mul_assoc, ← mul_assoc, mul_assoc _ _ v, ← conjIdentity_5 (hm.1.2 _), ← mul_assoc, ← derivationSubmoduleIdentity_5 hm,
      mul_assoc v, E.derivationSubmoduleIdentity_2 (negNeZeroPowIdentity z), ← mul_assoc, prodEqMul]
theorem mvPolynomialInProof_370 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (h : ∀ i, |H.wt i ⬝ᵥ ν| ≤ N) : mvPolynomialInProof_6 p H ⊤ (2 * N) (sumSubDistribSubEqAddNegGt p H μ N ν A) := by
  have b : ∀ i, -(2 * N) ≤ H.wt i ⬝ᵥ (ν + (N : ℤ) • μ) ∧ _ := fun i => abs_le.1 (by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, two_mul]
    refine (abs_add_le _ _).trans (add_le_add (h i) ?_)
    rw [abs_mul, Nat.abs_cast]; exact mul_le_of_le_one_right (Int.natCast_nonneg N) (w i))
  refine ⟨fun x => ?_, ⟨diagonal fun i => (p : A) ^ (2 * N + H.wt i ⬝ᵥ (ν + (N : ℤ) • μ)).toNat, ?_⟩, fun _ _ _ => trivial⟩
  · rw [sumSubDistribSubEqAddNegGt, ← smul_mul_assoc, ← diagonal_smul]
    refine matrixMembership (μ := ν + (N : ℤ) • μ) _ _ _ (fun q i j e => ?_) x
    have := b q; have := b i; have := b j
    rw [Pi.smul_apply, smul_eq_mul, ← pow_add, ← pow_add]; congr 1; omega
  · rw [sumSubDistribSubEqAddNegGt, diagonal_mul_diagonal, smul_one_eq_diagonal]
    refine congrArg _ (funext fun i => ?_)
    have := b i
    rw [← pow_add]; congr 1; omega
theorem coeffGtIsUnitIffIsUnitDet (r : IsRegular (p : A)) (U : mvPolynomialInProof_6 p H Λ N Γ) (h : DerivationSubmoduleDiagonalCondition H Λ' g) (e : g' * Γ = Γ * g) : DerivationSubmoduleDiagonalCondition H ⊤ g' := by
  obtain ⟨Γ', q⟩ := U.2.1
  refine coeffGt ⟨(isUnit_iff_isUnit_det _).2 (((isRegularDet r U).2 (show g'.det * _ = g.det * _ by
    rw [← det_mul, e, det_mul, mul_comm])).symm ▸ analyticAtGtDet h), fun y => gIdentity_2 (r.pow (2 * N)) (gIdentity_4 (r.pow _) q ?_)⟩
  rw [← mul_smul_comm, ← smul_mul_assoc, ← L.matrixMapSmulEq, ← L.matrixMapSmulEq, ← mulVec_smul, ← one_mulVec y, ← smul_mulVec, ← q,
    ← mulVec_mulVec, mul_assoc, ← U.1, mul_assoc, e, mulVec_mulVec _ g', e, ← mulVec_mulVec, ← mul_assoc, ← U.1, mul_smul_comm,
    ← mul_assoc, e, mul_assoc, h.1.2, smul_mul_assoc, mul_assoc]
theorem submoduleSubmonoidEnd.mvPolynomialSubmodule_4 (K : submoduleSubmonoidEnd p H μ) (ok : a.SubringLamCondition p H μ ⊤) (P : IsRegularIsAdicCompleteCondition p A) (s : InjInjectivePadicValNatData p H μ k a.G) (f : repEqZero p H a φ x G) (q : 4 * N < k)
    (P' : IsRegularIsAdicCompleteCondition p W) {σ : W →+* W} {j : W →+* A} (e : φ.comp j = j.comp σ) {Γ} (h : Γ ∈ PeriodPairMatrixPrimData p H μ σ N) :
    mvPolynomialInProof_6 p H ⊤ (2 * N) (Γ.map j) ∧ ∃ G', submoduleInProof_38 p H μ ⊤ G' ∧ CommuteIsHomogeneousCondition φ G G' (Γ.map j) := by
  obtain ⟨Z, u, z, u1, primrecGtUnpair, rfl⟩ := K.subalgebraEqDerivationSubmodule ok P s f
  obtain ⟨ν, g, ⟨v, v'⟩, h, rfl⟩ := h
  have E := K.valuationLtOne P
  have zilberPinkConjectureEqToL : ∀ {B : Type} [CommRing B] (j : W →+* B), (sumSubDistribSubEqAddNegGt p H μ N ν W * g).map j = sumSubDistribSubEqAddNegGt p H μ N ν B * g.map j := fun j => by
    rw [Matrix.map_mul, sumSubDistribSubEqAddNegGt, diagonal_map (map_zero j)]; simp only [map_pow, map_natCast, sumSubDistribSubEqAddNegGt]
  have v := aevalIdentity_7 (K.grImpl P' v) j
  simp only [CommuteIsHomogeneousCondition]
  rw [show (Matrix.map _ j).map φ = (Matrix.map _ σ).map j from congrArg (fun f : W →+* A => Matrix.map _ f) e, zilberPinkConjectureEqToL σ, v', zilberPinkConjectureEqToL j]
  have U : mvPolynomialInProof_6 p H ⊤ (2 * N) _ := valuationIdentity_14 (mvPolynomialInProof_370 E.w h) (mvPolynomialInProof_100 (subMembership.1 v).1)
  have c : derivationSubmodule p H μ A * (sumSubDistribSubEqAddNegGt p H μ N ν A * g.map j) = sumSubDistribSubEqAddNegGt p H μ N ν A * g.map j * derivationSubmodule p H μ A := by
    rw [mul_assoc, derivationSubmoduleIdentity_5 v, ← mul_assoc, ← mul_assoc]; exact congrArg (· * _) (commute_diagonal _ _)
  choose Z' hZImpl using fun i => show (p : A) ^ (2 * N) ∣ ((sumSubDistribSubEqAddNegGt p H μ N ν A * g.map j) *ᵥ Z) i by
    rw [← mulVec_mulVec, sumSubDistribSubEqAddNegGt, mulVec_diagonal]
    by_cases o : (g.map j *ᵥ Z) i = 0
    · rw [o, mul_zero]; exact dvd_zero _
    have := abs_le.1 (h i)
    rw [dotProduct_add, dotProduct_smul, (E.memSetOfAddDotProduct (subMembership.1 v).1 (subMembership.1 v).2.2 z i o).1, smul_eq_mul]
    exact (pow_dvd_pow _ (by omega)).mul_right _
  generalize sumSubDistribSubEqAddNegGt p H μ N ν A * g.map j = Γ at U c hZImpl
  obtain ⟨Γ', e⟩ := U.2.1
  choose M hM using fun i j => mem_span_singleton.1 (primrecGtUnpair i j)
  have e' : Γ' * Γ = _ := (isRegular_of_isLeftRegular_det (isRegularDet P.1 U).1).1 (show Γ * _ = Γ * (p : A) ^ (2 * (2 * N)) • 1 by
    rw [← mul_assoc, e, smul_mul_assoc, mul_smul_comm, one_mul, mul_one])
  have e1 : ex H Z' * (1 + (p : A) ^ (k - 2 * (2 * N)) • (Γ * of M * Γ')) * Γ = Γ * (ex H Z * u) := by
    rw [← mul_assoc Γ (ex H Z), conjIdentity_5 (Z' := Z') (gIdentity_2 (P.1.pow (2 * N)) (by
      rw [U.1, show Γ *ᵥ Z = (p : A) ^ (2 * N) • Z' from funext hZImpl, L.matrixMapSmulEq, smul_mul_assoc])), mul_assoc, mul_assoc (ex H Z'),
      sub_eq_iff_eq_add'.1 (show u - 1 = (p : A) ^ k • of M from Matrix.ext hM), add_mul, mul_add Γ, smul_mul_assoc, mul_assoc _ Γ', e',
      mul_smul_comm, smul_smul, ← pow_add, Nat.sub_add_cancel (by omega), mul_smul_comm, one_mul, mul_one, mul_one]
  exact ⟨U, _, ⟨_, coeffGtIsUnitIffIsUnitDet P.1 U (addMemIsUnitNonsingInvIff (E.submoduleIsUnitIffIsUnitDet z) (subMembership.1 u1).1) e1, rfl⟩, by
    rw [mul_assoc, e1, ← mul_assoc, c, mul_assoc, mul_assoc]⟩

theorem subfieldImpXIdentity : SubringLiftCondition := subfieldImp fun _ _ _ _ _ _ _ K _ _ _ _ _ _ _ _ _ _ w natDegreeEqQ _ I _ _ _ _ _ P complexCondition f =>
  ⟨K.subalgebraEqDerivationSubmodule I.ok.1 P I.ok.2.2 f, fun _ q _ h => have := P.2
    (K.mvPolynomialSubmodule_4 I.ok.1 P I.ok.2.2 f q w.2.1 (xIdentity_32 (mem_span_singleton_self _) (powDivisibility_6 w) (spanInProof_3 complexCondition natDegreeEqQ)) h).2⟩

end PureShimura.PadicEtaleCharts.IsOpenConvexCondition

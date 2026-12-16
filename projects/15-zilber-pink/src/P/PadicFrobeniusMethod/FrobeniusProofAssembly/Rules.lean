import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.ToSubringCommute

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius
open Matrix Dt
open IsNilpotent (exp)
section
variable {n : ℕ} {F : Type} [NormedField F] [IsUltrametricDist F] {r s : ℝ} {A B : FlipCondition n F}
def rulesImpl (r : ℝ) (A : FlipCondition n F) : Prop := ∀ i j, ‖A i j‖ ≤ r
theorem rulesImpl.mul (h : rulesImpl r A) (h' : rulesImpl s B) (hr : 0 ≤ r) (hs : 0 ≤ s) : rulesImpl (r * s) (A * B) := fun i j => by
  rw [Matrix.mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hr hs) fun k _ =>
    (norm_mul _ _).trans_le (mul_le_mul (h i k) (h' k j) (norm_nonneg _) hr)
theorem rulesImpl.inlIdentity (h : rulesImpl r A) (hr : 0 ≤ r) (v : MatrixMvPolynomialCondition n F) : ‖A *ᵥ v‖ ≤ r * ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    rw [mulVec, dotProduct]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
      fun k _ => (norm_mul _ _).trans_le (mul_le_mul (h i k) (norm_le_pi_norm v k) (norm_nonneg _) hr)
theorem submatrixIdentity_3 (a b : F) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max a (-b)
theorem rulesImpl.topEqAlg (h : rulesImpl 1 A) (h' : rulesImpl 1 B) (e : B * A = 1) (v : MatrixMvPolynomialCondition n F) : ‖A *ᵥ v‖ = ‖v‖ :=
  ((h.inlIdentity one_pos.le v).trans_eq (one_mul _)).antisymm (by
    have := h'.inlIdentity one_pos.le (A *ᵥ v)
    rwa [mulVec_mulVec, e, one_mulVec, one_mul] at this)
omit [IsUltrametricDist F] in
theorem rulesImpl.smul (h : rulesImpl r A) (c : F) : rulesImpl (‖c‖ * r) (c • A) := fun i j =>
  (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (h i j) (norm_nonneg c))
omit [IsUltrametricDist F] in
theorem rulesPos (A : FlipCondition n F) : ∃ r, 0 < r ∧ rulesImpl r A := ⟨∑ i, ∑ j, ‖A i j‖ + 1, by positivity, fun i j =>
  ((Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans (Finset.single_le_sum
    (f := fun i => ∑ j, ‖A i j‖) (fun _ _ => by positivity) (Finset.mem_univ i))).trans (le_add_of_nonneg_right one_pos.le)⟩
theorem expBound_84 [CharZero F] (h : IsNilpotent A) : ∃ r, 0 ≤ r ∧ ∀ t : F, ‖t‖ ≤ 1 → rulesImpl r (exp (t • A)) := by
  obtain ⟨m, hm⟩ := h
  choose r tendstoGtAtTop hr using fun i : ℕ => rulesPos ((i.factorial : ℚ)⁻¹ • A ^ i)
  have h0 := Finset.sum_nonneg fun i (_ : i ∈ Finset.range m) => (tendstoGtAtTop i).le
  refine ⟨_, h0, fun t ht a b => ?_⟩
  rw [IsNilpotent.exp_eq_sum (k := m) (by rw [smul_pow, hm, smul_zero]), Matrix.sum_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun i hi => ?_
  rw [smul_pow, smul_comm]
  exact ((hr i).smul _ a b).trans ((mul_le_of_le_one_left (tendstoGtAtTop i).le ((norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg _) ht))).trans
    (Finset.single_le_sum (fun i _ => (tendstoGtAtTop i).le) hi))
end
theorem small (l : ℕ) [Fact l.Prime] (r : ℝ) : ∃ m : ℕ, ‖((l ^ m : ℕ) : ℚ_[l])‖ * r ≤ 1 := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt r (Nat.one_lt_cast.2 (Fact.out : l.Prime).one_lt : (1 : ℝ) < l)
  refine ⟨m, ?_⟩
  rw [Nat.cast_pow, norm_pow, Padic.norm_p, inv_pow]
  exact inv_mul_le_one_of_le₀ hm.le (by positivity)
section
variable {p n : ℕ}
def evalIdentity_26 (q : primesSubringMonomial p) : FlipCondition n (expAevalIdentity p) →+* FlipCondition n ℚ_[q.1.1] := (Pi.evalRingHom (fun q : primesSubringMonomial p => ℚ_[q.1.1]) q).mapMatrix
theorem rulesIff {q : primesSubringMonomial p} {r : ℝ} {a : FlipCondition n (expAevalIdentity p)} : PosLinMonLinData q r a ↔ rulesImpl r (evalIdentity_26 q a) := Iff.rfl
theorem fIdentity_2 {a b : FlipCondition n (expAevalIdentity p)} (h : ∀ q, evalIdentity_26 q a = evalIdentity_26 q b) : a = b :=
  Matrix.ext fun i j => funext fun q => congrFun (congrFun (h q) i) j
theorem ofMulEqOneInvEqRightInv {N : ℕ} {a a' : FlipCondition n (expAevalIdentity p)} (h0 : 0 < N) (e : a * a' = 1)
    (h : ∀ q : primesSubringMonomial p, rulesImpl 1 ((N : ℚ_[q.1.1]) • evalIdentity_26 q a) ∧ rulesImpl 1 ((N : ℚ_[q.1.1]) • evalIdentity_26 q a')) : IsUnitMvPolynomialCondition N a :=
  ⟨h0, .of_mul_eq_one _ e, iffMatrixMatrix.2 fun q => (h q).1, iffMatrixMatrix.2 fun q => by rw [inv_eq_right_inv e]; exact (h q).2⟩
theorem lieEvalIdentity {Lt : LieLattice n} {a : FlipCondition n (expAevalIdentity p)} (h : Lie.IsUnitCondition Lt a) (q : primesSubringMonomial p) : Lie.IsUnitCondition Lt (evalIdentity_26 q a) :=
  ⟨h.1.map _, mapMatrixInProof h.2 _⟩
theorem rulesInProof_3 {q : primesSubringMonomial p} {A : FlipCondition n ℚ_[q.1.1]} (h : rulesImpl 1 A) (N : ℕ) : rulesImpl 1 ((N : ℚ_[q.1.1]) • A) := fun i j =>
  (h.smul _ i j).trans ((mul_one _).trans_le (normLeHouse q N))
variable {D : Dt} [Fact p.Prime]
theorem powMemSubgroupZMod {a : FlipCondition D.n (expAevalIdentity p)} (h : a ∈ subgroupZMod D p) (k : ℕ) : a ^ k ∈ subgroupZMod D p :=
  Nat.rec (pow_zero a ▸ K.kMemSubgroupZMod K.powZeroTransLeMem) (fun k ih => pow_succ a k ▸ K.mulMemSubgroupZMod ih h) k
theorem onePosOfMulEqOne {k : FlipCondition D.n (expAevalIdentity p)} (h3 : 3 < p) (h : k ∈ existsSingle D p 3) : IsUnitMvPolynomialCondition 1 k :=
  ofMulEqOneInvEqRightInv one_pos (K.mulEqOne_4 h3 h.1) fun q => ⟨rulesInProof_3 (existsSingleNormNonneg h q).1 1, rulesInProof_3 (existsSingleNormNonneg h q).2 1⟩
theorem BsImpl.subalgebraSubring {C : D.BaseBaseIsAlgebraicYData} {e : padicAlgCl D C p} {P : Pt e} {b γ} (h : BsImpl P b γ) : P.SubringLamCondition :=
  let ⟨_, _, _, _, _, _, _, a, _⟩ := h.2.1
  a.2.1
end

theorem selGrp_3 (grp : AddSubgroupMatrixCondition) (withLpEqStar : SubsemiringDepCoprimeCondition) (red : SubmoduleIsHomogeneousCondition) (rat : MvPolynomialAnalyticOnNhdCondition) (logPos_2 : SubringCardCondition_2) : IntermediateFieldMatrixCondition := fun D C g selImpl => by
  obtain ⟨c1, h1, grp⟩ := grp D C g selImpl
  obtain ⟨c2, -, withLpEqStar⟩ := withLpEqStar D C g selImpl
  obtain ⟨c3Impl, -, red⟩ := red D C g selImpl
  obtain ⟨ofNatCond, -, rat⟩ := rat D C g selImpl
  obtain ⟨ofNatCond_2, -, logPos_2⟩ := logPos_2 D C g selImpl
  refine ⟨c1 + c2 + c3Impl + ofNatCond + ofNatCond_2 + 3, by omega, fun p _ e eg hc P b γ bs q => by_contra fun evalEqOne => ?_⟩
  obtain ⟨-, sub, -, -, tau⟩ := grp p e eg (by omega)
  replace withLpEqStar := fun a h => lieEvalIdentity ((withLpEqStar p e eg (by omega)).2 a h).1 q
  have p3Impl : 3 < p := by omega
  have hBsInProof := bs.2.2.2.1
  have u : (isKillingDistinct D.L ℚ).det ≠ 0 := L.detNeZero D.mem
  obtain ⟨s, z, h, j1Impl, j2Impl, nlImpl, e1, k1Impl, k2Impl, hValuationSubringGtPowerSeries, hPowerSeriesGt, -⟩ := xEqZero_19 u (withLpEqStar γ hBsInProof.1)
  obtain ⟨τ, hOneBound_28, bsInProof, hFderivIdentityIdentity⟩ := tau q h j1Impl
  obtain ⟨i1Impl, hPara⟩ := K.mulEqSubgroupZMod p3Impl (sub hOneBound_28)
  have i2Impl : ∀ j : ℕ, τ ^ j * τ⁻¹ ^ j = 1 := fun j => by
    rw [← (show Commute τ τ⁻¹ from i1Impl.trans (mul_eq_one_comm.1 i1Impl).symm).mul_pow, i1Impl, one_pow]
  have i3Impl : ∀ j : ℕ, γ ^ j * γ⁻¹ ^ j = 1 := fun j => by
    rw [← (show Commute γ γ⁻¹ from (K.mulEqOne_4 p3Impl hBsInProof.1).trans (K.mulEqOne_5 p3Impl hBsInProof.1).symm).mul_pow, K.mulEqOne_4 p3Impl hBsInProof.1, one_pow]
  obtain ⟨l, analyticAtInProof, l1, hAnalyticAtEvalIdentity⟩ : ∃ l : ℚ_[q.1.1], l ≠ 0 ∧ ‖l‖ < 1 ∧ evalIdentity_26 q τ *ᵥ z = l • z := by
    have h0 : (q.1.1 : ℚ_[q.1.1]) ≠ 0 := Nat.cast_ne_zero.2 q.1.2.ne_zero
    exact ⟨_, zpow_ne_zero _ h0, (norm_zpow _ _).trans_lt (zpow_lt_one₀ (norm_pos_iff.2 h0) Padic.norm_p_lt_one (by omega)),
      hFderivIdentityIdentity z 2 (by exact_mod_cast j2Impl)⟩
  have hEvalIdentityEqPow : ∀ j : ℕ, evalIdentity_26 q (τ ^ j) *ᵥ z = l ^ j • z := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, map_mul, ← mulVec_mulVec, hAnalyticAtEvalIdentity, mulVec_smul, ih, smul_smul, pow_succ']
  have hCommuteIdentity_4 : Commute (evalIdentity_26 q τ) s := aEqB_13 j1Impl fun i x a => by
    have : ad D.L _ h *ᵥ s *ᵥ x = (i : ℚ_[q.1.1]) • s *ᵥ x := by rw [mulVec_mulVec, ← k1Impl.eq, ← mulVec_mulVec, a, mulVec_smul]
    rw [← mulVec_mulVec, ← mulVec_mulVec, show evalIdentity_26 q τ *ᵥ x = _ from hFderivIdentityIdentity x i a, show evalIdentity_26 q τ *ᵥ s *ᵥ x = _ from hFderivIdentityIdentity _ i this,
      mulVec_smul]
  have injectiveNeSubmatrix : ∀ t t' : ℚ_[q.1.1], exp (t • ad D.L _ z) * exp (t' • ad D.L _ z) = exp ((t + t') • ad D.L _ z) := fun t t' => by
    rw [add_smul, IsNilpotent.exp_add_of_commute (((Commute.refl _).smul_left t).smul_right t') (nlImpl.smul t) (nlImpl.smul t')]
  have logLeSubmodule : ∀ k : ℕ, evalIdentity_26 q (γ ^ k) = s ^ k * exp ((k : ℚ_[q.1.1]) • ad D.L _ z) := fun k => by
    rw [map_pow, e1, (ChevalleyGroups.Jm.isNilpotentIdentity_2 k2Impl).mul_pow]
    congr 1
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, Nat.cast_succ, ← injectiveNeSubmatrix, one_smul]
  have finitePlaceLeHeight : ∀ j k : ℕ, evalIdentity_26 q (τ ^ j * γ ^ k * τ⁻¹ ^ j) = evalIdentity_26 q (γ ^ k) * exp ((k * l ^ j - k) • ad D.L _ z) := fun j k => by
    have : evalIdentity_26 q (τ ^ j) * exp ((k : ℚ_[q.1.1]) • ad D.L _ z) = exp ((k * l ^ j) • ad D.L _ z) * evalIdentity_26 q (τ ^ j) :=
      ExistsMaximalForSubEqSelfTheory.heightConjectureIffRoot (by rw [Matrix.mul_smul, (withLpEqStar _ (powMemSubgroupZMod (sub hOneBound_28) j)).2, hEvalIdentityEqPow, L.matrixMapSmulEq, mul_smul, Matrix.smul_mul (k : ℚ_[q.1.1])])
        (nlImpl.smul _) (nlImpl.smul _)
    rw [map_mul, map_mul, logLeSubmodule, ← Matrix.mul_assoc, show evalIdentity_26 q (τ ^ j) * s ^ k = s ^ k * evalIdentity_26 q (τ ^ j) from
      map_pow (evalIdentity_26 q) τ j ▸ (hCommuteIdentity_4.pow_pow j k).eq, Matrix.mul_assoc (s ^ k), this, Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, i2Impl,
      map_one, Matrix.mul_one, Matrix.mul_assoc, injectiveNeSubmatrix, add_sub_cancel]
  obtain ⟨r, tendstoGtAtTop, hr⟩ := expBound_84 nlImpl
  obtain ⟨m, hm⟩ := small q.1.1 r
  have totalDegreeIffEval : ∀ j k : ℕ, IsUnitMvPolynomialCondition (q.1.1 ^ m) (τ ^ j * γ ^ k * τ⁻¹ ^ j) := fun j k => by
    have e2 : τ ^ j * γ ^ k * τ⁻¹ ^ j * (τ ^ j * γ⁻¹ ^ k * τ⁻¹ ^ j) = 1 :=
      (map_mul (cjImpl (i2Impl j) (mul_eq_one_comm.1 (i2Impl j))) _ _).symm.trans (by rw [i3Impl, map_one])
    refine ofMulEqOneInvEqRightInv (pow_pos q.1.2.pos m) e2 fun q' => ?_
    have b1Impl := rulesIff.1 ((existsSingleNormNonneg hBsInProof q').1.pow k)
    have b2Impl := rulesIff.1 ((existsSingleNormNonneg hBsInProof q').2.pow k)
    by_cases a : q' = q
    · subst a
      have t1 : ‖(k * l ^ j - k : ℚ_[q'.1.1])‖ ≤ 1 := (submatrixIdentity_3 _ _).trans (max_le
        ((norm_mul _ _).trans_le (mul_le_one₀ (normLeHouse _ k) (norm_nonneg _) ((norm_pow _ _).trans_le
          (pow_le_one₀ (norm_nonneg _) l1.le)))) (normLeHouse _ k))
      have e3Impl := congrArg (evalIdentity_26 q') e2
      rw [map_mul, map_one, finitePlaceLeHeight] at e3Impl
      rw [finitePlaceLeHeight, ← left_inv_eq_right_inv (b := exp (-(k * l ^ j - k) • ad D.L _ z) * evalIdentity_26 q' (γ⁻¹ ^ k)) (by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (evalIdentity_26 q' _), ← map_mul, mul_eq_one_comm.1 (i3Impl k), map_one, Matrix.one_mul, injectiveNeSubmatrix,
          neg_add_cancel, zero_smul, IsNilpotent.exp_zero]) e3Impl]
      exact ⟨fun a b => ((b1Impl.mul (hr _ t1) one_pos.le tendstoGtAtTop).smul _ a b).trans (by rwa [one_mul]),
        fun a b => (((hr _ ((norm_neg _).trans_le t1)).mul b2Impl tendstoGtAtTop one_pos.le).smul _ a b).trans (by rwa [mul_one])⟩
    · have t1 : evalIdentity_26 q' τ = 1 := bsInProof q' a
      have t2 : evalIdentity_26 q' τ⁻¹ = 1 := by rw [← Matrix.one_mul (evalIdentity_26 q' _), ← t1, ← map_mul, i1Impl, map_one, t1]
      simp only [map_mul, map_pow (evalIdentity_26 q') τ, map_pow (evalIdentity_26 q') τ⁻¹, t1, t2, one_pow, Matrix.one_mul, Matrix.mul_one]
      exact ⟨rulesInProof_3 b1Impl _, rulesInProof_3 b2Impl _⟩
  obtain ⟨B, logPos_2⟩ := logPos_2 p e eg (by omega) (q.1.1 ^ m) 3 1
  obtain ⟨i, -, j, -, ne, κ, realInProof_50, hOneBound_26, hNormEqBy, -⟩ := logPos_2 γ 1 ℕ (Finset.range (B + 1)) (fun _ => P) (fun j => τ⁻¹ ^ j)
    ⟨three_pos, dvd_rfl, K.c3Impl p3Impl⟩ (by simp) (K.kMemSubgroupZMod K.powZeroTransLeMem) fun i _ => ⟨(rat p e eg (by omega) P b γ bs).1,
      by rw [pIdentity_4]; exact ((red p e eg (by omega)).1 P bs.subalgebraSubring).1, powMemSubgroupZMod hPara i, fun k => by rw [inv_eq_left_inv (i2Impl i)]; exact totalDegreeIffEval i k,
      by rw [inv_eq_left_inv (i2Impl i), Matrix.mul_one, i2Impl]; exact onePosOfMulEqOne p3Impl K.oneMemExistsSingle⟩
  have f := congrArg (fun x => ‖evalIdentity_26 q (τ ^ i) *ᵥ x‖) (submoduleMatrix_37 u (withLpEqStar _ (sub hOneBound_26)) (hPowerSeriesGt _ (Commute.map hNormEqBy (evalIdentity_26 q))))
  simp only [inv_eq_left_inv (i2Impl j)] at f
  rw [mulVec_mulVec, ← map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, i2Impl, Matrix.one_mul, map_mul, ← mulVec_mulVec,
    rulesImpl.topEqAlg (rulesIff.1 (existsSingleNormNonneg realInProof_50 q).1) (rulesIff.1 (existsSingleNormNonneg realInProof_50 q).2) (by rw [← map_mul, K.mulEqOne_5 p3Impl realInProof_50.1, map_one]), hEvalIdentityEqPow, hEvalIdentityEqPow, norm_smul,
    norm_smul, norm_pow, norm_pow] at f
  exact ne (pow_right_injective₀ (norm_pos_iff.2 analyticAtInProof) l1.ne (mul_right_cancel₀ (norm_ne_zero_iff.2 (mt hValuationSubringGtPowerSeries evalEqOne)) f)).symm

section
variable {p : ℕ} {e : Loc p} {b h : FlipCondition e.s.N e.K}
theorem powIdentity_379 (σb : b.map e.σ = b) (N : ℕ) : (b ^ N).map e.σ = b ^ N := (map_pow e.σ.mapMatrix b N).trans (congrArg (· ^ N) σb)
theorem mapInvToRingHomEq (u : IsUnit b) (σb : b.map e.σ = b) : b⁻¹.map e.σ = b⁻¹ := (map_inv' u e.σ.toRingHom).trans (congrArg _ σb)
theorem powIdentity_269 (σb : b.map e.σ = b) (hHIdentity_2 : h.map e.σ = h) (N : ℕ) : e.matrixMvPolynomial_3 b N h = b ^ N * h := by
  induction N with
  | zero => rw [pow_zero, Matrix.one_mul]; rfl
  | succ N ih => rw [Loc.matrixMvPolynomial_3, ih, Matrix.map_mul, powIdentity_379 σb, hHIdentity_2, pow_succ', Matrix.mul_assoc]
theorem Loc.SubalgebraToSubringCondition.left {h'} (x : e.SubalgebraToSubringCondition h h') (g) : e.SubalgebraToSubringCondition (g * h) (g * h') := let ⟨k, a, b⟩ := x
  ⟨k, a, by rw [b, Matrix.mul_assoc]⟩
theorem existsMapMulMapPow [hp : Fact p.Prime] (h : FlipCondition e.s.N e.K) : ∃ N, e.TotalDegreeCondition N h := by
  obtain ⟨N, hN⟩ := existsLinearMapMkContinuous (p := p) e.v.ν (e.C h)
  refine ⟨N, fun i j => (e.valuationLePow_2 _).2 (show e.v.ν ((p : ℂ) ^ N * e.C h i j) ≤ 1 from ?_)⟩
  rw [map_mul, map_pow, e.v.hp.2, inv_pow]
  exact inv_mul_le_one_of_le₀ (hN i j) (by positivity)
end
theorem continuousAtGtOfReal {n : ℕ} {R : Type} [CommRing R] {g x : FlipCondition n R} (u : IsUnit g) (h : Commute g x) : Commute g⁻¹ x := by
  obtain ⟨g, rfl⟩ := u
  rw [← Matrix.coe_units_inv]
  exact h.units_inv_left

theorem selPara (para : CommuteToSubringCondition) (depGtSubring : SubmoduleCondition_22) (grp : AddSubgroupMatrixCondition) (red : SubmoduleIsHomogeneousCondition) (natIdealIdentity : SubringFinrankIdentityCondition) (selGrp : RelativeInequalityAtSubringCondition) (rat : MvPolynomialAnalyticOnNhdCondition) (logPos_2 : CardNcardCondition_2) : IntermediateFieldMatrixCondition_2 :=
    fun D C g selImpl => by
  obtain ⟨c0, -, para⟩ := para g.tosubmoduleInProof_7
  obtain ⟨c1, -, grp⟩ := grp D C g selImpl
  obtain ⟨c2, -, red⟩ := red D C g selImpl
  obtain ⟨c3Impl, -, natIdealIdentity⟩ := natIdealIdentity D C g selImpl
  obtain ⟨ofNatCond, -, selGrp⟩ := selGrp D C g selImpl
  obtain ⟨ofNatCond_2, -, rat⟩ := rat D C g selImpl
  obtain ⟨dvdRflAlg, -, logPos_2⟩ := logPos_2 D C g selImpl
  obtain ⟨dvdRflMk, -, depGtSubring⟩ := depGtSubring D C g selImpl
  refine ⟨c0 + c1 + c2 + c3Impl + ofNatCond + ofNatCond_2 + dvdRflAlg + dvdRflMk + 3, by omega, fun p _ e eg hc P b γ bs => ?_⟩
  obtain ⟨gp, sub, totalDegreeIffEval, -⟩ := grp p e eg (by omega)
  have gi := gp _ (.inl (.inr rfl))
  obtain ⟨-, r2, -⟩ := red p e eg (by omega)
  obtain ⟨n1, n2Impl⟩ := natIdealIdentity p e eg (by omega)
  obtain ⟨Y, depGtSubring⟩ := depGtSubring p e eg (by omega)
  replace rat := (rat p e eg (by omega) P b γ bs).2.1
  replace selGrp := selGrp p e eg (by omega) 1
  rw [pow_one, pow_one] at selGrp
  obtain ⟨-, ⟨h₀, -, -, -, m0⟩, σb, hBsInProof, cjImpl, wn⟩ := bs
  have p3Impl : 3 < p := by omega
  have σ := e.hH.1
  have hγ := kMembership_2 (e := e) hBsInProof
  have subIsSymm : ∀ {P Q : Pt e}, subringInProof_13 P Q → subringInProof_13 Q P := fun a => (n1 _ _ a).1
  have tr : ∀ {P Q T : Pt e}, subringInProof_13 P Q → subringInProof_13 Q T → subringInProof_13 P T := fun a b => (n1 _ _ a).2.1 _ (.inl b)
  have hk : ∀ {P Q : Pt e} {η}, η ∈ e.subfieldOneMem → subringInProof_13 P Q → subringInProof_13 (P.existsDetNatAbs η) (Q.existsDetNatAbs η) := fun m a => (n1 _ _ a).2.2.1 _ m
  have fr : ∀ {P Q : Pt e} g, subringInProof_13 P Q → subringInProof_13 (P.finrankIdentity g) (Q.finrankIdentity g) := fun g a => (n1 _ _ a).2.2.2.1 g
  suffices ∀ η j, mvPolynomialInProof_2 P η j → η * γ = γ * η → ∀ x, x = b ∨ x = j → SSImpl x from
    ⟨this 1 1 ⟨gi.1, one_mem _, by rw [pIdentity_4, finrankIdentityEqP]; exact (n2Impl _ _ _ m0).1⟩ (by simp) b (.inl rfl),
      fun η j pp => this η j pp.1 pp.2.1 j (.inr rfl)⟩
  intro η j s k x hx
  obtain ⟨jW, hGt_17, finValuation, -⟩ := (rat η j s).2 k
  have ofRealIdentity : ∀ g, Commute g b → Commute g j → Commute g x := fun g a a' => hx.elim (· ▸ a) (· ▸ a')
  have powBoundCastInjective := ofRealIdentity b (.refl b) finValuation.symm
  by_contra evalEqOne
  obtain ⟨h, hh⟩ := para p e.toLoc (congrArg subgroupInProof_12.tosubmoduleInProof_7 eg) (by omega) x b j (hx.elim (· ▸ (bMemSubalgebra wn).1) (· ▸ s.2.1))
    (hx.elim (· ▸ σb) (· ▸ hGt_17)) σb hGt_17 powBoundCastInjective (ofRealIdentity j finValuation (.refl j)) (bMemSubalgebra wn).2 jW evalEqOne
  choose N hN using fun i => existsMapMulMapPow (h₀⁻¹ * h i)
  choose Q y using fun i => depGtSubring.ex (N i) P h₀ b (h i) m0 (hh i).2.1 (hN i)
  choose h' mvPolynomialInProof_5 s1 using fun i => depGtSubring.mk' _ _ _ _ _ _ m0 (y i)
  choose Q' isAdicCompleteIdeal using fun i => (mvPolynomialInProof_5 i).2.elim fun _ a => a.elim fun _ a => (selGrp (Q i)).1 _ _ _ a.1
  have fx : ∀ i, subringInProof_13 (Q' i) ((Q i).existsDetNatAbs γ) := fun i => depGtSubring.uniq _ _ _ _ _ _ _ (depGtSubring.cjImpl _ _ _ _ _ _ (y i) cjImpl (isAdicCompleteIdeal i))
    (depGtSubring.hk _ _ _ _ γ hγ (y i)) (hk hγ (n2Impl _ _ _ m0).1) ⟨1, one_mem _, by rw [(hh i).1, Matrix.mul_one]⟩
  have st : ∀ i, subringInProof_13 ((Q i).existsDetNatAbs η) ((Q i).finrankIdentity j) := fun i => depGtSubring.uniq _ _ _ _ _ _ _ (depGtSubring.hk _ _ _ _ η s.1 (y i))
    (depGtSubring.fr _ _ _ _ j s.2.1 (y i)) s.2.2 (hh i).2.2.1
  have subringInProof_8 : ∀ i, TopIsAlgebraicCondition (Q i) γ := fun i => by
    obtain ⟨_, _, _, _, -, -, -, y', u, u', E, m, l, q⟩ := isAdicCompleteIdeal i
    exact ⟨hBsInProof.1, y', u, u', E, m, l, ((r2 _ _).2 (((r2 _ _).2 ((r2 _ _).2 (fx i).1).1).2.1 _ (.inr ((r2 _ _).1 q)))).1⟩
  obtain ⟨M, hM⟩ := (totalDegreeIffEval η (sub s.1)).1
  obtain ⟨i, -, i', -, ne, κ, -, realInProof_50, hPowEqMulLeMulLeft, hMulEqLeMulOfPosRight, hPowIdentity_188⟩ := logPos_2 p e eg (by omega) 3 M γ η ℕ (Finset.range ((3 * M * p) ^ dvdRflAlg + 1)) Q
    (fun _ => 1) ⟨three_pos, dvd_rfl, K.c3Impl p3Impl⟩ (by simp) (sub s.1) fun i _ => ⟨subringInProof_8 i, ((r2 _ _).2 ((st i).1.fieldIdentity (Q i).E)).1,
      sub gi.1, by rw [inv_one, Matrix.one_mul, Matrix.mul_one]; exact onePosOfMulEqOne p3Impl hBsInProof,
      by rwa [inv_one, Matrix.one_mul, Matrix.mul_one]⟩
  generalize 1 * κ * (1 : FlipCondition D.n (expAevalIdentity p))⁻¹ = κ at realInProof_50 hPowEqMulLeMulLeft hMulEqLeMulOfPosRight hPowIdentity_188
  have ex : ∀ a ∈ e.subfieldOneMem, KillingFormToSubmoduleCondition ((Q i).existsDetNatAbs a) (Q i') → ∃! g, g ∈ ChevalleyGroups.G e.H ⊤ ⊤ ∧ subringInProof_13 ((Q i).existsDetNatAbs a) ((Q i').finrankIdentity g) := fun a m r =>
    let ⟨_, m', _⟩ := (n2Impl _ _ _ (mvPolynomialInProof_5 i)).2.2.1 a m
    ((n2Impl _ _ _ m').2.2.2.2.1 _ _ _ (mvPolynomialInProof_5 i')).2 r
  obtain ⟨g, ⟨g1, g2⟩, continuousLinearMapInProof⟩ := ex κ realInProof_50 hPowIdentity_188
  obtain ⟨h3, maxLeMaxRightMap, s3Impl⟩ := (n2Impl _ _ _ (mvPolynomialInProof_5 i)).2.2.1 κ realInProof_50
  obtain ⟨e1, s4Impl⟩ := ((n2Impl _ _ _ maxLeMaxRightMap).2.2.2.2.1 _ _ _ ((n2Impl _ _ _ (mvPolynomialInProof_5 i')).2.2.2.1 g g1)).1 g2
  have subalgebraMembership_2 : g.map e.σ = g := by
    have a := (((selGrp _).2 _ (((selGrp _).2 _ (isAdicCompleteIdeal i)).2.1 κ realInProof_50)).1 _ _ (((selGrp _).2 _ (isAdicCompleteIdeal i')).2.2.1 g)).2.2 g2
    have a' := hk (gi.2 _ hγ).2.1 (tr (tr (subIsSymm (hk realInProof_50 (fx i))) a) (fr _ (fx i')))
    rw [mulIdentity_54, mulIdentity_54, ← Matrix.mul_assoc, ← hPowEqMulLeMulLeft, Matrix.mul_assoc, K.mulEqOne_4 p3Impl hBsInProof.1, Matrix.mul_one,
      show (((Q i').existsDetNatAbs γ).finrankIdentity _).existsDetNatAbs γ⁻¹ = (((Q i').existsDetNatAbs γ).existsDetNatAbs γ⁻¹).finrankIdentity _ from rfl, mulIdentity_54, K.mulEqOne_4 p3Impl hBsInProof.1, pIdentity_4] at a'
    exact continuousLinearMapInProof _ ⟨subalgebraMembership two_ne_zero.isUnit e.σ.toRingHom (fun _ _ => Subring.mem_top _) g1, a'⟩
  have gj : Commute g j := by
    have a := tr (hk s.1 g2) (fr g (st i'))
    have a' := tr (hk realInProof_50 (st i)) (fr j g2)
    rw [mulIdentity_54, finrankIdentityIdentity_10] at a a'
    rw [← hMulEqLeMulOfPosRight] at a'
    exact (ex _ ((gi.2 _ realInProof_50).2.2 _ s.1) (a.1.fieldIdentity (Q i').E)).unique ⟨mul_mem g1 s.2.1, a⟩ ⟨mul_mem s.2.1 g1, a'⟩
  have mvPolynomialInProof_10 := ofRealIdentity g (((congrArg (· * g) e1).trans (by rw [subalgebraMembership_2, Matrix.mul_assoc, (emptyMembership σ g1).2.2, Matrix.mul_one])).symm) gj
  have bN := fun N => pow_mem (bMemSubalgebra wn).1 N
  have cardGt := ((((s1 i).trans s3Impl).trans s4Impl).trans ((s1 i').symm.left g)).left (b ^ N i)⁻¹
  rw [powIdentity_269 σb (hh i).1, powIdentity_269 σb (hh i').1, ← Matrix.mul_assoc, (emptyMembership σ (bN _)).2.2, Matrix.one_mul, ← Matrix.mul_assoc g,
    ← Matrix.mul_assoc] at cardGt
  have t1 := mul_mem (emptyMembership σ (bN (N i))).1 (mul_mem g1 (bN (N i')))
  have t2 : ((b ^ N i)⁻¹ * (g * b ^ N i')).map e.σ = (b ^ N i)⁻¹ * (g * b ^ N i') := by
    rw [Matrix.map_mul, Matrix.map_mul, subalgebraMembership_2, powIdentity_379 σb, mapInvToRingHomEq (isUnitInProof_13 σ (bN _)) (powIdentity_379 σb _)]
  have t3Impl := (continuousAtGtOfReal (isUnitInProof_13 σ (bN (N i))) (powBoundCastInjective.pow_left _)).mul_left (mvPolynomialInProof_10.mul_left (powBoundCastInjective.pow_left (N i')))
  rcases ne.lt_or_gt with lt | lt
  · exact (hh i).2.2.2 i' lt _ t1 t2 t3Impl cardGt
  · have := (cardGt.left ((b ^ N i)⁻¹ * (g * b ^ N i'))⁻¹).symm
    rw [← Matrix.mul_assoc, (emptyMembership σ t1).2.2, Matrix.one_mul] at this
    exact (hh i').2.2.2 i lt _ (emptyMembership σ t1).1 (mapInvToRingHomEq (isUnitInProof_13 σ t1) t2) (continuousAtGtOfReal (isUnitInProof_13 σ t1) t3Impl) this

end PureShimura.PadicFrobenius

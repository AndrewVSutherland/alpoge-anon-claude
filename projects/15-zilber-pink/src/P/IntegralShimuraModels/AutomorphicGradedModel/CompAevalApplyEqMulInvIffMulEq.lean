import P.IntegralShimuraModels.AutomorphicGradedModel.BijRankOne
import P.SpecialClosureComplexity.HilbertFunctionBounds.FinProdFinEquivMatroid
import P.IntegralShimuraModels.AutomorphicGradedModel.MatrixEqCard

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.AutomorphicModel.G
open Matrix Complex MvPolynomial PureShimura.AutomorphicForms PureShimura.AutomorphicForms.P
open SiegelModularVarieties (IdealIndRenameBindData)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank isAlgebraicIff)
variable {D D' : Dt} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {β : Matrix (Fin D.n) (Fin D'.n) ℚ} {M N w : ℕ} {j : MatrixMvPolynomialCondition D.n ℝ → ℂ}
  {f : MatrixMvPolynomialCondition D'.n ℝ → ℂ} {F : submoduleInProof_44 D}

structure subringMvPowerSeries_5 (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (j : MatrixMvPolynomialCondition D.n ℝ → ℂ) : Prop where
  (m : j ∈ D.castGtDet) (auxTerm : j⁻¹ ∈ D.castGtDet) (nz : ∀ y ∈ D.X, j y ≠ 0)
  castGtDistinct : ∀ g g', D.subsemiringDep D g → D'.subsemiringDep D' g' → α * g = g' * α → ∀ y ∈ D.X, D'.castGt (idealEqFinrank g') (algebraicIndependentEqZero α y) * j y = j (algebraicIndependentEqZero g y) * D.castGt (idealEqFinrank g) y
  wr : ∀ (c : MatrixIsOpenConvexIsConnectedData D) (c' : MatrixIsOpenConvexIsConnectedData D'), ∃ (e : c'.N + 1 = c.N + 1) (s : ℂ), s ≠ 0 ∧ ∀ f, (∀ i, f i ∈ D'.castGtDet) → ∀ y ∈ D.X,
    AdelicGaloisAction.pderivDivisibility c (fun i x => f i (algebraicIndependentEqZero α x)) y * j y = s * AdelicGaloisAction.pderivDivisibility c' (f ∘ Fin.cast e) (algebraicIndependentEqZero α y)
variable (α j) in
def valuationSubringInProof (w : ℕ) (f : MatrixMvPolynomialCondition D'.n ℝ → ℂ) (F : submoduleInProof_44 D) : Prop := ∀ y : D.X, F.1 y = f (algebraicIndependentEqZero α y.1) * (j y)⁻¹ ^ w
theorem ext {F G : submoduleInProof_44 D} (h : ∀ y, ev y F = ev y G) : F = G := Subtype.ext (funext h)
theorem mulGt_17 {κ : Type} {a b : κ → ℂ} (h : IdealIndRenameBindData a b) {s t : ℂ} (s0 : s ≠ 0) (t0 : t ≠ 0) : IdealIndRenameBindData (fun i => a i * s) fun i => b i * t := by
  obtain ⟨r, tendstoGtAtTop, rfl⟩ := h
  exact ⟨r * t / s, div_ne_zero (mul_ne_zero tendstoGtAtTop t0) s0, funext fun i => by simp only [Pi.smul_apply, smul_eq_mul]; field_simp⟩
theorem vanishingIdealIff {W E s t a l : ℂ} {n : ℕ} (k : W ^ w = a * E) (e : s = t ^ w * a) :
    E * (s * l ^ w) ^ (n * w + 1) = ((s * l ^ w) ^ n * (t * W * l)) ^ w := by
  rw [mul_pow _ (t * W * l), mul_pow _ l, mul_pow t, k, ← mul_assoc _ a, ← e, pow_succ, pow_mul]
  ring
theorem pderivDivisibilityNeZero_2 (a : MvPolynomialTotalDegreeCondition_5) {y : a.Y} {f : Fin (a.n + 1) → a.H} (h : a.ev y (a.pderivDivisibility f) ≠ 0) :
    ∃ σ : Fin (a.n + 1) → Fin (a.n + 1), a.ev y (f (σ 0) * a.pderivDivisibility (f ∘ σ)) ≠ 0 := by
  obtain ⟨i, k⟩ := not_forall.1 fun z : ∀ i, a.ev y (f i) = 0 => h (((a.ev y).map_det _).trans (det_eq_zero_of_column_eq_zero 0 z))
  refine ⟨Equiv.swap 0 i, ?_⟩
  rw [Equiv.swap_apply_left, show a.pderivDivisibility (f ∘ Equiv.swap 0 i) = _ * a.pderivDivisibility f from det_permute (Equiv.swap 0 i)
    (of fun i => Fin.cons (f i) fun p => a.d p (f i) : Matrix (Fin (a.n + 1)) (Fin (a.n + 1)) a.H), map_mul, map_mul, map_intCast]
  exact mul_ne_zero k (mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _)) h)
variable (c : MatrixIsOpenConvexIsConnectedData D) (Y : filterInProof_5) (relIndexNeZero : IsOpenIsPreconnectedCondition) (h : submonoidInProof_6 D D' α β) (J : subringMvPowerSeries_5 α j)
theorem isHomogeneousEqEval_5 (g : subgroupEquiv D) : (existsMvPolynomialIdeal c Y relIndexNeZero).j g ^ w * (existsMvPolynomialIdeal c Y relIndexNeZero).π g F = F ↔ ∀ y : D.X, F.1 (g • y) = D.castGt (idealEqFinrank g.1.1) y ^ w * F.1 y := by
  have : ∀ y : D.X, ev (g • y) ((matrixMvPolynomial c Y g).det ^ w * isPullbackSpec c Y g⁻¹ F) = D.castGt (idealEqFinrank g.1.1) y ^ w * F.1 y := fun y => by
    rw [map_mul, map_pow, detEqCastGt]; exact congrArg (_ * F.1 ·) (inv_smul_smul g y)
  exact ⟨fun e y => (congrArg (ev (g • y)) e).symm.trans (this y), fun e => ext ((MulAction.surjective g).forall.2 fun y =>
    (this y).trans (e y).symm)⟩
theorem pderivDivisibilityEqSubgroupZMod (f : Fin (c.N + 1) → submoduleInProof_44 D) (y : D.X) : ev y ((existsMvPolynomialIdeal c Y relIndexNeZero).pderivDivisibility f) = AdelicGaloisAction.pderivDivisibility c (fun i => matrixInProof_30 (f i).1) y :=
  ((ev y).map_det _).trans (congrArg det (Matrix.ext fun i => Fin.cases (matrixIdentity_261 (f i).1 y.2).symm fun _ => rfl))
include h
theorem surjectiveMulVec {x} (m : x ∈ D'.X) : ∃ y : D.X, algebraicIndependentEqZero α y.1 = x := ⟨⟨algebraicIndependentEqZero β x, h.2.1.2 x m⟩, h.symm.bkImpl x⟩
theorem inj {y y' : D.X} (e : algebraicIndependentEqZero α y.1 = algebraicIndependentEqZero α y'.1) : y = y' := Subtype.ext ((h.bkImpl _).symm.trans ((congrArg _ e).trans (h.bkImpl _)))
theorem subringMembership_14 (p : 0 < M) : h.subringInProof M ∈ (existsMvPolynomialIdeal c Y relIndexNeZero).Op := submonoidInProof_18.rNeAlgebraMap h p
theorem subringPos_5 {A} (o : A ∈ (existsMvPolynomialIdeal c Y relIndexNeZero).Op) (M : ℕ) : ∃ N, 0 < N ∧ h.subringInProof (M * N) ≤ A :=
  let ⟨_, p, l⟩ := o; (h.rNeAlgebraMap submonoidInProof_18 p).imp fun N k => ⟨k.1, (h.le (dvd_mul_left N M)).trans (k.2.trans l)⟩
include Y J
theorem valuationSubringEqA (m : f ∈ D'.castGtDet) (w : ℕ) : ∃ F, valuationSubringInProof α j w f F := ⟨mk ((subalgebraInProof_6 D).mul_mem (bijMatrixMem (Y.addBound_2 D).choose (Y.addBound_2 D').choose Y.hc Y.ce h.1 m)
  ((subalgebraInProof_6 D).pow_mem J.auxTerm w)), fun _ => rfl⟩
theorem existsValuationSubring_4 (F : submoduleInProof_44 D) (w : ℕ) : ∃ f ∈ D'.castGtDet, valuationSubringInProof α j w f F := ⟨_, bijMatrixMem (Y.addBound_2 D').choose (Y.addBound_2 D).choose Y.hc Y.ce h.2.1
  ((subalgebraInProof_6 D).mul_mem (mulMembership_5 F) ((subalgebraInProof_6 D).pow_mem J.m w)), fun y => by
    simp only [h.bkImpl, Pi.mul_apply, Pi.pow_apply, matrixIdentity_261 _ y.2, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero w (J.nz _ y.2))]⟩
theorem castGtNeSec (p : valuationSubringInProof α j w f F) (γ : D'.subMembership 1) : (existsMvPolynomialIdeal c Y relIndexNeZero).j (h.lam γ) ^ w * (existsMvPolynomialIdeal c Y relIndexNeZero).π (h.lam γ) F = F ↔
    ∀ x ∈ D'.X, f (arithmeticAction γ.1 x) = D'.castGt (adjoinEqA D' γ.1) x ^ w * f x := by
  have : ∀ y : D.X, F.1 (h.lam γ • y) = D.castGt (idealEqFinrank (h.lam γ).1.1) y ^ w * F.1 y ↔
      f (arithmeticAction γ.1 (algebraicIndependentEqZero α y.1)) = D'.castGt (adjoinEqA D' γ.1) (algebraicIndependentEqZero α y.1) ^ w * f (algebraicIndependentEqZero α y.1) := fun y => by
    have e : D'.castGt (idealEqFinrank (isAlgebraicIff γ.1.1)) _ * _ = j (h.lam γ • y).1 * _ := J.castGtDistinct _ _ (submonoidInProof_21 _).topEqAlg (subsemiringDep_4 γ.2) (h.lamIffMul.1 rfl) _ y.2
    rw [p, p, h.lamEqArithmeticAction, show adjoinEqA D' γ.1 = idealEqFinrank (isAlgebraicIff γ.1.1) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm,
      (eq_mul_inv_iff_mul_eq₀ (J.nz _ y.2)).2 e, inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero w (J.nz _ (h.lam γ • y).2))]
    exact Eq.congr_right (by ring)
  exact (isHomogeneousEqEval_5 c Y relIndexNeZero _).trans ⟨fun e x m => (surjectiveMulVec h m).elim fun y k => k ▸ (this y).1 (e y), fun e y => (this y).2 (e _ (h.1.2 _ y.2))⟩
theorem subringIff_22 (m : f ∈ D'.castGtDet) (p : valuationSubringInProof α j w f F) : (existsMvPolynomialIdeal c Y relIndexNeZero).subringInProof_4 (h.subringInProof N) w F ↔ D'.subringInProof_4 N w f :=
  ⟨fun e => ⟨m, fun γ a => (castGtNeSec c Y relIndexNeZero h J p ⟨γ, AdelicGaloisAction.subMembershipLePow (one_dvd N) a⟩).1 (e _ ⟨_, a, rfl⟩)⟩,
    fun e _ ⟨γ, a, k⟩ => k ▸ (castGtNeSec c Y relIndexNeZero h J p γ).2 (e.2 γ a)⟩
theorem derivationEqTop (C : D'.BaseBaseIsAlgebraicYData) (p : 0 < M) (d : 3 ∣ M) (wt : mvPolynomialInProof_2.submoduleInProof_3 D' M (C.θ M) w) : ∃ (s : ℂ) (θ : Fin (C.r M) → submoduleInProof_44 D), s ≠ 0 ∧
    (∀ y i, ev y (θ i) = C.θ M (algebraicIndependentEqZero α y.1) i * (s * (j y)⁻¹ ^ w)) ∧ (existsMvPolynomialIdeal c Y relIndexNeZero).FiniteDimensionalCardInjAckData (h.subringInProof M) w θ (C.𝒯 M) := by
  obtain ⟨c', -⟩ := Y.addBound_2 D'
  obtain ⟨e, t, t0, W⟩ := J.wr c c'
  obtain ⟨a, a0, mvPolynomialEqEval_3⟩ := HeckeWronskians.P.mvPolynomialEqEval_3 c' Y.a2 L.canonicalHeights Y.addBound_3 Y.lieClosure Y.mkHu Y.wo Y.wz Y.disjointCen Y.pc Y.hk p d wt
  have B := (C.base M p d).1
  obtain ⟨s, hs⟩ : ∃ s, s = t ^ w * a := ⟨_, rfl⟩
  have s0 : s ≠ 0 := hs ▸ mul_ne_zero (pow_ne_zero w t0) a0
  choose θ hθ using fun i => valuationSubringEqA Y h J ((subalgebraInProof_6 D').mul_mem (B.differentiableAtGtTop i) ((subalgebraInProof_6 D').algebraMap_mem s)) w
  replace hθ : ∀ y i, ev y (θ i) = C.θ M (algebraicIndependentEqZero α y.1) i * (s * (j y)⁻¹ ^ w) := fun y i => (hθ i y).trans (mul_assoc _ _ _)
  have analyticAtInProof : ∀ y : D.X, s * (j y)⁻¹ ^ w ≠ 0 := fun y => mul_ne_zero s0 (pow_ne_zero w (inv_ne_zero (J.nz _ y.2)))
  have avImpl : ∀ {i} {P : MvPolynomial _ ℂ}, P.IsHomogeneous i → ∀ y, aeval (fun l => ev y (θ l)) P =
      eval (C.θ M (algebraicIndependentEqZero α y.1)) P * (s * (j y)⁻¹ ^ w) ^ i := fun k y => by simp only [hθ]; exact SpecialClosureComplexity.idealMvPowerSeries_3.smImpl k _ _
  have wr : ∀ (I : Fin (c.N + 1) → _) y, ev y ((existsMvPolynomialIdeal c Y relIndexNeZero).pderivDivisibility (θ ∘ I)) = (s * (j y)⁻¹ ^ w) ^ (c.N + 1) *
      (t * AdelicGaloisAction.pderivDivisibility c' (fun i x => C.θ M x (I (Fin.cast e i))) (algebraicIndependentEqZero α y.1) * (j y)⁻¹) := fun I y => by
    refine (pderivDivisibilityEqSubgroupZMod c Y relIndexNeZero (θ ∘ I) y).trans ((HeckeWronskians.P.pderivDivisibilityIdentity c (F' := fun i x => s * (j x)⁻¹ ^ w * C.θ M (algebraicIndependentEqZero α x) (I i)) (fun i x m =>
      (matrixIdentity_261 _ m).trans ((hθ ⟨x, m⟩ (I i)).trans (mul_comm _ _))) y.2).trans ?_)
    exact (HeckeWronskians.P.matrixEqCard_2 c Y.hc Y.ce Y.cn y.2 ((subalgebraInProof_6 D).mul_mem ((subalgebraInProof_6 D).algebraMap_mem s) ((subalgebraInProof_6 D).pow_mem J.auxTerm w)).1 fun i =>
      (bijMatrixMem c c' Y.hc Y.ce h.1 (B.differentiableAtGtTop (I i))).1).trans (congrArg _ ((eq_mul_inv_iff_mul_eq₀ (J.nz _ y.2)).2
        (W (fun i x => C.θ M x (I i)) (fun i => B.differentiableAtGtTop (I i)) _ y.2)))
  have X := fun y : D.X => h.1.2 _ y.2
  refine ⟨s, θ, s0, hθ, ⟨⟨subringMembership_14 c Y relIndexNeZero h p, wt.1⟩, fun i F => ⟨fun k => ?_, ?_⟩, fun y m i l => ?_, fun I => ?_, fun y => ?_⟩,
    fun A o => ?_, ?_, fun A l y y' n => ?_, fun y _ z => B.model.ne _ (X y) (funext fun i => (mul_eq_zero_iff_right (analyticAtInProof y)).1
      ((hθ y i).symm.trans (congrFun z i))), fun y _ => (B.model.aevalIdentity_3 _ (X y)).imp fun T k => ⟨k.1, Finset.prod_ne_zero_iff.2 fun i m =>
        (hθ y i).trans_ne (mul_ne_zero (Finset.prod_ne_zero_iff.1 k.2 i m) (analyticAtInProof y))⟩, fun x u v z => ?_⟩
  · obtain ⟨f, m, q⟩ := existsValuationSubring_4 Y h J F (w * i)
    obtain ⟨P, b, k⟩ := (wt.2 i f).1 ((subringIff_22 c Y relIndexNeZero h J m q).1 k)
    refine ⟨_, b.C_mul (s⁻¹ ^ i), ext fun y => (q y).trans (.symm ((comp_aeval_apply θ (ev y) _).trans ((avImpl (b.C_mul _) y).trans ?_)))⟩
    rw [map_mul, eval_C, k (algebraicIndependentEqZero α y.1) (X y), mul_pow, pow_mul, mul_comm (_ ^ i), mul_assoc, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero i s0)]
  · rintro ⟨P, b, rfl⟩
    have k := (wt.2 i _).2 ⟨_, b.C_mul (s ^ i), fun _ _ => rfl⟩
    exact (subringIff_22 c Y relIndexNeZero h J k.1 fun y => (comp_aeval_apply θ (ev y) P).trans ((avImpl b y).trans (by rw [map_mul, eval_C]; ring))).2 k
  · exact ((congrArg₂ (· / ·) (hθ y i) (hθ y l)).trans (mul_div_mul_right _ _ (analyticAtInProof y))).symm.subst (motive := (· ∈ GradedRingModels.AlgebraicNumbersImpl))
      (AdelicGaloisAction.ShimuraDatumOperations.existsSubfieldClosure Y.a2 Y.lieClosure Y.mkHu C p d (addBoundLieClosure_4 Y h.topEqAlg m) i l)
  · obtain ⟨Q, q1Impl, q2Impl, q3Impl⟩ := mvPolynomialEqEval_3 fun i => I (Fin.cast e i)
    obtain ⟨Q, rfl⟩ := mem_range_map_iff_coeffs_subset (f := algebraMap GradedRingModels.AlgebraicNumbersImpl ℂ).2 fun x (m : x ∈ Q.coeffs) =>
      let ⟨ν, _, k⟩ := mem_coeffs_iff.1 m; ⟨⟨_, mem_algebraicClosure_iff.2 (q2Impl ν)⟩, k.symm⟩
    rw [e] at q1Impl
    refine ⟨Q, q1Impl.of_map (algebraMap GradedRingModels.AlgebraicNumbersImpl ℂ).injective, ext fun y => (map_pow (ev y) _ w).trans ((congrArg (· ^ w) (wr I y)).trans
      (.symm ((comp_aeval_apply θ (ev y) _).trans ((avImpl q1Impl y).trans ?_))))⟩
    exact vanishingIdealIff (q3Impl (algebraicIndependentEqZero α y.1) (X y)) hs
  · obtain ⟨I, k⟩ := (Y.wz D' M _ _ _ p d B c' _ (X y)).2
    exact (pderivDivisibilityNeZero_2 (existsMvPolynomialIdeal c Y relIndexNeZero) (f := θ ∘ I ∘ Fin.cast e.symm) ((wr _ y).trans_ne (mul_ne_zero (pow_ne_zero _ (analyticAtInProof y)) (mul_ne_zero
      (mul_ne_zero t0 k) (inv_ne_zero (J.nz _ y.2)))))).elim fun σ k => ⟨(I ∘ Fin.cast e.symm) ∘ σ, k⟩
  · obtain ⟨N, q, l⟩ := subringPos_5 c Y relIndexNeZero h o 1
    have := ((Y.ixImpl D').1 _ (mul_pos one_pos q)).2
    have := Subgroup.finiteIndex_of_le (Subgroup.map_le_iff_le_comap.1 l)
    exact (Subgroup.relIndex_comap _ h.lam _).symm.trans_ne Subgroup.FiniteIndex.index_ne_zero
  · rintro _ ⟨γ, m, rfl⟩ y k
    rw [show γ = 1 from Subtype.ext (Y.adjoinIffSubmodule D' γ (AdelicGaloisAction.subMembershipLePow d m) _ (X y) ((h.lamEqArithmeticAction γ y).symm.trans (congrArg (algebraicIndependentEqZero α ·.1) k)))]
    exact h.lam.map_one
  · obtain ⟨b, -, psImpl⟩ := Y.psImpl D' ((Subgroup.comap h.lam A).map (D'.subMembership 1).subtype) (Subgroup.map_subtype_le _)
    obtain ⟨f, ⟨k, u⟩, f1, pairIdentity⟩ := psImpl _ (X y') {algebraicIndependentEqZero α y.1} (Set.singleton_subset_iff.2 (X y)) (Set.finite_singleton _) (by
      rintro ⟨_, ⟨γ, m, rfl⟩, _, rfl, z⟩
      exact n _ m (inj h (z.trans (h.lamEqArithmeticAction γ y).symm)))
    obtain ⟨F, q⟩ := valuationSubringEqA Y h J (b ⟨k, u⟩) k
    refine ⟨k, F, fun g m => ?_, (q y').trans_ne (mul_ne_zero f1 (pow_ne_zero k (inv_ne_zero (J.nz _ y'.2)))),
      (q y).trans (mul_eq_zero_of_left (pairIdentity _ rfl) _)⟩
    obtain ⟨γ, -, rfl⟩ := l m
    exact (castGtNeSec c Y relIndexNeZero h J q γ).2 (u.2.1 γ ⟨γ, m, rfl⟩)
  obtain ⟨τ, m, k⟩ := B.model.image x u v fun k P b n => z k P b fun y _ => (avImpl b y).trans (mul_eq_zero_of_left (n _ (X y)) _)
  obtain ⟨y, rfl⟩ := surjectiveMulVec h m
  have := mulGt_17 k (analyticAtInProof y) one_ne_zero
  simp only [mul_one, ← hθ] at this
  exact ⟨y, trivial, this⟩
theorem rNeAlgebraMap (C : D'.BaseBaseIsAlgebraicYData) (A) (o : A ∈ (existsMvPolynomialIdeal c Y relIndexNeZero).Op) : (∃ Γ ≤ A, ∃ (w r : ℕ) (θ : Fin r → submoduleInProof_44 D), (existsMvPolynomialIdeal c Y relIndexNeZero).BsImpl Γ w θ) ∧
    ∀ w (f : Option (Fin (c.N + 1)) → submoduleInProof_44 D), (∀ o, (existsMvPolynomialIdeal c Y relIndexNeZero).subringInProof_4 A w (f o)) →
      ∃ (i : ℕ) (P : MvPolynomial _ ℂ), P ≠ 0 ∧ P.IsHomogeneous i ∧ aeval f P = 0 := by
  obtain ⟨N, q, l⟩ := subringPos_5 c Y relIndexNeZero h o 3
  have p := mul_pos three_pos q
  have B := (C.base _ p (dvd_mul_right 3 N)).1
  obtain ⟨w, wt⟩ := B.full
  obtain ⟨_, θ, -, -, m⟩ := derivationEqTop c Y relIndexNeZero h J C p (dvd_mul_right 3 N) wt
  refine ⟨⟨_, l, w, _, θ, m.toBsImpl⟩, fun w F k => ?_⟩
  choose f f1 f2 using fun o => existsValuationSubring_4 Y h J (F o) w
  obtain ⟨c', -⟩ := Y.addBound_2 D'
  obtain ⟨P, P0, z⟩ := AdelicGaloisAction.EvalZeroDenseComplSingletonTheory.rel Y.sl Y.du p (dvd_mul_right 3 N) ((Y.wz D' _ _ _ _ p (dvd_mul_right 3 N) B c' _ mvPolynomialEqSum).1.symm.trans
    (Nat.succ.inj (J.wr c c').1)) fun o => (subringIff_22 c Y relIndexNeZero h J (f1 o) (f2 o)).1 fun g m => k o g (l m)
  obtain ⟨i, -, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((sum_homogeneousComponent P).trans_ne P0)
  refine ⟨i, _, n, homogeneousComponent_isHomogeneous i P, ext fun y => (comp_aeval_apply F (ev y) _).trans ((SpecialClosureComplexity.idealMvPowerSeries_3.co _ P i).symm.trans
    (congrArg (·.coeff i) (Polynomial.funext (q := 0) fun s => (comp_aeval_apply _ (Polynomial.aeval s) P).trans (.trans
      (congrArg (aeval · P) (funext fun o => ?_)) ((z _ (h.1.2 _ y.2) (s * (j y)⁻¹ ^ w)).trans Polynomial.eval_zero.symm)))))⟩
  rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, mul_comm, mul_assoc, mul_comm _ (f o _)]
  exact congrArg _ (f2 o y)
theorem dimEqDim (C : D'.BaseBaseIsAlgebraicYData) (p : 0 < M) (d : 3 ∣ M) {σ x x' u} (m : C.SrcTgtCoreConditionToRData σ x x' u) :
    (existsMvPolynomialIdeal c Y relIndexNeZero).intermediateFieldMatrix σ (fun N => h.subringInProof (M * N)) fun N (y y' : D.X) => C.CoreConditionGeneralPosition σ u (M * N) (algebraicIndependentEqZero α y.1) (algebraicIndependentEqZero α y'.1) := by
  obtain ⟨⟨u', -, m', lieLeNorm⟩, -, -, modelInProof⟩ := AdelicGaloisAction.matrixEqZero_4 D' (AdelicGaloisAction.linExpSym C) σ x x' u m
  have t : ∀ {σ x x' u}, C.SrcTgtCoreConditionToRData σ x x' u → ∀ N, 0 < N → ∀ y : D.X, ∃ y' : D.X, C.CoreConditionGeneralPosition σ u (M * N) (algebraicIndependentEqZero α y.1) (algebraicIndependentEqZero α y'.1) :=
    fun m N q y => by
      obtain ⟨z, v, k⟩ := ((C.lin _ _ _ _ _ (mul_pos p q) (d.mul_right N) m).choose_spec.2 _ (h.1.2 _ y.2)).1
      obtain ⟨y', rfl⟩ := surjectiveMulVec h (C.wf _ _ _ _ k.1).2.1
      exact ⟨y', v, k⟩
  have cm : ∀ {σ v} {y y' : D.X}, C.SrcTgtCoreConditionToRData σ (algebraicIndependentEqZero α y.1) (algebraicIndependentEqZero α y'.1) v → D.FiniteDimensionalStarCondition y → D.FiniteDimensionalStarCondition y' := fun {_ _ _ y'} k a =>
    (h.bkImpl y'.1).subst (motive := D.FiniteDimensionalStarCondition) (addBoundLieClosure_4 Y h.symm.topEqAlg (Y.mkHu D' C _ _ _ _ k (addBoundLieClosure_4 Y h.topEqAlg a)).1)
  refine ⟨fun A o => subringPos_5 c Y relIndexNeZero h o M, fun N q => ⟨t m N q, fun y' => (t m' N q y').imp fun y => (lieLeNorm _ (mul_pos p q) _ _).2,
    fun y y' k => ⟨⟨cm k.choose_spec.1, cm (C.inv _ _ _ _ k.choose_spec.1).choose_spec.1⟩, fun L l =>
      (modelInProof _ _ _ (mul_pos p q) (d.mul_right N) k).1 _ (mul_dvd_mul_left M l)⟩⟩, fun N q => ?_⟩
  obtain ⟨w, wt⟩ := (C.base _ (mul_pos p q) (d.mul_right N)).1.full
  obtain ⟨s, θ, s0, e, b⟩ := derivationEqTop c Y relIndexNeZero h J C (mul_pos p q) (d.mul_right N) wt
  obtain ⟨B, constantZeroImpl, k⟩ := C.lin _ _ _ _ _ (mul_pos p q) (d.mul_right N) m
  refine ⟨w, _, θ, B, b.toBsImpl, constantZeroImpl, fun (y y' : D.X) ⟨v, a⟩ => ?_⟩
  have analyticAtInProof : ∀ y : D.X, s * (j y)⁻¹ ^ w ≠ 0 := fun y => mul_ne_zero s0 (pow_ne_zero w (inv_ne_zero (J.nz _ y.2)))
  have := mulGt_17 ((k (algebraicIndependentEqZero α y.1) (h.1.2 _ y.2)).2 _ v a.1 a.2) ((map_ne_zero σ).2 (analyticAtInProof y)) (analyticAtInProof y')
  simp only [← map_mul, mulVec, dotProduct, Finset.sum_mul, mul_assoc _ (C.θ _ _ _), ← e] at this
  exact this

end PureShimura.AutomorphicModel.G

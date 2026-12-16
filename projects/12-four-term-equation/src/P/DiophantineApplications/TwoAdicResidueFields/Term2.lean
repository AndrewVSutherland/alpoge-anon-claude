import P.DiophantineApplications.TwoAdicResidueFields.TodReg

noncomputable section
namespace Arithmetic.FourTermFunctionFields
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven

variable {K F : Type} [Field K] [IsAlgClosed K] [Field F] [CharZero F] [Algebra K F] {D E : Derivation K F F}
  {u θ η : Fin 4 → F} {B : Set F} {T : (F → F) → (F → F) → Set F} {C : ValuationEvalCondition D B T} {m : Fin 4} {t : Γ}
local notation "ι" => algebraMap K F
omit [IsAlgClosed K] [CharZero F] in
theorem SpaceMvPolynomialIsCoveringMapOnData.valuationStrictBound_2 {valuationLePow : C.V → Prop} {A : KillKillData C → Prop} (R : SpaceMvPolynomialIsCoveringMapOnData C valuationLePow A) (f : (F → F) → F) {Y : Γ} (ContainsSpecialLinearPtsCondition : Y ≠ 0)
    (hY : primrecSucc Y = 0) (hT : ∀ e, f (matrixIdentity_10 C e) ∈ matrixInProof_24 C e) (hC : ∀ x, ¬ valuationLePow x → ∀ d d', A ⟨x, d⟩ → Y ≤ (C.S x).finsuppStrictBound (f ((C.S x).δ d)) →
      (C.S x).finsuppStrictBound (f ((C.S x).δ d') - f ((C.S x).δ d)) < (C.S x).finsuppStrictBound (f ((C.S x).δ d)))
    (hB : ∀ e : KillKillData C, valuationLePow e.1 → A e → W C e (f (matrixIdentity_10 C e)) < Y)
    (hN : ∀ e, A e → (∃ e', C.Edge e e') ∨ 0 ≤ primrecSucc (W C e (f (matrixIdentity_10 C e)))) (e : KillKillData C) (h : A e) :
    W C e (f (matrixIdentity_10 C e)) < Y := by
  have k := R.le f ContainsSpecialLinearPtsCondition hY hT (fun x a d d' b c => hC x a d d' b c.le) (fun e a b => aMemIntermediateField_2 _ _ hY (hB e a b).le) hN
  refine (k e h).lt_of_ne fun z => ?_
  obtain ⟨e', a, b⟩ := (R.top f hY hT hC k).ofRealEqZero ⟨h, z⟩
  exact (hB e' a b.1).ne b.2
namespace SubalgebraAddBoundMatrixIdentityData
variable (h : SubalgebraAddBoundMatrixIdentityData E u θ η C t) (hz : ∀ x m, SubringLamCondition u m (C.S x).finsuppStrictBound → (C.S x).finsuppStrictBound (inrEqPow (algebraMapMemV m u) * ZcImpl E (algebraMapMemV m u) (algebraMapMemV m θ) ^ 4) ≤ t ^ 12)
include h
omit [IsAlgClosed K] in
theorem univPiFinset (x : C.V) : (C.S x).finsuppStrictBound 4 < t := by
  rw [show (4 : F) = 2 * 2 by norm_num, map_mul, h.two]; exact mul_lt_of_lt_one_left h.tendstoAtTop h.linearIndependentIff
include hz
omit [IsAlgClosed K] in
theorem powBoundInProof_1662 {x : C.V} (a : SubringLamCondition u m (C.S x).finsuppStrictBound) {y : F} (p : Pt E (algebraMapMemV m u) (algebraMapMemV m θ) (algebraMapMemV m η) (C.S x).finsuppStrictBound y) :
    (C.S x).finsuppStrictBound (y ^ 7 * ZcImpl E (algebraMapMemV m u) (algebraMapMemV m θ)) ≤ (C.S x).finsuppStrictBound 8 := by
  have k := hz x m a
  rw [map_mul, inrEqPow, map_div₀, map_mul, map_pow, p.g1, p.g2, mul_one, one_pow, div_one, p.mvPolynomialInProof_10, ← map_mul, ← h.evalEqSuccAbove x] at k
  refine le_of_pow_le_pow_left₀ four_ne_zero zero_le' ?_
  rw [← map_pow, ← map_pow]
  exact ((congrArg (C.S x).finsuppStrictBound (by ring)).trans_le k).trans_eq (congrArg (C.S x).finsuppStrictBound (by norm_num))
omit [IsAlgClosed K] in
theorem mvPolynomialPolynomial_2 {x : C.V} (a : SubringLamCondition u m (C.S x).finsuppStrictBound) {y : F} (p : Pt E (algebraMapMemV m u) (algebraMapMemV m θ) (algebraMapMemV m η) (C.S x).finsuppStrictBound y) (d d' : (C.S x).Dir) :
    (C.S x).finsuppStrictBound (submoduleSubfield E (algebraMapMemV m u) (algebraMapMemV m θ) (algebraMapMemV m η) ((C.S x).δ d') 1 - submoduleSubfield E (algebraMapMemV m u) (algebraMapMemV m θ) (algebraMapMemV m η) ((C.S x).δ d) 1) ≤ t ∧
    (C.S x).finsuppStrictBound (germFilter (algebraMapMemV m u) 0 * (Yc E (algebraMapMemV m u) (algebraMapMemV m θ) (algebraMapMemV m η) ((C.S x).δ d') - Yc E (algebraMapMemV m u) (algebraMapMemV m θ) (algebraMapMemV m η) ((C.S x).δ d)) ^ 4) < t ^ 4 ∧
    (y = 1 → (C.S x).finsuppStrictBound (submoduleInProof_19 E (algebraMapMemV m u) (algebraMapMemV m θ) (algebraMapMemV m η) ((C.S x).δ d') - submoduleInProof_19 E (algebraMapMemV m u) (algebraMapMemV m θ) (algebraMapMemV m η) ((C.S x).δ d)) < t) ∧
    (C.S x).finsuppStrictBound (NumberFieldIsCMCondition E (algebraMapMemV m u) ((C.S x).δ d') - NumberFieldIsCMCondition E (algebraMapMemV m u) ((C.S x).δ d)) ≤ t * max 1 ((C.S x).finsuppStrictBound (subringIdentityColIdentity E (algebraMapMemV m u) 0 3)) := by
  obtain ⟨c, c0, hc⟩ := h.sc
  obtain ⟨φ, hφ⟩ := mulBoundInProof_144 (C.S x) d d'
  obtain ⟨a1, a2, a3, a4Impl⟩ := p.shift (h.powBoundInProof_1662 hz a p) (δ := (C.S x).δ d) (δ' := (C.S x).δ d') (φ := φ / ι c) fun g => by
    rw [hc, Derivation.smul_apply, Algebra.smul_def, ← mul_assoc, div_mul_cancel₀ _ ((map_ne_zero _).2 c0)]
    exact hφ g
  rw [h.two] at a1 a4Impl
  refine ⟨a1, ?_, fun z => (a3 z).trans_lt (h.univPiFinset x), a4Impl⟩
  rw [map_mul, p.mvPolynomialInProof_10, ← map_mul, show (28 : ℕ) = 7 * 4 from rfl, pow_mul, ← mul_pow, map_pow]
  exact pow_lt_pow_left₀ (a2.trans_lt (h.univPiFinset x)) zero_le' four_ne_zero
theorem subalgebraIdentity_20 {e : KillKillData C} (a : SubringLamCondition u m (W C e)) : W C e (subalgebraInProof_6 E (algebraMapMemV m u)) = 1 ∧ W C e (subringIdentityColIdentity E (algebraMapMemV m u) 1 3) = 1 := by
  obtain ⟨y, p⟩ := h.mvPolynomialEqAeval a.up
  have a1 := h.oneIdentity_25 e (by decide) p.p1
  have a3 := h.oneIdentity_25 (m := m) e (i := 2) (j := 1) (by decide) ((congrArg (C.S e.1).finsuppStrictBound (by simp only [psImpl, subringIdentityColIdentity]; ring)).trans_le
    ((C.S e.1).finsuppStrictBound.map_sub_le p.p2 p.p1))
  have k : W C e (-(subringIdentityColIdentity E (algebraMapMemV m u) 1 3 * subringIdentityColIdentity E (algebraMapMemV m u) 2 3 * (subringIdentityColIdentity E (algebraMapMemV m u) 2 3 - subringIdentityColIdentity E (algebraMapMemV m u) 1 3))) = 1 := by
    rw [Valuation.map_neg, map_mul, map_mul, a1, h.oneIdentity_25 e (by decide) p.p2, one_mul, one_mul, ← a3]
    simp only [subringIdentityColIdentity, sub_sub_sub_cancel_right]
  exact ⟨((W C e).map_eq_of_sub_lt ((yStrictBound _ _ normRightCongrRight ((p.coreInProof_2 (h.powBoundInProof_1662 hz a.up p)).trans_lt p.two)).trans_eq k.symm)).trans k, a1⟩
omit [IsAlgClosed K] [CharZero F] hz in
theorem valuationEqOne_9 {e : KillKillData C} {v : Valuation F Γ} {z f : F} {n : ℕ} (c : IsHomogeneousCondition E u θ η C m e v z n) (hf : f ∈ tendstoGtCoeff E (algebraMapMemV m u) (algebraMapMemV m θ) (algebraMapMemV m η) (matrixIdentity_10 C e))
    {Y : Γ} (ContainsSpecialLinearPtsCondition : Y ≠ 0) (hY : primrecSucc Y = 0) (a : W C e f = Y) : v f = 1 :=
  oneIdentity_34 c.pl (fun z => ContainsSpecialLinearPtsCondition (by rw [← a, z, map_zero])) ((c.tm _ (h.xMemMatrix e m hf)).1.symm.trans ((congrArg primrecSucc a).trans hY))
theorem nIdentity_56 {e : KillKillData C} {v : Valuation F Γ} {z : F} {n : ℕ} (c : IsHomogeneousCondition E u θ η C m e v z n) (a : SubringLamCondition u m (W C e)) :
    matrixIdentity_10 C e (germFilter (algebraMapMemV m u) 0) / germFilter (algebraMapMemV m u) 0 ∈ v.valuationSubring ∧ v (germFilter (algebraMapMemV m u) 0 * Yc E (algebraMapMemV m u) (algebraMapMemV m θ) (algebraMapMemV m η) (matrixIdentity_10 C e) ^ 4) ≤ 1 ∧
      (n ≠ 0 → v (germFilter (algebraMapMemV m u) 0 * Yc E (algebraMapMemV m u) (algebraMapMemV m θ) (algebraMapMemV m η) (matrixIdentity_10 C e) ^ 4) = 1 → n = 8) := by
  have x0 : matrixIdentity_10 C e (germFilter (algebraMapMemV m u) 0) / germFilter (algebraMapMemV m u) 0 ∈ v.valuationSubring := by
    show v _ ≤ 1
    rw [map_div₀, div_le_one₀ (valuationPos v (c.reg.toDt.g0Impl 0))]; exact c.hd _
  obtain ⟨r, hr, e0⟩ := polynomialDvdP (c.hd (adjugateEqDet E (algebraMapMemV m u)))
  obtain ⟨b, b1Impl, b', b2Impl, e1⟩ := c.reg.pointSubmodule_2 (fun z => by simpa [z] using (h.subalgebraIdentity_20 hz a).1) hr (zero_mem _)
    (by linear_combination e0) x0
  have := lead (X := Yc E (algebraMapMemV m u) (algebraMapMemV m θ) (algebraMapMemV m η) (matrixIdentity_10 C e)) c.pl c.ht c.reg.contDiffAtInProof (c.reg.toDt.g0Impl 0) c.hm (neg_mem c.reg.rangeInclusion.2.1) b1Impl b2Impl
    (by rwa [c.reg.toDt.existsIsIntegralStar]) c.or
  exact ⟨x0, this.1, this.2.1⟩
omit [IsAlgClosed K] in
theorem valuationLtOne_9 {x : C.V} (a : MatrixAlgCondition u (C.S x)) (m : Fin 4) : ValuationSubringValuationSubringData E (C.S x) (algebraMapMemV m u) (algebraMapMemV m θ) (algebraMapMemV m η) (C.q x) := by
  have b := h.toSubfieldExplicitInequalities.detNeAlgebraMap a
  have g : ∀ i, germFilter (algebraMapMemV m u) i = -u (algebraMapMemV m id i) / u (algebraMapMemV m id 3) := fun i => by rw [germFilter, finCasesEq u m i, finCasesEq u m 3]
  refine ⟨h.vMembership_4 b m, h.powBoundInProof_1662 hz (b.subalgebraSubring m) (h.vMembership_4 b m), C.frob x, ?_, fun d => ?_, fun i => ?_, ?_⟩
  · choose s k hk using h.hs x
    exact ⟨fun i => s (algebraMapMemV m id i) (algebraMapMemV m id 3), fun i => k (algebraMapMemV m id i) (algebraMapMemV m id 3), fun d i => by
      rw [finCasesEq θ m i, finCasesEq θ m 3, finCasesEq η m i, finCasesEq η m 3]; exact hk _ _ d⟩
  · rw [g, g, g]
    exact ⟨h.hH x b d _ _ _ (finCasesFinCasNe m _ _ (by decide)) (finCasesFinCasNe m _ _ (by decide)) (finCasesFinCasNe m _ _ (by decide)),
      h.hH x b d _ _ _ (finCasesFinCasNe m _ _ (by decide)) (finCasesFinCasNe m _ _ (by decide)) (finCasesFinCasNe m _ _ (by decide))⟩
  · obtain ⟨⟨c1, e1⟩, -⟩ := h.addBound_2 (algebraMapMemV m id i)
    obtain ⟨⟨c2, e2⟩, -⟩ := h.addBound_2 (algebraMapMemV m id 3)
    exact ⟨c1 - c2, by rw [finCasesEq θ m i, finCasesEq θ m 3, e1, e2, map_sub]⟩
  · obtain ⟨i, j, -, c⟩ := a
    have k : ∀ m i : Fin 4, algebraMapMemV m id (algebraMapMemV m id i) = i := by decide
    exact ⟨algebraMapMemV m id i, algebraMapMemV m id j, by rw [finCasesEq u m (algebraMapMemV m id i), finCasesEq u m (algebraMapMemV m id j), k, k]; exact c⟩
theorem haveIFinite (hw : ∀ e m, subringInProof_5 u m (W C e) → W C e (inrEqPow (algebraMapMemV m u) * ZcImpl E (algebraMapMemV m u) (algebraMapMemV m θ) ^ 4) ≤ t ^ 12) : False := by
  have N := h.toSubfieldExplicitInequalities
  haveI := C.finite
  have d0 := fun x => (N.differentiableOnGtFderiv x).some
  obtain ⟨x0, existsFull, top⟩ := Set.exists_max_image {x | MatrixAlgCondition u (C.S x)}
    (fun x => max t ((C.S x).finsuppStrictBound (submoduleInProof_19 E u θ η ((C.S x).δ (d0 x))))) (Set.toFinite _) (N.mv.elim fun e a => ⟨e.1, a⟩)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = max t ((C.S x0).finsuppStrictBound (submoduleInProof_19 E u θ η ((C.S x0).δ (d0 x0)))) := ⟨_, rfl⟩
  rw [← hY] at top
  have algebraMapTrace : t ≤ Y := hY ▸ le_max_left _ _
  have ContainsSpecialLinearPtsCondition := h.tendstoAtTop.trans_le algebraMapTrace
  obtain ⟨y, hy⟩ : ∃ y : K, (C.S x0).finsuppStrictBound (ι y) = Y := by
    rcases max_choice t ((C.S x0).finsuppStrictBound (submoduleInProof_19 E u θ η ((C.S x0).δ (d0 x0)))) with c | c <;> rw [hY, c]
    exacts [⟨2, by rw [map_ofNat, h.two]⟩, ((C.S x0).scale _).imp fun _ z => z.symm]
  have hRatFuncIdentity : primrecSucc Y = 0 := by rw [← hy, (C.S x0).hPrimrecSuccEqZero]
  have hPrimrecSuccEqMapPow : primrecSucc (Y ^ 4) = 0 := by rw [← hy, ← map_pow, (C.S x0).hPrimrecSuccEqZero]
  have la : ∀ x, MatrixAlgCondition u (C.S x) → ∀ d m,
      (C.S x).finsuppStrictBound (submoduleInProof_19 E (algebraMapMemV m u) (algebraMapMemV m θ) (algebraMapMemV m η) ((C.S x).δ d) - submoduleInProof_19 E u θ η ((C.S x).δ (d0 x))) < Y ∧
      (C.S x).finsuppStrictBound (Yc E (algebraMapMemV m u) (algebraMapMemV m θ) (algebraMapMemV m η) ((C.S x).δ d) - submoduleInProof_19 E u θ η ((C.S x).δ (d0 x))) < Y ∧
      (C.S x).finsuppStrictBound (submoduleInProof_19 E (algebraMapMemV m u) (algebraMapMemV m θ) (algebraMapMemV m η) ((C.S x).δ d)) ≤ Y ∧ (C.S x).finsuppStrictBound (submoduleSubfield E (algebraMapMemV m u) (algebraMapMemV m θ) (algebraMapMemV m η) ((C.S x).δ d) 1) ≤ Y := fun x a d m => by
    have v := h.valuationLtOne_9 hz a 0
    have b1Impl : (C.S x).finsuppStrictBound (submoduleInProof_19 E (algebraMapMemV m u) (algebraMapMemV m θ) (algebraMapMemV m η) ((C.S x).δ d) - submoduleInProof_19 E u θ η ((C.S x).δ d)) < t :=
      (v.pt.submoduleBound_3 v.hz (maxChoiceMapMul _ d) m).trans_lt (h.univPiFinset x)
    have b2Impl : (C.S x).finsuppStrictBound (submoduleInProof_19 E u θ η ((C.S x).δ d) - submoduleInProof_19 E u θ η ((C.S x).δ (d0 x))) < t :=
      (h.mvPolynomialPolynomial_2 hz ((N.detNeAlgebraMap a).subalgebraSubring 0) v.pt (d0 x) d).2.2.1 rfl
    have b3Impl := ((C.S x).finsuppStrictBound.map_add_lt b1Impl b2Impl).trans_le algebraMapTrace
    rw [sub_add_sub_cancel] at b3Impl
    have b4Impl := (C.S x).finsuppStrictBound.map_add_le b3Impl.le ((le_max_right _ _).trans (top x a))
    rw [sub_add_cancel] at b4Impl
    obtain ⟨pointSubmoduleLePow, phiInProof⟩ := (h.valuationLtOne_9 hz a m).aaImpl d ((h.two x).trans_le algebraMapTrace) b4Impl
    have phiInProof_2 := (C.S x).finsuppStrictBound.map_add_lt phiInProof b3Impl
    rw [sub_add_sub_cancel] at phiInProof_2
    exact ⟨b3Impl, phiInProof_2, b4Impl, pointSubmoduleLePow⟩
  have submoduleValuationSubring : ∀ {A : KillKillData C → Prop} (m : Fin 4), SpaceMvPolynomialIsCoveringMapOnData C (fun x => MatrixAlgCondition u (C.S x)) A → (∀ e, A e → SubringLamCondition u m (W C e)) →
      ∀ e, A e → W C e (submoduleSubfield E (algebraMapMemV m u) (algebraMapMemV m θ) (algebraMapMemV m η) (matrixIdentity_10 C e) 1) ≤ Y := fun m R o => R.le (fun δ => submoduleSubfield E (algebraMapMemV m u) (algebraMapMemV m θ) (algebraMapMemV m η) δ 1) ContainsSpecialLinearPtsCondition.ne' hRatFuncIdentity
    (fun e => h.xMemMatrix e m (by simp [tendstoGtCoeff])) (fun x _ d d' a b => by
      obtain ⟨z, p⟩ := h.mvPolynomialEqAeval (o _ a).up
      exact ((h.mvPolynomialPolynomial_2 hz (o _ a).up p d d').1.trans algebraMapTrace).trans_lt b) (fun e a _ => (la e.1 a e.2 m).2.2.2)
    fun e a => h.fin (o e a) (h.xMemMatrix e m (by simp [tendstoGtCoeff])) (fun R r _ g => r.rangeInclusion.2.2 g) fun v z n c =>
      c.reg.rangeInclusion.2.2 (subsemiringDepEqMul (h.valuationEqOne_9 c (by simp [tendstoGtCoeff]) one_ne_zero normRightCongrRight (h.subalgebraIdentity_20 hz (o e a)).1))
  have continuousLinearMapProj_2 := N.subfieldGt_2.le (fun δ => submoduleInProof_19 E (algebraMapMemV 0 u) (algebraMapMemV 0 θ) (algebraMapMemV 0 η) δ) ContainsSpecialLinearPtsCondition.ne' hRatFuncIdentity (fun e => h.xMemMatrix e 0 (by simp [tendstoGtCoeff]))
    (fun x _ d d' a b => (((h.mvPolynomialPolynomial_2 hz (a.subalgebraSubring 0).up (h.vMembership_4 (fun i => dualNumberDirEq _ d (a i)) 0) d d').2.2.1 rfl).trans_le algebraMapTrace).trans b)
    (fun e a _ => (la e.1 a e.2 0).2.2.1) fun e a => h.fin (a.subalgebraSubring 0) (h.xMemMatrix e 0 (by simp [tendstoGtCoeff]))
      (fun R r g _ => (r.vEqAlgebraicIndependent g).2.2.2.1) fun v z n c => (c.reg.vEqAlgebraicIndependent (h.germFilterMemValuationSubring c a)).2.2.2.1
  have ratFunc_6 : ∀ m x, ¬ MatrixAlgCondition u (C.S x) → ∀ d d', subringInProof_5 u m (W C ⟨x, d⟩) →
      Y ^ 4 ≤ (C.S x).finsuppStrictBound (germFilter (algebraMapMemV m u) 0 * Yc E (algebraMapMemV m u) (algebraMapMemV m θ) (algebraMapMemV m η) ((C.S x).δ d) ^ 4) → (C.S x).finsuppStrictBound (germFilter (algebraMapMemV m u) 0 * Yc E (algebraMapMemV m u) (algebraMapMemV m θ) (algebraMapMemV m η) ((C.S x).δ d') ^ 4 -
        germFilter (algebraMapMemV m u) 0 * Yc E (algebraMapMemV m u) (algebraMapMemV m θ) (algebraMapMemV m η) ((C.S x).δ d) ^ 4) < (C.S x).finsuppStrictBound (germFilter (algebraMapMemV m u) 0 * Yc E (algebraMapMemV m u) (algebraMapMemV m θ) (algebraMapMemV m η) ((C.S x).δ d) ^ 4) := fun m x _ d d' a b => by
    obtain ⟨z, p⟩ := h.mvPolynomialEqAeval (N.notBallCountable _ m a).up
    exact powStrictBound_9 _ (((h.mvPolynomialPolynomial_2 hz (N.notBallCountable _ m a).up p d d').2.1.trans_le (pow_le_pow_left' algebraMapTrace 4)).trans_le b)
  have cardInProof_8 := fun m => (N.subringGt_10 m).le (fun δ => germFilter (algebraMapMemV m u) 0 * Yc E (algebraMapMemV m u) (algebraMapMemV m θ) (algebraMapMemV m η) δ ^ 4) (pow_pos ContainsSpecialLinearPtsCondition 4).ne' hPrimrecSuccEqMapPow
    (fun e => h.xMemMatrix e m (by simp [tendstoGtCoeff])) (fun x a d d' b c => ratFunc_6 m x a d d' b c.le) (fun e a _ => by
      have := (C.S e.1).finsuppStrictBound.map_add_le (la e.1 a e.2 m).2.1.le ((le_max_right _ _).trans (top _ a))
      rw [sub_add_cancel] at this
      rw [map_mul, (N.detNeAlgebraMap a).g0Impl h.ne, one_mul, map_pow]; exact pow_le_pow_left' this 4)
    fun e a => h.fin (N.notBallCountable e m a) (h.xMemMatrix e m (by simp [tendstoGtCoeff]))
      (fun R r g _ => (r.vEqAlgebraicIndependent g).2.2.2.2.1 fun z => by simpa [z] using (h.subalgebraIdentity_20 hz (N.notBallCountable e m a)).1)
      fun v z n c => (h.nIdentity_56 hz c (N.notBallCountable e m a)).2.1
  obtain ⟨e0, m, s0, mvPolynomialInProof⟩ : ∃ (e : KillKillData C) (m : Fin 4), subringInProof_5 u m (W C e) ∧ W C e (germFilter (algebraMapMemV m u) 0 * Yc E (algebraMapMemV m u) (algebraMapMemV m θ) (algebraMapMemV m η) (matrixIdentity_10 C e) ^ 4) = Y ^ 4 := by
    obtain ⟨L, hL⟩ : ∃ L, L = submoduleInProof_19 E u θ η ((C.S x0).δ (d0 x0)) * ι y⁻¹ := ⟨_, rfl⟩
    have sc : ∀ (w : Valuation F Γ) x, w (ι y) = Y → w (x * ι y⁻¹) = w x / Y := fun w x a => by
      rw [map_inv₀, ← div_eq_mul_inv, map_div₀, a]
    have wyImpl := fun d => (algebraMapIdentity_66 (C.S x0) d y).trans hy
    have L1 : (C.S x0).finsuppStrictBound L ≤ 1 := by rw [hL, sc _ _ hy, div_le_one₀ ContainsSpecialLinearPtsCondition, hY]; exact le_max_right _ _
    have finrankEqProd : ∀ {X}, (C.S x0).finsuppStrictBound (X - submoduleInProof_19 E u θ η ((C.S x0).δ (d0 x0))) < Y → (C.S x0).finsuppStrictBound (X * ι y⁻¹ - L) < 1 :=
      fun a => by rwa [hL, ← sub_mul, sc _ _ hy, div_lt_one₀ ContainsSpecialLinearPtsCondition]
    have U0Impl := N.detNeAlgebraMap existsFull
    have hMemOfMemNhdsWithinIdentity : ∀ j, (C.S x0).finsuppStrictBound (germFilter u j) = 1 := (sumEqSubmodule (h.vMembership_4 U0Impl 0)).1
    have val : ∀ d m {X}, SubringLamCondition u m ((C.S x0).w d) → (C.S x0).finsuppStrictBound L = 1 →
        (C.S x0).finsuppStrictBound (X - submoduleInProof_19 E u θ η ((C.S x0).δ (d0 x0))) < Y → (C.S x0).w d (germFilter u 0 * germFilter u 1 * germFilter u 2 * L ^ 4) =
          (C.S x0).w d (germFilter (algebraMapMemV m u) 0 * X ^ 4) / Y ^ 4 * (C.S x0).w d (germFilter u (algebraMapMemV m id 3)) ^ 4 := fun d m X a b c => by
      rw [germFilterIdentity_4 h.ne m, map_mul, map_mul, map_mul, map_mul, map_mul, a.cartanMatrixIdentity h.ne (i := 1) (by decide),
        a.cartanMatrixIdentity h.ne (i := 2) (by decide), map_pow, map_pow, map_pow, ← isOpenMemTarget _ d ((finrankEqProd c).trans_eq b.symm), sc _ _ (wyImpl d),
        mul_one, mul_one, div_pow, mul_right_comm, mul_div_assoc]
    have smImpl : (C.S x0).finsuppStrictBound L < 1 → (C.S x0).finsuppStrictBound (germFilter u 0 * germFilter u 1 * germFilter u 2 * L ^ 4) < 1 := fun a => by
      rw [map_mul, map_mul, map_mul, hMemOfMemNhdsWithinIdentity, hMemOfMemNhdsWithinIdentity, hMemOfMemNhdsWithinIdentity, map_pow, one_mul, one_mul, one_mul]
      exact pow_lt_one₀ zero_le' a four_ne_zero
    have v : ValuationSubringValuationSubringData E (C.S x0) u θ η (C.q x0) := h.valuationLtOne_9 hz existsFull 0
    obtain ⟨d, i, b1Impl, b2Impl, b3Impl⟩ := v.exit ((C.levelSeven x0).imp fun _ a => ⟨a.1, a.2.1, fun g g0Impl b d =>
        ⟨(a.2.2 g g0Impl b d).1, (a.2.2 g g0Impl b d).2.1, fun z => z.elim⟩⟩) (y := y⁻¹) (L := L)
      (show (C.S x0).finsuppStrictBound _ ≤ 1 by rwa [sc _ _ hy, div_le_one₀ ContainsSpecialLinearPtsCondition, h.two]) L1
      (by
        rw [hL, sc _ _ hy, sc _ _ hy, div_eq_one_iff_eq ContainsSpecialLinearPtsCondition.ne', div_eq_one_iff_eq ContainsSpecialLinearPtsCondition.ne', h.two, hY]
        exact (max_choice _ _).imp Eq.symm Eq.symm)
      (fun d => finrankEqProd (la x0 existsFull d 0).1) (fun d a => by
        have a' : ∀ i, (C.S x0).w d (u i) = (C.S x0).w d (u 3) := fun i => by
          have := a i
          rwa [germFilter, map_div₀, Valuation.map_neg, div_eq_one_iff_eq (valuationPos _ (h.ne 3)).ne'] at this
        have un : subfieldInProof_2 u (W C ⟨x0, d⟩) := fun i => maxIdentity_3.2 fun j => ((a' j).trans (a' i).symm).le
        refine ⟨L1.lt_or_eq.elim (fun c => (yStrictBound _ d normRightCongrRight c).le) fun c => ?_, ?_⟩
        · rw [← isOpenMemTarget _ d ((finrankEqProd (la x0 existsFull d 0).1).trans_eq c.symm), sc _ _ (wyImpl d), div_le_one₀ ContainsSpecialLinearPtsCondition]; exact continuousLinearMapProj_2 _ un
        · rw [sc _ _ (wyImpl d), div_le_one₀ ContainsSpecialLinearPtsCondition]; exact submoduleValuationSubring 0 N.subfieldGt_2 (fun _ z => z.subalgebraSubring 0) _ un)
      fun d => by
        rcases L1.lt_or_eq with c | c
        · exact ⟨3, by
            rw [← map_pow]; exact (DualNumberInProof.eqOrNeZeroLtIffLt _ d ((smImpl c).trans_eq (by rw [map_pow, hMemOfMemNhdsWithinIdentity, one_pow]))).le⟩
        rcases subfieldSubring ((C.S x0).w d) u with a | ⟨m, a⟩
        · refine ⟨_, (val d 0 (a.subalgebraSubring 0) c (la x0 existsFull d 0).1).trans_le (mul_le_of_le_one_left' ?_)⟩
          rw [div_le_one₀ (pow_pos ContainsSpecialLinearPtsCondition 4), map_mul, a.g0Impl h.ne, one_mul, map_pow]
          exact pow_le_pow_left' (continuousLinearMapProj_2 ⟨x0, d⟩ a) 4
        · exact ⟨_, (val d m (N.notBallCountable ⟨x0, d⟩ m a) c (la x0 existsFull d m).2.1).trans_le
            (mul_le_of_le_one_left' ((div_le_one₀ (pow_pos ContainsSpecialLinearPtsCondition 4)).2 (cardInProof_8 m ⟨x0, d⟩ a)))⟩
    rw [germFilter, map_div₀, Valuation.map_neg, div_lt_one₀ (valuationPos _ (h.ne 3))] at b1Impl
    have a : subringInProof_5 u i (W C ⟨x0, d⟩) := b1Impl.trans_le (unfoldLeSupLe _ _ _)
    rw [val d i (N.notBallCountable _ i a) (L1.lt_or_eq.resolve_left fun c => b3Impl.not_gt (yStrictBound _ d normRightCongrRight (smImpl c)))
      (la x0 existsFull d i).2.1] at b3Impl
    exact ⟨⟨x0, d⟩, i, a, le_antisymm (cardInProof_8 i _ a) ((one_le_div₀ (pow_pos ContainsSpecialLinearPtsCondition 4)).1
      (b3Impl.trans (mul_le_of_le_one_right' (pow_le_one' (b2Impl _) 4))))⟩
  have R := (N.subringGt_10 m).top (fun δ => germFilter (algebraMapMemV m u) 0 * Yc E (algebraMapMemV m u) (algebraMapMemV m θ) (algebraMapMemV m η) δ ^ 4) hPrimrecSuccEqMapPow (fun e => h.xMemMatrix e m (by simp [tendstoGtCoeff])) (ratFunc_6 m) (cardInProof_8 m)
  have hMulEqLeTrans : ∀ {e v z n}, IsHomogeneousCondition E u θ η C m e v z n → subringInProof_5 u m (W C e) ∧ W C e (germFilter (algebraMapMemV m u) 0 * Yc E (algebraMapMemV m u) (algebraMapMemV m θ) (algebraMapMemV m η) (matrixIdentity_10 C e) ^ 4) = Y ^ 4 →
      n = 0 ∨ n = 8 := fun c a => (Classical.em _).imp_right fun n0 => (h.nIdentity_56 hz c (N.notBallCountable _ m a.1)).2.2 n0
    (h.valuationEqOne_9 c (by simp [tendstoGtCoeff]) (pow_pos ContainsSpecialLinearPtsCondition 4).ne' hPrimrecSuccEqMapPow a.2)
  have g0Impl : ∀ e, subringInProof_5 u m (W C e) → W C e (germFilter (algebraMapMemV m u) 0) < 1 := fun e a => ((N.notBallCountable e m a).g0Impl h.ne).2.2 a
  have toLocInProof_2 := R.valuationStrictBound_2 (fun _ => germFilter (algebraMapMemV m u) 0 * subringIdentityColIdentity E (algebraMapMemV m u) 0 3 ^ 8) one_ne_zero normRightCongrRight (fun e => h.xMemMatrix e m (by simp [tendstoGtCoeff]))
    (fun _ _ _ _ _ a => statement_eq_proof_type (zero_lt_one.trans_le a)) (fun e a b => by
      rw [map_mul, map_pow, h.oneIdentity_25 e (by decide) ((sumEqSubmodule (h.vMembership_4 (N.detNeAlgebraMap a) m)).2 0 (by decide)).1, one_pow, mul_one]
      exact g0Impl e b.1)
    fun e a => h.fin (N.notBallCountable e m a.1) (h.xMemMatrix e m (by simp [tendstoGtCoeff])) (fun R r g _ => (r.vEqAlgebraicIndependent g).2.2.2.2.2.1) fun v z n c => by
      simpa [c.reg.toDt.existsIsIntegralStar] using subringIdentityLeOne c.pl c.ht c.reg.contDiffAtInProof (c.reg.toDt.g0Impl 0) c.hm (one_mem _) (zero_mem _)
        ((hMulEqLeTrans c a).imp_right Eq.ge)
  have hJBound_3 := R.valuationStrictBound_2 (fun δ => germFilter (algebraMapMemV m u) 0 * NumberFieldIsCMCondition E (algebraMapMemV m u) δ ^ 8) (pow_pos h.tendstoAtTop 8).ne' (h.tod 8) (fun e => h.xMemMatrix e m (by simp [tendstoGtCoeff]))
    (fun x nb d d' a b => by
      have o := (N.notBallCountable _ m a.1).up
      obtain ⟨z, p⟩ := h.mvPolynomialEqAeval o
      refine powStrictBound_9 _ (lt_of_lt_of_le ?_ b)
      rw [map_mul, map_pow]
      refine (mul_le_mul' le_rfl (pow_le_pow_left' (h.mvPolynomialPolynomial_2 hz o p d d').2.2.2 8)).trans_lt ?_
      rw [mul_pow, mul_left_comm]
      refine mul_lt_of_lt_one_right (pow_pos h.tendstoAtTop 8) ?_
      rcases max_choice 1 ((C.S x).finsuppStrictBound (subringIdentityColIdentity E (algebraMapMemV m u) 0 3)) with c | c <;> rw [c]
      · rw [one_pow, mul_one]; exact (o.g0Impl h.ne).2.2 (N.nMembership_6 nb a.1)
      · rw [← map_pow, ← map_mul]; exact tendstoGtAtTop_10 _ d normRightCongrRight fun d' => toLocInProof_2 ⟨x, d'⟩ (R.inner x nb d d' a))
    (fun e a b => by
      rw [map_mul, map_pow]
      exact (mul_le_mul' le_rfl (pow_le_pow_left' (((h.valuationLtOne_9 hz a m).jjImpl e.2).trans_eq (h.mapDomainEqDegree e)) 8)).trans_lt
        (mul_lt_of_lt_one_left (pow_pos h.tendstoAtTop 8) (g0Impl e b.1)))
    fun e a => h.fin (N.notBallCountable e m a.1) (h.xMemMatrix e m (by simp [tendstoGtCoeff])) (fun R r g _ => (r.vEqAlgebraicIndependent g).2.2.2.2.2.2) fun v z n c => by
      have := subringIdentityLeOne c.pl c.ht c.reg.contDiffAtInProof (c.reg.toDt.g0Impl 0) c.hm (neg_mem (c.reg.all 1 (by decide)).2.2.2)
        (mul_mem (h.nIdentity_56 hz c (N.notBallCountable e m a.1)).1 (c.reg.all 1 (by decide)).1) ((hMulEqLeTrans c a).imp_right Eq.ge)
      rw [c.reg.toDt.existsIsIntegralStar] at this
      exact (congrArg v (by rw [NumberFieldIsCMCondition]; ring)).trans_le this
  have t1 := fun e => h.tm e m 1 (by simp [tendstoGtCoeff]) (germFilter (algebraMapMemV m u) 0) (by simp [tendstoGtCoeff])
  have fin := R.le (fun _ => 1 / germFilter (algebraMapMemV m u) 0) one_ne_zero normRightCongrRight t1 (fun _ _ _ _ _ => statement_eq_proof_type)
    (fun e a _ => by rw [map_div₀, (N.detNeAlgebraMap a).g0Impl h.ne, map_one, div_one])
    (fun e a => h.fin (N.notBallCountable e m a.1) (t1 e) (fun R _ g _ => by rw [one_div]; exact g.2) fun v z n c => by
      have o := N.notBallCountable e m a.1
      rcases hMulEqLeTrans c a with rfl | rfl
      · rw [map_div₀, oneIdentity_34 c.pl (c.reg.toDt.g0Impl 0) c.hm, map_one, div_one]
      refine ((algebraMapMemEval c.pl c.ht c.reg c.hd c.hm (fun x hx y hy b => ?_)
        (h.valuationEqOne_9 c (by simp [tendstoGtCoeff]) one_ne_zero normRightCongrRight (h.subalgebraIdentity_20 hz o).1) (h.valuationEqOne_9 c (by simp [tendstoGtCoeff]) one_ne_zero normRightCongrRight (h.subalgebraIdentity_20 hz o).2)
        (h.valuationEqOne_9 c (by simp [tendstoGtCoeff]) (pow_pos ContainsSpecialLinearPtsCondition 4).ne' hPrimrecSuccEqMapPow a.2) ((h.mapDomainEqDegree e).trans_lt h.linearIndependentIff) (h.subalgebraIdentity_20 hz o).1 (h.subalgebraIdentity_20 hz o).2
        ((h.mapDomainEqDegree e).trans_le algebraMapTrace) ?_ (submoduleValuationSubring m (N.subringGt_10 m) (fun e => N.notBallCountable e m) e a.1) (by rw [h.mapDomainEqDegree]; exact hJBound_3 e a)).ne a.2).elim
      · rcases eq_or_ne y 0 with rfl | y0Impl
        · rw [map_zero] at b ⊢; exact valuationPos _ (v.ne_zero_iff.1 b.ne')
        · refine lt_of_not_ge fun k => b.not_ge ?_
          have := (c.tm _ (h.tm e m x hx y hy)).2 (by rwa [map_div₀, div_le_one₀ (valuationPos _ y0Impl)])
          rwa [map_div₀, div_le_one₀ (valuationPos _ y0Impl)] at this
      · have := hw e m a.1
        rw [map_mul, inrEqPow, map_div₀, map_mul, map_pow, o.cartanMatrixIdentity h.ne (i := 1) (by decide), o.cartanMatrixIdentity h.ne (i := 2) (by decide),
          mul_one, one_pow, div_one, ← map_mul] at this
        rwa [h.mapDomainEqDegree]) e0 ⟨s0, mvPolynomialInProof⟩
  rw [map_div₀, map_one, div_le_one₀ (valuationPos _ ((h.dt.algebraMapMemV m).g0Impl 0))] at fin
  exact fin.not_gt (g0Impl e0 s0)
omit hz in
theorem mulEqInr {e : KillKillData C} {v : Valuation F Γ} (b : PlacePrimrecSuccCondition_2 (C.S e.1) (C.q e.1 e.2) (matrixInProof_24 C e) e.2 v) (i : Fin 4) :
    valuationIdentity v u i = 0 ∨ valuationIdentity v u i = 8 := by
  by_cases a : subringInProof_5 u i (W C e)
  · obtain ⟨z, n, c⟩ := h.mvPolynomialInProof_20 (h.notBallCountable e i a) b
    have := h.withBotRecBotCoe.resolve_left (fun k => h.haveIFinite k.2 k.1) e i a v z n c
    rw [c.ord]; omega
  · left
    rw [valuationIdentity, mapDivDivLeOneEq h.ne (fun i j => (b.2.2.2.2 _ (h.rtImpl e i j)).2) (le_antisymm (unfoldLeSupLe _ _ _) (not_lt.1 a)), sub_self]
end SubalgebraAddBoundMatrixIdentityData

end Arithmetic.FourTermFunctionFields

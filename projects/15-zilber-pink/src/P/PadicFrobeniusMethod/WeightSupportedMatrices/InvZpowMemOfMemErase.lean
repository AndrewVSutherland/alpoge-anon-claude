import P.PadicFrobeniusMethod.WeightSupportedMatrices.SNeMass

set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions.Q
open Matrix hiding inv_zpow
open PureShimura.PadicFrobenius PureShimura.PadicFrobenius.K Filter
open MvPolynomial hiding funext
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction Eqv isAlgebraicIff SubfieldWittVectorCondition dNotMemAdjoin ValuationLamCondition)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank)
open AutomorphicForms.P (subalgebraInProof_6)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p d M k κ j : ℕ} {α β : FlipCondition D.n ℚ} {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} {x : MatrixMvPolynomialCondition D.n ℝ}

theorem uniformPoints_7 (cn : AutomorphicForms.BasisAevalIdentityCondition) (sl : AdelicGaloisAction.SL) (subIsSymm : HeckeWronskians.SubmoduleMvPolynomialCondition_2) (subringInProof_18 : CharZeroFamCondition_2) : MvPolynomialTotalDegreeCondition_11 := by
  intro D C p v k M w m h3
  have b := (C.base M m h3).1
  obtain ⟨k', mvPolynomialInProof, w'⟩ := b.full
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 v.hp.1.ne_zero
  have sc : ∀ κ f, D.subringInProof_4 M (k * κ) f → ∀ᶠ j : ℕ in atTop, SubfieldWittVectorCondition C v M κ ((p : ℂ) ^ j • f) := fun κ f a =>
    (isBoundedAtImInftyGtModularForm v cn sl subIsSymm w m a).mono fun j h => (algIffMatrix v (subringGt_2 w) h3).2 ⟨⟨(subalgebraInProof_6 D).smul_mem a.1 _, fun γ c y q => by
      simp only [Pi.smul_apply, a.2 γ c y q, smul_eq_mul]; ring⟩, fun y q => by
        rw [Pi.smul_apply, smul_eq_mul, map_mul, map_pow, v.hp.2, inv_pow, inv_mul_le_iff₀
          (pow_pos (Nat.cast_pos.2 v.hp.1.pos) j)]
        exact h y q⟩
  refine ⟨fun κ f => ⟨fun a => ((algIffMatrix v (subringGt_2 w) h3).1 a).1, fun a => (sc κ f a).exists.elim fun j h =>
    ⟨_, pow_ne_zero j p0, h⟩⟩, fun y q => ?_, fun S c y q n => ?_, fun u κ f i hu a => ⟨fun y c => (hu _).2 ?_,
      fun y₀ q n => ?_⟩⟩
  · obtain ⟨i, e⟩ := Function.ne_iff.1 (b.model.ne y q)
    obtain ⟨j, h⟩ := (eventually_all.2 fun a => sc k' _ ((congrArg (D.subringInProof_4 M · _) (by
      rw [← Nat.mul_succ, Nat.succ_pred_eq_of_pos w.1, mul_comm])).mp
        (subringGtMul (subringGtPow (subringGt_2 ⟨mvPolynomialInProof, w'⟩ i) k.pred) (subringGt_2 ⟨mvPolynomialInProof, w'⟩ a)))).exists
    exact ⟨k', fun x => p ^ j * C.θ M x i ^ k.pred, mul_ne_zero (pow_ne_zero j p0) (pow_ne_zero _ e), fun a =>
      (congrArg _ (funext fun x => (mul_assoc _ _ _).symm)).mp (h a)⟩
  · obtain ⟨T, t, rfl⟩ := (subringInProof_18 D M _ _ _ m h3 b S).2 c
    obtain ⟨f, a, e⟩ : ∃ f ∈ T, f y ≠ 0 := by
      by_contra! z
      exact n ⟨q, z⟩
    obtain ⟨i, P, h, -, rfl⟩ := t a
    obtain ⟨j, h⟩ := (sc (k' * i) _ (mul_comm _ k ▸ subringGtPow ((w' i _).2 ⟨P, h, fun _ _ => rfl⟩) k)).exists
    exact ⟨_, _, h, mul_ne_zero (pow_ne_zero j p0) (pow_ne_zero _ e), fun x z =>
      mul_eq_zero_of_right _ ((congrArg (· ^ k) (z.2 _ a)).trans (zero_pow w.1.ne'))⟩
  · have z := v.ν.pos c.2.1
    obtain ⟨-, l, e⟩ := valuePos_17 (C := C) v c.1
    rw [map_div₀, map_pow, div_le_one (pow_pos z κ)]
    exact (a.2.1 y c.1).trans (pow_le_pow_left₀ (valuePos_17 v c.1).1.le (e.trans_le ((div_le_one z).1
      ((map_div₀ v.ν _ _).symm.trans_le ((hu _).1 (c.2.2.1 l))))) κ)
  have t := subringInProof_38 (subringGt_2 w i) h3
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero mvPolynomialInProof.ne'
  obtain ⟨P, p1, p2⟩ := (w' (k * κ) _).1 ((congrArg (D.subringInProof_4 M · _) (by rw [Nat.succ_eq_add_one]; ring)).mp
    (subringGtMul ((algIffMatrix v (subringGt_2 w) h3).1 a).1 (subringGtPow t (κ * l))))
  obtain ⟨Q, q1Impl, q2Impl⟩ := (w' (k * κ) _).1 ((congrArg (D.subringInProof_4 M · _) (by rw [Nat.succ_eq_add_one]; ring)).mp
    (subringGtPow t (κ + κ * l)))
  exact ⟨_, P, Q, p1, q1Impl, (q2Impl y₀ q).symm.trans_ne (pow_ne_zero _ n), fun y c z => by
    rw [← p2 y c, ← q2Impl y c]
    simp only [pow_add]
    rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ z)]⟩

theorem hb0Impl (cn : AutomorphicForms.BasisAevalIdentityCondition) (sl : AdelicGaloisAction.SL) : PowerSeriesCondition_3 := fun finrankEqProd cs D C _ _ => ⟨1, one_pos, fun p _ e _ _ j => by
  generalize e.v = v
  obtain ⟨k, w⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨T, t⟩ := (cs D (p ^ j) 3 three_pos).1
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 v.hp.1.one_lt
  obtain ⟨a, h⟩ := ((eventually_all_finset T).2 fun β _ => (eventually_imp_distrib_left (p := DenEqvCondition D D (p ^ j) β)).2 fun b =>
    eventually_all.2 fun i => (show ∀ᶠ a : ℕ in atTop, ∀ y ∈ D.X, v.ν (sNeMass k β (C.θ 3 · i) y) ≤ p ^ a * dNotMemAdjoin C v y by
      obtain ⟨M, m, s⟩ := (sl D _ (subsemiringDep_5 b)).1 3 three_pos
      obtain ⟨c, c0, h⟩ := ((finrankEqProd D C p v k (M * 3) w (by omega) (dvd_mul_left _ _)).1 1 (sNeMass k β (C.θ 3 · i))).2
        (by rw [mul_one]; exact subringInProof_38 (s k _ (subringGt_2 w i)) (dvd_mul_right _ _))
      refine ((tendsto_pow_atTop_atTop_of_one_lt p1).eventually_ge_atTop (v.ν c)⁻¹).mono fun a q y z => le_trans ?_
        (mul_le_mul_of_nonneg_right q (valuePos_17 v z).1.le)
      rw [le_inv_mul_iff₀ (v.ν.pos c0), ← map_mul, ← pow_one (dNotMemAdjoin C v y)]
      exact h.2.1 y z)).exists
  have u : ∀ α, DenEqvCondition D D (p ^ j) α → ∀ y ∈ D.X, dNotMemAdjoin C v (algebraicIndependentEqZero α y) ≤ p ^ a * dNotMemAdjoin C v y * v.ν (D.castGt (idealEqFinrank α) y) ^ k := fun α b y z => by
    obtain ⟨β, c, γ, g, e⟩ := t α b
    have b' : DenEqvCondition D D (p ^ j) β := by
      have := mulApplyOfRealAdd (subMembershipAddIff (inv_mem g)) b
      rwa [e, ← mul_assoc, show algebraMapIffMul γ⁻¹ * algebraMapIffMul γ = 1 from (L.idealIdentityIdentity γ).2, one_mul, one_mul] at this
    obtain ⟨-, i, q⟩ := valuePos_17 (C := C) v (x := algebraicIndependentEqZero α y) (b.2.1.2 y z)
    have := h β c b' i y z
    rwa [← mulIdentity_199 cn (subringGt_2 w i) g b' z, ← e, sNeMass, map_div₀, map_pow, div_le_iff₀ (pow_pos (v.ν.pos (castGtDistinct_2 cn b z).1) k),
      ← q] at this
  refine ⟨a + a, k, subringGt_2 w, fun α b y z y' z' => ?_⟩
  have primrecGtUnpair := u _ (addIff b) (algebraicIndependentEqZero α y') (b.2.1.2 y' z')
  have c := congrArg (v.ν · ^ k) ((castGtDistinct_2 cn b z').2 α⁻¹)
  simp only [mulEqOne_2 b, singleIdentity_4, AutomorphicForms.P.castGtEqOne cn z', map_one, one_pow, map_mul, mul_pow] at c
  rw [← mulIdentity_6, mulEqOne_2 b, adjoinIff] at primrecGtUnpair
  have n1 := (valuePos_17 (C := C) v z).1
  have n2Impl := (valuePos_17 (C := C) v z').1
  refine (mul_le_mul (u α b y z) (mul_le_mul_of_nonneg_left primrecGtUnpair (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  linear_combination (-(p : ℝ) ^ (a + a) * (dNotMemAdjoin C v (algebraicIndependentEqZero α y') * (v.ν (D.castGt (idealEqFinrank α) y) ^ k * dNotMemAdjoin C v y))) * c⟩

theorem existsMulIdentityExistsImp (hp : p.Prime) (h : DenEqvCondition D D (p ^ j) α) {q} : PosLinMonLinData q 1 (matrixInProof_10 p α) := by
  simpa only [Nat.cast_pow, norm_pow, valuationIdentity_7 hp, one_pow, inv_one] using matrixInProof_229 (q := q) h
theorem hasSumGtMul (hp : p.Prime) {γ δ : memPts D.n} {k : FlipCondition D.n (expAevalIdentity p)} (h : α ∈ HsImpl D j M k) (g : γ ∈ D.subMembership M) (g' : δ ∈ D.subMembership M) :
    algebraMapIffMul γ * α * algebraMapIffMul δ ∈ HsImpl D j M k :=
  ⟨by simpa only [one_mul, mul_one] using mulApplyOfRealAdd (mulApplyOfRealAdd (subMembershipAddIff g) h.1) (subMembershipAddIff g'), normIff_2.2 fun q => by
    simpa only [one_mul, mul_one, matrixIdentity_17] using ((normIff_2.1 (matrixInProof_200 g hp) q).coeffMemW (normIff_2.1 h.2 q) (norm_nonneg _) (matrixInProof_127 γ)
      ((normIff_2.1 h.2 q).symm.subAddCancelMono (normLeHouse q M) (existsMulIdentityExistsImp hp h.1))).coeffMemW (normIff_2.1 (matrixInProof_200 g' hp) q) (norm_nonneg _)
        ((matrixInProof_127 γ).valuationIdentity_13 (existsMulIdentityExistsImp hp h.1)) outEqF⟩

theorem prodIdentity_2 (cn : AutomorphicForms.BasisAevalIdentityCondition) (sl : AdelicGaloisAction.SL) (ho : mvPolynomialInProof_2.CastGtContinuousOnCondition) : UpdateFielCondition := by
  rintro D C p _ v j a M κ f u ⟨m, h3, cp⟩ ⟨k, w, hb⟩ F ⟨α, hα⟩
  classical
  obtain ⟨T, t1, t2, t3Impl⟩ := (addIffEqZeroOrPo D 1 M m).2 p j u cp
  obtain ⟨f1, f2⟩ := (algIffMatrix v w h3).1 F
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 v.hp.1.one_lt
  have p0 : (0 : ℝ) < p := one_pos.trans p1
  have y0Impl : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have valuationIdentity_7 := fun x q => (valuePos_17 (C := C) v (x := x) q).1
  have valuationBound : ∀ β ∈ HsImpl D j M u, ∀ y ∈ D.X, algebraicIndependentEqZero β y ∈ D.X := fun β b => b.1.2.1.2
  obtain ⟨R, hR⟩ : ∃ R : FlipCondition D.n ℚ → MatrixMvPolynomialCondition D.n ℝ → ℝ, ∀ β y, R β y = dNotMemAdjoin C v (algebraicIndependentEqZero β y) / (v.ν (D.castGt (idealEqFinrank β) y) ^ k * dNotMemAdjoin C v y) :=
    ⟨_, fun _ _ => rfl⟩
  have dp : ∀ β ∈ HsImpl D j M u, ∀ y ∈ D.X, 0 < v.ν (D.castGt (idealEqFinrank β) y) ^ k * dNotMemAdjoin C v y := fun β b y q =>
    mul_pos (pow_pos (v.ν.pos (castGtDistinct_2 cn b.1 q).1) k) (valuationIdentity_7 y q)
  have sc : ∀ β ∈ HsImpl D j M u, ∃ c : ℂ, ∀ y ∈ D.X, v.ν c * R β y ≤ 1 ∧ 1 ≤ p ^ (a + 1) * (v.ν c * R β y) := fun β b => by
    have o : ∀ y ∈ D.X, ∀ y' ∈ D.X, R β y ≤ p ^ a * R β y' := fun y q y' q' => by
      rw [hR, hR, ← mul_div_assoc, div_le_div_iff₀ (dp β b y q) (dp β b y' q'), mul_assoc ((p : ℝ) ^ a)]
      exact hb β b.1 y q y' q'
    have u := fun y q => le_csSup ⟨_, Set.forall_mem_image.2 fun y q => o y q _ y0Impl⟩ (Set.mem_image_of_mem (R β) (x := y) q)
    obtain ⟨n, n1, n2Impl⟩ := exists_mem_Ioc_zpow ((hR β _ ▸ div_pos (valuationIdentity_7 _ (valuationBound β b _ y0Impl)) (dp β b _ y0Impl)).trans_le (u _ y0Impl)) p1
    refine ⟨(p : ℂ) ^ (n + 1), fun y q => ?_⟩
    rw [map_zpow₀, v.hp.2, inv_zpow, inv_mul_le_one₀ (zpow_pos p0 _), mul_left_comm, one_le_inv_mul₀ (zpow_pos p0 _),
      zpow_add_one₀ p0.ne', pow_succ, mul_right_comm]
    exact ⟨(u y q).trans (zpow_add_one₀ p0.ne' n ▸ n2Impl), mul_le_mul_of_nonneg_right (n1.le.trans (csSup_le
      ⟨_, _, y0Impl, rfl⟩ (Set.forall_mem_image.2 fun y' q' => o y' q' y q))) p0.le⟩
  choose! c hc using sc
  choose! ρ r1 r2 using t3Impl
  have s0 : ∀ y ∈ D.X, 0 ≤ logHeightLeFinrank_2 C v κ f y ∧ logHeightLeFinrank_2 C v κ f y ≤ 1 := fun y q =>
    ⟨div_nonneg (v.ν.nonneg _) (pow_pos (valuationIdentity_7 y q) κ).le, (div_le_one (pow_pos (valuationIdentity_7 y q) κ)).2 (f2 y q)⟩
  have s1 : ∀ β ∈ HsImpl D j M u, ∀ y ∈ D.X, sNeMass (k * κ) (ρ β) f y = sNeMass (k * κ) β f y := fun β b y q => by
    obtain ⟨h, γ, g, e⟩ := r1 β b
    rw [← mulIdentity_199 cn f1 g (t2 h).1 q, ← e]
  have s2 : ∀ β ∈ HsImpl D j M u, ∀ y ∈ D.X, logHeightLeFinrank_2 C v κ f (algebraicIndependentEqZero (ρ β) y) = logHeightLeFinrank_2 C v κ f (algebraicIndependentEqZero β y) := fun β b y q => by
    obtain ⟨h, γ, g, e⟩ := r1 β b
    have z := valuationBound _ (t2 h) y q
    have n0 := pow_ne_zero (k * κ) (v.ν.pos (castInProof_4 γ ▸ (castGtDistinct_2 cn (subMembershipAddIff g) z).1)).ne'
    rw [congrArg (algebraicIndependentEqZero · y) e, mulIdentity_6, arithmeticActionMulIdentity, logHeightLeFinrank_2, logHeightLeFinrank_2, f1.2 γ g _ z, show dNotMemAdjoin C v (arithmeticAction γ _) = _ * dNotMemAdjoin C v _ from
      (iSup_congr fun i => (congrArg v.ν ((w i).2 γ (subMembershipLePow h3 g) _ z)).trans (map_mul _ _ _)).trans
        (Real.mul_iSup_of_nonneg (v.ν.nonneg _) _).symm, map_mul, map_pow, map_pow, mul_pow, ← pow_mul, mul_div_mul_left _ _ n0]
  have minpolyIdentity : ∀ β ∈ T, (fun y => c β ^ κ * sNeMass (k * κ) β f y) ∈ subalgebraInProof_6 D := fun β b =>
    (subalgebraInProof_6 D).smul_mem (((sl D _ (subsemiringDep_5 (t2 b).1)).1 M m).choose_spec.2 _ f f1).1 _
  have e : ∀ y ∈ D.X, logHeightLeFinrank_2 C v (T.card * κ) (fun y => ∏ β ∈ T, c β ^ κ * sNeMass (k * κ) β f y) y =
      ∏ β ∈ T, (v.ν (c β) * R β y) ^ κ * logHeightLeFinrank_2 C v κ f (algebraicIndependentEqZero β y) := fun y q => by
    rw [logHeightLeFinrank_2, map_prod, mul_comm T.card, pow_mul, ← Finset.prod_const, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun β b => ?_
    have := (valuationIdentity_7 _ (valuationBound β (t2 b) y q)).ne'
    simp only [hR, sNeMass, logHeightLeFinrank_2, map_mul, map_pow, map_div₀, mul_pow, div_pow, pow_mul]
    field_simp
  have n0 : ∀ β ∈ T, ∀ y ∈ D.X, 0 ≤ v.ν (c β) * R β y := fun β b y q =>
    pos_of_mul_pos_right (one_pos.trans_le (hc β (t2 b) y q).2) (pow_pos p0 _).le |>.le
  have l1 : ∀ y ∈ D.X, ∀ β ∈ T, _ ≤ logHeightLeFinrank_2 C v κ f (algebraicIndependentEqZero β y) := fun y q β b => (e y q).trans_le (by
    have u := fun β b => mul_le_of_le_one_left (s0 _ (valuationBound β (t2 b) y q)).1 (pow_le_one₀ (n := κ) (n0 β b y q) (hc β (t2 b) y q).1)
    have u0 := fun β b => mul_nonneg (pow_nonneg (n0 β b y q) κ) (s0 _ (valuationBound β (t2 b) y q)).1
    rw [← Finset.mul_prod_erase T _ b]
    exact (mul_le_of_le_one_right (u0 β b) (Finset.prod_le_one₀ (fun β b => u0 β (Finset.mem_of_mem_erase b)) fun β b =>
      (u β (Finset.mem_of_mem_erase b)).trans (s0 _ (valuationBound β (t2 (Finset.mem_of_mem_erase b)) y q)).2)).trans (u β b))
  have ne : T.Nonempty := ⟨_, (r1 α hα).1⟩
  refine ⟨T.card, fun y => ∏ β ∈ T, c β ^ κ * sNeMass (k * κ) β f y, ne.card_pos, t1, (algIffMatrix v w h3).2 ⟨⟨(congrArg (· ∈ subalgebraInProof_6 D)
    (Finset.prod_fn T _)).mp ((subalgebraInProof_6 D).prod_mem minpolyIdentity), fun γ g y q => ?_⟩, fun y q => (div_le_one (pow_pos (valuationIdentity_7 y q) _)).1 ((l1 y q _ ne.choose_spec).trans
      (s0 _ (valuationBound _ (t2 ne.choose_spec) y q)).2)⟩, fun y q => ⟨fun β b => ⟨s2 β b y q ▸ l1 y q _ (r1 β b).1, fun n o => ?_⟩, ?_⟩⟩
  · have h : ∀ β ∈ T, β * algebraMapIffMul γ ∈ HsImpl D j M u := fun β b => by
      simpa only [show algebraMapIffMul (1 : memPts D.n) = 1 from L.idealIdentityEqOne, one_mul] using hasSumGtMul v.hp.1 (t2 b) (one_mem _) g
    have i : Set.InjOn (fun β => ρ (β * algebraMapIffMul γ)) T := fun β b β' b' z => by
      obtain ⟨-, δ, c, e⟩ := r1 _ (h β b)
      obtain ⟨-, δ', c', e'⟩ := r1 _ (h β' b')
      refine (r2 β (t2 b) β ⟨b, 1, one_mem _, by rw [show algebraMapIffMul 1 = 1 from L.idealIdentityEqOne, one_mul]⟩).trans (r2 β (t2 b) β'
        ⟨b', δ * δ'⁻¹, mul_mem c (inv_mem c'), (IsUnit.of_mul_eq_one (M := FlipCondition D.n ℚ) _ (L.idealIdentityIdentity γ).1).mul_right_cancel ?_⟩).symm
      refine e.trans (Eq.symm ((mul_assoc _ _ _).trans ((congrArg _ e').trans ?_)))
      rw [← mul_assoc, ← mulIdentity_35, inv_mul_cancel_right]
      exact congrArg _ z.symm
    simp only [← arithmeticActionMulIdentity, castGtIdentity_8 cn (subMembershipAddIff g) q, Finset.prod_mul_distrib, Finset.prod_const, castInProof_4]
    rw [Finset.prod_nbij (f := fun β => sNeMass (k * κ) (β * algebraMapIffMul γ) f y) (g := fun β => sNeMass (k * κ) β f y) _ (fun β b => (r1 _ (h β b)).1) i (Finset.surjOn_of_injOn_of_card_le _ (fun β b => (r1 _ (h β b)).1) i le_rfl)
      fun β b => (s1 _ (h β b) y q).symm]
    ring
  · have addBound_2 := fun f h => ((ho D).2.1 f h).1 y q
    have c1 : ContinuousWithinAt (fun x => c (ρ β) ^ κ / D.castGt (idealEqFinrank β) x ^ (k * κ) *
        ∏ β ∈ T.erase (ρ β), c β ^ κ * sNeMass (k * κ) β f x) D.X y := (continuousWithinAt_const.div
      ((addBound_2 _ ((ho D).1 _)).pow _) (pow_ne_zero _ (castGtDistinct_2 cn b.1 q).1)).mul (tendsto_finsetProd _ fun β b =>
        addBound_2 _ (minpolyIdentity β (Finset.mem_of_mem_erase b)).1)
    have c2 := (o.comp_tendsto (((continuous_const.matrix_mulVec continuous_id).continuousWithinAt (x := y)).tendsto_nhdsWithin
      (valuationBound β b))).trans ((((LinearMap.toContinuousLinearMap (matrixInProof_4 β).mulVecLin).isBigO_sub _ y).congr_left
        fun x => mulVec_sub (matrixInProof_4 β) x y).norm_norm.pow n)
    refine ((c1.tendsto.isBigO_one ℝ).mul c2).congr' (eventually_nhdsWithin_of_forall fun x z => ?_)
      (.of_forall fun x => one_mul _)
    simp only [← Finset.mul_prod_erase T _ (r1 β b).1, s1 β b x z]
    rw [sNeMass, mul_right_comm, div_mul_eq_mul_div, mul_div_assoc]
    rfl
  obtain ⟨β, b, h⟩ := T.exists_min_image (fun β => logHeightLeFinrank_2 C v κ f (algebraicIndependentEqZero β y)) ne
  refine ⟨β, t2 b, ?_⟩
  rw [e y q, pow_mul _ _ T.card, ← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => (s0 _ (valuationBound β (t2 b) y q)).1) fun β' b' => (h β' b').trans ?_
  rw [← mul_assoc, pow_mul, ← mul_pow]
  exact le_mul_of_one_le_left (s0 _ (valuationBound β' (t2 b') y q)).1 (one_le_pow₀ (hc β' (t2 b') y q).2)

end PureShimura.PowerSeriesExpansions.Q

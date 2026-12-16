import P.SpecialClosureComplexity.AuxiliaryModularForms.SubgroupEvalAlgHom
import P.SpecialClosureComplexity.AuxiliaryModularForms.DomPderiv

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.AuxiliaryModularForms.A
open MvPolynomial Classical
open W (existsFderivContDiff)
open SpecialClosureComplexity (ArithmeticActionCastGtCondition MatrixZModCondition AtTopHQCondition)

theorem mNePolynomial (f : Polynomial ℕ) : ∃ e : ℕ, ∀ X : ℝ, 2 ≤ X → Polynomial.aeval X f ≤ X ^ e := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro hp hq
    refine ⟨a + b + 1, fun X h => ?_⟩
    have := pow_le_pow_right₀ (one_le_two.trans h) (Nat.le_add_right a b)
    have := pow_le_pow_right₀ (one_le_two.trans h) (Nat.le_add_left b a)
    rw [map_add, pow_succ]
    nlinarith [ha X h, hb X h, pow_nonneg (zero_le_two.trans h) (a + b)]
  | monomial n a =>
    refine ⟨a + n, fun X h => ?_⟩
    rw [Polynomial.aeval_monomial, pow_add]
    exact mul_le_mul_of_nonneg_right ((show (a : ℝ) ≤ 2 ^ a by exact_mod_cast a.lt_two_pow_self.le).trans
      (pow_le_pow_left₀ zero_le_two h a)) (pow_nonneg (zero_le_two.trans h) n)
variable {S : EvenAevalIdentityValuationData} {D : Dt} {Γ : Subgroup (memPts D.n)} {M w k : ℕ} {y : MatrixMvPolynomialCondition D.n ℝ} {f g h : MatrixMvPolynomialCondition D.n ℝ → ℂ} {s : MatrixMvPolynomialCondition D.n ℝ → mvPolynomialSubring_2 D → ℂ}
  {β : Fin (existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ} {x : mvPolynomialSubring_2 D → subringPadicAlgCl D M w} {δ : mvPolynomialSubring_2 D → Derivation ℂ (subringPadicAlgCl D M w) (subringPadicAlgCl D M w)}
theorem finrankDivLeSelfLe (D : Dt) : existsFderivContDiff D ≤ D.n := (Nat.div_le_self _ _).trans (Matrix.rank_le_width _)
theorem pNeNatDegree_2 {γ : memPts D.n} (g : γ ∈ D.subMembership M) (u : arithmeticAction γ y ∈ D.X) : y ∈ D.X := by
  have mul : ∀ (a b : memPts D.n) y, arithmeticAction (a * b) y = arithmeticAction a (arithmeticAction b y) := fun a b y => by
    rw [arithmeticAction, arithmeticAction, arithmeticAction, Matrix.mulVec_mulVec]; exact congrArg (Matrix.mulVec · y) (Matrix.map_mul (f := Int.castRingHom ℝ))
  have one : ∀ y : MatrixMvPolynomialCondition D.n ℝ, arithmeticAction 1 y = y := fun y => by simp [arithmeticAction]
  have k : ∀ y, arithmeticAction γ y ∈ D.X ↔ y ∈ D.X := by
    clear u
    induction g using Subgroup.closure_induction with
    | mem γ a => exact fun y => ⟨fun u => (a.1.2.ge u).elim fun z e => by
        rw [← one y, ← inv_mul_cancel γ, mul, ← e.2, ← mul, inv_mul_cancel, one]; exact e.1, fun u => a.1.2.le ⟨y, u, rfl⟩⟩
    | one => exact fun y => by rw [one]
    | mul a b _ _ p q => exact fun y => by rw [mul, p, q]
    | inv a _ p => exact fun y => by rw [← p, ← mul, mul_inv_cancel, one]
  exact (k y).1 u
theorem difPosCastEq (m : y ∈ D.X) (r : subringPadicAlgCl D M w) : instMulIdentityCard r y = mvPolynomialGerm ⟨y, m⟩ 1 r := dif_pos m
theorem castInProof_7 (d : endInProof_3 s β h x δ) (y : D.X) : mvPolynomialGerm y 1 ∘ x = s y := funext fun i => (congrFun (d i).1 _).trans (by simp [hat])
theorem algebraMapIdentity_50 (d : endInProof_3 s β h x δ) (y : D.X) (P : MvPolynomial (mvPolynomialSubring_2 D) ℂ) : mvPolynomialGerm y 1 (aeval x P) = eval (s y) P :=
  (comp_aeval_apply _ _ _).trans (congrArg (aeval · P) (castInProof_7 d y))
theorem valuationIdentityIdentity_25 (e : Set.EqOn f g D.X) (o : SubgroupZModCondition.ValuationLamCondition D f y k) : SubgroupZModCondition.ValuationLamCondition D g y k :=
  o.congr' (eventually_mem_nhdsWithin.mono e) Filter.EventuallyEq.rfl
theorem mk (l : MatrixZModCondition D Γ M) (m : ArithmeticActionCastGtCondition D Γ (w * k) f) : ∃ r ∈ submoduleInProof_9 M w Γ k, ∀ y : D.X, mvPolynomialGerm y 1 r = f y :=
  ⟨⟨_, Algebra.subset_adjoin ⟨k, f, ⟨m.1, fun γ a => m.2 γ (l.2.2.1 a)⟩, rfl⟩⟩, Submodule.subset_span ⟨f, m, rfl⟩,
    fun y => (congrArg (· * f y) (one_pow k)).trans (one_mul _)⟩
theorem logHeightLeFinrank_2 {Ξ Y 𝔇} (c : HasDerivAtCondition S D Γ M w Ξ Y s 𝔇 β h) : 0 < w ∧ w ≤ Y ∧ ((𝔇.totalDegree - 1 : ℕ) : ℝ) ≤ Y ∧
    (∀ μ, W.PowLePowRightOneLeTwoCondition Y (𝔇.coeff μ)) ∧ ∀ b ∈ Ξ, eval (s b) 𝔇 ≠ 0 := by
  obtain ⟨r, Δ, z, a, e, -, c⟩ := c.emb
  exact ⟨e.pos.2.2.2.1, (Nat.cast_le.2 ((Nat.le_add_right _ _).trans e.pos.2.2.2.2)).trans a,
    (Nat.cast_le.2 (Nat.sub_le _ _)).trans c.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1⟩

theorem mulIdentityNatAbs (mvPolynomialLeFinrank : ElimInrAckCondition) (autInProof_2 : IsDomainSubmoduleCondition) (singleIdentity_5 : UniformBoundsSubringCondition S) (compContinuousWithinAt_2 : SubMembershipCondition_3) (memSubtype : SubmoduleSubmoduleSubmoduleCondition_2 S) (tan : UltrafilterDerivationCondition S) : SubringPderivGtCondition S := fun n => by
  obtain ⟨⟨_, memSubtype⟩, _, tan⟩ := And.intro (memSubtype n) (tan n)
  refine ⟨2 * n, fun D Γ M w Ξ Y s 𝔇 β h totalDegreeIffEval c fixInProof_5 sub d ⟨m, U, x₀, d', sd, natDegreeEqQ, evalEqFderiv⟩ k j => ?_⟩
  obtain ⟨x, δ, dl, finrankIdentity_2⟩ := singleIdentity_5 D Γ M w Ξ Y s 𝔇 β h c
  obtain ⟨jt, primrecSucc⟩ := memSubtype D Γ M w Ξ Y s 𝔇 β h x δ totalDegreeIffEval c dl finrankIdentity_2
  obtain ⟨_, mvPolynomialLeFinrank⟩ := mvPolynomialLeFinrank (existsFderivContDiff D)
  obtain ⟨-, w1Impl, d1, -, nz⟩ := logHeightLeFinrank_2 c
  obtain ⟨lv, -, y2, mvPolynomialBound_2, -⟩ := c.subMembership
  have isHomogeneousIdentity := fun k r => ((autInProof_2 D M w).2.2.2.2 Γ lv.2.2.2 k r).1
  have t1 : (1 : ℝ) ≤ k + j + 1 := le_add_of_nonneg_left (by positivity)
  have y1Impl : 1 ≤ Y ^ 2 := by nlinarith
  have one : ∀ i, ∃ (ρ : ℕ) (Λ : subringPadicAlgCl D M w →ₗ[ℂ] Fin ρ → ℂ), (ρ : ℝ) ≤ d' i * ((k + j + 1) * Y ^ 2) ^ existsFderivContDiff D ∧ ∀ r ∈ submoduleInProof_9 M w Γ k,
      Λ r = 0 → ∀ y ∈ D.submoduleSubmodule (U i) (x₀ i), instMulIdentityCard (aeval x 𝔇) y ≠ 0 → SubgroupZModCondition.ValuationLamCondition D (instMulIdentityCard r) y j := fun i => by
    by_cases e : ∃ y ∈ D.submoduleSubmodule (U i) (x₀ i), instMulIdentityCard (aeval x 𝔇) y ≠ 0
    swap
    · exact ⟨0, 0, by rw [Nat.cast_zero]; positivity, fun _ _ _ y a b => absurd ⟨y, a, b⟩ e⟩
    obtain ⟨J, j1Impl, j2Impl⟩ := tan D Γ M w Ξ Y s 𝔇 β h x δ totalDegreeIffEval c dl finrankIdentity_2 _ _ (natDegreeEqQ i).1 e
    obtain ⟨𝔭, hp⟩ : ∃ 𝔭 : Ideal (subringPadicAlgCl D M w), ∀ r, r ∈ 𝔭 ↔ ∀ y ∈ D.submoduleSubmodule (U i) (x₀ i), instMulIdentityCard r y = 0 :=
      ⟨⨅ y : D.submoduleSubmodule (U i) (x₀ i), RingHom.ker (mvPolynomialGerm ⟨y.1, y.2.1⟩ 1), fun r => Ideal.mem_iInf.trans
        ⟨fun a y b => (difPosCastEq b.1 r).trans (a ⟨y, b⟩), fun a y => (difPosCastEq y.2.1 r).symm.trans (a y y.2)⟩⟩
    obtain ⟨Λ, hΛ⟩ := mvPolynomialLeFinrank _ _ x δ 𝔇 _ finrankIdentity_2 𝔭 J (fun k => d' i * (w * k + 1) ^ D.minpolyIdentity (U i) (x₀ i)) (fun a b l => by dsimp only; gcongr)
      (fun k g a b c l => (hp _).2 (j2Impl k g a (fun y u => ⟨(hp _).1 b y u, fun l v => (hp _).1 (c l v) y u⟩) l))
      (fun k f a => ((natDegreeEqQ i).2.2 (w * k) (fun l => instMulIdentityCard (f l)) fun l => (isHomogeneousIdentity _ _ (a l)).1).imp fun a b => ⟨b.1, (hp _).2 fun y u => by
        simpa only [difPosCastEq u.1, map_sum, map_smul, smul_eq_mul] using b.2 y u⟩) k j
    refine ⟨_, Λ, ?_, fun r a b y u v => (primrecSucc r ⟨y, u.1⟩ j).1 ((((evalEqPow _).choose_spec _ _ x δ 𝔇 _ finrankIdentity_2).2.2.2 _ _ _ jt _ k j r a).2
      (difPosCastEq u.1 _ ▸ v) fun l e => (difPosCastEq u.1 _).symm.trans ((hp _).1 (hΛ r a b l e) y u))⟩
    generalize 𝔇.totalDegree - 1 = e at d1
    have mvPolynomialInProof : (0 : ℝ) ≤ k := k.cast_nonneg
    have j0Impl : (0 : ℝ) ≤ j := j.cast_nonneg
    have a1 : (j : ℝ) ≤ (k + j + 1) * Y ^ 2 := by nlinarith
    have a2 : (w : ℝ) * (k + j * e) + 1 ≤ (k + j + 1) * Y ^ 2 := by
      nlinarith [mul_le_mul w1Impl (show (k : ℝ) + j * e ≤ (k + j) * Y by nlinarith) (by positivity) (by linarith)]
    push_cast
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le t1 y1Impl) j1Impl)) (by positivity)
    rw [pow_add]; gcongr
  choose ρ Λ l1 l2Impl using one
  refine ⟨∑ i, ρ i, .pi fun t => .proj (finSigmaFinEquiv.symm t).2 ∘ₗ Λ (finSigmaFinEquiv.symm t).1, ?_, fun r a z b hb => ?_⟩
  · rw [Nat.cast_sum]
    refine (Finset.sum_le_sum fun i _ => l1 i).trans ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum, mul_pow, ← mul_assoc, pow_mul]
    have := (finrankDivLeSelfLe D).trans totalDegreeIffEval
    gcongr
  obtain ⟨i, γ, g, y, u, rfl⟩ := evalEqFderiv b hb
  refine ((compContinuousWithinAt_2 D).2.2 Γ lv.2.2.2 _ _ (isHomogeneousIdentity _ _ a).1 γ g y u.1 j).2 (l2Impl i r a (funext fun t => ?_) y u fun e => nz _ (sub hb) ?_)
  · exact (finSigmaFinEquiv.symm.surjective.forall (p := fun u => Λ u.1 r u.2 = 0)).2 (congrFun z) ⟨i, t⟩
  · rw [← algebraMapIdentity_50 dl ⟨_, mvPolynomialBound_2 (sub hb)⟩, ← difPosCastEq, (isHomogeneousIdentity _ _ (spanIffMvPolynomial finrankIdentity_2 finrankIdentity_2.ddImpl.1)).1.2 γ g y u.1, e, mul_zero]

set_option maxHeartbeats 1000000 in
theorem cardFiniteDimensional : SubmoduleSubMembershipCondition_4 S := fun _ isDomainInProof_2 isDomainFin singleIdentity_6 elimEqMonomial memSubtype_2 autInProof_2 singleIdentity_5 compContinuousWithinAt_2 memSubtype proveClosedDistanceConstraints span abs signIdentityMatrix n => by
  choose c₂ isDomainFin using isDomainFin
  obtain ⟨C₂, hC⟩ := ((Set.finite_le_nat n).image c₂).bddAbove
  obtain ⟨⟨_, memSubtype⟩, ⟨c₁, proveClosedDistanceConstraints⟩, ⟨_, span⟩, ⟨c₃, abs⟩, c₄, signIdentityMatrix⟩ := And.intro (memSubtype n) (And.intro (proveClosedDistanceConstraints n) (And.intro (span n)
    (And.intro (abs n) (signIdentityMatrix n))))
  obtain ⟨c, hc⟩ := mNePolynomial ((2 * (2 * .X + 2 * .X ^ c₁ + n ^ 2 * .X) ^ C₂ + 2 + (.X + 1) * .X) + .X * (.X * (2 * .X ^ c₄)) ^ n * .X ^ c₃ +
    .X * ((n + 1) * (.X ^ c₁ * .X ^ n ^ 2)))
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one, Polynomial.aeval_X] at hc
  refine ⟨c, fun D Γ M w Ξ Y s 𝔇 β h totalDegreeIffEval ch fixInProof_5 sub finiteSet_5 d Z R m k₀ hp differentiableOnIdentity lt => ?_⟩
  obtain ⟨x, δ, dl, finrankIdentity_2⟩ := singleIdentity_5 D Γ M w Ξ Y s 𝔇 β h ch
  obtain ⟨jt, primrecSucc⟩ := memSubtype D Γ M w Ξ Y s 𝔇 β h x δ totalDegreeIffEval ch dl finrankIdentity_2
  obtain ⟨Δ, hMultiEqMatrix, cl⟩ := proveClosedDistanceConstraints D Γ M w Ξ Y s 𝔇 β h x δ totalDegreeIffEval ch dl finrankIdentity_2
  obtain ⟨q, q0, span⟩ := span D Γ M w Ξ Y s 𝔇 β h x δ totalDegreeIffEval ch dl finrankIdentity_2
  replace abs := abs D Γ M w Ξ Y s 𝔇 β h totalDegreeIffEval ch fixInProof_5 sub d differentiableOnIdentity
  obtain ⟨finsuppStrictBound, w1Impl, d1, hz, nz⟩ := logHeightLeFinrank_2 ch
  obtain ⟨lv, valueEqZero_22, y2, mvPolynomialBound_2, al⟩ := ch.subMembership
  obtain ⟨x', δ', hSymbol_58, hSingleIdentityEmb⟩ := singleIdentity_5 D _ M w Ξ Y s 𝔇 β h ⟨ch.emb, ch.analyticAtLeTrans, ⟨lv.1, lv.2.1, lv.2.2.1.trans lv.2.2.2, le_rfl⟩, valueEqZero_22, y2, mvPolynomialBound_2, al⟩
  obtain rfl : x = x' := funext fun i => Subtype.ext ((dl i).1.trans (hSymbol_58 i).1.symm)
  generalize 𝔇.totalDegree - 1 = e at d1 finrankIdentity_2
  have isHomogeneousIdentity := fun k r => ((autInProof_2 D M w).2.2.2.2 Γ lv.2.2.2 k r).1
  have en := (finrankDivLeSelfLe D).trans totalDegreeIffEval
  have y0Impl : 0 ≤ Y := by linarith
  have y1Impl : 1 ≤ Y := by linarith
  have M1Impl : (1 : ℝ) ≤ M := Nat.one_le_cast.2 lv.1
  have hCover : ∀ b : D.X, b.1 ∈ Ξ → mvPolynomialGerm b 1 (aeval x 𝔇) ≠ 0 := fun b a => algebraMapIdentity_50 dl b 𝔇 ▸ nz _ a
  obtain ⟨Y₁, hY⟩ : ∃ Y₁, Y₁ = 2 * Y + 2 * Y ^ c₁ + n ^ 2 * Y := ⟨_, rfl⟩
  have hMap_4 : Y ≤ Y₁ := by rw [hY, two_mul, add_assoc, add_assoc]; exact le_add_of_nonneg_right (by positivity)
  obtain ⟨m', φ, κ, N, C, K, op⟩ := isDomainFin (existsFderivContDiff D) _ _ x δ 𝔇 e finrankIdentity_2 Δ _ Y₁ cl (fun μ => ⟨(hz μ).1, fun τ => ((hz μ).2 τ).trans
    (Real.exp_le_exp.2 hMap_4)⟩) (by
      have : Real.log (Δ * M ^ D.n ^ 2 : ℕ) ≤ Δ + n ^ 2 * Y := by
        obtain rfl | z := eq_or_ne Δ 0
        · simp; positivity
        rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (Nat.cast_ne_zero.2 z) (by positivity), Real.log_pow, Nat.cast_pow]
        exact add_le_add (Real.log_le_self Δ.cast_nonneg) (mul_le_mul (by gcongr) valueEqZero_22 (Real.log_nonneg M1Impl) (by positivity))
      linarith)
  have colIdentityMemValuationSubring : Y₁ ^ c₂ (existsFderivContDiff D) ≤ Y₁ ^ C₂ := pow_le_pow_right₀ (y1Impl.trans hMap_4) (hC ⟨_, en, rfl⟩)
  have P0 : 0 ≤ Y₁ ^ c₂ (existsFderivContDiff D) := pow_nonneg (y0Impl.trans hMap_4) _
  generalize Y₁ ^ c₂ (existsFderivContDiff D) = P at op P0 colIdentityMemValuationSubring
  have b1Impl : 2 * P + 2 + (Y + 1) * Y ≤ Y ^ c := by
    refine le_trans ?_ (hc Y y2)
    rw [← hY, add_assoc (_ + _ + _)]
    exact le_add_of_le_of_nonneg (by linarith) (by positivity)
  obtain ⟨𝒯, degreeEqSum_2⟩ : ∃ 𝒯 : Finset (Finset (MatrixMvPolynomialCondition D.n ℝ)), ∀ T, T ∈ 𝒯 ↔ T ⊆ finiteSet_5 ∧ ∃ hyInProof_2 : Finset _, R ≤ hyInProof_2.card ∧ AtTopHQCondition D Γ Z hyInProof_2 ∧
      ∀ b ∈ hyInProof_2, ∃ γ ∈ Γ, ∃ a ∈ T, a ∈ D.X ∧ b = arithmeticAction γ a :=
    ⟨finiteSet_5.powerset.filter _, fun T => Finset.mem_filter.trans (and_congr_left' Finset.mem_powerset)⟩
  obtain ⟨C', singleIdentity_6⟩ := (singleIdentity_6 (existsFderivContDiff D)).choose_spec _ _ x δ 𝔇 e finrankIdentity_2 m' φ κ N P C K _ _ _ (fixInProof_5.subtype (· ∈ D.X)) Y 𝒯.card op jt P0 y0Impl
    fun b a => ⟨hCover b (sub (Finset.mem_subtype.1 a)), castInProof_7 dl b ▸ hp _ (Finset.mem_subtype.1 a)⟩
  obtain ⟨C'', elimEqMonomial⟩ := (elimEqMonomial (existsFderivContDiff D)).choose_spec _ _ x δ 𝔇 e finrankIdentity_2 Ξ.card
  obtain ⟨t, ht⟩ := exists_nat_ge (C'' + C')
  obtain ⟨j₀, hj⟩ : ∃ j₀, j₀ = q * (t + k₀ + 1) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = 2 * (Z + 2) ^ c₄ * j₀ := ⟨_, rfl⟩
  have j1Impl : t + k₀ + 1 ≤ j₀ := hj ▸ Nat.le_mul_of_pos_left _ q0
  have j2Impl : j₀ ≤ k := hk ▸ Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨ρ, Λ, realInProof_37, hΛ⟩ := abs k (m * k)
  have logLeFinrank : (m + 1 + 1) * ρ < R * j₀ ^ existsFderivContDiff D := by
    have primrecGtUnpair : 2 ≤ Y + Z + m := by linarith [(Z.cast_nonneg : (0 : ℝ) ≤ Z), (m.cast_nonneg : (0 : ℝ) ≤ m)]
    have wittVector : Y ≤ Y + Z + m ∧ (m + 1 + 1 : ℝ) ≤ Y + Z + m ∧ (Z + 2 : ℝ) ≤ Y + Z + m := by
      refine ⟨?_, ?_, ?_⟩ <;> linarith [(Z.cast_nonneg : (0 : ℝ) ≤ Z), (m.cast_nonneg : (0 : ℝ) ≤ m)]
    have u4 := hc _ primrecGtUnpair
    generalize Y + Z + m = U at primrecGtUnpair wittVector u4 lt
    have u0 : 0 < U := by linarith
    have k1Impl : (k + (m * k : ℕ) + 1 : ℝ) ≤ U * (2 * U ^ c₄) * j₀ :=
      calc _ ≤ (m + 1 + 1) * (k : ℝ) := by push_cast; linarith [(Nat.one_le_cast.2 (by omega) : (1 : ℝ) ≤ k)]
        _ = (m + 1 + 1) * (2 * (Z + 2) ^ c₄) * (j₀ : ℝ) := by rw [hk]; push_cast; ring
        _ ≤ _ := by gcongr; exacts [wittVector.2.1, wittVector.2.2]
    have k2Impl : (U * (2 * U ^ c₄)) ^ existsFderivContDiff D ≤ (U * (2 * U ^ c₄)) ^ n := pow_le_pow_right₀ (by
      nlinarith [one_le_pow₀ (show 1 ≤ U by linarith) (n := c₄)]) en
    have j0Impl : (0 : ℝ) < j₀ := Nat.cast_pos.2 (by omega)
    refine Nat.cast_lt (α := ℝ).1 ?_
    push_cast
    calc _ ≤ U * (d * (U * (2 * U ^ c₄) * j₀) ^ existsFderivContDiff D * U ^ c₃) := mul_le_mul wittVector.2.1 (realInProof_37.trans (by gcongr; exact wittVector.1))
          ρ.cast_nonneg u0.le
      _ = d * (U * (U * (2 * U ^ c₄)) ^ existsFderivContDiff D * U ^ c₃) * j₀ ^ existsFderivContDiff D := by ring
      _ ≤ d * U ^ c * j₀ ^ existsFderivContDiff D := by
        gcongr
        exact le_trans (le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) (by gcongr)) (by positivity)) u4
      _ < _ := by gcongr
  obtain ⟨E, hE⟩ : ∃ E : Finset (MatrixMvPolynomialCondition D.n ℝ) → Submodule ℂ (subringPadicAlgCl D M w), ∀ T r, r ∈ E T ↔ ∀ b : D.X, b.1 ∈ T → r ∈ submoduleMvPowerSeries b (w * k) :=
    ⟨fun T => ⨅ (b : D.X) (_ : b.1 ∈ T), (submoduleMvPowerSeries b (w * k)).restrictScalars ℂ, fun T r => by simp [Submodule.mem_iInf]⟩
  obtain ⟨F, f1, f2, f3Impl⟩ := singleIdentity_6 k (m * k) (m + 1) ρ Λ (fun i => E (𝒯.equivFin.symm i)) m.succ_pos
    (span k (hk ▸ (hj ▸ dvd_mul_right q _).mul_left _)) (fun r a z b u => (primrecSucc r b _).2 (hΛ r a z _ (Finset.mem_subtype.1 u))) fun i => by
      obtain ⟨-, hyInProof_2, a1, a2, a3⟩ := (degreeEqSum_2 _).1 (𝒯.equivFin.symm i).2
      obtain ⟨f, p1, p2⟩ := signIdentityMatrix D Γ M Z hyInProof_2 totalDegreeIffEval lv a2 j₀ (w * k) (le_trans (by
        rw [hk, mul_comm 2, mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)) (Nat.le_mul_of_pos_left k finsuppStrictBound))
      choose r r1 r2 using fun i => mk lv (p1 i)
      have li : LinearIndependent ℂ ((E (𝒯.equivFin.symm i)).mkQ ∘ r) := Fintype.linearIndependent_iff.2 fun a z =>
        congrFun (p2 a fun b hb => by
          obtain ⟨γ, g, b, u, v, rfl⟩ := a3 b hb
          have m := sum_mem fun i (_ : i ∈ Finset.univ) => (submoduleInProof_9 M w Γ k).smul_mem (a i) (r1 i)
          refine valuationIdentityIdentity_25 (fun y u => ?_) (((compContinuousWithinAt_2 D).2.2 Γ lv.2.2.2 _ _ (isHomogeneousIdentity _ _ m).1 γ g b v _).2 ((primrecSucc _ ⟨b, v⟩ _).1
            ((hE _ _).1 ((Submodule.Quotient.mk_eq_zero _).1 (.trans ?_ z)) _ u)))
          · simp only [difPosCastEq u, map_sum, map_smul, smul_eq_mul, r2]
          · exact (map_sum (Submodule.mkQ _) _ _).trans (Finset.sum_congr rfl fun _ _ => map_smul _ _ _))
      have le := Nat.succ_le_of_lt (logLeFinrank.trans_le (Nat.mul_le_mul_right _ a1))
      refine ⟨r ∘ Fin.castLE le, fun i => r1 _, fun a z => funext (Fintype.linearIndependent_iff.1
        (li.comp _ (Fin.castLE_injective le)) a (.trans ?_ ((Submodule.Quotient.mk_eq_zero _).2 z)))⟩
      exact ((map_sum (Submodule.mkQ _) _ _).trans (Finset.sum_congr rfl fun _ _ => map_smul _ _ _)).symm
  refine ⟨k, by omega, instMulIdentityCard F, (isHomogeneousIdentity _ _ f1.1).1, fun b a => (primrecSucc F ⟨b, mvPolynomialBound_2 (sub a)⟩ _).1 (f2 _ (Finset.mem_subtype.2 a)),
    fun hyInProof_2 a1 a2 a3 => ?_, fun j T a1 a2 => ?_, fun ⟨y, u, v⟩ => ?_⟩
  · by_contra! o
    have bkImpl : ∀ γ ∈ Γ, ∀ a, arithmeticAction γ a ∈ D.X → a ∈ D.X := fun γ g a u => pNeNatDegree_2 (lv.2.2.2 g) u
    refine (𝒯.equivFin.symm.surjective.forall (p := fun T => F ∉ E T)).2 f3Impl ⟨finiteSet_5.filter fun a => ∃ γ ∈ Γ, arithmeticAction γ a ∈ hyInProof_2, (degreeEqSum_2 _).2 ⟨Finset.filter_subset _ _,
      hyInProof_2, a2, a3, fun b hb => ?_⟩⟩ ((hE _ _).2 fun b hb => ?_)
    · obtain ⟨γ, g, a, u, rfl⟩ := a1 hb
      exact ⟨γ, g, a, Finset.mem_filter.2 ⟨u, γ, g, hb⟩, bkImpl γ g a (a3 _ hb).1, rfl⟩
    · obtain ⟨γ, g, u⟩ := (Finset.mem_filter.1 hb).2
      exact (primrecSucc F b _).2 (((compContinuousWithinAt_2 D).2.2 Γ lv.2.2.2 _ _ (isHomogeneousIdentity _ _ f1.1).1 γ g b b.2 _).1 (o _ u))
  · obtain ⟨G, g1, g2, continuousLinearMapInProof, subgroupInProof_2, decayLog⟩ := elimEqMonomial _ _ _ (T.subtype (· ∈ D.X)) N P _ k F j jt ((Finset.card_subtype _ _).trans_le
      ((Finset.card_filter_le _ _).trans (Finset.card_le_card a1))) op.pos.1 P0 f1 fun b a =>
        ⟨hCover b (a1 (Finset.mem_subtype.1 a)), mt (primrecSucc F b j).1 (a2 _ (Finset.mem_subtype.1 a))⟩
    have mvPolynomialInProof : (0 : ℝ) ≤ k := k.cast_nonneg
    have j0Impl : (0 : ℝ) ≤ j := j.cast_nonneg
    refine ⟨_, instMulIdentityCard G, by push_cast; nlinarith, (isHomogeneousIdentity _ _ g1).1, ((isDomainInProof_2 (existsFderivContDiff D)).choose_spec _ _ x δ 𝔇 e finrankIdentity_2).1 _ _ G g2 (fun τ χ a =>
      (continuousLinearMapInProof τ χ a).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity))) _ _ _ _ fun y u =>
      ⟨mvPolynomialGerm ⟨y, u⟩ 1, (difPosCastEq u G).symm, castInProof_7 dl _⟩, fun b a => difPosCastEq (mvPolynomialBound_2 (a1 a)) G ▸ subgroupInProof_2 _ (Finset.mem_subtype.2 a),
      fun y u i o => (primrecSucc G ⟨y, u⟩ i).1 (decayLog _ i ((primrecSucc F ⟨y, u⟩ _).2 o))⟩
    rw [show ((k : ℝ) + (m * k : ℕ)) * (P + (e + 1) * Y) / (m + 1 : ℕ) = k * (P + (e + 1) * Y) by push_cast; field_simp; ring]
    have idealInProof_2 : (t : ℝ) ≤ k := Nat.cast_le.2 (by omega)
    nlinarith [mul_le_mul_of_nonneg_left b1Impl (add_nonneg mvPolynomialInProof j0Impl), mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right d1 y0Impl) mvPolynomialInProof,
      mul_nonneg j0Impl P0, mul_nonneg j0Impl (mul_nonneg y0Impl y0Impl), mul_nonneg j0Impl y0Impl]
  obtain ⟨j, a1, Ψ, a2, a3, a4Impl⟩ := (memSubtype_2 (existsFderivContDiff D)).choose_spec _ _ x δ 𝔇 e finrankIdentity_2 _ _ _
    ((Ξ.filter (SubgroupZModCondition.ValuationLamCondition D (instMulIdentityCard F) · k)).subtype (· ∈ D.X)) _ k F f1.1 jt cl.1 (by omega) (fun z => v (by rw [difPosCastEq u, z, map_zero]))
    fun b a => (Finset.mem_filter.1 (Finset.mem_subtype.1 a)).imp (hCover b) (primrecSucc F b k).2
  obtain ⟨g1, g2⟩ := ((autInProof_2 D M w).2.2.2.2 _ le_rfl j _).1 (spanIffMvPolynomial hSingleIdentityEmb a3)
  refine ⟨w * j, _, ?_, g1, by_contra fun z => a2 (pEqZero finrankIdentity_2 (Subtype.ext (g2.trans (funext fun p => ?_)) |>.trans (map_zero _).symm)),
    fun b a o => (difPosCastEq (mvPolynomialBound_2 a) _).trans (a4Impl _ (Finset.mem_subtype.2 (Finset.mem_filter.2 ⟨a, o⟩)))⟩
  · have v1 : Y ≤ Y * M := le_mul_of_one_le_right y0Impl M1Impl
    have v2 : M ≤ Y * M := le_mul_of_one_le_left (by linarith) y1Impl
    refine le_trans (le_add_of_nonneg_of_le (by positivity) ?_) (hc _ (y2.trans v1))
    push_cast
    refine mul_le_mul (w1Impl.trans v1) ((Nat.cast_le.2 a1).trans ?_) j.cast_nonneg (by positivity)
    push_cast
    exact mul_le_mul (by gcongr) (mul_le_mul (hMultiEqMatrix.trans (by gcongr)) ((pow_le_pow_left₀ (by positivity) v2 _).trans
      (pow_le_pow_right₀ (y1Impl.trans v1) (by gcongr))) (by positivity) (by positivity)) (by positivity) (by positivity)
  · exact mul_eq_zero_of_right _ (not_not.1 fun a => z ⟨_, p.1.2, a⟩)

end PureShimura.AuxiliaryModularForms.A

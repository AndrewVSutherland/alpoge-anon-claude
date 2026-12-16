import P.InvariantKernelsAndNorms.FixedLocusForms.EvalAlgHomNoZeroDivisors
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.ModCastBetaReduceTheory
open Matrix PureShimura.L PureShimura.InvariantKernel PureShimura.AutomorphicForms.P PureShimura.FixedLocusForms.Bc SiegelModularVarieties.IntegralClosureBounds MvPolynomial
open W (TrdegOverCondition_2 matrixInProof_6 aevalIff_2 IsStarProjectionCondition PrimeMatrixCondition DenMatrixCondition matrixInProof_7 SecNilIsNilpotentSecData submoduleAddSubmonoid subgroupRingAut idealEqLog subgroupInProof_4 existsFderivContDiff Int AlgebraicIndependentIntermediate CardCondition PowLePowRightOneLeTwoCondition)
open AutomorphicForms (adjoinEqA cardEqT BasisAevalIdentityCondition)
variable {D : Dt} {Γ : Subgroup (memPts D.n)} {k : ℕ}

theorem rtImpl {κ : Type} {R : Polynomial (MvPolynomial κ ℂ)} (m : R.Monic) {w : ℕ} (finsuppStrictBound : 0 < w) {x : κ → ℂ} {P : MvPolynomial κ ℂ} {t : ℂ}
    (h : (R.scaleRoots (P ^ w)).eval₂ (eval x) (t ^ w) = 0) :
    ‖t‖ ≤ (R.natDegree + 1) * (1 + ∑ i ∈ Finset.range R.natDegree, ‖eval x (R.coeff i)‖) * ‖eval x P‖ := by
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.natDegree_scaleRoots, Finset.sum_range_succ_comm,
    Polynomial.coeff_scaleRoots_natDegree, m.leadingCoeff, map_one, one_mul] at h
  have s0 : 0 ≤ ∑ i ∈ Finset.range R.natDegree, ‖eval x (R.coeff i)‖ := by positivity
  have := W.NsmulLeNsmulLeftAddNsmulTheory.pNeNatDegree _ id _ _ ((1 + ∑ i ∈ Finset.range R.natDegree, ‖eval x (R.coeff i)‖) * ‖eval x P‖ ^ w) _ (by positivity)
    (fun i => Finset.mem_range.1) (fun i hi => by
      rw [Polynomial.coeff_scaleRoots, map_mul, map_pow, map_pow, norm_mul, norm_pow, norm_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right (((Finset.single_le_sum (f := fun i => ‖eval x (R.coeff i)‖) (fun _ _ => norm_nonneg _) hi).trans
        (le_add_of_nonneg_left zero_le_one)).trans (le_self_pow₀ (by linarith) (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hi))))
        (by positivity)) h
  rw [norm_pow, Finset.card_range, ← mul_assoc] at this
  refine le_of_pow_le_pow_left₀ finsuppStrictBound.ne' (by positivity) (this.trans ?_)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_mul_of_one_le_of_one_le (by simp) (by linarith)) finsuppStrictBound.ne') (by positivity)
theorem grImpl {ι : Type} (s : Finset ι) {a : ι → MatrixMvPolynomialCondition D.n ℝ → ℂ} (h : ∀ i, a i ∈ D.castGtDet) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ D.X, 1 + ∑ i ∈ s, ‖a i y‖ ≤ C * (1 + ‖y‖) ^ j := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨1, 0, by simp⟩
  | cons i s n ih =>
    obtain ⟨⟨C, j, p⟩, -, C', j', q⟩ := ih, h i
    have k : ∀ (C : ℝ) (y : MatrixMvPolynomialCondition D.n ℝ) {i}, i ≤ j + j' → C * (1 + ‖y‖) ^ i ≤ |C| * (1 + ‖y‖) ^ (j + j') := fun C y i l =>
      mul_le_mul (le_abs_self C) (pow_le_pow_right₀ (logBound_2 y) l) (by positivity) (abs_nonneg C)
    exact ⟨|C| + |C'|, j + j', fun y m => by
      rw [Finset.sum_cons, add_mul]
      linarith [p y m, q y m, k C y (Nat.le_add_right j j'), k C' y (Nat.le_add_left j' j)]⟩
theorem isHomogeneousEqEval (prodLeSum : DifferentiableContinuousCondition) (cn : BasisAevalIdentityCondition) (c : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) (ir : D.MvPolynomialEvalCondition_6 D.X) (L : Γ ≤ D.subMembership 3) {κ : Type} {s : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ}
    (hs : ∀ i, (s · i) ∈ D.castGtDet) {R : Polynomial (MvPolynomial κ ℂ)} (m : R.Monic) {w a : ℕ} (finsuppStrictBound : 0 < w) {P : MvPolynomial κ ℂ}
    {φ p : MatrixMvPolynomialCondition D.n ℝ → ℂ} (f : mvPowerSeries_2 D Γ 1 (k + a) φ) (q : mvPowerSeries_2 D Γ 1 a p) (e : ∀ y ∈ D.X, p y = eval (s y) P) (p0 : ¬ ∀ y ∈ D.X, p y = 0)
    (h : ∀ y ∈ D.X, (R.scaleRoots (P ^ w)).eval₂ (eval (s y)) (φ y ^ w) = 0) : ∃ u, mvPowerSeries_2 D Γ 1 k u ∧ ∀ y ∈ D.X, φ y = u y * p y := by
  have cm := fun i => evalMemCard (subalgebraInProof_6 D) hs (R.coeff i)
  obtain ⟨C, j, b⟩ := grImpl (Finset.range R.natDegree) cm
  rw [arithmeticActionIff] at f q
  obtain ⟨ψ, a1, a2⟩ := prodLeSum _ c.Ω _ _ c.op.1 c.op.2.1.isPreconnected ((pullIff c).1 f.1.1) ((pullIff c).1 q.1.1)
    (by_contra fun z => p0 fun y m => by_contra fun n => z ⟨_, (c.bij.2 y m).1, by rwa [(c.bij.2 y m).2.1]⟩) fun v hvImpl => by
      have := (c.analyticAtGtPolynomial.1 v hvImpl).continuousAt
      have t : ContinuousAt (fun v => C * (1 + ‖c.pt v‖) ^ j) v := by fun_prop
      refine ⟨(R.natDegree + 1) * (C * (1 + ‖c.pt v‖) ^ j + 1), ?_⟩
      filter_upwards [t.eventually (gt_mem_nhds (lt_add_one _)), c.op.1.mem_nhds hvImpl] with x x1 x2Impl
      have powBoundInProof_2 := (c.bij.1 x x2Impl).1
      rw [e _ powBoundInProof_2]
      exact (rtImpl m finsuppStrictBound (h _ powBoundInProof_2)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((b _ powBoundInProof_2).trans x1.le)
        (by positivity)) (norm_nonneg _))
  obtain ⟨u, u1, primrecGtUnpair⟩ : ∃ u, D.OpensDifferentiableAtToMulData u ∧ ∀ y ∈ D.X, φ y = u y * p y := ⟨fun y => ψ (c.cd y), (pullIff c).2 (a1.congr fun v hvImpl =>
    congrArg ψ (c.bij.1 v hvImpl).2), fun y m => by simpa only [(c.bij.2 y m).2.1] using a2 _ (c.bij.2 y m).1⟩
  have hp : ∀ n, D.OpensDifferentiableAtToMulData (u ^ n) := fun n => n.rec (one_mem (subalgebraInProof_6 D)).1 fun n i => unfoldMulApply i u1
  have wittVector : u ∈ D.castGtDet := ⟨u1, (R.natDegree + 1) * C, j, fun y x => by
    have := (ir p _ q.1.1 (elimGt_7 (fun i => unfoldMulApply (cm i).1 (hp (w * i))) (Finset.range (R.natDegree + 1))) fun y x => by
      have := h y x
      rw [primrecGtUnpair y x, mul_pow, mul_comm, e y x, ← map_pow, Polynomial.scaleRoots_eval₂_mul, map_pow, ← e y x,
        Polynomial.eval₂_eq_sum_range] at this
      simp only [Pi.mul_apply, Pi.pow_apply, pow_mul]
      exact mul_eq_zero.2 ((mul_eq_zero.1 this).imp_left fun z => eq_zero_of_pow_eq_zero (eq_zero_of_pow_eq_zero z))).resolve_left p0 y x
    have := rtImpl (P := 1) (t := u y) (x := s y) m finsuppStrictBound (by
      rw [one_pow, Polynomial.scaleRoots_one, Polynomial.eval₂_eq_sum_range]
      simpa only [Pi.mul_apply, Pi.pow_apply, pow_mul] using this)
    rw [map_one, norm_one, mul_one] at this
    exact this.trans (mul_assoc _ C _ ▸ mul_le_mul_of_nonneg_left (b y x) (by positivity))⟩
  refine ⟨u, arithmeticActionIff.2 ⟨wittVector, fun γ g y x => sub_eq_zero.1 ((ir p _ q.1.1 ((subalgebraInProof_6 D).sub_mem (arithmeticActionMembership_2 c (subgroupEquiv_2 (L g)) wittVector)
    ((subalgebraInProof_6 D).mul_mem ((subalgebraInProof_6 D).pow_mem (castGtMembership cn (adjoinEqA D γ)) k) wittVector)).1 fun y x => ?_).resolve_left p0 y x)⟩, primrecGtUnpair⟩
  have := f.2 γ g y x
  rw [primrecGtUnpair y x, primrecGtUnpair _ (arithmeticActionMembership (subgroupEquiv_2 (L g)) x), q.2 γ g y x] at this
  refine mul_left_cancel₀ (pow_ne_zero a (valuationSubringValuation cn (subgroupEquiv_2 (L g)) x).1) ?_
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  linear_combination this
section
variable (D Γ) (y₀ : MatrixMvPolynomialCondition D.n ℝ) (t : Fin 2 → FlipCondition D.n ℚ) (η : ℝ) (B T : ℕ)
abbrev matrixInProof_25 := {p : Fin 2 × FlipCondition D.n ℚ × MatrixMvPolynomialCondition D.n ℝ // KInProof D B (t p.1) p.2.1 ∧ p.2.2 ∈ subgroupRingAut D (matrixInProof_6 p.2.1)}
def pderivGt (f : AddSubgroupDiffDifferentiableData D) : matrixInProof_25 D t B → ℂ := fun p => f p.1.1 p.1.2.1 p.1.2.2
def toPArithmeticAction : subringInProof_32 D →ₐ[ℂ] matrixInProof_25 D t B → ℂ := Pi.algHom ℂ _ fun p => evalIdentity_24 ⟨_, p.2.2.1⟩
def submoduleInProof_26 (k : ℕ) : Submodule ℂ (matrixInProof_25 D t B → ℂ) where
  carrier := pderivGt D t B '' {f | NormedAddCommGroupNormedSpaceAddData D y₀ t η Γ B T k f}
  add_mem' := by
    rintro _ _ ⟨f, a, rfl⟩ ⟨g, b, rfl⟩
    exact ⟨f + g, ⟨fun i l m y x => ⟨unfoldNormBound_3 (a.1 i l m y x).1 (b.1 i l m y x).1, fun γ h => (congrArg₂ (· + ·)
      ((a.1 i l m y x).2 γ h) ((b.1 i l m y x).2 γ h)).trans (mul_add _ _ _).symm⟩, fun l x p q =>
        congrArg₂ (· + ·) (a.2 l x p q) (b.2 l x p q)⟩, rfl⟩
  zero_mem' := ⟨0, ⟨fun _ _ _ _ _ => ⟨unfoldMap, fun _ _ => (mul_zero _).symm⟩, fun _ _ _ _ => rfl⟩, rfl⟩
  smul_mem' := by
    rintro c _ ⟨f, a, rfl⟩
    exact ⟨c • f, ⟨fun i l m y x => ⟨unfoldNormBound_2 (a.1 i l m y x).1 c, fun γ h => (congrArg (c * ·)
      ((a.1 i l m y x).2 γ h)).trans (mul_left_comm _ _ _)⟩, fun l x p q => congrArg (c * ·) (a.2 l x p q)⟩, rfl⟩
variable {D Γ y₀ t η B T}
theorem mulMemSubmodule_13 {a b : ℕ} {x y : matrixInProof_25 D t B → ℂ} (p : x ∈ submoduleInProof_26 D Γ y₀ t η B T a) (q : y ∈ submoduleInProof_26 D Γ y₀ t η B T b) :
    x * y ∈ submoduleInProof_26 D Γ y₀ t η B T (a + b) := by
  obtain ⟨⟨f, a, rfl⟩, g, b, rfl⟩ := p, q
  exact ⟨f * g, ⟨fun i l m y x => ⟨unfoldNormBound (a.1 i l m y x).1 (b.1 i l m y x).1, fun γ h => (congrArg₂ (· * ·)
    ((a.1 i l m y x).2 γ h) ((b.1 i l m y x).2 γ h)).trans (by rw [pow_add]; exact mul_mul_mul_comm _ _ _ _)⟩, fun l x p q =>
      congrArg₂ (· * ·) (a.2 l x p q) (b.2 l x p q)⟩, rfl⟩
theorem submoduleMembership_99 (L : Γ ≤ D.subMembership 3) {x : subringInProof_32 D} (p : x ∈ EEImpl D Γ k) : toPArithmeticAction D t B x ∈ submoduleInProof_26 D Γ y₀ t η B T k := by
  obtain ⟨f, a, rfl⟩ := gIdentity_5 L p
  exact ⟨fun _ _ => f, ⟨fun _ l _ _ x => ⟨unfoldMatrixIff a.1 l, fun γ h => arithmeticActionEqCastGt a h x.1⟩, fun _ _ _ _ => rfl⟩, rfl⟩
theorem mulAssocMulOne {f : AddSubgroupDiffDifferentiableData D} (h : NormedAddCommGroupNormedSpaceAddData D y₀ t η Γ B T k f) {i l} (m : KInProof D B (t i) l) (n : (subgroupRingAut D (matrixInProof_6 l)).Nonempty) : mvPowerSeries_2 D Γ l k (f i l) :=
  ⟨(h.1 i l m _ n.choose_spec).1, fun γ g e y x => by
    have := (h.1 i l m y x).2 γ g
    rwa [e, mul_assoc, (invEqRightInvSubMembershipEq γ).1, mul_one] at this⟩
end

theorem linearIndependentIdentity (cn : BasisAevalIdentityCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (addBound_3 : F.LieSubmoduleCondition) (rangeLeStar : NumberFieldSubmoduleCondition) (mvPolynomialCondInr : SubmoduleSubmoduleSubringCondition) (fs : SubringMatrixCondition_4) (detMatrix : LieCardCondition) (subringEqOne : EvalExpCondition) (low : SubMembershipMatrixCondition) (finrankInProof_6 : SpanForAllDataCondition)
    (prodLeSum : DifferentiableContinuousCondition) : LocMeasureCondition_3 := fun η hValuePos_3 D₀ y₀ t₀ C n => by
  obtain ⟨c₀, _, -, h0⟩ := rangeLeStar D₀ y₀ t₀ C n
  obtain ⟨⟨c₁, h1⟩, c₂, h2⟩ := mvPolynomialCondInr n, detMatrix D₀ C.existsMvPolynomialIdeal.1 n
  obtain ⟨⟨c₃, _, -, h3⟩, ⟨c₄, _, -, h4⟩, diagonalInProof_6, _, -, h5⟩ := subringEqOne D₀ y₀ t₀ C n, low D₀ y₀ t₀ C n, finrankInProof_6 η hValuePos_3 D₀ y₀ t₀ C n
  obtain ⟨a₁, p1⟩ : PbImpl fun W => n.factorial * (W ^ c₂ * W) * (5 * (W + 3) ^ c₁ * W ^ (c₄ + diagonalInProof_6)) ^ n + 1 := by pb
  obtain ⟨a₂, p2⟩ : PbImpl fun W => (W + 3) ^ c₁ * (n.factorial * (W ^ c₂ * W) * (2 * (W + 3) ^ c₁) ^ n * W ^ a₁) := by pb
  obtain ⟨a₃, p3Impl⟩ : PbImpl fun W => rNeEval ((W + 3) ^ c₁) (W ^ (c₄ + diagonalInProof_6)) (W ^ a₁) (W * W ^ a₂) +
    (W ^ a₂ + 1) * rNeEval ((W + 3) ^ c₁) (W ^ (c₄ + diagonalInProof_6)) (W ^ a₁) W := by unfold rNeEval; pb
  obtain ⟨a₄, primrecGtPair⟩ : PbImpl fun W => (W + 2 * W ^ a₃) ^ (c₃ + diagonalInProof_6 + 1) := by pb
  beta_reduce at p1 p2 p3Impl primrecGtPair
  refine ⟨a₄ + diagonalInProof_6, (), trivial, fun D ι X t s hn b E Γ Y B L k f hB hf => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = X + Y + k + 2 := ⟨_, rfl⟩
  rw [← hS] at hB ⊢
  have S2Impl : 2 ≤ S := by omega
  have q1Impl := (primrecGtPair S S2Impl).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a₄ diagonalInProof_6))
  have q2Impl : ∀ x c, x ≤ S + 2 * S ^ a₃ → c ≤ c₃ + diagonalInProof_6 + 1 → x ^ c ≤ B := fun x c u v =>
    (Nat.pow_le_pow_left u c).trans ((Nat.pow_le_pow_right (by omega) v).trans (q1Impl.trans hB))
  obtain ⟨c, -⟩ := addBound_2 D
  have ir := vanishingIdealEqIdeal addBound_3 D
  haveI := mvPolynomialEqAdjoin ir
  obtain ⟨w, r, finsuppStrictBound, w1Impl, z, z1Impl, z2Impl⟩ := h1 D X hn s b.2.2.2.2.1 3 three_pos dvd_rfl
  replace w1Impl : w ≤ (S + 3) ^ c₁ := w1Impl.trans (Nat.pow_le_pow_left (by omega) _)
  have G : ∃ (σ : MatrixMvPolynomialCondition D.n ℝ → Fin (existsFderivContDiff D + 1) → ℂ) (h : ∀ i, mvPowerSeries_2 D Γ 1 w (σ · i)), TwoFamGenSymData (EEImpl D Γ) (fun i => mk (h i)) w (S ^ c₂ * S) := by
    obtain ⟨A, a1, a2⟩ := fs D 3 w r z three_pos dvd_rfl finsuppStrictBound z1Impl z2Impl
    refine ⟨fun x => A *ᵥ z x, fun i => arithmeticActionIff.2 ⟨sumIdentity_5 Finset.univ fun j => (subalgebraInProof_6 D).smul_mem (z1Impl j).1 (A i j), fun γ q y m => ?_⟩,
      valuationLtOne L.1 finsuppStrictBound _ a1 (fun k f => a2 Γ Y k f L) fun k j f u v => (h2 D ι X Γ Y k j f s hn b L u v).trans (by gcongr <;> omega)⟩
    beta_reduce
    rw [show z (arithmeticAction γ y) = D.castGt (adjoinEqA D γ) y ^ w • z y from funext fun j => (z1Impl j).2 γ (L.1 q) y m, mulVec_smul]; rfl
  obtain ⟨e, he⟩ := addIdentity_236 s
  have en := he ▸ finrankDivLeSelfLe.trans hn
  rw [he] at G
  obtain ⟨σ, hσ, G⟩ := G
  have mvPolynomialInProof : ∀ x c, x ≤ S → c ≤ c₄ + diagonalInProof_6 → x ^ c ≤ w * S ^ (c₄ + diagonalInProof_6) := fun x c u v =>
    (Nat.pow_le_pow_left u c).trans ((Nat.pow_le_pow_right (by omega) v).trans (Nat.le_mul_of_pos_left _ finsuppStrictBound))
  obtain ⟨u₀, ⟨u1, y₁, y1Impl, y2⟩, -, wittVector⟩ := h4 D ι X t s hn b E B _ (mvPolynomialInProof _ _ (by omega) (by omega))
  replace u1 : mvPowerSeries_2 D Γ 1 _ u₀ := ⟨u1.1, fun γ g => u1.2 γ (L.1 g)⟩
  obtain ⟨𝓛, -, o⟩ := h0 D ι X t s hn b E Γ Y B L
  have H : subringInProof_4 (EEImpl D Γ) (submoduleInProof_26 D Γ (aevalIff_2 ι y₀) t η B (B ^ (a₄ + diagonalInProof_6))) (toPArithmeticAction D t B) (mk u1) (w * S ^ (c₄ + diagonalInProof_6)) (S ^ a₃) := {
    mul := mulMemSubmodule_13
    res := submoduleMembership_99 L.1
    mem := ⟨adjoinRootMembership u1, fun z => y2 (congrArg (evalIdentity_24 ⟨y₁, y1Impl⟩) z)⟩
    subringEqOne := fun j l g m z => by
      obtain ⟨g, a, rfl⟩ := gIdentity_5 L.1 m
      exact Subtype.ext (funext fun y => h3 D ι X t s hn b E Γ Y j B g L (q2Impl _ _ (by omega) (by omega)) a
        (fun l y u v x => congrFun z ⟨(0, l, y), u, x.1.1, v⟩) y y.2)
    finrankInProof_6 := fun j l g m i => by
      haveI := (G.dim (w * S ^ (c₄ + diagonalInProof_6) + (w * S ^ (c₄ + diagonalInProof_6) + j))).1
      obtain ⟨z, z1Impl, -⟩ := spanIdentity_55 L.1 (Module.finBasis ℂ (EEImpl D Γ (w * S ^ (c₄ + diagonalInProof_6) + (w * S ^ (c₄ + diagonalInProof_6) + j))))
      choose g' g1 g2 using m
      have valuationLePow : ∀ x, ∃ (C : ℝ) (g'' : AddSubgroupDiffDifferentiableData D), C ≠ 0 ∧ (NormedAddCommGroupNormedSpaceAddData D (aevalIff_2 ι y₀) t η Γ B (B ^ diagonalInProof_6) _ g'' ∧ ForAllDataFamCondition D t B _ g'' 1) ∧
          pderivGt D t B g'' = (C : ℂ) • (toPArithmeticAction D t B (mk u1) * g x) := fun x => by
        choose! C hC using fun (p : Fin 2 × 𝓛) (m : KInProof D B (t p.1) p.2) =>
          (wittVector Γ Y j _ 0 _ _ L m (mulAssocMulOne (g1 x) m (o _ _ m).1)).1
        obtain ⟨C', hC'⟩ := (Set.finite_range C).bddAbove
        have idealInProof_2 := addGtMul_6 (g1 x) u1
        have C0 : 0 < |C'| + 1 := by positivity
        refine ⟨(|C'| + 1)⁻¹, _, (inv_pos.2 C0).ne', ⟨unfoldInProof_4 (subGt_6 idealInProof_2 unfoldUnfoldMapMap ((|C'| + 1)⁻¹ : ℝ))
          (Nat.pow_le_pow_right (q2Impl 1 0 (by omega) (by omega)) (by omega)), fun i l m y a => ?_⟩, by
            rw [← g2]; simp only [sub_zero]; rfl⟩
        obtain ⟨-, ⟨γ, v1, v2⟩, v3⟩ := o i l m
        rw [normIdentity_18, sub_zero, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 C0).le, inv_mul_le_iff₀ C0,
          ← arithmeticActionIdentity_17 cn (L.1 v1) a.1 ((idealInProof_2.1 i l m y a).2 γ v1)]
        linarith [hC (i, ⟨_, v2⟩) (v3 γ v1) _ (arithmeticActionMemMatrix (L.1 v1) a), hC' ⟨(i, ⟨_, v2⟩), rfl⟩, le_abs_self C']
      choose C g'' b1Impl b2Impl b3Impl using valuationLePow
      obtain ⟨a, a0, a1⟩ := h5 D ι X t s hn b E Γ Y B L _ _ _ z g'' (by have := mvPolynomialInProof 1 0 (by omega) (by omega); omega)
        (mvPolynomialInProof _ _ (by omega) (by omega)) (q2Impl _ _ (by omega) (by omega)) z1Impl b2Impl
      refine a0 (funext fun x => (mul_eq_zero.1 (Fintype.linearIndependent_iff.1 i (fun x => a x * C x) (funext fun p => ?_)
        x)).resolve_right (Complex.ofReal_ne_zero.2 (b1Impl x)))
      simp only [mul_smul, ← b3Impl, Finset.sum_apply]
      exact a1 _ _ p.2.1 _ p.2.2 }
  have f1 : ∀ x y, 1 ≤ y → x ≤ y → x ^ (e + 1) ≤ y ^ n := fun x y u v => (Nat.pow_le_pow_left v _).trans (Nat.pow_le_pow_right u en)
  obtain ⟨K, P, φ, R, r1, r2, addBound, zMod_4, hboundaryEq, hideal, baseInProof_2⟩ := polynomialNeAeval G H (by positivity) (a := S ^ a₁) (lt_of_le_of_lt (Nat.mul_le_mul
    (Nat.mul_le_mul_right _ (Nat.factorial_le (by omega))) (f1 _ _ (Nat.succ_le_of_lt (by positivity)) (by gcongr))) (p1 S S2Impl))
    ⟨f, hf, rfl⟩ rfl (le_trans (by
      have := (Nat.mul_le_mul w1Impl (Nat.mul_le_mul_right (S ^ a₁) (Nat.mul_le_mul (Nat.mul_le_mul_right (S ^ c₂ * S)
        (Nat.factorial_le en)) (f1 (2 * w) _ (Nat.succ_le_of_lt (by positivity)) (Nat.mul_le_mul_left 2 w1Impl))))).trans (p2 S S2Impl)
      have : k ≤ S := by omega
      unfold rNeEval
      generalize w * (_ * S ^ a₁) = N at *
      gcongr) (p3Impl S S2Impl))
  obtain ⟨φ, f2, rfl⟩ := gIdentity_5 L.1 zMod_4
  obtain ⟨p, f3Impl, e3Impl⟩ := gIdentity_5 L.1 (G.ev r2)
  have p0 : mk f3Impl ≠ 0 := fun z => addBound (G.ind _ _ r2 (e3Impl.trans z))
  obtain ⟨u, f4, e4⟩ := isHomogeneousEqEval prodLeSum cn c ir L.1 (fun i => (arithmeticActionIff.1 (hσ i)).1) hideal finsuppStrictBound f2 f3Impl
    (fun y m => (congrArg (evalIdentity_24 ⟨y, m⟩) e3Impl).symm.trans (RingHom.congr_fun (evalIdentityEqEval hσ ⟨y, m⟩) P))
    (fun z => p0 (Subtype.ext (funext fun y => z y y.2))) fun y m => by
      have := congrArg (evalIdentity_24 ⟨y, m⟩).toRingHom baseInProof_2
      rwa [Polynomial.hom_eval₂, evalIdentityEqEval, map_zero, map_pow] at this
  obtain ⟨v, f5, e5⟩ := gIdentity_5 L.1 (G.mul H.mem.1 (adjoinRootMembership f3Impl))
  refine ⟨u, _, v, f4, r1.trans ((show _ ≤ S + 2 * S ^ a₃ by omega).trans ((Nat.le_self_pow (by omega) _).trans q1Impl)),
    ⟨f5, by_contra fun z => mul_ne_zero H.mem.2 p0 (e5.trans (Subtype.ext (funext fun y => by_contra fun n => z ⟨y, y.2, n⟩)))⟩,
    fun i l m y a v0 => mul_left_cancel₀ v0 ?_⟩
  have e6 : u₀ y * p y = v y := congrArg (evalIdentity_24 ⟨y, a.1⟩) e5
  have e7Impl : u₀ y * (p y * f i l y - φ y) = 0 := congrFun (e3Impl ▸ hboundaryEq) ⟨(i, l, y), m, a⟩
  rw [← e6]
  linear_combination -e7Impl - u₀ y * e4 y a.1
end PureShimura.FixedLocusForms.ModCastBetaReduceTheory

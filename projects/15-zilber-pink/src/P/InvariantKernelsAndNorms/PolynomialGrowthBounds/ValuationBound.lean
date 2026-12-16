import P.PureShimuraBounds.CanonicalModels.EvalNeZero
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ConVanishingIdeal
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.Tower2
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.ModCastBetaReduceTheory
open Matrix PureShimura.L PureShimura.InvariantKernel PureShimura.AutomorphicForms.P PureShimura.FixedLocusForms.Bc SiegelModularVarieties.IntegralClosureBounds MvPolynomial
open W (TrdegOverCondition_2 matrixInProof_6 aevalIff_2 IsStarProjectionCondition PrimeMatrixCondition DenMatrixCondition matrixInProof_7 SecNilIsNilpotentSecData submoduleAddSubmonoid subgroupRingAut idealEqLog subgroupInProof_4 existsFderivContDiff Int AlgebraicIndependentIntermediate CardCondition PowLePowRightOneLeTwoCondition)
open AutomorphicForms (adjoinEqA cardEqT BasisAevalIdentityCondition)
open W (SubmoduleMvPolynomialCondition MvPolynomialCardCondition)
open SiegelModularVarieties (pNeEval spanBound)
variable {D : Dt} {Γ : Subgroup (memPts D.n)} {κ κ' : Type} {β β' : ℝ}

theorem evalIffAeval (hL : SiegelModularVarieties.TendstoFilterCondition) {g M : ℕ} {δ : SiegelModularVarieties.submoduleAddSubmonoid g} (h : δ ∈ SiegelModularVarieties.adjoinLeSubmodule g M) : ∀ τ ∈ pNeEval g, SiegelModularVarieties.IdealIndRenameBindData (spanBound M τ) (spanBound M (SiegelModularVarieties.arithmeticActionImpl δ.1 τ)) := by
  obtain ⟨l1, l2Impl, expLeNorm, logLeMul⟩ := hL g
  have mul : ∀ x y : SiegelModularVarieties.submoduleAddSubmonoid g, ∀ τ ∈ pNeEval g, SiegelModularVarieties.arithmeticActionImpl y.1 τ ∈ pNeEval g ∧ SiegelModularVarieties.arithmeticActionImpl (x * y).1 τ = SiegelModularVarieties.arithmeticActionImpl x.1 (SiegelModularVarieties.arithmeticActionImpl y.1 τ) :=
    fun x y τ m => by
      rw [l1, l1, l1, ← ((logLeMul _ (l2Impl y).1).2 τ m).2.2 _ (l2Impl x).1]
      exact ⟨((logLeMul _ (l2Impl y).1).2 τ m).1, congrArg (SiegelModularVarieties.castToBlocks · τ) (Matrix.map_mul (f := Int.castRingHom ℚ))⟩
  have one : ∀ τ, SiegelModularVarieties.arithmeticActionImpl (1 : SiegelModularVarieties.submoduleAddSubmonoid g).1 τ = τ := fun τ =>
    (l1 _ τ).trans ((congrArg (SiegelModularVarieties.castToBlocks · τ) (Matrix.map_one _ Int.cast_zero Int.cast_one)).trans (expLeNorm τ).1)
  induction h using Subgroup.closure_induction with
  | mem x h => exact h
  | one => exact fun τ _ => ⟨1, one_ne_zero, by rw [one, one_smul]⟩
  | mul x y _ _ a b =>
    intro τ m
    obtain ⟨⟨s, s0, e⟩, s', s1, e'⟩ := a _ (mul x y τ m).1, b τ m
    exact ⟨s * s', mul_ne_zero s0 s1, by rw [(mul x y τ m).2, e, e', smul_smul]⟩
  | inv x _ a =>
    intro τ m
    obtain ⟨s, s0, e⟩ := a _ (mul x x⁻¹ τ m).1
    rw [← (mul x x⁻¹ τ m).2, mul_inv_cancel, one] at e
    exact ⟨s⁻¹, inv_ne_zero s0, by rw [e, inv_smul_smul₀ s0]⟩
theorem totalDegreeEqElim [Fintype κ] {A : Type} {Y : Set A} {k : ℕ} {a : A → ℂ} {b : A → κ → ℂ} (h : SubmoduleMvPolynomialCondition Y β k a b) {y : A} (m : y ∈ Y) {l : ℂ}
    (z : ∀ i, PowLePowRightOneLeTwoCondition β' (l * b y i)) : PowLePowRightOneLeTwoCondition (β + k * β') (l ^ k * a y) := by
  obtain ⟨P, p1, p2, p3Impl, primrecGtPair⟩ := (PureShimura.W.BaseChangeLmulCharpolyBaseChangeTheory.mvPolynomialLin A κ κ Y β β k 1 a b b one_pos h).2.2.2.2 fun _ => l
  obtain ⟨q, e, -, q1Impl⟩ := Polynomial.lifts_and_degree_eq_and_monic (f := algebraMap (integralClosure ℤ ℂ) ℂ)
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨eval (l • b y) (P.coeff n), eval_mem (s := integralClosure ℤ ℂ)
      (fun μ _ => (p2 n).2 μ) fun i => (z i).1⟩, (Polynomial.coeff_map (eval (l • b y)) n).symm⟩) (p1.map (eval (l • b y)))
  refine ⟨isIntegral_trans (A := integralClosure ℤ ℂ) _ ⟨q, q1Impl, by rw [← Polynomial.eval_map, e, Polynomial.eval_map, p3Impl y m]⟩,
    fun σ => (primrecGtPair σ (fun i => σ (l * b y i)) _ ?_).trans ?_⟩
  · exact (congrArg (P.eval₂ · _) (ringHom_ext (fun c => by simp) fun i => by simp)).trans
      ((P.hom_eval₂ _ σ.toRingHom _).symm.trans ((congrArg _ (p3Impl y m)).trans (map_zero _)))
  · rw [Real.exp_add, Real.exp_nat_mul]
    gcongr
    exact (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).2 fun i => (z i).2 σ
theorem mulGtEval {p j : ℕ} {w : κ → ℕ} {u : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} (h : ∀ o, mvPowerSeries_2 D Γ 1 (p * w o) (u · o)) {P : MvPolynomial κ ℂ}
    (q : IsWeightedHomogeneous w P j) : mvPowerSeries_2 D Γ 1 (p * j) fun y => eval (u y) P := arithmeticActionIff.2 ⟨evalMemCard (subalgebraInProof_6 D)
  (fun o => (arithmeticActionIff.1 (h o)).1) P, fun γ g y m => by
    rw [show u (arithmeticAction γ y) = fun o => (D.castGt (adjoinEqA D γ) y ^ p) ^ w o * u y o from funext fun o =>
      (arithmeticActionEqCastGt (h o) g m).trans (by rw [pow_mul]), pow_mul]
    exact W.NsmulLeNsmulLeftAddNsmulTheory.evalIff (RingHom.id ℂ) q _ _⟩
theorem coeffEqSupport (i : D.MvPolynomialEvalCondition_6 D.X) (L : Γ ≤ D.subMembership 3) (d : Module.Finite ℂ (EEImpl D Γ 0)) {f} (h : mvPowerSeries_2 D Γ 1 0 f) : ∃ c, ∀ y ∈ D.X, f y = c := by
  haveI := mvPolynomialEqAdjoin i
  have := isIntegral_of_smul_mem_submodule (EEImpl D Γ 0) ((Submodule.ne_bot_iff _).2 ⟨1, fun _ _ _ _ _ => by simp, one_ne_zero⟩)
    (Module.Finite.iff_fg.1 d) (mk h) fun n m => mulMemAdd_6 (adjoinRootMembership h) m
  obtain ⟨c, e⟩ := minpoly.mem_range_of_degree_eq_one ℂ _ (IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible this))
  exact ⟨c, fun y m => (congrArg (evalIdentity_24 ⟨y, m⟩) e).symm⟩

set_option maxHeartbeats 800000 in
theorem valuationBound_6 (l2Impl : SiegelModularVarieties.TendstoFilterCondition) (addBound_3 : F.LieSubmoduleCondition) (mu : SubringSubalgebraCondition_2) (up : CoreConditionArithmeticAction) (normIff : IsAlgClosedMvPolynomialCondition) (fg : SubringCondition_3) (detMatrix : LieCardCondition) (subringEqOne : EvalExpCondition) (factorialBound_4 : NumberFieldGeneralPositionCondition) (re : MvPolynomialCardCondition) :
    SubmonoidEndIntermediateField := fun g => by
  obtain ⟨⟨M₁, m1, mu⟩, M₂, prodEqMul, normIff⟩ := mu g, normIff g
  refine ⟨_, Nat.mul_pos m1 prodEqMul, fun M M0 d q p b c₁ _ submoduleInProof_8 D₀ y₀ t₀ C n => ?_⟩
  choose matrixInProof_11 re using re
  obtain ⟨cr, hr⟩ := (Set.finite_range fun e : Fin (n + 1) => matrixInProof_11 e).bddAbove
  obtain ⟨⟨isUnitComap, up⟩, c₂, detMatrix⟩ := up n g q, detMatrix D₀ C.existsMvPolynomialIdeal.1 n
  obtain ⟨⟨cs, _, -, subringEqOne⟩, cc, _, -, factorialBound_4⟩ := subringEqOne D₀ y₀ t₀ C n, factorialBound_4 1 one_pos D₀ y₀ t₀ C n
  obtain ⟨a₁, p1⟩ : PbImpl fun W => W * (W + 6 * M ^ 2) ^ isUnitComap := by pb
  obtain ⟨a₂, p2⟩ : PbImpl fun W => W ^ c₂ * W ^ a₁ * p ^ n := by pb
  obtain ⟨a₃, p3Impl⟩ : PbImpl fun W => (p * W + 2 * W) ^ cc + (W + W ^ a₁ + ((p * W + 2 * W) ^ cc + p * (W ^ a₂ + W) ^ cr)) ^ cs := by pb
  obtain ⟨a₄, primrecGtPair⟩ : PbImpl fun W => W * (W + W ^ a₃ + (W ^ a₃) ^ cc) ^ c₁ := by pb
  obtain ⟨a₅, primrecGt⟩ : PbImpl fun W => W * (W ^ a₄ + (W ^ a₃ + W ^ a₄ + 2) ^ cc) := by pb
  obtain ⟨a₆, mulVecAddMulVecSmul⟩ : PbImpl fun W => (W ^ a₂ + W + Fintype.card (SiegelModularVarieties.toLexInProof g M) + W ^ a₅) ^ cr + W * W ^ c₁ + W ^ a₂ * W ^ n := by pb
  beta_reduce at p1 p2 p3Impl primrecGtPair primrecGt mulVecAddMulVecSmul
  refine ⟨a₆, (), trivial, fun D ι B t s hn toAffinePoint E r τ 𝒥 Γ k comapIffValuation polynomialMvPolynomial L fr bs => ?_⟩
  obtain ⟨b1Impl, b2Impl⟩ := normIff M M0 ((Dvd.intro_left _ rfl).trans d) D r τ B q p b 𝒥 s comapIffValuation polynomialMvPolynomial
  obtain ⟨Γ₁, L₁, u⟩ := up D 1 r τ B hn s toAffinePoint.2.2.2.2.1 comapIffValuation rfl (6 * M ^ 2) (by positivity)
  have hNormEqPiNormLeIffOfNonneg : ∀ i, mvPowerSeries_2 D (Γ ⊓ Γ₁) 1 (p * 1) (fderivEqAdd D τ M b 𝒥 · i) := fun i => arithmeticActionIff.2 ⟨by
      have := b1Impl 1 one_pos
      rw [mul_one] at this
      have := this (X i ^ (2 * b)) (by simpa using (isHomogeneous_X ℂ i).pow (2 * b))
      simp only [map_pow, eval_X] at this
      exact this, fun γ a y m => by
    obtain ⟨δ, d1, d2⟩ := u γ a.2
    obtain ⟨_, _, -, -, sg⟩ := comapIffValuation.cenImpl
    have st := (mu M M0 ((Dvd.intro _ rfl).trans d)).2 δ fun i j => Dvd.dvd.trans ⟨3, by push_cast; ring⟩ (d1 i j)
    obtain ⟨σ, -, e⟩ := evalIffAeval l2Impl st _ (sg y (matrixIff_7.2 m)).1
    have := polynomialMvPolynomial.eqv γ (L.1 a.1) δ (fun i j => Dvd.dvd.trans ⟨2 * M ^ 2, by push_cast; ring⟩ (d1 i j)) (by simp)
      (fun y m => d2 y m.1) y (matrixIff_7.2 m)
    rw [fderivEqAdd, fderivEqAdd, d2 y m, e, Pi.smul_apply, smul_eq_mul, mul_pow, submoduleInProof_8 δ σ _ (sg y (matrixIff_7.2 m)).1 st e, ← mul_assoc, this, mul_one,
      mul_assoc]⟩
  unfold InvariantKernel.ModelEmbZetaZetaData at fr
  unfold InvariantKernel.MvPolynomialMemEvalIsPrimeData at bs ⊢
  generalize fderivEqAdd D τ M b 𝒥 = θ at b2Impl hNormEqPiNormLeIffOfNonneg fr bs ⊢
  obtain ⟨W, hW⟩ : ∃ W, W = B + k + 2 := ⟨_, rfl⟩
  have IsOpenConvexCondition : 2 ≤ W := by omega
  have L₂ : MatrixZModCondition D (Γ ⊓ Γ₁) (W ^ a₁) := (infLeLeftPosOfNeZero_2 L L₁).imp_right fun a => ⟨a.1, a.2.trans (le_trans (Nat.mul_le_mul (by omega)
    (Nat.pow_le_pow_left (by omega) _)) (p1 W IsOpenConvexCondition))⟩
  have ir := vanishingIdealEqIdeal addBound_3 D
  have en := finrankDivLeSelfLe.trans hn
  have pairIdentity : ∀ T y, submoduleAddSubmonoid D T y → CardCondition ((B + T + 2) ^ c₁) (θ y) := fun T y x => by
    have := fr 1 (one_mem _) T y x
    rw [AutomorphicForms.P.arithmeticActionEqEval] at this
    exact cardCondition_6 this le_rfl (fun z => this.1 (by rw [z, smul_zero]; exact Sum.elim_zero_zero)) fun i => ⟨.inl i, rfl⟩
  let i₀ := fun y => @Classical.epsilon _ ⟨fun _ => ⟨0, M0⟩⟩ fun i => θ y i ≠ 0
  have n0 : ∀ T y, submoduleAddSubmonoid D T y → θ y (i₀ y) ^ k ≠ 0 := fun T y x => pow_ne_zero k (Classical.epsilon_spec (Function.ne_iff.1 (pairIdentity T y x).1))
  have fin : ∀ {m} (φ : MatrixMvPolynomialCondition D.n ℝ → Fin m → ℂ), (∀ y ∈ D.X, ∀ l (β : ℝ), (∀ i, PowLePowRightOneLeTwoCondition β (l * θ y i)) → ∀ j,
      PowLePowRightOneLeTwoCondition (((W ^ a₂ + W + Fintype.card (SiegelModularVarieties.toLexInProof g M) + W ^ a₅) ^ cr : ℕ) + k * β) (l ^ k * φ y j)) → ∀ T y, aevalIff_2 1 y = y → submoduleAddSubmonoid D T y →
      CardCondition ((B + T + k + 2) ^ a₆) (Sum.elim (fun i => θ y i ^ k) (φ y)) := fun φ h T y _ x => by
    obtain ⟨-, l, analyticAtInProof, l1⟩ := pairIdentity T y x
    have : ∀ V, V = B + T + k + 2 → (W ^ a₂ + W + Fintype.card (SiegelModularVarieties.toLexInProof g M) + W ^ a₅) ^ cr + k * (B + T + 2) ^ c₁ ≤ V ^ a₆ :=
      fun V h => le_trans (le_trans (by gcongr <;> omega) (Nat.le_add_right _ _)) (mulVecAddMulVecSmul V (by omega))
    refine ⟨fun z => n0 T y x (congrFun z (.inl _)), _, pow_ne_zero k analyticAtInProof, fun o => PureShimura.W.ConsInjectiveIffLinearIndependentTheory.mono ?_
      (show ((_ : ℕ) + k * (B + T + 2) ^ c₁ : ℝ) ≤ _ by exact mod_cast this _ rfl)⟩
    rcases o with i | j
    exacts [PureShimura.W.ConsInjectiveIffLinearIndependentTheory.mono (mul_pow l _ k ▸ PureShimura.W.ConsInjectiveIffLinearIndependentTheory.pow (l1 i) k) (le_add_of_nonneg_left (Nat.cast_nonneg _)), h y x.1.1 l _ l1 j]
  by_cases z : p * k = 0
  · have addBound_2 := @coeffEqSupport D _ ir L₂.1 (finrankLeN L₂.1 fun j f => detMatrix D ι B _ _ 0 j f s hn toAffinePoint L₂).1
    rw [z]
    by_cases v : ∃ T y, submoduleAddSubmonoid D T y
    swap
    · exact ⟨1, Nat.one_le_pow _ _ (by omega), 1, ⟨fun _ => arithmeticActionIff.2 ⟨one_mem (subalgebraInProof_6 D), by simp⟩, fun f h =>
        (addBound_2 (conMvPolynomial h inf_le_left)).elim fun c e => ⟨fun _ => c, fun y m => by simpa [dotProduct] using e y m.1⟩⟩,
        fun T y _ x => (v ⟨T, y, x⟩).elim⟩
    obtain ⟨T, y₁, x⟩ := v
    obtain ⟨c, e⟩ := addBound_2 (z ▸ mulGtEval hNormEqPiNormLeIffOfNonneg (P := X (i₀ y₁) ^ k) (j := k) (show IsHomogeneous _ k by simpa using (isHomogeneous_X ℂ _).pow k))
    simp only [map_pow, eval_X] at e
    refine ⟨1, Nat.one_le_pow _ _ (by omega), fun _ _ => c, ⟨fun _ => arithmeticActionIff.2 ⟨(subalgebraInProof_6 D).algebraMap_mem c, by simp⟩, fun f h =>
      (addBound_2 (conMvPolynomial h inf_le_left)).elim fun c' e' => ⟨fun _ => c' / c, fun y m => by
        simpa [dotProduct, e _ x.1.1 ▸ n0 T y₁ x] using e' y m.1⟩⟩, fin _ fun y m l β h _ => ?_⟩
    rw [← e y m, ← mul_pow]
    exact PureShimura.W.ConsInjectiveIffLinearIndependentTheory.mono (PureShimura.W.ConsInjectiveIffLinearIndependentTheory.pow (h _) k) (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have p0 := Nat.pos_of_ne_zero (left_ne_zero_of_mul z)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (right_ne_zero_of_mul z)
  rw [Nat.succ_eq_add_one] at *
  have q0 : (B + B + p * (k + 1) + 2) ^ cc ≤ (p * W + 2 * W) ^ cc := Nat.pow_le_pow_left (by
    have := Nat.mul_le_mul_left p (show k + 1 ≤ W by omega); omega) _
  have q3Impl := p3Impl W IsOpenConvexCondition
  have q4Impl : ∀ j x, j ≤ W → x ≤ W + W ^ a₃ + (W ^ a₃) ^ cc → j * x ^ c₁ ≤ W ^ a₄ := fun j x u v => le_trans (by gcongr) (primrecGtPair W IsOpenConvexCondition)
  have hOneMulIdentity := fun x v => (one_mul _).ge.trans (q4Impl 1 x (by omega) v)
  have zilberPinkConjectureEqToL : ∀ j m (f : Fin m → MatrixMvPolynomialCondition D.n ℝ → ℂ), (∀ i, mvPowerSeries_2 D (Γ ⊓ Γ₁) 1 (p * j) (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) →
      m ≤ W ^ a₂ * (j + 1) ^ existsFderivContDiff D := fun j m f u v => (detMatrix D ι B _ _ _ m f s hn toAffinePoint L₂ u v).trans (le_trans (by
    have := Nat.pow_le_pow_left (show p * j + 1 ≤ p * (j + 1) by rw [mul_add]; omega) (existsFderivContDiff D)
    rw [mul_pow] at this
    rw [mul_assoc (_ * _)]
    exact Nat.mul_le_mul (by gcongr; omega) (this.trans (by gcongr))) (Nat.mul_le_mul_right _ (p2 W IsOpenConvexCondition)))
  obtain ⟨m, φ, w, v, z1Impl, z2Impl, powMemAddSubmonoid, ⟨finCasesExacts, y₁, y1Impl, y2⟩, connInProof⟩ := factorialBound_4 D ι B t s hn toAffinePoint E Γ B (W ^ a₃) (p * (k + 1)) (W ^ a₄ : ℕ)
    (fun _ _ y => θ y (i₀ y) ^ (k + 1)) L (by omega) (Nat.cast_nonneg _) ⟨fun l x _ v => ⟨fun z => n0 _ x v.1
      (congrFun z 0), _, inv_ne_zero (n0 _ x v.1), fun _ => by
        rw [inv_mul_cancel₀ (n0 _ x v.1)]; exact PureShimura.W.ConsInjectiveIffLinearIndependentTheory.mono PureShimura.W.ConsInjectiveIffLinearIndependentTheory.ackMembership (Nat.cast_nonneg _)⟩, fun i l h => by
      obtain ⟨m, m1, φ, prodEqMul, maxLeMaxRightMap⟩ := bs i _ l h
      refine ⟨m, φ, Nat.cast_le.2 (m1.trans (hOneMulIdentity _ (by omega))), prodEqMul, fun y e x => ⟨n0 _ y x, cardCondition_6 (maxLeMaxRightMap _ y e x)
        (by norm_cast; exact hOneMulIdentity _ (by omega)) (fun z => n0 _ y x (congrFun z none)) (by
          rintro (_ | j); exacts [⟨.inl _, rfl⟩, ⟨.inr j, rfl⟩]), fun γ a => ?_⟩⟩
      obtain ⟨-, σ, s0, s1⟩ := fr γ a _ y x
      refine ⟨fun z => n0 _ _ (arithmeticActionInProof (L.1 a) x) (congrFun z 0), _, pow_ne_zero (k + 1) s0, fun o => PureShimura.W.ConsInjectiveIffLinearIndependentTheory.mono ?_
        (show ((k + 1 : ℕ) * (B + ((W ^ a₃) ^ cc : ℕ) + 2) ^ c₁ : ℝ) ≤ _ by norm_cast; exact q4Impl _ _ (by omega) (by omega))⟩
      fin_cases o
      · exact mul_pow σ _ _ ▸ PureShimura.W.ConsInjectiveIffLinearIndependentTheory.pow (s1 (.inl _)) (k + 1)
      · exact (congrArg (PowLePowRightOneLeTwoCondition _) (show (σ * (D.castGt (adjoinEqA D γ) y ^ p * θ y (i₀ y))) ^ (k + 1) = σ ^ (k + 1) *
          (D.castGt (adjoinEqA D γ) y ^ (p * (k + 1)) * θ y (i₀ y) ^ (k + 1)) by ring)).mp (PureShimura.W.ConsInjectiveIffLinearIndependentTheory.pow (s1 (.inr (i₀ y))) (k + 1))⟩
  clear factorialBound_4 fr bs submoduleInProof_8 mu normIff up u b1Impl polynomialMvPolynomial comapIffValuation detMatrix q4Impl p1 p2 p3Impl primrecGtPair l2Impl L₁
  obtain ⟨g1, g2⟩ := fg D _ _ p _ θ s L₂ p0 (fun i => mul_one p ▸ hNormEqPiNormLeIffOfNonneg i) fun j f h => b2Impl _ 1 j f ⟨le_rfl, by simp⟩ (arithmeticActionIff.2 h)
  have c1 : matrixInProof_11 (existsFderivContDiff D) ≤ cr := hr ⟨⟨existsFderivContDiff D, by omega⟩, rfl⟩
  choose e e0 _ e1 using fun j => by
    have injectiveIdentity : ∀ o : Option (SiegelModularVarieties.toLexInProof g M), mvPowerSeries_2 D (Γ ⊓ Γ₁) 1 (p * o.elim (k + 1) fun _ => 1) fun y => o.elim (φ y j) (θ y) := by
      rintro (_ | i); exacts [conMvPolynomial (z2Impl.1 j) inf_le_left, hNormEqPiNormLeIffOfNonneg i]
    exact re (existsFderivContDiff D) _ _ D.X (φ · j) θ (k + 1) (W ^ a₂) (W ^ a₅ : ℕ) (Nat.cast_nonneg _) ⟨fun _ _ P P' u u' h =>
      ir _ _ (mulGtEval injectiveIdentity u).1.1 (mulGtEval injectiveIdentity u').1.1 fun y a => (map_mul _ _ _).symm.trans (h y a),
      fun i _ P u => zilberPinkConjectureEqToL i _ _ fun a => mulGtEval injectiveIdentity (u a),
      {y | (∃ l, KInProof D (W ^ a₃) (t 0) l ∧ aevalIff_2 l y = y) ∧ submoduleAddSubmonoid D (W ^ a₃) y ∧ v y ≠ 0}, fun y a => a.2.1.1.1, fun y ⟨⟨l, a1, a2⟩, a3, a4Impl⟩ => by
        obtain ⟨⟨-, σ, s0, s1⟩, -, ρ, tendstoGtAtTop, r1⟩ := connInProof l y a1 a2 a3 a4Impl,
          cardCondition_6 (pairIdentity _ y a3) (β' := (W ^ a₄ : ℕ)) (by norm_cast; exact hOneMulIdentity _ (by omega)) (pairIdentity _ y a3).1 fun i => ⟨i, rfl⟩
        have : ∀ j ≤ W, (j * ((W ^ a₄ : ℕ) + ((W ^ a₃ : ℕ) + (W ^ a₄ : ℕ) + 2) ^ cc) : ℝ) ≤ (W ^ a₅ : ℕ) := fun j l => by
          norm_cast; exact (Nat.mul_le_mul_right _ l).trans (primrecGt W IsOpenConvexCondition)
        refine ⟨_, mul_ne_zero tendstoGtAtTop (mul_ne_zero s0 (n0 _ y a3)), ?_⟩
        rintro (_ | i)
        · convert PureShimura.W.ConsInjectiveIffLinearIndependentTheory.mono (PureShimura.W.ConsInjectiveIffLinearIndependentTheory.mul (PureShimura.W.ConsInjectiveIffLinearIndependentTheory.pow (r1 (i₀ y)) (k + 1)) (PureShimura.W.ConsInjectiveIffLinearIndependentTheory.mul (PureShimura.W.ConsInjectiveIffLinearIndependentTheory.pow (s1 none) k) (s1 (some j))))
            (le_of_eq_of_le (by push_cast; ring) (this (k + 1) (by omega))) using 1
          simp only [Option.elim]; ring
        · convert PureShimura.W.ConsInjectiveIffLinearIndependentTheory.mono (PureShimura.W.ConsInjectiveIffLinearIndependentTheory.mul (r1 i) (s1 none)) (le_of_eq_of_le (by push_cast; ring) (this 1 (by omega))) using 1
          simp only [Option.elim]; ring,
      fun i l P u h => (ir _ _ finCasesExacts.1.1 (mulGtEval injectiveIdentity u).1.1 (subringEqOne D ι B t s hn toAffinePoint E _ _ (w + p * i) (W ^ a₃) _ L₂ (by
        have : p * i ≤ p * (W ^ a₂ + W) ^ cr := Nat.mul_le_mul_left p (l.trans ((Nat.pow_le_pow_left (by omega) _).trans
          (Nat.pow_le_pow_right (by omega) c1)))
        exact (Nat.pow_le_pow_left (by omega) _).trans ((Nat.le_add_left _ _).trans q3Impl))
        ⟨unfoldNormBound finCasesExacts.1 (mulGtEval injectiveIdentity u).1, fun γ a x y c => (congrArg₂ (· * ·) (finCasesExacts.2 γ a.1 x y c) ((mulGtEval injectiveIdentity u).2 γ a x y c)).trans
          (by rw [pow_add]; exact mul_mul_mul_comm _ _ _ _)⟩ fun l y a1 a2 a3 => mul_eq_zero.2 (or_iff_not_imp_left.2
            fun a4Impl => h y ⟨⟨l, a1, a2⟩, a3, a4Impl⟩))).resolve_left fun x => y2 (x y₁ y1Impl)⟩ g1 (g2 Γ B _ _ L (z2Impl.1 j))
  refine ⟨m, (zilberPinkConjectureEqToL _ _ _ (fun j => conMvPolynomial (z2Impl.1 j) inf_le_left) z1Impl).trans (hW ▸ le_trans (le_trans (Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) en))) (Nat.le_add_left _ _)) (mulVecAddMulVecSmul W IsOpenConvexCondition)),
    fun y j => e j * φ y j, ⟨fun j => unfoldHy (z2Impl.1 j) _, fun f h => (z2Impl.2 f h).elim fun a x => ⟨fun j => a j / e j,
      fun y c => (x y c.1).trans (Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, div_mul_cancel₀ _ (e0 j)])⟩⟩,
    fin _ fun y c l β h j => PureShimura.W.ConsInjectiveIffLinearIndependentTheory.mono (totalDegreeEqElim (e1 j) c h) (add_le_add_left ?_ _)⟩
  norm_cast
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) c1)
end PureShimura.FixedLocusForms.ModCastBetaReduceTheory

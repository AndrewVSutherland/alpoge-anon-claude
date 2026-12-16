import P.InvariantKernelsAndNorms.RootOfUnityAverages.MulEqZero
import P.InvariantKernelsAndNorms.RootOfUnityAverages.WEqCast

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.E
open Matrix Complex PureShimura.L Metric Finset
open W (IsStarProjectionCondition TrdegOverCondition_2 matrixInProof_6 SecNilIsNilpotentSecData idealMvPolynomial_8 subgroupRingAut idealEqLog)
open AutomorphicForms (StarCastGtCondition cardEqT kroneckerMapEqTrace)
theorem powBoundInProof_1131 (tr : FlipClosedCondition) (normLeR : ModelClosedConditionCondition) (gp : IsHomogeneousAevalCondition) (lamBinEntropy : IdealInrInlCondition) (isMaximalIffAlgebraMap : PureShimuraBounds.submoduleInProof_47.MapsToBallCondition) (D₁ D : Dt) {t P : FlipCondition D₁.n ℝ} {R c c₃ X Z k : ℕ} {μ : ℝ} {g f}
    (hI : IsAlgebraicInlIdentityCondition D₁ t D₁.y₀) (hP : PureShimuraBounds.submoduleInProof_47.idealMvPolynomial_6 D₁ P) (ir : PureShimuraBounds.submoduleInProof_47.idealAddSubmonoid R D₁ D₁.y₀ t P) (notBallCountable : PureShimuraBounds.submoduleInProof_47.SubfieldExplicitInequalities R D₁.n) (matrixInProof_60 : μ ≤ R)
    (hμ : PureShimuraBounds.submoduleInProof_47.AbsNatAbsMaxNoIndexClass μ D.n) (expLeNorm : c₃ ≤ R) (zeroLocusGt : PureShimuraBounds.submoduleInProof_47.ElimZeroCondition c₃ D X) (pointSubmodule : PureShimuraBounds.submoduleInProof_47.X 4 R ≤ c) (sD : IsStarProjectionCondition D) (relIndexNeZero : idealMvPolynomial_8 D₁ D g)
    (w : ∀ ω : FlipCondition D.n ℝ, ω * g = g * P → ω ∈ Submodule.span ℝ (matrixInProof_6 '' TrdegOverCondition_2 D)) (mvPolynomialInProof : 0 < k) (hf : D₁.OpensDifferentiableAtToMulData f)
    (b : ∀ y ∈ subgroupRingAut D₁ t, idealEqLog D₁ k f y ≤ 1) {x} (hMem_32 : x ∈ subgroupRingAut D₁ t) (polynomialMvPolynomial : SecNilIsNilpotentSecData D Z (g *ᵥ x)) :
    ∃ y ∈ subgroupRingAut D₁ t, SecNilIsNilpotentSecData D ((X + 2) ^ c) (g *ᵥ y) ∧ idealEqLog D₁ k f x ≤ (X + Z + 2) ^ (c * k) * idealEqLog D₁ k f y := by
  obtain ⟨intermediateFieldFrame, nR, c₁, l1, c₂, l2Impl, -, maxBound_2⟩ := id notBallCountable
  obtain ⟨d, ddImpl, -, β, χ, ch⟩ := (maxBound_2 D₁ le_rfl).2 t _ hI
  obtain ⟨r, s, η, tendstoGtAtTop, r1, s1, s2, hOneBound_26, hNormEqBy, addBound_2⟩ := isMaximalIffAlgebraMap D₁ t P R c₂ d β χ notBallCountable hI hP ir l2Impl
    (ddImpl.trans (((Nat.div_le_self _ _).trans (rank_le_width _)).trans nR)) ch
  obtain ⟨P0, -, pc⟩ := hP
  have nu := fun D l x u y v => (maxBound_2 D l).1 x u y v
  have T1 : (1 : ℝ) ≤ 2 ^ c₁ := one_le_pow₀ one_le_two
  obtain ⟨s0, hValuePos_3, a, C, ⟨u1, primrecGtUnpair, wittVector, u4⟩, hC, hc⟩ := expPos intermediateFieldFrame (relIndexNeZero.2.1.ge.trans nR) l1 expLeNorm s1 s2 hOneBound_26 pointSubmodule
  obtain ⟨K, K1, ha, lt⟩ := wEqCast lamBinEntropy hμ s0 hValuePos_3 hNormEqBy T1 u1 (matrixInProof_60.trans primrecGtUnpair) wittVector u4
  have hm := coeffGtLePow_2 lamBinEntropy hμ (a := R) (matrixInProof_60.trans_lt (by exact_mod_cast Nat.lt_two_pow_self)) s0
  rw [← pow_mul] at ha
  generalize D.n + (R + (R + 1) * D.n) * ⌈s⌉₊ = m at hm hc
  clear u1 primrecGtUnpair wittVector u4 maxBound_2 notBallCountable ir isMaximalIffAlgebraMap s1 hOneBound_26 pointSubmodule hμ matrixInProof_60
  generalize a * 13 = a at ha hc
  obtain ⟨-, S, hS, smImpl⟩ := zeroLocusGt
  have logLeSubmodule : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  have H1 : (1 : ℝ) ≤ (X + 2) ^ c₃ := one_le_pow₀ (by linarith)
  have submonoidInProof := one_le_mul_of_one_le_of_one_le (K1) H1
  have mvPolynomialInl := (tr D₁ D g relIndexNeZero).1.1
  have pd := fun y (u : y ∈ subgroupRingAut D₁ t) => posDefInProof_12 D (mvPolynomialInl u.1)
  let α := fun y => coeffGt s (K * (X + 2) ^ c₃) (D.summableGtExp (g *ᵥ y))
  have hOneBound_38 : ∀ y ∈ subgroupRingAut D₁ t, 1 ≤ α y := fun y u => oneLeCoeffGt lamBinEntropy (pd y u) submonoidInProof
  have psImpl : ∀ x ∈ D.X, ∀ y ∈ D.X, derivLogDeriv D y x ≤ 1 → ((2 ^ c₁ : ℝ) • D.summableGtExp y - D.summableGtExp x).PosSemidef := fun x u y v l =>
    .of_dotProduct_mulVec_nonneg (((posDefInProof_12 D v).smul (by positivity : (0 : ℝ) < 2 ^ c₁)).1.sub (posDefInProof_12 D u).1)
      fun z => by
        rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, sub_nonneg]
        exact ((nu D relIndexNeZero.2.1.ge x u y v).2.2.2.1 z).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (by linarith [Real.sqrt_le_one.2 l]) _) (valueNonneg_134 D v z))
  have ms : ∀ (p : Fin d × Fin 4) (ζ : ℂ), ‖ζ‖ = r → Pi.single p.1 (I ^ p.2.1 * ζ) ∈ ball (0 : Fin d → ℂ) 1 := fun p ζ e => by
    rwa [mem_ball_zero_iff, Pi.norm_single, norm_mul, norm_pow, norm_I, e, one_pow, one_mul]
  have hBall_6 : ∀ D' g, idealMvPolynomial_8 D₁ D' g → ∀ a ∈ ball 0 1, derivLogDeriv D' (g *ᵥ D₁.y₀) (g *ᵥ χ a) ≤ 1 ∧ derivLogDeriv D' (g *ᵥ χ a) (g *ᵥ D₁.y₀) ≤ 1 :=
    fun D' g relIndexNeZero a u => by
      have l : ‖a‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 u).le
      rw [derivLogDeriv, derivLogDeriv, ← mulVec_sub, ← mulVec_sub, (tr _ _ g relIndexNeZero).2.1, (tr _ _ g relIndexNeZero).2.1, ← ch.gEqInl.1]
      exact ⟨((ch.pt 0 (mem_ball_self one_pos)).2.2 a u).2.trans (by rwa [zero_sub, norm_neg]),
        ((ch.pt a u).2.2 0 (mem_ball_self one_pos)).2.trans (by rwa [sub_zero])⟩
  have core : ∀ k f, D₁.OpensDifferentiableAtToMulData f → (∀ y ∈ subgroupRingAut D₁ t, idealEqLog D₁ k f y ≤ 1) → 0 < idealEqLog D₁ k f x → ∃ y ∈ subgroupRingAut D₁ t, SecNilIsNilpotentSecData D ((X + 2) ^ c) (g *ᵥ y) ∧
      idealEqLog D₁ k f x / α x ^ (C * (k + 1)) ≤ idealEqLog D₁ k f y / α y ^ (C * (k + 1)) := fun k f hf b p => by
    have n0 : ∀ y, 0 ≤ idealEqLog D₁ k f y := fun y => mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    refine lLeSubring (Φ := fun y => idealEqLog D₁ k f y / α y ^ (C * (k + 1))) (fun y u => (div_le_self (n0 y) (one_le_pow₀ (hOneBound_38 y u))).trans
      (b y u)) (fun y u oneLtValuation => ?_) hMem_32 (div_pos p (pow_pos (one_pos.trans_le (hOneBound_38 x hMem_32)) _))
    rcases (n0 y).eq_or_lt with z | z
    · exact ⟨y, u, by simp [← z]⟩
    obtain ⟨h, comapInProof_2, hIsUnitIdentity_4, rfl, primrecGtUnpair_2, baseSuppIdentity⟩ := matrixEqExp gp hI pc u
    have hOfRealEqDet : idealMvPolynomial_8 D₁ D (g * h) := ⟨(rank_mul_eq_left_of_isUnit_det h g ((isUnit_iff_isUnit_det _).1 hIsUnitIdentity_4)).trans relIndexNeZero.1, relIndexNeZero.2.1, fun x => by
      rw [Matrix.mul_assoc, comapInProof_2.2.2.1, ← Matrix.mul_assoc, relIndexNeZero.2.2.1, mulVec_mulVec, Matrix.mul_assoc], mulVec_mulVec _ g h ▸ mvPolynomialInl u.1⟩
    obtain ⟨g', i, i'⟩ := mulIdentity_524 relIndexNeZero.2.1 hOfRealEqDet.1
    have w' := w (g * h * P * g') (by
      obtain ⟨h', e⟩ := hIsUnitIdentity_4.exists_right_inv
      rw [← Matrix.mul_one (_ * g), ← e, ← Matrix.mul_assoc, Matrix.mul_assoc _ g, Matrix.mul_assoc _ g', i', Matrix.mul_one,
        Matrix.mul_assoc g, ← primrecGtUnpair_2, Matrix.mul_assoc, mul_assoc, e, mul_one])
    have fx := fun a v => baseSuppIdentity _ (ch.pt a v).1
    have isUnitAbsLe : ∀ x j (B : Matrix (Fin D.n) (Fin j) ℝ), valuationLtOne (D₁.summableGtExp x) (g' * B) = valuationLtOne (D.summableGtExp (g *ᵥ h *ᵥ x)) B := fun x j B => by
      rw [valuationLtOne, ← mulIdentity_779 hOfRealEqDet i i', mulIdentity_700 i, mulVec_mulVec, valuationLtOne]
    have key := fun (ι : Type) [Fintype ι] Q' q l => (lt _ _ ι Q' H1 (pd _ u) q l).resolve_left fun o => oneLtValuation ⟨mvPolynomialInl u.1, fun v v0 =>
      (o v v0).trans (mul_le_mul_of_nonneg_right (by
        push_cast
        exact (pow_le_pow_left₀ (by linarith) (mul_le_mul_of_nonneg_right (ha.trans (pow_le_pow_left₀ two_pos.le logLeSubmodule a))
          (by linarith)) _).trans (by rw [← pow_add, ← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega)))
        (valueNonneg_134 D (mvPolynomialInl u.1) _))⟩
    have c' := fun ζ e j B r l =>
      have o := subIff_2 (j := j) (B := B) hOfRealEqDet i i' sD P0 pc w' hS (mvPolynomialInl u.1) (fun ω o => smImpl ω o _ (mvPolynomialInl u.1))
        (fun v w => ((nu D relIndexNeZero.2.1.ge _ (mvPolynomialInl u.1) _ (mvPolynomialInl u.1)).2.2.2.2.2.2.2 v w).2) r l
      addBound_2 ζ e _ _ o.1 o.2.1 o.2.2.1 o.2.2.2
    have a0 := fun y u => one_pos.trans_le (hOneBound_38 y u)
    have d0 : 0 < d := by_contra fun o => by
      have q := psImpl _ (mvPolynomialInl u.1) _ (mvPolynomialInl u.1) (by simp [derivLogDeriv, instValuationSubringMax])
      have := key Unit _ (fun _ => ⟨pd _ u, q, q⟩) fun j B r' l => absurd (c' r (by simp [tendstoGtAtTop.le]) j B r' l).1 o
      simp only [univ_unique, sum_singleton, Fintype.card_unique, Nat.cast_one] at this
      nlinarith [mul_pos hValuePos_3 (a0 _ u)]
    have : Nonempty (Fin d) := ⟨⟨0, d0⟩⟩
    have differentiableAtGtTop : ∀ F, D₁.OpensDifferentiableAtToMulData F → DifferentiableOn ℂ (fun a => F (h *ᵥ χ a)) (ball 0 1) := fun F o => by
      obtain ⟨φ, oneMemPow, powBoundInProof⟩ := ((normLeR D₁ _ hI.2.2.2).1 _).1 (((tr _ _ h comapInProof_2).2.2.2.1 F).1 o)
      exact (oneMemPow.comp β.differentiableOn fun a v => ⟨_, (ch.pt a v).1.1, (ch.pt a v).2.1⟩).congr fun a v =>
        (powBoundInProof _ (ch.pt a v).1.1).trans (congrArg φ (ch.pt a v).2.1)
    have j0Impl := fun x v => ((normLeR D₁ _ u.1).2.2.1 x v).2.1
    have ne := fun x v => castGtIdentity_5 D₁ k f x _ (j0Impl x v) (norm_pos_iff.2 (j0Impl _ u.1))
    simp only [div_eq_mul_inv] at ne
    obtain ⟨ζ, e, l⟩ := valuationBound (((differentiableAtGtTop f hf).fun_mul ((differentiableAtGtTop _ (castGtGt D₁ (kroneckerMapEqTrace D₁ (h *ᵥ D₁.y₀)))).fun_pow k)).mul_const
      ((√(cardEqT D₁ (h *ᵥ D₁.y₀) ^ k) : ℝ) : ℂ)⁻¹) tendstoGtAtTop r1
    obtain ⟨p, l'⟩ := specialisesElim (w := (2⁻¹ ^ c₁) ^ k) (E := C * (k + 1)) (fun p => a0 _ (fx _ (ms p ζ e)))
      (fun p => n0 (h *ᵥ χ (Pi.single p.1 (I ^ p.2.1 * ζ)))) (a0 _ u) z (key _ _ (fun p =>
        have o := hBall_6 D _ hOfRealEqDet _ (ms p ζ e)
        ⟨pd _ (fx _ (ms p ζ e)), psImpl _ (mvPolynomialInl (fx _ (ms p ζ e)).1) _ (mvPolynomialInl u.1) (by simpa only [mulVec_mulVec] using o.1),
          psImpl _ (mvPolynomialInl u.1) _ (mvPolynomialInl (fx _ (ms p ζ e)).1) (by simpa only [mulVec_mulVec] using o.2)⟩) fun j B r' l => by
            have := (c' ζ e j B r' l).2
            simp only [isUnitAbsLe] at this
            refine this.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (posDefInProof_7 (pd _ u) r').det_pos.le _))
            rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, mul_comm (d : ℝ)]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by
        rw [ne _ u.1, show matrixZMod D₁ _ _ = 1 from (div_eq_one_iff_eq (pow_ne_zero 2 (norm_ne_zero_iff.2 (j0Impl _ u.1)))).2 (sq _).symm, one_pow,
          Real.sqrt_one, mul_one, mul_pow]
        rw [ch.gEqInl.1] at l
        refine (mul_le_mul_of_nonneg_left l (by positivity)).trans ?_
        rw [← card_univ, ← prod_const, ← prod_mul_distrib]
        refine prod_le_prod₀ (fun _ _ => by positivity) fun p _ => ?_
        have v := (fx _ (ms p ζ e)).1
        obtain ⟨oneMemPow, -, powBoundInProof, -⟩ := nu D₁ le_rfl _ v _ u.1
        have oneBound := (inv_pow (2 : ℝ) c₁).trans_le ((inv_le_iff_one_le_mul₀ (by positivity)).2 (powBoundInProof.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (add_nonneg zero_le_one (valueNonneg_134 D₁ u.1 _)) ((add_le_add le_rfl
            (hBall_6 _ h comapInProof_2 _ (ms p ζ e)).1).trans_eq one_add_one_eq_two) _) oneMemPow.le)))
        rw [ne _ v, mul_comm]
        refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (le_trans ?_ (pow_le_pow_left₀ (by positivity) oneBound k))) (norm_nonneg _)
        exact pow_le_of_le_one (by positivity) (pow_le_one₀ (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))) two_ne_zero) (by
        rw [pow_mul, pow_succ, ← mul_assoc, ← mul_pow]
        refine lt_of_lt_of_le (by linarith) (le_mul_of_one_le_left (by positivity) (one_le_pow₀ ?_))
        rw [inv_pow, one_le_inv_mul₀ (by positivity)]
        linarith)
    exact ⟨_, fx _ (ms p ζ e), l'⟩
  have n0 : ∀ y, 0 ≤ idealEqLog D₁ k f y := fun y => mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  rcases (n0 x).eq_or_lt with z | z
  · obtain ⟨y, u, v, -⟩ := core 0 1 (((normLeR D₁ _ hI.2.2.2).1 _).2 ⟨1, differentiableOn_const 1, fun _ _ => rfl⟩) (by simp [idealEqLog])
      (by simp [idealEqLog])
    exact ⟨y, u, v, z ▸ mul_nonneg (by positivity) (n0 y)⟩
  obtain ⟨y, u, v, l⟩ := core k f hf b z
  have SubalgebraAddBoundMatrixIdentityData := Z.cast_nonneg (α := ℝ)
  refine ⟨y, u, v, ((div_le_iff₀' (pow_pos (one_pos.trans_le (hOneBound_38 x hMem_32)) _)).1 (l.trans (div_le_self (n0 y)
    (one_le_pow₀ (hOneBound_38 y u))))).trans (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (zero_le_one.trans (hOneBound_38 x hMem_32))
      (hm _ Z (X + Z + 2) _ (pd x hMem_32) submonoidInProof (by linarith) SubalgebraAddBoundMatrixIdentityData (by linarith) polynomialMvPolynomial.2) _).trans ?_) (n0 y))⟩
  rw [← pow_mul, ← mul_assoc]
  exact pow_le_pow_right₀ (by linarith) ((Nat.mul_le_mul_left _ (by omega : k + 1 ≤ 2 * k)).trans
    ((mul_assoc _ _ _).ge.trans (Nat.mul_le_mul_right _ (by omega))))
theorem _root_.PureShimuraBounds.submoduleInProof_47.MapsIsHomogeneousXPowTheory.mulEqZero : PureShimuraBounds.submoduleInProof_47.NhdsCondition := fun tr normLeR gp lamBinEntropy isMaximalIffAlgebraMap D y l P R c c' Y Z k m f notBallCountable matrixInProof_60 hm expLeNorm zeroLocusGt sD _ hI hP ir pointSubmodule mvPolynomialInProof hf b x valuationBound polynomialMvPolynomial => by
  have hy := hI.2.2.2
  have e := AutomorphicForms.P.connectedComponentInEqCastGtEq hy
  have relIndexNeZero : idealMvPolynomial_8 (AutomorphicForms.P.normLeC hy) D 1 := ⟨rank_one.trans (Fintype.card_fin _), rfl, fun x => by rw [one_mulVec, Matrix.one_mul, Matrix.mul_one],
    (one_mulVec y).symm ▸ hy⟩
  have fx : ∀ x, x ∈ subgroupRingAut (AutomorphicForms.P.normLeC hy) l ↔ x ∈ subgroupRingAut D l := fun x => and_congr_left' (Set.ext_iff.1 e x)
  obtain ⟨-, -, -, SpanBoundArithmeticActionCondition, j, -, j2Impl, hValuationSubringGtPowerSeries, -⟩ := tr _ D 1 relIndexNeZero
  simp only [one_mulVec] at SpanBoundArithmeticActionCondition hValuationSubringGtPowerSeries
  have finrankEqProd : ∀ x ∈ (AutomorphicForms.P.normLeC hy).X, idealEqLog (AutomorphicForms.P.normLeC hy) k (fun x => f x * (j x)⁻¹ ^ k) x = idealEqLog D k f x := fun x m => by
    have z : ‖j x‖ ≠ 0 := fun z => ((normLeR _ x m).2.2.1 x m).2.1 ((normLeR _ x m).2.1.trans (by rw [← (hValuationSubringGtPowerSeries x m).1, z]; simp))
    rw [idealEqLog, idealEqLog, ← (hValuationSubringGtPowerSeries x m).1, mul_pow, pow_right_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), norm_mul,
      norm_pow, norm_inv, mul_assoc, ← mul_assoc (_ ^ k), ← mul_pow, inv_mul_cancel₀ z, one_pow, one_mul]
  obtain ⟨x', u, v, l⟩ := powBoundInProof_1131 tr normLeR gp lamBinEntropy isMaximalIffAlgebraMap (AutomorphicForms.P.normLeC hy) D (Z := Z) ⟨⟨hI.1.1, fun x m => e.ge (hI.1.2 x (e.le m))⟩, hI.2.1, hI.2.2.1,
    e.ge hy⟩ hP ir notBallCountable matrixInProof_60 hm expLeNorm zeroLocusGt pointSubmodule sD relIndexNeZero (fun ω o => A.submoduleMembership_26 fun x => by
      rw [(Matrix.mul_one ω).symm.trans (o.trans (Matrix.one_mul P)), hP.2.2 x]) mvPolynomialInProof (FixedLocusForms.Std.powGt_32 ((SpanBoundArithmeticActionCondition f).1 hf) j2Impl.1 k)
    (fun x m => (finrankEqProd x m.1).trans_le (b x ((fx x).1 m))) ((fx x).2 valuationBound) ((one_mulVec x).symm ▸ polynomialMvPolynomial)
  exact ⟨x', (fx _).1 u, one_mulVec x' ▸ v, by rwa [finrankEqProd _ u.1, finrankEqProd _ (e.ge valuationBound.1)] at l⟩

end PureShimura.InvariantKernel.E

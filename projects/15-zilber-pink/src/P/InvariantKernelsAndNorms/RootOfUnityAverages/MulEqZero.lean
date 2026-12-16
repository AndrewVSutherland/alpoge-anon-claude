import P.InvariantKernelsAndNorms.RootOfUnityAverages.CoeffGt
import P.InvariantKernelsAndNorms.RootOfUnityAverages.MulEqDiagonal
import P.InvariantKernelsAndNorms.RootOfUnityAverages.TorsionPoints2

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.E
open Matrix Complex PureShimura.L Metric Finset
open W (IsStarProjectionCondition TrdegOverCondition_2 matrixInProof_6 SecNilIsNilpotentSecData idealMvPolynomial_8 subgroupRingAut idealEqLog)
open AutomorphicForms (StarCastGtCondition cardEqT kroneckerMapEqTrace)
variable {D₁ D : Dt} {g : Matrix (Fin D.n) (Fin D₁.n) ℝ} {g' : Matrix (Fin D₁.n) (Fin D.n) ℝ} {t P : FlipCondition D₁.n ℝ} {j : ℕ}
theorem mulIdentity_524 {m n : ℕ} (e : m = n) {g : Matrix (Fin n) (Fin m) ℝ} (r : g.rank = m) :
    ∃ g' : Matrix (Fin m) (Fin n) ℝ, g * g' = 1 ∧ g' * g = 1 := by
  subst e
  obtain ⟨u, rfl⟩ := mulVec_injective_iff_isUnit.1 (injectiveMulVec_4 g r)
  exact ⟨_, u.mul_inv, u.inv_mul⟩
theorem valuationBound {d : ℕ} {G : (Fin d → ℂ) → ℂ} (h : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ} (tendstoGtAtTop : 0 < r) (r1 : r < 1) : ∃ ζ : ℂ, ‖ζ‖ = r ∧
    ‖G 0‖ ^ Fintype.card (Fin d × Fin 4) ≤ ∏ p : Fin d × Fin 4, ‖G (Pi.single p.1 (I ^ p.2.1 * ζ))‖ := by
  obtain ⟨ζ, m, k⟩ := exists_mem_frontier_isMaxOn_norm (f := fun ζ : ℂ => ∏ p : Fin d × Fin 4, G (Pi.single p.1 (I ^ p.2.1 * ζ)))
    isBounded_ball ⟨0, mem_ball_self tendstoGtAtTop⟩ (DifferentiableOn.diffContOnCl_ball (U := ball 0 1) (.fun_finset_prod fun p _ => h.comp
      ((ContinuousLinearMap.single ℂ (fun _ => ℂ) p.1).differentiable.comp (differentiable_id.const_mul _)).differentiableOn
        fun ζ m => by simpa [Pi.norm_single] using m) (closedBall_subset_ball r1))
  rw [frontier_ball _ tendstoGtAtTop.ne'] at m
  exact ⟨ζ, mem_sphere_zero_iff_norm.1 m, by simpa [norm_prod] using k (subset_closure (mem_ball_self tendstoGtAtTop))⟩
theorem injectiveMulVec_3 (s : IsStarProjectionCondition D) {ω : FlipCondition D.n ℝ} (c : ∀ x, ω * ad D.L ℝ x = ad D.L ℝ x * ω) {v} (v0 : v ≠ 0) (e : ω *ᵥ isAdicCompleteIdeal v = 0) : ω = 0 := by
  have := (s.2 (LinearMap.ker (ω.mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ ℝ).compLeft _)) fun x y (m : ω *ᵥ isAdicCompleteIdeal y = 0) =>
    show ω *ᵥ isAdicCompleteIdeal _ = 0 by
      rw [show isAdicCompleteIdeal (ad D.L ℚ x *ᵥ y) = ad D.L ℝ (isAdicCompleteIdeal x) *ᵥ isAdicCompleteIdeal y from funext fun i => by simp [isAdicCompleteIdeal, ad, mulVec, dotProduct, Matrix.sum_apply],
        mulVec_mulVec, c, ← mulVec_mulVec, m, mulVec_zero]).resolve_left fun z => v0 (z.le e)
  ext a b
  have k : ω *ᵥ isAdicCompleteIdeal (Pi.single b 1) = 0 := this.ge Submodule.mem_top
  rw [show isAdicCompleteIdeal (Pi.single b 1) = Pi.single b 1 from funext fun i => by by_cases o : i = b <;> simp [isAdicCompleteIdeal, o], mulVec_single_one] at k
  exact congrFun k a
theorem matrixEqExp (gp : IsHomogeneousAevalCondition) (hI : IsAlgebraicInlIdentityCondition D₁ t D₁.y₀) (pc : ∀ x, P * ad D₁.L ℝ x = ad D₁.L ℝ x * P) {y} (m : y ∈ subgroupRingAut D₁ t) :
    ∃ h, idealMvPolynomial_8 D₁ D₁ h ∧ IsUnit h ∧ h *ᵥ D₁.y₀ = y ∧ P * h = h * P ∧ ∀ x ∈ subgroupRingAut D₁ t, h *ᵥ x ∈ subgroupRingAut D₁ t := by
  obtain ⟨v, -, e, f⟩ := ((gp D₁).2.2.2.2 _ hI.2.2.2).2.2.1 y m.1
  have a := ((gp D₁).2.2.1 _ ((gp D₁).2.1 v)).1
  have u := (isUnit_iff_isUnit_det _).2 a.1.1
  have c : Commute t (ad D₁.L ℝ v) := (hI.1.1.2 v).trans (by rw [f t hI.1 m.2 hI.2.2.1])
  exact ⟨_, ⟨(rank_of_isUnit _ u).trans (Fintype.card_fin _), rfl, a.1.2, e ▸ m.1⟩, u, e.symm, Commute.exp_right (pc v),
    fun x k => ⟨a.2 x k.1, by rw [mulVec_mulVec, c.exp_right.eq, ← mulVec_mulVec, k.2]⟩⟩
section
variable (a : idealMvPolynomial_8 D₁ D g) (i : g * g' = 1) (i' : g' * g = 1)
include a i
theorem mulIdentity_1312 (x) : ad D.L ℝ (g *ᵥ x) = g * ad D₁.L ℝ x * g' := by rw [a.2.2.1, Matrix.mul_assoc, i, mul_one]
omit a in
theorem mulIdentity_700 (Q : FlipCondition D.n ℝ) (B : Matrix (Fin D.n) (Fin j) ℝ) : (g' * B)ᵀ * (gᵀ * Q * g) * (g' * B) = Bᵀ * Q * B := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, ← Matrix.mul_assoc g, Matrix.mul_assoc _ g, i,
    Matrix.one_mul, Matrix.mul_one]
include i'
theorem mulIdentity_1020 : gᵀ * isKillingDistinct D.L ℝ * g = isKillingDistinct D₁.L ℝ := mvPolynomialIdentity_4 fun u v => by
  rw [← mulIdentity_605, traceIdentity, traceIdentity, mulIdentity_1312 a i v, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← a.2.2.1, trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, i', one_mul]
theorem mulIdentity_779 (x) : gᵀ * D.summableGtExp (g *ᵥ x) * g = D₁.summableGtExp x := by
  rw [Dt.summableGtExp, Dt.summableGtExp, ← mulIdentity_1020 a i i', Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_add g, Matrix.smul_mul, Matrix.mul_smul, sq, sq, Matrix.mul_assoc, ← a.2.2.1,
    ← Matrix.mul_assoc (ad _ _ _), ← a.2.2.1, Matrix.mul_assoc g, Matrix.one_mul, Matrix.mul_one]
theorem subIff_2 (s : IsStarProjectionCondition D) (P0 : P ≠ 0) (pc : ∀ x, P * ad D₁.L ℝ x = ad D₁.L ℝ x * P) (w : g * P * g' ∈ Submodule.span ℝ (matrixInProof_6 '' TrdegOverCondition_2 D))
    {S : Set (FlipCondition D.n ℤ)} (hS : (Submodule.span ℚ (SubgroupZModCondition.isAlgebraicIff '' S) : Set (FlipCondition D.n ℚ)) = TrdegOverCondition_2 D) {y} {H : ℝ} (m : y ∈ D.X)
    (b : ∀ ω ∈ S, ∀ v, instValuationSubringMax D y (ω.map Int.cast *ᵥ v) ≤ H * instValuationSubringMax D y v) (k : ∀ v w, (v ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ w) ^ 2 ≤ instValuationSubringMax D y v * instValuationSubringMax D y w)
    {B : Matrix (Fin D.n) (Fin (j + 1)) ℤ} (r : (B.map (Int.cast : ℤ → ℝ)).rank = j + 1)
    (h : ∀ l, castIdentity (D.summableGtExp y) (Bᵀ l) < 1 ∧ ∀ w, castIdentity (D.summableGtExp y) w ≤ H * castIdentity (D.summableGtExp y) (Bᵀ l) → ∃ z, w = B *ᵥ z) :
    let B' := g' * B.map (Int.cast : ℤ → ℝ)
    B'.rank = j + 1 ∧ B'ᵀ * isKillingDistinct D₁.L ℝ * B' = 0 ∧ (∃ A : FlipCondition (j + 1) ℝ, P * B' = B' * A) ∧ P * B' ≠ 0 := by
  have c : ∀ l, (B.map (Int.cast : ℤ → ℝ))ᵀ l = isAdicCompleteIdeal (zeroLocusGt (Bᵀ l)) := fun l => funext fun _ => (Rat.cast_intCast _).symm
  have e : P * g' = g' * (g * P * g') := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, i', one_mul]
  refine ⟨(rank_le_width _).antisymm ?_, ?_, ?_, fun z => P0 ?_⟩
  · have := rank_mul_le_right g (g' * B.map (Int.cast : ℤ → ℝ))
    rwa [← Matrix.mul_assoc, i, Matrix.one_mul, r] at this
  · rw [← mulIdentity_1020 a i i', mulIdentity_700 i]
    ext l l'
    have := (k _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (valueNonneg_134 D m _) (h l).1 (h l').1.le)
    refine (dotProduct_mulVec ((B.map Int.cast)ᵀ l) (isKillingDistinct D.L ℝ) ((B.map Int.cast)ᵀ l')).symm.trans ?_
    rw [c, c]
    rw [show isAdicCompleteIdeal (zeroLocusGt (Bᵀ l)) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ isAdicCompleteIdeal (zeroLocusGt (Bᵀ l')) = (Bᵀ l ⬝ᵥ isKillingDistinct D.L ℤ *ᵥ Bᵀ l' : ℤ) by
      simp [isAdicCompleteIdeal, zeroLocusGt, dotProduct, mulVec, isKillingDistinct]] at this ⊢
    exact Int.cast_eq_zero.2 (Int.abs_lt_one_iff.1 ((sq_lt_one_iff_abs_lt_one _).1 (by exact_mod_cast this)))
  · let V := (LinearMap.range (mulLeftLinearMap (Fin (j + 1)) ℝ (B.map (Int.cast : ℤ → ℝ)))).comap
      (mulRightLinearMap (Fin D.n) ℝ (B.map (Int.cast : ℤ → ℝ)))
    have : Submodule.span ℚ (SubgroupZModCondition.isAlgebraicIff '' S) ≤ (V.restrictScalars ℚ).comap (Algebra.linearMap ℚ ℝ).mapMatrix := Submodule.span_le.2 (by
      rintro _ ⟨ω, o, rfl⟩
      choose z hz using fun l => (h l).2 (ω *ᵥ Bᵀ l) (by rw [castIdentity, cardIdentityCast]; exact b ω o _)
      refine ⟨(of z)ᵀ.map Int.cast, Matrix.ext fun l l' => ?_⟩
      simpa [mul_apply, mulVec, dotProduct, SubgroupZModCondition.isAlgebraicIff] using congrArg (fun v => ((v l : ℤ) : ℝ)) (hz l').symm)
    obtain ⟨A, hA⟩ := Submodule.span_le (p := V).2 (by rintro _ ⟨ω, o, rfl⟩; exact this (hS.ge o)) w
    exact ⟨A, by rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, Matrix.mul_assoc g']; exact congrArg _ hA.symm⟩
  have := injectiveMulVec_3 s (ω := g * P * g') (fun x => by
    rw [← one_mulVec x, ← i, ← mulVec_mulVec, mulIdentity_1312 a i]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc g' g, i', Matrix.one_mul]
    rw [← Matrix.mul_assoc P, pc, Matrix.mul_assoc]) (v := zeroLocusGt (Bᵀ 0)) (fun o => one_ne_zero ((Pi.single_eq_same _ _).symm.trans (congrFun
      (injectiveMulVec_4 _ r (a₁ := Pi.single 0 1) (a₂ := 0) (by
        rw [mulVec_single_one, mulVec_zero]; exact (c 0).trans (o ▸ funext fun _ => Rat.cast_zero))) 0))) (by
    rw [← c, show _ *ᵥ _ = (g * P * g' * B.map (Int.cast : ℤ → ℝ))ᵀ 0 from rfl, Matrix.mul_assoc, Matrix.mul_assoc, z, Matrix.mul_zero]
    rfl)
  rw [← mul_one P, ← i', ← Matrix.mul_assoc, e, this, Matrix.mul_zero, Matrix.zero_mul]
end
theorem mulEqZero : NhdsCondition := fun tr normLeR gp nu uniformPoints_6 lamBinEntropy isMaximalIffAlgebraMap zeroLocusGt D₁ t P aevalMemSubmodule tt ty hW P0 PP pc => by
  have hI : IsAlgebraicInlIdentityCondition D₁ t D₁.y₀ := ⟨aevalMemSubmodule, tt, ty, mem_connectedComponentIn D₁.mem⟩
  obtain ⟨c₁, -, nu⟩ := nu D₁.n
  obtain ⟨c₂, -, uniformPoints_6⟩ := uniformPoints_6 D₁.n
  obtain ⟨d, -, -, β, χ, ch⟩ := uniformPoints_6 D₁ le_rfl t _ hI
  obtain ⟨r, s, specCommRingCat_9, tendstoGtAtTop, r1, s0, hValuePos_3, addBound_2⟩ := isMaximalIffAlgebraMap D₁ t P hI hW PP pc c₂ d β χ ch
  obtain ⟨η, hOneBound_26, hNormEqBy, hValuePos_3⟩ : ∃ η ≤ specCommRingCat_9, η ≤ 1 ∧ 0 < η := ⟨_, min_le_left _ _, min_le_right _ _, lt_min hValuePos_3 one_pos⟩
  obtain ⟨c₃, zeroLocusGt⟩ := zeroLocusGt D₁.n
  have T1 : (1 : ℝ) ≤ 2 ^ c₁ := one_le_pow₀ one_le_two
  choose K K1 lt using fun n => weierstrassPIdentity lamBinEntropy n s0 hValuePos_3 hNormEqBy T1
  choose m hm using fun n => coeffGtLePow lamBinEntropy n s0
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (K D₁.n) one_lt_two
  obtain ⟨C, hC⟩ := pow_unbounded_of_one_lt (2 * 2 ^ c₁ : ℝ) (Real.one_lt_exp_iff.2 (half_pos hValuePos_3))
  obtain ⟨c, hc⟩ : ∃ c, c = (a + c₃) * (D₁.n + 1) + m D₁.n * C * 2 := ⟨_, rfl⟩
  refine ⟨c, fun D g X Z k f sD relIndexNeZero w dt mvPolynomialInProof hf b x hMem_32 polynomialMvPolynomial => ?_⟩
  rw [relIndexNeZero.2.1] at ha hc
  obtain ⟨-, S, hS, smImpl⟩ := zeroLocusGt D X relIndexNeZero.2.1.ge sD dt
  have logLeSubmodule : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  have H1 : (1 : ℝ) ≤ (X + 2) ^ c₃ := one_le_pow₀ (by linarith)
  have submonoidInProof := one_le_mul_of_one_le_of_one_le (K1 D.n) H1
  have mvPolynomialInl := (tr D₁ D g relIndexNeZero).1.1
  have pd := fun y (u : y ∈ subgroupRingAut D₁ t) => posDefInProof_12 D (mvPolynomialInl u.1)
  let α := fun y => coeffGt s (K D.n * (X + 2) ^ c₃) (D.summableGtExp (g *ᵥ y))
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
    have key := fun (ι : Type) [Fintype ι] Q' q l => (lt D.n _ _ ι Q' H1 (pd _ u) q l).resolve_left fun o => oneLtValuation ⟨mvPolynomialInl u.1, fun v v0 =>
      (o v v0).trans (mul_le_mul_of_nonneg_right (by
        push_cast
        exact (pow_le_pow_left₀ (by linarith) (mul_le_mul_of_nonneg_right (ha.le.trans (pow_le_pow_left₀ two_pos.le logLeSubmodule a))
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
      (hm D.n _ Z (X + Z + 2) _ (pd x hMem_32) submonoidInProof (by linarith) SubalgebraAddBoundMatrixIdentityData (by linarith) polynomialMvPolynomial.2) _).trans ?_) (n0 y))⟩
  rw [← pow_mul, ← mul_assoc]
  exact pow_le_pow_right₀ (by linarith) ((Nat.mul_le_mul_left _ (by omega : k + 1 ≤ 2 * k)).trans
    ((mul_assoc _ _ _).ge.trans (Nat.mul_le_mul_right _ (by omega))))

end PureShimura.InvariantKernel.E

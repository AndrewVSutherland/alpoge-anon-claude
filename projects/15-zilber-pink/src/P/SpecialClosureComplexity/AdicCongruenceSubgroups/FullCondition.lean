import P.SpecialClosureComplexity.AdicRootDecompositions.SubtypeEqIdeal
import P.SpecialClosureComplexity.AdicRootDecompositions.FullCondition

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.DivisorsSubsetOfDvdCardDivisorsLeTheory
open Matrix Finset DivisorsPrimePowOneMemDivisorsTheory ProdFilterNotMulProdFilterMemPrimeTheory IndexIInfLeIndexIInfNeZeroTheory ToValInvZpowTheory PureShimura.L
open InvariantKernel (matrixInProof_8 instValuationSubringMax)
open W (aevalIff_2 matrixInProof_6)
open SubgroupZModCondition (MvPolynomialIsHomogeneousCondition_2)
variable {D D' : Dt} {i : subalgebraInProof D D'} {c q c₁ C C' q₁ : ℕ} {s : EmbeddingDimAddSubgroupToOverData i c q} {τ : periodPair_4 s} (κ : SubalgebraSubgroupFactorizationData τ c₁ C C' q₁)
set_option maxHeartbeats 800000 in
theorem fullCondition_10 [PureShimuraBounds.T.Sc] (mulBoundInProof : PureShimura.AdicIndexBounds.T.aevalIdentityEqArithmeticAction) (constantCoeffEqAdd : PureShimura.AdicIndexBounds.T.MatrixEncardCondition) (sc : PureShimura.AdicIndexBounds.T.MonotoneCharZeroCondition) (lamBinEntropy : PureShimura.AdicIndexBounds.T.AnalyticOnNhdMetricCondition_2) (rankOfIsUnitIsUnit : SubsemiringDepAevalIffCondition) (ex : PtsMatrixCondition) (addGtCard : SubmoduleLamCondition_2) : PureShimura.AdicIndexBounds.T.FullCondition_2 := by
  intro c c₁
  obtain ⟨a₁, mulBoundInProof⟩ := mulBoundInProof c c₁
  obtain ⟨a₂, constantCoeffEqAdd⟩ := constantCoeffEqAdd c c₁
  obtain ⟨a₃, sc⟩ := sc c c₁
  obtain ⟨cm, lamBinEntropy⟩ := lamBinEntropy (c₁ + 1)
  refine ⟨a₁ + a₂ + a₃, fun C C' hC => ?_⟩
  obtain ⟨isNonarchimedeanFactorial, mulBoundInProof⟩ := mulBoundInProof C C' (by omega)
  obtain ⟨cardFactorial, constantCoeffEqAdd⟩ := constantCoeffEqAdd C C' (by omega)
  obtain ⟨toSubringInProof, sc⟩ := sc C C' (by omega)
  obtain ⟨e₁, h₁⟩ : ∃ x, x = 1 + (C' + 2) + 1 := ⟨_, rfl⟩
  have hRelativeInequalityAtIdentity_3 := PureShimuraBounds.T.RelativeInequalityAt.differentiableOnGtEval h₁.le
  refine ⟨(e₁ + cm + 1) * isNonarchimedeanFactorial + (e₁ * toSubringInProof + 1 + 1 + 1 + 1) * cm + ((1 + ((C' + 2) * 2 + 4)) * cardFactorial + 0 + 1),
    fun D D' i q s τ q₁ κ hf E Z r R R' r1 ⟨r2, addBound⟩ factorialBound hZImpl hr g hg => ?_⟩
  replace mulBoundInProof := mulBoundInProof D D' i q s τ q₁ κ hf
  replace lamBinEntropy := lamBinEntropy κ.D₁ (by have := κ.num.2.1; omega)
  obtain ⟨-, -, -, pp, hMulEqSubEqZero, -, -, -, ⟨inlInr_2, -⟩, -⟩ := s.hy
  have q0 := κ.b.toAffinePoint.2.1
  have M0 := κ.g.pos.2.1
  have subalgebraInProof_4 : 0 < E := let ⟨_, _, h, _⟩ := hg 0; (pow_pos pp.pos _).trans_le h
  have Vright : 2 ≤ q₁ + E := by omega
  obtain ⟨P, hP⟩ : ∃ x, x = i.p ^ Nat.log i.p E * i.p' ^ Nat.log i.p' E := ⟨_, rfl⟩
  have P0 : 0 < P := hP ▸ mul_pos (pow_pos pp.pos _) (pow_pos hMulEqSubEqZero.pos _)
  have b₂ : q₁ ^ C' * P ≤ (q₁ + E) ^ (C' + 2) := by
    rw [pow_add, hP, sq]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.mul_le_mul ((Nat.pow_log_le_self _ subalgebraInProof_4.ne').trans (by omega))
      ((Nat.pow_log_le_self _ subalgebraInProof_4.ne').trans (by omega)))
  have b₁ : q₁ ≤ (q₁ + E) ^ 1 := by rw [pow_one]; omega
  have b₃ := h₁ ▸ addLePow_3 Vright b₁ b₂
  choose g₁ g1 g2 continuousLinearMapInProof using fun a : subalgebraInProof_2 κ.D₁.n => let ⟨x, y, hx, hy, h, d, e⟩ := hg (a⁻¹.1 * idealEqTop ℚ κ.b.ι)
    existsDetNatAbs κ rankOfIsUnitIsUnit ex h (castMulMulComm d ((mul_dvd_mul (pow_dvd_pow _ (Nat.le_log_of_pow_le pp.one_lt hx))
      (pow_dvd_pow _ (Nat.le_log_of_pow_le hMulEqSubEqZero.one_lt hy))).trans hP.symm.dvd) P0) e fun l h => ((Nat.Prime.dvd_mul l.2).1 (hP ▸ h)).elim
        (fun h => (l.2.dvd_of_dvd_pow h).mul_right _) fun h => (l.2.dvd_of_dvd_pow h).mul_left _
  obtain ⟨A, hA⟩ : ∃ A : subalgebraInProof_2 κ.D₁.n → memPts κ.D₁.n → subalgebraInProof_2 κ.D₁.n, ∀ a γ, A a γ = (g₁ a)⁻¹ * a * existsIsUnitFactorial γ := ⟨_, fun _ _ => rfl⟩
  have lv := fun γ (m : γ ∈ κ.g.Γ) => (((rankOfIsUnitIsUnit κ.D₁).2.1 3 _ three_pos).2 dvd_rfl).1 ⟨γ, m.1, rfl⟩
  have subringInProof_12 : ∀ a ∈ R', ∀ γ ∈ κ.g.Γ, A a γ ∈ Q κ.D₁ := fun a m γ k => hA a γ ▸ mul_mem (mul_mem (inv_mem (g1 a)) (r2 m).1) (lv γ k).1
  have Ab : ∀ a ∈ R', ∀ γ ∈ κ.g.Γ, ∀ l : PrImpl, Bd (subIffIdeal l) ‖((P * κ.M : ℕ) : ℚ_[l])‖⁻¹ (existsCastSubmatrix l (A a γ)) := fun a m γ k l => by
    rw [hA, map_mul, map_mul, map_inv, Nat.cast_mul, norm_mul, mul_inv, ← mul_one (_ * _ : ℝ)]
    exact cardInProof_3 (cardInProof_3 ⟨(continuousLinearMapInProof a l).1.2, (continuousLinearMapInProof a l).1.1⟩ (((rankOfIsUnitIsUnit _).2.1 _ a M0).1.2 ((addGtCard _ _ _ _ κ.g).2.1 a (r2 m)) l) (by positivity)
      (by positivity)) ((mvPolynomialIffMatrix_2 (norm_nonneg _)).1 ((lv γ k).2 l)).2.1 (by positivity) one_pos.le
  have hInrIdentity_28 : ∀ a ∈ R', ∀ γ ∈ κ.g.Γ, ∀ l : PrImpl, ¬ l.1 ∣ i.p * i.p' → (existsCastSubmatrix l a)⁻¹ * existsCastSubmatrix l (A a γ) ∈ κ.g.K' l := fun a m γ k l o => by
    obtain ⟨x, x1, x2Impl⟩ := (r2 m).2 l
    simpa [hA, mul_assoc] using mul_mem (mul_mem (mul_mem (inv_mem x2Impl) (logBound_15 κ.g l x1 (inv_mem ((continuousLinearMapInProof a l).2 o)))) x2Impl)
      (show existsCastSubmatrix l (existsIsUnitFactorial γ) ∈ _ from Subgroup.mem_iInf.1 k.2 l)
  have hPowEqLeMulOfPosRight_2 : ∀ a ∈ R', ∀ γ ∈ κ.g.Γ, κ.subringInProof_7 (q₁ ^ C' * P) (A a γ) := fun a m γ k => ⟨subringInProof_12 a m γ k, by positivity, fun l => ⟨fun o =>
    xLePow (Ab a m γ k l) (by
      rw [Nat.cast_mul, Nat.cast_mul, norm_mul, norm_mul, mul_inv, mul_inv, mul_comm, idealEqLog l M0, Nat.cast_pow, norm_pow, idealEqLog l q0,
        inv_pow, inv_inv, inv_inv, ← pow_mul']
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (expLeY l).le (factorizationBound κ o)) (by positivity)), fun o =>
    let ⟨x, x1, x2Impl⟩ := (r2 m).2 l; ⟨x, x1, by simpa [mul_assoc] using mul_mem x2Impl (hInrIdentity_28 a m γ k l (τ.pl l o).1)⟩⟩⟩
  have oneMemPow := one_mem κ.g.Γ
  have pa : ∀ a ∈ R', ∀ a' ∈ R', ∀ γ ∈ κ.g.Γ, mvPowerSeriesDvdDiagonal κ.D₁ κ.x' (A a γ * (A a' 1)⁻¹) ≤ cm → κ.Pa (A a γ * (A a' 1)⁻¹).1 :=
    fun a m a' m' γ k h => mulBoundInProof _ cm _ _ (hPowEqLeMulOfPosRight_2 a m γ k) (hPowEqLeMulOfPosRight_2 a' m' 1 oneMemPow) h (((derivIdealSheafIterate_pow_le (addLePow_3 Vright b₃ (addBound_15 Vright cm)) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))).trans_lt factorialBound)
  have minInProof : κ.x' ∈ κ.D₁.X := κ.b.toAffinePoint.2.2.1.2.2.2.1 _ s.rtImpl.2.1.pt.1.1
  have hom := fun a (m : a ∈ Q κ.D₁) => (((rankOfIsUnitIsUnit _).1 a m.1).2.1.1 m).2.2
  have smImpl : ∀ (Y : ℕ) (x : ℝ), Y ≤ Z → Z * x < 1 → Y * x < 1 := fun Y x h k => (le_total 0 x).elim (fun p =>
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) p).trans_lt k) fun p => (mul_nonpos_of_nonneg_of_nonpos Y.cast_nonneg p).trans_lt one_pos
  have nb : ∀ a ∈ R', ∀ a' ∈ R', ∀ γ ∈ κ.g.Γ, Z * instValuationSubringMax _ (aevalIff_2 (A a 1)⁻¹.1 κ.x') (arithmeticAction γ (aevalIff_2 (A a' 1)⁻¹.1 κ.x') - aevalIff_2 (A a 1)⁻¹.1 κ.x') < 1 →
      ∀ j ≤ c₁ + 1, mvPowerSeriesDvdDiagonal κ.D₁ κ.x' ((A a γ * (A a' 1)⁻¹) ^ j) ≤ cm := fun a m a' m' γ k h =>
    (lamBinEntropy _ minInProof _ (hom _ (mul_mem (subringInProof_12 a m γ k) (inv_mem (subringInProof_12 a' m' 1 oneMemPow))))).1 (by
      have := (smImpl 1 _ ((Nat.one_le_pow _ _ (by omega)).trans hZImpl) h).le
      rwa [← aevalIffIdentity_13 (subringInProof_12 a m 1 oneMemPow).1, aevalIffEqY, Nat.cast_one, one_mul, show aevalIff_2 _ (_ - _) = aevalIff_2 _ _ - aevalIff_2 _ _ from mulVec_sub _ _ _,
        aevalIffEqY, ← aevalIffEqArithmeticAction_3, ← aevalIffIdentity, ← aevalIffIdentity, ← Units.val_mul, ← Units.val_mul, show A a 1 * existsIsUnitFactorial γ = A a γ by simp [hA]] at this)
  obtain ⟨T, t1, t2, t3Impl⟩ := submoduleBound_34 R' (fun a a' => ∃ γ ∈ κ.g.Γ, mvPowerSeriesDvdDiagonal κ.D₁ κ.x' (A a γ * (A a' 1)⁻¹) ≤ cm) (fun a a' ⟨γ, k, h⟩ =>
    ⟨γ⁻¹, inv_mem k, by
      rwa [show A a' γ⁻¹ * (A a 1)⁻¹ = (A a γ * (A a' 1)⁻¹)⁻¹ by simp [hA, mul_assoc], mvPowerSeriesDvdDiagonal, inv_inv, mul_assoc (_ * _), trace_mul_comm,
        ← mul_assoc]⟩) (Δ := (2 * (P * κ.M * (P * κ.M)).divisors.card) ^ cardFactorial) fun a' m' T spanInsert h => by
    choose! γ gcdInProof_2 gcdInProof_3 using h
    refine Nat.cast_le.1 ((Set.encard_coe_eq_coe_finsetCard T).ge.trans ((constantCoeffEqAdd D D' i q s τ q₁ κ _ (by positivity)).trans'
      (Set.encard_le_encard_of_injOn
      (f := fun a => matrixInProof_8 (A a (γ a) * (A a' 1)⁻¹)⁻¹.1 * κ.b.J * i.e) (fun a m => ⟨_, mul_mem (subringInProof_12 a (spanInsert m) _ (gcdInProof_2 a m))
        (inv_mem (subringInProof_12 a' m' 1 oneMemPow)), ((rankOfIsUnitIsUnit _).2.1 _ _ (by positivity)).1.1 fun l => ?_, pa a (spanInsert m) a' m' _ (gcdInProof_2 a m) (gcdInProof_3 a m), rfl⟩)
      fun a m b k e => addBound a (spanInsert m) b (spanInsert k) fun l hl => ?_)))
    · rw [map_mul, map_inv, Nat.cast_mul, norm_mul, mul_inv]
      exact cardInProof_3 (Ab a (spanInsert m) _ (gcdInProof_2 a m) l) ⟨(Ab a' m' 1 oneMemPow l).2, (Ab a' m' 1 oneMemPow l).1⟩ (by positivity) (by positivity)
    have o : ¬ l.1 ∣ i.p * i.p' := fun o => l.2.ne_one (Nat.eq_one_of_dvd_coprimes κ.num.2.2.2.1 ((κ.g.pos.2.2.2 l).1 hl) o)
    refine ⟨existsCastSubmatrix l (A b (γ b) * (A a (γ a))⁻¹), ((rankOfIsUnitIsUnit _).1 _ (mul_mem (subringInProof_12 b (spanInsert k) _ (gcdInProof_2 b k)) (inv_mem (subringInProof_12 a (spanInsert m) _ (gcdInProof_2 a m)))).1).1 l,
      mulIdentity_802 κ ?_ l, (κ.g.lo l).subMembership.1 (by
        simpa [mul_assoc] using mul_mem (hInrIdentity_28 b (spanInsert k) _ (gcdInProof_2 b k) l o) (inv_mem (hInrIdentity_28 a (spanInsert m) _ (gcdInProof_2 a m) l o)))⟩
    have := congrArg (matrixInProof_8 (A b (γ b) * (A a' 1)⁻¹).1 * ·) e
    simp only [← Matrix.mul_assoc, ← ofRealIdentity_7, ← Units.val_mul, mul_inv_cancel, Units.val_one, matrixEqOne_20, Matrix.one_mul] at this
    rwa [_root_.mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel_right] at this
  have eq : ∀ a ∈ T, ∀ a' ∈ T, ∀ γ ∈ κ.g.Γ, _ → a = a' := fun a m a' m' γ k h =>
    t3Impl a m a' m' ⟨γ, k, pow_one (A a γ * _) ▸ nb a (t1 m) a' (t1 m') γ k h 1 (by omega)⟩
  classical
  refine ⟨T.image fun a => aevalIff_2 (A a 1)⁻¹.1 κ.x', ?_, forall_mem_image.2 fun a m => ⟨(hom _ (inv_mem (subringInProof_12 a (t1 m) 1 oneMemPow))).2 _ minInProof,
    forall_mem_image.2 fun a' m' γ k h => ?_⟩, forall_mem_image.2 fun a m => ⟨_, mem_image_of_mem _ (r1 (t1 m)), by
      rw [Matrix.mul_assoc, ← g2, ← Matrix.mul_assoc, aevalIffIdentity, ← Units.val_mul, hA]; simp [SubalgebraSubgroupFactorizationData.x']⟩⟩
  · rw [card_image_of_injOn fun a m a' m' e => eq a m a' m' 1 oneMemPow (by
      rw [show aevalIff_2 (A a' 1)⁻¹.1 κ.x' = _ from e.symm]; simp [arithmeticAction, instValuationSubringMax])]
    have powerSeries : 0 < i.N.divisors.card := card_pos.2 ⟨1, Nat.one_mem_divisors.2 inlInr_2.ne'⟩
    have u1 := Nat.le_mul_of_pos_right (q₁ + E) powerSeries
    have primrecGtUnpair := Vright.trans u1
    refine Nat.le_of_mul_le_mul_right (hr.trans (t2.trans (Nat.mul_le_mul_left _ ((addLePow_3 primrecGtUnpair (derivIdealSheafIterate_pow_le (a := 1 + ((C' + 2) * 2 + 4)) ?_ _)
      (pow_zero _).ge).trans (Nat.pow_le_pow_right (by omega) (by omega)))))) (by positivity)
    have natDegreeBound := mul_dvd_mul_left P (κ.num.2.2.2.2.trans (mul_dvd_mul_left _ (pow_dvd_pow_of_dvd
      (prodMemAsIdeal _ _ fun l m => (τ.pl l m).2.2.1) 2)))
    have := divisorsBound i.N i.N
    rw [pow_add, pow_one, pow_add]
    refine Nat.mul_le_mul primrecGtUnpair ((card_le_card (Nat.divisors_subset_of_dvd (n := (q₁ ^ C' * P) ^ 2 * (i.N * i.N * (i.N * i.N)))
      (by positivity) ((mul_dvd_mul natDegreeBound natDegreeBound).trans (dvd_of_eq (by ring))))).trans ((divisorsBound _ _).trans (Nat.mul_le_mul
        ((Nat.card_divisors_le_self _).trans (derivIdealSheafIterate_pow_le (b₂.trans (Nat.pow_le_pow_left u1 _)) 2)) ((divisorsBound _ _).trans
          ((Nat.mul_le_mul this this).trans (le_trans (le_of_eq (by ring))
            (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by omega)) 4)))))))
  obtain rfl := eq a m a' m' γ k h
  have aQ := subringInProof_12 a (t1 m) 1 oneMemPow
  obtain ⟨v, v1, v2, v3, gLePow⟩ := (lamBinEntropy (aevalIff_2 (A a 1)⁻¹.1 κ.x') ((hom _ (inv_mem aQ)).2 _ minInProof) _ (hom _ (lv γ k).1)).2 ((q₁ + q₁ ^ C' * P) ^ toSubringInProof) ⟨γ, k.1, rfl⟩ (by
    rw [aevalIffEqArithmeticAction_3]
    exact_mod_cast smImpl _ _ (((derivIdealSheafIterate_pow_le (addLePow_3 Vright (addLePow_3 Vright (derivIdealSheafIterate_pow_le b₃ toSubringInProof) ((Nat.le_of_dvd q0 (Int.natAbs_dvd_natAbs.2
      κ.b.toAffinePoint.2.2.2.1)).trans b₁)) (Vright.trans_eq (pow_one _).symm)) cm).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans hZImpl) h)
  have ae := MvPolynomialIsHomogeneousCondition.singleIdentity_3 (show MvPolynomialIsHomogeneousCondition κ.D₁.L (A a 1).1 from aQ.1.1.1) (A a 1).mul_inv (zeroLocusGt v)
  refine ⟨Units.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) ((congrArg Units.val (gLePow (sc D D' i q s τ q₁ κ _ _ v _
    (hPowEqLeMulOfPosRight_2 a (t1 m) 1 oneMemPow) rfl (v1.imp fun j e => by rw [ae, Units.conj_pow, e, mul_zero, zero_mul]) ?_ (by
      rw [← aevalIffIdentity_13 aQ.1, aevalIffEqY] at v3
      rw [← matrixIdentity_8]; exact_mod_cast v3)))).trans (Matrix.map_one _ Int.cast_zero Int.cast_one).symm)), rfl⟩
  rw [ae]
  refine Submodule.span_induction (p := fun X _ => κ.Pa ((A a 1).1 * X * (A a 1)⁻¹.1)) ?_ (fun j _ b _ => by simp [matrixInProof_8])
    (fun X Y _ _ p p' j o b u => ?_) (fun z X _ p j o b u => ?_) v2
  · rintro _ ⟨j, hj, rfl⟩
    have e : A a (γ ^ j) = A a 1 * existsIsUnitFactorial γ ^ j := by simp [hA]
    have := pa a (t1 m) a (t1 m) _ (pow_mem k j) (by
      rw [e, ← conj_pow, show A a 1 * existsIsUnitFactorial γ = A a γ by simp [hA]]; exact nb a (t1 m) a (t1 m) γ k h j hj)
    rwa [e] at this
  · rw [mul_add, add_mul, show matrixInProof_8 (_ + _) = matrixInProof_8 _ + matrixInProof_8 _ from Matrix.map_add _ Rat.cast_add _ _, Matrix.mul_add, Matrix.add_mul,
      add_mulVec, p j o b u, p' j o b u, add_zero]
  · rw [mul_smul_comm, smul_mul_assoc, show matrixInProof_8 (z • _) = (z : ℂ) • matrixInProof_8 _ from ext fun _ _ => Rat.cast_mul _ _, Matrix.mul_smul,
      Matrix.smul_mul, smul_mulVec, p j o b u, smul_zero]
end PureShimura.AdicIndexBounds.DivisorsSubsetOfDvdCardDivisorsLeTheory

import P.PureShimuraVarieties.PolydiscPointCounting.Monotone
import P.PureShimuraBounds.ZariskiClosureBounds.Range
import P.PureShimuraVarieties.PolydiscPointCounting.MvPolynomialIsHomogeneousCondition
import P.SiegelModularVarieties.SiegelComplexStructures.SliceLie

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolydiscPointCounting.ExistsLtCardFiberOfNsmulLtCardOfTheory
open Matrix PureShimura PureShimura.L PureShimura.Dt Filter
open AppendBijTheory (submoduleInProof_502 impSubmodule mulLeMulOfNonnegRightCastLe_4 pderivDivisibilityBound cardIff)
open SiegelModularVarieties (existsNeZeroInjective matrixInProof_33)
open AckLeAckLtAckRightTheory renaming finrankEqSubmodule → q

section
variable {n x : ℕ} {M N Y : FlipCondition n ℤ} (l : n ≤ x)
include l
theorem vandermondeGtDet (h : ∀ i j, |M i j| ≤ x) : |M.det| ≤ (q (q x) : ℕ) := by
  refine (det_le (abv := AbsoluteValue.abs) h).trans ?_
  rw [Fintype.card_fin, nsmul_eq_mul]
  exact_mod_cast AckLeAckLtAckRightTheory.mulLeMax ((Nat.factorial_le l).trans (AckLeAckLtAckRightTheory.isUnitFactorial x)) (AckLeAckLtAckRightTheory.derivIdealSheafIterate_pow_le (by omega) (by omega))
theorem matrixIdentity_5 (u : ∀ i j, |M i j| ≤ x) (v : ∀ i j, |N i j| ≤ x) (i j) : |(M * N) i j| ≤ (q (q x) : ℕ) :=
  (AppendBijTheory.mulLeMax u v i j).trans (Nat.cast_le.2 (AckLeAckLtAckRightTheory.mulLeMax (l.trans (AckLeAckLtAckRightTheory.bLePow_2 x)) (AckLeAckLtAckRightTheory.mulLeMax le_rfl le_rfl)))
theorem addBound_2 : (2 * x + 1) ^ (n * n) ≤ q (q x) := AckLeAckLtAckRightTheory.derivIdealSheafIterate_pow_le (by nlinarith [AckLeAckLtAckRightTheory.idealLeValuationBound x]) ((AckLeAckLtAckRightTheory.mulLeMax l l).trans (by omega))
theorem on (i j) : |(1 : FlipCondition n ℤ) i j| ≤ x := by
  have := i.pos
  rw [one_apply]
  split_ifs <;> simp <;> omega
theorem bindEqAdd (e : Y * N = M) (d : N.det ≠ 0) (u : ∀ i j, |M i j| ≤ x) (v : ∀ i j, |N i j| ≤ x) (i j) : |Y i j| ≤ (q^[4] x : ℕ) := by
  have a : ∀ i j, |N.adjugate i j| ≤ (q (q x) : ℕ) := fun i j => by
    rw [adjugate_apply]
    refine vandermondeGtDet l fun r s => ?_
    rw [updateRow_apply]
    split_ifs
    · simpa only [one_apply, Pi.single_apply] using on l s i
    · exact v r s
  have := matrixIdentity_5 (l.trans (AckLeAckLtAckRightTheory.xLePow_2 2 x)) (fun i j => (u i j).trans (Nat.cast_le.2 (AckLeAckLtAckRightTheory.xLePow_2 2 x))) a i j
  rw [← e, mul_assoc, mul_adjugate, Matrix.mul_smul, mul_one, Matrix.smul_apply, smul_eq_mul, abs_mul] at this
  exact (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs d)).trans this
end

variable {D : Dt} {γ : memPts D.n}
theorem bkImpl (γ : memPts D.n) (y) : arithmeticAction γ⁻¹ (arithmeticAction γ y) = y := by rw [← TorCondition.arithmeticActionIdentity, inv_mul_cancel, TorCondition.arithmeticActionEqEval]
theorem inj (γ : memPts D.n) : Function.Injective (arithmeticAction γ) := Function.LeftInverse.injective (bkImpl γ)
theorem small (sg : LinearMapRangeCondition) {R : ℕ} {P y} (b : ContainsSpecialLinearImpl R) (n : D.n ≤ R) (p : subringMvPolynomial R P) (a : ArithmeticActionCondition_2 D.L D.y₀ γ) (h : D.KillingFormToSubmoduleCondition P (1 / R) y)
    (k : subringInProof_35 R (arithmeticAction γ y)) : subringMvPolynomial (q^[10] (A 2 R)) γ := by
  obtain ⟨-, P₀, d, s, χ', w'⟩ := k
  obtain ⟨-, χ, w⟩ := PureShimuraBounds.F.NcardLeNcardElimNoneTheory.polynomialIdentityEqRes a h
  have un : ∀ g : memPts D.n, |g.1.det| = 1 := fun g => Int.isUnit_iff_abs_eq.1 (isUnits_det_units g)
  obtain ⟨U, hU⟩ : ∃ U, U = (γ * P)⁻¹.1 * P₀ := ⟨_, rfl⟩
  have e : (γ * P).1 * U = P₀ := by rw [hU, ← mul_assoc, Units.mul_inv, one_mul]
  have logDetGt : |U.det| = |P₀.det| := by rw [hU, det_mul, abs_mul, un, one_mul]
  have r : R ≤ A 1 R := ValInvImpTheory.powIdentity_2 le_rfl
  have r2 : R ≤ A 2 R := ValInvImpTheory.powIdentity_2 le_rfl
  have c : 1 / (A 1 R : ℝ) ≤ 1 / R := one_div_le_one_div_of_le (Nat.cast_pos.2 (lt_of_lt_of_le (by decide) b)) (Nat.cast_le.2 r)
  have u := sg _ (A 1 R) _ U χ χ' (b.trans r) (n.trans r) (abs_ne_zero.1 (logDetGt ▸ abs_ne_zero.2 d))
    (logDetGt ▸ (vandermondeGtDet n s).trans (Nat.cast_le.2 (AckLeAckLtAckRightTheory.powBoundUnfold (k := 2) b))) (submoduleInProof_502 w c) (by
      have : matrixInProof_33 P₀ = idealIdentity ℝ (γ * P) * matrixInProof_33 U := e ▸ Matrix.map_mul (f := Int.castRingHom ℝ)
      rw [this, transpose_mul] at w'
      simpa only [mul_assoc] using submoduleInProof_502 w' c)
  rw [ValInvImpTheory.addIdentity_4] at u
  have n2Impl := n.trans r2
  have i := bindEqAdd (Y := γ⁻¹.1) (n2Impl.trans (AckLeAckLtAckRightTheory.xLePow_2 2 _)) (by rw [← e, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]) d
    (matrixIdentity_5 n2Impl (fun i j => (p i j).1.trans (Nat.cast_le.2 r2)) u) fun i j => (s i j).trans (Nat.cast_le.2 (r2.trans (AckLeAckLtAckRightTheory.xLePow_2 2 _)))
  have toNNRealSubmodule := n2Impl.trans (AckLeAckLtAckRightTheory.xLePow_2 6 _)
  exact fun r s => ⟨bindEqAdd toNNRealSubmodule γ.mul_inv (abs_ne_zero.1 (un _ ▸ one_ne_zero)) (on toNNRealSubmodule) i r s, (i r s).trans (Nat.cast_le.2 (AckLeAckLtAckRightTheory.xLePow_2 4 _))⟩

theorem comapBound (a : ArithmeticActionCondition_2 D.L D.y₀ γ) {v y} (h : D.DifferentiableOnIccCondition v y) : D.DifferentiableOnIccCondition (idealIdentity ℂ γ * v * idealIdentity ℂ γ⁻¹) (arithmeticAction γ y) := by
  have e : D.ofRealIdentity_2 (arithmeticAction γ y) = idealIdentity ℂ γ * D.ofRealIdentity_2 y * idealIdentity ℂ γ⁻¹ :=
    (congrArg (ad D.L ℂ) (funext fun i => by simp [comapIdentity, arithmeticAction, mulVec, dotProduct])).trans (idealIdentityIdentity_5 a (comapIdentity y))
  have m : ∀ x y, idealIdentity ℂ γ * x * idealIdentity ℂ γ⁻¹ * (idealIdentity ℂ γ * y * idealIdentity ℂ γ⁻¹) = idealIdentity ℂ γ * (x * y) * idealIdentity ℂ γ⁻¹ := fun x y => by
    simp only [mul_assoc]
    rw [← mul_assoc (idealIdentity ℂ γ⁻¹), (idealIdentityIdentity γ).2, one_mul]
  have o : ∀ x, 1 - idealIdentity ℂ γ * x * idealIdentity ℂ γ⁻¹ = idealIdentity ℂ γ * (1 - x) * idealIdentity ℂ γ⁻¹ := fun x => by rw [mul_sub, sub_mul, mul_one, (idealIdentityIdentity γ).1]
  have p : D.pm (arithmeticAction γ y) = idealIdentity ℂ γ * D.pm y * idealIdentity ℂ γ⁻¹ := by
    rw [Dt.pm, Dt.pm, e, sq, sq, m]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  have l : D.natDegreeNeEval_2 (arithmeticAction γ y) = idealIdentity ℂ γ * D.natDegreeNeEval_2 y * idealIdentity ℂ γ⁻¹ := by
    rw [Dt.natDegreeNeEval_2, Dt.natDegreeNeEval_2, e, sq, sq, m]
    simp only [mul_add, add_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc]
  exact ⟨by rw [p, o, m, m, h.1, mul_zero, zero_mul], by rw [l, o, m, m, h.2, mul_zero, zero_mul]⟩
theorem constantCoeffEqAlgebraMap (ho : mvPolynomialInProof_2.CastGtContinuousOnCondition) (a : ArithmeticActionCondition_2 D.L D.y₀ γ) {y} (h : D.MetricBallCondition y) : D.MetricBallCondition fun t => arithmeticAction γ (y t) := by
  refine ⟨fun i => ?_, fun t m => a.2.le ⟨_, h.2.1 t m, rfl⟩, h.2.2.imp fun t m => ⟨m.1, (inj γ).ne m.2⟩⟩
  obtain ⟨φ, d, e⟩ := ((ho D).2.1 (fun y => D.co D.y₀ y i) ⟨(· i), (differentiable_apply i).differentiableOn, fun _ _ => rfl⟩).2.2 γ a
  exact (d.comp (differentiableOn_pi.2 h.1) fun t m => ⟨_, h.2.1 t m, rfl⟩).congr fun t m => e _ (h.2.1 t m)
theorem finrankLeMinpoly (tb : SiegelModularVarieties.ElimPolynomialCondition) {n r : ℕ} (g g' : FlipCondition n ℂ) {w : ℂ → FlipCondition n ℂ} (h : SiegelModularVarieties.OpensDifferentiableAtToMulData (existsNeZeroInjective w)) (k : SiegelModularVarieties.MvPolynomialMetricCondition r (existsNeZeroInjective w)) :
    SiegelModularVarieties.OpensDifferentiableAtToMulData (existsNeZeroInjective fun t => g * w t * g') ∧ SiegelModularVarieties.MvPolynomialMetricCondition r (existsNeZeroInjective fun t => g * w t * g') := by
  have h' : ∀ i j, DifferentiableOn ℂ (fun t => w t i j) (Metric.ball 0 1) := fun i j => h (i, j)
  have e : ∀ t p, existsNeZeroInjective (fun t => g * w t * g') t p = ∑ j, (∑ i, g p.1 i * w t i j) * g' j p.2 := fun _ _ => rfl
  have u : SiegelModularVarieties.OpensDifferentiableAtToMulData (existsNeZeroInjective fun t => g * w t * g') := fun p => by
    simp only [e]
    exact .fun_sum fun j _ => (DifferentiableOn.fun_sum fun i _ => (h' i j).const_mul (g p.1 i)).mul_const (g' j p.2)
  refine ⟨u, (tb _ _ r _ _ h u k).2 fun p => ?_⟩
  obtain ⟨Q, a⟩ : ∃ Q, ∀ t, existsNeZeroInjective (fun t => g * w t * g') t p = MvPolynomial.eval (existsNeZeroInjective w t) Q :=
    ⟨∑ j, (∑ i, MvPolynomial.C (g p.1 i) * MvPolynomial.X (i, j)) * MvPolynomial.C (g' j p.2), fun t => by
      simp only [e, map_sum, _root_.map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      rfl⟩
  exact ⟨Polynomial.X - Polynomial.C Q, ⟨0, Metric.mem_ball_self one_pos, ((Polynomial.monic_X_sub_C Q).map _).ne_zero⟩,
    fun t _ => by rw [a]; simp⟩
theorem existsEncArr {N K Z c : ℕ} {T ε : ℝ} (u : N * K ≤ Z) (k : (1 : ℝ) ≤ K) (t : 0 ≤ T) (e : ε ≤ 1) :
    N • (c * (K * T) ^ ε) ≤ (Z * c : ℕ) * T ^ ε := by
  have w := (Real.rpow_le_rpow_of_exponent_le k e).trans_eq (Real.rpow_one _)
  rw [Real.mul_rpow (zero_le_one.trans k) t, nsmul_eq_mul, Nat.cast_mul, mul_left_comm (c : ℝ), ← mul_assoc, mul_assoc (Z : ℝ)]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left w N.cast_nonneg).trans (by exact_mod_cast u)) (by positivity)

theorem subMembershipSubtypeRange (lv : PureShimura.F.CanonicalHeightsImpl) (ho : mvPolynomialInProof_2.CastGtContinuousOnCondition) (tb : SiegelModularVarieties.ElimPolynomialCondition) (sg : LinearMapRangeCondition) : BaseConditionContainsSpecialLinear := by
  intro D M κ _ θ 𝒯 _ _ B R 𝔉 c P b n p h cn δ e W e0 cW T S v T1 hS hc
  classical
  have auImpl : ∀ {γ}, γ ∈ D.subMembership M → ArithmeticActionCondition_2 D.L D.y₀ γ := fun m => (((lv D M).1 _).1 m).1
  have subtypeRange : ∀ γ ∈ D.subMembership M, ∀ y ∈ W, arithmeticAction γ y ∈ W := by
    obtain ⟨𝒢, f, rfl⟩ := cW
    intro γ m y u
    have x : arithmeticAction γ y ∈ D.X := (auImpl m).2.le ⟨_, u.1, rfl⟩
    obtain ⟨s, -, z⟩ := (B.sep y u.1 _ x).2 ⟨γ, m, rfl⟩
    exact ⟨x, fun Q k => let ⟨⟨_, _, j⟩, _⟩ := f Q k; by rw [z, PureShimuraBounds.B.mvPolynomialInProof_6.evalEqCoeff j, u.2 Q k, mul_zero]⟩
  obtain ⟨a, sumLeMul, a3, k⟩ : ∃ a, D.n ≤ a ∧ q^[3] a ≤ A 3 R ∧ ∀ y, D.KillingFormToSubmoduleCondition P (1 / R) y → ∃ γ ∈ D.subMembership M, 𝔉 (arithmeticAction γ y) ∧ subringMvPolynomial a γ :=
    ⟨_, (ValInvImpTheory.powIdentity_2 n).trans (AckLeAckLtAckRightTheory.xLePow_2 10 _), (Function.iterate_add_apply q 3 10 _).ge.trans
      ((AckLeAckLtAckRightTheory.powBoundUnfold (b.trans (ValInvImpTheory.powIdentity_2 le_rfl)) (by decide)).trans_eq ValInvImpTheory.addIdentity_4),
      fun y r => (h y r.1).imp fun γ u => ⟨u.1, u.2.1, small sg b n p (auImpl u.1) r u.2.2⟩⟩
  choose! γ g1 g2 continuousLinearMapInProof using k
  obtain ⟨G, submonoidInProof, G2⟩ := cardIff D.n a
  have K1 : (1 : ℝ) ≤ (q (q a) : ℕ) := Nat.one_le_cast.2 (AckLeAckLtAckRightTheory.derivIdealSheafIterate_pow_le (a := 1) (b := 0) (Nat.le_add_left 1 _) (Nat.zero_le _))
  have powerSeries := zero_le_one.trans T1
  obtain ⟨g, lamBinEntropy, hg⟩ := Finset.exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to (s := S) (t := G.filter (· ∈ D.subMembership M)) (f := γ)
    (b := c δ e * ((q (q a) : ℕ) * T) ^ (1 / (e : ℝ)))
    (fun p m => Finset.mem_filter.2 ⟨(G2 _).2 (continuousLinearMapInProof p (hS p m).2.1), g1 p (hS p m).2.1⟩) ((existsEncArr ((AckLeAckLtAckRightTheory.mulLeMax ((G.card_filter_le _).trans (submonoidInProof.trans (addBound_2 sumLeMul))) le_rfl).trans a3) K1 powerSeries
      ((div_le_one (Nat.cast_pos.2 e0)).2 (Nat.one_le_cast.2 e0))).trans_lt hc)
  obtain ⟨s, m⟩ := Finset.mem_filter.1 lamBinEntropy
  rw [G2] at s
  have mp : ∀ u : FlipCondition D.n ℤ, (g.1 * u * g⁻¹.1).map (Int.cast : ℤ → ℂ) = idealIdentity ℂ g * u.map Int.cast * idealIdentity ℂ g⁻¹ := fun u =>
    (Matrix.map_mul (f := Int.castRingHom ℂ)).trans (congrArg (· * _) (Matrix.map_mul (f := Int.castRingHom ℂ)))
  obtain ⟨_, m1, _, prodEqMul, y, w, ar, hw, y0Impl, finsuppStrictBound, r1, mvPolynomialIff⟩ := cn δ e W e0 cW _ ((S.filter (γ · = g)).image (arithmeticAction g))
    (fun z => g.1 * v (arithmeticAction g⁻¹ z) * g⁻¹.1) (one_le_mul_of_one_le_of_one_le K1 T1) (fun z u => by
      obtain ⟨z, u', rfl⟩ := Finset.mem_image.1 u
      obtain ⟨o, o'⟩ := Finset.mem_filter.1 u'
      obtain ⟨h1, h2, h3, h4⟩ := hS z o
      rw [bkImpl, mp]
      refine ⟨subtypeRange _ m z h1, o' ▸ g2 z h2, comapBound (auImpl m) h3, fun i j => ?_⟩
      have := AppendBijTheory.mulLeMax (AppendBijTheory.mulLeMax (fun i j => (s i j).1) (N := v z) (b := ⌊T⌋₊) fun i j => by
        rw [Int.natCast_floor_eq_floor powerSeries, Int.le_floor]
        exact_mod_cast h4 i j) (fun i j => (s i j).2) i j
      have x : D.n * (D.n * (a * ⌊T⌋₊) * a) ≤ q (q a) * ⌊T⌋₊ :=
        le_of_eq_of_le (by ring) (Nat.mul_le_mul_right _ (AckLeAckLtAckRightTheory.mulLeMax (AckLeAckLtAckRightTheory.mulLeMax sumLeMul le_rfl) (AckLeAckLtAckRightTheory.mulLeMax sumLeMul le_rfl)))
      exact le_trans (by exact_mod_cast this.trans (Nat.cast_le.2 x)) (mul_le_mul_of_nonneg_left (Nat.floor_le powerSeries) (Nat.cast_nonneg _)))
    (by rwa [Finset.card_image_of_injective _ (inj g)])
  obtain ⟨z, u, rfl⟩ := Finset.mem_image.1 m1
  obtain ⟨z', u', rfl⟩ := Finset.mem_image.1 prodEqMul
  have r := finrankLeMinpoly tb (idealIdentity ℂ g⁻¹) (idealIdentity ℂ g⁻¹⁻¹) hw r1
  refine ⟨z, (Finset.mem_filter.1 u).1, z', (Finset.mem_filter.1 u').1, _, _, constantCoeffEqAlgebraMap ho (auImpl (inv_mem m)) ar, r.1, by rw [y0Impl, bkImpl], ?_, r.2,
    fun t o => ⟨subtypeRange _ (inv_mem m) _ (mvPolynomialIff t o).1, comapBound (auImpl (inv_mem m)) (mvPolynomialIff t o).2⟩⟩
  rw [finsuppStrictBound, bkImpl, mp, ← mul_assoc, ← mul_assoc, (idealIdentityIdentity g).2, one_mul, mul_assoc, (idealIdentityIdentity g⁻¹).1, mul_one]

theorem baseRedIdx (lv : PureShimura.F.CanonicalHeightsImpl) (idx : mvPolynomialInProof_2.OneCardCondition) : MatrixCondition_39 := fun evalEqSuccAbove li ge a0 re leCiSupBddAboveRangeLe D C M M0 M3Impl => by
  obtain ⟨s, ζ, i⟩ := a0 D M _ _ _ M0 M3Impl (C.base M M0 M3Impl).1
  obtain ⟨c, PP, c0, r⟩ := PureShimuraBounds.F.NcardLeNcardElimNoneTheory.redIdx lv re idx D M M0
  obtain ⟨F, f⟩ := li s ζ
  obtain ⟨_, g⟩ := ge D
  have z : ∀ x : ℤ, ∀ᶠ b : ℕ in atTop, x ≤ b := fun x => tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  have y : ∀ x : ℝ, ∀ᶠ b : ℕ in atTop, x ≤ b := fun x => tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  obtain ⟨b, ⟨b1Impl, -⟩, b2Impl, b3Impl, b4Impl⟩ := (g.and (i.and ((y (1 / c)).and
    (PP.eventually_all.2 fun P _ => show ∀ᶠ b in atTop, subringMvPolynomial b P from
      eventually_all.2 fun i => eventually_all.2 fun j => (z _).and (z _))))).exists
  have p : (0 : ℝ) < b := (one_div_pos.2 c0).trans_le b3Impl
  choose E e using fun P => leCiSupBddAboveRangeLe D P _ (one_div_pos.2 p)
  refine eventually_atTop.1 (((eventually_gt_atTop 0).and ((eventually_ge_atTop PP.card).and ((eventually_ge_atTop (mvPolynomialPolynomial (casesZero F) b)).and
    (PP.eventually_all.2 fun P _ => y (E P))))).mono fun a ⟨a1, a2, a3, a4Impl⟩ => ⟨a1, PP, 1 / b, a2, fun x m => ?_, fun P m =>
      ⟨fun U x N u v w => (e P U x N u v w).imp fun _ k => ⟨fun i j => (k.1 i j).trans
        (mul_le_mul_of_nonneg_right (a4Impl P m) (sq_nonneg _)), k.2⟩,
      mulLeMulOfNonnegRightCastLe_4 (evalEqSuccAbove D M _ _ _ M0 M3Impl (C.base M M0 M3Impl).1 s ζ F b f b1Impl b2Impl P (b4Impl P m)) (pderivDivisibilityBound a3)⟩⟩)
  obtain ⟨γ, u, P, v, w⟩ := r x m
  exact ⟨γ, u, P, v, impSubmodule w ((one_div_le p c0).2 b3Impl)⟩

end PureShimuraBounds.PolydiscPointCounting.ExistsLtCardFiberOfNsmulLtCardOfTheory

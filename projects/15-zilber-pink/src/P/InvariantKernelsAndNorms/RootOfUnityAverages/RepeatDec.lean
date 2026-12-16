import P.InvariantKernelsAndNorms.TraceFormEmbeddings.ToLinAlgEquivMulVecInjective
import P.InvariantKernelsAndNorms.FixedLocusForms.NormOfNatSubgroup
import P.InvariantKernelsAndNorms.RootOfUnityAverages.TorsionPoints2
import P.PureShimuraVarieties.HermitianSymmetricDomains.CanonicalHeights
import P.SiegelThetaBounds.IntegralClosureBounds.MonMultiset
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.V
open Matrix PureShimura.L PureShimura.InvariantKernel PureShimura.AutomorphicForms.P PureShimura.FixedLocusForms.Bc SiegelModularVarieties.IntegralClosureBounds
open W (matrixInProof_6 aevalIff_2 IsStarProjectionCondition PrimeMatrixCondition DenMatrixCondition SecNilIsNilpotentSecData submoduleAddSubmonoid subgroupRingAut idealEqLog subgroupInProof_4 submoduleResidueField AnalyticOnNhdSubringCondition)
open AutomorphicForms (adjoinEqA cardEqT BasisAevalIdentityCondition StarCastGtCondition)
variable {D : Dt} {Γ : Subgroup (memPts D.n)} {γ : memPts D.n} {l : FlipCondition D.n ℚ} {x y z : MatrixMvPolynomialCondition D.n ℝ} {B T k k₀ Y : ℕ} {f g u : MatrixMvPolynomialCondition D.n ℝ → ℂ}

theorem arithmeticActionIff : mvPowerSeries_2 D Γ 1 k f ↔ f ∈ D.castGtDet ∧ ∀ γ ∈ Γ, ∀ y ∈ D.X, f (arithmeticAction γ y) = D.castGt (adjoinEqA D γ) y ^ k * f y := by
  simp only [mvPowerSeries_2, InvariantKernel.distLeAdd, matrixIff_7, mul_one, one_mul, forall_const]; rfl
theorem subgroupEquiv_2 (h : γ ∈ D.subMembership 3) : ArithmeticActionCondition_2 D.L D.y₀ γ := (((canonicalHeights D 3).1 γ).1 h).1
theorem existsEqNegOfNatSmul (h : γ ∈ D.subMembership 3) : D.subsemiringDep D (isAlgebraicIff γ) := (canonicalHeights D 3).2 γ (subgroupEquiv_2 h)
theorem aevalIffEqArithmeticAction (γ : memPts D.n) (y : MatrixMvPolynomialCondition D.n ℝ) : aevalIff_2 (isAlgebraicIff γ) y = arithmeticAction γ y := congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem mulIdentity_7 (γ δ : memPts D.n) : isAlgebraicIff (γ * δ) = isAlgebraicIff γ * isAlgebraicIff δ := idealIdentityIdentity_2 γ δ
theorem invEqRightInvSubMembershipEq (γ : memPts D.n) : isAlgebraicIff γ * isAlgebraicIff γ⁻¹ = 1 ∧ isAlgebraicIff γ⁻¹ * isAlgebraicIff γ = 1 := idealIdentityIdentity γ
theorem aevalIffIdentity {a b c : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) (β : Matrix (Fin b) (Fin c) ℚ) (y : MatrixMvPolynomialCondition c ℝ) : aevalIff_2 (α * β) y = aevalIff_2 α (aevalIff_2 β y) :=
  (congrArg (· *ᵥ y) (mulIdentity_4 α β)).trans (mulVec_mulVec y _ _).symm
theorem arithmeticActionIdentity_17 (cn : BasisAevalIdentityCondition) (h : γ ∈ D.subMembership 3) (m : y ∈ D.X) (e : g (arithmeticAction γ y) = D.castGt (adjoinEqA D γ) y ^ k * f y) :
    idealEqLog D k g (arithmeticAction γ y) = idealEqLog D k f y := by
  rw [idealEqLog, idealEqLog, e, ← (valuationSubringValuation cn (subgroupEquiv_2 h) m).2.2, mul_pow, pow_right_comm, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity),
    norm_mul, norm_pow]
  ring
theorem vanishingIdealEqIdeal (addBound_3 : F.LieSubmoduleCondition) (D : Dt) : D.MvPolynomialEvalCondition_6 D.X := (Set.sep_eq_self_iff_mem_true.2 fun _ _ => yMemSubmodule : D.submoduleSubmodule ⊤ D.y₀ = D.X) ▸
  (addBound_3 D ⊤ _ ⟨mvPolynomialEqSum, fun _ _ _ _ => trivial, fun _ _ => yMemSubmodule⟩).2.2.2.2.2.2.2.1
theorem aevalMemSubmodule (a : D.subsemiringDep D l) : StarCastGtCondition D (matrixInProof_6 l) :=
  ⟨⟨(isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ (secEqProd a).e), (secEqProd a).h⟩, a.2.2.2⟩
theorem matrixEqOne_38 (e : l * l = 1) : matrixInProof_6 l * matrixInProof_6 l = 1 := (mulIdentity_4 l l).symm.trans ((congrArg matrixInProof_6 e).trans matrixEqOne_66)
theorem arithmeticActionIdentity_68 (h : γ ∈ D.subMembership 3) (y v : MatrixMvPolynomialCondition D.n ℝ) : instValuationSubringMax D (arithmeticAction γ y) (arithmeticAction γ v) = instValuationSubringMax D y v := by
  rw [← aevalIffEqArithmeticAction, ← aevalIffEqArithmeticAction]; exact (secEqProd (existsEqNegOfNatSmul h)).instValuationSubringMax (m := D.mem) (m' := D.mem) y v
theorem arithmeticActionIdentity_37 (h : γ ∈ D.subMembership 3) (y x : MatrixMvPolynomialCondition D.n ℝ) : derivLogDeriv D (arithmeticAction γ y) (arithmeticAction γ x) = derivLogDeriv D y x := by
  rw [derivLogDeriv, derivLogDeriv, ← arithmeticActionIdentity_68 h y]; exact congrArg _ (mulVec_sub _ _ _).symm
theorem arithmeticActionDistinct (h : γ ∈ D.subMembership 3) (m : SecNilIsNilpotentSecData D B y) : SecNilIsNilpotentSecData D B (arithmeticAction γ y) := by
  simpa only [one_pow, mul_one, aevalIffEqArithmeticAction] using
    aevalIff_32 (existsEqNegOfNatSmul h) ((congrArg (DenMatrixCondition 1) (inv_eq_right_inv (invEqRightInvSubMembershipEq γ).1)).mpr (mvPolynomialMemCastRingHom γ⁻¹.1)) m
theorem locSubtypeEq {l' : FlipCondition D.n ℚ} (h : γ ∈ D.subMembership 3) (e : isAlgebraicIff γ * l = l' * isAlgebraicIff γ) (m : y ∈ subgroupRingAut D (matrixInProof_6 l)) : arithmeticAction γ y ∈ subgroupRingAut D (matrixInProof_6 l') :=
  ⟨arithmeticActionMembership (subgroupEquiv_2 h) m.1, by
    change aevalIff_2 _ _ = _
    rw [← aevalIffEqArithmeticAction, ← aevalIffIdentity, ← e, aevalIffIdentity, show aevalIff_2 l y = y from m.2]⟩
theorem mulIdentity_510 {l' : FlipCondition D.n ℚ} (e : l' * isAlgebraicIff γ = isAlgebraicIff γ * l) : isAlgebraicIff γ⁻¹ * l' = l * isAlgebraicIff γ⁻¹ := by
  rw [← mul_one l', ← (invEqRightInvSubMembershipEq γ).1, ← mul_assoc l', e, ← mul_assoc, ← mul_assoc, (invEqRightInvSubMembershipEq γ).2, one_mul]
theorem maxIdentity (D : Dt) : MatrixZModCondition D (D.subMembership 3) 1 := ⟨le_rfl, by simp, by simp⟩
theorem sqNonnegPowerSeries {r : ℝ} (m : y ∈ D.X) : submoduleResidueField D r y y := ⟨m, by simpa using sq_nonneg r⟩
theorem impMonoSubset (h : submoduleResidueField D (1 / B) x y) (powerSeries : 0 < T) (le : T ≤ B) : submoduleResidueField D (1 / T) x y := ⟨h.1, h.2.trans (by gcongr)⟩
theorem powZeroTransLeMem (h : submoduleResidueField D (1 / B) x y) : 1 + √(derivLogDeriv D y x) ≤ 2 := by
  have : √(derivLogDeriv D y x) ≤ 1 := Real.sqrt_le_one.2 (h.2.trans (pow_le_one₀ (by positivity) (by simpa using Nat.cast_inv_le_one B)))
  linarith
theorem smulApplySmulEqMul (h : mvPowerSeries_2 D Γ l k f) (c : ℂ) : mvPowerSeries_2 D Γ l k (c • f) := ⟨unfoldNormBound_2 h.1 c, fun γ m e y p => by
  rw [Pi.smul_apply, Pi.smul_apply, h.2 γ m e y p, smul_eq_mul, smul_eq_mul, mul_left_comm]⟩
theorem mulMembership_3 (L : Γ ≤ D.subMembership 3) (hu : mvPowerSeries_2 D (D.subMembership 3) 1 k₀ u) (h : mvPowerSeries_2 D Γ l k f) : mvPowerSeries_2 D Γ l (k₀ + k) (u * f) :=
  ⟨unfoldNormBound (unfoldMatrixIff hu.1 l) h.1, fun γ m e y p => by
    rw [Pi.mul_apply, Pi.mul_apply, h.2 γ m e y p, arithmeticActionEqCastGt hu (L m) p.1]; ring⟩
theorem normRealNormOfNonnegEq {C : ℝ} (C0 : 0 < C) (y : MatrixMvPolynomialCondition D.n ℝ) : idealEqLog D k (((C⁻¹ : ℝ) : ℂ) • f) y = idealEqLog D k f y / C := by
  rw [normIdentity_18, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
theorem mulMemOfReal : Real.exp (-((1 : ℕ) : ℝ)) ≤ 1 / 2 := (expLePow_13 1).trans (by norm_num)
theorem ltIsLUBIffHalfLtSelfMem {C : ℝ} {S : Set (MatrixMvPolynomialCondition D.n ℝ)} (h : IsLUB (idealEqLog D k f '' S) C) (C0 : 0 < C) :
    (∀ y ∈ S, idealEqLog D k (((C⁻¹ : ℝ) : ℂ) • f) y ≤ 1) ∧ ∃ y ∈ S, 1 / 2 < idealEqLog D k (((C⁻¹ : ℝ) : ℂ) • f) y := by
  obtain ⟨_, ⟨y, m, rfl⟩, p⟩ := (lt_isLUB_iff h).1 (half_lt_self C0)
  simp only [normRealNormOfNonnegEq C0]
  exact ⟨fun y m => (div_le_one C0).2 (h.1 ⟨y, m, rfl⟩), y, m, (lt_div_iff₀ C0).2 (by linarith)⟩

theorem coe (nm : PrimrecPrimrecRelCondition_2) (m : z ∈ D.X) (M : FlipCondition D.n ℝ) : ∃ A : ℕ, ∀ w, ‖M *ᵥ w‖ ≤ A + instValuationSubringMax D z w := by
  obtain ⟨c, -, h⟩ := nm D.n
  obtain ⟨A, hA⟩ := exists_nat_ge (∑ i, instValuationSubringMax D z ((M * (isKillingDistinct D.L ℝ)⁻¹) i))
  refine ⟨A, fun w => (pi_norm_le_iff_of_nonneg (add_nonneg A.cast_nonneg (valueNonneg_24 m w))).2 fun i => ?_⟩
  have p := ((h D le_rfl z m z m).2.2.2.2.2.2.2 ((M * (isKillingDistinct D.L ℝ)⁻¹) i) w).2
  have e : (M * (isKillingDistinct D.L ℝ)⁻¹) i ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ w = (M *ᵥ w) i := by
    change ((M * (isKillingDistinct D.L ℝ)⁻¹) *ᵥ isKillingDistinct D.L ℝ *ᵥ w) i = _
    rw [mulVec_mulVec, mul_assoc, nonsing_inv_mul _ (detNeZero (R := ℝ) D.mem).isUnit, mul_one]
  have q := (Finset.single_le_sum (f := fun i => instValuationSubringMax D z ((M * (isKillingDistinct D.L ℝ)⁻¹) i)) (fun i _ => valueNonneg_24 m _) (Finset.mem_univ i)).trans hA
  have a := valueNonneg_24 m ((M * (isKillingDistinct D.L ℝ)⁻¹) i)
  have b := valueNonneg_24 m w
  rw [e] at p
  refine abs_le_of_sq_le_sq (p.trans ?_) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right q b, sq_nonneg (A : ℝ), sq_nonneg (instValuationSubringMax D z w), mul_nonneg (a.trans q) b]
theorem ptsLeDetIdentity (cn : BasisAevalIdentityCondition) (kroneckerMapEqTrace : ModelClosedConditionCondition) (nm : PrimrecPrimrecRelCondition_2) (addBoundMinpolyIdentity_2 : SubsemiringDepMatrixCondition) (logLeFinrank : BinaryPolynomialTopCondition) (s : IsStarProjectionCondition D) (L : MatrixZModCondition D Γ Y) (i : D.subsemiringDep D l) (d : DenMatrixCondition B l)
    (h : mvPowerSeries_2 D Γ l k f) : ∃ j : ℕ, ∀ Z : ℕ, ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), SecNilIsNilpotentSecData D Z y → idealEqLog D k f y ≤ ((Z + 2) ^ j : ℕ) := by
  obtain ⟨⟨c₁, h1⟩, ⟨c₂, h2⟩, c, -, h3⟩ := addBoundMinpolyIdentity_2 D.n, logLeFinrank D.n, nm D.n
  obtain ⟨X, hX⟩ : ∃ X : ℕ, |(isKillingDistinct D.L ℤ).det| ≤ X := ⟨_, (Int.natCast_natAbs _).ge⟩
  obtain ⟨S, -, hS⟩ := h2 D X le_rfl s hX Γ Y (B + (X + B + 2) ^ c₁) L
  have : ∀ p : FlipCondition D.n ℚ × MatrixMvPolynomialCondition D.n ℝ, ∃ A : ℕ, p.2 ∈ D.X → ∀ γ ∈ Γ, p.1 * isAlgebraicIff γ = isAlgebraicIff γ * l → ∃ δ ∈ Γ, isAlgebraicIff δ * l = l * isAlgebraicIff δ ∧
      ∀ y, ‖arithmeticAction δ y‖ ≤ A + instValuationSubringMax D p.2 (arithmeticAction γ y) := fun p => by
    by_cases e : p.2 ∈ D.X ∧ ∃ γ ∈ Γ, p.1 * isAlgebraicIff γ = isAlgebraicIff γ * l
    · obtain ⟨m, γ₀, g0Impl, e0⟩ := e
      obtain ⟨A, hA⟩ := coe nm m (γ₀⁻¹.1.map (Int.cast : ℤ → ℝ))
      exact ⟨A, fun _ γ g e => ⟨γ₀⁻¹ * γ, Γ.mul_mem (Γ.inv_mem g0Impl) g, by
        rw [mulIdentity_7, mul_assoc, ← e, ← mul_assoc, mulIdentity_510 e0, mul_assoc], fun y => by rw [AutomorphicForms.P.arithmeticActionIdentity]; exact hA _⟩⟩
    · exact ⟨0, fun m γ g e' => (e ⟨m, γ, g, e'⟩).elim⟩
  choose A hA using this
  obtain ⟨-, C, j, hC⟩ := h.1
  obtain ⟨C', hC'⟩ := exists_nat_ge C
  obtain ⟨a, ha⟩ : PbImpl fun W => C' * (1 + (S.sum A + 2 ^ c * ((1 + (X + B + W) ^ c₁) ^ c * c))) ^ j := by
    repeat first | exact PbImpl.const _ | exact PbImpl.idImpl | apply PbImpl.add | apply PbImpl.mul | apply PbImpl.pow
  refine ⟨a, fun Z y m t => le_trans ?_ (Nat.cast_le.2 (ha (Z + 2) (by omega)))⟩
  obtain ⟨y₁, y1Impl, y2, hRLeY⟩ := h1 D X le_rfl s hX B l y i d m
  obtain ⟨γ, g, p, p1, p2, -, p3Impl⟩ := hS l y₁ i (impDenIdentity d (by omega)) y1Impl.2 (mulLeMulOfNonnegRightCastLe y2 (by omega))
  obtain ⟨δ, g', e, b⟩ := hA p p3Impl.1 γ g p2
  obtain ⟨-, -, -, -, _, _, G, -⟩ := cn D
  have m' := locSubtypeEq (L.1 g') e m
  have n1 := (h3 D le_rfl _ p3Impl.1 _ (arithmeticActionMembership (subgroupEquiv_2 (L.1 g)) y1Impl.1)).2.2.2.1 (arithmeticAction γ y)
  obtain ⟨-, -, -, n2Impl, -, -, toNNRealSubmodule, -⟩ := h3 D le_rfl _ y1Impl.1 _ m.1
  have powBoundInProof_3 : √(derivLogDeriv D y y₁) ≤ (X + B + (Z + 2) : ℝ) ^ c₁ := by
    rw [((kroneckerMapEqTrace D y m.1).2.2.1 y₁ y1Impl.1).2.2.1, ← add_assoc]
    have : (1 : ℝ) ≤ (X + B + Z + 2) ^ c₁ := one_le_pow₀ (by norm_cast; omega)
    exact Real.sqrt_le_iff.2 ⟨by positivity, (hRLeY Z t).trans (by nlinarith)⟩
  have addLePow : (A p : ℝ) ≤ ∑ q ∈ S, (A q : ℝ) := Finset.single_le_sum (f := fun q => (A q : ℝ)) (fun _ _ => Nat.cast_nonneg _) p1
  rw [arithmeticActionIdentity_68 (L.1 g)] at n1
  rw [← arithmeticActionIdentity_17 cn (L.1 g') m.1 (h.2 δ g' e y m)]
  refine (mul_le_of_le_one_right (norm_nonneg _) (Real.sqrt_le_one.2 (pow_le_one₀ (G _ m'.1).1.le (G _ m'.1).2.1))).trans
    ((hC _ m').trans ?_)
  push_cast
  exact mul_le_mul hC' (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl ((b y).trans (add_le_add addLePow (n1.trans (mul_le_mul
    (pow_le_pow_left₀ (by positivity) (powZeroTransLeMem p3Impl) _) ((n2Impl y).trans (mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl powBoundInProof_3) _)
      toNNRealSubmodule (valueNonneg_24 m.1 y) (by positivity))) (valueNonneg_24 y1Impl.1 y) (by positivity)))))) _) (by positivity) C'.cast_nonneg
theorem valuationLePow (cn : BasisAevalIdentityCondition) (kroneckerMapEqTrace : ModelClosedConditionCondition) (nm : PrimrecPrimrecRelCondition_2) (addBoundMinpolyIdentity_2 : SubsemiringDepMatrixCondition) (logLeFinrank : BinaryPolynomialTopCondition) (dec : MatrixLieCondition) (s : IsStarProjectionCondition D) (L : MatrixZModCondition D Γ Y) (i : D.subsemiringDep D l)
    (d : DenMatrixCondition B l) (h : mvPowerSeries_2 D Γ l k f) (mvPolynomialInProof : 0 < k₀) (hu : mvPowerSeries_2 D (D.subMembership 3) 1 k₀ u) (b : ∀ y ∈ D.X, idealEqLog D k₀ u y ≤ 1) :
    ∃ C, ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), idealEqLog D (k₀ + k) (u * f) y ≤ C := by
  obtain ⟨⟨j, hj⟩, c, hc⟩ := ptsLeDetIdentity cn kroneckerMapEqTrace nm addBoundMinpolyIdentity_2 logLeFinrank s L i d h, dec D.n
  obtain ⟨X, hX⟩ : ∃ X : ℕ, |(isKillingDistinct D.L ℤ).det| ≤ X := ⟨_, (Int.natCast_natAbs _).ge⟩
  obtain ⟨a, ha⟩ : PbImpl fun W => ((X + 1 + 1 + k₀ + W) ^ c + 2) ^ j := by
    repeat first | exact PbImpl.const _ | exact PbImpl.idImpl | apply PbImpl.add | apply PbImpl.mul | apply PbImpl.pow
  refine ⟨a.factorial * Real.exp 3, fun y m => ?_⟩
  have p := fun κ => hc D X le_rfl s hX _ 1 1 1 k₀ κ u (maxIdentity D) (subsemiringDep_16 D) (mul_one 1) onePosLeRfl mvPolynomialInProof hu (fun y m => b y m.1) y
    (matrixIff_7.2 m.1)
  have q : ∀ κ : ℕ, SecNilIsNilpotentSecData D ((X + 1 + 1 + k₀ + κ + 2) ^ c) y → idealEqLog D k₀ u y ≤ Real.exp (1 - κ) →
      idealEqLog D k₀ u y * idealEqLog D k f y ≤ a.factorial * Real.exp 3 := fun κ t e => by
    have r := (hj _ y m t).trans (Nat.cast_le.2 (ha (κ + 2) (by omega)))
    have r' := (div_le_iff₀' (by positivity)).1 (Real.pow_div_factorial_le_exp (κ + 2 : ℝ) (by positivity) a)
    push_cast at r
    refine (mul_le_mul e (r.trans r') (valueNonneg_87 _ _ _ _) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  rw [addEqMul_15]
  by_cases e : ∃ κ : ℕ, SecNilIsNilpotentSecData D ((X + 1 + 1 + k₀ + κ + 2) ^ c) y
  · obtain ⟨κ, t⟩ := e
    induction κ with
    | zero => exact q 0 t ((b y m.1).trans (Real.one_le_exp (by simp)))
    | succ κ ih => exact (em _).elim ih fun n => q _ t ((p κ n).trans_eq (by congr 1; push_cast; ring))
  · have : idealEqLog D k₀ u y ≤ 0 := ge_of_tendsto' (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)
      fun κ => p κ fun t => e ⟨κ, t⟩
    exact (mul_nonpos_of_nonpos_of_nonneg this (valueNonneg_87 _ _ _ _)).trans (by positivity)

theorem comapEqValuation {ι : Type} [Fintype ι] (A : ι → ι → ℂ) {δ : ℝ} (h : ∀ p, 2 * δ ≤ ‖A p p‖) :
    ∃ a : ι → Fin (Fintype.card ι + 1), ∀ p, δ ≤ ‖∑ q, ((a q : ℕ) : ℂ) * A q p‖ := by
  classical
  by_contra! H
  choose p hp using H
  have := Fintype.card_le_of_injective (fun x : (ι → Fin (Fintype.card ι + 1)) × Fin (Fintype.card ι + 1) =>
      (Function.update x.1 (p x.1) x.2, p x.1)) (by
    rintro ⟨a, m⟩ ⟨a', m'⟩ e
    obtain ⟨e2, e1⟩ := Prod.ext_iff.1 e
    dsimp only at e1 e2
    have h1 := hp a
    have h2 := hp a'
    rw [e1] at e2 h1
    generalize p a' = q at *
    have o : ∀ r, r ≠ q → a r = a' r := fun r n => by simpa [Function.update_of_ne n] using congrFun e2 r
    refine Prod.ext (funext fun r => (em (r = q)).elim (fun e => e ▸ ?_) (o r)) (by simpa using congrFun e2 q)
    by_contra n
    have d : ∑ r, ((a r : ℕ) : ℂ) * A r q - ∑ r, ((a' r : ℕ) : ℂ) * A r q = (((a q : ℕ) - (a' q : ℕ) : ℤ) : ℂ) * A q q := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single q (fun r _ n => by rw [o r n, sub_self]) (by simp)]
      push_cast; ring
    have g := norm_sub_le (∑ r, ((a r : ℕ) : ℂ) * A r q) (∑ r, ((a' r : ℕ) : ℂ) * A r q)
    have w : (1 : ℝ) ≤ |(((a q : ℕ) - (a' q : ℕ) : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (show ((a q : ℕ) - (a' q : ℕ) : ℤ) ≠ 0 from fun z => n (Fin.ext (by dsimp only; omega)))
    rw [d, norm_mul, Complex.norm_intCast] at g
    nlinarith [h q, norm_nonneg (A q q)])
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin] at this
  have := Nat.le_of_mul_le_mul_left this Fintype.card_pos
  omega
theorem addMonoidAlgebraEqSupport (y : MatrixMvPolynomialCondition D.n ℝ) : ‖f y * (√(cardEqT D y ^ k) : ℝ)‖ = idealEqLog D k f y := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), idealEqLog]
def IsCompactNNRealCondition : Prop := ValuationSubringIsTranscendenc fun c D X => ∀ (Z k : ℕ) (s : Finset (MatrixMvPolynomialCondition D.n ℝ)), (∀ y ∈ s, SecNilIsNilpotentSecData D Z y) → (X + Z + 2) ^ c ≤ k → ∃ u,
  mvPowerSeries_2 D (D.subMembership 3) 1 k u ∧ (∀ x ∈ D.X, idealEqLog D k u x ≤ 1) ∧ ∀ y ∈ s, 1 ≤ ((s.card + 2) ^ c : ℕ) * idealEqLog D k u y
theorem inlGt (mulIdentity_5 : ConeCondition) : IsCompactNNRealCondition := fun n => by
  obtain ⟨c, hc⟩ := mulIdentity_5 n
  obtain ⟨a, ha⟩ : PbImpl fun W => 4 * (W * (W * c) + 1) := by
    repeat first | exact PbImpl.const _ | exact PbImpl.idImpl | apply PbImpl.add | apply PbImpl.mul | apply PbImpl.pow
  refine ⟨c + a + 1, fun D X hn s hX Z k S hS hk => ?_⟩
  have k2Impl : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ X + Z + 2 by omega).trans ((Nat.le_self_pow (by omega) _).trans hk)
  have : ∀ y : S, ∃ u, mvPowerSeries_2 D (D.subMembership 3) 1 k u ∧ (∀ x ∈ D.X, idealEqLog D k u x ≤ c) ∧ 2 * (1 / 4) ≤ idealEqLog D k u y := fun y => by
    obtain ⟨u, u1, primrecGtUnpair, wittVector⟩ := hc D X hn s hX Z k y 1 0 (hS _ y.2) ((Nat.pow_le_pow_right (by omega) (by omega)).trans hk)
      norm_one.le fun v => by simp
    refine ⟨u, arithmeticActionIff.2 u1, primrecGtUnpair, ?_⟩
    have p := wittVector y (sqNonnegPowerSeries (hS _ y.2).1)
    have q := norm_sub_norm_le 1 (u y * D.castGt (AutomorphicForms.kroneckerMapEqTrace D y) y ^ k / (√(cardEqT D y ^ k) : ℝ))
    have r : (1 : ℝ) / k ^ 3 ≤ 1 / 2 ^ 3 := by gcongr
    rw [_root_.zero_apply, sub_zero, norm_sub_rev] at p
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_div_assoc, norm_one,
      show ‖D.castGt (AutomorphicForms.kroneckerMapEqTrace D y) y‖ = cardEqT D y from rfl, Real.div_sqrt] at q
    unfold idealEqLog
    linarith
  choose u u1 primrecGtUnpair wittVector using this
  obtain ⟨b, hb⟩ := comapEqValuation (fun q p : S => u q p * (√(cardEqT D p ^ k) : ℝ)) fun p => (wittVector p).trans_eq (addMonoidAlgebraEqSupport _).symm
  have e : ∀ x, idealEqLog D k (∑ q, ((b q : ℕ) : ℂ) • u q) x = ‖∑ q, ((b q : ℕ) : ℂ) * (u q x * (√(cardEqT D x ^ k) : ℝ))‖ := fun x => by
    rw [← addMonoidAlgebraEqSupport, Finset.sum_apply, Finset.sum_mul]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  have C0 : (0 : ℝ) < S.card * (S.card * c) + 1 := by positivity
  refine ⟨_, smulApplySmulEqMul (Finset.sum_induction (fun q => ((b q : ℕ) : ℂ) • u q) (mvPowerSeries_2 D (D.subMembership 3) 1 k) (fun _ _ => unfoldHy_2)
    unfoldUnfoldMapMap (s := Finset.univ) fun q _ => smulApplySmulEqMul (u1 q) _) (((S.card * (S.card * c) + 1 : ℝ)⁻¹ : ℝ) : ℂ),
    fun x m => ?_, fun y m => ?_⟩
  · rw [normRealNormOfNonnegEq C0, div_le_one C0, e]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (S.card * c : ℝ) fun q _ => ?_).trans (by simp))
    rw [norm_mul, addMonoidAlgebraEqSupport, Complex.norm_natCast]
    exact mul_le_mul (Nat.cast_le.2 (by simpa using (b q).is_le)) (primrecGtUnpair q x m) (valueNonneg_87 _ _ _ _) (Nat.cast_nonneg _)
  · rw [normRealNormOfNonnegEq C0, ← mul_div_assoc, one_le_div C0, e]
    have p : 4 * (S.card * (S.card * c) + 1) ≤ (S.card + 2) ^ (c + a + 1) :=
      le_trans (by dsimp only; gcongr <;> omega) ((ha (S.card + 2) (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    refine le_trans ?_ (mul_le_mul (Nat.cast_le.2 p) (hb ⟨y, m⟩) (by norm_num) (Nat.cast_nonneg _))
    push_cast
    linarith
theorem mvPolynomialNeZero_2 {c : ℝ} (h : 1 ≤ c * idealEqLog D k f y) : f y ≠ 0 := fun e => by
  rw [idealEqLog, e, norm_zero, zero_mul, mul_zero] at h; linarith
def AddBoundCondition : Prop := ValuationSubringIsTranscendenc fun c D X => ∀ Γ Y k v, MatrixZModCondition D Γ Y → rootsInProof D Γ k v → ∃ y, SecNilIsNilpotentSecData D ((X + Y + k + 2) ^ c) y ∧ ∀ x x',
  submoduleResidueField D (1 / ((X + Y + k + 2) ^ c : ℕ)) x y → submoduleResidueField D (1 / ((X + Y + k + 2) ^ c : ℕ)) x' x → v x' ≠ 0
theorem inlGtMulIdentity (cn : BasisAevalIdentityCondition) (addBound_3 : F.LieSubmoduleCondition) (kroneckerMapEqTrace : ModelClosedConditionCondition) (nm : PrimrecPrimrecRelCondition_2) (addBoundMinpolyIdentity_2 : SubsemiringDepMatrixCondition) (logLeFinrank : BinaryPolynomialTopCondition) (dec : MatrixLieCondition) (evalBoundInProof : AnalyticOnNhdSubringCondition) (mulIdentity_5 : ConeCondition) : AddBoundCondition := fun n => by
  obtain ⟨⟨c₁, h1⟩, ⟨c₂, h2⟩, ⟨c₃, h3⟩, c₄, h4⟩ := addBoundMinpolyIdentity_2 n, inlGt mulIdentity_5 n, dec n, evalBoundInProof n
  obtain ⟨c, hc⟩ : PbImpl fun W => (W + 2 + (W + (W + 1) ^ c₁) ^ c₂) ^ c₃ + 4 * (c₄ * ((W + (W + 1) ^ c₁) ^ c₂ + W)) := by
    repeat first | exact PbImpl.const _ | exact PbImpl.idImpl | apply PbImpl.add | apply PbImpl.mul | apply PbImpl.pow
  refine ⟨c, fun D X hn s hX Γ Y k v L ⟨v1, y, m, v2⟩ => ?_⟩
  obtain ⟨y₁, -, t, -⟩ := h1 D X hn s hX 1 1 _ (subsemiringDep_16 D) onePosLeRfl (matrixIff_7.2 mvPolynomialEqSum)
  have hT := hc (X + Y + k + 2) (by omega)
  obtain ⟨k₀, e⟩ : ∃ k₀, k₀ = (X + Y + k + 2 + (X + Y + k + 2 + 1) ^ c₁) ^ c₂ := ⟨_, rfl⟩
  have p := Nat.pow_le_pow_left (show X + 1 + 2 ≤ X + Y + k + 2 + 1 by omega) c₁
  obtain ⟨u, u1, primrecGtUnpair, wittVector⟩ := h2 D X hn s hX _ k₀ {y₁} (by simpa using t) ((Nat.pow_le_pow_left (by omega) _).trans e.ge)
  have mvPolynomialInProof : 0 < k₀ := by rw [e]; positivity
  have powerSeries : 0 < (X + Y + k + 2) ^ c := by positivity
  simp only [← e] at hT
  generalize (X + Y + k + 2) ^ c = T at *
  obtain ⟨C, hC⟩ := valuationLePow cn kroneckerMapEqTrace nm addBoundMinpolyIdentity_2 logLeFinrank dec s L (subsemiringDep_16 D) onePosLeRfl v1 mvPolynomialInProof u1 primrecGtUnpair
  obtain ⟨C, hC⟩ := Real.exists_isLUB ((Set.nonempty_of_mem (matrixIff_7.2 m)).image (idealEqLog D (k₀ + k) (u * v)))
    ⟨C, Set.forall_mem_image.2 hC⟩
  obtain ⟨-, -, -, -, _, _, G, -⟩ := cn D
  have C0 : 0 < C := lt_of_not_ge fun n => (vanishingIdealEqIdeal addBound_3 D u v u1.1.1 v1.1.1 fun x q => norm_le_zero_iff.1 (nonpos_of_mul_nonpos_left
    ((hC.1 ⟨x, matrixIff_7.2 q, rfl⟩).trans n) (Real.sqrt_pos.2 (pow_pos (G x q).1 _)))).elim
      (fun z => mvPolynomialNeZero_2 (wittVector _ (Finset.mem_singleton_self _)) (z _ t.1)) fun z => v2 (z y m)
  obtain ⟨g1, z, z1Impl, z2Impl⟩ := ltIsLUBIffHalfLtSelfMem hC C0
  have g := smulApplySmulEqMul (mulMembership_3 L.1 u1 v1) ((C⁻¹ : ℝ) : ℂ)
  have polynomialMvPolynomial := of_not_not fun n => ((h3 D X hn s hX Γ Y 1 1 _ 1 _ L (subsemiringDep_16 D) (mul_one 1) onePosLeRfl (by omega) g g1 z z1Impl
    n).trans mulMemOfReal).not_gt z2Impl
  refine ⟨z, mulLeMulOfNonnegRightCastLe polynomialMvPolynomial ((Nat.pow_le_pow_left (by omega) _).trans ((Nat.le_add_right _ _).trans hT)), fun x x' a b o => ?_⟩
  have w := fun x y a (b : y ∈ D.X) => abs_le.1 (h4 D hn _ _ _ (1 / T) (aevalMemSubmodule (subsemiringDep_16 D)) (matrixEqOne_38 (mul_one 1)) g.1.1 (by omega)
    (by positivity) g1 x (matrixIff_7.2 (And.left a)) y (matrixIff_7.2 b) a)
  have r : (c₄ : ℝ) * (k₀ + k : ℕ) * (1 / T) ≤ 1 / 4 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]
    exact_mod_cast le_trans (by gcongr; omega) ((Nat.le_add_left _ _).trans hT)
  have o' : idealEqLog D (k₀ + k) (((C⁻¹ : ℝ) : ℂ) • (u * v)) x' = 0 := by simp [idealEqLog, o]
  linarith [(w x z a z1Impl.1).1, (w x' x b a.1).1]
theorem constOfNotNot (evalEqSuccAbove : AddBoundCondition) (topEquivFin : SubsemiringDepAevalIffCondition_2) : FlipConditionCondition_2 := fun n => by
  obtain ⟨⟨c₁, h1⟩, c₂, h2⟩ := evalEqSuccAbove n, topEquivFin n
  obtain ⟨c, hc⟩ : PbImpl fun W => (W + W ^ c₁) ^ c₂ := by
    repeat first | exact PbImpl.const _ | exact PbImpl.idImpl | apply PbImpl.add | apply PbImpl.mul | apply PbImpl.pow
  refine ⟨c, fun D X hn s hX Γ Y k f L h z y m => of_not_not fun o => ?_⟩
  obtain ⟨x, t, p⟩ := h1 D X hn s hX Γ Y k f L ⟨h, y, m, o⟩
  obtain ⟨x', q1Impl, q2Impl, -⟩ := h2 D X hn s hX _ (fun _ => 1) x (by positivity) (fun _ => ⟨subsemiringDep_16 D,
    impDenIdentity onePosLeRfl (Nat.one_le_pow _ _ (by omega)), (matrixIff_7.2 t.1).2⟩) t
  exact p x x' (sqNonnegPowerSeries t.1) q2Impl (z _ (impGcongrSubset q1Impl ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))))
def MvPolynomialSubgroupCondition_10 : Prop := FinrankConditionDimCondition fun c D X y₀ _ => ∀ (T : ℕ) y, 0 < T → SecNilIsNilpotentSecData D T y → ∃ α, submonoidInProof_4 D ((X + T + 2) ^ c) α ∧ submoduleResidueField D (1 / T) (aevalIff_2 α y₀) y
theorem isOpenMemTarget (gp : IsHomogeneousAevalCondition) (nm : PrimrecPrimrecRelCondition_2) (bijectiveIdentity : SubmoduleMatrixAlgebraicCondition) : MvPolynomialSubgroupCondition_10 := fun D₀ y₀ t₀ C n => by
  obtain ⟨⟨c₁, _, -, h1⟩, c₂, c0, h2⟩ := bijectiveIdentity D₀ y₀ t₀ C n, nm n
  obtain ⟨c, hc⟩ : PbImpl fun W => (W + c₂ * W ^ 2) ^ c₁ := by
    repeat first | exact PbImpl.const _ | exact PbImpl.idImpl | apply PbImpl.add | apply PbImpl.mul | apply PbImpl.pow
  refine ⟨c, (), trivial, fun D ι X t s hn b E T y powerSeries polynomialMvPolynomial => ?_⟩
  have m := b.2.2.2.1 _ C.existsMvPolynomialIdeal.2.2.2
  obtain ⟨v, -, e, -⟩ := ((gp D).2.2.2.2 _ m).2.2.1 y polynomialMvPolynomial.1
  obtain ⟨α, a, p⟩ := h1 D ι X t s hn b E (c₂ * T ^ 2) _ ((gp D).2.1 v) (e ▸ mulLeMulOfNonnegRightCastLe polynomialMvPolynomial (by nlinarith))
  have q := (p _).trans (h2 D hn _ m _ m).2.2.2.2.2.2.1
  have r := Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (show T ≤ X + T + 2 by omega) 2)
  rw [sub_mulVec, ← e] at q
  refine ⟨α, ⟨a.1, a.2.1, impDenIdentity a.2.2 ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))⟩, a.1.2.2.2 _ m, ?_⟩
  rw [_root_.one_div_pow, le_div_iff₀' (by positivity)]
  push_cast at q
  exact le_of_mul_le_mul_left (((mul_assoc _ _ _).symm.trans_le q).trans_eq (mul_one _).symm) (Nat.cast_pos.2 c0)
theorem constInProof_6 (evalEqSuccAbove : AddBoundCondition) (finrankEqProd : MvPolynomialSubgroupCondition_10) : IsNoetherianRingSubmoduleCondition := fun D₀ y₀ t₀ C n => by
  obtain ⟨⟨c₁, h1⟩, c₂, _, -, h2⟩ := evalEqSuccAbove n, finrankEqProd D₀ y₀ t₀ C n
  obtain ⟨c, hc⟩ : PbImpl fun W => (W + W ^ c₁) ^ c₂ := by
    repeat first | exact PbImpl.const _ | exact PbImpl.idImpl | apply PbImpl.add | apply PbImpl.mul | apply PbImpl.pow
  refine ⟨c, (), trivial, fun D ι X t s hn b E Γ Y k v L h => ?_⟩
  obtain ⟨x, polynomialMvPolynomial, p⟩ := h1 D X hn s b.2.2.2.2.1 Γ Y k v L h
  obtain ⟨α, a, q⟩ := h2 D ι X t s hn b E _ x (by positivity) polynomialMvPolynomial
  exact ⟨α, ⟨a.1, a.2.1, impDenIdentity a.2.2 ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))⟩, p x _ (sqNonnegPowerSeries polynomialMvPolynomial.1) q⟩
theorem subringEqOne (evalEqSuccAbove : AddBoundCondition) (finrankEqProd : MvPolynomialSubgroupCondition_10) (topEquivFin : SubsemiringDepAevalIffCondition_2) (mapMapEvalEq : ContainsSpecialLinearAevalIff) : EvalExpCondition := fun D₀ y₀ t₀ C n => by
  obtain ⟨⟨c₁, h1⟩, ⟨c₂, _, -, h2⟩, ⟨c₃, h3⟩, ⟨c₄, _, -, h4⟩, diagonalInProof_6, h5⟩ := evalEqSuccAbove n, finrankEqProd D₀ y₀ t₀ C n, topEquivFin n, mapMapEvalEq D₀ y₀ t₀ C n, mulIdentity_8 n
  obtain ⟨c, hc⟩ : PbImpl fun W => (W + W ^ c₁) ^ c₂ +
    (W + (W ^ c₁ + (W + (W + W ^ c₁) ^ c₂) ^ c₄ + (W + (W + W ^ c₁) ^ c₂ + W ^ c₄) ^ diagonalInProof_6)) ^ c₃ := by
    repeat first | exact PbImpl.const _ | exact PbImpl.idImpl | apply PbImpl.add | apply PbImpl.mul | apply PbImpl.pow
  refine ⟨c, (), trivial, fun D ι X t s hn b E Γ Y k B f L hB h z y m => of_not_not fun o => ?_⟩
  obtain ⟨x, polynomialMvPolynomial, p⟩ := h1 D X hn s b.2.2.2.2.1 Γ Y k f L ⟨h, y, m, o⟩
  obtain ⟨α, a, q⟩ := h2 D ι X t s hn b E _ x (by positivity) polynomialMvPolynomial
  obtain ⟨-, mvPolynomialInProof, -, k1Impl⟩ := h4 D ι X t s hn b E
  obtain ⟨-, -, k1Impl, -, k2Impl⟩ := k1Impl 0
  replace hB := (hc _ (by omega)).trans hB
  dsimp only at hB
  have logLeSubmodule : X + 2 ≤ X + Y + k + 2 := by omega
  have powerSeries : 0 < (X + Y + k + 2) ^ c₁ := by positivity
  generalize X + Y + k + 2 = W at *
  generalize W ^ c₁ = T at *
  have a' := impDenIdentity a.2.2 (Nat.pow_le_pow_left (show X + T + 2 ≤ W + T by omega) c₂)
  generalize (W + T) ^ c₂ = B₁ at *
  have e : α * t 0 * α⁻¹ * α = α * t 0 := by rw [mul_assoc, mul_eq_one_comm.1 (projectiveVarieties a.1), mul_one]
  obtain ⟨i1Impl, -, i2Impl⟩ := k2Impl B₁ _ ⟨α, ⟨a.1, a.2.1, a'⟩, e⟩
  have r1 := Nat.pow_le_pow_left (show X + B₁ + 2 ≤ W + B₁ by omega) c₄
  have r2 := Nat.pow_le_pow_left (show X + B₁ + W ^ c₄ + 2 ≤ W + B₁ + W ^ c₄ by omega) diagonalInProof_6
  obtain ⟨x', q1Impl, q2Impl, q3Impl⟩ := h3 D X hn s b.2.2.2.2.1 (T + (W + B₁) ^ c₄ + (W + B₁ + W ^ c₄) ^ diagonalInProof_6) (fun _ => α * t 0 * α⁻¹)
    (aevalIff_2 α (aevalIff_2 ι y₀)) (by omega) (fun _ => ⟨i1Impl, impDenIdentity i2Impl (by omega), by rw [← aevalIffIdentity _ α, e, aevalIffIdentity, k1Impl]⟩)
    (mulLeMulOfNonnegRightCastLe ((h5 D X hn s b.2.2.2.2.1 B₁ α _ (W ^ c₄) a.1 a').2.2.2.1 (mulLeMulOfNonnegRightCastLe mvPolynomialInProof (Nat.pow_le_pow_left logLeSubmodule _))) (by omega))
  exact p _ x' q (impMonoSubset q2Impl powerSeries (by omega)) (z _ _ ⟨α, ⟨a.1, a.2.1, impDenIdentity a' (by omega)⟩, e⟩ (q3Impl 0)
    (impGcongrSubset q1Impl ((Nat.pow_le_pow_left (by omega) _).trans ((Nat.le_add_left _ _).trans hB))))

section
variable (cn : BasisAevalIdentityCondition) (addBound_3 : F.LieSubmoduleCondition) (kroneckerMapEqTrace : ModelClosedConditionCondition) (nm : PrimrecPrimrecRelCondition_2) (addBoundMinpolyIdentity_2 : SubsemiringDepMatrixCondition) (logLeFinrank : BinaryPolynomialTopCondition) (dec : MatrixLieCondition) (evalBoundInProof : AnalyticOnNhdSubringCondition) (mulIdentity_5 : ConeCondition)
include cn addBound_3 kroneckerMapEqTrace nm addBoundMinpolyIdentity_2 logLeFinrank dec evalBoundInProof mulIdentity_5
theorem addBoundDec (topEquivFin : SubsemiringDepAevalIffCondition_2) : FlipConditionCondition_2 := constOfNotNot (inlGtMulIdentity cn addBound_3 kroneckerMapEqTrace nm addBoundMinpolyIdentity_2 logLeFinrank dec evalBoundInProof mulIdentity_5) topEquivFin
theorem constAddBound_3 (gp : IsHomogeneousAevalCondition) (bijectiveIdentity : SubmoduleMatrixAlgebraicCondition) : IsNoetherianRingSubmoduleCondition := constInProof_6 (inlGtMulIdentity cn addBound_3 kroneckerMapEqTrace nm addBoundMinpolyIdentity_2 logLeFinrank dec evalBoundInProof mulIdentity_5) (isOpenMemTarget gp nm bijectiveIdentity)
theorem addBoundDec_2 (gp : IsHomogeneousAevalCondition) (bijectiveIdentity : SubmoduleMatrixAlgebraicCondition) (topEquivFin : SubsemiringDepAevalIffCondition_2) (mapMapEvalEq : ContainsSpecialLinearAevalIff) : EvalExpCondition := subringEqOne (inlGtMulIdentity cn addBound_3 kroneckerMapEqTrace nm addBoundMinpolyIdentity_2 logLeFinrank dec evalBoundInProof mulIdentity_5) (isOpenMemTarget gp nm bijectiveIdentity) topEquivFin mapMapEvalEq
end
end PureShimura.FixedLocusForms.V

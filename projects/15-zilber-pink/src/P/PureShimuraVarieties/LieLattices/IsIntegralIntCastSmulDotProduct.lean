import P.MumfordTateHeights.SymplecticBlockEmbeddings.PosOfMemPrimeFactorsOne
import P.PureShimuraVarieties.RootsAndWeights.LieMulVecZero
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.RenameEqCoeff
import P.PureShimuraVarieties.HermitianSymmetricDomains.SmulRightCommute
import P.PureShimuraVarieties.ShimuraDatumOperations.MulIdentityAndCongrRight
import P.PureShimuraVarieties.SymplecticEmbeddings.TopologicalClosureCosSqArctan
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.PowSubOneMulLagrange

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.IdealMvPolynomialCondition_12
open Matrix Module Complex PureShimura.L PureShimura.Top.U
open SpecialPointFrobenius (valuationSubringArithmeticAction rtImpl)
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction)
variable {n : ℕ} {D : Dt} {x y : MatrixMvPolynomialCondition D.n ℝ} {U V : CoeffConstantZeroCondition D.n} {a b : MatrixMvPolynomialCondition D.n ℂ}

theorem detMemR {R : Subring ℂ} {G : FlipCondition n ℤ} {e : ℂ} {w : MatrixMvPolynomialCondition n ℂ} (h : ∀ i, e * (G.map (Int.cast : ℤ → ℂ) *ᵥ w) i ∈ R) (i) :
    e * G.det * w i ∈ R := by
  have : G.adjugate.map (Int.castRingHom ℂ) *ᵥ G.map (Int.castRingHom ℂ) *ᵥ w = (G.det : ℂ) • w := by
    rw [mulVec_mulVec, ← Matrix.map_mul, adjugate_mul, ← RingHom.mapMatrix_apply, map_zsmul, map_one, smul_mulVec, one_mulVec,
      Int.cast_smul_eq_zsmul]
  rw [mul_assoc, show (G.det : ℂ) * w i = _ from (congrFun this i).symm, mulVec, dotProduct, Finset.mul_sum]
  exact sum_mem fun j _ => by rw [mul_left_comm]; exact mul_mem (intCast_mem R _) (h j)
def subringInProof_3 {ν : AbsoluteValue ℂ ℝ} (sumLeMul : IsNonarchimedean ν) : Subring ℂ where
  carrier := {a | ν a ≤ 1}
  mul_mem' a b := (ν.map_mul _ _).trans_le (mul_le_one₀ a (ν.nonneg _) b)
  one_mem' := ν.map_one.le
  add_mem' a b := (sumLeMul _ _).trans (max_le a b)
  zero_mem' := ν.map_zero.trans_le zero_le_one
  neg_mem' a := (ν.map_neg _).trans_le a
theorem denCoprime {p : ℕ} (v : MatrixSubmoduleArithmeticAction p) {t : ℚ} (h : v.ν t ≤ 1) : t.den.Coprime p := ((Nat.Prime.coprime_iff_not_dvd v.hp.1).2 fun ⟨s, e⟩ => by
  have u := Top.TopAdjoinIUnionTheory.mvPolynomialIdentity v.sumLeMul v.hp.1 (SpecialPointFrobenius.valuationLePow_4 v) (t := t.num) fun d => v.hp.1.one_lt.ne'
    (Nat.eq_one_of_dvd_coprimes t.reduced (Int.natCast_dvd.1 d) ⟨s, e⟩)
  rw [show (t.num : ℂ) = p * (s * t) by rw [← mul_assoc, ← Nat.cast_mul, ← e]; exact_mod_cast t.den_mul_eq_num.symm, map_mul] at u
  exact ((mul_le_of_le_one_right (v.ν.nonneg _) ((subringInProof_3 v.sumLeMul).mul_mem (natCast_mem (subringInProof_3 v.sumLeMul) s) h)).trans_lt (SpecialPointFrobenius.valuationLePow_4 v)).ne u).symm
theorem metricStrictBound (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) {η : FlipCondition n ℚ} {H : FlipCondition n ℂ} (s : (minpoly ℚ η).Separable) (u : ∀ a ∈ rtImpl η, ‖a‖ = 1) {p p' j : ℕ}
    (v : MatrixSubmoduleArithmeticAction p) (v' : MatrixSubmoduleArithmeticAction p') (h : ∀ a ∈ rtImpl η, v.ν (p * a) ≤ 1) (h' : ∀ a ∈ rtImpl η, v'.ν (p' * a) ≤ 1) {A : FlipCondition n ℤ}
    (hA : A.map (Int.cast : ℤ → ℂ) = ((p * p' : ℕ) : ℂ) ^ j • η.map (Rat.cast : ℚ → ℂ)) {κ : ℂ → ℤ}
    (e : ∀ (a : ℂ) z, η.map (Rat.cast : ℚ → ℂ) *ᵥ z = a • z → H *ᵥ z = (κ a : ℂ) • z) :
    ∃ E : ℤ, E ≠ 0 ∧ E.natAbs ≤ ((p * p' * 2) ^ n) ^ n ∧ ∀ i k, E * H i k ∈ subalgebraInProof_3 (p * p') := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset ℂ, ∀ a, a ∈ T ↔ a ∈ rtImpl η := ⟨_, fun _ => ((minpoly ℚ η).rootSet_finite ℂ).mem_toFinset⟩
  have gam_2 : T.card ≤ n := by
    rw [← Set.ncard_coe_finset, show (T : Set ℂ) = rtImpl η from Set.ext hT]
    exact (Polynomial.ncard_rootSet_le _ ℂ).trans ((Polynomial.natDegree_le_of_dvd η.minpoly_dvd_charpoly
      η.charpoly_monic.ne_zero).trans_eq (η.charpoly_natDegree_eq_dim.trans (Fintype.card_fin n)))
  have t : ∀ a ∈ T, a ∈ subalgebraInProof_3 (p * p') := fun a m =>
    let ⟨z, z0, w⟩ := iffMinpolyRootSet.1 ((hT a).1 m); ⟨j, polynomialEqEval_3 ⟨z, z0, by rw [hA, smul_mulVec, w, smul_smul]⟩⟩
  have l := zeroLocusNeEval s (fun a m => (hT a).2 (iffMinpolyRootSet.2 m)) t (fun i k => ⟨j, (congrArg (IsIntegral ℤ) (congrFun₂ hA i k)).mp
    (isIntegral_intCast _)⟩) (p * p') e
  have m : ∀ R : Subring ℂ, (∀ a ∈ T, ((p * p' : ℕ) : ℂ) * a ∈ R) → ∏ a ∈ T, ∏ b ∈ T.erase a, (((p * p' : ℕ) : ℂ) * (a - b)) ∈ R :=
    fun R h => prod_mem fun a m => prod_mem fun b m' => mul_sub (α := ℂ) _ a b ▸ sub_mem (h a m) (h b (Finset.mem_of_mem_erase m'))
  have q0 := mul_pos v.hp.1.pos v'.hp.1.pos
  obtain ⟨r, hr⟩ := GaloisActionOnPoints.CosAddSinAddTheory.aIdentity_6 a2 (c := ∏ a ∈ T, ∏ b ∈ T.erase a, (((p * p' : ℕ) : ℂ) * (a - b))) fun σ => by
    have w : ∀ a, a ∈ T ↔ σ a ∈ T := fun a => by
      rw [hT, hT]; exact ⟨SpecialPointFrobenius.onePointSubfield_5 σ, fun m => σ.symm_apply_apply a ▸ SpecialPointFrobenius.onePointSubfield_5 σ.symm m⟩
    simp only [map_prod]
    exact Finset.prod_equiv σ.toEquiv w fun a _ => Finset.prod_equiv σ.toEquiv (fun b => by simp [← w]) fun b _ => by simp
  have d := factorialMemSubring (hr ▸ m _ fun a b => mul_mem (natCast_mem _ _) (t a b)) (Nat.Coprime.mul_right
    (denCoprime v (hr ▸ m (subringInProof_3 v.sumLeMul) fun a b => by
      rw [Nat.cast_mul, mul_right_comm]; exact mul_mem (h a ((hT a).1 b)) (natCast_mem _ _)))
    (denCoprime v' (hr ▸ m (subringInProof_3 v'.sumLeMul) fun a b => by
      rw [Nat.cast_mul, mul_assoc]; exact mul_mem (natCast_mem _ _) (h' a ((hT a).1 b)))))
  rw [← Rat.coe_int_num_of_den_eq_one d, Rat.cast_intCast] at hr
  refine ⟨r.num, Int.cast_ne_zero (α := ℂ).1 (hr ▸ Finset.prod_ne_zero_iff.2 fun a _ => Finset.prod_ne_zero_iff.2 fun b m =>
    mul_ne_zero (Nat.cast_ne_zero.2 q0.ne') (sub_ne_zero.2 (Finset.ne_of_mem_erase m).symm)), ?_, hr ▸ l⟩
  have k : ∀ (S : Finset ℂ) (f : ℂ → ℂ) (B : ℕ), 0 < B → S.card ≤ n → (∀ a ∈ S, ‖f a‖ ≤ B) → ‖∏ a ∈ S, f a‖ ≤ (B ^ n : ℕ) :=
    fun S f B b c g => by
      rw [norm_prod, Nat.cast_pow]
      refine le_trans ?_ (pow_le_pow_right₀ (Nat.one_le_cast.2 b) c)
      rw [← Finset.prod_const]
      gcongr with a m
      exact g a m
  have := k T _ _ (by positivity) gam_2 fun a m => k (T.erase a) (fun b => ((p * p' : ℕ) : ℂ) * (a - b)) (p * p' * 2) (by positivity)
    (Finset.card_erase_le.trans gam_2) fun b m' => by
      rw [norm_mul, norm_natCast, Nat.cast_mul (p * p')]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans_eq (by
        rw [u a ((hT a).1 m), u b ((hT b).1 (Finset.mem_of_mem_erase m'))]; norm_num)) (Nat.cast_nonneg _)
  rw [← hr, norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs] at this
  exact_mod_cast this

def prodMemF (x : MatrixMvPolynomialCondition n ℝ) (σ : valuationSubringArithmeticAction) : MatrixMvPolynomialCondition n ℂ := σ ∘ (I • comapIdentity x)
theorem toRingHomIdentity_4 (σ : valuationSubringArithmeticAction) : ad D.L ℂ (prodMemF x σ) = σ.toRingHom.mapMatrix (homogeneousComponentEqBind D.L (comapIdentity x)) := by
  rw [homogeneousComponentEqBind, ← matrixMapSmulEq]; exact (H.MaxStepsIsLeTheory.algebraMapIdentity_2 σ.toRingHom (I • comapIdentity x)).symm
theorem mulIdentity_400 (h : x ∈ D.X) (σ : valuationSubringArithmeticAction) : ad D.L ℂ (prodMemF x σ) * ad D.L ℂ (prodMemF x σ) * ad D.L ℂ (prodMemF x σ) = ad D.L ℂ (prodMemF x σ) := by
  rw [toRingHomIdentity_4, ← map_mul, ← map_mul]; exact congrArg _ (comapIdentity_5 (TorCondition.xMemPts h))
theorem chartMemMem (h : x ∈ submoduleInProof_2 U) (σ : valuationSubringArithmeticAction) : prodMemF x σ ∈ integralBound U := toCMemIntegralBound.2 fun φ => toRMemSubmodule.1 h (φ ∘ₗ σ.toRingHom.toRatAlgHom.toLinearMap ∘ₗ
  LinearMap.mulLeft ℚ I ∘ₗ ofRealHom.toRatAlgHom.toLinearMap)
theorem integralBoundMembership_14 {u} (h : u ∈ U) : subIffIdeal ℂ u ∈ integralBound U := Submodule.subset_span ⟨u, h, rfl⟩
theorem valueEqZero_49 (h : ∀ u ∈ U, ∀ v ∈ V, ad D.L ℚ u *ᵥ v = 0) (m : a ∈ integralBound U) (m' : b ∈ integralBound V) : ad D.L ℂ a *ᵥ b = 0 := by
  have k : ∀ {W : CoeffConstantZeroCondition D.n} {a b}, (∀ v ∈ W, ad D.L ℂ a *ᵥ subIffIdeal ℂ v = 0) → b ∈ integralBound W → ad D.L ℂ a *ᵥ b = 0 := fun {W a b} e c =>
    Submodule.span_le (p := LinearMap.ker (ad D.L ℂ a).mulVecLin).2 (Set.forall_mem_image.2 e) c
  refine k (fun v c => ?_) m'
  rw [mulVecDotProductEq, k (fun u d => ?_) m, neg_zero]
  rw [mulVecDotProductEq, mvPolynomialIdentity_24, mvPolynomialIdentity_22, h u d v c, neg_eq_zero]
  exact funext fun _ => Rat.cast_zero
theorem mvPolynomialNeAeval (h : ad D.L ℂ a *ᵥ b = 0) : ad D.L ℂ a * ad D.L ℂ b = ad D.L ℂ b * ad D.L ℂ a :=
  sub_eq_zero.1 ((mulIdentity_3 a b).symm.trans (by rw [h, valueEqZero]))
theorem mvPolynomialIdentity_79 : isKillingDistinct D.L ℂ = mvPolynomialInProof_5 ℂ (isKillingDistinct D.L ℚ) := Matrix.ext fun i j => by simp [isKillingDistinct, mvPolynomialInProof_5]
theorem castRingHomIdentity_8 : isKillingDistinct D.L ℂ = (isKillingDistinct D.L ℤ).map Int.cast := Matrix.ext fun i j => by simp [isKillingDistinct]
theorem valueEqZero_1142 {S : Set (MatrixMvPolynomialCondition D.n ℂ)} (h : ∀ u ∈ S, a ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ u = 0) (m : b ∈ Submodule.span ℂ S) : a ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ b = 0 :=
  (toBilin'_apply' _ _ _).symm.trans (Submodule.span_le (p := LinearMap.ker (toBilin' (isKillingDistinct D.L ℂ) a)).2
    (fun u c => (toBilin'_apply' _ _ _).trans (h u c)) m)
theorem valueEqZero_1479 {w} (h : ∀ u ∈ U, w ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ u = 0) (m : b ∈ integralBound U) : subIffIdeal ℂ w ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ b = 0 :=
  valueEqZero_1142 (Set.forall_mem_image.2 fun u c => show _ ⬝ᵥ _ *ᵥ subIffIdeal ℂ u = _ by
    rw [mvPolynomialIdentity_79, mvPolynomialIdentity_22, ← Rat.cast_zero, ← h u c]; simp [subIffIdeal, dotProduct]) m
theorem bEqZero_2 (h : D.SubSubmoduleCondition U y) (m : b ∈ integralBound U) (o : ∀ a ∈ integralBound U, b ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ a = 0) : b = 0 := funext fun i =>
  (forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun (TorCondition.wEqZero h (toCMemIntegralBound.1 m φ) fun u c => by
    have := congrArg φ (o _ (integralBoundMembership_14 c))
    rw [mvPolynomialIdentity_79, mvPolynomialIdentity_22, map_zero] at this
    simpa only [dotProduct, subIffIdeal, map_sum, mul_comm (b _), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm _ (φ _),
      Function.comp_apply] using this) i
theorem castRingHomIdentity_9 (u : MatrixMvPolynomialCondition D.n ℤ) : ad D.L ℂ (subIffIdeal ℂ (zeroLocusGt u)) = (ad D.L ℤ u).map Int.cast :=
  ((H.MaxStepsIsLeTheory.algebraMapIdentity_2 (Int.castRingHom ℂ) u).trans (congrArg _ (funext fun _ => (Rat.cast_intCast _).symm))).symm
theorem singleIdentity_62 (i : Fin n) : subIffIdeal ℂ (zeroLocusGt (Pi.single i 1)) = Pi.single i 1 := funext fun j => by
  by_cases d : j = i <;> simp [subIffIdeal, zeroLocusGt, d]
theorem mulIdentity_1435 {N : ℕ} {u u' : MatrixMvPolynomialCondition D.n ℤ} (h : ∀ z ∈ U, ((N : ℚ) • zeroLocusGt u - zeroLocusGt u') ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ z = 0) (m : b ∈ integralBound U) :
    N * (subIffIdeal ℂ (zeroLocusGt u) ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ b) = subIffIdeal ℂ (zeroLocusGt u') ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ b := by
  have := valueEqZero_1479 h m
  rwa [show subIffIdeal ℂ ((N : ℚ) • zeroLocusGt u - zeroLocusGt u') = (N : ℂ) • subIffIdeal ℂ (zeroLocusGt u) - subIffIdeal ℂ (zeroLocusGt u') from funext fun _ => by simp [subIffIdeal],
    sub_dotProduct, smul_dotProduct, sub_eq_zero] at this
theorem matrixNeZero_6 (D : Dt) : (isKillingDistinct D.L ℤ).det ≠ 0 := fun z => detNeZero (R := ℂ) D.mem (by rw [castRingHomIdentity_8, ← Int.cast_det, z, Int.cast_zero])

variable (c : D.FiniteDimensionalStarCondition x)
include c
theorem mulIdentity_837 (m : a ∈ integralBound (D.subDep x)) (m' : b ∈ integralBound (D.subDep x)) : ad D.L ℂ a * ad D.L ℂ b = ad D.L ℂ b * ad D.L ℂ a :=
  mvPolynomialNeAeval (valueEqZero_49 (fun u d v e => c.2.le (Submodule.subset_span ⟨u, d, v, e, rfl⟩)) m m')
theorem mvPolynomialIsHomogeneous_2 (σ : valuationSubringArithmeticAction) : prodMemF x σ ∈ integralBound (D.subDep x) := chartMemMem (subDep_2 c.1).2.2 σ
theorem integralBoundLeSubmodule : integralBound (D.subDep x) ≤ Submodule.span ℂ (Set.range (prodMemF x)) := by
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range (I • comapIdentity x))) := IntermediateField.finiteDimensional_adjoin
    (Set.forall_mem_range.2 fun i => (IsIntegral.of_pow two_pos ((congrArg _ I_sq).mpr isIntegral_one.neg)).mul (H.MaxStepsIsLeTheory.isIntegralComapIdentity c i))
  have : D.subDep x ≤ D.subDep x ⊓ ((Submodule.span ℂ (Set.range (prodMemF x))).restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _) :=
    sInf_le ⟨fun u d v e => bot_le (α := CoeffConstantZeroCondition D.n) (c.2.le (Submodule.subset_span ⟨u, d.1, v, e.1, rfl⟩)),
      toRMemSubmodule.2 fun φ => ⟨toRMemSubmodule.1 (subDep_2 c.1).2.2 φ, (congrArg (· ∈ Submodule.span ℂ (Set.range (prodMemF x)))
        (funext fun i => by simp [comapIdentity])).mp (algebraMapIdentity_4 (z := I • comapIdentity x) _ (ext' _)
          (fun i => IntermediateField.subset_adjoin ℚ (Set.range (I • comapIdentity x)) ⟨i, rfl⟩) (φ ∘ₗ imLm.restrictScalars ℚ))⟩⟩
  exact Submodule.span_le.2 (Set.forall_mem_image.2 fun u d => (this d).2)
theorem linearIndependentMemSubmodule : ∃ s ≤ D.n, ∃ τ : Fin s → valuationSubringArithmeticAction, LinearIndependent ℂ (prodMemF x ∘ τ) ∧ integralBound (D.subDep x) ≤ Submodule.span ℂ (Set.range (prodMemF x ∘ τ)) ∧
    ∀ b ∈ integralBound (D.subDep x), (∀ i, prodMemF x (τ i) ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ b = 0) → b = 0 := by
  obtain ⟨f, f1, f2, f3Impl⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range (prodMemF x))
  choose τ hτ using f1
  obtain rfl : prodMemF x ∘ τ = f := funext hτ
  have := (integralBoundLeSubmodule c).trans f2.ge
  exact ⟨_, (Submodule.finrank_le _).trans_eq (finrank_fin_fun ℂ), τ, f3Impl, this, fun b m o => bEqZero_2 (submoduleSpanInduction (subDep_2 c.1)) m
    fun a d => valueEqZero_1142 (Set.forall_mem_range.2 fun i => (traceIdentityTraceMulCommEq _ _).trans (o i)) (this d)⟩
theorem cardEqT (σ τ : valuationSubringArithmeticAction) : ∃ t : ℤ, |t| ≤ D.n ∧ prodMemF x σ ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ prodMemF x τ = t :=
  traceIdentity (prodMemF x σ) (prodMemF x τ) ▸ traceIdentity_4 (mulIdentity_400 c.1 σ) (mulIdentity_400 c.1 τ) (mulIdentity_837 c (mvPolynomialIsHomogeneous_2 c σ) (mvPolynomialIsHomogeneous_2 c τ))
theorem rangeLePow_2 : (Set.range (prodMemF x)).Finite ∧ (Set.range (prodMemF x)).ncard ≤ (2 * D.n + 1) ^ D.n := by
  classical
  obtain ⟨s, l, τ, -, -, sp⟩ := linearIndependentMemSubmodule c
  choose g g1 g2 using cardEqT c
  have m : Set.MapsTo (fun w i => prodMemF x (τ i) ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ w) (Set.range (prodMemF x))
      ((Fintype.piFinset fun _ : Fin s => Finset.Icc (-D.n : ℤ) D.n).image fun t i => (t i : ℂ)) := by
    rintro _ ⟨σ, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨fun i => g (τ i) σ, Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (g1 _ _)),
      funext fun i => (g2 _ _).symm⟩)
  have i : Set.InjOn (fun w i => prodMemF x (τ i) ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ w) (Set.range (prodMemF x)) := by
    rintro _ ⟨σ, rfl⟩ _ ⟨ρ, rfl⟩ e
    exact sub_eq_zero.1 (sp _ (sub_mem (mvPolynomialIsHomogeneous_2 c σ) (mvPolynomialIsHomogeneous_2 c ρ)) fun i => by
      rw [mulVec_sub, dotProduct_sub]; exact sub_eq_zero.2 (congrFun e i))
  refine ⟨(Finset.finite_toSet _).of_injOn m i, (Set.ncard_le_ncard_of_injOn _ m i).trans ((Set.ncard_coe_finset _).trans_le
    (Finset.card_image_le.trans ?_))⟩
  rw [Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, Fintype.card_fin]
  exact (Nat.pow_le_pow_left (by omega) s).trans (Nat.pow_le_pow_right (Nat.succ_pos _) l)
variable {N : ℕ} (d : D.MatrixSubmoduleCondition (D.subDep x) N)
include d
theorem isIntegralDet_3 (σ : valuationSubringArithmeticAction) (i) : IsIntegral ℤ (N * (isKillingDistinct D.L ℤ).det * prodMemF x σ i) :=
  detMemR (R := (integralClosure ℤ ℂ).toSubring) (fun j => by
    obtain ⟨u, u1, primrecGtUnpair⟩ := d.2 (Pi.single j 1)
    have := mulIdentity_1435 primrecGtUnpair (mvPolynomialIsHomogeneous_2 c σ)
    rw [singleIdentity_62, single_dotProduct, one_mul, traceIdentityTraceMulCommEq, traceIdentity] at this
    rw [← castRingHomIdentity_8, this]
    exact intermediateFieldMemHomogeneous (mulIdentity_400 c.1 σ) (mulIdentity_837 c (mvPolynomialIsHomogeneous_2 c σ) (integralBoundMembership_14 u1)) fun a e => polynomialEqEval_3 (castRingHomIdentity_9 u ▸ e)) i
theorem factorialIdentity_11 : ValuationSubringIdealCondition {a | ∃ σ i, prodMemF x σ i = a} ((2 * D.n).factorial * (N * (isKillingDistinct D.L ℤ).det).natAbs) := by
  refine ⟨mul_pos (Nat.factorial_pos _) (Int.natAbs_pos.2 (mul_ne_zero (Nat.cast_ne_zero.2 d.1.ne') (matrixNeZero_6 D))), ?_⟩
  rintro l O σ p v e z _ ⟨ρ, i, rfl⟩
  obtain ⟨s, -, τ, -, -, sp⟩ := linearIndependentMemSubmodule c
  refine congrFun (sub_eq_zero.1 (sp _ (sub_mem (mvPolynomialIsHomogeneous_2 c (ρ.trans σ)) (mvPolynomialIsHomogeneous_2 c ρ)) fun j => ?_)) i
  obtain ⟨t, t1, t2⟩ := cardEqT c (τ j) (ρ.trans σ)
  obtain ⟨t', hBLeMax, hCLeMax⟩ := cardEqT c (τ j) ρ
  have i := isIntegralDet_3 c d
  rw [← Int.cast_natCast, ← Int.cast_mul] at i
  generalize N * (isKillingDistinct D.L ℤ).det = m at *
  have k : prodMemF x (τ j) ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ (prodMemF x (ρ.trans σ) - prodMemF x ρ) = (t - t' : ℤ) := by
    rw [mulVec_sub, dotProduct_sub, t2, hCLeMax, Int.cast_sub]
  have := valuationEqOne O p v (t := m * (m * (t - t'))) (by
    rw [Int.cast_mul, Int.cast_mul, ← k, ← smul_eq_mul, ← smul_eq_mul, ← dotProduct_smul (m : ℂ) (prodMemF x (τ j)), ← smul_dotProduct,
      ← mulVec_smul, dotProduct_mulVec]
    refine O.valuation.map_sum_lt one_ne_zero fun a _ => ?_
    rw [map_mul]
    refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (sum_mem fun b _ =>
      mul_mem (xMemO O (i _ b)) (intCast_mem O _)))).trans_lt ?_
    simpa [prodMemF, mul_sub] using valuationLtOne_6 e (i ρ a))
  have q := Nat.prime_iff_prime_int.1 p
  have z' : ¬ (l : ℤ) ∣ m := fun w => z ((Int.natCast_dvd.1 w).mul_left _)
  rw [k, Int.eq_zero_of_abs_lt_dvd ((q.dvd_or_dvd ((q.dvd_or_dvd this).resolve_left z')).resolve_left z') (by
    have := not_le.1 fun w => z ((p.dvd_factorial.2 w).mul_right _)
    have := abs_sub t t'
    omega), Int.cast_zero]
theorem den {q : ℕ} (co : N.Coprime q) {E : ℤ} (subalgebraInProof_4 : E ≠ 0) (h : ∀ i j, E * homogeneousComponentEqBind D.L (comapIdentity x) i j ∈ subalgebraInProof_3 q) :
    ∃ N' ≤ D.n.factorial * (D.n + 1) ^ D.n * (isKillingDistinct D.L ℤ).det.natAbs * E.natAbs ^ 2, D.MatrixSubmoduleCondition (D.subDep x) N' := by
  obtain ⟨s, l, τ, li, sp, hEqInProof_40⟩ := linearIndependentMemSubmodule c
  choose g g1 g2 using cardEqT c
  have kw : ∀ σ u, E * (subIffIdeal ℂ (zeroLocusGt u) ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ prodMemF x σ) ∈ subalgebraInProof_3 q := fun σ u => by
    simp only [traceIdentity, castRingHomIdentity_9, toRingHomIdentity_4, trace, diag_apply, mul_apply, Finset.mul_sum, mul_left_comm (E : ℂ)]
    exact sum_mem fun i _ => sum_mem fun j _ => mul_mem (intCast_mem _ _) (by simpa using squarefreeAlgebraMap σ (h j i))
  have ww := fun σ => detMemR (G := isKillingDistinct D.L ℤ) (w := prodMemF x σ) fun j => by
    simpa only [singleIdentity_62, single_dotProduct, one_mul, castRingHomIdentity_8] using kw σ (Pi.single j 1)
  have G : ∀ t i, ((of fun i j => g (τ i) (τ j)).map (Int.cast : ℤ → ℂ) *ᵥ t) i =
      prodMemF x (τ i) ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ ∑ j, t j • (prodMemF x ∘ τ) j := fun t i => by
    simp only [mulVec_sum, dotProduct_sum, mulVec_smul, dotProduct_smul, Function.comp_apply, g2, smul_eq_mul, mul_comm (t _)]
    rfl
  have submonoidInProof : |(of fun i j => g (τ i) (τ j)).det| ≤ _ := det_le (abv := AbsoluteValue.abs) fun i j => g1 (τ i) (τ j)
  generalize (of fun i j => g (τ i) (τ j)) = Γ at G submonoidInProof
  have EvalEvalCondition : Γ.det ≠ 0 := fun z => by
    obtain ⟨t, t0, e⟩ := (exists_mulVec_eq_zero_iff (M := Γ.map (Int.cast : ℤ → ℂ))).2 (by rw [← Int.cast_det, z, Int.cast_zero])
    exact t0 (funext (Fintype.linearIndependent_iff.1 li t (hEqInProof_40 _ (sum_mem fun j _ => Submodule.smul_mem _ _ (mvPolynomialIsHomogeneous_2 c _))
      fun i => (G t i).symm.trans (congrFun e i))))
  have inlInr_2 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d.1.ne'
  refine ⟨(E * Γ.det * (E * (isKillingDistinct D.L ℤ).det)).natAbs, ?_, Int.natAbs_pos.2 (mul_ne_zero (mul_ne_zero subalgebraInProof_4 EvalEvalCondition) (mul_ne_zero subalgebraInProof_4 (matrixNeZero_6 D))),
    fun u => ?_⟩
  · have : Γ.det.natAbs ≤ D.n.factorial * (D.n + 1) ^ D.n := le_trans (by
      rw [Fintype.card_fin, ← Int.natCast_natAbs, nsmul_eq_mul] at submonoidInProof; exact_mod_cast submonoidInProof) (Nat.mul_le_mul (Nat.factorial_le l)
        ((Nat.pow_le_pow_left D.n.le_succ s).trans (Nat.pow_le_pow_right D.n.succ_pos l)))
    simp only [Int.natAbs_mul]
    exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this))
  obtain ⟨u', u1, primrecGtUnpair⟩ := d.2 u
  obtain ⟨t, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (sp (integralBoundMembership_14 ((D.subDep x).smul_mem (N : ℚ)⁻¹ u1)))
  have t1 := detMemR (R := subalgebraInProof_3 q) (G := Γ) (e := E) (w := t) fun i => by
    rw [G, e, traceIdentityTraceMulCommEq, show subIffIdeal ℂ ((N : ℚ)⁻¹ • zeroLocusGt u') = (N : ℂ)⁻¹ • subIffIdeal ℂ (zeroLocusGt u') from funext fun _ => by simp [subIffIdeal], smul_dotProduct,
      ← mulIdentity_1435 primrecGtUnpair (mvPolynomialIsHomogeneous_2 c _), smul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 d.1.ne')]
    exact kw _ u
  have t2 : ∀ i, ((E * Γ.det * (E * (isKillingDistinct D.L ℤ).det) : ℤ) : ℂ) * subIffIdeal ℂ ((N : ℚ)⁻¹ • zeroLocusGt u') i ∈ subalgebraInProof_3 q := fun i => by
    rw [← e, Finset.sum_apply, Finset.mul_sum]
    exact sum_mem fun j _ => by
      convert mul_mem (t1 j) (ww (τ j) i) using 1
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul]; push_cast; ring
  generalize E * Γ.det * (E * (isKillingDistinct D.L ℤ).det) = m at t2
  have t3Impl : zeroLocusGt (fun i => (((m.natAbs : ℚ) • (N : ℚ)⁻¹ • zeroLocusGt u') i).num) = (m.natAbs : ℚ) • (N : ℚ)⁻¹ • zeroLocusGt u' := funext fun i =>
    Rat.coe_int_num_of_den_eq_one (factorialMemSubring (q := q) (by
      rw [Nat.cast_natAbs]
      rcases abs_choice m with w | w <;> rw [w]
      · simpa [subIffIdeal] using t2 i
      · simpa [subIffIdeal] using t2 i) (co.coprime_dvd_left (lamDvdS (by
        convert isIntegral_intCast (R := ℤ) (B := ℂ) (m.natAbs * u' i) using 1
        have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 d.1.ne'
        simp only [zeroLocusGt, Pi.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_inv, Rat.cast_intCast, Int.cast_mul,
          Int.cast_natCast]
        field_simp))))
  refine ⟨_, t3Impl ▸ (D.subDep x).smul_mem _ ((D.subDep x).smul_mem _ u1), fun z w => ?_⟩
  rw [t3Impl, ← smul_sub, ← inv_smul_smul₀ inlInr_2 (zeroLocusGt u), ← smul_sub, smul_dotProduct, smul_dotProduct, primrecGtUnpair z w, smul_zero, smul_zero]
end PureShimura.IdealMvPolynomialCondition_12

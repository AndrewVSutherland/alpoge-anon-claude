import P.PureShimuraVarieties.ShimuraDatumOperations.MulIdentityAndCongrRight
import P.PureShimuraVarieties.LieLattices.SubmoduleMatrixBinaryPolynomial

set_option autoImplicit false
noncomputable section
namespace PureShimura
open Matrix Complex MvPolynomial
open SiegelModularVarieties (IdealIndRenameBindData PrimesPminLogPminData MvPolynomialMetricCondition existsNeZeroInjective ex)
namespace TorCondition
open PureShimura.L
variable {n : ℕ} {D : Dt} {U : CoeffConstantZeroCondition D.n} {x y : MatrixMvPolynomialCondition D.n ℝ}

theorem piFiniteIccLe {ι κ : Type} [Finite ι] [Finite κ] (B : ℝ) : {v : ι → κ → ℤ | ∀ i j, |(v i j : ℝ)| ≤ B}.Finite :=
  (Set.Finite.pi' fun _ : ι => Set.Finite.pi' fun _ : κ => Set.finite_Icc (-⌈B⌉) ⌈B⌉).subset fun v h i j =>
    abs_le.1 (by exact_mod_cast (h i j).trans (Int.le_ceil B))
theorem aMemW_3 {W : CoeffConstantZeroCondition n} (h : ∀ a, zeroLocusGt a ∈ W) (a : MatrixMvPolynomialCondition n ℚ) : a ∈ W := by
  rw [pi_eq_sum_univ' a]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  convert h (Pi.single i 1) using 1
  funext j; simp [zeroLocusGt, Pi.single_apply]
theorem find (leCiSupBddAboveRangeLe : LieDerivationCondition) : F.RelBoundSubmoduleSubmoduleCondition_2 := by
  intro D P c N c0
  obtain ⟨C, hC⟩ := leCiSupBddAboveRangeLe D P c c0
  refine ((piFiniteIccLe (C * N ^ 2)).image fun v : FlipCondition D.n ℤ =>
    LinearMap.range (v.map (Int.cast : ℤ → ℚ)).mulVecLin).subset ?_
  rintro U ⟨d, y, r, o⟩
  obtain ⟨v, b, h⟩ := hC U y N r o d
  have m : ∀ a, v.map (Int.cast : ℤ → ℚ) *ᵥ a ∈ U := aMemW_3 (W := U.comap (v.map (Int.cast : ℤ → ℚ)).mulVecLin)
    fun a => by rw [Submodule.mem_comap, mulVecLin_apply, ← castInProof]; exact (h a).1
  refine ⟨v, b, le_antisymm (by rintro _ ⟨a, rfl⟩; exact m a) fun a ha => ⟨(N : ℚ)⁻¹ • a, ?_⟩⟩
  have z := wEqZero o (sub_mem (U.smul_mem (N : ℚ) ha) (m a)) fun w hw => by
    have := aMemW_3 (W := LinearMap.ker ((Matrix.toLinearMap₂' ℚ (isKillingDistinct D.L ℚ)).flip w ∘ₗ
      ((N : ℚ) • LinearMap.id - (v.map (Int.cast : ℤ → ℚ)).mulVecLin))) (fun a => by
        have := (h a).2 w hw
        rw [castInProof] at this
        exact (Matrix.toLinearMap₂'_apply' _ _ _).trans this) a
    exact (Matrix.toLinearMap₂'_apply' _ _ _).symm.trans this
  rw [map_smul, mulVecLin_apply, ← sub_eq_zero.1 z, inv_smul_smul₀ (Nat.cast_ne_zero.2 d.1.ne')]

theorem rangeBound_2 {Q : FlipCondition n ℝ} (h : Q.PosDef) (u v : MatrixMvPolynomialCondition n ℝ) : (u ⬝ᵥ Q *ᵥ v) ^ 2 ≤ (u ⬝ᵥ Q *ᵥ u) * (v ⬝ᵥ Q *ᵥ v) := by
  have s : v ⬝ᵥ Q *ᵥ u = u ⬝ᵥ Q *ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, ← conjTranspose_eq_transpose_of_trivial, h.1.eq, dotProduct_comm]
  have := discrim_le_zero (a := u ⬝ᵥ Q *ᵥ u) (b := 2 * (u ⬝ᵥ Q *ᵥ v)) (c := v ⬝ᵥ Q *ᵥ v) fun t => by
    have := h.posSemidef.dotProduct_mulVec_nonneg (t • u + v)
    simp only [star_trivial, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, s] at this
    linarith
  rw [discrim] at this; linarith
theorem powLeMul_43 (h : x ∈ D.X) (u v : MatrixMvPolynomialCondition D.n ℝ) :
    (u ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ v) ^ 2 ≤ (u ⬝ᵥ D.summableGtExp x *ᵥ u) * (v ⬝ᵥ D.summableGtExp x *ᵥ v) := by
  have := rangeBound_2 (posDefInProof h) u (matrixInProof_21 D.L x *ᵥ v)
  rwa [traceIdentity_2 u (_ *ᵥ v), traceIdentity_2 (_ *ᵥ v), mulVec_mulVec v (matrixInProof_21 D.L x), matrixEqOne_6 (xMemPts h).1, one_mulVec, neg_sq,
    traceIdentityTraceMulCommEq (_ *ᵥ v), ← traceIdentity_2 v] at this
def cardIdentity_2 (a : MatrixMvPolynomialCondition n ℤ) : MatrixMvPolynomialCondition n ℝ := isAdicCompleteIdeal (zeroLocusGt a)
theorem cardIdentityCast (γ : memPts n) (a : MatrixMvPolynomialCondition n ℤ) : cardIdentity_2 (γ.1 *ᵥ a) = idealIdentity ℝ γ *ᵥ cardIdentity_2 a := by
  funext i; simp [cardIdentity_2, isAdicCompleteIdeal, zeroLocusGt, mulVec, dotProduct]
theorem logHeightBound (s2 : SiegelModularVarieties.S2Impl) (P : memPts D.n) {c : ℝ} (c0 : 0 < c) {ν : ℝ} (n0 : 0 ≤ ν) : ∃ B : ℝ, ∀ x, D.KillingFormToSubmoduleCondition P c x →
    ∀ (ι : Type) (b : ι → MatrixMvPolynomialCondition D.n ℤ), (∀ l, cardIdentity_2 (b l) ⬝ᵥ D.summableGtExp x *ᵥ cardIdentity_2 (b l) ≤ ν) →
      (∀ l, matrixInProof_21 D.L x *ᵥ cardIdentity_2 (b l) ∈ Submodule.span ℝ (Set.range fun l => cardIdentity_2 (b l))) →
        ∀ l j, |((P⁻¹.1 *ᵥ b l) j : ℝ)| ≤ B := by
  obtain ⟨C, hC⟩ := s2 (Fin D.n) c c0
  refine ⟨√(C * ν * ((ν + 1) / c)), ?_⟩
  rintro x ⟨hx, χ, w⟩ ι b hb st l j
  have e : idealIdentity ℝ P *ᵥ cardIdentity_2 (P⁻¹.1 *ᵥ b l) = cardIdentity_2 (b l) := by rw [cardIdentityCast, mulVec_mulVec, (idealIdentityIdentity P).1, one_mulVec]
  have q : ∀ u v, u ⬝ᵥ ((idealIdentity ℝ P)ᵀ * D.summableGtExp x * idealIdentity ℝ P) *ᵥ v = (idealIdentity ℝ P *ᵥ u) ⬝ᵥ D.summableGtExp x *ᵥ idealIdentity ℝ P *ᵥ v := fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose]
  have := hC _ χ (cardIdentity_2 (P⁻¹.1 *ᵥ b l)) ((ν + 1) / c) ν w (by positivity) (by rw [q, e]; exact hb l) (fun i hi => by
    have s1 : cardIdentity_2 (Pi.single i 1 : MatrixMvPolynomialCondition D.n ℤ) = Pi.single i 1 := by
      funext j; simp only [cardIdentity_2, isAdicCompleteIdeal, zeroLocusGt, Pi.single_apply]; split_ifs <;> simp
    refine ((one_mul _).symm.trans (single_dotProduct _ 1 i).symm).trans ?_
    rw [q, e, traceIdentity_2, neg_eq_zero]
    refine (Matrix.toLinearMap₂'_apply' _ _ _).symm.trans ((Submodule.span_le (p := LinearMap.ker
      (Matrix.toLinearMap₂' ℝ (isKillingDistinct D.L ℝ) (idealIdentity ℝ P *ᵥ Pi.single i 1)))).2 ?_ (st l))
    rintro _ ⟨m, rfl⟩
    refine (Matrix.toLinearMap₂'_apply' _ _ _).trans ?_
    have a := powLeMul_43 hx (idealIdentity ℝ P *ᵥ Pi.single i 1) (cardIdentity_2 (b m))
    have a1 : c * ((idealIdentity ℝ P *ᵥ Pi.single i 1) ⬝ᵥ D.summableGtExp x *ᵥ idealIdentity ℝ P *ᵥ Pi.single i 1) ≤ χ i := by
      rw [← q]
      exact le_trans (mul_le_mul_of_nonneg_left (by simpa using le_abs_self _) c0.le) (w.2.2.1 i i)
    have a2 := (posDefInProof hx).posSemidef.dotProduct_mulVec_nonneg (idealIdentity ℝ P *ᵥ Pi.single i 1)
    rw [star_trivial] at a2
    obtain ⟨z, hz⟩ : ∃ z : ℤ, (idealIdentity ℝ P *ᵥ Pi.single i 1) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ cardIdentity_2 (b m) = z :=
      ⟨(P.1 *ᵥ Pi.single i 1) ⬝ᵥ isKillingDistinct D.L ℤ *ᵥ b m, by
        rw [← s1, ← cardIdentityCast]; simp [cardIdentity_2, isAdicCompleteIdeal, zeroLocusGt, isKillingDistinct, dotProduct, mulVec]⟩
    rw [hz] at a ⊢
    rw [div_mul_eq_mul_div, div_lt_one c0] at hi
    have a3 : (z : ℝ) ^ 2 < 1 := lt_of_mul_lt_mul_left (a := c) (by
      nlinarith [mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_left (hb m) a2)) c0.le,
        mul_le_mul_of_nonneg_right a1 n0, w.2.1 i]) c0.le
    have a4Impl : z ^ 2 < 1 := by exact_mod_cast a3
    exact_mod_cast (by nlinarith : z = 0)) j
  exact Real.abs_le_sqrt (by simpa [cardIdentity_2, isAdicCompleteIdeal, zeroLocusGt] using this)
theorem submoduleBound_45 (V : CoeffConstantZeroCondition n) : ∃ (s : ℕ) (z : Fin s → MatrixMvPolynomialCondition n ℤ), (∀ i, zeroLocusGt (z i) ∈ V) ∧
    submoduleInProof_2 V ≤ Submodule.span ℝ (Set.range fun i => cardIdentity_2 (z i)) := by
  obtain ⟨s, t, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian V)
  choose d hd using fun i => IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) (t i)
  choose z hz using hd
  have e : ∀ i, zeroLocusGt (z i) = ((d i : ℤ) : ℚ) • t i := fun i => funext fun j => by simpa [zeroLocusGt] using hz i j
  refine ⟨s, z, fun i => e i ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), Submodule.span_le.2 ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 ha
  refine (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨fun i => (r i : ℝ) / ((d i : ℤ) : ℝ), funext fun j => ?_⟩
  simp only [cardIdentity_2, e, isAdicCompleteIdeal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ((d i : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero (d i))
  field_simp
theorem valueEqZero_120 {a z : MatrixMvPolynomialCondition D.n ℝ} (ha : a ∈ submoduleInProof_2 U) (hz : z ∈ submoduleInProof_2 (D.cenImpl U)) : ad D.L ℝ a *ᵥ z = 0 := by
  rw [mulVecDotProductEq, neg_eq_zero]
  refine submoduleIdentity_3 (ad D.L ℝ z).mulVecLin ⊥ (fun b hb => ?_) ha
  rw [Submodule.mem_bot, mulVecLin_apply, mulVecDotProductEq, neg_eq_zero]
  refine submoduleIdentity_3 (ad D.L ℝ (isAdicCompleteIdeal b)).mulVecLin ⊥ (fun w hw => ?_) hz
  have : ad D.L ℚ b *ᵥ w = 0 := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hw b) hb
  rw [Submodule.mem_bot, mulVecLin_apply, matrixIdentity_12, ← matrixIdentity_113, this]
  funext i; simp [isAdicCompleteIdeal]
theorem matrixIdentity_241 (o : D.SubSubmoduleCondition (D.cenImpl U) y) (h : x - y ∈ submoduleInProof_2 U) {z : MatrixMvPolynomialCondition D.n ℝ} (hz : z ∈ submoduleInProof_2 (D.cenImpl U)) :
    matrixInProof_21 D.L x *ᵥ z = matrixInProof_21 D.L y *ᵥ z := by
  have e : ∀ z ∈ submoduleInProof_2 (D.cenImpl U), ad D.L ℝ x *ᵥ z = ad D.L ℝ y *ᵥ z := fun z hz => by
    rw [← sub_eq_zero, ← sub_mulVec, ← subIdentity]; exact valueEqZero_120 h hz
  simp only [matrixInProof_21, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
  rw [e z hz, e _ (submoduleMembership_21 o hz)]

theorem addBoundSubmoduleBound (s2 : SiegelModularVarieties.S2Impl) (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (fd : F.RelBoundSubmoduleSubmoduleCondition_2) : F.RelBoundSubmoduleSubmoduleCondition := by
  intro D P c U y c0 o
  obtain ⟨⟨N, d⟩, -, ⟨a, ha, hz⟩, optionEquivLeftEqPolynomial, -⟩ := addBound_3 D U y o
  obtain ⟨s, z, idealEqTop, sp⟩ := submoduleBound_45 (D.cenImpl U)
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (sp hz)
  obtain ⟨B, hB⟩ := logHeightBound s2 P c0 (ν := ∑ i, |cardIdentity_2 (z i) ⬝ᵥ D.summableGtExp y *ᵥ cardIdentity_2 (z i)|) (by positivity)
  refine ((fd D P c N c0).image2 (fun U' (w : Fin s → MatrixMvPolynomialCondition D.n ℤ) => D.submoduleSubmodule U' (∑ i, r i • cardIdentity_2 (P.1 *ᵥ w i)))
    (piFiniteIccLe B)).subset ?_
  rintro _ ⟨⟨γ, h, rfl⟩, _, ⟨x, hx, rfl⟩, fractionRingAlgebraMap⟩
  have hm : MvPolynomialIsHomogeneousCondition D.L (idealIdentity ℝ γ) := idealIdentityIdentity_3 h
  have polynomialMvPolynomial : ∀ i, matrixInProof_21 D.L (arithmeticAction γ x) *ᵥ cardIdentity_2 (γ.1 *ᵥ z i) = idealIdentity ℝ γ *ᵥ matrixInProof_21 D.L y *ᵥ cardIdentity_2 (z i) := fun i => by
    rw [cardIdentityCast, show arithmeticAction γ x = idealIdentity ℝ γ *ᵥ x from rfl, hm.matrixInProof_21 (idealIdentityIdentity γ).1, mulVec_mulVec, mul_assoc, (idealIdentityIdentity γ).2, mul_one,
      ← mulVec_mulVec, cardIdentity_2, matrixIdentity_241 optionEquivLeftEqPolynomial hx.2 (toRMemSubmodule (idealEqTop i))]
  refine ⟨_, ⟨mulVecLinInProof h d, _, fractionRingAlgebraMap, (algebraicIndependentEqZero lv mulVecLinArithmeticAction h ((dimInProof_3 D U y o).1 x hx).1).1⟩, fun i => P⁻¹.1 *ᵥ γ.1 *ᵥ z i,
    hB _ fractionRingAlgebraMap _ _ (fun i => ?_) fun i => ?_, ?_⟩
  · rw [traceIdentity_2, polynomialMvPolynomial, cardIdentityCast, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec _ (idealIdentity ℝ γ)ᵀ,
      mulVec_mulVec _ (_ * _) (idealIdentity ℝ γ), idealIdentityIdentity_4 h, ← traceIdentity_2]
    exact (le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |cardIdentity_2 (z i) ⬝ᵥ D.summableGtExp y *ᵥ cardIdentity_2 (z i)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  · rw [polynomialMvPolynomial]
    refine (Submodule.span_le (p := Submodule.comap (idealIdentity ℝ γ).mulVecLin
      (Submodule.span ℝ (Set.range fun l => cardIdentity_2 (γ.1 *ᵥ z l))))).2 ?_ (sp (matrixMemSubmodule optionEquivLeftEqPolynomial (toRMemSubmodule (idealEqTop i))))
    rintro _ ⟨l, rfl⟩
    exact Submodule.subset_span ⟨l, cardIdentityCast _ _⟩
  · rw [(algebraicIndependentEqZero lv mulVecLinArithmeticAction h o).2.1]
    refine (matrixIdentity_28 ?_).symm
    have : ∑ i, r i • cardIdentity_2 (P.1 *ᵥ P⁻¹.1 *ᵥ γ.1 *ᵥ z i) = idealIdentity ℝ γ *ᵥ (y - a) := by
      rw [← hr, mulVec_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [mulVec_mulVec _ P.1, Units.mul_inv, one_mulVec, cardIdentityCast, mulVec_smul]
    rw [this, mulVec_sub, show arithmeticAction γ y = idealIdentity ℝ γ *ᵥ y from rfl, sub_sub_cancel]
    exact arithmeticActionMemSubmodule ha

theorem valuePos_239 {K : Set (MatrixMvPolynomialCondition D.n ℝ)} (kX : K ⊆ D.X) (toSubringInProof : IsCompact K) : ∃ c, 0 < c ∧ ∀ x ∈ K, D.KillingFormToSubmoduleCondition 1 c x := by
  have caImpl : Continuous fun x : MatrixMvPolynomialCondition D.n ℝ => ad D.L ℝ x := (matrixInProof_14 D.L ℝ).continuous_of_finiteDimensional
  have cm : Continuous D.summableGtExp := (continuous_const.mul (continuous_const.add ((caImpl.pow 2).const_smul (2 : ℝ)))).neg
  obtain ⟨a, a0, ha⟩ := (toSubringInProof.prod (isCompact_sphere (0 : MatrixMvPolynomialCondition D.n ℝ) 1)).exists_forall_le'
    (f := fun p => p.2 ⬝ᵥ D.summableGtExp p.1 *ᵥ p.2) (a := 0)
    (continuous_snd.dotProduct ((cm.comp continuous_fst).matrix_mulVec continuous_snd)).continuousOn fun p hp =>
      (posDefInProof (kX hp.1)).dotProduct_mulVec_pos (ne_zero_of_mem_sphere one_ne_zero ⟨p.2, hp.2⟩)
  obtain ⟨B, hB⟩ := toSubringInProof.exists_bound_of_continuousOn (f := fun x i j => D.summableGtExp x i j) cm.continuousOn
  refine ⟨min (a / (D.n + 1)) (|B| + 1)⁻¹, by positivity, fun x hx => ⟨kX hx, fun _ => 1, ?_⟩⟩
  rw [show (1 : memPts D.n).1.map (Int.cast : ℤ → ℝ) = 1 from idealIdentityEqOne, transpose_one, one_mul, mul_one]
  refine ⟨(conjTranspose_eq_transpose_of_trivial _).symm.trans (posDefInProof (kX hx)).1, fun _ => one_pos, fun i j => ?_,
    fun m => ?_⟩
  · have : |D.summableGtExp x i j| ≤ |B| + 1 := (((norm_le_pi_norm _ j).trans (norm_le_pi_norm (fun i j => D.summableGtExp x i j) i)).trans
      ((hB x hx).trans (le_abs_self B))).trans (lt_add_one _).le
    exact (mul_le_mul (min_le_right _ _) this (abs_nonneg _) (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))
  · by_cases m0 : m = 0
    · simp [m0]
    have p := norm_pos_iff.2 m0
    have := ha (x, ‖m‖⁻¹ • m) ⟨hx, by simp [norm_smul, p.ne']⟩
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at this
    rw [← mul_assoc, ← mul_inv, le_inv_mul_iff₀ (mul_pos p p)] at this
    have s : ∑ i, 1 * m i ^ 2 ≤ (D.n + 1) * (‖m‖ * ‖m‖) :=
      (Finset.sum_le_card_nsmul _ _ (‖m‖ * ‖m‖) fun i _ => by
        rw [one_mul, ← sq_abs, sq]; exact mul_self_le_mul_self (abs_nonneg _) (norm_le_pi_norm m i)).trans (by
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; nlinarith)
    refine (mul_le_mul (min_le_left _ _) s (by positivity) (by positivity)).trans (le_trans (le_of_eq ?_) this)
    field_simp
theorem evalEqFderiv (lv : F.CanonicalHeightsImpl) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (ch : mvPolynomialInProof_2.BasisDifferentiableCondition) (o : D.SubSubmoduleCondition U y)
    (f : ∀ K ⊆ D.X, IsCompact K → (D.relBound_6 (D.submoduleSubmodule U y) K).Finite) {U' : CoeffConstantZeroCondition D.n} (o' : D.SubSubmoduleCondition U' x) {O : Set (MatrixMvPolynomialCondition D.n ℝ)}
    (op : IsOpen O) (hXMemValuationSubring : x ∈ O) (p : memPts D.n → Prop) (a : ∀ γ, p γ → ArithmeticActionCondition_2 D.L D.y₀ γ)
    (h : ∀ v ∈ O ∩ D.submoduleSubmodule U' x, ∃ γ, p γ ∧ v ∈ arithmeticAction γ '' D.submoduleSubmodule U y) : ∃ γ, p γ ∧ D.submoduleSubmodule U' x ⊆ arithmeticAction γ '' D.submoduleSubmodule U y := by
  obtain ⟨_, ⟨-, γ, b, rfl⟩, c⟩ := (dimInProof_3 D U' x o').2.2 _ _ (op.inter Metric.isOpen_ball) ⟨hXMemValuationSubring, Metric.mem_ball_self one_pos⟩
    ((f _ Set.inter_subset_right ((isCompact_closedBall x 1).inter_right (ch D).2.2.1)).subset
      (Set.sep_subset _ fun Z => ∃ γ, p γ ∧ Z = arithmeticAction γ '' D.submoduleSubmodule U y))
    (by rintro _ ⟨-, γ, b, rfl⟩; exact ⟨_, _, (algebraicIndependentEqZero lv mulVecLinArithmeticAction (a γ b) o).1, (algebraicIndependentEqZero lv mulVecLinArithmeticAction (a γ b) o).2.1⟩) fun v hvImpl => by
      obtain ⟨γ, b, c⟩ := h v ⟨hvImpl.1.1, hvImpl.2⟩
      exact ⟨_, ⟨⟨⟨γ, a γ b, rfl⟩, v, c, Metric.ball_subset_closedBall hvImpl.1.2, hvImpl.2.1⟩, γ, b, rfl⟩, c⟩
  exact ⟨γ, b, c⟩
theorem isCompactRelBound (lv : F.CanonicalHeightsImpl) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (ch : mvPolynomialInProof_2.BasisDifferentiableCondition) (submoduleInProof_37 : F.RelBoundSubmoduleSubmoduleCondition) : F.IsCompactRelBoundCondition := by
  intro D U y o
  have f : ∀ K ⊆ D.X, IsCompact K → (D.relBound_6 (D.submoduleSubmodule U y) K).Finite := fun K a b =>
    let ⟨c, c0, h⟩ := valuePos_239 a b
    (submoduleInProof_37 D 1 c U y c0 o).subset fun _ m => ⟨m.1, m.2.mono (Set.inter_subset_inter_right _ h)⟩
  exact ⟨f, fun M U' y' o' s => evalEqFderiv lv dimInProof_3 mulVecLinArithmeticAction ch o f o' isOpen_univ trivial (· ∈ D.subMembership M)
    (fun γ h => (((lv D M).1 γ).1 h).1) fun v hvImpl => let ⟨γ, a, w, b, e⟩ := s hvImpl.2; ⟨γ, a, w, b, e.symm⟩⟩
theorem isOfFinAddOrderInProof (lv : F.CanonicalHeightsImpl) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (ch : mvPolynomialInProof_2.BasisDifferentiableCondition) (fkImpl : F.IsCompactRelBoundCondition) : F.IsOpenSubmoduleSubmoduleCondition := by
  rintro D U y O o op ⟨x, hXMemValuationSubring, hx⟩
  by_contra ne
  have auImpl : ∀ γ ∈ D.subMembership 3, ArithmeticActionCondition_2 D.L D.y₀ γ := fun γ h => (((lv D 3).1 γ).1 h).1
  obtain ⟨o', em⟩ := (dimInProof_3 D U y o).1 x hx
  obtain ⟨γ, ⟨a, b⟩, c⟩ := evalEqFderiv lv dimInProof_3 mulVecLinArithmeticAction ch o (fkImpl D U y o).1 o' op hXMemValuationSubring
    (fun γ => γ ∈ D.subMembership 3 ∧ arithmeticAction γ '' D.submoduleSubmodule U y ≠ D.submoduleSubmodule U y) (fun γ h => auImpl γ h.1) fun v hvImpl => by
      rw [matrixIdentity_28 hx.2] at hvImpl
      by_contra z
      refine ne ⟨v, hvImpl.1, hvImpl.2, fun γ a m => by_contra fun e => z ⟨γ⁻¹, ⟨inv_mem a, fun e' => e ?_⟩, _, m, ?_⟩⟩
      · conv_lhs => rw [← e', Set.image_image]
        simp only [← arithmeticActionIdentity, mul_inv_cancel, arithmeticActionEqEval, Set.image_id']
      · rw [← arithmeticActionIdentity, inv_mul_cancel, arithmeticActionEqEval]
  obtain ⟨t1, t2, t3Impl⟩ := algebraicIndependentEqZero lv mulVecLinArithmeticAction (auImpl γ a) o
  rw [t2] at b c
  have m := c (yMemSubmoduleSubmodule hx.1)
  obtain ⟨powBoundInProof, e2⟩ := (dimInProof_3 D _ _ t1).1 x m
  rw [← matrixIdentity_28 m.2] at b c
  exact b ((((dimInProof_3 D U x o').2.1 _ powBoundInProof c).2 (by rw [e2, t3Impl, em])).symm.trans (matrixIdentity_28 hx.2))
end TorCondition

end PureShimura

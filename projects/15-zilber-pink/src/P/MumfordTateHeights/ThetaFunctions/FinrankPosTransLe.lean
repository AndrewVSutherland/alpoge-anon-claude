import P.MumfordTateHeights.ThetaFunctions.BaseRed
import P.MumfordTateHeights.ThetaFunctions.EnvTraceSmul
import P.MumfordTateHeights.ThetaFunctions.MvPolynomial

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.MumfordTateBounds
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem wEqZero (addBound_3 : LieSubmoduleCondition) {𝔩 : Lie g} {τ : Pt g} (h : SubSubmoduleCondition 𝔩 τ) : ThetaFunctions.TraceMatrixCondition (mulEqDiagonal 𝔩) := fun x hx H =>
  ThetaFunctions.injectiveMatrix_3 (((addBound_3 g 𝔩 τ h).2.1 _ (Submodule.subset_span ⟨x, hx, rfl⟩) fun Z hZImpl =>
    (ThetaFunctions.submoduleSpanInProof_13 𝔩.toSubmodule Z).1 hZImpl x H).trans ThetaFunctions.matrixInProof_82.map_zero.symm)

theorem liftExistsNatGe (addBound_3 : LieSubmoduleCondition) (liftInProof_8 : LieDerivationCondition) (z1Impl : ThetaFunctions.SubmoduleMatrixCondition_2) : MvPolynomialTotalDegreeCondition_6 := by
  intro g c c0
  obtain ⟨C, liftInProof_8⟩ := liftInProof_8 g c c0
  obtain ⟨a, z1Impl⟩ := z1Impl (idealMvPowerSeries_2 g)
  obtain ⟨A, hA⟩ := exists_nat_ge C
  refine ⟨A + 2 + a, fun 𝔩 τ h => ⟨fun N hr hd => ?_, fun X xNeZeroIsHomogeneousXNotMem hs => ?_⟩⟩
  · obtain ⟨v, hvImpl, idealSpan⟩ := liftInProof_8 𝔩 τ N hr h hd
    have inlInr_2 : (N : ℚ) ≠ 0 := by exact_mod_cast hd.1.ne'
    have e : ∀ i j a b, (N : ℚ) * ((N : ℚ)⁻¹ • ThetaFunctions.matrixInProof_44 (ThetaFunctions.isAlgebraicIff v)) (single i j 1) a b = v (a, b) (i, j) := by
      intro i j a b
      simp [ThetaFunctions.matrixInProof_44, ThetaFunctions.comapIffValuation_3, ThetaFunctions.isAlgebraicIff, mulVec, dotProduct, Fintype.sum_prod_type, single, ite_and, inlInr_2,
        -Fintype.sum_sum_type]
    refine ThetaFunctions.matrixInProof_192 (C := 𝔩.toSubmodule) hd.1 (fun x => Submodule.smul_mem _ _ ?_) (fun x hx => ?_)
      (fun i j a b => ?_) fun i j a b => ⟨_, e i j a b⟩
    · rw [ThetaFunctions.algebraMapIdentity_21]
      refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      rw [← ThetaFunctions.singleIdentity_49, ← ThetaFunctions.matrixIdentity_350]
      exact (idealSpan _).1
    · obtain ⟨e, z, e0, hz⟩ := ThetaFunctions.aevalIdentity_34 x
      have : (N : ℚ) • ThetaFunctions.isAlgebraicIff z = ThetaFunctions.isAlgebraicIff (ThetaFunctions.matrixInProof_44 v z) := sub_eq_zero.1 (wEqZero addBound_3 h _
        (sub_mem (𝔩.smul_mem _ (hz ▸ 𝔩.smul_mem _ hx)) (idealSpan z).1) (idealSpan z).2)
      rw [ThetaFunctions.matrixIdentity_350, ← hz, map_smul, smul_comm] at this
      rw [LinearMap.smul_apply, ← smul_right_injective _ (show (e : ℚ) ≠ 0 by positivity) this, inv_smul_smul₀ inlInr_2]
    · have p2 : (2 : ℝ) ≤ N + 2 := by simp
      rw [← Nat.abs_cast N, ← abs_mul, Nat.abs_cast, ← Rat.cast_natCast N, ← Rat.cast_mul, e, Rat.cast_intCast,
        Rat.cast_natCast]
      refine (hvImpl _ _).trans (le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _)))
      rw [pow_add]
      exact mul_le_mul (hA.trans (ThetaFunctions.nLePow p2 A)) (by gcongr; linarith) (by positivity) (by positivity)
  · obtain ⟨N, h1, h2⟩ := (z1Impl 𝔩.toSubmodule X xNeZeroIsHomogeneousXNotMem hs).2 (wEqZero addBound_3 h)
    exact ⟨N, h1, h2.trans (pow_le_pow_right₀ (by linarith) (by omega))⟩

theorem isPrimitiveRoot {n : ℕ} (h : 0 < n) : IsPrimitiveRoot (ex (1 / n)) n := by
  convert isPrimitiveRoot_exp n h.ne' using 1
  rw [ex, mul_one_div]

theorem isPrimitiveRoot_2 {M : ℕ} (h : 0 < M) : IsPrimitiveRoot (ex (1 / (8 * M ^ 2))) (8 * M ^ 2) := by
  exact_mod_cast isPrimitiveRoot (n := 8 * M ^ 2) (by positivity)

theorem aMemAlgebraicClosure {M : ℕ} (h : 0 < M) {k : snocLast} (hk : ex (1 / (8 * M ^ 2)) ∈ k) {z : ℂ} (hz : z ^ (8 * M ^ 2) = 1) :
    z ∈ k := by
  have : NeZero (8 * M ^ 2) := ⟨by positivity⟩
  obtain ⟨i, -, rfl⟩ := (isPrimitiveRoot_2 h).eq_pow_of_pow_eq_one hz
  exact pow_mem hk i

theorem fromBlocksEqB (γ : submoduleAddSubmonoid g) (Y : matrixSymplecticGroup g ℚ) : ∃ A, derivationInProof γ.1 * A * (derivationInProof γ.1)⁻¹ = Y := by
  have lieLeNorm : derivationInProof γ.1 * derivationInProof γ⁻¹.1 = 1 := mul_eq_one_comm.1 (mulEqOne_9 γ)
  exact ⟨derivationInProof γ⁻¹.1 * Y * derivationInProof γ.1, by
    rw [inv_eq_right_inv lieLeNorm, ← mul_assoc, ← mul_assoc, lieLeNorm, one_mul, mul_assoc, lieLeNorm, mul_one]⟩

theorem mulIdentity_51 (γ : submoduleAddSubmonoid g) (A B : matrixSymplecticGroup g ℚ) : derivationInProof γ.1 * A * (derivationInProof γ.1)⁻¹ * (derivationInProof γ.1 * B * (derivationInProof γ.1)⁻¹) =
    derivationInProof γ.1 * (A * B) * (derivationInProof γ.1)⁻¹ := by
  rw [inv_eq_left_inv (mulEqOne_9 γ)]
  simp only [mul_assoc]
  rw [← mul_assoc (derivationInProof γ⁻¹.1), mulEqOne_9, one_mul]

theorem subgroupInProof_2 (l2Impl : TendstoFilterCondition) (mulVecLinArithmeticAction : SymplecticGroupSubDepCondition) : subgroupInProof_6 := by
  intro g γ τ
  have sp := ((l2Impl g).2.1 γ).1
  refine ⟨fun N ⟨𝔥, ⟨a, colIdentity⟩, D⟩ => ?_, fun M c 𝒯 k B hM hk => ?_⟩
  · obtain ⟨e1, e2, e3Impl⟩ := mulVecLinArithmeticAction g _ sp
    obtain ⟨lieInProof_140, cjImpl⟩ := e1 𝔥
    rw [(l2Impl g).1]
    refine ⟨lieInProof_140, ⟨((e3Impl _ _ cjImpl).2.2 τ a.1).2.2.1 a, fun A hA B hB => ?_⟩, (e3Impl _ _ cjImpl).2.1 γ rfl N D⟩
    obtain ⟨A, rfl⟩ := fromBlocksEqB γ A
    obtain ⟨B, rfl⟩ := fromBlocksEqB γ B
    rw [mulIdentity_51, mulIdentity_51, ← sub_mul, ← mul_sub]
    exact ((e2 τ a.1).1 _).1 (colIdentity A ((cjImpl A).2 hA) B ((cjImpl B).2 hB))
  obtain ⟨π, ζ, z1Impl, -, h⟩ := B.mono γ
  obtain ⟨s, s1, h⟩ := h τ hk.1
  have s0 : s ≠ 0 := by
    rintro rfl
    exact pow_ne_zero _ (((l2Impl g).2.1 γ).2 τ hk.1).1 (s1.symm.trans (zero_pow (by positivity)))
  have aevalIdentity_14 := fun i => aMemAlgebraicClosure hM hk.2.2.1 (z1Impl i)
  refine ⟨⟨(l2Impl g).1 _ _ ▸ (((l2Impl g).2.2.2 _ sp).2 τ hk.1).1, hk.2.1, hk.2.2.1, π.surjective.forall₂.2 fun i j => ?_⟩,
    fun η ⟨hValuePos_3, t, t0, ht⟩ => ⟨hValuePos_3, t / s, div_ne_zero t0 s0, π.surjective.forall.2 fun i => ?_⟩⟩
  · rw [matrixIdentity_3, h, h, mul_div_mul_comm, mul_div_mul_left _ _ s0]
    exact mul_mem (div_mem (aevalIdentity_14 j) (aevalIdentity_14 i)) (hk.2.2.2 i j)
  · rw [h, show t / s * (s * ζ i * spanBound M τ i) = ζ i * (t * spanBound M τ i) by field_simp]
    refine ⟨mul_mem (aevalIdentity_14 i) (ht i).1, (IsIntegral.of_pow (by positivity) (z1Impl i ▸ isIntegral_one)).mul (ht i).2.1,
      fun σ => ?_⟩
    rw [map_mul, norm_mul, norm_eq_one_of_pow_eq_one (n := 8 * M ^ 2) (by rw [← map_pow, z1Impl, map_one])
      (by positivity), one_mul]
    exact (ht i).2.2 σ

theorem decayLog (s4Impl : mvPolynomialInProof_18) (f2 : ThetaFunctions.NumberFieldLamCondition) : AddValuationCondition := by
  intro g M c 𝒯 B c0
  obtain ⟨c', c1, s4Impl⟩ := s4Impl g c c0
  obtain ⟨C, δ, δ0, de⟩ := B.decay
  refine ⟨1 / c' + (|Real.log C - (4 ^ g : ℕ) * Real.log δ| + (4 ^ g : ℕ)) / δ / c,
    fun τ k η hr hk ⟨hValuePos_3, s, s0, hs⟩ i j => ?_⟩
  obtain ⟨⟨l, hl⟩, -, de⟩ := de τ hr
  obtain ⟨T, hT, powerSeries⟩ := B.aevalIdentity_3 τ hk.1
  have := hk.2.1
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η := by positivity
  have h1 : ∀ i ∈ T, δ * Real.exp (-((Module.finrank ℚ k + 1) * η)) ≤ ‖spanBound M τ i‖ := fun i hi => by
    have a := f2 k _ η (hs i).1 (mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 powerSeries i hi)) hValuePos_3 (hs i).2.1 (hs i).2.2
    have b : ‖s * spanBound M τ l‖ ≤ _ := (hs l).2.2 (RingEquiv.refl ℂ)
    rw [norm_mul] at a b
    rw [add_one_mul, neg_add', Real.exp_sub, ← mul_div_assoc, div_le_iff₀ (Real.exp_pos η)]
    calc _ ≤ ‖spanBound M τ l‖ * (‖s‖ * ‖spanBound M τ i‖) := mul_le_mul hl a (Real.exp_pos _).le (norm_nonneg _)
      _ = ‖spanBound M τ i‖ * (‖s‖ * ‖spanBound M τ l‖) := by ring
      _ ≤ _ := by gcongr
  generalize (Module.finrank ℚ k + 1) * η = x at x0 h1 ⊢
  have h2 := (Finset.prod_le_prod₀ (fun _ _ => by positivity) h1).trans ((norm_prod _ _).symm.trans_le (de T hT))
  rw [Finset.prod_const, B.card T hT] at h2
  have C0 : 0 < C := (mul_pos_iff_of_pos_right (Real.exp_pos _)).1 (lt_of_lt_of_le (by positivity) h2)
  replace h2 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow, Real.log_mul δ0.ne' (Real.exp_ne_zero _), Real.log_mul C0.ne' (Real.exp_ne_zero _), Real.log_exp,
    Real.log_exp] at h2
  have y0Impl := fun i (_ : i ∈ Finset.univ) => c0.le.trans (hr.2.1 i)
  have h3 : |aevalEqZero_2 (τ.map im) i j| ≤ (∑ i, (τ i i).im) / c := by
    have := div_nonneg (Finset.sum_nonneg y0Impl) c0.le
    obtain i | i := i <;> obtain j | j := j
    exacts [abs_zero.trans_le this, (le_div_iff₀' c0).2 ((hr.2.2.1 i j).trans
      (Finset.single_le_sum y0Impl (Finset.mem_univ i))), abs_zero.trans_le this, abs_zero.trans_le this]
  have h4 := (le_div_iff₀' c1).2 ((s4Impl τ hr).2 i j)
  have h5 := abs_sub (ofRealIdentity τ i j + aevalEqZero_2 (τ.map im) i j) (aevalEqZero_2 (τ.map im) i j)
  rw [add_sub_cancel_right] at h5
  rw [add_mul]
  refine h5.trans (add_le_add (h4.trans (le_mul_of_one_le_right (by positivity) (by linarith))) (h3.trans ?_))
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  gcongr
  rw [le_div_iff₀' δ0]
  nlinarith [le_abs_self (Real.log C - (4 ^ g : ℕ) * Real.log δ), Nat.cast_nonneg (α := ℝ) (4 ^ g),
    mul_nonneg (abs_nonneg (Real.log C - (4 ^ g : ℕ) * Real.log δ)) x0]

open IntermediateField in
theorem finrankPosTransLe : AddValuationWithTopCondition := by
  refine ⟨fun g M d τ hM hτ ⟨L, fL, matrixIdentityToLieHom, hL⟩ => ⟨Module.finrank_pos.trans_le matrixIdentityToLieHom, ?_⟩, fun a =>
    ⟨(2 + (2 * (a + 1) + 1) * (a + 1)) * 2, fun d N h => ?_⟩⟩
  · let k : snocLast := L.toSubfield.toIntermediateField fun q => SubfieldClass.ratCast_mem _ q
    have e : Module.finrank ℚ k = Module.finrank (⊥ : Subfield ℂ) L := Algebra.finrank_eq_of_equiv_equiv
      (.ofBijective (Rat.castHom (⊥ : Subfield ℂ)) ⟨RingHom.injective _, fun x => by
        obtain ⟨q, hq⟩ := (bot_le (a := (Rat.castHom ℂ).fieldRange)) x.2
        exact ⟨q, Subtype.ext (by simpa using hq)⟩⟩) (.refl _) (Subsingleton.elim _ _)
    have : FiniteDimensional ℚ k := Module.finite_of_finrank_pos (e ▸ Module.finrank_pos)
    have z := isPrimitiveRoot_2 hM
    have existsEqNegOfNatSmul : IsIntegral ℚ _ := (z.isIntegral (by positivity)).tower_top
    have := adjoin.finiteDimensional existsEqNegOfNatSmul
    refine ⟨ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k, ⟨hτ, inferInstance, le_sup_left (b := k) (mem_adjoin_simple_self _ _),
      fun i j => le_sup_right (b := k) (hL i j)⟩, (finrank_sup_le _ _).trans (Nat.mul_le_mul ?_ (e ▸ matrixIdentityToLieHom))⟩
    rw [adjoin.finrank existsEqNegOfNatSmul, ← Polynomial.cyclotomic_eq_minpoly_rat z (by positivity), Polynomial.natDegree_cyclotomic]
    exact Nat.totient_le _
  obtain rfl | inlInr_2 := N.eq_zero_or_pos
  · exact Nat.zero_le _
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast inlInr_2
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  obtain ⟨y, y1Impl, hy⟩ : ∃ y : ℝ, 1 ≤ y ∧ y ^ (2 * (a + 1)) = 3 * N :=
    ⟨_, Real.one_le_rpow (by linarith) (by positivity), Real.rpow_inv_natCast_pow (by positivity) (by omega)⟩
  have analyticAtInProof := Real.log_nonneg y1Impl
  have l1 := Real.log_le_self (zero_le_one.trans y1Impl)
  have p2 : (2 : ℝ) ≤ d + 2 := by linarith
  have m1 := ThetaFunctions.nLePow p2 (2 * (a + 1))
  have prodEqMul : (1 : ℝ) ≤ (2 * (a + 1) : ℕ) := by exact_mod_cast (by omega)
  rw [← hy, Real.log_pow] at h
  have h1 : d * ((2 * (a + 1) : ℕ) * Real.log y) + 2 ≤ (d + 2) ^ (2 * (a + 1) + 1) * y := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m1 (by linarith)) (by linarith))
    generalize ((2 * (a + 1) : ℕ) : ℝ) = m at prodEqMul
    nlinarith [mul_le_mul_of_nonneg_left l1 (mul_nonneg d0 (zero_le_one.trans prodEqMul)), one_le_mul_of_one_le_of_one_le prodEqMul y1Impl]
  replace h := h.trans ((pow_le_pow_right₀ (by nlinarith [mul_nonneg d0 (mul_nonneg (zero_le_one.trans prodEqMul) analyticAtInProof)])
    a.le_succ).trans (pow_le_pow_left₀ (by positivity) h1 _))
  rw [mul_pow, ← pow_mul] at h
  rw [pow_mul'] at hy
  have h2 : y ^ (a + 1) ≤ (d + 2) ^ (2 + (2 * (a + 1) + 1) * (a + 1)) := by
    refine le_of_mul_le_mul_right ?_ (show 0 < y ^ (a + 1) by positivity)
    rw [← sq, hy, pow_add, mul_assoc]
    exact mul_le_mul (by nlinarith) h (by linarith) (by positivity)
  exact_mod_cast (show (N : ℝ) ≤ _ by linarith).trans (hy.symm.trans_le (powBoundInProof_68 (by positivity) h2 2))

end SiegelModularVarieties.MumfordTateBounds

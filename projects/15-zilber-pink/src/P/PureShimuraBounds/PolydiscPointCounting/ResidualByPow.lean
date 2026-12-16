import P.PadicFrobeniusMethod.WeightSupportedMatrices.CanThreePos
set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions.adjoinFiniteDimensional
open Matrix PureShimura.PadicFrobenius PureShimura.PadicFrobenius.K PureShimura.PowerSeriesExpansions.Q Filter Topology
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction dNotMemAdjoin)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank)
open W (PowLePowRightOneLeTwoCondition KeepKeepData PrimeMatrixCondition SubmoduleMvPolynomialCondition)
open IsAlgebraicSubringCondition_2.Q (valueNonposIsIntegral leCiSupOfLeLeRflLe tLeFinrank)
variable {D : Dt} {p N : ℕ} {α : FlipCondition D.n ℚ}

theorem powBoundInProof_897 (v : MatrixSubmoduleArithmeticAction p) {A κ κ' : Type} [Fintype κ] [Fintype κ'] {X : Set A} {B : ℝ} {d : ℂ} {w w' : ℕ} {a : A → κ → ℂ} {b : A → κ' → ℂ}
    (h : ∀ i, SubmoduleMvPolynomialCondition X B w' (fun y => d * a y i ^ w) b) (finsuppStrictBound : 0 < w) (w1Impl : 0 < w') {y} (m : y ∈ X) :
    v.ν d * (⨆ i, v.ν (a y i)) ^ w ≤ (⨆ i, v.ν (b y i)) ^ w' := by
  have n := pow_nonneg (_root_.Real.iSup_nonneg fun i => v.ν.nonneg (b y i)) w'
  cases isEmpty_or_nonempty κ
  · rwa [_root_.Real.iSup_of_isEmpty, zero_pow finsuppStrictBound.ne', mul_zero]
  obtain ⟨i, e⟩ := exists_eq_ciSup_of_finite (f := fun i => v.ν (a y i))
  rw [← e, ← map_pow, ← map_mul]
  by_cases z : b y = 0
  · obtain ⟨P, -, -, r, l⟩ := h i
    have := l (.refl ℂ) _ _ (r y m)
    rw [z, norm_zero, zero_pow w1Impl.ne', mul_zero] at this
    rwa [show d * a y i ^ w = 0 from norm_le_zero_iff.1 this, map_zero]
  · exact leCiSupOfLeLeRflLe v (valueNonposIsIntegral (h i) m) z
theorem mulIdentity_942 (v : MatrixSubmoduleArithmeticAction p) {κ : Type} (s : ℂ) (z : κ → ℂ) : ⨆ i, v.ν ((s • z) i) = v.ν s * ⨆ i, v.ν (z i) := by
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, _root_.Real.mul_iSup_of_nonneg (v.ν.nonneg s)]
theorem toAffinePoint (h : DenEqvCondition D D N α) : PrimeMatrixCondition D D α N ((isKillingDistinct D.L ℤ).det.natAbs + 3) ∧ ∀ i j, (α i j).den ∣ N := by
  have d : ∀ i j, (α i j).den ∣ N := fun i j => by
    have := Rat.den_dvd (N * α i j).num N
    rwa [Rat.divInt_eq_div, (Rat.den_eq_one_iff _).1 (isIntegralIffPolynomial.2 (addIff_2.1 h).2.2.2.2.1 i j), Int.cast_natCast,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 h.1.ne'), Int.natCast_dvd_natCast] at this
  exact ⟨⟨⟨N, h.1, le_rfl, d⟩, (subsemiringDep_5 h).1, h.2.1.1, h.2.1.2, by push_cast; omega, fun v _ => Submodule.subset_span
    ⟨1, α⁻¹ *ᵥ v, fun _ => (one_mul _).trans (mul_one _).symm, by rw [one_mulVec, mulVec_mulVec, mulEqOne_3 h, one_mulVec]⟩⟩, d⟩
theorem finrankEqSubmodule {t : ℝ} (h : 2 ≤ t) (a b c : ℕ) : b * (t + a) ^ c ≤ t ^ (b + (a + 1) * c) := by
  have k : ∀ a : ℕ, (a : ℝ) + 1 ≤ t ^ a := fun a => by
    linarith [one_add_mul_sub_le_pow (show -1 ≤ t by linarith) a, le_mul_of_one_le_right a.cast_nonneg (show 1 ≤ t - 1 by linarith)]
  rw [pow_add, pow_mul]
  refine mul_le_mul (by linarith [k b]) (pow_le_pow_left₀ (by positivity) ?_ c) (by positivity) (by positivity)
  rw [pow_succ]
  nlinarith [k a, a.cast_nonneg (α := ℝ)]
theorem residualByPow (v : MatrixSubmoduleArithmeticAction p) (σ : ℂ ≃+* ℂ) : ∃ v' : MatrixSubmoduleArithmeticAction p, ∀ a, v'.ν a = v.ν (σ a) :=
  ⟨⟨v.ν.comp (f := σ.toRingHom) σ.injective, σ.trans (v.σ.trans σ.symm), fun a b => (congrArg v.ν (map_add σ a b)).trans_le (v.sumLeMul _ _),
    ⟨v.hp.1, (congrArg v.ν (map_natCast σ p)).trans v.hp.2⟩, fun a => ⟨(congrArg v.ν (σ.apply_symm_apply _)).trans (v.fr _).1, fun h =>
      (congrArg v.ν (show σ (σ.symm (v.σ (σ a)) - a ^ p) = _ by rw [map_sub, map_pow, σ.apply_symm_apply]; rfl)).trans_lt ((v.fr _).2 h)⟩⟩,
    fun _ => rfl⟩

theorem factorialInProof_109 (aut : SiegelModularVarieties.F.SubfieldCountableCondition) (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition_2) (lieClosure : F.LieClosureCondition) (mkHu : F.CardMvPolynomialCondition) (cn : AutomorphicForms.BasisAevalIdentityCondition) (sl : AdelicGaloisAction.SL) (factorialBoundIdentity : AlgebraicCoordinates.ElimMvPolynomialCondition) (mvPolynomialInProof_7 : IsAlgebraicSubringCondition_2.IsHomogeneousEvalCondition_5) :
    YUConditionCondition_4 := fun S polynomialMvPolynomial nm' fn cr finrankEqProd D selImpl hcAnd => by
  have cs := cr D selImpl hcAnd
  obtain ⟨c, r, z, polynomialMvPolynomial⟩ := polynomialMvPolynomial D cs D.n
  obtain ⟨_, _, _, _, _, _, _, _, existsMvPolynomialIdeal⟩ := cs
  have b1Impl := (toAffinePoint (mulOneMatrix (D := D) (Nat.succ_pos ((isKillingDistinct D.L ℤ).det.natAbs + 2)))).1
  obtain ⟨⟨w₀, em, logDetEqMax⟩, -, t⟩ := polynomialMvPolynomial D 1 _ 3 existsMvPolynomialIdeal.cut.existsMvPolynomialIdeal.1 le_rfl b1Impl three_pos dvd_rfl (Nat.le_add_left _ _)
  obtain ⟨w, w', finsuppStrictBound, w1Impl, -, t⟩ := t D 1 3 existsMvPolynomialIdeal.cut.existsMvPolynomialIdeal.1 b1Impl three_pos dvd_rfl (Nat.le_add_left _ _)
  obtain ⟨ρ, d₀, k', B₀, ackBound_4, d0, mvPolynomialInProof, u1, primrecGtUnpair⟩ := mvPolynomialInProof_7 D _ _ w₀ _ _ (vanishingIdealIff auImpl lieClosure mkHu _) em logDetEqMax
  replace logDetEqMax := logDetEqMax.1
  clear em polynomialMvPolynomial
  generalize S.C D = C at *
  obtain ⟨k, wt⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨ζ, z1Impl, z2Impl⟩ := traceMemSpan cn fn nm' (subringGt_2 wt)
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ζ, C.ζ 3}) := IntermediateField.finiteDimensional_adjoin (by
    rintro _ (rfl | rfl)
    exacts [z1Impl.isIntegral, (C.base 3 three_pos dvd_rfl).2.isIntegral])
  generalize hn : Module.finrank ℚ (IntermediateField.adjoin ℚ {ζ, C.ζ 3}) = n
  refine ⟨2 * k' * (n + 1) + d₀ + 2 + ((isKillingDistinct D.L ℤ).det.natAbs + 3 + 1) * c, fun p _ v j l => ⟨k, subringGt_2 wt, fun β h y m y' m' => ?_⟩⟩
  obtain ⟨d, d1, d2, t⟩ := t _ h.1
  have p3Impl : (3 : ℝ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
  have num := finrankEqSubmodule (t := j * p + 2) (le_add_of_nonneg_left (by positivity)) ((isKillingDistinct D.L ℤ).det.natAbs + 3) (2 * k' * (n + 1) + d₀ + 2) c
  have hB : (((isKillingDistinct D.L ℤ).det.natAbs + 3 : ℕ) + _root_.Real.log (p ^ j : ℕ) + 2) ^ c ≤ ((j * p + 2 : ℝ) + ((isKillingDistinct D.L ℤ).det.natAbs + 3 : ℕ)) ^ c :=
    pow_le_pow_left₀ (add_nonneg (add_nonneg (Nat.cast_nonneg _) (_root_.Real.log_natCast_nonneg _)) zero_le_two) (by
      rw [Nat.cast_pow, _root_.Real.log_pow]
      linarith [mul_le_mul_of_nonneg_left (_root_.Real.log_le_self p.cast_nonneg) (j.cast_nonneg (α := ℝ))]) c
  have B1Impl : 1 ≤ ((j * p + 2 : ℝ) + ((isKillingDistinct D.L ℤ).det.natAbs + 3 : ℕ)) ^ c :=
    one_le_pow₀ (le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) one_le_two) (Nat.cast_nonneg _))
  replace d2 := W.ConsInjectiveIffLinearIndependentTheory.mono d2 hB
  generalize ((j * p + 2 : ℝ) + _) ^ c = B at num d2 B1Impl
  obtain ⟨σ, s1, s2⟩ : ∃ σ : ℂ ≃+* ℂ, (∀ x ∈ IntermediateField.adjoin ℚ {ζ, C.ζ 3}, σ x = x) ∧ _root_.Real.exp (-(n * B + 1)) < v.ν (σ d) := by
    by_contra q
    have := tLeFinrank aut _ v d1 d2 fun σ a => not_lt.1 fun b => q ⟨σ, a, b⟩
    rw [hn] at this; linarith
  obtain ⟨v', hvImpl⟩ := residualByPow v σ
  obtain ⟨α, a, evalEqSuccAbove⟩ := z2Impl σ.symm _ β (σ.symm_apply_eq.2 (s1 _ (IntermediateField.subset_adjoin _ _ (.inl rfl))).symm)
    (σ.symm_apply_eq.2 (s1 _ (IntermediateField.subset_adjoin _ _ (.inr rfl))).symm) h
  obtain ⟨x, q, e⟩ := evalEqSuccAbove y m
  obtain ⟨x', q', e'⟩ := evalEqSuccAbove y' m'
  obtain ⟨J, hJImpl, t1, t2⟩ := t α (toAffinePoint a).1 (toAffinePoint a).2
  obtain ⟨A, hA⟩ := valuationLePow (v := v') cn sl finrankEqProd wt a
  have instMaxInProof_2 : ∀ x ∈ D.X, dNotMemAdjoin C v' x ^ w₀ = (v'.ν ρ * ⨆ i, v'.ν (z D 3 x i)) ^ k' := fun x q => by
    have i1Impl := powBoundInProof_897 v' u1 mvPolynomialInProof logDetEqMax q
    have i2Impl := powBoundInProof_897 v' primrecGtUnpair logDetEqMax mvPolynomialInProof q
    rw [derivativeInProof_2 v' d0 (by omega), one_mul, mulIdentity_942] at i1Impl i2Impl
    exact i2Impl.antisymm i1Impl
  have o : (v'.ν d ^ k') ^ 2 * submoduleInProof_30 C k α x v' ^ (w₀ * w) ≤ submoduleInProof_30 C k α x' v' ^ (w₀ * w) := normStrictBound (C := C) (v := v') factorialBoundIdentity
    (f := fun y => ρ ^ (k' * w') / ρ ^ (k' * w) * (J y ^ (k' * w) * D.castGt (idealEqFinrank α) y ^ (k * (w₀ * w)))) ((AlgebraicCoordinates.K.submoduleInProof_44 D).smul_mem ((AlgebraicCoordinates.K.submoduleInProof_44 D).mul_mem
      ((AlgebraicCoordinates.K.submoduleInProof_44 D).pow_mem hJImpl _) ((AlgebraicCoordinates.K.submoduleInProof_44 D).pow_mem (AutomorphicForms.P.castGtMembership cn _).1 _)) _) (R := fun y => submoduleInProof_30 C k α y v' ^ (w₀ * w)) (A := A ^ (w₀ * w))
    (e := w₀ * w) (e' := w₀ * w') (pow_pos (v'.ν.pos d1) _) (fun y m => by
      have r := submodulePos (C := C) (k := k) (v := v') cn a m
      have i1Impl := powBoundInProof_897 v' t1 finsuppStrictBound w1Impl m
      have i2Impl := powBoundInProof_897 v' t2 w1Impl finsuppStrictBound m
      rw [mulIdentity_942] at i1Impl i2Impl
      have n1 := _root_.Real.iSup_nonneg fun i => v'.ν.nonneg (z D 3 y i)
      have n2Impl := _root_.Real.iSup_nonneg fun i => v'.ν.nonneg (z D 3 (W.aevalIff_2 α y) i)
      have toNNRealSubmodule := v'.ν.pos ackBound_4
      have powBoundInProof_3 := v'.ν.pos (castGtDistinct_2 cn a m).1
      have addLePow := (valuePos_17 (C := C) v' m).1
      have e1 : v'.ν (ρ ^ (k' * w') / ρ ^ (k' * w) * (J y ^ (k' * w) * D.castGt (idealEqFinrank α) y ^ (k * (w₀ * w)))) * submoduleInProof_30 C k α y v' ^ (w₀ * w) *
          dNotMemAdjoin C v' y ^ (w₀ * w) = v'.ν ρ ^ (k' * w') * ((v'.ν (J y) * ⨆ i, v'.ν (z D 3 (W.aevalIff_2 α y) i)) ^ w) ^ k' := by
        rw [submoduleInProof_30, div_pow, pow_mul (dNotMemAdjoin C v' (algebraicIndependentEqZero α y)), show dNotMemAdjoin C v' (algebraicIndependentEqZero α y) ^ w₀ = _ from instMaxInProof_2 (W.aevalIff_2 α y) (a.2.1.2 y m)]
        simp only [map_mul, map_div₀, map_pow, mul_pow, ← pow_mul]
        field_simp
        ring
      rw [e1, pow_mul (dNotMemAdjoin C v' y) w₀ w', instMaxInProof_2 y m]
      refine ⟨pow_pos r _, pow_le_pow_left₀ r.le (hA y m).1 _, by rw [← mul_pow]; exact one_le_pow₀ (hA y m).2, ?_, ?_⟩
      · convert mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) i1Impl k') (pow_pos toNNRealSubmodule (k' * w')).le using 1 <;> ring
      · convert mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) i2Impl k') (pow_pos toNNRealSubmodule (k' * w')).le using 1; ring) q q'
  have r1 := rtImpl (k := k) (v := v) (v' := v') cn h a m q fun i j => by rw [hvImpl, ← e, σ.apply_symm_apply]
  have r2 := rtImpl (k := k) (v := v') (v' := v) cn a h q' m' fun i j => by rw [hvImpl, ← e', σ.apply_symm_apply]
  have addBound := submodulePos (C := C) (k := k) (v := v') cn a q'
  have factorialBound : 1 ≤ (p : ℝ) ^ (j * p + 2) ^ (2 * k' * (n + 1) + d₀ + 2 + ((isKillingDistinct D.L ℤ).det.natAbs + 3 + 1) * c) * (v'.ν d ^ k') ^ 2 := by
    refine le_trans ?_ (mul_le_mul (pow_le_pow_left₀ (_root_.Real.exp_pos 1).le ((_root_.Real.exp_one_lt_d9.le.trans (by norm_num)).trans p3Impl) _)
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (_root_.Real.exp_pos _).le (s2.le.trans_eq (hvImpl d).symm) k') 2) (by positivity)
      (by positivity))
    rw [← pow_mul, ← _root_.Real.exp_nat_mul, ← _root_.Real.exp_nat_mul, ← _root_.Real.exp_add]
    refine _root_.Real.one_le_exp ?_
    push_cast at num ⊢
    nlinarith [mul_le_mul_of_nonneg_left B1Impl (k'.cast_nonneg (α := ℝ)), mul_nonneg (d₀.cast_nonneg (α := ℝ)) (zero_le_one.trans B1Impl)]
  have colIdentityMemValuationSubring := one_le_pow₀ (n := (j * p + 2) ^ (2 * k' * (n + 1) + d₀ + 2 + ((isKillingDistinct D.L ℤ).det.natAbs + 3 + 1) * c)) (show (1 : ℝ) ≤ p by linarith)
  generalize (p : ℝ) ^ (_ : ℕ) = P at factorialBound colIdentityMemValuationSubring ⊢
  have fin : submoduleInProof_30 C k α x v' ≤ P * submoduleInProof_30 C k α x' v' := le_of_pow_le_pow_left₀ (mul_pos logDetEqMax finsuppStrictBound).ne' (by positivity) (by
    rw [mul_pow]
    refine (le_mul_of_one_le_left (pow_pos (submodulePos cn a q) _).le factorialBound).trans ?_
    rw [mul_assoc]
    exact mul_le_mul (le_self_pow₀ colIdentityMemValuationSubring (mul_pos logDetEqMax finsuppStrictBound).ne') o (mul_pos (pow_pos (pow_pos (v'.ν.pos d1) _) _) (pow_pos (submodulePos cn a q) _)).le
      (by positivity))
  have := (r1.trans fin).trans (mul_le_mul_of_nonneg_left r2 (zero_le_one.trans colIdentityMemValuationSubring))
  rwa [submoduleInProof_30, submoduleInProof_30, ← mul_div_assoc, div_le_div_iff₀ (cardStrictBound_2 cn h m) (cardStrictBound_2 cn h m'), mul_assoc P] at this

end PureShimura.PowerSeriesExpansions.adjoinFiniteDimensional

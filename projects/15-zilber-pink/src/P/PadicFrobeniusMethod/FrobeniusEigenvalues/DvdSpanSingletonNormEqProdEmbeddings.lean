import P.PadicFrobeniusMethod.FrobeniusEigenvalues.PowSubOneMulLagrange

set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialPointFrobenius
open Polynomial IntermediateField NumberField Finset Filter
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction)
open ToMonoidHomUnderTheory (affineHeightIdeal)
open Top (dualNumber)
open Top.TopAdjoinIUnionTheory

variable {p : ℕ} {a b : ℂ}
def cjImpl (v : MatrixSubmoduleArithmeticAction p) (ρ : valuationSubringArithmeticAction) : MatrixSubmoduleArithmeticAction p := ⟨renameEqCoeff v.ν ρ, ρ⁻¹ * v.σ * ρ, isNonarchimedeanInProof_3 v.sumLeMul _, ⟨v.hp.1, (congrArg v.ν (map_natCast _ p)).trans v.hp.2⟩,
  fun a => ⟨(congrArg v.ν (ρ.apply_symm_apply _)).trans (v.fr _).1, fun h => (congrArg v.ν (by
    rw [map_sub, map_pow]; exact congrArg (· - _) (ρ.apply_symm_apply _))).trans_lt ((v.fr (ρ a)).2 h)⟩⟩
theorem monicEqZero_2 (v : MatrixSubmoduleArithmeticAction p) (h : IsIntegral ℤ a) : v.ν a ≤ 1 := le_of_not_gt fun l => by
  obtain ⟨f, finsuppAntidiagIffDegree, e⟩ := h
  rw [eval₂_eq_sum_range, sum_range_succ, finsuppAntidiagIffDegree.coeff_natDegree, map_one, one_mul, add_eq_zero_iff_eq_neg] at e
  refine (congrArg v.ν e).not_lt ?_
  rw [v.ν.map_neg, map_pow]
  exact sum_induction _ (fun x => v.ν x < _) (fun _ _ => addStrictBound v.sumLeMul) (v.ν.map_zero.trans_lt (by positivity)) fun i m => by
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left (by positivity) (cardGt_5 v.sumLeMul _)).trans_lt (pow_lt_pow_right₀ l (mem_range.1 m))
theorem submoduleLeOne_2 (v : MatrixSubmoduleArithmeticAction p) {t : ℕ} : v.ν t < 1 ↔ p ∣ t := ⟨fun h => by_contra fun c =>
  h.ne (Int.cast_natCast (R := ℂ) t ▸ mvPolynomialIdentity v.sumLeMul v.hp.1 (valuationLePow_4 v) (Int.natCast_dvd_natCast.not.2 c)), fun ⟨s, e⟩ => by
    rw [e, Nat.cast_mul, map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (v.ν.nonneg _) (valuationLePow_4 v) (oneBound_68 v.sumLeMul s)⟩
theorem algebraMapIdentity_22 {F : Type} [Field F] [CharZero F] {y : F} (h : IsAlgebraic ℚ y) : ∃ D : ℕ, 0 < D ∧ IsIntegral ℤ (D * y) := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ F).2 h).exists_integral_multiple
  refine ⟨(d * d).toNat, by have := mul_self_pos.2 d0; omega, ?_⟩
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (mul_self_nonneg d), ← zsmul_eq_mul, mul_smul]
  exact i.zsmul d
theorem isIntegralInProof_10 {F : Type} [Ring F] (t : ℕ) : IsIntegral ℤ (t : F) := map_natCast (algebraMap ℤ F) t ▸ isIntegral_algebraMap
theorem computableGtAlgebraicNumbers {x : ℚ} (h : IsIntegral ℤ (x : ℂ)) : ∃ z : ℤ, (z : ℚ) = x :=
  IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algHom_iff (Rat.castHom ℂ).toIntAlgHom Rat.cast_injective).1 h)
theorem isIntegralInProof_30 {m : ℂ} (i : IsIntegral ℤ m) (m0 : m ≠ 0) (h : IsIntegral ℤ ((a - 1) / m)) (k : IsIntegral ℤ ((b - 1) / m)) :
    IsIntegral ℤ ((a * b - 1) / m) := by
  rw [show (a * b - 1) / m = m * ((a - 1) / m * ((b - 1) / m)) + (a - 1) / m + (b - 1) / m by field_simp; ring]
  exact ((i.mul (h.mul k)).add h).add k

theorem natDegreeLeN_2 : BinaryPolynomialIsAlgClosedCondition := fun K _ θ m hSubalgebraIdentity_8 m0 hm => by
  classical
  have : NumberField K := {}
  have matrixInProof_8 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m0.ne'
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  rw [Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℂ fun _ => IsAlgClosed.splits _] at hα
  obtain ⟨c, c0, hInjectiveIdentity_3⟩ := algebraMapIdentity_22 (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) α)
  obtain ⟨_, ⟨r, rfl⟩, hr⟩ := (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).exists_notMem_finite
    (Set.finite_range fun x : (K →ₐ[ℚ] ℂ) × (K →ₐ[ℚ] ℂ) => (x.2 θ - x.1 θ) / (m * c * (x.1 α - x.2 α)))
  have inj : ∀ φ ψ : K →ₐ[ℚ] ℂ, φ ≠ ψ → φ (θ + m * (r * (c * α))) - ψ (θ + m * (r * (c * α))) ≠ 0 := fun φ ψ ne e =>
    hr ⟨(φ, ψ), div_eq_of_eq_mul (mul_ne_zero (mul_ne_zero matrixInProof_8 (Nat.cast_ne_zero.2 c0.ne')) (sub_ne_zero.2 (hα.ne ne))) (by
      simp only [map_add, map_mul, map_natCast] at e; linear_combination -e)⟩
  have i1Impl := (isIntegralInProof_10 r).mul hInjectiveIdentity_3
  generalize r * (c * α) = β at inj i1Impl
  have i2Impl : ∀ (y : ℕ) (φ : K →ₐ[ℚ] ℂ), IsIntegral ℤ (φ (θ + m * β + m * y)) := fun y φ =>
    map_isIntegral_int φ ((hSubalgebraIdentity_8.add ((isIntegralInProof_10 m).mul i1Impl)).add ((isIntegralInProof_10 m).mul (isIntegralInProof_10 y)))
  have i3Impl : ∀ y : ℕ, IsIntegral ℤ ((θ + m * β + m * y - θ) / m) := fun y => by
    rw [add_assoc, add_sub_cancel_left, ← mul_add, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 m0.ne')]
    exact i1Impl.add (isIntegralInProof_10 y)
  generalize θ + m * β = η at inj i2Impl i3Impl
  choose d d0 hd using fun φ : K →ₐ[ℚ] ℂ => algebraMapIdentity_22 (((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) η).algHom φ).sub
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) η).algHom K.val)).inv
  choose w hw using @mvPolynomialMemR
  have ex : ∀ q : ℕ, ∃ y : ℕ, ∀ h : q.Prime, ¬ q ∣ m → ∀ φ : K →ₐ[ℚ] ℂ, ¬ (w h).ν (φ (η + m * y)) < 1 := fun q => by
    by_contra! z
    choose h nd φ l using z
    obtain ⟨x, y, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun y : Fin q => φ y) (by
      rw [Fintype.card_fin, AlgHom.card]; exact not_le.1 fun x => nd 0 (hm q (h 0) x))
    have := subStrictBound_2 (w (h 0)).sumLeMul (l x) (l y)
    rw [show φ x = φ y from e, ← map_sub, show η + m * (x : ℕ) - (η + m * (y : ℕ)) = ((m * ((x : ℕ) - (y : ℕ)) : ℤ) : K) by
      push_cast; ring, map_intCast, mvPolynomialIdentity (w (h 0)).sumLeMul (h 0) (valuationLePow_4 _) fun c => ((Nat.prime_iff_prime_int.1 (h 0)).dvd_or_dvd c).elim
        (fun c => nd 0 (Int.natCast_dvd_natCast.1 c)) fun c => ne (Fin.ext (by
          have := Int.eq_zero_of_abs_lt_dvd c (abs_lt.2 (by omega)); omega))] at this
    exact this.false
  choose y hy using ex
  have D0Impl : 0 < ∏ φ, d φ := prod_pos fun φ _ => d0 φ
  obtain ⟨Y, hY⟩ := Nat.chineseRemainderOfFinset y id (∏ φ, d φ).primeFactors (fun q h => (Nat.pos_of_mem_primeFactors h).ne')
    fun q h q' h' ne => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors h) (Nat.prime_of_mem_primeFactors h')).2 ne
  have lim := tendsto_finset_prod (univ : Finset (K →ₐ[ℚ] ℂ)) fun φ _ =>
    (tendsto_const_div_atTop_nhds_zero_nat (φ (η + m * Y))).add_const ((m * ∏ φ, d φ : ℕ) : ℂ)
  obtain ⟨s, s0, hs⟩ := ((eventually_gt_atTop 0).and ((Complex.continuous_re.tendsto _).comp lim |>.eventually_const_lt (u := 0) (by
    rw [zero_add, prod_const, ← Nat.cast_pow, Complex.natCast_re]; positivity))).exists
  obtain ⟨z, hz⟩ := computableGtAlgebraicNumbers (x := Algebra.norm ℚ (η + m * (Y + (∏ φ, d φ) * s : ℕ))) (by
    rw [← eq_ratCast (algebraMap ℚ ℂ), Algebra.norm_eq_prod_embeddings]; exact IsIntegral.prod _ fun φ _ => i2Impl _ φ)
  replace hz : ∏ φ : K →ₐ[ℚ] ℂ, φ (η + m * (Y + (∏ φ, d φ) * s : ℕ)) = z := by
    rw [← Algebra.norm_eq_prod_embeddings, ← hz, map_intCast]
  have z0 : 0 < z := by
    have sc : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.2 s0.ne'
    have := mul_pos (Nat.cast_pos.2 (pow_pos s0 (Fintype.card (K →ₐ[ℚ] ℂ)))) hs
    rwa [Function.comp, ← Complex.re_ofReal_mul, Complex.ofReal_natCast, Nat.cast_pow, ← card_univ, ← prod_const, ← prod_mul_distrib,
      (prod_congr rfl fun φ _ => ?_).trans hz, Complex.intCast_re, Int.cast_pos] at this
    simp only [map_add, map_mul, map_natCast, Nat.cast_add, Nat.cast_mul]
    field_simp; ring
  lift z to ℕ using z0.le
  refine ⟨_, z, i3Impl _, Int.natCast_pos.1 z0, hz, fun q hq totalDegreeEqElim nd => ?_⟩
  obtain ⟨φ, l⟩ : ∃ φ : K →ₐ[ℚ] ℂ, (w hq).ν (φ (η + m * (Y + (∏ φ, d φ) * s : ℕ))) < 1 := by
    by_contra! x
    exact ((submoduleLeOne_2 (w hq)).2 totalDegreeEqElim).ne (by
      rw [← Int.cast_natCast, ← hz, map_prod]; exact prod_eq_one fun φ _ => (monicEqZero_2 _ (i2Impl _ φ)).antisymm (x φ))
  have boundRange : ¬ q ∣ ∏ φ, d φ := fun x => hy q hq nd φ (by
    obtain ⟨c, hc⟩ := ((Nat.ModEq.add (hY q (Nat.mem_primeFactors.2 ⟨hq, x, D0Impl.ne'⟩)) (x.mul_right s).modEq_zero_nat)).dvd
    refine (congrArg _ ?_).trans_lt (addStrictBound (w _).sumLeMul l (b := ((m * c : ℤ) : ℂ) * q) (by
      rw [map_mul]; exact (mul_le_of_le_one_left ((w _).ν.nonneg _) (cardGt_5 (w _).sumLeMul _)).trans_lt (valuationLePow_4 _)))
    replace hc := congrArg (Int.cast : ℤ → ℂ) hc
    simp only [map_add, map_mul, map_natCast, Int.cast_mul, Int.cast_natCast, Int.cast_sub, add_zero, id] at hc ⊢
    linear_combination m * hc)
  obtain ⟨ρ, hρ⟩ := ext K.val.toRingHom φ.toRingHom
  have c : affineHeightIdeal (cjImpl (w hq) ρ) := let ⟨f, j, e⟩ := hw hq; ⟨f, ρ.trans j, fun _ => e _⟩
  replace l : (cjImpl (w hq) ρ).ν (K.val _) < 1 := (congrArg _ (hρ _)).trans_lt l
  generalize cjImpl (w hq) ρ = v at c l
  have u : ∀ ψ : K →ₐ[ℚ] ℂ, v.ν (ψ (η + m * (Y + (∏ φ, d φ) * s : ℕ))) < 1 → ψ = K.val := fun ψ x => by_contra fun ne => by
    have := mul_lt_one_of_nonneg_of_lt_one_right (monicEqZero_2 v (hd ψ)) (v.ν.nonneg _) (subStrictBound_2 v.sumLeMul x l)
    simp only [map_add, map_mul ψ, map_mul K.val, map_natCast, add_sub_add_right_eq_sub] at this
    rw [← map_mul] at this
    exact boundRange (((submoduleLeOne_2 v).1 ((congrArg v.ν (inv_mul_cancel_right₀ (inj _ _ ne) _).symm).trans_lt this)).trans (dvd_prod_of_mem _ (mem_univ _)))
  refine ⟨v, ⟨c, fun b hb ε e => ?_⟩, fun ψ ne => (monicEqZero_2 v (i2Impl _ ψ)).eq_of_not_lt fun x => ne (u ψ x)⟩
  obtain ⟨L, le, _, _⟩ := overSpec K
  exact mulEqSubring (F := ℚ) (a := (⟨b, le hb⟩ : L)) (isNonarchimedeanInProof_3 v.sumLeMul L.val.toRingHom) hq.ne_zero ((congrArg v.ν (map_natCast _ q)).trans_lt (valuationLePow_4 v))
    (fun σ i => Subtype.ext (DFunLike.congr_fun (u (L.val.comp (σ.toAlgHom.comp (inclusion le))) ((i _).trans_lt l)) (⟨b, hb⟩ : K))) e

theorem colLeSpan {R : Type} [CommRing R] [IsDedekindDomain R] {P J : Ideal R} (submonoidInProof_3 : P.IsMaximal) {c N : R} {r : ℕ}
    (hJImpl : Ideal.span {N} = P ^ r * J) (h : c ∉ P) (d : c ∣ N) : J ≤ Ideal.span {c} := by
  obtain ⟨y, i, hi, e⟩ := submonoidInProof_3.exists_inv h
  exact Ideal.le_of_dvd ((Ideal.isCoprime_iff_exists.2 ⟨_, Ideal.mem_span_singleton'.2 ⟨y, rfl⟩, i, hi, e⟩).pow_right.dvd_of_dvd_mul_left
    (hJImpl ▸ Ideal.dvd_span_singleton.2 (Ideal.mem_span_singleton.2 d)))

theorem vIdentityOneLtPow : MinpolySeparableCondition_2 := fun dg k E p e m v τ _ vIdentity_4 fkImpl ⟨e0, fr⟩ m0 cm => by
  classical
  obtain ⟨n, n0, hn⟩ := submoduleMatrixPos E
  have IsNoetherianRingIsAlgebraicCondition := Nat.one_lt_pow e0.ne' v.hp.1.one_lt
  have hPowEqDvdPowSelf : p ∣ p ^ e := dvd_pow_self p e0.ne'
  generalize p ^ e = Q at fr IsNoetherianRingIsAlgebraicCondition hPowEqDvdPowSelf
  have m1 := Nat.sub_pos_of_lt (Nat.one_lt_pow n0.ne' IsNoetherianRingIsAlgebraicCondition)
  have pm : ¬ p ∣ Q ^ n - 1 := fun x => v.hp.1.not_dvd_one ((Nat.dvd_sub_iff_right (by omega) (hPowEqDvdPowSelf.pow n0.ne')).1 x)
  have z := Complex.isPrimitiveRoot_exp _ m1.ne'
  generalize Complex.exp _ = ζ at z
  have existsEqNegOfNatSmul := (z.isIntegral m1).tower_top (A := ℚ)
  have := adjoin.finiteDimensional existsEqNegOfNatSmul
  obtain ⟨M, le, _, _⟩ := overSpec (E ⊔ ℚ⟮ζ⟯)
  have wittVectorLow := le (le_sup_right (a := E) (mem_adjoin_simple_self ℚ ζ))
  have tendstoGtAtTop_2 : τ ζ = ζ ^ Q := powIdentity_91 v pm z.pow_eq_one (fr _ existsEqNegOfNatSmul.isAlgebraic)
  obtain ⟨K, _, toAffinePoint_10⟩ : ∃ K : dualNumber, FiniteDimensional ℚ K ∧ ∀ b, b ∈ K ↔ b ∈ M ∧ τ b = b :=
    ⟨M ⊓ (AlgHom.equalizer (subringMonomial τ) (AlgHom.id ℚ ℂ)).toIntermediateField fun b h => (map_inv₀ τ b).trans (congrArg _ h),
      .of_injective (inclusion inf_le_left).toLinearMap (inclusion_injective inf_le_left), fun _ => Iff.rfl⟩
  have kK : k ≤ K := fun b h => (toAffinePoint_10 b).2 ⟨le (le_sup_left (a := E) (vIdentity_4 h)), fkImpl b h⟩
  have cyc : ∀ σ, submoduleMatrix_2 K σ → ∃ i : ℕ, ∀ b ∈ M, σ b = (τ ^ i) b := fun σ h => by
    obtain ⟨i, e⟩ := (mem_powers_iff_mem_zpowers.2 ((fixingSubgroup_fixedField (Subgroup.zpowers (finrankBound M τ))).le
      ((mem_fixingSubgroup_iff _ (finrankBound M σ)).2 fun b hb => Subtype.ext ((finrankBoundIdentity_15 M σ b).trans (h _ ((toAffinePoint_10 _).2 ⟨b.2,
        (finrankBoundIdentity_15 M τ b).symm.trans (congrArg _ ((mem_fixedField_iff _ _).1 hb _ (Subgroup.mem_zpowers _)))⟩))))))
    exact ⟨i, fun b h => (finrankBoundIdentity_15 M σ ⟨b, h⟩).symm.trans (by rw [← e]; simp only [← map_pow]; exact finrankBoundIdentity_15 M _ _)⟩
  have : NumberField K := {}
  let ι := K.val.toRingHom.comp (algebraMap (𝓞 K) K)
  have ii : ∀ x, IsIntegral ℤ (ι x) := fun x => map_isIntegral_int K.val x.isIntegral_coe
  obtain ⟨P, endInProof_4⟩ : ∃ P : Ideal (𝓞 K), ∀ x, x ∈ P ↔ v.ν (ι x) < 1 :=
    ⟨⟨⟨⟨{x | v.ν (ι x) < 1}, fun a b => (congrArg _ (map_add ι _ _)).trans_lt (addStrictBound v.sumLeMul a b)⟩, by simp⟩, fun c x h =>
      ((congrArg _ (map_mul ι c x)).trans (map_mul _ _ _)).trans_lt
        (mul_lt_one_of_nonneg_of_lt_one_right (monicEqZero_2 v (ii c)) (v.ν.nonneg _) h)⟩, fun _ => Iff.rfl⟩
  have instProperSpaceMatrix : ∀ t : ℕ, (t : 𝓞 K) ∈ P ↔ p ∣ t := fun t => by rw [endInProof_4, map_natCast, submoduleLeOne_2]
  have P0 : P ≠ ⊥ := fun x => Nat.cast_ne_zero.2 v.hp.1.ne_zero (x.le ((instProperSpaceMatrix p).2 dvd_rfl))
  have submonoidInProof_3 : P.IsMaximal := Ideal.IsPrime.isMaximal ⟨(Ideal.ne_top_iff_one _).2 (by simp [endInProof_4]), fun {x y} h => by
    by_contra! c
    simp only [endInProof_4, map_mul, not_lt] at h c
    exact h.not_ge (one_le_mul_of_one_le_of_one_le c.1 c.2)⟩ P0
  have countablePolynomial : Ideal.absNorm P = Q := by
    let := Ideal.Quotient.field P
    have := P.finiteQuotientOfFreeOfNeBot P0
    have := Fintype.ofFinite (𝓞 K ⧸ P)
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
    refine le_antisymm (not_lt.1 fun l => FiniteField.X_pow_card_sub_X_ne_zero (𝓞 K ⧸ P) IsNoetherianRingIsAlgebraicCondition
      (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id (fun x => ?_)
        (by rwa [FiniteField.X_pow_card_sub_X_natDegree_eq _ IsNoetherianRingIsAlgebraicCondition]))) ?_
    · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [eval_sub, eval_pow, eval_X, id, ← map_pow, sub_eq_zero, eq_comm, Ideal.Quotient.eq, endInProof_4, map_sub, map_pow]
      exact (congrArg (fun y => v.ν (y - ι x ^ Q)) ((toAffinePoint_10 _).1 x.1.2).2).symm.trans_lt
        (fr (ι x) (ii x).tower_top.isAlgebraic (monicEqZero_2 v (ii x)))
    · obtain ⟨c, hc⟩ := Nat.sub_one_dvd_pow_sub_one Q n
      have z' := z.pow m1 (hc.trans (mul_comm _ _))
      let y : 𝓞 K := ⟨⟨ζ ^ c, (toAffinePoint_10 _).2 ⟨pow_mem wittVectorLow c, by
        rw [map_pow, tendstoGtAtTop_2, pow_right_comm, ← pow_sub_one_mul (by omega), z'.pow_eq_one, one_mul]⟩⟩,
        (isIntegral_algHom_iff K.val.toRingHom.toIntAlgHom Subtype.val_injective).1 ((z.isIntegral m1).pow c)⟩
      have := FiniteField.pow_card_sub_one_eq_one (Ideal.Quotient.mk P y) fun x =>
        ((endInProof_4 _).1 (Ideal.Quotient.eq_zero_iff_mem.1 x)).ne (oneIdentity_26 (by omega) z'.pow_eq_one)
      rw [← map_pow, ← map_one (Ideal.Quotient.mk P), Ideal.Quotient.eq, endInProof_4, map_sub, map_pow, map_one] at this
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt Fintype.one_lt_card) (z'.dvd_of_pow_eq_one _ (xEqY_31 v (m := Q - 1)
        (fun x => pm (hc ▸ x.mul_right c)) (by rw [pow_right_comm, z'.pow_eq_one, one_pow, one_pow]) v.ν.map_one this))
      have := Fintype.one_lt_card (α := 𝓞 K ⧸ P)
      omega
  obtain ⟨N, hN⟩ : ∃ N, N = m * (Q ^ n - 1) * ((Module.finrank ℚ K).factorial * (p * p)) := ⟨_, rfl⟩
  have inlInr_2 : 0 < N := hN ▸ mul_pos (mul_pos m0 m1) (mul_pos (Nat.factorial_pos _) (mul_pos v.hp.1.pos v.hp.1.pos))
  obtain ⟨J, MvPolynomialMulIdentityCondition, hJImpl⟩ := Ideal.eq_prime_pow_mul_coprime (I := Ideal.span {(N : 𝓞 K)})
    (Ideal.span_singleton_eq_bot.not.2 (Nat.cast_ne_zero.2 inlInr_2.ne')) P
  generalize Multiset.count P _ = r at hJImpl
  obtain ⟨π, isUnitInProof_122, hVNotMem⟩ := Ideal.exists_mem_pow_notMem_pow_succ P P0 submonoidInProof_3.ne_top 1
  obtain ⟨u, hu, y, hy, uy⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 (Ideal.pow_sup_eq_top (n := 2) MvPolynomialMulIdentityCondition))
  obtain ⟨a, t, ia, t0, ht, ha⟩ := dg K (u + π * y : 𝓞 K) N (RingOfIntegers.isIntegral_coe _) inlInr_2 fun q h l =>
    hN ▸ ((Nat.dvd_factorial h.pos l).mul_right _).mul_left _
  obtain ⟨b, rfl⟩ : ∃ b : 𝓞 K, ((u + π * y + b * N : 𝓞 K) : K) = a := by
    obtain ⟨b, hb⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 K)).1 ia
    exact ⟨b, by
      rw [RingOfIntegers.coe_eq_algebraMap, map_add, map_mul, map_natCast, hb, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 inlInr_2.ne')]
      exact add_sub_cancel _ _⟩
  have a1 : u + π * y + b * N - π ∈ P ^ 2 := by
    rw [show u + π * y + b * N - π = (1 - π) * u + b * N by linear_combination π * uy, hN]
    push_cast
    exact add_mem (Ideal.mul_mem_left _ _ hu) (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _
      (pow_two P ▸ Ideal.mul_mem_mul ((instProperSpaceMatrix p).2 dvd_rfl) ((instProperSpaceMatrix p).2 dvd_rfl)))))
  have a2 : u + π * y + b * N - 1 ∈ J := by
    rw [show u + π * y + b * N - 1 = (π - 1) * y + b * N by linear_combination uy]
    exact add_mem (J.mul_mem_left _ hy) (J.mul_mem_left _ (Ideal.dvd_span_singleton.1 ⟨_, hJImpl.trans (mul_comm _ _)⟩))
  generalize u + π * y + b * N = a at ht ha a1 a2
  obtain ⟨A, hA⟩ := Ideal.dvd_span_singleton.2 ((P.sub_mem_iff_left (pow_one P ▸ isUnitInProof_122)).1 (Ideal.pow_le_self two_ne_zero a1))
  have tA : t = Q * Ideal.absNorm A := by
    rw [← countablePolynomial, ← map_mul, ← hA, Ideal.absNorm_span_singleton, ← Int.natAbs_natCast t]
    refine congrArg _ (Int.cast_injective (α := ℂ) ?_)
    rw [Int.cast_natCast, ← ht, ← Algebra.norm_eq_prod_embeddings, ← Algebra.coe_norm_int, map_intCast]
  have natDegreeBound : ∀ c : ℕ, 0 < c → ¬ p ∣ c → c ∣ N → IsIntegral ℤ (((a : K) - 1) / c) := fun c c0 h d => by
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.1 (colLeSpan submonoidInProof_3 hJImpl ((instProperSpaceMatrix c).not.2 h) (Nat.cast_dvd_cast d) a2)
    replace hx := congrArg (algebraMap (𝓞 K) K) hx
    rw [map_mul, map_sub, map_one, map_natCast] at hx
    exact (div_eq_of_eq_mul (Nat.cast_ne_zero.2 c0.ne') hx.symm).symm ▸ x.isIntegral_coe
  have pl : ∀ q, ∃ i : ℕ, q ∈ (Ideal.absNorm A).primeFactors → ¬ q ∣ N ∧ ∃ w : MatrixSubmoduleArithmeticAction q, One w K ∧
      (∀ b ∈ M, w.σ b = (τ ^ i) b) ∧ ∀ φ ≠ K.val, w.ν (φ a) = 1 := fun q => by
    by_cases h : q ∈ (Ideal.absNorm A).primeFactors; swap
    · exact ⟨0, fun x => (h x).elim⟩
    obtain ⟨hq, d, -⟩ := Nat.mem_primeFactors.1 h
    have nd : ¬ q ∣ N := fun x => by
      obtain ⟨R, subringInProof_28, h1, h2⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hq A d
      have matrixInProof_82 : (N : 𝓞 K) ∈ R := map_natCast (algebraMap ℤ (𝓞 K)) N ▸
        Ideal.mem_comap.1 (h1.ge (Ideal.mem_span_singleton.2 (Int.natCast_dvd_natCast.2 x)))
      rcases subringInProof_28.isPrime.mul_le.1 (hJImpl.ge.trans ((Ideal.span_singleton_le_iff_mem _).2 matrixInProof_82)) with l | l
      · obtain rfl := submonoidInProof_3.eq_of_le subringInProof_28.ne_top (Ideal.IsPrime.le_of_pow_le (hP := subringInProof_28.isPrime) l)
        exact hVNotMem (((P ^ 2).sub_mem_iff_right (Ideal.dvd_span_singleton.1 (hA ▸ pow_two P ▸ mul_dvd_mul_left P h2))).1 a1)
      · exact (Ideal.ne_top_iff_one _).1 subringInProof_28.ne_top ((R.sub_mem_iff_right (Ideal.dvd_span_singleton.1 (hA ▸ h2.mul_left P))).1 (l a2))
    obtain ⟨w, o, hw⟩ := ha q hq (tA ▸ d.mul_left Q) nd
    obtain ⟨i, hi⟩ := cyc _ o.aevalEqU
    exact ⟨i, fun _ => ⟨nd, w, o, hi, hw⟩⟩
  choose i hi using pl
  rw [← Nat.prod_factorization_pow_eq_self (n := Ideal.absNorm A) (by rintro x; rw [x] at tA; omega)] at tA
  refine ⟨K, ‹_›, a, _, (Ideal.absNorm A).factorization, i, kK, natDegreeBound m m0 (v.hp.1.coprime_iff_not_dvd.1 cm.symm)
    (hN ▸ (dvd_mul_right _ _).mul_right _), tA ▸ ht, ?_, fun q h => ?_⟩
  · obtain ⟨c, hc⟩ := computableGtAlgebraicNumbers (x := (t - 1) / (Q ^ n - 1 : ℕ)) (by
      rw [Rat.cast_div, Rat.cast_sub, Rat.cast_one, Rat.cast_natCast, Rat.cast_natCast, ← ht]
      exact prod_induction _ (fun x => IsIntegral ℤ ((x - 1) / _)) (fun _ _ => isIntegralInProof_30 (isIntegralInProof_10 _) (Nat.cast_ne_zero.2 m1.ne'))
        (by simpa using isIntegral_zero) fun φ _ => by
          simpa using map_isIntegral_int φ (natDegreeBound _ m1 pm (hN ▸ (dvd_mul_left _ _).mul_right _)))
    have h1 : 1 ≡ t [MOD Q ^ n - 1] := Nat.modEq_iff_dvd.2 ⟨c, Int.cast_injective (α := ℚ) (by
      rw [Int.cast_mul, hc, Int.cast_natCast, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 m1.ne')]; simp)⟩
    have h2 := h1.trans (tA ▸ Nat.ModEq.mul_left Q (Nat.ModEq.prod fun q h => Nat.ModEq.pow _ (show q ≡ Q ^ i q [MOD Q ^ n - 1] by
      obtain ⟨nd, w, -, hw, -⟩ := hi q h
      rw [z.eq_orderOf, ← (z.isOfFinOrder m1.ne').pow_eq_pow_iff_modEq, ← powIdentity_68 tendstoGtAtTop_2, ← hw _ wittVectorLow]
      exact (powIdentity_91 w (fun x => nd (hN ▸ (x.mul_left _).mul_right _)) z.pow_eq_one (w.fr ζ).2).symm)))
    simp only [← pow_mul, prod_pow_eq_pow_sum, ← pow_succ'] at h2
    have h3 := Nat.mod_eq_zero_of_dvd ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).1 h2)
    rw [Nat.pow_sub_one_mod_pow_sub_one] at h3
    obtain ⟨s, hs⟩ := Nat.dvd_of_mod_eq_zero (by_contra fun x => (Nat.sub_pos_of_lt (Nat.one_lt_pow x IsNoetherianRingIsAlgebraicCondition)).ne' h3)
    rw [add_comm]
    exact hs ▸ pow_mul' τ n s ▸ hn _
  · obtain ⟨nd, w, o, hw, u⟩ := hi q h
    exact ⟨fun x => nd (x.trans (hN ▸ mul_dvd_mul (dvd_mul_right _ _) ((dvd_mul_left _ _).mul_left _))), w, o.mono kK,
      fun b h => hw b (le (le_sup_left (a := E) h)), u⟩

end PureShimura.SpecialPointFrobenius

import P.ExplicitAbelianVarieties.SearchProcedure.SubmoduleEqLinearMap
import P.ExplicitAbelianVarieties.SearchProcedure.ValuationIffAdd

open ExplicitBounds.DimCondition
namespace ExplicitAbelianVarieties.AbelianVarietyEnumeration

variable {s n : ℕ} {f : Fin (s + 1) → ℤ} {Z : Finset (DepSubalgebraEndDegreeDepData f)} {φ : DepSubalgebraEndDegreeDepData f →+* AlgebraicClosureCarrier}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {w : ι → ℕ} {z : ι → DepSubalgebraEndDegreeDepData f} {u δ : DepSubalgebraEndDegreeDepData f}

section
variable {p : ℕ} [Fact p.Prime] {P : Polynomial ℤ} {x : PadicAlgCl p}

private theorem padicAlgClEqNorm_3 (m : ℤ) : ‖(m : PadicAlgCl p)‖ = ‖(m : ℚ_[p])‖ := by
  rw [← map_intCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']

private theorem oneLeNatAbs {m : ℤ} (m₀ : m ≠ 0) :
    1 ≤ m.natAbs * ‖(m : PadicAlgCl p)‖ := by
  have p₀ : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  rw [padicAlgClEqNorm_3, Padic.norm_eq_zpow_neg_valuation (Int.cast_ne_zero.2 m₀),
    Padic.valuation_intCast, zpow_neg,
    zpow_natCast, ← div_eq_mul_inv, one_le_div (by positivity)]
  exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.2 m₀) (pow_padicValNat_dvd (p := p) (n := m.natAbs))

private theorem normGtExp (e : Polynomial.aeval x P = 0) (k : ℕ) {C : ℝ} (C₀ : 0 ≤ C)
    (h : ∀ j ≠ k, ‖(P.coeff j : PadicAlgCl p)‖ * ‖x‖ ^ j ≤ C) :
      ‖(P.coeff k : PadicAlgCl p)‖ * ‖x‖ ^ k ≤ C := by
  rw [Polynomial.aeval_eq_sum_range' (n := P.natDegree + k + 1) (by omega),
    ← Finset.add_sum_erase _ _ (Finset.mem_range.2 (by omega : k < _)), add_eq_zero_iff_eq_neg] at e
  rw [← norm_pow, ← norm_mul, ← zsmul_eq_mul, e, norm_neg]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg C₀ fun j hj => ?_
  rw [zsmul_eq_mul, norm_mul, norm_pow]
  exact h j (Finset.ne_of_mem_erase hj)

private theorem normBoundInProof_32 (m : ℤ) {t : ℝ} (t₀ : 0 ≤ t) : ‖(m : PadicAlgCl p)‖ * t ≤ t :=
  mul_le_of_le_one_left t₀ (IsUltrametricDist.norm_intCast_le_one _ m)

private theorem normLeOneInProof_5 (e : Polynomial.aeval x P = 0) (hP : P.Monic) : ‖x‖ ≤ 1 := by
  refine not_lt.1 fun h => ?_
  have x₀ := one_pos.trans h
  have k := normGtExp e P.natDegree (C := ‖x‖ ^ P.natDegree / ‖x‖) (by positivity) fun j hj => by
    rcases hj.lt_or_gt with hj | hj
    · refine (normBoundInProof_32 _ (by positivity)).trans ((le_div_iff₀ x₀).2 ?_)
      exact pow_succ ‖x‖ j ▸ pow_le_pow_right₀ h.le hj
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj, Int.cast_zero, norm_zero, zero_mul]
      positivity
  rw [hP.coeff_natDegree, Int.cast_one, norm_one, one_mul] at k
  exact k.not_gt (div_lt_self (by positivity) h)

private theorem coeffLeNorm (e : Polynomial.aeval x P = 0) (h : ‖x‖ ≤ 1) :
    ‖(P.coeff 0 : PadicAlgCl p)‖ ≤ ‖x‖ := by
  simpa using normGtExp e 0 (norm_nonneg x) fun j hj =>
    (normBoundInProof_32 _ (by positivity)).trans (pow_le_of_le_one (norm_nonneg x) h hj)

private theorem normLeExp_5 (e : Polynomial.aeval x P = 0) (h : ‖x‖ < 1) {n : ℕ}
    (hn : ¬(p : ℤ) ∣ P.coeff n) :
    ‖x‖ ^ n ≤ (p : ℝ)⁻¹ := by
  classical
  have ex : ∃ n, ¬(p : ℤ) ∣ P.coeff n := ⟨n, hn⟩
  refine (pow_le_pow_of_le_one (norm_nonneg x) h.le (Nat.find_min' ex hn)).trans ?_
  have k := normGtExp e (Nat.find ex) (C := max (‖x‖ ^ Nat.find ex * ‖x‖) (p : ℝ)⁻¹) (by
    positivity) fun j hj => by
    rcases hj.lt_or_gt with hj | hj
    · refine le_max_of_le_right ((mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg x) h.le)).trans ?_)
      simpa [padicAlgClEqNorm_3] using (Padic.norm_int_le_pow_iff_dvd (P.coeff j) 1).2
        (by simpa using Nat.find_min ex hj)
    · refine le_max_of_le_left ((normBoundInProof_32 _ (by positivity)).trans ?_)
      exact pow_succ ‖x‖ _ ▸ pow_le_pow_of_le_one (norm_nonneg x) h.le hj
  rw [padicAlgClEqNorm_3, (Padic.norm_int_le_one _).eq_of_not_lt
    (mt Padic.norm_intCast_lt_one_iff.1 (Nat.find_spec ex)), one_mul] at k
  rcases le_max_iff.1 k with k | k
  · rw [(pow_nonneg (norm_nonneg x) _).eq_of_not_lt' fun o => k.not_gt (mul_lt_of_lt_one_right o h)]
    positivity
  · exact k

end

private theorem polynomialEqZero_11 (x : DepSubalgebraEndDegreeDepData f) : Polynomial.aeval x x.1.charpoly = 0 := by
  let val : DepSubalgebraEndDegreeDepData f →ₐ[ℚ] Matrix _ _ ℚ := (Algebra.adjoin ℚ {matrixInProof_288 f}).val
  refine Subtype.val_injective ((Polynomial.aeval_algHom_apply val x _).symm.trans ?_)
  exact Matrix.aeval_self_charpoly x.1

private theorem oneLeSize_2 {p : ℕ} [Fact p.Prime] {ψ : DepSubalgebraEndDegreeDepData f →+* PadicAlgCl p}
    (hψ : Function.Injective ψ)
    (x : DepSubalgebraEndDegreeDepData f) : 1 ≤ denFactorial x ∧ ‖ψ x‖ ≤ denFactorial x ∧
      (x ≠ 0 → 1 ≤ denFactorial x * ‖ψ x‖) := by
  obtain ⟨D, hD⟩ : ∃ D, D = (∑ i, ∑ j, (x.1 i j).den).factorial := ⟨_, rfl⟩
  have D₀ : 0 < D := hD ▸ Nat.factorial_pos _
  have dvd (i j) : (x.1 i j).den ∣ D := hD ▸ Nat.dvd_factorial (x.1 i j).pos
    ((Finset.single_le_sum (f := fun j => (x.1 i j).den) (fun _ _ =>
      Nat.zero_le _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, (x.1 i j).den) (fun _ _ =>
        Nat.zero_le _) (Finset.mem_univ i)))
  choose c hc using dvd
  let M : Matrix (Fin (s + 1)) (Fin (s + 1)) ℤ := fun i j => c i j * (x.1 i j).num
  have hM : M.map (algebraMap ℤ ℚ) = ((D : ℚ) • x).1 := by
    ext i j
    change ((c i j * (x.1 i j).num : ℤ) : ℚ) = D * x.1 i j
    rw [hc i j, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, mul_comm]
    push_cast
    ring
  have e : Polynomial.aeval ((D : ℤ) * ψ x) M.charpoly = 0 := by
    have : IsScalarTower ℤ ℚ (DepSubalgebraEndDegreeDepData f) := .of_algebraMap_eq' (RingHom.ext_int _ _)
    have k := polynomialEqZero_11 ((D : ℚ) • x)
    rw [← hM, Matrix.charpoly_map, Polynomial.aeval_map_algebraMap] at k
    have k' := Polynomial.aeval_algHom_apply ψ.toIntAlgHom ((D : ℚ) • x) M.charpoly
    rw [k, map_zero, Nat.cast_smul_eq_nsmul, map_nsmul, nsmul_eq_mul] at k'
    exact_mod_cast k'
  have one := normLeOneInProof_5 e M.charpoly_monic
  have le : D ≤ denFactorial x := by
    rw [denFactorial, ← hD]
    exact (Nat.le_self_pow s.succ_ne_zero D).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  refine ⟨D₀.trans_le le, ?_, fun x₀ => ?_⟩
  · have k := oneLeNatAbs (p := p) (Int.natCast_ne_zero.2 D₀.ne')
    rw [norm_mul] at one
    rw [Int.natAbs_natCast] at k
    have le' : (D : ℝ) ≤ denFactorial x := Nat.cast_le.2 le
    nlinarith [norm_nonneg (ψ x), mul_le_mul_of_nonneg_left one (D.cast_nonneg (α := ℝ))]
  · have := hψ.isDomain ψ
    obtain ⟨b, -, hb⟩ := submoduleEqLinearMap (f := f)
    have d₀ : x.1.det ≠ 0 := by
      rw [← hb, ← Algebra.norm_eq_matrix_det]
      exact (Algebra.norm_ne_zero_iff_of_basis b).2 x₀
    have d : (M.det : ℚ) = D ^ (s + 1) * x.1.det := by
      rw [← eq_intCast (algebraMap ℤ ℚ), RingHom.map_det, RingHom.mapMatrix_apply, hM]
      exact (Matrix.det_smul x.1 _).trans (by rw [Fintype.card_fin])
    have M₀ : M.det ≠ 0 := Int.cast_ne_zero.1 (d ▸ mul_ne_zero (by positivity) d₀)
    have d' : M.det * x.1.det.den = D ^ (s + 1) * x.1.det.num := by
      rw [← Int.cast_inj (α := ℚ), Int.cast_mul, d, mul_assoc, Int.cast_natCast, Rat.mul_den_eq_num]
      norm_cast
    have le' : M.det.natAbs ≤ denFactorial x := by
      have k := congrArg Int.natAbs d'
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
        Int.natAbs_natCast] at k
      rw [denFactorial, ← hD, mul_add, ← k]
      exact (Nat.le_mul_of_pos_right _ x.1.det.pos).trans le_self_add
    have k := coeffLeNorm e one
    rw [norm_mul] at k
    refine (oneLeNatAbs (p := p) M₀).trans (mul_le_mul (Nat.cast_le.2 le') ?_
      (norm_nonneg _) (by positivity))
    simpa [Matrix.det_eq_sign_charpoly_coeff] using k.trans (normBoundInProof_32 _ (norm_nonneg _))

theorem SpecCommRingCatCondition.rangeIff_6 (h : SpecCommRingCatCondition Z φ) (hw : Function.Injective w) (δ₀ : δ ≠ 0)
    (int : IsIntegral ℤ (φ δ)) :
    BelowSizeCondition Z w z δ u ↔ PrimeAlgebraicNumbersCondition_3 (φ δ) (φ u) (Set.range fun i => φ (z i)) := by
  rw [BelowSizeCondition, h.valuationIffAdd hw]
  refine ⟨fun k p _ j e => ?_, fun k p _ j _ => ?_⟩
  · simpa [e] using k p j (by simp)
  have φ₀ : φ δ ≠ 0 := (map_ne_zero_iff φ h.injective).2 δ₀
  have hP := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ int
  have root {q : ℕ} [Fact q.Prime] (j : AlgebraicClosureCarrier →+* PadicAlgCl q) :
    Polynomial.aeval (j (φ δ)) (minpoly ℤ (φ δ)) = 0 :=
    (Polynomial.aeval_algHom_apply j.toIntAlgHom _ _).trans
      ((congrArg j (minpoly.aeval ℤ (φ δ))).trans j.map_zero)
  have deg : (minpoly ℤ (φ δ)).natDegree ≤ s + 1 := by
    rw [← (minpoly.monic int).natDegree_map (algebraMap ℤ ℚ), ← hP]
    refine (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ _ (p := δ.1.charpoly) ?_)
      δ.1.charpoly_monic.ne_zero).trans_eq (by simp)
    exact (Polynomial.aeval_algHom_apply φ.toRatAlgHom δ _).trans (by rw [polynomialEqZero_11, map_zero])
  rcases (normLeOneInProof_5 (root j) (minpoly.monic int)).eq_or_lt with e | e
  · simpa [e] using k p j e
  obtain ⟨i, hi⟩ : ∃ i, φ (z i) ≠ 0 := by
    have a₀ : (minpoly ℤ (φ δ)).coeff 0 ≠ 0 := fun o =>
      minpoly.coeff_zero_ne_zero (int.tower_top (A := ℚ)) φ₀ (by simp [hP, o])
    obtain ⟨q, hq, prime⟩ := Nat.exists_infinite_primes (((minpoly ℤ (φ δ)).coeff 0).natAbs + 1)
    have := Fact.mk prime
    let j' : AlgebraicClosureCarrier →+* PadicAlgCl q := (IsAlgClosed.lift : AlgebraicClosureCarrier →ₐ[ℚ] PadicAlgCl q)
    obtain ⟨_, ⟨i, rfl⟩, hi, -⟩ :=
      k q j' ((normLeOneInProof_5 (root j') (minpoly.monic int)).eq_of_not_lt fun o =>
      (normLeExp_5 (root j') o (n := 0) fun d => (Nat.le_of_dvd (Int.natAbs_pos.2 a₀)
        (Int.natCast_dvd.1 d)).not_gt hq).not_gt (by
          simpa using inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 prime.one_lt)))
    exact ⟨i, hi⟩
  refine ⟨_, ⟨i, rfl⟩, hi, ?_⟩
  have inj : Function.Injective (j.comp φ) := j.injective.comp h.injective
  obtain ⟨-, hu, -⟩ := oneLeSize_2 inj u
  obtain ⟨z₁, -, hz⟩ := oneLeSize_2 inj (z i)
  replace hz := hz fun o => hi (by rw [o, map_zero])
  have prime : p.Prime := Fact.out
  have small : ‖j (φ δ)‖ ^ (s + 1) ≤ (p : ℝ)⁻¹ :=
    (pow_le_pow_of_le_one (norm_nonneg _) e.le deg).trans
    (normLeExp_5 (root j) e (by
      simpa [(minpoly.monic int).coeff_natDegree, Int.natCast_dvd] using prime.ne_one))
  have largeImpl : denFactorial u * denFactorial (z i) ≤ p ^ (denFactorial u * ∑ i,
    denFactorial (z i)) := (Nat.mul_le_mul_left _ (Finset.single_le_sum
    (f := fun i => denFactorial (z i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))).trans
      (Nat.lt_pow_self prime.one_lt).le
  have p₀ : (0 : ℝ) < p := Nat.cast_pos.2 prime.pos
  have z₀ : (0 : ℝ) < denFactorial (z i) := Nat.cast_pos.2 z₁
  rw [map_mul, map_mul, map_pow, map_pow, norm_mul, norm_pow, pow_mul]
  refine le_of_mul_le_mul_left (le_trans ?_ hz) z₀
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (by
    positivity) small _) hu (norm_nonneg _)
    (by positivity)) z₀.le).trans ?_
  rw [inv_pow, mul_left_comm, inv_mul_le_one₀ (by positivity), mul_comm]
  exact_mod_cast largeImpl

end ExplicitAbelianVarieties.AbelianVarietyEnumeration

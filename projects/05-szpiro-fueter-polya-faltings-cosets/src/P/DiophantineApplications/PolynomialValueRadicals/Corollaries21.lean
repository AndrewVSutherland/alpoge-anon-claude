module
public import P.DiophantineApplications.PolynomialValueRadicals.CastRingHomSeparableCondition
public import P.DiophantineApplications.PolynomialValueRadicals.QualitativeNaturalAbcCondition
public import P.DiophantineApplications.PolynomialValueRadicals.CastRingHomEval

@[expose] public section

noncomputable section

namespace Corollaries

open Polynomial AbcStatement

def CastRingHomSeparableCondition_62 (c : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (α : ℝ) (f : ℤ[X]), (f.map (Int.castRingHom ℚ)).Separable →
    (∀ q : ℚ, (f.map (Int.castRingHom ℚ)).eval q ≠ 0) → (f.map (Int.castRingHom ℝ)).eval α = 0 →
    ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ (a : ℤ) (b : ℕ), 0 < b →
      1 / ((c f.natDegree H n : ℝ) * (b : ℝ) ^ (2 + 1 / ((n : ℝ) + 1))) ≤ |α - a / b|

def corollariesInProof_142 (K : ℕ → ℕ → ℕ → ℕ) (e H n : ℕ) : ℕ := (K e H n + 1) * (e + 1) ^ 2 * (H + 3) ^ (e + 1)

private lemma natDegreeIdentity_29 {F : Type*} [Field F] (f : ℤ[X]) (a b : ℤ) (hb : (b : F) ≠ 0) :
    (rangeNatDegree f a b : F) = (b : F) ^ f.natDegree * (f.map (Int.castRingHom F)).eval ((a : F) / b) := by
  rw [eval_eq_sum_range' (n := f.natDegree + 1) (lt_of_le_of_lt natDegree_map_le (Nat.lt_succ_self _)),
    Finset.mul_sum, rangeNatDegree]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hbiImpl : (b : F) ^ i ≠ 0 := pow_ne_zero _ hb
  rw [coeff_map, eq_intCast, div_pow, ← pow_sub_mul_pow (b : F) hi]
  field_simp

private lemma oneBound_388 (K : ℕ → ℕ → ℕ → ℕ) (e H n : ℕ) : 1 ≤ corollariesInProof_142 K e H n := by
  unfold corollariesInProof_142
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

private lemma natDegreeLeSub_7 {K : ℕ → ℕ → ℕ → ℕ} (h : CastRingHomSeparableCondition_3 K) {α : ℝ} {f : ℤ[X]}
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (oneLeExpExp : ∀ q : ℚ, (f.map (Int.castRingHom ℚ)).eval q ≠ 0)
    (hα : (f.map (Int.castRingHom ℝ)).eval α = 0) (rEqZero : f ≠ 0) (hf2 : 2 ≤ f.natDegree) {H n : ℕ}
    (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) {a b : ℤ} (hab : IsCoprime a b) (hb : 0 < b) :
    1 / ((corollariesInProof_142 K f.natDegree H n : ℝ) * (b : ℝ) ^ (2 + 1 / ((n : ℝ) + 1))) ≤ |α - a / b| := by
  set s : ℝ := 1 / ((n : ℝ) + 1) with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := by
    rw [hs, div_le_one (by positivity)]
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hc : (corollariesInProof_142 K f.natDegree H n : ℝ) =
      ((K f.natDegree H n : ℝ) + 1) * (((f.natDegree + 1) ^ 2 * (H + 3) ^ (f.natDegree + 1) : ℕ) : ℝ) := by
    simp only [corollariesInProof_142]
    push_cast
    ring
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hNormEqLtOfLeOfLt_2 : (0 : ℝ) < b := by linarith
  have hcomapImpl : (1 : ℝ) ≤ corollariesInProof_142 K f.natDegree H n := by exact_mod_cast oneBound_388 K _ H n
  have hQ : 1 ≤ (b : ℝ) ^ (2 + s) := Real.one_le_rpow hb1 (by linarith)
  by_cases ht : 1 ≤ |α - a / b|
  · refine le_trans ?_ ht
    rw [div_le_one (by positivity)]
    nlinarith
  rw [not_le] at ht
  have hBall : rangeNatDegree f a b ≠ 0 := by
    intro h0
    have hBMemRoots : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    have h := natDegreeIdentity_29 (F := ℚ) f a b hBMemRoots
    rw [h0, Int.cast_zero] at h
    exact oneLeExpExp _ ((mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hBMemRoots))
  have hbF : b * rangeNatDegree f a b ≠ 0 := mul_ne_zero hb.ne' hBall
  have h1 := h f hsep H n hH a b hab hbF
  have hradImpl : (naturalRadical (b * rangeNatDegree f a b).natAbs : ℝ) ≤ (b : ℝ) * |(rangeNatDegree f a b : ℝ)| := by
    have h : naturalRadical (b * rangeNatDegree f a b).natAbs ≤ (b * rangeNatDegree f a b).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hbF) (Nat.prod_primeFactors_dvd _)
    calc (naturalRadical (b * rangeNatDegree f a b).natAbs : ℝ) ≤ ((b * rangeNatDegree f a b).natAbs : ℝ) := by
          exact_mod_cast h
      _ = (b : ℝ) * |(rangeNatDegree f a b : ℝ)| := by
          rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_mul, abs_mul, abs_of_pos hNormEqLtOfLeOfLt_2]
  have hL := castRingHomEval_2 rEqZero le_rfl hH hα (x := (a : ℝ) / b)
    (by rw [abs_sub_comm]; exact ht.le)
  set M : ℝ := (((f.natDegree + 1) ^ 2 * (H + 3) ^ (f.natDegree + 1) : ℕ) : ℝ) with hM
  have hF : |(rangeNatDegree f a b : ℝ)| ≤ (b : ℝ) ^ f.natDegree * (M * |α - a / b|) := by
    rw [natDegreeIdentity_29 f a b hNormEqLtOfLeOfLt_2.ne', abs_mul, abs_of_pos (pow_pos hNormEqLtOfLeOfLt_2 _), abs_sub_comm α]
    exact mul_le_mul_of_nonneg_left hL (pow_pos hNormEqLtOfLeOfLt_2 _).le
  have hE : (0 : ℝ) ≤ (f.natDegree : ℝ) - 1 - s := by
    have : (2 : ℝ) ≤ f.natDegree := by exact_mod_cast hf2
    linarith
  have hmax : (b : ℝ) ≤ max |(a : ℝ)| |(b : ℝ)| := le_max_of_le_right (le_abs_self _)
  have hP : 0 < (b : ℝ) ^ ((f.natDegree : ℝ) - 1 - s) := Real.rpow_pos_of_pos hNormEqLtOfLeOfLt_2 _
  have hpowImpl : (b : ℝ) * (b : ℝ) ^ f.natDegree =
      (b : ℝ) ^ ((f.natDegree : ℝ) - 1 - s) * (b : ℝ) ^ (2 + s) := by
    rw [← Real.rpow_add hNormEqLtOfLeOfLt_2, ← pow_succ', ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have hK0 : (0 : ℝ) ≤ K f.natDegree H n := Nat.cast_nonneg _
  have hLogEqLogNatCastNonneg_4 : (0 : ℝ) ≤ naturalRadical (b * rangeNatDegree f a b).natAbs := Nat.cast_nonneg _
  have hmainImpl : (b : ℝ) ^ ((f.natDegree : ℝ) - 1 - s) * 1 ≤ (b : ℝ) ^ ((f.natDegree : ℝ) - 1 - s) *
      (((K f.natDegree H n : ℝ) + 1) * M * (b : ℝ) ^ (2 + s) * |α - a / b|) :=
    calc (b : ℝ) ^ ((f.natDegree : ℝ) - 1 - s) * 1 ≤ max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - s) := by
          rw [mul_one]
          exact Real.rpow_le_rpow hNormEqLtOfLeOfLt_2.le hmax hE
      _ ≤ (K f.natDegree H n : ℝ) * (naturalRadical (b * rangeNatDegree f a b).natAbs : ℝ) := h1
      _ ≤ ((K f.natDegree H n : ℝ) + 1) * (naturalRadical (b * rangeNatDegree f a b).natAbs : ℝ) := by nlinarith
      _ ≤ ((K f.natDegree H n : ℝ) + 1) * ((b : ℝ) * ((b : ℝ) ^ f.natDegree * (M * |α - a / b|))) := by
          gcongr
          exact hradImpl.trans (mul_le_mul_of_nonneg_left hF hNormEqLtOfLeOfLt_2.le)
      _ = ((K f.natDegree H n : ℝ) + 1) * (((b : ℝ) * (b : ℝ) ^ f.natDegree) * (M * |α - a / b|)) := by ring
      _ = _ := by rw [hpowImpl]; ring
  have h2 := le_of_mul_le_mul_left hmainImpl hP
  have hMPos : (0 : ℝ) < M := by rw [hM]; positivity
  rw [hc, div_le_iff₀ (mul_pos (mul_pos (by positivity) hMPos) (by positivity))]
  linarith

theorem notSeparableZeroCastRingHom {K : ℕ → ℕ → ℕ → ℕ} (h : CastRingHomSeparableCondition_3 K) :
    CastRingHomSeparableCondition_62 (corollariesInProof_142 K) := by
  intro α f hsep oneLeExpExp hα H n hH a b hb
  have rEqZero : f ≠ 0 := by
    rintro rfl
    exact not_separable_zero (by simpa using hsep)
  have hCastRingHomNeNotSeparableZero : f.map (Int.castRingHom ℚ) ≠ 0 := fun h0 => not_separable_zero (h0 ▸ hsep)
  have hdegImpl := natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective f
  have hf2 : 2 ≤ f.natDegree := by
    by_contra hlt
    rw [not_le] at hlt
    rcases Nat.lt_succ_iff.mp hlt |>.lt_or_eq with h0 | h1
    · have hfd : f.natDegree = 0 := by omega
      rw [eq_C_of_natDegree_eq_zero hfd, Polynomial.map_C, eval_C] at hα
      apply rEqZero
      rw [eq_C_of_natDegree_eq_zero hfd]
      simpa using hα
    · have h1Impl : (f.map (Int.castRingHom ℚ)).degree = 1 := by
        rw [degree_eq_natDegree hCastRingHomNeNotSeparableZero, hdegImpl, h1]
        rfl
      obtain ⟨r, hr⟩ := exists_root_of_degree_eq_one h1Impl
      exact oneLeExpExp r hr
  have hC : (0 : ℝ) < corollariesInProof_142 K f.natDegree H n := by exact_mod_cast oneBound_388 K _ H n
  have hg : 0 < Int.gcd a b := Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast hb.ne')
  obtain ⟨g, a', b', hg0, hcop, ha, hb'⟩ := Int.exists_gcd_one' hg
  have hMulBound_24 : (0 : ℝ) < g := by exact_mod_cast hg0
  have haR : (a : ℝ) = a' * g := by exact_mod_cast ha
  have finiteIndexInProof_16 : ((b : ℤ) : ℝ) = b' * g := by exact_mod_cast hb'
  have hMulIdentity_223 : (b : ℝ) = b' * g := by exact_mod_cast finiteIndexInProof_16
  have hCoeffEqPosOfNeZero_2 : 0 < b' := by
    have h : (0 : ℤ) < b' * g := by rw [← hb']; exact_mod_cast hb
    by_contra h'
    rw [not_lt] at h'
    have : (0 : ℤ) ≤ g := by exact_mod_cast hg0.le
    nlinarith
  have hHbIdentity_2 : (0 : ℝ) < b' := by exact_mod_cast hCoeffEqPosOfNeZero_2
  have hle : (b' : ℝ) ≤ b := by
    rw [hMulIdentity_223]
    have : (1 : ℝ) ≤ g := by exact_mod_cast hg0
    nlinarith
  have hab : (a : ℝ) / b = a' / b' := by
    rw [haR, hMulIdentity_223]
    exact mul_div_mul_right _ _ hMulBound_24.ne'
  calc 1 / ((corollariesInProof_142 K f.natDegree H n : ℝ) * (b : ℝ) ^ (2 + 1 / ((n : ℝ) + 1)))
        ≤ 1 / ((corollariesInProof_142 K f.natDegree H n : ℝ) * (b' : ℝ) ^ (2 + 1 / ((n : ℝ) + 1))) :=
        one_div_le_one_div_of_le (mul_pos hC (Real.rpow_pos_of_pos hHbIdentity_2 _))
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hHbIdentity_2.le hle (by positivity)) hC.le)
    _ ≤ |α - a' / b'| := natDegreeLeSub_7 h hsep oneLeExpExp hα rEqZero hf2 hH
          (Int.isCoprime_iff_gcd_eq_one.mpr hcop) hCoeffEqPosOfNeZero_2
    _ = |α - a / b| := by rw [hab]

theorem isIntegralIsIntegral_5 {c : ℕ → ℕ → ℕ → ℕ} (hc : ∀ e H n, 0 < c e H n)
    (h : CastRingHomSeparableCondition_62 c) : IsAlgebraicIrrationalCondition := by
  intro α hα hirr ε hε
  have hint : IsIntegral ℚ α := hα.isIntegral
  have hIrreducibleEqMinpoly : Irreducible (minpoly ℚ α) := minpoly.irreducible hint
  have hMinpolyDistinct_3 : ∀ r : ℚ, (minpoly ℚ α).eval r ≠ 0 := by
    intro r hr
    have h1 : minpoly ℚ α = minpoly ℚ r :=
      minpoly.eq_of_irreducible_of_monic hIrreducibleEqMinpoly (by simpa [aeval_def] using hr) (minpoly.monic hint)
    rw [minpoly.eq_X_sub_C'] at h1
    have h2 := minpoly.aeval ℚ α
    rw [h1] at h2
    simp only [map_sub, aeval_X, aeval_C, sub_eq_zero] at h2
    exact hirr ⟨r, h2.symm⟩
  obtain ⟨d, hd, hf⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (minpoly ℚ α)
  set f := IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ α) with eNNReal_17
  have hd0Impl : (d : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hd
  have hfQImpl : f.map (Int.castRingHom ℚ) = C (d : ℚ) * minpoly ℚ α := by
    rw [← algebraMap_int_eq, hf, ← smul_eq_C_mul, Int.cast_smul_eq_zsmul]
  have hsep : (f.map (Int.castRingHom ℚ)).Separable := by
    rw [hfQImpl]
    exact ((irreducible_isUnit_mul (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hd0Impl))).mpr hIrreducibleEqMinpoly).separable
  have oneLeExpExp : ∀ q : ℚ, (f.map (Int.castRingHom ℚ)).eval q ≠ 0 := by
    intro q
    rw [hfQImpl, eval_mul, eval_C]
    exact mul_ne_zero hd0Impl (hMinpolyDistinct_3 q)
  have hCastRingHomIdentity_14 : (f.map (Int.castRingHom ℝ)).eval α = 0 := by
    have hfR : f.map (Int.castRingHom ℝ) = (C (d : ℚ) * minpoly ℚ α).map (algebraMap ℚ ℝ) := by
      rw [← hfQImpl, map_map]
      congr 1
    rw [hfR, eval_map_algebraMap, map_mul, aeval_C, minpoly.aeval, mul_zero]
  set H : ℕ := f.support.sup fun i => (f.coeff i).natAbs with idxInProof_2
  have hH : ∀ i, |f.coeff i| ≤ (H : ℤ) := by
    intro i
    by_cases hi : i ∈ f.support
    · have := Finset.le_sup (f := fun i => (f.coeff i).natAbs) hi
      rw [Int.abs_eq_natAbs]
      exact_mod_cast this
    · rw [notMem_support_iff.mp hi]
      simp
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hC : (0 : ℝ) < c f.natDegree H n := by exact_mod_cast hc _ H n
  refine ⟨1 / (c f.natDegree H n : ℝ), by positivity, fun a b hb => ?_⟩
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  calc 1 / (c f.natDegree H n : ℝ) / (b : ℝ) ^ (2 + ε) = 1 / ((c f.natDegree H n : ℝ) * (b : ℝ) ^ (2 + ε)) := by
        rw [div_div]
    _ ≤ 1 / ((c f.natDegree H n : ℝ) * (b : ℝ) ^ (2 + 1 / ((n : ℝ) + 1))) :=
        one_div_le_one_div_of_le (mul_pos hC (Real.rpow_pos_of_pos (by linarith) _))
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)) hC.le)
    _ ≤ |α - a / b| := h α f hsep oneLeExpExp hCastRingHomIdentity_14 H n hH a b hb

theorem computableGt_228 {K : ℕ → ℕ → ℕ → ℕ} (hK : Computable fun p : ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2) :
    Computable fun p : ℕ × ℕ × ℕ => corollariesInProof_142 K p.1 p.2.1 p.2.2 := by
  have hpowImpl : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  have hmul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have haddImpl : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have he : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hH : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have he1 : Computable fun p : ℕ × ℕ × ℕ => p.1 + 1 := haddImpl.comp he (Computable.const 1)
  exact hmul.comp (hmul.comp (haddImpl.comp hK (Computable.const 1)) (hpowImpl.comp he1 (Computable.const 2)))
    (hpowImpl.comp (haddImpl.comp hH (Computable.const 3)) he1)

end Corollaries

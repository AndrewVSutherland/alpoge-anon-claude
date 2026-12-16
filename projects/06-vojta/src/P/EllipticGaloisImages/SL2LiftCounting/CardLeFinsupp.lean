module
public import P.EllipticGaloisImages.SL2LiftCounting.CountIdentity
public import P.EllipticGaloisImages.SL2LiftCounting.RangeFilterLeCount
public import P.EllipticGaloisImages.SL2LiftCounting.LogLeMul
public import P.EllipticGaloisImages.SL2LiftCounting.LogLeIoc
public import P.EllipticGaloisImages.SL2LiftCounting.LogBound

@[expose] public section

namespace ValLtZModTheory

private theorem logLeCount {p : ℕ} [hpf : Fact p.Prime]
    (G : Matrix (Fin 2) (Fin 2) (ZMod p)) (hG : G.det = 1) (hG₀ : G 1 0 ≠ 0) {T : ℕ}
    (hT : p ^ 12 ≤ T) (hT₀ : 2 ^ 800 ≤ T) :
    (T : ℝ) ^ 2 / (1000 * p ^ 3 * Real.log T ^ 2) ≤ countImpl p G T := by
  classical
  have hp := hpf.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨hValueNonneg_95, hpL⟩ := powLeMul_37 hp2 hT hT₀
  have hLogBound_47 : 2 * p * (T / (2 * p)) ≤ T := Nat.mul_div_le T (2 * p)
  have hAddOrderOfEqN : T < 2 * p * (T / (2 * p) + 1) := by
    have h1 := Nat.div_add_mod T (2 * p)
    have h2 := Nat.mod_lt T (show 0 < 2 * p by omega)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  set L := T / (2 * p) with hL
  set P := (Finset.Ioc (L / 8) L).filter Nat.Prime with hP
  have hmemP : ∀ l ∈ P, l.Prime ∧ 2 * p < l ∧ L + 1 ≤ 8 * l ∧ l ≤ L := by
    intro l hl
    simp only [hP, Finset.mem_filter, Finset.mem_Ioc] at hl
    exact ⟨hl.2, by omega, by omega, hl.1.2⟩
  have hZModDistinct_8 : ∀ l ∈ P, (l : ZMod p) ≠ 0 := by
    intro l hl
    obtain ⟨hlpImpl, hplImpl, -, -⟩ := hmemP l hl
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have := (Nat.prime_dvd_prime_iff_eq hp hlpImpl).1 hdvd
    omega
  have hAlgebraMapEqAeval_2 : ∀ l ∈ P, polynomialMvPolynomial_7 p (G 1 0) l * l ≤ T := by
    intro l hl
    obtain ⟨-, -, -, hAlgebraMapEqLL⟩ := hmemP l hl
    have h1 : polynomialMvPolynomial_7 p (G 1 0) l * l ≤ 2 * p * l :=
      Nat.mul_le_mul_right _ (mulStrictBound_5 (G 1 0) l).le
    have h2 : 2 * p * l ≤ 2 * p * L := Nat.mul_le_mul_left _ hAlgebraMapEqLL
    omega
  have hSubmoduleLeH : ∀ l ∈ P, T ≤ 17 * p * l := by
    intro l hl
    obtain ⟨-, -, h8Impl, -⟩ := hmemP l hl
    have h1 : 2 * p * (L + 1) ≤ 2 * p * (8 * l) := Nat.mul_le_mul_left _ h8Impl
    have h2 : 2 * p * (8 * l) ≤ 17 * p * l := by
      have e1 : 2 * p * (8 * l) = 16 * (p * l) := by ring
      have e2 : 17 * p * l = 17 * (p * l) := by ring
      omega
    omega
  have hs : ∀ c ∈ P.image (fun l => polynomialMvPolynomial_7 p (G 1 0) l * l),
      2 ≤ c ∧ c ≤ T ∧ (c : ZMod p) = G 1 0 := by
    intro c hc
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨hlpImpl, -, -, -⟩ := hmemP l hl
    refine ⟨?_, hAlgebraMapEqAeval_2 l hl, zModIdentity_178 _ (hZModDistinct_8 l hl)⟩
    have h1 := pBound_2 p (G 1 0) l
    have h2 := hlpImpl.two_le
    calc 2 ≤ 1 * 2 := by norm_num
      _ ≤ polynomialMvPolynomial_7 p (G 1  0) l * l := Nat.mul_le_mul (by omega) h2
  have hcountImpl := rangeFilterLeCount G hG (isUnit_iff_ne_zero.2 hG₀) _ hs
  rw [Finset.sum_image fun l hl l' hl' h => injOnGtPrime (G 1 0)
    ⟨(hmemP l hl).1, (hmemP l hl).2.1.le⟩ ⟨(hmemP l' hl').1, (hmemP l' hl').2.1.le⟩ h] at hcountImpl
  have hper : ∀ l ∈ P, (l : ℝ) / (3 * p * (Nat.log 2 p + 2)) ≤
      rangeFilter_17 p (polynomialMvPolynomial_7 p (G 1 0) l * l) (G 0 0) (G 1 1) := by
    intro l hl
    obtain ⟨hlpImpl, hplImpl, -, -⟩ := hmemP l hl
    exact logLeMul_17 hp hlpImpl hplImpl hG₀ (hAlgebraMapEqAeval_2 l hl)
      (logLePow_58 hp2 hT hT₀ (hSubmoduleLeH l hl)) _ _
  have hk : (0 : ℝ) < 3 * p * (Nat.log 2 p + 2) := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  calc (T : ℝ) ^ 2 / (1000 * p ^ 3 * Real.log T ^ 2)
      ≤ (L : ℝ) ^ 2 / (64 * Real.log L) / (3 * p * (Nat.log 2 p + 2)) :=
        logBound_329 hp2 hT hT₀
    _ ≤ (∑ l ∈ P, (l : ℝ)) / (3 * p * (Nat.log 2 p + 2)) := by
        gcongr
        exact Nat.logLeIoc hValueNonneg_95
    _ = ∑ l ∈ P, (l : ℝ) / (3 * p * (Nat.log 2 p + 2)) := Finset.sum_div _ _ _
    _ ≤ ∑ l ∈ P, (rangeFilter_17 p (polynomialMvPolynomial_7 p (G 1 0) l * l) (G 0 0) (G 1 1) : ℝ) :=
        Finset.sum_le_sum hper
    _ ≤ countImpl p G T := by exact_mod_cast hcountImpl

theorem cardLeFinsupp {p : ℕ} [Fact p.Prime] (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) {T : ℕ}
    (hT : p ^ 12 ≤ T) (hT₀ : 2 ^ 800 ≤ T) :
    (T : ℝ) ^ 2 / (1000 * p ^ 3 * Real.log T ^ 2) ≤
      countImpl p (g : Matrix (Fin 2) (Fin 2) (ZMod p)) T := by
  have hdetImpl : (g : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 := g.det_coe
  by_cases h : (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 0
  · rw [← countIdentity_3]
    refine logLeCount _ ?_ ?_ hT hT₀
    · rw [Matrix.det_mul, hdetImpl, Matrix.det_fin_two_of]
      ring
    · have h2 := hdetImpl
      rw [Matrix.det_fin_two, h, mul_zero, sub_zero] at h2
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, h,
        zero_mul, mul_one, zero_add]
      exact right_ne_zero_of_mul (h2 ▸ one_ne_zero)
  · exact logLeCount _ hdetImpl h hT hT₀

end ValLtZModTheory

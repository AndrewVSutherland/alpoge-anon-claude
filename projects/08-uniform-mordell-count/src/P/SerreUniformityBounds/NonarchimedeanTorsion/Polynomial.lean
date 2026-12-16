module
public import P.SerreUniformityBounds.NonarchimedeanTorsion.CorollariesCondition4

@[expose] public section

namespace Corollaries.EqXAddCOfDegreeLeOneRescaleXTheory

open AbcStatement Real PowerSeries Matrix

def factorialInProof_166 (n : ℕ) : ℕ := 6 * (3 * n + 1).factorial

noncomputable def polynomialInProof_98 (P : ℕ → Polynomial ℤ) (M : ℕ) : (Polynomial ℤ)⟦X⟧ :=
  PowerSeries.mk fun n => Polynomial.C (((factorialInProof_166 M / factorialInProof_166 n) ^ (100 * n) : ℕ) : ℤ) * P n

noncomputable def polynomialInProof_110 (P : ℕ → Polynomial ℤ) (M : ℕ) (j₀ : ℤ) (k : ℕ × ℕ) :
    (Polynomial ℤ)⟦X⟧ :=
  (C (Polynomial.C j₀) + C (Polynomial.C ((factorialInProof_166 M : ℤ) ^ 100)) * X) ^ k.1 *
    (C (Polynomial.C j₀) + polynomialInProof_98 P M) ^ k.2

noncomputable def polynomialInProof_66 (P : ℕ → Polynomial ℤ) (M : ℕ) (j₀ : ℤ) (k : ℕ × ℕ) (m : ℕ) :
    Polynomial ℤ :=
  coeff m (polynomialInProof_110 P M j₀ k)

noncomputable def polynomialInProof_64 (p h : ℕ) (a b : ℤ) (w : Polynomial ℤ) (m : ℕ) :
    Polynomial ℤ :=
  ∑ i ∈ Finset.range (m + 1), Polynomial.C (w.coeff i * (p : ℤ) ^ (h * (m - i))) *
    (Polynomial.C a + Polynomial.C b * Polynomial.X) ^ (2 * h * i)

noncomputable def rangeCoeff_20 (m : ℕ) (f : ℂ⟦X⟧) : ℝ :=
  ∑ n ∈ Finset.range (m + 1), ‖coeff n f‖

def factorialInProof_73 (M : ℕ) : ℕ :=
  1728 + factorialInProof_166 M ^ 100 + (M + 1) ^ 2 * factorialInProof_166 M ^ (300 * M)

theorem coeffLeNatDegree_5 {f g : (Polynomial ℤ)⟦X⟧}
    (hf : ∀ n, (coeff n f).natDegree ≤ n) (hg : ∀ n, (coeff n g).natDegree ≤ n) (n : ℕ) :
    (coeff n (f * g)).natDegree ≤ n := by
  rw [coeff_mul]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  refine (Polynomial.natDegree_mul_le).trans ?_
  have := hf x.1
  have := hg x.2
  omega

theorem coeffLeN_5 {f g : (Polynomial ℤ)⟦X⟧}
    (hf : ∀ n, (coeff n f).natDegree ≤ n) (hg : ∀ n, (coeff n g).natDegree ≤ n) (n : ℕ) :
    (coeff n (f + g)).natDegree ≤ n := by
  rw [map_add]
  exact (Polynomial.natDegree_add_le _ _).trans (max_le (hf n) (hg n))

theorem coeffLeN_8 {f : (Polynomial ℤ)⟦X⟧}
    (hf : ∀ n, (coeff n f).natDegree ≤ n) (k n : ℕ) :
    (coeff n (f ^ k)).natDegree ≤ n := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs <;> simp
  | succ k ih => rw [pow_succ]; exact coeffLeNatDegree_5 ih hf n

theorem coeffLeN (c : ℤ) (n : ℕ) :
    (coeff n (C (Polynomial.C c) : (Polynomial ℤ)⟦X⟧)).natDegree ≤ n := by
  rw [coeff_C]
  split_ifs <;> simp

theorem coeffLeN_2 (c : ℤ) (n : ℕ) :
    (coeff n (C (Polynomial.C c) * X : (Polynomial ℤ)⟦X⟧)).natDegree ≤ n := by
  rw [coeff_C_mul, coeff_X]
  split_ifs <;> simp

theorem polynomialLeM (P : ℕ → Polynomial ℤ) (hP : ∀ n, (P n).natDegree ≤ n)
    (M : ℕ) (j₀ : ℤ) (k : ℕ × ℕ) (m : ℕ) : (polynomialInProof_66 P M j₀ k m).natDegree ≤ m := by
  have hs : ∀ n, (coeff n (polynomialInProof_98 P M)).natDegree ≤ n := fun n => by
    rw [polynomialInProof_98, coeff_mk]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (hP n)
  exact coeffLeNatDegree_5
    (coeffLeN_8 (coeffLeN_5 (coeffLeN j₀)
      (coeffLeN_2 _)) _)
    (coeffLeN_8 (coeffLeN_5 (coeffLeN j₀) hs) _) m

theorem rescaleIdentity_3 {K : Type} [Field K] (t r : K) : rescale t (C r) = C r := by
  ext n
  rw [coeff_rescale, coeff_C]
  split_ifs with h
  · subst h; simp
  · simp

theorem mvPolynomialEqSum_15 {K : Type} [Field K] [CharZero K] (D : ℕ)
    (c : Fin (D + 1) × Fin (D + 1) → ℚ) (x y : K⟦X⟧) :
    MvPolynomial.aeval ![x, y] (mvPolynomialInProof_214 D c) =
      ∑ k, C (c k : K) * x ^ (k.1 : ℕ) * y ^ (k.2 : ℕ) := by
  simp only [mvPolynomialInProof_214, map_sum, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, PowerSeries.algebraMap_apply]
  rfl

theorem mvPolynomialIffPolynomial_2 (P : ℕ → Polynomial ℤ) (M D : ℕ) (j₀ : ℤ)
    {K : Type} [Field K] [CharZero K] (u : K) (φ : K⟦X⟧)
    (hφ : ∀ n < M, ((factorialInProof_166 n : ℕ) : K) ^ (100 * n) * coeff n φ = Polynomial.aeval u (P n))
    (c : Fin (D + 1) × Fin (D + 1) → ℚ) :
    (X : K⟦X⟧) ^ M ∣ MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] (mvPolynomialInProof_214 D c) ↔
      ∀ m < M, ∑ k, (c k : K) * Polynomial.aeval u (polynomialInProof_66 P M j₀ ((k.1 : ℕ), (k.2 : ℕ)) m) = 0 := by
  classical
  have hMatrixIdentity_2 : ((factorialInProof_166 M : ℕ) : K) ≠ 0 := by
    have : 0 < factorialInProof_166 M := by unfold factorialInProof_166; positivity
    exact_mod_cast this.ne'
  set g : K := ((factorialInProof_166 M : ℕ) : K) ^ 100 with hg
  have hg0 : g ≠ 0 := pow_ne_zero _ hMatrixIdentity_2
  set t : K := g⁻¹ with ht
  have ht0Impl : t ≠ 0 := inv_ne_zero hg0
  have eqnCutSubIff : t * g = 1 := inv_mul_cancel₀ hg0
  have key : ∀ n, t ^ n * ((factorialInProof_166 M : ℕ) : K) ^ (100 * n) = 1 := by
    intro n
    rw [pow_mul, ← hg, ← mul_pow, eqnCutSubIff, one_pow]
  set ev : Polynomial ℤ →+* K := (Polynomial.aeval u : Polynomial ℤ →ₐ[ℤ] K).toRingHom with logHeightLeFinrank
  have hPolynomialEqMvPolynomial : ∀ z : ℤ, ev (Polynomial.C z) = (z : K) := by
    intro z; simp [logHeightLeFinrank]
  set ψ : K⟦X⟧ := PowerSeries.map ev (polynomialInProof_98 P M) with hψ
  have h1 : (X : K⟦X⟧) ^ M ∣ φ - rescale t ψ := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    rw [map_sub, coeff_rescale, hψ, coeff_map, polynomialInProof_98, coeff_mk, map_mul, hPolynomialEqMvPolynomial]
    have hdivImpl : factorialInProof_166 n ∣ factorialInProof_166 M := by
      simp only [factorialInProof_166]
      exact Nat.mul_dvd_mul_left 6 (Nat.factorial_dvd_factorial (by omega))
    have hcast : ((factorialInProof_166 M / factorialInProof_166 n : ℕ) : K) * (factorialInProof_166 n : K) = factorialInProof_166 M := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel hdivImpl]
    have hPolynomialIdentity_11 : ev (P n) = Polynomial.aeval u (P n) := rfl
    rw [hPolynomialIdentity_11, ← hφ n hn]
    have hfin : t ^ n * (((factorialInProof_166 M / factorialInProof_166 n : ℕ) : K) ^ (100 * n) *
        ((factorialInProof_166 n : K) ^ (100 * n) * coeff n φ)) = coeff n φ := by
      rw [← mul_assoc (((factorialInProof_166 M / factorialInProof_166 n : ℕ) : K) ^ (100 * n)), ← mul_pow, hcast,
        ← mul_assoc,
        key, one_mul]
    simp only [Int.cast_pow, Int.cast_natCast, Nat.cast_pow] at hfin ⊢
    rw [hfin, sub_self]
  have h2 : (X : K⟦X⟧) ^ M ∣
      MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] (mvPolynomialInProof_214 D c) -
        MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + rescale t ψ] (mvPolynomialInProof_214 D c) := by
    rw [mvPolynomialEqSum_15, mvPolynomialEqSum_15, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro k _
    rw [← mul_sub]
    apply dvd_mul_of_dvd_right
    refine h1.trans ?_
    have := sub_dvd_pow_sub_pow (C (j₀ : K) + φ) (C (j₀ : K) + rescale t ψ) (k.2 : ℕ)
    rwa [add_sub_add_left_eq_sub] at this
  have h3 : (X : K⟦X⟧) ^ M ∣
      MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] (mvPolynomialInProof_214 D c) ↔
      (X : K⟦X⟧) ^ M ∣
        MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + rescale t ψ] (mvPolynomialInProof_214 D c) := by
    constructor
    · intro hb
      have := dvd_sub hb h2
      rwa [sub_sub_cancel] at this
    · intro hc
      have := dvd_add h2 hc
      rwa [sub_add_cancel] at this
  set F : K⟦X⟧ := ∑ k : Fin (D + 1) × Fin (D + 1),
    C (c k : K) * PowerSeries.map ev (polynomialInProof_110 P M j₀ ((k.1 : ℕ), (k.2 : ℕ))) with hF
  have hmono : ∀ k : ℕ × ℕ, PowerSeries.map ev (polynomialInProof_110 P M j₀ k) =
      (C (j₀ : K) + C g * X) ^ k.1 * (C (j₀ : K) + ψ) ^ k.2 := by
    intro k
    simp only [polynomialInProof_110, map_mul, map_pow, map_add, PowerSeries.map_C, PowerSeries.map_X, hPolynomialEqMvPolynomial,
      hψ]
    congr 3
    simp [hg]
  have h4 : rescale t F =
      MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + rescale t ψ] (mvPolynomialInProof_214 D c) := by
    rw [mvPolynomialEqSum_15, hF, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hX : C g * (C t * X) = (X : K⟦X⟧) := by
      rw [← mul_assoc, ← map_mul, mul_comm g t, eqnCutSubIff, map_one, one_mul]
    rw [hmono]
    simp only [map_mul, map_pow, map_add, rescaleIdentity_3, rescale_X, hX]
    ring
  rw [h3, ← h4, PowerSeries.X_pow_dvd_iff]
  refine forall₂_congr fun m _ => ?_
  rw [coeff_rescale, hF, map_sum]
  simp only [coeff_C_mul, coeff_map]
  rw [mul_eq_zero, or_iff_right (pow_ne_zero _ ht0Impl)]
  rfl

theorem polynomialIdentity_104 {K : Type} [Field K] (p h : ℕ) (a b : ℤ) (w : Polynomial ℤ)
    (m : ℕ) (hw : w.natDegree ≤ m) (θ : K) (hp : (p : K) ≠ 0) :
    (p : K) ^ (h * m) * Polynomial.aeval (((a : K) + b * θ) ^ (2 * h) / (p : K) ^ h) w =
      Polynomial.aeval θ (polynomialInProof_64 p h a b w m) := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hw), Finset.mul_sum]
  simp only [polynomialInProof_64, map_sum, map_mul, map_pow, map_add, Polynomial.aeval_X,
    eq_intCast, map_intCast, map_natCast]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpowImpl : (p : K) ^ (h * m) = (p : K) ^ (h * (m - i)) * ((p : K) ^ h) ^ i := by
    rw [← pow_mul, ← pow_add]
    congr 1
    rw [← Nat.mul_add, Nat.sub_add_cancel hi']
  have hph : ((p : K) ^ h) ^ i ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hp)
  rw [zsmul_eq_mul, hpowImpl, div_pow, ← pow_mul, ← pow_mul]
  field_simp

theorem polynomialEqCoeff_7 {K : Type} [CommRing K] (mp R : Polynomial ℤ)
    (hmp : mp.Monic) (hNatDegreeIdentity_26 : mp.natDegree = 2) (θ : K) (hθ : Polynomial.aeval θ mp = 0) :
    Polynomial.aeval θ R = ((R %ₘ mp).coeff 0 : K) + ((R %ₘ mp).coeff 1 : K) * θ := by
  rw [← Polynomial.aeval_modByMonic_eq_self_of_root hθ]
  have hdegImpl : (R %ₘ mp).degree ≤ 1 := by
    have hNeInProof : mp ≠ 1 := by
      rintro rfl
      simp at hNatDegreeIdentity_26
    have h1 := Polynomial.natDegree_modByMonic_lt R hmp hNeInProof
    have h2 : (R %ₘ mp).natDegree ≤ 1 := by omega
    simpa using Polynomial.degree_le_of_natDegree_le h2
  conv_lhs => rw [Polynomial.eq_X_add_C_of_degree_le_one hdegImpl]
  simp only [map_add, map_mul, Polynomial.aeval_X, eq_intCast, map_intCast]
  ring

theorem coeffPolynomial (mp R : Polynomial ℤ) (hmp : mp.Monic)
    (hNatDegreeIdentity_26 : mp.natDegree = 2) (realInProof_69 : ℂ) (hPolynomialEqZero_3 : Polynomial.aeval realInProof_69 mp = 0)
    (hLe_137 : 1 / 2 ≤ |realInProof_69.im|) (algOfSizeAlgebraMap_3 : ‖realInProof_69‖ = 1) :
    |((R %ₘ mp).coeff 0 : ℝ)| ≤ 3 * ‖Polynomial.aeval realInProof_69 R‖ ∧
      |((R %ₘ mp).coeff 1 : ℝ)| ≤ 3 * ‖Polynomial.aeval realInProof_69 R‖ := by
  have key := polynomialEqCoeff_7 mp R hmp hNatDegreeIdentity_26 realInProof_69 hPolynomialEqZero_3
  set z := Polynomial.aeval realInProof_69 R
  set α := (R %ₘ mp).coeff 0
  set β := (R %ₘ mp).coeff 1
  have himImpl : z.im = (β : ℝ) * realInProof_69.im := by rw [key]; simp
  have hβ : |(β : ℝ)| ≤ 2 * ‖z‖ := by
    have h1 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    rw [himImpl, abs_mul] at h1
    nlinarith [mul_le_mul_of_nonneg_left hLe_137 (abs_nonneg (β : ℝ))]
  have hα : |(α : ℝ)| ≤ 3 * ‖z‖ := by
    have hz : (α : ℂ) = z - β * realInProof_69 := by rw [key]; ring
    calc |(α : ℝ)| = ‖(α : ℂ)‖ := (Complex.norm_intCast α).symm
      _ = ‖z - β * realInProof_69‖ := by rw [hz]
      _ ≤ ‖z‖ + ‖(β : ℂ) * realInProof_69‖ := norm_sub_le _ _
      _ = ‖z‖ + |(β : ℝ)| := by rw [norm_mul, algOfSizeAlgebraMap_3, mul_one, Complex.norm_intCast]
      _ ≤ 3 * ‖z‖ := by linarith
  exact ⟨hα, hβ.trans (by linarith [norm_nonneg z])⟩

theorem rangeCoeffBound_2 (m : ℕ) (f g : ℂ⟦X⟧) :
    rangeCoeff_20 m (f * g) ≤ rangeCoeff_20 m f * rangeCoeff_20 m g := by
  unfold rangeCoeff_20
  have hdisj : ((Finset.range (m + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun n => Finset.HasAntidiagonal.antidiagonal n) := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxa hxb
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxa hxb
    exact hab (hxa.symm.trans hxb)
  calc ∑ n ∈ Finset.range (m + 1), ‖coeff n (f * g)‖
      ≤ ∑ n ∈ Finset.range (m + 1), ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
          ‖coeff x.1 f‖ * ‖coeff x.2 g‖ := by
        gcongr with n hn
        rw [coeff_mul]
        exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ => norm_mul _ _))
    _ = ∑ x ∈ (Finset.range (m + 1)).biUnion (fun n => Finset.HasAntidiagonal.antidiagonal n),
          ‖coeff x.1 f‖ * ‖coeff x.2 g‖ := (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ x ∈ Finset.range (m + 1) ×ˢ Finset.range (m + 1), ‖coeff x.1 f‖ * ‖coeff x.2 g‖ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro x hx
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hx
          obtain ⟨n, hn, hx⟩ := hx
          simp only [Finset.mem_product, Finset.mem_range]
          omega
        · intros; positivity
    _ = _ := by rw [Finset.sum_product, Finset.sum_mul_sum]

lemma aevalLeSupport_5 {f : Polynomial ℤ} {c : ℝ} (hc : ∀ i, |(f.coeff i : ℝ)| ≤ c)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖Polynomial.aeval z f‖ ≤ (f.natDegree + 1) * c := by
  rw [Polynomial.aeval_eq_sum_range]
  calc _ ≤ ∑ i ∈ Finset.range (f.natDegree + 1), ‖f.coeff i • z ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (f.natDegree + 1), c := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [zsmul_eq_mul, norm_mul, norm_pow]
        calc _ ≤ |(f.coeff i : ℝ)| * 1 := by
              gcongr
              · simp [Complex.norm_intCast]
              · exact pow_le_one₀ (norm_nonneg _) hz
          _ ≤ c := by simpa using hc i
    _ = _ := by simp

noncomputable abbrev polynomialInProof_90 (u : ℂ) : (Polynomial ℤ)⟦X⟧ →+* ℂ⟦X⟧ :=
  PowerSeries.map (Polynomial.aeval u).toRingHom

lemma rangeCoeffNonneg (m : ℕ) (f : ℂ⟦X⟧) : 0 ≤ rangeCoeff_20 m f :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma coeffLeRangeCoeff {m n : ℕ} (h : n ≤ m) (f : ℂ⟦X⟧) :
    ‖coeff n f‖ ≤ rangeCoeff_20 m f :=
  Finset.single_le_sum (f := fun n => ‖coeff n f‖) (fun _ _ => norm_nonneg _)
    (show n ∈ Finset.range (m + 1) from Finset.mem_range.mpr (by omega))

lemma rangeCoeffBound_3 (m : ℕ) (f g : ℂ⟦X⟧) :
    rangeCoeff_20 m (f + g) ≤ rangeCoeff_20 m f + rangeCoeff_20 m g := by
  unfold rangeCoeff_20
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ => by rw [map_add]; exact norm_add_le _ _

lemma rangeCoeffEqNorm (m : ℕ) (a : ℂ) : rangeCoeff_20 m (C a) = ‖a‖ := by
  unfold rangeCoeff_20
  rw [Finset.sum_eq_single 0]
  · simp
  · intro n _ hn; simp [coeff_C, hn]
  · intro h; simp at h

lemma rangeCoeffLeNorm (m : ℕ) (a : ℂ) : rangeCoeff_20 m (C a * X) ≤ ‖a‖ := by
  unfold rangeCoeff_20
  calc _ ≤ ∑ n ∈ Finset.range (m + 2), ‖coeff n (C a * X)‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega)
          fun _ _ _ => norm_nonneg _
    _ = ‖coeff 1 (C a * X)‖ := by
        refine Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega)) fun n _ hn => ?_
        simp [coeff_C_mul, coeff_X, hn]
    _ = ‖a‖ := by simp

lemma rangeCoeffEqOne_2 (m : ℕ) : rangeCoeff_20 m (1 : ℂ⟦X⟧) = 1 := by
  rw [← map_one (C (R := ℂ)), rangeCoeffEqNorm, norm_one]

lemma rangeCoeffBound_4 (m : ℕ) (f : ℂ⟦X⟧) (k : ℕ) :
    rangeCoeff_20 m (f ^ k) ≤ rangeCoeff_20 m f ^ k := by
  induction k with
  | zero => simp [rangeCoeffEqOne_2]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (rangeCoeffBound_2 m _ _).trans
      (mul_le_mul_of_nonneg_right ih (rangeCoeffNonneg m f))

lemma oneLeFactorial_6 (n : ℕ) : 1 ≤ factorialInProof_166 n := by
  unfold factorialInProof_166; have := Nat.factorial_pos (3 * n + 1); omega

lemma factorialBound_42 {n M : ℕ} (h : n ≤ M) : factorialInProof_166 n ≤ factorialInProof_166 M := by
  unfold factorialInProof_166
  exact Nat.mul_le_mul_left _ (Nat.factorial_le (by omega))

lemma factorialBound_40 {n M : ℕ} (hn : n ≤ M) :
    (factorialInProof_166 M / factorialInProof_166 n) ^ (100 * n) * ((n + 1) * factorialInProof_166 n ^ (200 * n)) ≤
      (M + 1) * factorialInProof_166 M ^ (300 * M) := by
  have hc := oneLeFactorial_6 M
  calc _ ≤ factorialInProof_166 M ^ (100 * n) * ((M + 1) * factorialInProof_166 M ^ (200 * n)) := by
        gcongr
        all_goals first | exact Nat.div_le_self _ _ | omega | exact factorialBound_42 hn
    _ ≤ factorialInProof_166 M ^ (100 * M) * ((M + 1) * factorialInProof_166 M ^ (200 * M)) := by
        gcongr
    _ = (M + 1) * factorialInProof_166 M ^ (300 * M) := by ring_nf

theorem polynomialLePow_4 (P : ℕ → Polynomial ℤ)
    (hPdeg : ∀ n, (P n).natDegree ≤ n)
    (rescaleInProof : ∀ n i, ((P n).coeff i).natAbs ≤ factorialInProof_166 n ^ (200 * n))
    (M : ℕ) (j₀ : ℤ) (hMulLeAdd : |j₀| ≤ 1728) (D : ℕ) (k : ℕ × ℕ) (hk1Impl : k.1 ≤ D) (hk2Impl : k.2 ≤ D)
    (m : ℕ) (hm : m < M) (u : ℂ) (hu : ‖u‖ = 1) :
    ‖Polynomial.aeval u (polynomialInProof_66 P M j₀ k m)‖ ≤ (factorialInProof_73 M : ℝ) ^ (2 * D) := by
  have hc1 : (1 : ℝ) ≤ factorialInProof_166 M := by exact_mod_cast oneLeFactorial_6 M
  have hc0 : (0 : ℝ) ≤ factorialInProof_166 M := zero_le_one.trans hc1
  have hPBound_9 := pow_nonneg hc0 100
  have hPowNonnegIdentity_2 := pow_nonneg hc0 (300 * M)
  have hB1 : (1 : ℝ) ≤ factorialInProof_73 M := by
    unfold factorialInProof_73; push_cast; nlinarith
  have hj : ‖((j₀ : ℤ) : ℂ)‖ ≤ 1728 := by rw [Complex.norm_intCast]; exact_mod_cast hMulLeAdd
  have hg : ∀ a : ℤ, (Polynomial.aeval u).toRingHom (Polynomial.C a) = (a : ℂ) := by
    intro a; simp
  have h1 : rangeCoeff_20 m (polynomialInProof_90 u (C (Polynomial.C j₀) +
      C (Polynomial.C ((factorialInProof_166 M : ℤ) ^ 100)) * X)) ≤ factorialInProof_73 M := by
    rw [map_add, map_mul, PowerSeries.map_C, PowerSeries.map_C, PowerSeries.map_X, hg, hg]
    calc _ ≤ _ := rangeCoeffBound_3 m _ _
      _ ≤ 1728 + (factorialInProof_166 M : ℝ) ^ 100 := by
          rw [rangeCoeffEqNorm]
          gcongr
          refine (rangeCoeffLeNorm m _).trans (le_of_eq ?_)
          push_cast; rw [norm_pow, Complex.norm_natCast]
      _ ≤ factorialInProof_73 M := by
          unfold factorialInProof_73; push_cast; nlinarith
  have htermImpl : ∀ n ≤ m, ‖coeff n (polynomialInProof_90 u (polynomialInProof_98 P M))‖ ≤
      ((M + 1) * factorialInProof_166 M ^ (300 * M) : ℕ) := by
    intro n hn
    rw [PowerSeries.coeff_map, polynomialInProof_98, coeff_mk]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, eq_intCast, Int.cast_natCast,
      norm_mul]
    have hSumMemRange : ‖Polynomial.aeval u (P n)‖ ≤ (n + 1) * (factorialInProof_166 n ^ (200 * n) : ℕ) := by
      calc _ ≤ ((P n).natDegree + 1) * ((factorialInProof_166 n ^ (200 * n) : ℕ) : ℝ) :=
            aevalLeSupport_5 (fun i => by
              rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast rescaleInProof n i) hu.le
        _ ≤ _ := by gcongr; exact_mod_cast hPdeg n
    calc _ ≤ (((factorialInProof_166 M / factorialInProof_166 n) ^ (100 * n) : ℕ) : ℝ) *
          ((n + 1) * (factorialInProof_166 n ^ (200 * n) : ℕ)) := by
          gcongr
          all_goals simp [map_natCast]
      _ ≤ _ := by exact_mod_cast factorialBound_40 (M := M) (n := n) (by omega)
  have h2 : rangeCoeff_20 m (polynomialInProof_90 u (C (Polynomial.C j₀) + polynomialInProof_98 P M)) ≤ factorialInProof_73 M := by
    rw [map_add, PowerSeries.map_C, hg]
    calc _ ≤ _ := rangeCoeffBound_3 m _ _
      _ ≤ 1728 + ((M + 1) * ((M + 1) * factorialInProof_166 M ^ (300 * M) : ℕ) : ℝ) := by
          rw [rangeCoeffEqNorm]
          gcongr
          unfold rangeCoeff_20
          calc _ ≤ ∑ n ∈ Finset.range (m + 1), (((M + 1) * factorialInProof_166 M ^ (300 * M) : ℕ) : ℝ) :=
                Finset.sum_le_sum fun n hn => htermImpl n (by simp at hn; omega)
            _ = (m + 1) * (((M + 1) * factorialInProof_166 M ^ (300 * M) : ℕ) : ℝ) := by simp
            _ ≤ _ := by gcongr
      _ ≤ factorialInProof_73 M := by
          unfold factorialInProof_73; push_cast; nlinarith
  have hF : Polynomial.aeval u (polynomialInProof_66 P M j₀ k m) =
      coeff m (polynomialInProof_90 u (polynomialInProof_110 P M j₀ k)) := by
    rw [PowerSeries.coeff_map]; rfl
  rw [hF, polynomialInProof_110, map_mul (polynomialInProof_90 u), map_pow (polynomialInProof_90 u), map_pow (polynomialInProof_90 u)]
  calc _ ≤ rangeCoeff_20 m _ := coeffLeRangeCoeff le_rfl _
    _ ≤ _ := rangeCoeffBound_2 m _ _
    _ ≤ (factorialInProof_73 M : ℝ) ^ k.1 * (factorialInProof_73 M : ℝ) ^ k.2 := by
        gcongr
        · exact rangeCoeffNonneg _ _
        · exact (rangeCoeffBound_4 m _ _).trans (pow_le_pow_left₀ (rangeCoeffNonneg _ _) h1 _)
        · exact (rangeCoeffBound_4 m _ _).trans (pow_le_pow_left₀ (rangeCoeffNonneg _ _) h2 _)
    _ ≤ (factorialInProof_73 M : ℝ) ^ D * (factorialInProof_73 M : ℝ) ^ D := by
        gcongr
    _ = _ := by ring

theorem factorialLePow_6 (M D : ℕ) (hM : M ≤ 10 ^ 16) (hD : D ≤ 10 ^ 9) :
    3 * factorialInProof_73 M ^ (2 * D) ≤ 2 ^ 2 ^ 160 := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = 2 ^ 160 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 3 * 10 ^ 16 + 1 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ, G = 300 * 10 ^ 16 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ, W = 2 * 10 ^ 9 := ⟨_, rfl⟩
  rw [← hT]
  have hMN : 3 * M + 1 ≤ N := by omega
  have hExpIdentity_32 : 3 * M + 1 ≤ 2 ^ 55 := by omega
  have hf : (3 * M + 1).factorial ≤ 2 ^ (55 * N) := by
    calc (3 * M + 1).factorial ≤ (3 * M + 1) ^ (3 * M + 1) := Nat.factorial_le_pow _
      _ ≤ (2 ^ 55) ^ (3 * M + 1) := Nat.pow_le_pow_left hExpIdentity_32 _
      _ ≤ (2 ^ 55) ^ N := Nat.pow_le_pow_right (by positivity) hMN
      _ = 2 ^ (55 * N) := by rw [← pow_mul]
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = 3 + 55 * N := ⟨_, rfl⟩
  have hc : factorialInProof_166 M ≤ 2 ^ E := by
    unfold factorialInProof_166
    rw [hE, pow_add]
    have h6Impl : (6 : ℕ) ≤ 2 ^ 3 := by norm_num
    exact Nat.mul_le_mul h6Impl hf
  have hE1 : E * 100 ≤ E * G := Nat.mul_le_mul_left _ (by omega)
  have hE2Impl : E * (300 * M) ≤ E * G := Nat.mul_le_mul_left _ (by omega)
  have t1 : factorialInProof_166 M ^ 100 ≤ 2 ^ (E * G) := by
    calc factorialInProof_166 M ^ 100 ≤ (2 ^ E) ^ 100 := Nat.pow_le_pow_left hc _
      _ = 2 ^ (E * 100) := by rw [← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hE1
  have t2 : factorialInProof_166 M ^ (300 * M) ≤ 2 ^ (E * G) := by
    calc factorialInProof_166 M ^ (300 * M) ≤ (2 ^ E) ^ (300 * M) := Nat.pow_le_pow_left hc _
      _ = 2 ^ (E * (300 * M)) := by rw [← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hE2Impl
  have t3Impl : (M + 1) ^ 2 ≤ 2 ^ 108 := by
    have hLogEqLogLeSubOneOfPos : M + 1 ≤ 2 ^ 54 := by omega
    calc (M + 1) ^ 2 ≤ (2 ^ 54) ^ 2 := Nat.pow_le_pow_left hLogEqLogLeSubOneOfPos 2
      _ = 2 ^ 108 := by rw [← pow_mul]
  have univPiFinset : (1 : ℕ) ≤ 2 ^ (E * G) := Nat.one_le_two_pow
  have hB : factorialInProof_73 M ≤ 2 ^ (E * G + 110) := by
    unfold factorialInProof_73
    rw [pow_add]
    have ltOfLeOfNeSubAddCancel : (M + 1) ^ 2 * factorialInProof_166 M ^ (300 * M) ≤ 2 ^ 108 * 2 ^ (E * G) :=
      Nat.mul_le_mul t3Impl t2
    generalize 2 ^ (E * G) = Y at t1 univPiFinset ltOfLeOfNeSubAddCancel ⊢
    have hPowIdentity_522 : (2 : ℕ) ^ 108 = 324518553658426726783156020576256 := by norm_num
    have hPowIdentity_90 : (2 : ℕ) ^ 110 = 1298074214633706907132624082305024 := by norm_num
    rw [hPowIdentity_522] at ltOfLeOfNeSubAddCancel
    rw [hPowIdentity_90]
    omega
  have hD2Impl : 2 * D ≤ W := by omega
  have hexpImpl : 2 + (E * G + 110) * W ≤ T := by
    rw [hT, hE, hN, hG, hW]; norm_num
  calc 3 * factorialInProof_73 M ^ (2 * D) ≤ 2 ^ 2 * (2 ^ (E * G + 110)) ^ W := by
        have h3 : (3 : ℕ) ≤ 2 ^ 2 := by norm_num
        refine Nat.mul_le_mul h3 ?_
        calc factorialInProof_73 M ^ (2 * D) ≤ (2 ^ (E * G + 110)) ^ (2 * D) :=
              Nat.pow_le_pow_left hB _
          _ ≤ _ := Nat.pow_le_pow_right (by positivity) hD2Impl
    _ = 2 ^ (2 + (E * G + 110) * W) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ T := Nat.pow_le_pow_right (by norm_num) hexpImpl

end Corollaries.EqXAddCOfDegreeLeOneRescaleXTheory

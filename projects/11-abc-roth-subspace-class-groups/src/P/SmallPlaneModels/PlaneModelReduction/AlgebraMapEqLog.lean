import P.SmallPlaneModels.PlaneModelReduction.PolynomialNatDegree

noncomputable section
namespace ExplicitBounds.PlaneModelReduction
open Arithmetic Arithmetic.PlaneModel
open NumberField Polynomial IntermediateField Module Arithmetic.D

variable {K : Type} [Field K] [NumberField K]

private lemma logLeHeight_3 (c : K) :
    Real.log (max 1 (house c)) ≤ Height.logHeight₁ c := by
  obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun φ : K →+* ℂ ↦ ‖φ c‖₊)
  have logMax_18 : house c = InfinitePlace.mk φ c := by
    rw [house_eq_sup', hφ, InfinitePlace.apply, coe_nnnorm]
  set w := InfinitePlace.mk φ
  have hw : 0 ≤ w c := by rw [logMax_18.symm]; exact house_nonneg c
  rw [logMax_18, ← Real.posLog_eq_log_max_one hw, NumberField.logHeight₁_eq]
  have h₁ : Real.posLog (w c) ≤ w.mult * Real.posLog (w c) :=
    le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  have h₂ : (w.mult : ℝ) * Real.posLog (w c) ≤ ∑ v : InfinitePlace K, v.mult * Real.posLog (v c) :=
    Finset.single_le_sum (f := fun v : InfinitePlace K ↦ (v.mult : ℝ) * Real.posLog (v c))
      (fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ w)
  have h₃ : 0 ≤ ∑ᶠ v : FinitePlace K, Real.posLog (v c) := finsum_nonneg fun _ ↦ Real.posLog_nonneg
  linarith

private lemma heightEqFinrank_5 (c : K) :
    Height.logHeight₁ c = finrank ℚ K * AbcStatement.ht c := by
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr finrank_pos
  rw [AbcStatement.ht, mul_div_cancel₀ _ hd.ne']

private lemma supportLeTotalDegree {R : Type*} [CommSemiring R] (G : MvPolynomial (Fin 2) R) {δ : ℕ}
    (hδ : G.totalDegree ≤ δ) : G.support.card ≤ (δ + 1) ^ 2 := by
  have hle : ∀ finsuppAntidiagIffDegree ∈ G.support, finsuppAntidiagIffDegree 0 ≤ δ ∧ finsuppAntidiagIffDegree 1 ≤ δ := by
    intro finsuppAntidiagIffDegree hmo
    have h := (MvPolynomial.le_totalDegree hmo).trans hδ
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h
    omega
  calc G.support.card ≤ (Finset.range (δ + 1) ×ˢ Finset.range (δ + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun finsuppAntidiagIffDegree ↦ (finsuppAntidiagIffDegree 0, finsuppAntidiagIffDegree 1)) ?_ ?_
        · intro finsuppAntidiagIffDegree hmo
          have := hle finsuppAntidiagIffDegree hmo
          simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
          omega
        · intro a _ b _ hab
          simp only [Prod.mk.injEq] at hab
          ext i
          fin_cases i
          exacts [hab.1, hab.2]
    _ = (δ + 1) ^ 2 := by simp [sq]

theorem algebraMapEqLog (G : MvPolynomial (Fin 2) K) (δ : ℕ) (H : ℝ)
    (hδ : G.totalDegree ≤ δ)
    (hH : ∀ m, AbcStatement.ht (G.coeff m) ≤ H) :
    ∃ (m : ℕ) (G₀ : MvPolynomial (Fin 2) (𝓞 K)), 0 < m ∧ G₀.map (algebraMap (𝓞 K) K) = (m : K) • G ∧
      Real.log m ≤ finrank ℚ K * (δ + 1) ^ 2 * H ∧
      ∀ finsuppAntidiagIffDegree, Real.log (max 1 (house ((G₀.coeff finsuppAntidiagIffDegree : 𝓞 K) : K))) ≤
          2 * finrank ℚ K * (δ + 1) ^ 2 * (H + 1) := by
  choose n hn0Impl hnle hIsIntegralEqBy_2 using fun c : K ↦ NumberField.exists_nat_le_mulHeight₁ c
  have hd : (0 : ℝ) ≤ finrank ℚ K := Nat.cast_nonneg _
  have hH0 : 0 ≤ H := (div_nonneg (Height.zero_le_logHeight₁ _) hd).trans (hH 0)
  have logInProof_157 : ∀ finsuppAntidiagIffDegree, Height.logHeight₁ (G.coeff finsuppAntidiagIffDegree) ≤ finrank ℚ K * H := fun finsuppAntidiagIffDegree ↦ by
    rw [heightEqFinrank_5]; exact mul_le_mul_of_nonneg_left (hH finsuppAntidiagIffDegree) hd
  have hLogLeAdd_2 : ∀ c : K, Real.log (n c) ≤ Height.logHeight₁ c := fun c ↦
    Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hn0Impl c))) (hnle c)
  set m := ∏ finsuppAntidiagIffDegree ∈ G.support, n (G.coeff finsuppAntidiagIffDegree) with hm
  have hm0 : 0 < m := Finset.prod_pos fun finsuppAntidiagIffDegree _ ↦ Nat.pos_of_ne_zero (hn0Impl _)
  have hint : ∀ finsuppAntidiagIffDegree, IsIntegral ℤ ((m : K) * G.coeff finsuppAntidiagIffDegree) := by
    intro finsuppAntidiagIffDegree
    by_cases hmo : finsuppAntidiagIffDegree ∈ G.support
    · rw [hm, ← Finset.mul_prod_erase _ _ hmo, Nat.cast_mul, mul_comm ((n (G.coeff finsuppAntidiagIffDegree) : ℕ) : K),
          mul_assoc]
      exact (isIntegral_natCast _).mul (hIsIntegralEqBy_2 _)
    · rw [MvPolynomial.notMem_support_iff.mp hmo, mul_zero]; exact isIntegral_zero
  let a : (Fin 2 →₀ ℕ) → 𝓞 K := fun finsuppAntidiagIffDegree ↦ ⟨(m : K) * G.coeff finsuppAntidiagIffDegree, hint finsuppAntidiagIffDegree⟩
  have ha : ∀ finsuppAntidiagIffDegree, ((a finsuppAntidiagIffDegree : 𝓞 K) : K) = m * G.coeff finsuppAntidiagIffDegree := fun _ ↦ rfl
  clear_value a
  let G₀ : MvPolynomial (Fin 2) (𝓞 K) := ∑ finsuppAntidiagIffDegree ∈ G.support, MvPolynomial.monomial finsuppAntidiagIffDegree (a finsuppAntidiagIffDegree)
  have hG₀ : ∀ finsuppAntidiagIffDegree, ((G₀.coeff finsuppAntidiagIffDegree : 𝓞 K) : K) = m * G.coeff finsuppAntidiagIffDegree := by
    intro finsuppAntidiagIffDegree
    rw [MvPolynomial.coeff_sum]
    by_cases hmo : finsuppAntidiagIffDegree ∈ G.support
    · rw [Finset.sum_eq_single_of_mem finsuppAntidiagIffDegree hmo fun b _ hb ↦ by simp [MvPolynomial.coeff_monomial, hb]]
      simp [MvPolynomial.coeff_monomial, ha]
    · rw [Finset.sum_eq_zero fun b hb ↦ by
          simp [MvPolynomial.coeff_monomial, ne_of_mem_of_not_mem hb hmo],
        MvPolynomial.notMem_support_iff.mp hmo, mul_zero]
      rfl
  have hLogBound_54 : Real.log m ≤ finrank ℚ K * (δ + 1) ^ 2 * H :=
    calc Real.log m = ∑ finsuppAntidiagIffDegree ∈ G.support, Real.log (n (G.coeff finsuppAntidiagIffDegree)) := by
          rw [hm, Nat.cast_prod, Real.log_prod]
          exact fun finsuppAntidiagIffDegree _ ↦ Nat.cast_ne_zero.mpr (hn0Impl _)
      _ ≤ ∑ supportFinrank ∈ G.support, finrank ℚ K * H :=
          Finset.sum_le_sum fun finsuppAntidiagIffDegree _ ↦ (hLogLeAdd_2 _).trans (logInProof_157 finsuppAntidiagIffDegree)
      _ = G.support.card * (finrank ℚ K * H) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((δ + 1) ^ 2 : ℕ) * (finrank ℚ K * H) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (supportLeTotalDegree G hδ)) (mul_nonneg hd hH0)
      _ = finrank ℚ K * (δ + 1) ^ 2 * H := by push_cast; ring
  refine ⟨m, G₀, hm0, ?_, hLogBound_54, fun finsuppAntidiagIffDegree ↦ ?_⟩
  · ext finsuppAntidiagIffDegree
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_smul, smul_eq_mul]
    exact hG₀ finsuppAntidiagIffDegree
  · have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm0
    have hh := house_nonneg (G.coeff finsuppAntidiagIffDegree)
    have hmax : max 1 ((m : ℝ) * house (G.coeff finsuppAntidiagIffDegree)) ≤ m * max 1 (house (G.coeff finsuppAntidiagIffDegree)) :=
      max_le (by nlinarith [le_max_left 1 (house (G.coeff finsuppAntidiagIffDegree))])
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
    have differentiableOnEqExp : Real.log (max 1 ((m : ℝ) * house (G.coeff finsuppAntidiagIffDegree))) ≤
        Real.log m + Real.log (max 1 (house (G.coeff finsuppAntidiagIffDegree))) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      exact Real.log_le_log (by positivity) hmax
    have hc := (logLeHeight_3 (G.coeff finsuppAntidiagIffDegree)).trans (logInProof_157 finsuppAntidiagIffDegree)
    have hδ1 : (1 : ℝ) ≤ (δ + 1) ^ 2 := one_le_pow₀
        (by linarith [(Nat.cast_nonneg δ : (0 : ℝ) ≤ δ)])
    have isIntegralInProof_187 : finrank ℚ K * H ≤ finrank ℚ K * (δ + 1) ^ 2 * H := by
      nlinarith [mul_nonneg hd hH0]
    rw [hG₀, house_nat_mul]
    nlinarith [mul_nonneg (mul_nonneg hd (by positivity : (0 : ℝ) ≤ (δ + 1) ^ 2)) zero_le_one]

end ExplicitBounds.PlaneModelReduction

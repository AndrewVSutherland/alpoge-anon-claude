module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.ClsPadicValRat
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

@[expose] public section

namespace Arithmetic.WittVectorMethod.IntegerPointTransfer

open MvPolynomial

namespace MvPolynomialIsHomogeneousCondition_22

def ltSuccOfLeFinsupp {σ : Type} {κ : ℕ} (a : DegreeMvPolynomialCarrier σ κ) (s : σ) : Fin (κ + 1) :=
  ⟨a.1 s, Nat.lt_succ_of_le (by have h := Finsupp.le_degree s a.1; rw [a.2] at h; exact h)⟩

theorem injectiveInProof_206 (σ : Type) (κ : ℕ) :
    Function.Injective (ltSuccOfLeFinsupp : DegreeMvPolynomialCarrier σ κ → σ → Fin (κ + 1)) := by
  intro a b h
  apply Subtype.ext
  ext s
  exact congrArg Fin.val (congrFun h s)

theorem ofInjectiveInjective (σ : Type) [Fintype σ] (κ : ℕ) : Finite (DegreeMvPolynomialCarrier σ κ) :=
  Finite.of_injective _ (injectiveInProof_206 σ κ)

theorem cardBound_163 (σ : Type) [Fintype σ] (κ : ℕ) [Fintype (DegreeMvPolynomialCarrier σ κ)] :
    Fintype.card (DegreeMvPolynomialCarrier σ κ) ≤ (κ + 1) ^ Fintype.card σ := by
  classical
  have h := Fintype.card_le_of_injective _ (injectiveInProof_206 σ κ)
  simpa [Fintype.card_fun, Fintype.card_fin] using h

noncomputable def polynomialMvPolynomial_22 {σ : Type} {κ : ℕ} [Fintype (DegreeMvPolynomialCarrier σ κ)] (μ : DegreeMvPolynomialCarrier σ κ → ℤ) : MvPolynomial σ ℤ :=
  ∑ i, monomial i.1 (μ i)

theorem coeffIdentity_194 {σ : Type} {κ : ℕ} [Fintype (DegreeMvPolynomialCarrier σ κ)] (μ : DegreeMvPolynomialCarrier σ κ → ℤ)
    (i : DegreeMvPolynomialCarrier σ κ) : (polynomialMvPolynomial_22 μ).coeff i.1 = μ i := by
  classical
  unfold polynomialMvPolynomial_22
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [ite_eq_right_iff]
    intro e
    exact absurd (Subtype.ext e) hj
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem coeffEqRange_3 {σ : Type} {κ : ℕ} [Fintype (DegreeMvPolynomialCarrier σ κ)] (μ : DegreeMvPolynomialCarrier σ κ → ℤ)
    (a : σ →₀ ℕ) : (polynomialMvPolynomial_22 μ).coeff a = 0 ∨ ∃ i, (polynomialMvPolynomial_22 μ).coeff a = μ i := by
  classical
  by_cases h : ∃ i : DegreeMvPolynomialCarrier σ κ, i.1 = a
  · obtain ⟨i, rfl⟩ := h
    exact Or.inr ⟨i, coeffIdentity_194 μ i⟩
  · left
    unfold polynomialMvPolynomial_22
    rw [coeff_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [coeff_monomial, ite_eq_right_iff]
    intro e
    exact absurd ⟨j, e⟩ h

theorem isHomogeneousInProof_34 {σ : Type} {κ : ℕ} [Fintype (DegreeMvPolynomialCarrier σ κ)] (μ : DegreeMvPolynomialCarrier σ κ → ℤ) :
    (polynomialMvPolynomial_22 μ).IsHomogeneous κ :=
  IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_monomial _ i.2)

theorem evalIdentity_178 {σ : Type} {κ : ℕ} [Fintype (DegreeMvPolynomialCarrier σ κ)] (μ : DegreeMvPolynomialCarrier σ κ → ℤ) (x : σ → ℤ) :
    eval x (polynomialMvPolynomial_22 μ) = ∑ i, μ i * eval x (monomial i.1 1) := by
  unfold polynomialMvPolynomial_22
  rw [map_sum]
  simp [eval_monomial]

theorem logIdentity_20 {v : ℤ} (hvImpl : 1 ≤ v) : intLogHeight v = Real.log v := by
  have h : (1 : ℝ) ≤ v := by exact_mod_cast hvImpl
  show Real.log (max 1 |(v : ℝ)|) = _
  rw [abs_of_nonneg (by linarith), max_eq_right h]

theorem arithmeticLeLog {x : ℤ} {A : ℝ} (hA : 0 ≤ A) (h : |(x : ℝ)| ≤ Real.exp A) : intLogHeight x ≤ A := by
  show Real.log (max 1 |(x : ℝ)|) ≤ A
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact max_le (Real.one_le_exp hA) h

theorem evalLeExp {σ : Type} (x : σ → ℤ) (a : σ →₀ ℕ) (T : ℝ)
    (hx : ∀ s, intLogHeight (x s) ≤ T) : |((eval x (monomial a 1) : ℤ) : ℝ)| ≤ Real.exp (a.degree * T) := by
  rw [eval_monomial, one_mul, Finsupp.prod, Int.cast_prod, Finset.abs_prod]
  have hs : ∀ s, |(x s : ℝ)| ≤ Real.exp T := fun s =>
    (le_max_right _ _).trans
      ((Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left 1 |(x s : ℝ)|))).1 (hx s))
  calc ∏ s ∈ a.support, |((x s ^ a s : ℤ) : ℝ)| ≤ ∏ s ∈ a.support, Real.exp T ^ a s := by
        apply Finset.prod_le_prod₀ (fun s _ => abs_nonneg _)
        intro s _
        rw [Int.cast_pow, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hs s) _
    _ = Real.exp (a.degree * T) := by
        rw [Finset.prod_pow_eq_pow_sum, ← Real.exp_nat_mul]
        rfl

def sizeMvPolynomial (M m : ℕ) : ℕ := (2 * m * M + 1) * (M + 1) ^ 2 + 1

def factorialInProof_79 (M : ℕ) : ℕ := M.factorial + M

end MvPolynomialIsHomogeneousCondition_22

open MvPolynomialIsHomogeneousCondition_22 in
theorem ofFiniteDecEq : MvPolynomialIsHomogeneousCondition_22 := by
  intro hSM σ _ κ m k hm
  have : Finite (DegreeMvPolynomialCarrier σ κ) := ofInjectiveInjective σ κ
  let : Fintype (DegreeMvPolynomialCarrier σ κ) := Fintype.ofFinite _
  let : DecidableEq (DegreeMvPolynomialCarrier σ κ) := Classical.decEq _
  have cardInProof_143 : Fintype.card (DegreeMvPolynomialCarrier σ κ) ≤ (κ + 1) ^ Fintype.card σ := cardBound_163 σ κ
  generalize (κ + 1) ^ Fintype.card σ = M at cardInProof_143
  refine ⟨sizeMvPolynomial M m, factorialInProof_79 M, ‹_›, ‹_›, ?_⟩
  intro J x v hJImpl hx hvImpl hSubmoduleIdentity_5 hH
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card (DegreeMvPolynomialCarrier σ κ) = N := ⟨_, rfl⟩
  rw [hN] at cardInProof_143
  have hNM : (N : ℝ) ≤ M := by exact_mod_cast cardInProof_143
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hFieldTermLeMul : ((sizeMvPolynomial M m : ℕ) : ℝ) = 2 * m * M * (M + 1) ^ 2 + (M + 1) ^ 2 + 1 := by
    unfold sizeMvPolynomial; push_cast; ring
  rw [hFieldTermLeMul] at hJImpl
  have hP0 : (0 : ℝ) ≤ 2 * m * M * (M + 1) ^ 2 := by positivity
  have hM0Impl : (0 : ℝ) ≤ M := by positivity
  have hQ : (M : ℝ) + 1 ≤ (M + 1) ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
  have hJ1 : 1 ≤ J := by linarith
  have hJ0Impl : 0 ≤ J := by linarith
  have hJEqVolume : (N : ℝ) < J := by linarith
  have hJcImpl : (N : ℝ) * (N + 1) ^ 2 * (2 * m) ≤ J := by
    have h1 : (N : ℝ) * (N + 1) ^ 2 ≤ M * (M + 1) ^ 2 := by gcongr
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * m)
    linarith [show (M : ℝ) * (M + 1) ^ 2 * (2 * m) = 2 * m * M * (M + 1) ^ 2 by ring]
  have hPowEqBy_214 : ((N : ℝ) + 1) ^ 2 ≤ 2 * J := by
    have : ((N : ℝ) + 1) ^ 2 ≤ (M + 1) ^ 2 := by gcongr
    linarith
  obtain ⟨X, hX⟩ : ∃ X, Real.exp (J / (2 * m)) = X := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, Real.exp (J / (4 * m)) = E := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ⌊Real.exp (J / m)⌋₊ = B := ⟨_, rfl⟩
  have hX2 : X ^ 2 = Real.exp (J / m) := by
    rw [← hX, sq, ← Real.exp_add]; congr 1; field_simp; ring
  have hE2Impl : E ^ 2 = X := by
    rw [← hE, ← hX, sq, ← Real.exp_add]; congr 1; field_simp; ring
  have hE1 : 1 ≤ E := by rw [← hE]; exact Real.one_le_exp (by positivity)
  have hc0 : (0 : ℝ) ≤ N * (N + 1) ^ 2 := by positivity
  have hXc : (N : ℝ) * (N + 1) ^ 2 + 1 ≤ X := by
    have h1 : (N : ℝ) * (N + 1) ^ 2 ≤ J / (2 * m) := by
      rw [le_div_iff₀ (by positivity)]; exact hJcImpl
    have h2 := Real.add_one_le_exp (J / (2 * m))
    rw [hX] at h2
    linarith
  have hBle : (B : ℝ) ≤ Real.exp (J / m) := by rw [← hB]; exact Nat.floor_le (Real.exp_pos _).le
  have hExpEqLtFloorAddOne : Real.exp (J / m) < B + 1 := by rw [← hB]; exact Nat.lt_floor_add_one _
  have hX1 : 1 ≤ X := by linarith
  have hcXImpl : (N : ℝ) * (N + 1) ^ 2 * X ≤ B := by
    have h1 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ X - N * (N + 1) ^ 2 by linarith)
      (by linarith : (0 : ℝ) ≤ X)
    have h3 : X * (X - N * (N + 1) ^ 2) = X ^ 2 - N * (N + 1) ^ 2 * X := by ring
    have h4 : X ^ 2 < B + 1 := by rw [hX2]; exact hExpEqLtFloorAddOne
    linarith
  have hByIdentity_259 : (0 : ℝ) < B := by
    have h1 : 1 ≤ X ^ 2 := one_le_pow₀ hX1
    have h4 : X ^ 2 < B + 1 := by rw [hX2]; exact hExpEqLtFloorAddOne
    linarith
  have hToRealEqENNReal_2 : 0 < B := by exact_mod_cast hByIdentity_259
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast (show (1 : ℤ) ≤ v from hvImpl)
  rw [logIdentity_20 (show (1 : ℤ) ≤ v from hvImpl)] at hSubmoduleIdentity_5 ⊢
  have hExpEqLeLogIffExpLe : Real.exp ((κ * k + 2) * J) ≤ v := (Real.le_log_iff_exp_le (by linarith)).1 hSubmoduleIdentity_5
  have hk0Impl : (0 : ℝ) ≤ κ * k := by positivity
  have hLogEqBy_71 : 2 * J ≤ Real.log v := by
    have h1 : ((κ : ℝ) * k + 2) * J = κ * k * J + 2 * J := by ring
    have h2 : (0 : ℝ) ≤ κ * k * J := mul_nonneg hk0Impl hJ0Impl
    linarith
  have hJvImpl : J ≤ Real.log v := by linarith
  have hLogNonneg : 0 ≤ Real.log v := by linarith
  have hU' : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg hvImpl.le
  have unitInProof_4 : ((v.toNat : ℕ) : ℝ) = v := by rw [← Int.cast_natCast, hU']
  obtain ⟨ξ, intermediateFieldMemAdjoinSimple_2⟩ : ∃ ξ : DegreeMvPolynomialCarrier σ κ → ℤ, ξ = fun i => eval x (monomial i.1 1) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, Real.exp (κ * (k * J)) = P := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by rw [← hP]; exact Real.one_le_exp (by positivity)
  have hξ : ∀ i, |(ξ i : ℝ)| ≤ P := by
    intro i
    have h := evalLeExp x i.1 (k * J) hx
    rw [i.2, hP] at h
    rw [intermediateFieldMemAdjoinSimple_2]
    exact h
  have hind : ∀ μ : DegreeMvPolynomialCarrier σ κ → ℤ, (∀ i, |μ i| ≤ (B : ℤ)) → ∑ i, μ i * ξ i = 0 → μ = 0 := by
    intro μ hμ hsum
    by_contra hNeInProof
    apply hH
    refine ⟨polynomialMvPolynomial_22 μ, ?_, isHomogeneousInProof_34 μ,
      ⟨(isHomogeneousInProof_34 μ).totalDegree_le, ?_⟩, ?_⟩
    · obtain ⟨i, hi⟩ : ∃ i, μ i ≠ 0 := by
        by_contra h
        exact hNeInProof (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
      intro h0
      apply hi
      rw [← coeffIdentity_194 μ i, h0]
      simp
    · intro a
      have hcoefImpl : |((polynomialMvPolynomial_22 μ).coeff a : ℝ)| ≤ Real.exp (J / m) := by
        rcases coeffEqRange_3 μ a with h | ⟨i, h⟩
        · rw [h]; simp only [Int.cast_zero, abs_zero]; exact (Real.exp_pos _).le
        · rw [h]
          have : |(μ i : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hμ i
          linarith
      have h := arithmeticLeLog (by positivity) hcoefImpl
      rw [le_div_iff₀ hm0] at h
      linarith
    · rw [evalIdentity_178]
      simpa [intermediateFieldMemAdjoinSimple_2] using hsum
  have hMinEqCard : (B : ℝ) * ∑ i, |(ξ i : ℝ)| < v := by
    have hs : ∑ i, |(ξ i : ℝ)| ≤ N * P := by
      calc ∑ i, |(ξ i : ℝ)| ≤ ∑ _i : DegreeMvPolynomialCarrier σ κ, P := Finset.sum_le_sum (fun i _ => hξ i)
        _ = N * P := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
    have hexpImpl : Real.exp (J / m) ≤ Real.exp J := Real.exp_le_exp.2 (div_le_self hJ0Impl hm1)
    have hExpEqLtOfLtOfLe : (N : ℝ) < Real.exp J := lt_of_lt_of_le hJEqVolume (by linarith [Real.add_one_le_exp J])
    calc (B : ℝ) * ∑ i, |(ξ i : ℝ)| ≤ Real.exp (J / m) * (N * P) :=
          mul_le_mul hBle hs (Finset.sum_nonneg (fun i _ => abs_nonneg _)) (Real.exp_pos _).le
      _ ≤ Real.exp J * (N * P) := mul_le_mul_of_nonneg_right hexpImpl (by positivity)
      _ < Real.exp J * (Real.exp J * P) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hExpEqLtOfLtOfLe (by linarith)) (Real.exp_pos _)
      _ = Real.exp ((κ * k + 2) * J) := by rw [← hP, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ v := hExpEqLeLogIffExpLe
  have hPrimrecSuccEqTotalDegree_2 : (B : ℤ) * ∑ i, |ξ i| < ((v.toNat : ℕ) : ℤ) := by
    rw [hU']
    exact_mod_cast hMinEqCard
  obtain ⟨t, w, ht, hdetImpl, hy, hw⟩ := hSM (DegreeMvPolynomialCarrier σ κ) ξ v.toNat B hToRealEqENNReal_2 hPrimrecSuccEqTotalDegree_2 hind
  rw [hN] at hy hw
  have hkeyImpl : ((N : ℝ) + 1) * √((N : ℝ) / B) * E ≤ 1 := by
    have hs : √((N : ℝ) / B) ≤ 1 / ((N + 1) * E) := by
      rw [show (1 : ℝ) / ((N + 1) * E) = √((1 / ((N + 1) * E)) ^ 2) from
        (Real.sqrt_sq (by positivity)).symm]
      apply Real.sqrt_le_sqrt
      rw [div_pow, one_pow, mul_pow, hE2Impl, div_le_div_iff₀ hByIdentity_259 (by positivity)]
      calc (N : ℝ) * (((N : ℝ) + 1) ^ 2 * X) = (N : ℝ) * ((N : ℝ) + 1) ^ 2 * X := by ring
        _ ≤ (B : ℝ) := hcXImpl
        _ = 1 * (B : ℝ) := by ring
    calc ((N : ℝ) + 1) * √((N : ℝ) / B) * E ≤ (N + 1) * (1 / ((N + 1) * E)) * E := by gcongr
      _ = 1 := by field_simp
  have isAlgebraicInProof_148 : ∀ b i, |((((t b : ℤ) * ξ i + v * w b i : ℤ)) : ℝ)| * E ≤ v := by
    intro b i
    have h := hy b i
    rw [hU', unitInProof_4] at h
    calc |((((t b : ℤ) * ξ i + v * w b i : ℤ)) : ℝ)| * E ≤ (v * ((N + 1) * √((N : ℝ) / B))) * E :=
          mul_le_mul_of_nonneg_right h (by linarith)
      _ = v * ((N + 1) * √((N : ℝ) / B) * E) := by ring
      _ ≤ v * 1 := mul_le_mul_of_nonneg_left hkeyImpl (by linarith)
      _ = v := mul_one _
  have hyv : ∀ b i, |((t b : ℤ) * ξ i + v * w b i)| ≤ v := by
    intro b i
    have h := isAlgebraicInProof_148 b i
    have h0 := abs_nonneg ((((t b : ℤ) * ξ i + v * w b i : ℤ)) : ℝ)
    have : |((((t b : ℤ) * ξ i + v * w b i : ℤ)) : ℝ)| ≤ v := (le_mul_of_one_le_right h0 hE1).trans h
    exact_mod_cast this
  refine ⟨fun b => (t b : ℤ), w, fun b i => (t b : ℤ) * ξ i + v * w b i, ?_, ?_, ?_, ?_⟩
  · intro b i
    simp only [intermediateFieldMemAdjoinSimple_2]
  · rw [hU'] at hdetImpl
    exact hdetImpl
  ·
    have hMatrixIdentity_21 := Matrix.det_le (abv := AbsoluteValue.abs)
      (A := Matrix.of fun b i => (t b : ℤ) * ξ i + v * w b i) (x := v)
      (fun b i => by rw [AbsoluteValue.abs_apply, Matrix.of_apply]; exact hyv b i)
    rw [AbsoluteValue.abs_apply, hN, nsmul_eq_mul] at hMatrixIdentity_21
    have hDetIdentity_5 : |(((Matrix.of fun b i => (t b : ℤ) * ξ i + v * w b i).det : ℤ) : ℝ)| ≤
        (N.factorial : ℝ) * (v : ℝ) ^ N := by exact_mod_cast hMatrixIdentity_21
    apply arithmeticLeLog (mul_nonneg (Nat.cast_nonneg _) hLogNonneg)
    rw [show ((factorialInProof_79 M : ℕ) : ℝ) = (M.factorial : ℝ) + M by unfold factorialInProof_79; push_cast; ring]
    rw [add_mul, Real.exp_add, Real.exp_nat_mul (Real.log v) M, Real.exp_log (by linarith)]
    have logInProof_152 : 1 ≤ Real.log v := by linarith
    have hf1 : (N.factorial : ℝ) ≤ M.factorial := by exact_mod_cast Nat.factorial_le cardInProof_143
    have hf2 : (M.factorial : ℝ) + 1 ≤ Real.exp (M.factorial * Real.log v) := by
      have h1 := Real.add_one_le_exp (M.factorial : ℝ)
      have h2 : Real.exp (M.factorial : ℝ) ≤ Real.exp (M.factorial * Real.log v) := by
        apply Real.exp_le_exp.2
        have : (0 : ℝ) ≤ M.factorial := by positivity
        exact le_mul_of_one_le_right this logInProof_152
      linarith
    have hpowImpl : (v : ℝ) ^ N ≤ (v : ℝ) ^ M := pow_le_pow_right₀ hv1 cardInProof_143
    calc |(((Matrix.of fun b i => (t b : ℤ) * ξ i + v * w b i).det : ℤ) : ℝ)|
        ≤ (N.factorial : ℝ) * (v : ℝ) ^ N := hDetIdentity_5
      _ ≤ Real.exp (M.factorial * Real.log v) * (v : ℝ) ^ M :=
          mul_le_mul (by linarith) hpowImpl (by positivity) (Real.exp_pos _).le
  · intro b i
    refine ⟨?_, ?_, ?_⟩
    ·
      have hA : 0 ≤ Real.log v - J / (4 * m) := by
        have : J / (4 * m) ≤ J := div_le_self hJ0Impl (by linarith)
        linarith
      apply arithmeticLeLog hA
      rw [Real.exp_sub, Real.exp_log (by linarith), hE, le_div_iff₀ (by linarith)]
      exact isAlgebraicInProof_148 b i
    ·
      apply arithmeticLeLog hLogNonneg
      rw [Real.exp_log (by linarith), Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), ← unitInProof_4]
      exact_mod_cast (ht b).le
    ·
      apply arithmeticLeLog hLogNonneg
      rw [Real.exp_log (by linarith)]
      have hw' : |(w b i : ℝ)| ≤ |(ξ i : ℝ)| + ((N : ℝ) + 1) ^ 2 := by exact_mod_cast hw b i
      have hWithZeroIdentity_2 : P * Real.exp (2 * J) ≤ v := by
        calc P * Real.exp (2 * J) = Real.exp ((κ * k + 2) * J) := by
              rw [← hP, ← Real.exp_add]; congr 1; ring
          _ ≤ v := hExpEqLeLogIffExpLe
      have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * J)) (by linarith : (0 : ℝ) ≤ P)
      have h2 := mul_nonneg (sub_nonneg.2 hP1) hJ0Impl
      have h3 : P * (2 * J + 1) = 2 * (P * J) + P := by ring
      have h4 : (P - 1) * J = P * J - J := by ring
      linarith [hξ i]

end Arithmetic.WittVectorMethod.IntegerPointTransfer

import P.AbcPolynomialMethod.AuxiliaryPolynomialHouses.Kappa
import P.AbcPolynomialMethod.AuxiliaryPolynomialHouses.SupportHouse

noncomputable section
namespace ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open _root_.NumberField Arithmetic MvPolynomial OneLeExpHouseTheory

section Field
variable {F : Type} [Field F] [NumberField F]

namespace OneLeExpHouseTheory
variable {σ : Type}

theorem supportHouseLeMul_2 {p q : MvPolynomial σ (𝓞 F)} {a b : ℝ} (hp : supportHouse_4 p ≤ a)
    (hq : supportHouse_4 q ≤ b) : supportHouse_4 (p * q) ≤ a * b :=
  (supportHouseBound_6 p q).trans (mul_le_mul hp hq (supportHouseNonneg_2 q)
      ((supportHouseNonneg_2 p).trans hp))

theorem supportHouseLeAdd {p q : MvPolynomial σ (𝓞 F)} {a b : ℝ} (hp : supportHouse_4 p ≤ a)
    (hq : supportHouse_4 q ≤ b) : supportHouse_4 (p + q) ≤ a + b :=
  (supportHouseBound_4 p q).trans (add_le_add hp hq)

theorem supportHouseLeAdd_2 {p q : MvPolynomial σ (𝓞 F)} {a b : ℝ} (hp : supportHouse_4 p ≤ a)
    (hq : supportHouse_4 q ≤ b) : supportHouse_4 (p - q) ≤ a + b :=
  (supportHouseBound_10 p q).trans (add_le_add hp hq)

theorem supportHouseLePow_4 {p : MvPolynomial σ (𝓞 F)} {a : ℝ} (hp : supportHouse_4 p ≤ a) (n : ℕ) :
    supportHouse_4 (p ^ n) ≤ a ^ n :=
  (supportHouseBound_7 p n).trans (pow_le_pow_left₀ (supportHouseNonneg_2 p) hp n)

theorem supportHouseLeOne_4 (v : σ) (n : ℕ) : supportHouse_4 ((X v : MvPolynomial σ (𝓞 F)) ^ n) ≤ 1 :=
  (supportHouseLePow_4 (supportHouseLeOne_3 v) n).trans (by rw [one_pow])

theorem supportHouseLeExp_6 (M : ℤ) : supportHouse_4 (C (M : 𝓞 F) : MvPolynomial σ (𝓞 F)) ≤
    Real.exp (Arithmetic.intLogHeight M) := by
  rw [supportHouseEqHouse_2]
  exact houseLeExp_4 M

end OneLeExpHouseTheory

theorem houseLeMaxHouse_2 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q)
    (i j : Fin N) :
    house ((B f i j : 𝓞 F) : F) ≤ maxHouse B := by
  unfold maxHouse
  refine le_max_of_le_right ?_
  exact le_ciSup_of_le (Set.finite_range _).bddAbove f
    (le_ciSup_of_le (Set.finite_range _).bddAbove i
      (le_ciSup (f := fun j => house ((B f i j : 𝓞 F) : F)) (Set.finite_range _).bddAbove j))

theorem oneLeMaxHouse {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) : 1 ≤ maxHouse B :=
  le_max_left _ _

variable {N q d : ℕ}

private theorem supportHouseLeMaxHouse_2 (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q)
    (i : Fin N) (b : Fin (N - 1)) :
    supportHouse_4 (mvPolynomialInProof_107 (𝓞 F) B f i b : MvPolynomial (InrCarrier N q d) (𝓞 F)) ≤ N * maxHouse B := by
  unfold mvPolynomialInProof_107
  refine (supportHouseBound_8 _ _).trans ?_
  calc ∑ j : Fin N, supportHouse_4 (C (B f i j) * X (InrCarrier.y b j) : MvPolynomial (InrCarrier N q d) (𝓞 F))
      ≤ ∑ _j : Fin N, maxHouse B * 1 := Finset.sum_le_sum fun j _ =>
        OneLeExpHouseTheory.supportHouseLeMul_2
            (by rw [supportHouseEqHouse_2]; exact houseLeMaxHouse_2 B f i j)
          (supportHouseLeOne_3 _)
    _ = N * maxHouse B := by simp

private theorem supportHouseLeFactorial_2 (j : Fin N) :
    supportHouse_4 (mvPolynomialInProof_141 (𝓞 F) j : MvPolynomial (InrCarrier N q d) (𝓞 F)) ≤ (N - 1).factorial := by
  unfold mvPolynomialInProof_141
  have h1 : supportHouse_4 ((-1 : MvPolynomial (InrCarrier N q d) (𝓞 F)) ^ (j : ℕ)) ≤ 1 :=
    (OneLeExpHouseTheory.supportHouseLePow_4 (a := 1)
        (by rw [supportHouseIdentity_2]; exact supportHouseLeOne_2) _).trans
      (by rw [one_pow])
  have h2 := supportHouseLeCard (Matrix.of fun b i : Fin (N - 1) =>
    (X (InrCarrier.y b (inrCarrier j i)) : MvPolynomial (InrCarrier N q d) (𝓞 F))) (B := 1)
    (fun b i => by rw [Matrix.of_apply]; exact supportHouseLeOne_3 _)
  rw [one_pow, mul_one, Fintype.card_fin] at h2
  calc _ ≤ 1 * ((N - 1).factorial : ℝ) := OneLeExpHouseTheory.supportHouseLeMul_2 h1 h2
    _ = _ := one_mul _

private theorem supportHouseLeOne_12 (G : ℕ) (s : Finset (Fin q)) :
    supportHouse_4 (∏ f ∈ s, mvPolynomialInProof_257 (𝓞 F) G f : MvPolynomial (InrCarrier N q d) (𝓞 F)) ≤ 1 :=
  (supportHouseBound_9 _ _).trans <| Finset.prod_le_one₀ (fun _ _ => supportHouseNonneg_2 _) fun _ _ =>
    (supportHouseBound_9 _ _).trans <| Finset.prod_le_one₀ (fun _ _ => supportHouseNonneg_2 _) fun _ _ =>
      OneLeExpHouseTheory.supportHouseLeOne_4 _ _

private theorem supportHouseLeOne_9 (G : ℕ) (g : Fin q) :
    supportHouse_4 (X (InrCarrier.A g) * mvPolynomialInProof_254 (𝓞 F) G g : MvPolynomial (InrCarrier N q d) (𝓞 F)) ≤ 1 :=
  (OneLeExpHouseTheory.supportHouseLeMul_2 (supportHouseLeOne_3 _) (supportHouseLeOne_12 G _)).trans_eq
      (one_mul 1)

def factorialMaxHouse_2 (N q d t : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (M M₀ : ℤ) : ℝ :=
  (N.factorial : ℝ) * ((d : ℝ) + 1) ^ (eD N q d t + 1) * ((explicitBounds_22 N q t : ℝ) + 1) * maxHouse B *
    Real.exp (Arithmetic.intLogHeight M) ^ (matrixZModEqProd N q t + explicitBounds_21 N q t) * Real.exp (Arithmetic.intLogHeight M₀)

theorem supportHouseLeMul_3 {t : ℕ} (hN : 2 ≤ N) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (finiteIndexInProof_15 : Fin d → Fin q)
    (M M₀ : ℤ) (jjImpl : ℕ) (hjj : jjImpl ≤ d) (j₁ j₂ : Fin N) (x : InrCarrierCarrier_3 N q d) :
    supportHouse_4 (mvPolynomialInProof_102 N q d t (𝓞 F) B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ x) ≤ 2 * factorialMaxHouse_2 N q d t B M M₀ := by
  have hH : 1 ≤ maxHouse B := oneLeMaxHouse B
  have hAevalEqZero : 1 ≤ Real.exp (Arithmetic.intLogHeight M) := Real.one_le_exp (SubspaceTheorem.OneLeExpHouseTheory.valueNonneg_15 M)
  have hExpEqOneLeExp_2 : 1 ≤ Real.exp (Arithmetic.intLogHeight M₀) := Real.one_le_exp (SubspaceTheorem.OneLeExpHouseTheory.valueNonneg_15 M₀)
  have hF1Impl : (1 : ℝ) ≤ N.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero N)
  have linkInProof_3 : (N : ℝ) ≤ N.factorial := by exact_mod_cast Nat.self_le_factorial N
  have hMap_2 : (2 : ℝ) ≤ N.factorial := le_trans (by exact_mod_cast hN) linkInProof_3
  have hFactorialEqFactorialLe : ((N - 1).factorial : ℝ) ≤ N.factorial := by
    exact_mod_cast Nat.factorial_le (Nat.sub_le N 1)
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hD1 : (1 : ℝ) ≤ ((d : ℝ) + 1) ^ (eD N q d t + 1) := one_le_pow₀ (by linarith)
  have hDe : (d : ℝ) ^ (eD N q d t) ≤ ((d : ℝ) + 1) ^ (eD N q d t + 1) :=
    (pow_le_pow_left₀ hd0Impl (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))
  have hDj : (jjImpl : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ (eD N q d t + 1) :=
    (by have : (jjImpl : ℝ) ≤ d := by exact_mod_cast hjj
        linarith : (jjImpl : ℝ) + 1 ≤ d + 1).trans (le_self_pow₀ (by linarith) (by omega))
  have hLogLePow_13 : q ≤ explicitBounds_22 N q t := Nat.le_mul_of_pos_right q (by omega)
  have hT0Impl : (0 : ℝ) ≤ explicitBounds_22 N q t := Nat.cast_nonneg _
  have coefficientNormInProof : (1 : ℝ) ≤ (explicitBounds_22 N q t : ℝ) + 1 := by linarith
  have hMr : Real.exp (Arithmetic.intLogHeight M) ^ (matrixZModEqProd N q t) ≤ Real.exp (Arithmetic.intLogHeight M) ^ (matrixZModEqProd N q t + explicitBounds_21 N q t) :=
    pow_le_pow_right₀ hAevalEqZero (Nat.le_add_right _ _)
  have hMg : Real.exp (Arithmetic.intLogHeight M) ^ (explicitBounds_21 N q t) ≤ Real.exp (Arithmetic.intLogHeight M) ^ (matrixZModEqProd N q t + explicitBounds_21 N q t) :=
    pow_le_pow_right₀ hAevalEqZero (Nat.le_add_left _ _)
  have hM1 : 1 ≤ Real.exp (Arithmetic.intLogHeight M) ^ (matrixZModEqProd N q t + explicitBounds_21 N q t) := one_le_pow₀ hAevalEqZero
  have hP : ∀ a₁ a₂ a₃ a₄ a₅ a₆ : ℝ, 0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ a₃ → 0 ≤ a₄ → 0 ≤ a₅ → 0 ≤ a₆ →
      a₁ ≤ N.factorial → a₂ ≤ ((d : ℝ) + 1) ^ (eD N q d t + 1) → a₃ ≤ (explicitBounds_22 N q t : ℝ) + 1 →
      a₄ ≤ maxHouse B → a₅ ≤ Real.exp (Arithmetic.intLogHeight M) ^ (matrixZModEqProd N q t + explicitBounds_21 N q t) → a₆ ≤
          Real.exp (Arithmetic.intLogHeight M₀) →
      a₁ * a₂ * a₃ * a₄ * a₅ * a₆ ≤ factorialMaxHouse_2 N q d t B M M₀ := by
    intro a₁ a₂ a₃ a₄ a₅ a₆ h₁ h₂ h₃ h₄ h₅ h₆ k₁ k₂ k₃ k₄ hCBound_3 hJumpEqJumpLift
    unfold factorialMaxHouse_2
    gcongr
  have hP1 : 1 ≤ factorialMaxHouse_2 N q d t B M M₀ := by
    simpa using hP 1 1 1 1 1 1 zero_le_one zero_le_one zero_le_one zero_le_one zero_le_one
        zero_le_one
      hF1Impl hD1 coefficientNormInProof hH hM1 hExpEqOneLeExp_2
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · show supportHouse_4 (X (InrCarrier.n ρ i b) - X (InrCarrier.epImpl ρ) * mvPolynomialInProof_107 (𝓞 F) B (finiteIndexInProof_15 ρ) i b :
        MvPolynomial (InrCarrier N q d) (𝓞 F)) ≤ _
    have hb := OneLeExpHouseTheory.supportHouseLeAdd_2 (supportHouseLeOne_3 (F := F) (InrCarrier.n ρ i b : InrCarrier N q d))
      (OneLeExpHouseTheory.supportHouseLeMul_2 (supportHouseLeOne_3 (F := F) (InrCarrier.epImpl ρ : InrCarrier N q d))
        (supportHouseLeMaxHouse_2 (d := d) B (finiteIndexInProof_15 ρ) i b))
    have := hP N 1 1 (maxHouse B) 1 1 (Nat.cast_nonneg _) zero_le_one zero_le_one
        (by linarith) zero_le_one
      zero_le_one linkInProof_3 hD1 coefficientNormInProof le_rfl hM1 hExpEqOneLeExp_2
    exact hb.trans (by nlinarith)
  · show supportHouse_4 (X (InrCarrier.n' ρ) - X (InrCarrier.epImpl ρ) * X InrCarrier.polynomialMvPolynomial : MvPolynomial (InrCarrier N q d) (𝓞 F)) ≤ _
    have hb := OneLeExpHouseTheory.supportHouseLeAdd_2 (supportHouseLeOne_3 (F := F) (InrCarrier.n' ρ : InrCarrier N q d))
      (OneLeExpHouseTheory.supportHouseLeMul_2 (supportHouseLeOne_3 (F := F) (InrCarrier.epImpl ρ : InrCarrier N q d))
        (supportHouseLeOne_3 (F := F) (InrCarrier.polynomialMvPolynomial : InrCarrier N q d)))
    exact hb.trans (by nlinarith)
  · fin_cases k
    · show supportHouse_4 (X InrCarrier.maxLeRange - (∑ ρ : Fin d, X (InrCarrier.epImpl ρ)) ^ eD N q d t * X InrCarrier.polynomialMvPolynomial :
          MvPolynomial (InrCarrier N q d) (𝓞 F)) ≤ _
      have hs : supportHouse_4 (∑ ρ : Fin d, X (InrCarrier.epImpl ρ) : MvPolynomial (InrCarrier N q d) (𝓞 F)) ≤ d :=
        (supportHouseBound_8 _ _).trans ((Finset.sum_le_sum fun ρ _ => supportHouseLeOne_3 _).trans
            (by simp))
      have hb := OneLeExpHouseTheory.supportHouseLeAdd_2 (supportHouseLeOne_3 (F := F) (InrCarrier.maxLeRange : InrCarrier N q d))
        (OneLeExpHouseTheory.supportHouseLeMul_2 (OneLeExpHouseTheory.supportHouseLePow_4 hs (eD N q d t))
          (supportHouseLeOne_3 (F := F) (InrCarrier.polynomialMvPolynomial : InrCarrier N q d)))
      have := hP 1 ((d : ℝ) ^ eD N q d t) 1 1 1 1 zero_le_one
          (pow_nonneg hd0Impl _) zero_le_one zero_le_one
        zero_le_one zero_le_one hF1Impl hDe coefficientNormInProof hH hM1 hExpEqOneLeExp_2
      exact hb.trans (by nlinarith)
    · show supportHouse_4 (X InrCarrier.existsMatrixTrace - X InrCarrier.maxLeRange * ∏ f : Fin q, mvPolynomialInProof_257 (𝓞 F) (explicitBounds_11 N q t) f :
        MvPolynomial (InrCarrier N q d) (𝓞 F)) ≤ _
      have hp := supportHouseLeOne_12 (F := F) (N := N) (q := q) (d := d) (explicitBounds_11 N q t) Finset.univ
      have hb := OneLeExpHouseTheory.supportHouseLeAdd_2 (supportHouseLeOne_3 (F := F) (InrCarrier.existsMatrixTrace : InrCarrier N q d))
        (OneLeExpHouseTheory.supportHouseLeMul_2 (supportHouseLeOne_3 (F := F) (InrCarrier.maxLeRange : InrCarrier N q d)) hp)
      exact hb.trans (by nlinarith)
  · show supportHouse_4 (C (M : 𝓞 F) ^ matrixZModEqProd N q t * mvPolynomialInProof_107 (𝓞 F) B g i b -
      X (InrCarrier.u g i) ^ matrixZModEqProd N q t * X (InrCarrier.y' g i b) : MvPolynomial (InrCarrier N q d) (𝓞 F)) ≤ _
    have hb := OneLeExpHouseTheory.supportHouseLeAdd_2
      (OneLeExpHouseTheory.supportHouseLeMul_2 (OneLeExpHouseTheory.supportHouseLePow_4
        (OneLeExpHouseTheory.supportHouseLeExp_6 (σ := InrCarrier N q d) M) (matrixZModEqProd N q t))
        (supportHouseLeMaxHouse_2 (d := d) B g i b))
      (OneLeExpHouseTheory.supportHouseLeMul_2
        (OneLeExpHouseTheory.supportHouseLeOne_4 (F := F) (InrCarrier.u g i : InrCarrier N q d) (matrixZModEqProd N q t))
        (supportHouseLeOne_3 (F := F) (InrCarrier.y' g i b : InrCarrier N q d)))
    have := hP N 1 1 (maxHouse B) (Real.exp (Arithmetic.intLogHeight M) ^ matrixZModEqProd N q t) 1
        (Nat.cast_nonneg _) zero_le_one zero_le_one
      (by linarith) (pow_nonneg (Real.exp_pos _).le _) zero_le_one linkInProof_3 hD1 coefficientNormInProof le_rfl hMr hExpEqOneLeExp_2
    have e : Real.exp (Arithmetic.intLogHeight M) ^ matrixZModEqProd N q t * (N * maxHouse B) =
        (N : ℝ) * 1 * 1 * maxHouse B * Real.exp (Arithmetic.intLogHeight M) ^ matrixZModEqProd N q t * 1 := by ring
    exact hb.trans (by rw [e]; nlinarith)
  · fin_cases k
    · show supportHouse_4 ((∑ g : Fin q, X (InrCarrier.A g) * mvPolynomialInProof_254 (𝓞 F) (explicitBounds_11 N q t) g) -
        C (M : 𝓞 F) ^ explicitBounds_21 N q t : MvPolynomial (InrCarrier N q d) (𝓞 F)) ≤ _
      have hs : supportHouse_4 (∑ g : Fin q, X (InrCarrier.A g) * mvPolynomialInProof_254 (𝓞 F) (explicitBounds_11 N q t) g :
          MvPolynomial (InrCarrier N q d) (𝓞 F)) ≤ explicitBounds_22 N q t :=
        (supportHouseBound_8 _ _).trans ((Finset.sum_le_sum fun g _ =>
            supportHouseLeOne_9 _ _).trans
          (by simpa using hLogLePow_13))
      have hb := OneLeExpHouseTheory.supportHouseLeAdd_2 hs (OneLeExpHouseTheory.supportHouseLePow_4
        (OneLeExpHouseTheory.supportHouseLeExp_6 (σ := InrCarrier N q d) M) (explicitBounds_21 N q t))
      have h1 := hP 1 1 (explicitBounds_22 N q t) 1 1 1 zero_le_one zero_le_one hT0Impl zero_le_one zero_le_one
          zero_le_one
        hF1Impl hD1 (by linarith) hH hM1 hExpEqOneLeExp_2
      have h2 := hP 1 1 1 1 (Real.exp (Arithmetic.intLogHeight M) ^ explicitBounds_21 N q t) 1 zero_le_one zero_le_one zero_le_one
          zero_le_one
        (pow_nonneg (Real.exp_pos _).le _) zero_le_one hF1Impl hD1 coefficientNormInProof hH hMg hExpEqOneLeExp_2
      exact hb.trans (by nlinarith)
    · show supportHouse_4 (C (M₀ : 𝓞 F) * mvPolynomialInProof_141 (𝓞 F) j₁ - X InrCarrier.g * X InrCarrier.a :
          MvPolynomial (InrCarrier N q d) (𝓞 F)) ≤ _
      have hb := OneLeExpHouseTheory.supportHouseLeAdd_2
        (OneLeExpHouseTheory.supportHouseLeMul_2 (OneLeExpHouseTheory.supportHouseLeExp_6 (σ := InrCarrier N q d) M₀)
          (supportHouseLeFactorial_2 (F := F) (q := q) (d := d) j₁))
        (OneLeExpHouseTheory.supportHouseLeMul_2 (supportHouseLeOne_3 (F := F) (InrCarrier.g : InrCarrier N q d))
          (supportHouseLeOne_3 (F := F) (InrCarrier.a : InrCarrier N q d)))
      have := hP ((N - 1).factorial) 1 1 1 1 (Real.exp (Arithmetic.intLogHeight M₀))
          (Nat.cast_nonneg _) zero_le_one zero_le_one
        zero_le_one zero_le_one (Real.exp_pos _).le hFactorialEqFactorialLe hD1 coefficientNormInProof hH hM1 le_rfl
      exact hb.trans (by nlinarith)
    · show supportHouse_4 (C (M₀ : 𝓞 F) * (mvPolynomialInProof_141 (𝓞 F) j₂ + C (jjImpl : 𝓞 F) * mvPolynomialInProof_141 (𝓞 F) j₁) -
        X InrCarrier.g * X InrCarrier.comapIdentity : MvPolynomial (InrCarrier N q d) (𝓞 F)) ≤ _
      have hx := OneLeExpHouseTheory.supportHouseLeAdd (supportHouseLeFactorial_2 (F := F) (q := q) (d := d)
          j₂)
        (OneLeExpHouseTheory.supportHouseLeMul_2 (p := (C (jjImpl : 𝓞 F) : MvPolynomial (InrCarrier N q d) (𝓞 F)))
            (a := (jjImpl : ℝ))
          (by rw [supportHouseEqHouse_2]; exact houseLeN (F := F) jjImpl)
          (supportHouseLeFactorial_2 (F := F) (q := q) (d := d) j₁))
      have hb := OneLeExpHouseTheory.supportHouseLeAdd_2
        (OneLeExpHouseTheory.supportHouseLeMul_2 (OneLeExpHouseTheory.supportHouseLeExp_6 (σ := InrCarrier N q d) M₀) hx)
        (OneLeExpHouseTheory.supportHouseLeMul_2 (supportHouseLeOne_3 (F := F) (InrCarrier.g : InrCarrier N q d))
          (supportHouseLeOne_3 (F := F) (InrCarrier.comapIdentity : InrCarrier N q d)))
      have := hP ((N - 1).factorial) ((jjImpl : ℝ) + 1) 1 1 1 (Real.exp (Arithmetic.intLogHeight M₀))
          (Nat.cast_nonneg _)
        (by positivity) zero_le_one zero_le_one zero_le_one
              (Real.exp_pos _).le hFactorialEqFactorialLe hDj coefficientNormInProof hH hM1 le_rfl
      have e : Real.exp (Arithmetic.intLogHeight M₀) * (((N - 1).factorial : ℝ) + (jjImpl : ℝ) * (N - 1).factorial) =
          ((N - 1).factorial : ℝ) * ((jjImpl : ℝ) + 1) * 1 * 1 * 1 * Real.exp (Arithmetic.intLogHeight M₀) := by ring
      exact hb.trans (by rw [e]; nlinarith)
    · show supportHouse_4 (X InrCarrier.submoduleInProof_50 * X InrCarrier.a + X InrCarrier.tendstoAtTop * X InrCarrier.comapIdentity - C (M₀ : 𝓞 F) :
          MvPolynomial (InrCarrier N q d) (𝓞 F)) ≤ _
      have hb := OneLeExpHouseTheory.supportHouseLeAdd_2 (OneLeExpHouseTheory.supportHouseLeAdd
          (OneLeExpHouseTheory.supportHouseLeMul_2 (supportHouseLeOne_3 (F := F) (InrCarrier.submoduleInProof_50 : InrCarrier N q d))
            (supportHouseLeOne_3 (F := F) (InrCarrier.a : InrCarrier N q d)))
          (OneLeExpHouseTheory.supportHouseLeMul_2 (supportHouseLeOne_3 (F := F) (InrCarrier.tendstoAtTop : InrCarrier N q d))
            (supportHouseLeOne_3 (F := F) (InrCarrier.comapIdentity : InrCarrier N q d))))
        (OneLeExpHouseTheory.supportHouseLeExp_6 (σ := InrCarrier N q d) M₀)
      have := hP 2 1 1 1 1 (Real.exp (Arithmetic.intLogHeight M₀)) zero_le_two zero_le_one zero_le_one zero_le_one
          zero_le_one
        (Real.exp_pos _).le hMap_2 hD1 coefficientNormInProof hH hM1 le_rfl
      exact hb.trans (by nlinarith)

theorem mulLeExp_7 {t : ℕ} (hN : 1 ≤ N) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (M M₀ : ℤ) :
    2 * factorialMaxHouse_2 N q d t B M M₀ ≤ Real.exp (1 + (N : ℝ) * N + ((eD N q d t + 1 : ℕ) : ℝ) * d +
      (((kappa6 N q : ℕ) : ℝ) * 1 + (N : ℝ) * matrixZModEqProd N q t) + Real.log (maxHouse B) +
      ((matrixZModEqProd N q t + explicitBounds_21 N q t : ℕ) : ℝ) * Arithmetic.intLogHeight M + Arithmetic.intLogHeight M₀) := by
  have e2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hNe : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  have hFactorialEqBy_2 : (N.factorial : ℝ) ≤ Real.exp ((N : ℝ) * N) := by
    calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (Nat.cast_nonneg _) hNe N
      _ = Real.exp ((N : ℝ) * N) := (Real.exp_nat_mul _ N).symm
  have hD : ((d : ℝ) + 1) ^ (eD N q d t + 1) ≤ Real.exp (((eD N q d t + 1 : ℕ) : ℝ) * d) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (d : ℝ)]) _
  have hT : (explicitBounds_22 N q t : ℝ) + 1 ≤ Real.exp (((kappa6 N q : ℕ) : ℝ) * 1 + (N : ℝ) * matrixZModEqProd N q t) := by
    have hq : explicitBounds_22 N q t + 1 ≤ 2 ^ kappa6 N q :=
      lt_of_le_of_lt (Nat.mul_le_mul_right N (by omega)) (Nat.lt_pow_succ_log_self (by norm_num) _)
    refine le_trans ?_ (Real.exp_le_exp.2 (le_add_of_nonneg_right (by positivity)))
    rw [Real.exp_nat_mul]
    exact le_trans (by exact_mod_cast hq) (pow_le_pow_left₀ (by norm_num) e2 _)
  have hH : maxHouse B ≤ Real.exp (Real.log (maxHouse B)) :=
    (Real.exp_log (lt_of_lt_of_le one_pos (oneLeMaxHouse B))).ge
  have hH0 : 0 ≤ maxHouse B := le_trans zero_le_one (oneLeMaxHouse B)
  have hMk : Real.exp (Arithmetic.intLogHeight M) ^ (matrixZModEqProd N q t + explicitBounds_21 N q t) =
      Real.exp (((matrixZModEqProd N q t + explicitBounds_21 N q t : ℕ) : ℝ) * Arithmetic.intLogHeight M) := (Real.exp_nat_mul _ _).symm
  unfold factorialMaxHouse_2
  rw [hMk]
  calc 2 * ((N.factorial : ℝ) * ((d : ℝ) + 1) ^ (eD N q d t + 1) * ((explicitBounds_22 N q t : ℝ) +
        1) * maxHouse B *
        Real.exp (((matrixZModEqProd N q t + explicitBounds_21 N q t : ℕ) : ℝ) * Arithmetic.intLogHeight M) * Real.exp (Arithmetic.intLogHeight M₀))
      ≤ Real.exp 1 * (Real.exp ((N : ℝ) * N) * Real.exp (((eD N q d t + 1 : ℕ) : ℝ) * d) *
        Real.exp (((kappa6 N q : ℕ) : ℝ) * 1 + (N : ℝ) * matrixZModEqProd N q t) * Real.exp
            (Real.log (maxHouse B)) *
        Real.exp (((matrixZModEqProd N q t + explicitBounds_21 N q t : ℕ) : ℝ) * Arithmetic.intLogHeight M) * Real.exp (Arithmetic.intLogHeight M₀)) := by
        gcongr
    _ = _ := by simp only [← Real.exp_add]; congr 1; ring

def explicitBounds_59 (N q d t u : ℕ) : ℕ :=
  N + q + d + t + u + explicitBounds_10 N q t + matrixZModEqProd N q t + kappa11 N q d t + explicitBounds_8 N q d t + eD N q d t + explicitBounds_21 N q t +
    explicitBounds_27 N q d t + explicitBounds_25 N q d t + explicitBounds_42 N q d t u + explicitBounds_30 N q d t u (d + 1) + explicitBounds_31 N q d t u (d + 1) +
    explicitBounds_29 N q d t + explicitBounds_22 N q t + 10

theorem explicitBoundsIdentity_19 (N q d t u : ℕ) : primeWittVector N q d t u = explicitBounds_59 N q d t u ^ 8 := rfl

theorem nBound_13 (N q d t u : ℕ) :
    N ≤ explicitBounds_59 N q d t u ∧ q ≤ explicitBounds_59 N q d t u ∧ d ≤ explicitBounds_59 N q d t u ∧ kappa11 N q d t ≤
        explicitBounds_59 N q d t u ∧
      eD N q d t ≤ explicitBounds_59 N q d t u ∧ explicitBounds_29 N q d t ≤ explicitBounds_59 N q d t u ∧ 10 ≤ explicitBounds_59 N q d t u := by
  unfold explicitBounds_59
  omega

theorem powBoundInProof_398 (N q d t u : ℕ) : 20 * explicitBounds_59 N q d t u ^ 4 ≤ primeWittVector N q d t u := by
  rw [explicitBoundsIdentity_19]
  have h := (nBound_13 N q d t u).2.2.2.2.2.2
  have h4 : 10 ^ 4 ≤ explicitBounds_59 N q d t u ^ 4 := Nat.pow_le_pow_left h 4
  calc 20 * explicitBounds_59 N q d t u ^ 4 ≤ explicitBounds_59 N q d t u ^ 4 * explicitBounds_59 N q d t u ^ 4 :=
        Nat.mul_le_mul_right _ (by omega)
    _ = explicitBounds_59 N q d t u ^ 8 := by ring

end Field
end ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial

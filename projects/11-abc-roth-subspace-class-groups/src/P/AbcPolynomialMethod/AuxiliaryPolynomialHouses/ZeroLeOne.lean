import P.AbcPolynomialMethod.AuxiliaryPolynomialHouses.SupportHouse
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open _root_.NumberField Arithmetic MvPolynomial OneLeExpHouseTheory

section Field
variable {F : Type} [Field F] [NumberField F]

namespace OneLeExpHouseTheory
variable {σ : Type}

theorem supportHouseLeMul_2 {p q : MvPolynomial σ (𝓞 F)} {a b : ℝ} (hp : supportHouse_4 p ≤ a)
    (hq : supportHouse_4 q ≤ b) : supportHouse_4 (p * q) ≤ a * b :=
  (supportHouseBound_6 p q).trans (mul_le_mul hp hq (supportHouseNonneg_2 q) ((supportHouseNonneg_2 p).trans
      hp))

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

theorem supportHouseLeExp_6 (M : ℤ) : supportHouse_4 (C (M : 𝓞 F) : MvPolynomial σ (𝓞
    F)) ≤ Real.exp (Arithmetic.intLogHeight M) := by
  rw [supportHouseEqHouse_2]
  exact houseLeExp_4 M

end OneLeExpHouseTheory

theorem houseLeMaxHouse_2 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin
    q) (i j : Fin N) :
    house ((B f i j : 𝓞 F) : F) ≤ maxHouse B := by
  unfold maxHouse
  refine le_max_of_le_right ?_
  exact le_ciSup_of_le (Set.finite_range _).bddAbove f
    (le_ciSup_of_le (Set.finite_range _).bddAbove i
      (le_ciSup (f := fun j => house ((B f i j : 𝓞 F) : F)) (Set.finite_range _).bddAbove j))

theorem oneLeMaxHouse {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) : 1 ≤ maxHouse B :=
  le_max_left _ _

variable {N q d r₁ : ℕ}

private theorem supportHouseLeMaxHouse (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q) (i :
    Fin N) (b : Fin (N - 1)) :
    supportHouse_4 (mvPolynomialInProof_111 (𝓞 F) B f i b : MvPolynomial (InrCarrierCarrier N q d r₁) (𝓞 F)) ≤ N * maxHouse B := by
  unfold mvPolynomialInProof_111
  refine (supportHouseBound_8 _ _).trans ?_
  calc ∑ j : Fin N, supportHouse_4 (C (B f i j) * X (InrCarrierCarrier.y b j) : MvPolynomial (InrCarrierCarrier N q d r₁) (𝓞 F))
      ≤ ∑ _j : Fin N, maxHouse B * 1 := Finset.sum_le_sum fun j _ =>
        OneLeExpHouseTheory.supportHouseLeMul_2 (by
            rw [supportHouseEqHouse_2]; exact houseLeMaxHouse_2 B f i j)
          (supportHouseLeOne_3 _)
    _ = N * maxHouse B := by simp

private theorem supportHouseLeFactorial (j : Fin N) :
    supportHouse_4 (mvPolynomialInProof_134 (𝓞 F) j : MvPolynomial (InrCarrierCarrier N q d r₁) (𝓞 F)) ≤ (N - 1).factorial := by
  unfold mvPolynomialInProof_134
  have h1 : supportHouse_4 ((-1 : MvPolynomial (InrCarrierCarrier N q d r₁) (𝓞 F)) ^ (j : ℕ)) ≤ 1 :=
    (OneLeExpHouseTheory.supportHouseLePow_4 (a := 1) (by
        rw [supportHouseIdentity_2]; exact supportHouseLeOne_2) _).trans
      (by rw [one_pow])
  have h2 := supportHouseLeCard (Matrix.of fun b i : Fin (N - 1) =>
    (X (InrCarrierCarrier.y b (inrCarrier j i)) : MvPolynomial (InrCarrierCarrier N q d r₁) (𝓞 F))) (B := 1)
    (fun b i => by rw [Matrix.of_apply]; exact supportHouseLeOne_3 _)
  rw [one_pow, mul_one, Fintype.card_fin] at h2
  calc _ ≤ 1 * ((N - 1).factorial : ℝ) := OneLeExpHouseTheory.supportHouseLeMul_2 h1 h2
    _ = _ := one_mul _

private theorem supportHouseLeOne_7 (G : InrCarrier_2 N q r₁ → ℕ) (g : InrCarrier_2 N q r₁) :
    supportHouse_4 (X (InrCarrierCarrier.A g) * mvPolynomialInProof_131 (𝓞 F) G g : MvPolynomial (InrCarrierCarrier N q d r₁) (𝓞 F)) ≤ 1 := by
  unfold mvPolynomialInProof_131
  calc _ ≤ 1 * 1 := OneLeExpHouseTheory.supportHouseLeMul_2 (supportHouseLeOne_3 _)
        ((supportHouseBound_9 _ _).trans (Finset.prod_le_one₀ (fun _ _ => supportHouseNonneg_2 _)
          (fun g' _ => OneLeExpHouseTheory.supportHouseLeOne_4 _ _)))
    _ = 1 := one_mul 1

def factorialMaxHouse (N q d t : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (M M₀ : ℤ) : ℝ :=
  (N.factorial : ℝ) * ((d : ℝ) + 1) ^ (kappa13 N q d t + 1) * ((kappa20 N q t : ℝ) + 1) * maxHouse B *
    Real.exp (Arithmetic.intLogHeight M) ^ (kappa5 N t + kappa15 N q t) * Real.exp (Arithmetic.intLogHeight M₀)

theorem supportHouseLeMul {t : ℕ} (hN : 2 ≤ N) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (finiteIndexInProof_15 :
    Fin d → Fin q)
    (M M₀ : ℤ) (jjImpl : ℕ) (hjj : jjImpl ≤ d) (j₁ j₂ : Fin N) (x : InrCarrierCarrier_2 N q d (kappa5 N t)) :
    supportHouse_4 (mvPolynomialInProof_40 N q d t (𝓞 F) B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ x) ≤ 2 * factorialMaxHouse N q d t B M M₀ := by
  have hH : 1 ≤ maxHouse B := oneLeMaxHouse B
  have hAevalEqZero : 1 ≤ Real.exp (Arithmetic.intLogHeight M) := Real.one_le_exp (OneLeExpHouseTheory.valueNonneg_15 M)
  have hExpEqOneLeExp_2 : 1 ≤ Real.exp (Arithmetic.intLogHeight M₀) := Real.one_le_exp (OneLeExpHouseTheory.valueNonneg_15 M₀)
  have hF1Impl : (1 : ℝ) ≤ N.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero N)
  have linkInProof_3 : (N : ℝ) ≤ N.factorial := by exact_mod_cast Nat.self_le_factorial N
  have hMap_2 : (2 : ℝ) ≤ N.factorial := le_trans (by exact_mod_cast hN) linkInProof_3
  have hFactorialEqFactorialLe : ((N - 1).factorial : ℝ) ≤ N.factorial := by
      exact_mod_cast Nat.factorial_le (Nat.sub_le N 1)
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hD1 : (1 : ℝ) ≤ ((d : ℝ) + 1) ^ (kappa13 N q d t + 1) := one_le_pow₀ (by linarith)
  have hDe : (d : ℝ) ^ (kappa13 N q d t) ≤ ((d : ℝ) + 1) ^ (kappa13 N q d t + 1) :=
    (pow_le_pow_left₀ hd0Impl (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))
  have hDj : (jjImpl : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ (kappa13 N q d t + 1) :=
    (by have : (jjImpl : ℝ) ≤ d := by exact_mod_cast hjj
        linarith : (jjImpl : ℝ) + 1 ≤ d + 1).trans (le_self_pow₀ (by linarith) (by omega))
  have hT0Impl : (0 : ℝ) ≤ kappa20 N q t := Nat.cast_nonneg _
  have coefficientNormInProof : (1 : ℝ) ≤ (kappa20 N q t : ℝ) + 1 := by linarith
  have hMr : Real.exp (Arithmetic.intLogHeight M) ^ (kappa5 N t) ≤ Real.exp (Arithmetic.intLogHeight M) ^ (kappa5 N t + kappa15 N q t) :=
    pow_le_pow_right₀ hAevalEqZero (Nat.le_add_right _ _)
  have hMg : Real.exp (Arithmetic.intLogHeight M) ^ (kappa15 N q t) ≤ Real.exp (Arithmetic.intLogHeight M) ^ (kappa5 N t + kappa15 N q t) :=
    pow_le_pow_right₀ hAevalEqZero (Nat.le_add_left _ _)
  have hM1 : 1 ≤ Real.exp (Arithmetic.intLogHeight M) ^ (kappa5 N t + kappa15 N q t) := one_le_pow₀ hAevalEqZero
  have hP : ∀ a₁ a₂ a₃ a₄ a₅ a₆ : ℝ, 0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ a₃ → 0 ≤ a₄ → 0 ≤ a₅ → 0 ≤ a₆ →
      a₁ ≤ N.factorial → a₂ ≤ ((d : ℝ) + 1) ^ (kappa13 N q d t + 1) → a₃ ≤ (kappa20 N q t : ℝ) + 1 →
      a₄ ≤ maxHouse B → a₅ ≤ Real.exp (Arithmetic.intLogHeight M) ^ (kappa5 N t + kappa15 N q
          t) → a₆ ≤ Real.exp (Arithmetic.intLogHeight M₀) →
      a₁ * a₂ * a₃ * a₄ * a₅ * a₆ ≤ factorialMaxHouse N q d t B M M₀ := by
    intro a₁ a₂ a₃ a₄ a₅ a₆ h₁ h₂ h₃ h₄ h₅ h₆ k₁ k₂ k₃ k₄ hCBound_3 hJumpEqJumpLift
    unfold factorialMaxHouse
    gcongr
  have hP1 : 1 ≤ factorialMaxHouse N q d t B M M₀ := by
    simpa using hP 1 1 1 1 1 1 zero_le_one zero_le_one zero_le_one zero_le_one zero_le_one
        zero_le_one
      hF1Impl hD1 coefficientNormInProof hH hM1 hExpEqOneLeExp_2
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · show supportHouse_4 (X (InrCarrierCarrier.n ρ i b) - X (InrCarrierCarrier.epImpl ρ) * mvPolynomialInProof_111 (𝓞 F) B (finiteIndexInProof_15 ρ) i b : MvPolynomial
      (InrCarrierCarrier N q d (kappa5 N t)) (𝓞 F)) ≤ _
    have hb := OneLeExpHouseTheory.supportHouseLeAdd_2 (supportHouseLeOne_3 (F := F) (InrCarrierCarrier.n ρ i b : InrCarrierCarrier N q
        d (kappa5 N t)))
      (OneLeExpHouseTheory.supportHouseLeMul_2 (supportHouseLeOne_3 (F := F) (InrCarrierCarrier.epImpl ρ : InrCarrierCarrier N q d (kappa5 N
          t)))
        (supportHouseLeMaxHouse (d := d) (r₁ := kappa5 N t) B (finiteIndexInProof_15 ρ) i b))
    have := hP N 1 1 (maxHouse B) 1 1 (Nat.cast_nonneg _) zero_le_one zero_le_one (by linarith)
        zero_le_one
      zero_le_one linkInProof_3 hD1 coefficientNormInProof le_rfl hM1 hExpEqOneLeExp_2
    exact hb.trans (by nlinarith)
  · show supportHouse_4 (X (InrCarrierCarrier.n' ρ) - X (InrCarrierCarrier.epImpl ρ) * X InrCarrierCarrier.polynomialMvPolynomial : MvPolynomial (InrCarrierCarrier N q d (kappa5 N
      t)) (𝓞 F)) ≤ _
    have hb := OneLeExpHouseTheory.supportHouseLeAdd_2 (supportHouseLeOne_3 (F := F) (InrCarrierCarrier.n' ρ : InrCarrierCarrier N q d
        (kappa5 N t)))
      (OneLeExpHouseTheory.supportHouseLeMul_2 (supportHouseLeOne_3 (F := F) (InrCarrierCarrier.epImpl ρ : InrCarrierCarrier N q d (kappa5 N
          t)))
        (supportHouseLeOne_3 (F := F) (InrCarrierCarrier.polynomialMvPolynomial : InrCarrierCarrier N q d (kappa5 N t))))
    exact hb.trans (by nlinarith)
  · fin_cases k
    · show supportHouse_4 (X InrCarrierCarrier.maxLeRange - (∑ ρ : Fin d, X (InrCarrierCarrier.epImpl ρ)) ^ kappa13 N q d t * X InrCarrierCarrier.polynomialMvPolynomial :
        MvPolynomial (InrCarrierCarrier N q d (kappa5 N t)) (𝓞 F)) ≤ _
      have hs : supportHouse_4 (∑ ρ : Fin d, X (InrCarrierCarrier.epImpl ρ) : MvPolynomial (InrCarrierCarrier N q d (kappa5 N t)) (𝓞
          F)) ≤ d :=
        (supportHouseBound_8 _ _).trans ((Finset.sum_le_sum fun ρ _ => supportHouseLeOne_3 _).trans (by
            simp))
      have hb := OneLeExpHouseTheory.supportHouseLeAdd_2 (supportHouseLeOne_3 (F := F) (InrCarrierCarrier.maxLeRange : InrCarrierCarrier N q d
          (kappa5 N t)))
        (OneLeExpHouseTheory.supportHouseLeMul_2 (OneLeExpHouseTheory.supportHouseLePow_4 hs (kappa13 N q d t))
          (supportHouseLeOne_3 (F := F) (InrCarrierCarrier.polynomialMvPolynomial : InrCarrierCarrier N q d (kappa5 N t))))
      have := hP 1 ((d : ℝ) ^ kappa13 N q d t) 1 1 1 1 zero_le_one (pow_nonneg
          hd0Impl _) zero_le_one zero_le_one
        zero_le_one zero_le_one hF1Impl hDe coefficientNormInProof hH hM1 hExpEqOneLeExp_2
      exact hb.trans (by nlinarith)
    · show supportHouse_4 (X InrCarrierCarrier.existsMatrixTrace - X InrCarrierCarrier.maxLeRange * ∏ g : InrCarrier_2 N q (kappa5 N t), X (InrCarrierCarrier.u g) ^
        arithmeticRoth_7 N q t g :
        MvPolynomial (InrCarrierCarrier N q d (kappa5 N t)) (𝓞 F)) ≤ _
      have hp : supportHouse_4 (∏ g : InrCarrier_2 N q (kappa5 N t), X (InrCarrierCarrier.u g) ^ arithmeticRoth_7 N q t g :
          MvPolynomial (InrCarrierCarrier N q d (kappa5 N t)) (𝓞 F)) ≤ 1 :=
        (supportHouseBound_9 _ _).trans (Finset.prod_le_one₀ (fun _ _ => supportHouseNonneg_2 _)
          (fun g _ => OneLeExpHouseTheory.supportHouseLeOne_4 _ _))
      have hb := OneLeExpHouseTheory.supportHouseLeAdd_2 (supportHouseLeOne_3 (F := F) (InrCarrierCarrier.existsMatrixTrace : InrCarrierCarrier N q d
          (kappa5 N t)))
        (OneLeExpHouseTheory.supportHouseLeMul_2 (supportHouseLeOne_3 (F := F) (InrCarrierCarrier.maxLeRange : InrCarrierCarrier N q d (kappa5 N
            t))) hp)
      exact hb.trans (by nlinarith)
  · show supportHouse_4 (C (M : 𝓞 F) ^ kappa5 N t * mvPolynomialInProof_111 (𝓞 F) B g.1 i b -
      X (InrCarrierCarrier.u g) ^ (g.2 i : ℕ) * X (InrCarrierCarrier.y' g i b) : MvPolynomial (InrCarrierCarrier N q d (kappa5 N t)) (𝓞
          F)) ≤ _
    have hb := OneLeExpHouseTheory.supportHouseLeAdd_2
      (OneLeExpHouseTheory.supportHouseLeMul_2 (OneLeExpHouseTheory.supportHouseLePow_4
        (OneLeExpHouseTheory.supportHouseLeExp_6 (σ := InrCarrierCarrier N q d (kappa5 N t)) M) (kappa5 N t))
        (supportHouseLeMaxHouse (d := d) (r₁ := kappa5 N t) B g.1 i b))
      (OneLeExpHouseTheory.supportHouseLeMul_2
        (OneLeExpHouseTheory.supportHouseLeOne_4 (F := F) (InrCarrierCarrier.u g : InrCarrierCarrier N q d (kappa5 N t)) (g.2 i : ℕ))
        (supportHouseLeOne_3 (F := F) (InrCarrierCarrier.y' g i b : InrCarrierCarrier N q d (kappa5 N t))))
    have := hP N 1 1 (maxHouse B) (Real.exp (Arithmetic.intLogHeight M) ^ kappa5 N
        t) 1 (Nat.cast_nonneg _) zero_le_one zero_le_one
      (by linarith) (pow_nonneg (Real.exp_pos _).le _) zero_le_one linkInProof_3 hD1 coefficientNormInProof le_rfl hMr hExpEqOneLeExp_2
    have e : Real.exp (Arithmetic.intLogHeight M) ^ kappa5 N t * (N * maxHouse B) =
        (N : ℝ) * 1 * 1 * maxHouse B * Real.exp (Arithmetic.intLogHeight M) ^ kappa5 N t * 1 := by ring
    exact hb.trans (by rw [e]; nlinarith)
  · fin_cases k
    · show supportHouse_4 ((∑ g : InrCarrier_2 N q (kappa5 N t), X (InrCarrierCarrier.A g) * mvPolynomialInProof_131 (𝓞 F) (arithmeticRoth_7 N q t) g) -
        C (M : 𝓞 F) ^ kappa15 N q t : MvPolynomial (InrCarrierCarrier N q d (kappa5 N t)) (𝓞 F)) ≤ _
      have hs : supportHouse_4 (∑ g : InrCarrier_2 N q (kappa5 N t), X (InrCarrierCarrier.A g) * mvPolynomialInProof_131 (𝓞 F) (arithmeticRoth_7 N q t)
          g :
          MvPolynomial (InrCarrierCarrier N q d (kappa5 N t)) (𝓞 F)) ≤ kappa20 N q t :=
        (supportHouseBound_8 _ _).trans ((Finset.sum_le_sum fun g _ =>
            supportHouseLeOne_7 _ _).trans
          (by simp [kappa20, InrCarrier_2, Fintype.card_prod, Fintype.card_fun]))
      have hb := OneLeExpHouseTheory.supportHouseLeAdd_2 hs (OneLeExpHouseTheory.supportHouseLePow_4
        (OneLeExpHouseTheory.supportHouseLeExp_6 (σ := InrCarrierCarrier N q d (kappa5 N t)) M) (kappa15 N q t))
      have h1 := hP 1 1 (kappa20 N q t) 1 1 1 zero_le_one zero_le_one hT0Impl zero_le_one zero_le_one
          zero_le_one
        hF1Impl hD1 (by linarith) hH hM1 hExpEqOneLeExp_2
      have h2 := hP 1 1 1 1 (Real.exp (Arithmetic.intLogHeight M) ^ kappa15 N q
          t) 1 zero_le_one zero_le_one zero_le_one zero_le_one
        (pow_nonneg (Real.exp_pos _).le _) zero_le_one hF1Impl hD1 coefficientNormInProof hH hMg hExpEqOneLeExp_2
      exact hb.trans (by nlinarith)
    · show supportHouse_4 (C (M₀ : 𝓞 F) * mvPolynomialInProof_134 (𝓞 F) j₁ - X InrCarrierCarrier.g * X InrCarrierCarrier.a : MvPolynomial (InrCarrierCarrier N q
        d (kappa5 N t)) (𝓞 F)) ≤ _
      have hb := OneLeExpHouseTheory.supportHouseLeAdd_2
        (OneLeExpHouseTheory.supportHouseLeMul_2 (OneLeExpHouseTheory.supportHouseLeExp_6 (σ := InrCarrierCarrier N q d (kappa5
            N t)) M₀)
          (supportHouseLeFactorial (F := F) (q := q) (d := d) (r₁ := kappa5 N t) j₁))
        (OneLeExpHouseTheory.supportHouseLeMul_2 (supportHouseLeOne_3 (F := F) (InrCarrierCarrier.g : InrCarrierCarrier N q d (kappa5 N t)))
          (supportHouseLeOne_3 (F := F) (InrCarrierCarrier.a : InrCarrierCarrier N q d (kappa5 N t))))
      have := hP ((N - 1).factorial) 1 1 1 1 (Real.exp (Arithmetic.intLogHeight
          M₀)) (Nat.cast_nonneg _) zero_le_one zero_le_one
        zero_le_one zero_le_one (Real.exp_pos _).le hFactorialEqFactorialLe hD1 coefficientNormInProof hH hM1 le_rfl
      exact hb.trans (by nlinarith)
    · show supportHouse_4 (C (M₀ : 𝓞 F) * (mvPolynomialInProof_134 (𝓞 F) j₂ + C (jjImpl : 𝓞 F) * mvPolynomialInProof_134 (𝓞 F) j₁) -
        X InrCarrierCarrier.g * X InrCarrierCarrier.comapIdentity : MvPolynomial (InrCarrierCarrier N q d (kappa5 N t)) (𝓞 F)) ≤ _
      have hx := OneLeExpHouseTheory.supportHouseLeAdd (supportHouseLeFactorial (F := F) (q := q) (d := d)
          (r₁ := kappa5 N t) j₂)
        (OneLeExpHouseTheory.supportHouseLeMul_2 (p := (C (jjImpl : 𝓞 F) : MvPolynomial (InrCarrierCarrier N q d (kappa5 N
            t)) (𝓞 F))) (a := (jjImpl : ℝ))
          (by rw [supportHouseEqHouse_2]; exact houseLeN (F := F) jjImpl)
          (supportHouseLeFactorial (F := F) (q := q) (d := d) (r₁ := kappa5 N t) j₁))
      have hb := OneLeExpHouseTheory.supportHouseLeAdd_2
        (OneLeExpHouseTheory.supportHouseLeMul_2 (OneLeExpHouseTheory.supportHouseLeExp_6 (σ := InrCarrierCarrier N q d (kappa5
            N t)) M₀) hx)
        (OneLeExpHouseTheory.supportHouseLeMul_2 (supportHouseLeOne_3 (F := F) (InrCarrierCarrier.g : InrCarrierCarrier N q d (kappa5 N t)))
          (supportHouseLeOne_3 (F := F) (InrCarrierCarrier.comapIdentity : InrCarrierCarrier N q d (kappa5 N t))))
      have := hP ((N - 1).factorial) ((jjImpl : ℝ) + 1) 1 1 1 (Real.exp (Arithmetic.intLogHeight
          M₀)) (Nat.cast_nonneg _)
        (by positivity) zero_le_one zero_le_one zero_le_one (Real.exp_pos _).le hFactorialEqFactorialLe hDj coefficientNormInProof hH
            hM1 le_rfl
      have e : Real.exp (Arithmetic.intLogHeight M₀) * (((N - 1).factorial : ℝ) + (jjImpl : ℝ) * (N - 1).factorial) =
          ((N - 1).factorial : ℝ) * ((jjImpl : ℝ) + 1) * 1 * 1 * 1 * Real.exp (Arithmetic.intLogHeight M₀) := by ring
      exact hb.trans (by rw [e]; nlinarith)
    · show supportHouse_4 (X InrCarrierCarrier.submoduleInProof_50 * X InrCarrierCarrier.a + X InrCarrierCarrier.tendstoAtTop * X InrCarrierCarrier.comapIdentity - C (M₀ : 𝓞 F) : MvPolynomial
        (InrCarrierCarrier N q d (kappa5 N t)) (𝓞 F)) ≤ _
      have hb := OneLeExpHouseTheory.supportHouseLeAdd_2 (OneLeExpHouseTheory.supportHouseLeAdd
          (OneLeExpHouseTheory.supportHouseLeMul_2 (supportHouseLeOne_3 (F := F) (InrCarrierCarrier.submoduleInProof_50 : InrCarrierCarrier N q d (kappa5 N
              t)))
            (supportHouseLeOne_3 (F := F) (InrCarrierCarrier.a : InrCarrierCarrier N q d (kappa5 N t))))
          (OneLeExpHouseTheory.supportHouseLeMul_2 (supportHouseLeOne_3 (F := F) (InrCarrierCarrier.tendstoAtTop : InrCarrierCarrier N q d (kappa5 N
              t)))
            (supportHouseLeOne_3 (F := F) (InrCarrierCarrier.comapIdentity : InrCarrierCarrier N q d (kappa5 N t)))))
        (OneLeExpHouseTheory.supportHouseLeExp_6 (σ := InrCarrierCarrier N q d (kappa5 N t)) M₀)
      have := hP 2 1 1 1 1 (Real.exp (Arithmetic.intLogHeight M₀)) zero_le_two zero_le_one zero_le_one zero_le_one
          zero_le_one
        (Real.exp_pos _).le hMap_2 hD1 coefficientNormInProof hH hM1 le_rfl
      exact hb.trans (by nlinarith)

theorem mulLeExp_4 {t : ℕ} (hN : 1 ≤ N) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞
    F)) (M M₀ : ℤ) :
    2 * factorialMaxHouse N q d t B M M₀ ≤ Real.exp (1 + (N : ℝ) * N + ((kappa13 N q d t + 1 : ℕ) : ℝ) * d +
      (((kappa6 N q : ℕ) : ℝ) * 1 + (N : ℝ) * kappa5 N t) + Real.log (maxHouse B) +
      ((kappa5 N t + kappa15 N q t : ℕ) : ℝ) * Arithmetic.intLogHeight M + Arithmetic.intLogHeight M₀) := by
  have e2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hNe : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  have hFactorialEqBy_2 : (N.factorial : ℝ) ≤ Real.exp ((N : ℝ) * N) := by
    calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (Nat.cast_nonneg _) hNe N
      _ = Real.exp ((N : ℝ) * N) := (Real.exp_nat_mul _ N).symm
  have hD : ((d : ℝ) + 1) ^ (kappa13 N q d t + 1) ≤ Real.exp (((kappa13 N q d t + 1 : ℕ) : ℝ) * d) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (d : ℝ)]) _
  have hq : q + 1 < 2 ^ kappa6 N q := by
    have h8Impl : q + 1 ≤ 8 * (q + 1) * N := by nlinarith
    exact lt_of_le_of_lt h8Impl (Nat.lt_pow_succ_log_self (by norm_num) _)
  have hT : (kappa20 N q t : ℝ) + 1 ≤ Real.exp (((kappa6 N q : ℕ) : ℝ) * 1 + (N : ℝ) * kappa5 N t) := by
    have hr : ((kappa5 N t : ℝ) + 1) ^ N ≤ Real.exp ((N : ℝ) * kappa5 N t) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (kappa5 N t : ℝ)]) _
    have hr1 : (1 : ℝ) ≤ ((kappa5 N t : ℝ) + 1) ^ N :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg (kappa5 N t) : (0 : ℝ) ≤ _)])
    have hq' : (q : ℝ) + 1 ≤ Real.exp (((kappa6 N q : ℕ) : ℝ) * 1) := by
      rw [Real.exp_nat_mul]
      calc (q : ℝ) + 1 ≤ (2 : ℝ) ^ kappa6 N q := by exact_mod_cast hq.le
        _ ≤ Real.exp 1 ^ kappa6 N q := pow_le_pow_left₀ (by norm_num) e2 _
    have hn : (kappa20 N q t : ℝ) = q * ((kappa5 N t : ℝ) + 1) ^ N := by
        unfold kappa20; push_cast; ring
    rw [hn, Real.exp_add]
    have hq0Impl : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    calc (q : ℝ) * ((kappa5 N t : ℝ) + 1) ^ N + 1 ≤ ((q : ℝ) + 1) * ((kappa5 N t : ℝ) + 1) ^ N := by
           nlinarith
      _ ≤ _ := mul_le_mul hq' hr (by positivity) (Real.exp_pos _).le
  have hH : maxHouse B ≤ Real.exp (Real.log (maxHouse B)) :=
    (Real.exp_log (lt_of_lt_of_le one_pos (oneLeMaxHouse B))).ge
  have hH0 : 0 ≤ maxHouse B := le_trans zero_le_one (oneLeMaxHouse B)
  have hMk : Real.exp (Arithmetic.intLogHeight M) ^ (kappa5 N t + kappa15 N q t) =
      Real.exp (((kappa5 N t + kappa15 N q t : ℕ) : ℝ) * Arithmetic.intLogHeight M) := (Real.exp_nat_mul _ _).symm
  unfold factorialMaxHouse
  rw [hMk]
  calc 2 * ((N.factorial : ℝ) * ((d : ℝ) + 1) ^ (kappa13 N q d t + 1) * ((kappa20 N q t : ℝ) + 1) *
         maxHouse B *
        Real.exp (((kappa5 N t + kappa15 N q t : ℕ) : ℝ) * Arithmetic.intLogHeight M) * Real.exp (Arithmetic.intLogHeight M₀))
      ≤ Real.exp 1 * (Real.exp ((N : ℝ) * N) * Real.exp (((kappa13 N q d t + 1 : ℕ) : ℝ) * d) *
        Real.exp (((kappa6 N q : ℕ) : ℝ) * 1 + (N : ℝ) * kappa5 N t) * Real.exp (Real.log (maxHouse
            B)) *
        Real.exp (((kappa5 N t + kappa15 N q t : ℕ) : ℝ) * Arithmetic.intLogHeight M) * Real.exp (Arithmetic.intLogHeight M₀)) := by
        gcongr
    _ = _ := by simp only [← Real.exp_add]; congr 1; ring

def zeroLeOne (N q d t u : ℕ) : ℕ :=
  N + q + d + t + u + kappa10 N q t + kappa5 N t + kappa11 N q d t + kappa12 N q d t + kappa13 N q d t + kappa15 N q t +
    kappa14 N q d t + kappa16 N q d t + kappa17 N q d t u + kappa18 N q d t u (d + 1) + kappa19 N q d t u (d +
        1) +
    kappa21 N q d t + kappa20 N q t + 10

theorem powIdentity_278 (N q d t u : ℕ) : kappa22 N q d t u = zeroLeOne N q d t u ^ 8 := rfl

theorem nBound_10 (N q d t u : ℕ) :
    N ≤ zeroLeOne N q d t u ∧ q ≤ zeroLeOne N q d t u ∧ d ≤ zeroLeOne N q d t u ∧ kappa11 N q d t ≤ zeroLeOne N q
        d t u ∧
      kappa13 N q d t ≤ zeroLeOne N q d t u ∧ kappa21 N q d t ≤ zeroLeOne N q d t u ∧ 10 ≤ zeroLeOne N q d t u := by
  unfold zeroLeOne
  omega

theorem powBoundInProof_292 (N q d t u : ℕ) : 20 * zeroLeOne N q d t u ^ 4 ≤ kappa22 N q d t u := by
  rw [powIdentity_278]
  have h := (nBound_10 N q d t u).2.2.2.2.2.2
  have h4 : 10 ^ 4 ≤ zeroLeOne N q d t u ^ 4 := Nat.pow_le_pow_left h 4
  calc 20 * zeroLeOne N q d t u ^ 4 ≤ zeroLeOne N q d t u ^ 4 * zeroLeOne N q d t u ^ 4 :=
        Nat.mul_le_mul_right _ (by omega)
    _ = zeroLeOne N q d t u ^ 8 := by ring

end Field
end ExplicitBounds.SubspaceTheorem

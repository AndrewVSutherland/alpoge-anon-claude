import P.EffectiveAbelianVarieties.ComputableUniformBounds.KeyEval
import P.EffectiveAbelianVarieties.ComputableUniformBounds.PeriodEven
import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition3
import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition3

noncomputable section

namespace Arithmetic.AbelianHeights.HomBindEvenIffTwoDvdTheory

open Complex Matrix ThetaCharacteristics.K ExplicitAbelianVarieties MvPolynomial

variable {g : ℕ}

def arithmeticAbelianHeights_95 (M : ℕ) (c : CharZeroDerivationRankGermData g M) : Fin g → ℂ := fun j => ((c.1 j : ℕ) : ℂ) / M

def arithmeticAbelianHeights_44 (M : ℕ) (c : CharZeroDerivationRankGermData g M) : Fin g → ℂ := fun j => ((c.2 j : ℕ) : ℂ) / M

theorem aevalIdentityIdentity_70 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (w : Fin g → ℂ)
    (c : CharZeroDerivationRankGermData g M) :
    expInProof_2 M τ w c = ex (arithmeticAbelianHeights_95 M c ⬝ᵥ τ *ᵥ arithmeticAbelianHeights_95 M c +
      2 * (arithmeticAbelianHeights_95 M c ⬝ᵥ (w + arithmeticAbelianHeights_44 M c))) *
      aevalIdentity_4 τ (w + τ *ᵥ arithmeticAbelianHeights_95 M c + arithmeticAbelianHeights_44 M c) := by
  unfold expInProof_2 aevalIdentity_4
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [← addEqMul_2]
  unfold ex
  set a := arithmeticAbelianHeights_95 M c with ha
  set b := arithmeticAbelianHeights_44 M c with hb
  have hu : (fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) = (fun i => (n i : ℂ)) + a := rfl
  have hz : (fun j => w j + ((c.2 j : ℕ) : ℂ) / M) = w + b := rfl
  simp only [hu, hz, two_nsmul, add_dotProduct, dotProduct_add, mulVec_add]
  rw [dotProductMulVecMulVecTransposeEq hτ a (fun i => (n i : ℂ))]
  ring_nf

end Arithmetic.AbelianHeights.HomBindEvenIffTwoDvdTheory


noncomputable section

namespace Arithmetic.AbelianHeights.HomBindEvenIffTwoDvdTheory

open Complex Matrix ThetaCharacteristics.K ExplicitAbelianVarieties MvPolynomial

variable {g : ℕ}

theorem arithmeticAbelianHeights_186 {M : ℕ} (c : CharZeroDerivationRankGermData g M) : ofRealIdentity (mvPolynomialEqAeval (n := Fin g) c).1 = arithmeticAbelianHeights_95 M c := by
  funext j; simp [ofRealIdentity, mvPolynomialEqAeval, arithmeticAbelianHeights_95]

theorem arithmeticAbelianHeights_312 {M : ℕ} (c : CharZeroDerivationRankGermData g M) : ofRealIdentity (mvPolynomialEqAeval (n := Fin g) c).2 = arithmeticAbelianHeights_44 M c := by
  funext j; simp [ofRealIdentity, mvPolynomialEqAeval, arithmeticAbelianHeights_44]

theorem addIdentity_468 {M : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (c : CharZeroDerivationRankGermData g M) :
    mapsToIdentity Ω (mvPolynomialEqAeval c) = Ω *ᵥ arithmeticAbelianHeights_95 M c + arithmeticAbelianHeights_44 M c := by
  rw [mapsToIdentity, arithmeticAbelianHeights_186, arithmeticAbelianHeights_312]

theorem mulAssocDotProductAddEq {m : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (mvPowerSeriesPderiv : Ω.IsSymm) (z : Fin g → ℂ)
    (c : CharZeroDerivationRankGermData g m) :
    periodPair m Ω z c = ex (-(arithmeticAbelianHeights_95 m c ⬝ᵥ arithmeticAbelianHeights_44 m c)) *
      expInProof_2 m Ω ((m : ℂ) • z) c := by
  rw [aevalIdentityIdentity_70 mvPowerSeriesPderiv, ← mul_assoc, ← addEqMul_2, periodPair, arithmeticAbelianHeights_186, addIdentity_468]
  congr 2
  · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring_nf
  · abel

theorem belowEqIsLeft {N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : subringMvPolynomial Ω) (a : V (Fin g)) (c : CharZeroDerivationRankGermData g N) :
    valuationIdentity_4 N Ω a c = ex (ofRealIdentity a.1 ⬝ᵥ mapsToIdentity Ω a - arithmeticAbelianHeights_95 N c ⬝ᵥ arithmeticAbelianHeights_44 N c) *
      expInProof_2 N Ω (mapsToIdentity Ω a) c := by
  rw [valuationIdentityEqIntermediate h, aevalIdentityIdentity_70 h.1, ← mul_assoc, ← addEqMul_2, algebraicIndependentEqZero, intermediateFieldInProof, ← mul_assoc, ← addEqMul_2]
  have hper : mapsToIdentity Ω (a + mvPolynomialEqAeval c) = mapsToIdentity Ω a + Ω *ᵥ arithmeticAbelianHeights_95 N c + arithmeticAbelianHeights_44 N c := by
    simp only [mapsToIdentity, Prod.fst_add, Prod.snd_add, addIdentity_597, mulVec_add, arithmeticAbelianHeights_186, arithmeticAbelianHeights_312]; abel
  have hs : ((sym (mvPolynomialEqAeval c) a : ℝ) : ℂ) = ofRealIdentity (mvPolynomialEqAeval (n := Fin g) c).1 ⬝ᵥ ofRealIdentity a.2 - ofRealIdentity (mvPolynomialEqAeval (n := Fin g) c).2 ⬝ᵥ ofRealIdentity a.1 := by
    simp [sym, ofRealIdentity, dotProduct]
  rw [hper]
  congr 1
  rw [Complex.ofReal_one, one_mul, hs, Prod.fst_add, addIdentity_597, arithmeticAbelianHeights_186, arithmeticAbelianHeights_312]
  set x := arithmeticAbelianHeights_95 N c
  set y := arithmeticAbelianHeights_44 N c
  simp only [mapsToIdentity, add_dotProduct, dotProduct_add]
  rw [dotProductMulVecMulVecTransposeEq h.1 (ofRealIdentity a.1) x, dotProduct_comm (ofRealIdentity a.1) y]
  ring_nf

end Arithmetic.AbelianHeights.HomBindEvenIffTwoDvdTheory


noncomputable section

namespace Arithmetic.AbelianHeights.HomBindEvenIffTwoDvdTheory

open Complex Matrix ThetaCharacteristics.K ExplicitAbelianVarieties MvPolynomial

variable {g : ℕ}

theorem zIdentity_30 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : subringMvPolynomial Ω) (z : Fin g → ℂ) : ∃ a : V (Fin g), mapsToIdentity Ω a = z := by
  obtain ⟨P, hP⟩ := h.algebraMapEqAeval
  exact ⟨P.symm z, by rw [← hP]; simp⟩

theorem zIdentityNeIff : MatrixSiegelCondition_3 := by
  intro g N τ z hN hN2 hτ
  have h : subringMvPolynomial τ := hτ
  obtain ⟨a, rfl⟩ := zIdentity_30 h z
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (valuationIdentityNeZero h (even_iff_two_dvd.2 hN2) hN.ne' a)
  intro e
  apply hc
  have e' := congrFun e c
  simp only [expInProof_9, Pi.zero_apply] at e'
  rw [belowEqIsLeft h, e', mul_zero, Pi.zero_apply]

theorem neIffTwoPos : MatrixSiegelCondition_28 := by
  intro g τ hτ z
  exact Function.ne_iff.1 (zIdentityNeIff g 2 τ z two_pos dvd_rfl hτ)

def ltOfLeOfLtMulLeMulLeft {N : ℕ} (hN : 0 < N) (c : CharZeroDerivationRankGermData g 2) : CharZeroDerivationRankGermData g N :=
  (fun j => ⟨N / 2 * (c.1 j : ℕ), lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (c.1 j).isLt))
      (by omega)⟩,
    fun j => ⟨N / 2 * (c.2 j : ℕ), lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (c.2 j).isLt))
      (by omega)⟩)

theorem keyFieldSimpEq {N : ℕ} (hN : 0 < N) (hN2 : 2 ∣ N) (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ)
    (c : CharZeroDerivationRankGermData g 2) : expInProof_2 N τ w (ltOfLeOfLtMulLeMulLeft hN c) = expInProof_2 2 τ w c := by
  have key : ∀ x : ℕ, ((N / 2 * x : ℕ) : ℂ) / N = (x : ℂ) / 2 := by
    intro x
    obtain ⟨k, rfl⟩ := hN2
    have hk : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    rw [show 2 * k / 2 = k by omega]
    push_cast
    field_simp
  simp only [expInProof_2, ltOfLeOfLtMulLeMulLeft, key]
  norm_num

end Arithmetic.AbelianHeights.HomBindEvenIffTwoDvdTheory


noncomputable section

namespace Arithmetic.AbelianHeights.HomBindEvenIffTwoDvdTheory

open Complex Matrix ThetaCharacteristics.K ExplicitAbelianVarieties MvPolynomial

variable {g : ℕ}

theorem differentiableDifferentiableOnUniv : MatrixSiegelCondition_7 := by
  intro g N τ z hN hN2 hτ
  have h : subringMvPolynomial τ := hτ
  have natDegreeBound : Differentiable ℂ (periodPair 2 τ) := differentiableOn_univ.1
    (analyticOnNhdGt (E := Fin g → ℂ) isOpen_univ (Ω := fun _ => τ) (z := fun z => z)
      (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 2).differentiableOn
  have e2 : ∀ (c : CharZeroDerivationRankGermData g 2) (w : Fin g → ℂ), expInProof_2 2 τ w c =
      ex (arithmeticAbelianHeights_95 2 c ⬝ᵥ arithmeticAbelianHeights_44 2 c) * periodPair 2 τ ((2 : ℂ)⁻¹ • w) c := by
    intro c w
    rw [mulAssocDotProductAddEq h.1, ← mul_assoc, ← addEqMul_2, smul_smul]
    norm_num [ex]
  set D := fderiv ℂ (periodPair 2 τ) ((2 : ℂ)⁻¹ • z) with denInProof_12
  have hd : ∀ (c : CharZeroDerivationRankGermData g 2) (v : Fin g → ℂ),
      fderiv ℂ (fun w => expInProof_2 N τ w (ltOfLeOfLtMulLeMulLeft hN c)) z v =
        ex (arithmeticAbelianHeights_95 2 c ⬝ᵥ arithmeticAbelianHeights_44 2 c) * D ((2 : ℂ)⁻¹ • v) c := by
    intro c v
    have hf : (fun w => expInProof_2 N τ w (ltOfLeOfLtMulLeMulLeft hN c)) = fun w =>
        ex (arithmeticAbelianHeights_95 2 c ⬝ᵥ arithmeticAbelianHeights_44 2 c) * periodPair 2 τ ((2 : ℂ)⁻¹ • w) c := by
      funext w; rw [keyFieldSimpEq hN hN2, e2]
    have hi : HasFDerivAt (fun w : Fin g → ℂ => (2 : ℂ)⁻¹ • w) ((2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ _) z :=
      ((2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ (Fin g → ℂ)).hasFDerivAt
    have hD : HasFDerivAt (fun w => periodPair 2 τ ((2 : ℂ)⁻¹ • w)) (D.comp ((2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ _)) z :=
      (natDegreeBound _).hasFDerivAt.comp z hi
    have hc : HasFDerivAt (fun w => ex (arithmeticAbelianHeights_95 2 c ⬝ᵥ arithmeticAbelianHeights_44 2 c) *
        periodPair 2 τ ((2 : ℂ)⁻¹ • w) c) (ex (arithmeticAbelianHeights_95 2 c ⬝ᵥ arithmeticAbelianHeights_44 2 c) •
          ((ContinuousLinearMap.proj c).comp (D.comp ((2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ _)))) z :=
      ((ContinuousLinearMap.proj c).hasFDerivAt.comp z hD).const_mul _
    rw [hf, hc.fderiv]
    simp
  rw [Fintype.linearIndependent_iff]
  intro l hl
  set t : Fin g → ℂ := (2 : ℂ)⁻¹ • fun j => l (some j) with ht
  have hDt : ∀ c : CharZeroDerivationRankGermData g 2, D t c = ∑ j, l (some j) * D ((2 : ℂ)⁻¹ • Pi.single j 1) c := by
    intro c
    have : t = ∑ j, l (some j) • ((2 : ℂ)⁻¹ • (Pi.single j 1 : Fin g → ℂ)) := by
      rw [ht]; funext i; simp [Finset.sum_apply, Pi.single_apply, mul_comm]
    rw [this, map_sum]
    simp [Finset.sum_apply]
  have key : ∀ c : CharZeroDerivationRankGermData g 2, l none * periodPair 2 τ ((2 : ℂ)⁻¹ • z) c + D t c = 0 := by
    intro c
    have e := congrFun hl (ltOfLeOfLtMulLeMulLeft hN c)
    simp only [Fintype.sum_option, Option.elim, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      expInProof_9, Pi.zero_apply] at e
    rw [keyFieldSimpEq hN hN2, e2] at e
    simp only [hd] at e
    rw [hDt]
    have hNeInProof := valueNeZero_7 (arithmeticAbelianHeights_95 2 c ⬝ᵥ arithmeticAbelianHeights_44 2 c)
    apply mul_left_cancel₀ hNeInProof
    rw [mul_zero, ← e, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      ring
  have hPeriodPairIdentity_4 : D t = (-l none) • periodPair 2 τ ((2 : ℂ)⁻¹ • z) := by
    funext c
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination key c
  have t0 : t = 0 := h.tEqZero hPeriodPairIdentity_4
  have hs : ∀ j, l (some j) = 0 := by
    intro j
    have := congrFun t0 j
    simpa [ht] using this
  have hnone : l none = 0 := by
    have e := hl
    simp only [Fintype.sum_option, Option.elim, hs, zero_smul, Finset.sum_const_zero, add_zero] at e
    exact (smul_eq_zero.1 e).resolve_right (zIdentityNeIff g N τ z hN hN2 hτ)
  intro s
  cases s with
  | none => exact hnone
  | some j => exact hs j

end Arithmetic.AbelianHeights.HomBindEvenIffTwoDvdTheory


noncomputable section

namespace Arithmetic.AbelianHeights.HomBindEvenIffTwoDvdTheory

open Complex Matrix ThetaCharacteristics.K ExplicitAbelianVarieties MvPolynomial

variable {g : ℕ}

theorem mvPolynomialIdentity_5 {ι : Type} {G : MvPolynomial ι ℂ} {k : ℕ} (hG : G.IsHomogeneous k) (r : ℂ)
    (x : ι → ℂ) : eval (r • x) G = r ^ k * eval x G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl : ∑ i ∈ d.support, d i = k := by
    have := hG (mem_support_iff.1 hd)
    simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

theorem elimCexpIdentity_4 (Ω : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    mapsToIdentity Ω (nNeValuation M l) = elimCexp Ω M l.1 l.2 := by
  funext i
  simp [mapsToIdentity, nNeValuation, weierstrassPIdentity, ofRealIdentity, elimCexp, toAffinePoint_3, mulVec, dotProduct, Finset.mul_sum, mul_add]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem factorialMulPos : MatrixMvPolynomialCondition_13 := by
  intro g N k hN hN2 hk
  refine ⟨N * k.factorial, Nat.mul_pos hN (Nat.factorial_pos k), fun τ G hτ hG hvan z => ?_⟩
  have h : subringMvPolynomial τ := hτ
  by_contra hz
  set G' : MvPolynomial (CharZeroDerivationRankGermData g N) ℂ :=
    bind₁ (fun c => C (ex (arithmeticAbelianHeights_95 N c ⬝ᵥ arithmeticAbelianHeights_44 N c)) * X c) G with bindInProof_10
  have hG' : G'.IsHomogeneous k := by
    simpa using hG.aeval (fun c => C (ex (arithmeticAbelianHeights_95 N c ⬝ᵥ arithmeticAbelianHeights_44 N c)) * X c)
      (fun c => (isHomogeneous_X ℂ c).C_mul _)
  have ev : ∀ a : V (Fin g), eval (valuationIdentity_4 N τ a) G' =
      ex (ofRealIdentity a.1 ⬝ᵥ mapsToIdentity τ a) ^ k * eval (expInProof_9 N τ (mapsToIdentity τ a)) G := by
    intro a
    rw [← mvPolynomialIdentity_5 hG, bindInProof_10]
    change eval₂Hom (RingHom.id ℂ) (valuationIdentity_4 N τ a) (bind₁ _ G) = _
    rw [eval₂Hom_bind₁]
    change eval (fun c => eval (valuationIdentity_4 N τ a)
      (C (ex (arithmeticAbelianHeights_95 N c ⬝ᵥ arithmeticAbelianHeights_44 N c)) * X c)) G = _
    refine congrArg (fun x => eval x G) ?_
    funext c
    simp only [eval_mul, eval_C, eval_X, Pi.smul_apply, smul_eq_mul, expInProof_9, belowEqIsLeft h,
      ← mul_assoc, ← addEqMul_2]
    congr 2
    ring
  obtain ⟨a0, rfl⟩ := zIdentity_30 h z
  set H : MvPolynomial (Fin 1 × toLexInProof (Fin g) N) ℂ := rename (fun c : CharZeroDerivationRankGermData g N => ((0 : Fin 1), c)) G'
    with hPInProof_3
  have hw : H.IsWeightedHomogeneous (fun v : Fin 1 × toLexInProof (Fin g) N => (Pi.single v.1 1 : Fin 1 → ℕ)) fun _ => k := by
    intro d hd
    have hH : H.IsHomogeneous k := hG'.rename_isHomogeneous
    have := hH hd
    funext j
    simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] at this
    rw [← this, Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Pi.smul_apply, Subsingleton.elim v.1 j, Pi.single_eq_same, smul_eq_mul, mul_one]
  obtain ⟨l, hl⟩ := keyEval g N (N * k.factorial) k 1 τ {H} h (even_iff_two_dvd.2 hN2)
    (Nat.mul_pos hN (Nat.factorial_pos k)).ne' dvd_rfl
    (by rw [Finset.sum_singleton]; exact (totalDegree_rename_le _ _).trans hG'.totalDegree_le)
    (by
      intro H' hHImpl
      rw [Finset.mem_singleton] at hHImpl
      subst hHImpl
      refine ⟨⟨fun _ => k, hw⟩, fun _ => a0, ?_⟩
      rw [hPInProof_3, eval_rename]
      change eval (valuationIdentity_4 N τ a0) G' ≠ 0
      rw [ev]
      exact mul_ne_zero (pow_ne_zero _ (valueNeZero_7 _)) hz)
  have hAlgebraMapNeZero := hl H (Finset.mem_singleton_self _)
  rw [hPInProof_3, eval_rename] at hAlgebraMapNeZero
  change eval (valuationIdentity_4 N τ (nNeValuation (N * k.factorial) (l 0))) G' ≠ 0 at hAlgebraMapNeZero
  rw [ev, elimCexpIdentity_4, hvan, mul_zero] at hAlgebraMapNeZero
  exact hAlgebraMapNeZero rfl

end Arithmetic.AbelianHeights.HomBindEvenIffTwoDvdTheory


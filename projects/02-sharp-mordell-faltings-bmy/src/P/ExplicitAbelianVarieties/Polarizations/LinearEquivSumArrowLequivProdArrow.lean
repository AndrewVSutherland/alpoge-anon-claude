import P.ExplicitAbelianVarieties.GoodReduction.LogHeightLeCard
import P.ExplicitAbelianVarieties.Polarizations.MatrixAddSubgroupCondition

section

open ExplicitBounds.DimCondition ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

variable {g h : ℕ}

def MatrixCondition_14 (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin h) (Fin h) ℂ) (k : ℕ) : Prop :=
  ∃ r ≤ k, ∃ (A : Fin r → Matrix (Fin h) (Fin g) ℂ) (Φ : Fin r →
    Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ),
    (∀ i, A i * matrixInProof_84 Ω = matrixInProof_84 W * (Φ i).map ((↑) : ℤ → ℂ)) ∧
      ∑ i, (Φ i)ᵀ * J (Fin h) ℤ * Φ i = k ^ 2 • J (Fin g) ℤ

end ExplicitAbelianVarieties

end

section

open ExplicitBounds ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

variable {g h k M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ}

noncomputable def linearEquivSumArrowLequivProdArrow (Φ : Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ) :
    FinInProof (Fin g) →ₗ[ℝ] FinInProof (Fin h) :=
  (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).toLinearMap ∘ₗ (Φ.map ((↑) : ℤ → ℝ)).mulVecLin ∘ₗ
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).symm.toLinearMap

variable (Φ : Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ)

private theorem elimInProof_112 (a : FinInProof (Fin g)) :
    Sum.elim (linearEquivSumArrowLequivProdArrow Φ a).1 (linearEquivSumArrowLequivProdArrow Φ a).2 = Φ.map ((↑) : ℤ → ℝ) *ᵥ Sum.elim a.1 a.2 := by
  ext (i | i) <;> rfl

private theorem existsElimInl_4 (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ l', linearEquivSumArrowLequivProdArrow Φ (explicitBounds_2 l) = explicitBounds_2 l' := by
  refine ⟨(fun i => (Φ *ᵥ Sum.elim l.1 l.2) (.inl i), fun i => (Φ *ᵥ Sum.elim l.1 l.2) (.inr i)),
    ?_⟩
  ext i
  · exact (congrFun (elimInProof_112 Φ _) (.inl i)).trans (by simp [explicitBounds_2, mulVec, dotProduct])
  · exact (congrFun (elimInProof_112 Φ _) (.inr i)).trans (by simp [explicitBounds_2, mulVec, dotProduct])

private theorem matrixMatrixEq_6 {A : Matrix (Fin h) (Fin g) ℂ}
    (e : A * matrixInProof_84 Ω = matrixInProof_84 W * Φ.map ((↑) : ℤ → ℂ))
    (a : FinInProof (Fin g)) : explicitBounds_3 W (linearEquivSumArrowLequivProdArrow Φ a) = A *ᵥ explicitBounds_3 Ω a := by
  have p {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (a : FinInProof (Fin n)) :
      explicitBounds_3 X a = matrixInProof_84 X *ᵥ explicitBounds_5 (Sum.elim a.1 a.2) := by
    rw [fromCols_mulVec, one_mulVec]
    rfl
  rw [p, p, mulVec_mulVec, e, elimInProof_112, ← mulVec_mulVec]
  congr 1
  ext i
  simp [explicitBounds_5, mulVec, dotProduct, -Fintype.sum_sum_type]

theorem elimIdentity_120 (a b : FinInProof (Fin g)) :
    explicitBounds a b = -(Sum.elim a.1 a.2 ⬝ᵥ (J (Fin g) ℤ).map ((↑) : ℤ →
      ℝ) *ᵥ Sum.elim b.1 b.2) := by
  have : (J (Fin g) ℤ).map ((↑) : ℤ → ℝ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [this, J, fromBlocks_mulVec]
  simp [explicitBounds, neg_mulVec, sub_eq_neg_add]

private theorem sumEqPow_13 {r : ℕ} {Φ : Fin r →
    Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ}
    (e : ∑ i, (Φ i)ᵀ * J (Fin h) ℤ * Φ i = k ^ 2 • J (Fin g) ℤ) (a b : FinInProof (Fin g)) :
    ∑ i, explicitBounds (linearEquivSumArrowLequivProdArrow (Φ i) a) (linearEquivSumArrowLequivProdArrow (Φ i) b) = k ^ 2 * explicitBounds a b := by
  have m {α β γ : Type} [Fintype β] (X : Matrix α β ℤ) (Y : Matrix β γ ℤ) :
      (X * Y).map ((↑) : ℤ → ℝ) = X.map ((↑) : ℤ → ℝ) * Y.map ((↑) : ℤ → ℝ) :=
    Matrix.map_mul (f := Int.castRingHom ℝ)
  have e' := congrArg (Int.castRingHom ℝ).mapMatrix e
  rw [map_sum, map_nsmul] at e'
  replace e' : ∑ i, ((Φ i)ᵀ * J (Fin h) ℤ * Φ i).map ((↑) : ℤ → ℝ) = k ^ 2 • (J (Fin g) ℤ).map
    ((↑) : ℤ → ℝ) := e'
  rw [elimIdentity_120, mul_neg, ← Nat.cast_pow, ← nsmul_eq_mul, ← dotProduct_smul, ← smul_mulVec,
    ← e', sum_mulVec,
    dotProduct_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [elimIdentity_120, elimInProof_112, elimInProof_112, m, m, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec _ ((Φ i)ᵀ.map _),
    transpose_map, vecMul_transpose]

theorem MatrixCondition_14.isOfFinOrderEqSum (s : MatrixCondition_14 Ω W k) (k₀ : k ≠ 0) (M₀ : M ≠ 0)
    (mvPowerSeriesPderiv : IsSymmPosDefCondition Ω) (hW : IsSymmPosDefCondition W) :
    ∃ r ≤ k, ∃ c : ℂ, c ≠ 0 ∧ ∀ b, ∃ (u : FactorialCarrier (Fin g) (2 * k) → ℂ) (s : _ → Fin r →
      FactorialCarrier (Fin h) (2 * M * k * k)),
      (∀ d, IsOfFinOrder (u d)) ∧ c * intermediateFieldInProof_3 M Ω b = ∑ d, u d * ∏ i,
        intermediateFieldInProof_3 (2 * M * k * k) W (s d i) := by
  obtain ⟨r, hr, A, Φ, hA, hΦ⟩ := s
  have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have M₁ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  have := NeZero.mk (mul_ne_zero two_ne_zero k₀)
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 (valuationIdentityNeZero hW even_two two_ne_zero 0)
  rw [valuationIdentityIdentity_8 hW] at hβ
  let T (i) := (k : ℝ)⁻¹ • linearEquivSumArrowLequivProdArrow (Φ i)
  have form (a b) : ∑ i, 1 * explicitBounds (T i a) (T i b) = 1 * explicitBounds a b := by
    simp only [T, LinearMap.smul_apply, explicitBoundsIdentity, explicitBoundsIdentity_2,
      ← Finset.mul_sum, sumEqPow_13 hΦ]
    field_simp
  have differentiableAtGtTop := DifferentiableExpCondition.inlMemInr mvPowerSeriesPderiv (fun _ => hW) (fun _ =>
    hW.isOpenUnivDifferentiableOnConst.expDifferentiable hW (explicitBounds_4 β)) T (fun i =>
      ((k : ℝ)⁻¹ : ℝ) • A i)
    (fun i a => by
      rw [LinearMap.smul_apply, smulFstSmulSndEq_2, matrixMatrixEq_6 _ (hA i),
        smul_mulVec]; rfl) form
  choose c hc using submoduleEqExpDifferentiable (m := 2 * k) mvPowerSeriesPderiv (even_two_mul k) differentiableAtGtTop fun l =>
    funext fun x => by
    obtain ⟨w, hw⟩ := existsValuationIntegerSmulInvSmul β
    have shift (i) :
      expDifferentiable 1 (explicitBounds_4 β) (expInProof_6 W)
      (T i (x + ((2 * k : ℕ) : ℝ) • explicitBounds_2 l)) =
        expInProof_3 (-(1 * explicitBounds (T i (((2 * k : ℕ) : ℝ) • explicitBounds_2 l)) (T i x) : ℝ)) *
          expDifferentiable 1 (explicitBounds_4 β) (expInProof_6 W) (T i x) := by
      obtain ⟨l', e⟩ := existsElimInl_4 (Φ i) l
      have : T i (((2 * k : ℕ) : ℝ) • explicitBounds_2 l) = explicitBounds_2 ((2 : ℤ) • l') := by
        rw [map_smul, LinearMap.smul_apply, e, smul_smul, explicitBoundsEq]
        congr 1
        push_cast
        field_simp
      rw [map_add, this, expDifferentiableEqExp hW, ← expEqPow,
        ← expIdentity_4, ← expIdentity_4, ← explicitBoundsIdentity,
        show (2 : ℝ) • explicitBounds_4 β = explicitBounds_2 w from hw,
          subIdentity_5, one_mul]
      congr 1
      refine expIdentity_9 (2 * (l'.1 ⬝ᵥ l'.2) + (w.1 ⬝ᵥ l'.2 - w.2 ⬝ᵥ l'.1)) ?_
      simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      push_cast
      ring
    rw [expDifferentiable, Finset.prod_congr rfl fun i _ => shift i, Finset.prod_mul_distrib,
      ← expIdentity_31, ← mul_assoc, ← expIdentity_4,
      Finset.sum_neg_distrib, ← Complex.ofReal_sum, form, Complex.ofReal_mul, add_neg_cancel,
        expEqOne, one_mul]
  obtain ⟨e, he⟩ : ∃ e, c e ≠ 0 := by
    by_contra! z
    have := congrFun (submoduleEqCard (m := 2 * k) (F := fun a => ∏ i,
      expDifferentiable 1 (explicitBounds_4 β) (expInProof_6 W) (T i a))) 0
    simp only [hc, z, zero_smul, Finset.sum_const_zero, Pi.zero_apply, Pi.smul_apply, map_zero,
      smul_eq_mul] at this
    exact mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      (Finset.prod_ne_zero_iff.2 fun _ _ => hβ) this.symm
  refine ⟨r, hr, c e, he, fun b => ?_⟩
  have value (d : FactorialCarrier (Fin g) (2 * k)) (i) :
    ∃ (u : ℂ) (s : FactorialCarrier (Fin h) (2 * M * k * k)), IsOfFinOrder u ∧
      expDifferentiable 1 (explicitBounds_4 β) (expInProof_6 W)
        (T i (explicitBounds_4 b - explicitBounds_4 e + explicitBounds_2 (valuationInteger d))) = u *
        intermediateFieldInProof_3 (2 * M * k * k) W s := by
    obtain ⟨l, q⟩ :=
      existsElimInl_4 (Φ i) ((2 * k : ℤ) • valuationInteger b + (-M : ℤ) • valuationInteger e +
      (2 * M * k : ℤ) • valuationInteger d)
    convert isOfFinOrderEqIntermediateField_3 hW (M := 2 * M * k * k) (by positivity) ⟨M * k * k, by
      ring⟩ l β
    rw [nNeValuation, ← q, LinearMap.smul_apply, ← map_smul, ← map_smul, addIdentity_14,
      addIdentity_14, explicitBoundsEq, explicitBoundsEq, explicitBoundsEq,
      valuationIntegerIdentity, valuationIntegerIdentity]
    congr 1
    push_cast
    match_scalars <;> field_simp
  choose u s hu value using value
  have rat : ExplicitBoundsCondition_3 (explicitBounds_4 b - explicitBounds_4 e) := by
    simpa [sub_eq_add_neg] using mulNeZero (oneNeZeroElim b)
      (smulComm (oneNeZeroElim e) (-1))
  refine ⟨_, s, fun d =>
    (isOfFinOrderExp_2 (oneNeZeroElim e) rat (-1)).mul
    ((isOfFinOrderExp_2 (oneNeZeroElim e)
      (oneNeZeroInProof (valuationInteger d)) (-2)).mul
      ((isOfFinOrderExp ((valuationInteger d).1 ⬝ᵥ (valuationInteger d).2 : ℤ)).mul
      ((isOfFinOrderExp_2 (oneNeZeroInProof (valuationInteger d)) rat 1).mul
        (Finset.prod_induction (s := Finset.univ) (u d) _ (fun _ _ => .mul) .one fun i _ =>
          hu d i)))), ?_⟩
  have q := congrFun (hc e) (explicitBounds_4 b - explicitBounds_4 e)
  simp only [submoduleInProof_135, expExpDifferentiable, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    ThetaFunctions.expDifferentiable.eq_1 1 (explicitBounds_2 _),
    ThetaFunctions.expDifferentiable.eq_1 1 (explicitBounds_4 e), value,
    sub_add_cancel, Finset.prod_mul_distrib] at q
  simp only [mul_assoc, ← Finset.mul_sum]
  push_cast at q ⊢
  rw [q, mul_left_comm, ← mul_assoc (expInProof_3 _), ← expIdentity_4, neg_mul, neg_add_cancel, expEqOne,
    one_mul, intermediateFieldInProof_3]

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Module Height

theorem intermediateFieldNeZero_4 {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : IsSymmPosDefCondition Ω) (hM : Even M)
    (M₀ : M ≠ 0) :
    intermediateFieldInProof_3 M Ω ≠ 0 := fun e => valuationIdentityNeZero h hM M₀ 0 (funext fun b => by
  rw [valuationIdentityIdentity_8 h, expDifferentiable, zero_add, show expInProof_6 _ _ = 0 from congrFun e b,
    mul_zero, Pi.zero_apply])

theorem logHeightBound_5 :
    ∃ H : ℕ → ℕ, Computable H ∧ ∀ (g h k M n : ℕ) (L : Type) [Field L] [NumberField L]
    (z : MatrixRootIntermediateFieldData g M L) (W : Matrix (Fin h) (Fin h) ℂ), g + h + k + M ≤ n → k ≠ 0 → M ≠ 0 →
      finrank ℚ L ≤ n → IsSymmPosDefCondition W →
      NumberFieldExpCondition_3 n W → MatrixCondition_14 z.Ω W k → logHeight z.y ≤ H n := by
  refine ⟨fun n => n * ((2 * n) ^ n * (2 * n) ^ n + n * (2 ^ n * 2 ^ n + n)), by fun_prop, ?_⟩
  rintro g h k M n L _ _ z W hn k₀ hM hL hW ⟨L', _, i', w, κ, e, -, hw⟩ s
  obtain ⟨r, hr, c, c₀, hc⟩ := s.isOfFinOrderEqSum k₀ hM z.pNeEval hW
  obtain ⟨μ, μ₀, hμ⟩ := z.addSubgroupInProof_4
  have M₀ : 2 * M * k * k ≠ 0 := by positivity
  have two : 2 ∣ 2 * M * k * k := ⟨M * k * k, by ring⟩
  have ne : κ • (i' ∘ w) ≠ 0 := fun q => intermediateFieldNeZero_4 hW (M := 8) (by decide) (by
    decide) (funext fun b => by
    rw [intermediateFieldEqExp hW, e, q, Pi.zero_apply, mul_zero])
  have infinitePlaceInProof := left_ne_zero_of_smul ne
  have := NeZero.mk (mul_ne_zero two_ne_zero k₀)
  have key := logHeightLeCard (δ := FactorialCarrier (Fin h) 2) (ε := FactorialCarrier (Fin g)
    (2 * k)) z.i i' (y := z.y) (w := w)
    (fun q => ne (by ext; simp [q])) (θ := κ⁻¹ • intermediateFieldInProof_3 (2 * M * k * k) W)
    (smul_ne_zero (inv_ne_zero infinitePlaceInProof) (intermediateFieldNeZero_4 hW (even_iff_two_dvd.2 two) M₀)) (m := 2 ^ h)
      (n := r)
    (by positivity) (c := κ⁻¹ ^ r * (c * μ)) (by positivity) (fun b => by
      obtain ⟨u, s, t, hu, q⟩ := isOfFinOrderEqIntermediateField hW M₀ two b
      refine ⟨u, s, t, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, e, Function.comp_apply] at q ⊢
      rw [mul_pow, mul_left_comm, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by field_simp) fun b => by
      obtain ⟨u, s, hu, q⟩ := hc b
      refine ⟨u, s, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, hμ, Function.comp_apply, Finset.prod_mul_distrib,
        Finset.prod_const,
        Finset.card_univ, Fintype.card_fin] at q ⊢
      rw [mul_assoc, mul_assoc, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => mul_left_comm ..
  have low : logHeight w / finrank ℚ L' ≤ n :=
    (div_le_self (logHeight_nonneg w) (Nat.one_le_cast.2 finrank_pos)).trans
      ((Real.log_le_self (mulHeight_pos w).le).trans hw)
  have card (a m b : ℕ) (ha : a ≤ n) (hm : m ≤ b) (hb : 0 < b) :
    Fintype.card (FactorialCarrier (Fin a) m) ≤ b ^ n * b ^ n := by
    have := (Nat.pow_le_pow_left hm a).trans (Nat.pow_le_pow_right hb ha)
    simpa using Nat.mul_le_mul this this
  have := logHeight_nonneg w
  rw [div_le_iff₀' (Nat.cast_pos.2 finrank_pos)] at key
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul n, Nat.cast_add]
  refine key.trans ?_
  gcongr
  exacts [card _ _ _ (by omega) (by omega) (by omega), by
    omega, card _ _ _ (by omega) le_rfl two_pos]

end ExplicitAbelianVarieties

end

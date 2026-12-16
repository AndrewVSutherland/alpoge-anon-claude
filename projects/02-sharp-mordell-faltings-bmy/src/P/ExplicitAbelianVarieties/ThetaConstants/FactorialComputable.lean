import P.ExplicitAbelianVarieties.ThetaConstants.CardElim
import P.ExplicitAbelianVarieties.ThetaConstants.MvPolynomialValuation

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

open NumberField Height Module QExpansionSystems

variable {g N M : ℕ}

theorem intermediateFieldInProof_52 (hP : MatrixIntermediateFieldCondition_5) (hC : MatrixIntermediateFieldCondition_8) (hM : M ≠ 0) (h₄ : 4 ∣ M)
    {c : ℕ} (h : ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (Ω : Matrix (Fin g) (Fin g) ℂ)
      l χ u w (α β : ℂ),
      IsSymmPosDefCondition Ω → PhaseCondition χ → α ≠ 0 →
        finsuppMembership N M (nNeValuation M l) χ (elimInProof_18 Ω) ∘ .inr ∘ .inl = α • (i ∘ u) →
      finsuppMembership N M (nNeValuation M l) χ (elimInProof_18 Ω) ∘ .inr ∘ .inr = β • (i ∘ w) →
        logHeight u ≤ logHeight w + c * finrank ℚ L) :
    NumberFieldTangentCondition g N M c := by
  rintro L _ _ z l w ⟨μ, -, hw⟩
  obtain ⟨κ, padicAlgCl_21, hy⟩ := z.addSubgroupInProof_4
  obtain ⟨χ, m, n⟩ := intermediateFieldNeZero hP hC hM h₄ z.pNeEval
  have polynomialMvPolynomial (b) : expInProof_6 z.Ω (explicitBounds_4 b) = κ * z.i (z.y b) := congrFun hy b
  have jt (b) : elimInProof_18 z.Ω (explicitBounds_4 b) none = κ * z.i (z.y b) :=
    (hP g _ z.pNeEval _).1.trans (polynomialMvPolynomial b)
  have ne (c) : z.y (χ c) ≠ 0 := fun o => n c (by rw [polynomialMvPolynomial, o, map_zero, mul_zero])
  have D0Impl : phaseInProof_4 g ≠ 0 := by
    unfold phaseInProof_4
    positivity
  have k := h L z.i z.Ω l χ (z.y ^ ((g + 2) * phaseInProof_4 g + 1)) (fun x =>
    (w ^ phaseInProof_4 g) x.1 * z.y x.2)
    ((∏ c, expInProof_6 z.Ω (explicitBounds_4 (χ c))) ^ 4 * κ ^ ((g + 2) * phaseInProof_4 g + 1))
      ((M ^ g * μ) ^ phaseInProof_4 g * κ) z.pNeEval m
    (mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun c _ => n c)) (pow_ne_zero _ padicAlgCl_21))
    (funext fun b => by simp [finsuppMembership, jt, polynomialMvPolynomial, mul_pow, mul_assoc]) (funext fun ⟨I, b⟩ => by
      change (M ^ g * tangentImpl N z.Ω (nNeValuation M l) I) ^ phaseInProof_4 g * elimInProof_18 z.Ω
        (explicitBounds_4 b) none = _
      simp only [hw, jt, Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, Pi.pow_apply,
        map_pow, mul_pow]
      ring)
  have y0Impl := logHeight_nonneg z.y
  have u : logHeight (fun x : _ × _ => (w ^ phaseInProof_4 g) x.1 * z.y x.2) ≤ phaseInProof_4 g * logHeight w +
    logHeight z.y := by
    rw [← logHeight_pow]
    rcases eq_or_ne (w ^ phaseInProof_4 g) 0 with o | o
    · rw [o]
      simpa [← Pi.zero_def] using y0Impl
    · exact (logHeight_fun_mul_eq o (Function.ne_iff.2 ⟨_, ne (0, 0)⟩)).le
  have D1 : (1 : ℝ) ≤ phaseInProof_4 g := Nat.one_le_cast.2 D0Impl.bot_lt
  rw [logHeight_pow] at k
  push_cast at k
  refine le_of_mul_le_mul_left ?_ (one_pos.trans_le D1)
  nlinarith [mul_le_mul_of_nonneg_right D1 (by positivity : (0 : ℝ) ≤ c * finrank ℚ L)]

theorem computableGtFactorial_5 {α : Type} [Primcodable α] {g M R : α →
    ℕ} (hg : Computable g) (hM : Computable M)
    (hR : Computable R) : Computable fun x => factorialInProof_20 (g x) (M x) (R x) := by
  unfold factorialInProof_20 phaseInProof_7 factorialInProof_63 factorialInProof_13 phaseInProof_5 phaseInProof_4
  fun_prop

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

open QExpansionSystems

variable {g N M : ℕ} {a : FinInProof (Fin g)} {χ : FactorialCarrier (Fin g) 2 →
    FactorialCarrier (Fin g) M} {γ : PhaseMapZeroEvenPhaseData (Fin g)}

private theorem addGtElim_2 (hP : MatrixIntermediateFieldCondition_5) (hE : MatrixElimCondition) (hM : M ≠ 0) (h₂ : Even M)
    (ha : ArithmeticActionToGrpCondition M a 0) (j : Option (Fin g)) :
      DegreeMvPowerSeriesCondition {ξ | IsSymmPosDefCondition (matrixInProof_94 M ξ)} (2 * g + 2)
      fun ξ => j.elim 1 (fun _ => (M : ℂ)) * γ.phaseInProof (matrixInProof_94 M ξ) a j := by
  obtain ⟨b, η, h₁, h₃⟩ := γ.phaseEqMul hP hM h₂ ha
  refine ((hE g M b j).mulGt_2 (isOfFinOrder_iff_pow_eq_one.2 ⟨4 * M, by
    omega, h₁⟩)).congr fun ξ hξ => ?_
  rw [h₃ _ hξ, mul_left_comm]

private theorem isOfFinOrderInProof_4 (hM : M ≠ 0) {a' : FinInProof (Fin g)} (ha : ArithmeticActionToGrpCondition M a 0)
    (ha' : ArithmeticActionToGrpCondition M a' 0) :
    IsOfFinOrder (expInProof_3 (explicitBounds a' a)) := by
  obtain ⟨l, rfl⟩ := iffSubZero.1 ha
  obtain ⟨l', rfl⟩ := iffSubZero.1 ha'
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨2 * M ^ 2, by positivity, ?_⟩
  rw [expInProof_3, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨l'.1 ⬝ᵥ l.2 - l'.2 ⬝ᵥ l.1, ?_⟩
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  simp only [explicitBounds, nNeValuation, explicitBounds_2, dotProduct, Prod.smul_fst, Prod.smul_snd,
    Pi.smul_apply, smul_eq_mul,
    mul_mul_mul_comm _ _ (M : ℝ)⁻¹, ← Finset.mul_sum]
  push_cast
  field_simp

theorem factorialGtFinsuppMembership (hP : MatrixIntermediateFieldCondition_5) (hE : MatrixElimCondition) (hM : M ≠ 0) (h₂ : Even M)
    (hN : N ∣ M)
    (ha : ArithmeticActionToGrpCondition M a 0) (i : PhaseCarrier g N M) :
      DegreeMvPowerSeriesCondition {ξ | IsSymmPosDefCondition (matrixInProof_94 M ξ)} (factorialInProof_63 g)
      fun ξ => finsuppMembership N M a χ (γ.phaseInProof (matrixInProof_94 M ξ)) i := by
  have hn : Fintype.card (Sym2 (Fin g)) ≤ (g + 1) ^ 2 := by
    rw [Sym2.card, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  have hp : ∀ {n} (b : FactorialCarrier (Fin g) n), n ∣ M → ArithmeticActionToGrpCondition M (explicitBounds_4 b) 0 :=
    fun b hn => by
    simpa using (addSubCancelLeft_2 0 b).actionInProof hM hn
  have h₀ : ∀ b : FactorialCarrier (Fin g) M,
    DegreeMvPowerSeriesCondition {ξ | IsSymmPosDefCondition (matrixInProof_94 M ξ)} (2 * g + 2) fun ξ =>
    γ.phaseInProof (matrixInProof_94 M ξ) (explicitBounds_4 b) none :=
    fun b => by simpa using addGtElim_2 hP hE hM h₂ (hp b dvd_rfl) none
  obtain ⟨e, he⟩ : ∃ e, e = (g + 2) ^ 3 := ⟨_, rfl⟩
  obtain ⟨n, hn'⟩ : ∃ n, n = Fintype.card (Sym2 (Fin g)) := ⟨_, rfl⟩
  have e₁ : (g + 1) * (2 * g + 2 + n) ≤ e := by
    rw [he, hn']
    nlinarith [Nat.mul_le_mul_left (g + 1) hn, Nat.zero_le (g ^ 2)]
  have e₂ : 2 * g + 2 + n ≤ e := le_trans (Nat.le_mul_of_pos_left _ g.succ_pos) e₁
  have e₃ : 1 ≤ 4 ^ g := Nat.one_le_pow _ _ (by norm_num)
  rcases i with b | b | ⟨I, b⟩
  · refine ((h₀ b).pow _).mono (Nat.mul_le_mul_left _ ?_)
    omega
  · refine (((DegreeMvPowerSeriesCondition.inlMemInr fun c _ => h₀ (χ c)).pow 4).mul ((h₀ b).pow _)).mono ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow,
      ← hn',
      factorialInProof_63, phaseInProof_5, phaseInProof_4, ← he, Nat.reduceMul]
    generalize 4 ^ g = k at e₃
    nlinarith [Nat.mul_le_mul_left k e₂, Nat.mul_le_mul_left (g * k) e₂, Nat.zero_le (g * k * e),
      Nat.zero_le (k * e),
      Nat.zero_le (((g + 3) * (4 * k) + 1) * (g + 1).factorial)]
  · have hd := DegreeMvPowerSeriesCondition.det (F := fun ξ => of fun i j =>
      expInProof_3 (explicitBounds (explicitBounds_4 (I i)) a) *
      (j.elim 1 (fun _ => (M : ℂ)) * γ.phaseInProof (matrixInProof_94 M ξ) (a + explicitBounds_4 (I i)) j)) fun i
        j =>
        (addGtElim_2 hP hE hM h₂ (((addSubCancelLeft_2 a (I i)).actionInProof hM hN).trans
          ha) j).mulGt_2
          (isOfFinOrderInProof_4 hM ha (hp _ hN))
    refine (((hd.pow (phaseInProof_4 g)).mul (h₀ b)).congr fun ξ _ => ?_).mono ?_
    · simp only [finsuppMembership, mul_left_comm (expInProof_3 _)]
      congr 2
      refine (det_mul_row (fun j : Option (Fin g) => j.elim 1 fun _ => (M : ℂ))
        (of fun i j => expInProof_3 (explicitBounds (explicitBounds_4 (I i)) a) * γ.phaseInProof (matrixInProof_94 M ξ)
          (a + explicitBounds_4 (I i)) j)).trans ?_
      simp [Fintype.prod_option]
    · simp only [Fintype.card_option, Fintype.card_fin, ← hn', factorialInProof_63, phaseInProof_5, ← he]
      generalize phaseInProof_4 g = k
      generalize (g + 1).factorial = q
      nlinarith [Nat.mul_le_mul_left k e₁, Nat.mul_le_mul_left k e₂, Nat.zero_le (g * k * e),
        Nat.zero_le (k * e),
        Nat.zero_le (g * k * q), Nat.zero_le (k * q), Nat.zero_le (k * g)]

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)}
    {a a' : FinInProof (Fin g)}
  {χ : FactorialCarrier (Fin g) 2 → FactorialCarrier (Fin g) M} {γ : PhaseMapZeroEvenPhaseData (Fin g)}

theorem phaseInProof_10 (b : FactorialCarrier (Fin g) N) :
    ArithmeticActionToGrpCondition N (explicitBounds_4 b) (0 : FinInProof (Fin g)) := by
  simpa using addSubCancelLeft_2 (0 : FinInProof (Fin g)) b

theorem PhaseMapZeroEvenPhaseData.phaseEqNorm_2 (γ : PhaseMapZeroEvenPhaseData (Fin g)) (a : FinInProof (Fin g))
    (j : Option (Fin g)) :
    ‖γ.phaseInProof Ω a j‖ = ‖elimInProof_18 Ω (γ.map a) j‖ := by
  rw [PhaseMapZeroEvenPhaseData.phaseInProof, norm_mul, γ.phaseEqOne, one_mul]

theorem finsuppMembershipEqPhase (I : Option (Fin g) → FactorialCarrier (Fin g) N) (b : FactorialCarrier (Fin g) M) :
    ‖finsuppMembership N M a χ (γ.phaseInProof Ω) (.inr (.inr (I, b)))‖ =
      (M ^ g * ‖detInProof Ω fun i => γ.map (a + explicitBounds_4 (I i))‖) ^ phaseInProof_4 g * ‖γ.phaseInProof
        Ω (explicitBounds_4 b) none‖ := by
  have e : (of fun i j => expInProof_3 (explicitBounds (explicitBounds_4 (I i)) a) * γ.phaseInProof Ω
    (a + explicitBounds_4 (I i)) j) =
      of fun i j =>
        (expInProof_3 (explicitBounds (explicitBounds_4 (I i)) a) * γ.phase (a + explicitBounds_4
          (I i))) * elimInProof_18 Ω (γ.map (a + explicitBounds_4 (I i))) j := by
    ext i j
    simp only [of_apply, PhaseMapZeroEvenPhaseData.phaseInProof, mul_assoc]
  have p : ‖∏ i, expInProof_3 (explicitBounds (explicitBounds_4 (I i)) a) * γ.phase
    (a + explicitBounds_4 (I i))‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun i _ => by rw [norm_mul, normEqOne_3, γ.phaseEqOne, one_mul]
  simp only [finsuppMembership]
  rw [e, detIdentity_43, norm_mul, norm_pow, norm_mul, norm_mul, p, one_mul, norm_pow,
    Complex.norm_natCast]

theorem PhaseMapZeroEvenPhaseData.toLexEqDet (hP : MatrixIntermediateFieldCondition_5) (γ : PhaseMapZeroEvenPhaseData (Fin g)) (hN : N ≠ 0)
    (mvPowerSeriesPderiv : IsSymmPosDefCondition Ω) (a : FinInProof (Fin g))
    (I : Option (Fin g) → FactorialCarrier (Fin g) N) : ∃ J : Option (Fin g) → FactorialCarrier (Fin g) N,
      ‖detInProof Ω fun i => γ.map (a + explicitBounds_4 (J i))‖ = ‖detInProof Ω fun i =>
        γ.map a + explicitBounds_4 (I i)‖ := by
  choose J hJImpl using fun i => γ.existsAddIdentitySubSub a hN (I i)
  exact ⟨J, detIdentity_17 hP mvPowerSeriesPderiv hJImpl⟩

theorem existsHasDerivAt_2 {κ : Type} {w : ℂ → ℂ} {f : κ → ℂ → ℂ} {c : ℂ} {b₀ : κ}
    (hd : ∀ b, HasDerivAt (fun t => w t * f b t) (c * (w 0 * f b 0)) 0) (hb : DifferentiableAt ℂ
      (f b₀) 0)
    (ne : w 0 * f b₀ 0 ≠ 0) : ∃ c', ∀ b, HasDerivAt (f b) (c' * f b 0) 0 := by
  have hw₀ := left_ne_zero_of_mul ne
  have hf₀ := right_ne_zero_of_mul ne
  have hw : DifferentiableAt ℂ w 0 := by
    refine ((hd b₀).differentiableAt.div hb hf₀).congr_of_eventuallyEq ?_
    filter_upwards [hb.continuousAt.eventually_ne hf₀] with t ht
    simp [ht]
  refine ⟨c - deriv w 0 / w 0, fun b => ?_⟩
  have key := ((hd b).div hw.hasDerivAt hw₀).congr_of_eventuallyEq (f₁ := f b) (by
    filter_upwards [hw.continuousAt.eventually_ne hw₀] with t ht
    simp [ht])
  convert key using 1
  field_simp

theorem MatrixReduceRelationPhaseData.finsuppMembershipNeZero (hP : MatrixIntermediateFieldCondition_5) (hA : MatrixRelationCondition) (hC : MatrixIntermediateFieldCondition_8)
    (h : MatrixReduceRelationPhaseData N R F)
    (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M) (mvPowerSeriesPderiv : IsSymmPosDefCondition Ω) :
      finsuppMembership N M a χ (γ.phaseInProof Ω) ∘ .inr ∘ .inr ≠ 0 := by
  have hN₀ : N ≠ 0 := ne_zero_of_dvd_ne_zero hM hN
  obtain ⟨I, hI⟩ := h.detNeZero_8 hP hA hN₀ mvPowerSeriesPderiv (γ.map a)
  obtain ⟨J, hJImpl⟩ := γ.toLexEqDet hP hN₀ mvPowerSeriesPderiv a I
  obtain ⟨q, hq, hq₀⟩ := hC g Ω mvPowerSeriesPderiv 0
  obtain ⟨b, hb⟩ := γ.existsEquivApplySymmApply_2 hM h₂ (hq.actionInProof hM h₂.two_dvd)
  obtain ⟨η, hη, -, hj⟩ := hb.mulIdentity_791 hP
  intro e
  have e' : ‖finsuppMembership N M a χ (γ.phaseInProof Ω) (.inr (.inr (J, b)))‖ = 0 :=
    norm_eq_zero.2 (congrFun e (J, b))
  rw [finsuppMembershipEqPhase, hJImpl, γ.phaseEqNorm_2, hj Ω mvPowerSeriesPderiv, norm_mul, hη, one_mul,
    (hP g Ω mvPowerSeriesPderiv q).1] at e'
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hM))
    (norm_ne_zero_iff.2 hI)))
    (norm_ne_zero_iff.2 hq₀) e'

theorem MatrixReduceRelationPhaseData.traceLeR_2 (hP : MatrixIntermediateFieldCondition_5) (hB : MatrixCondition_16) (h : MatrixReduceRelationPhaseData N R F) (hR : R ≠ 0)
    (hM : M ≠ 0)
    (h₂ : Even M) (hN : N ∣ M) (hχ : PhaseCondition χ) {δ : ℝ} (hδ : 0 < δ) : ∃ r : ℝ, ∀ Ω ∈ F, ∀ b,
      δ * ‖finsuppMembership N M a χ (γ.phaseInProof Ω) ∘ .inr ∘ .inr‖ ≤ ‖finsuppMembership N M a χ (γ.phaseInProof Ω)
        (.inr (.inl b))‖ → Ω.trace.im ≤ r := by
  have hN₀ : N ≠ 0 := ne_zero_of_dvd_ne_zero hM hN
  obtain ⟨c, C, s, t, hc, hst, hd⟩ := h.decay
  rw [Fintype.card_fin] at hst
  set B : ℝ := (10 * R) ^ (g + 1) with hBdefImpl
  set A : ℝ := δ * ((M ^ g * c) ^ phaseInProof_4 g * (1 / 2)) with hAEqAdd
  set K : ℝ := (C * B ^ (Fintype.card (FactorialCarrier (Fin g) 2) - 1)) ^ 4 * B ^ ((g + 2) * phaseInProof_4 g +
    1) with hLogIdentity_4
  have hMPos : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero hM)
  have hToRealEqENNReal : 0 < A := by positivity
  have hu : 0 < 4 * t - phaseInProof_4 g * s := by
    simp only [phaseInProof_4, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  refine ⟨K / A / (4 * t - phaseInProof_4 g * s), fun Ω mvPowerSeriesPderiv b hb => ?_⟩
  have hS := h.pNeEval Ω mvPowerSeriesPderiv
  obtain ⟨hW, q, hq, hT⟩ := hd Ω mvPowerSeriesPderiv
  set T := Ω.trace.im
  have himImpl : PhaseCondition_2 (1 / R) Ω := fun x => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ ?_) (h.phaseInProof_3 Ω mvPowerSeriesPderiv x)
    · gcongr
      norm_num
    · exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have mulLeAdd : ∀ x, ‖γ.phaseInProof Ω x none‖ ≤ B := fun x => by
    rw [γ.phaseEqNorm_2]
    exact hB g R Ω hR himImpl _ _
  have low : A * Real.exp (-(phaseInProof_4 g * s) * T) ≤ δ * ‖finsuppMembership N M a χ
    (γ.phaseInProof Ω) ∘ .inr ∘ .inr‖ := by
    obtain ⟨I, hI⟩ := hW (γ.map a)
    obtain ⟨J, hJImpl⟩ := γ.toLexEqDet hP hN₀ hS a I
    obtain ⟨b₀, hb₀⟩ := h.phaseBound hP hM h₂ hN mvPowerSeriesPderiv γ
    have e : A * Real.exp (-(phaseInProof_4 g * s) * T) =
        δ * ((M ^ g * (c * Real.exp (-s * T))) ^ phaseInProof_4 g * (1 / 2)) := by
      rw [show -(phaseInProof_4 g * s) * T = phaseInProof_4 g * (-s * T) by ring, Real.exp_nat_mul, hAEqAdd]
      simp only [mul_pow]
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (norm_le_pi_norm _ (J, b₀))) hδ.le
    change _ ≤ ‖finsuppMembership N M a χ (γ.phaseInProof Ω) (.inr (.inr (J, b₀)))‖
    rw [finsuppMembershipEqPhase, hJImpl]
    gcongr
  have up : ‖finsuppMembership N M a χ (γ.phaseInProof Ω) (.inr (.inl b))‖ ≤ K * Real.exp (-(4 * t) * T) := by
    have hq' : ArithmeticActionToGrpCondition 4 (γ.map.symm q) 0 := by
      rw [← γ.hIff, Equiv.apply_symm_apply]
      exact hq.trans (γ.map_zero.actionInProof (by norm_num) (by norm_num)).symm
    obtain ⟨c₀, hc₀⟩ := hχ _ hq'
    rw [← γ.hIff, Equiv.apply_symm_apply] at hc₀
    have small : ‖γ.phaseInProof Ω (explicitBounds_4 (χ c₀)) none‖ ≤ C * Real.exp (-t * T) := by
      rw [γ.phaseEqNorm_2, (hP g Ω hS _).1]
      exact hT _ hc₀
    have sumMemSubmodule_2 : ∏ c ∈ Finset.univ.erase c₀,
      ‖γ.phaseInProof Ω (explicitBounds_4 (χ c)) none‖ ≤ B ^ (Fintype.card
      (FactorialCarrier (Fin g) 2) - 1) := by
      rw [← Finset.card_univ, ← Finset.card_erase_of_mem (Finset.mem_univ c₀), ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => mulLeAdd _
    have all : ‖∏ c, γ.phaseInProof Ω (explicitBounds_4 (χ c)) none‖ ≤ C * Real.exp
      (-t * T) * B ^ (Fintype.card (FactorialCarrier (Fin g) 2) - 1) := by
      rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ c₀)]
      exact mul_le_mul small sumMemSubmodule_2 (Finset.prod_nonneg fun _ _ =>
        norm_nonneg _) ((norm_nonneg _).trans small)
    have e : K * Real.exp (-(4 * t) * T) = (C * Real.exp (-t * T) * B ^ (Fintype.card
      (FactorialCarrier (Fin g) 2) - 1)) ^ 4 *
        B ^ ((g + 2) * phaseInProof_4 g + 1) := by
      rw [show -(4 * t) * T = (4 : ℕ) * (-t * T) by push_cast; ring, Real.exp_nat_mul, hLogIdentity_4]
      simp only [mul_pow]
      ring
    rw [e]
    simp only [finsuppMembership]
    rw [norm_mul, norm_pow, norm_pow]
    have := mulLeAdd (explicitBounds_4 b)
    gcongr
  have key : A * Real.exp ((4 * t - phaseInProof_4 g * s) * T) ≤ K := by
    have := mul_le_mul_of_nonneg_right (low.trans (hb.trans up)) (Real.exp_pos (4 * t * T)).le
    rw [mul_assoc A, mul_assoc K, ← Real.exp_add, ← Real.exp_add,
      show -(4 * t) * T + 4 * t * T = 0 by ring,
      Real.exp_zero, mul_one] at this
    rwa [show (4 * t - phaseInProof_4 g * s) * T = -(phaseInProof_4 g * s) * T + 4 * t * T by ring]
  rw [le_div_iff₀ hu, le_div_iff₀ hToRealEqENNReal]
  have := Real.add_one_le_exp ((4 * t - phaseInProof_4 g * s) * T)
  nlinarith

theorem MatrixReduceRelationPhaseData.vEqZero_2 (hP : MatrixIntermediateFieldCondition_5) (h : MatrixReduceRelationPhaseData N R F) (hM : M ≠ 0)
    (h₂ : Even M)
    (hN : N ∣ M) (mvPowerSeriesPderiv : Ω ∈ F) {Z : Matrix (Fin g) (Fin g) ℂ} (hZImpl : Z.IsSymm)
    (isOpenMemTarget : ∀ᶠ t : ℂ in nhds 0, IsSymmPosDefCondition (Ω + t • Z))
    (diff : ∀ b : FactorialCarrier (Fin g) M, DifferentiableAt ℂ (fun t : ℂ =>
      expInProof_6 (Ω + t • Z) (explicitBounds_4 b)) 0)
    (ne : finsuppMembership N M a χ (γ.phaseInProof Ω) ∘ .inr ∘ .inr ≠ 0) {c : ℂ}
    (hd : ∀ l, HasDerivAt (fun t : ℂ => finsuppMembership N M a χ (γ.phaseInProof (Ω + t • Z)) (.inr (.inr l)))
      (c * finsuppMembership N M a χ (γ.phaseInProof Ω) (.inr (.inr l))) 0) : Z = 0 := by
  obtain ⟨⟨I, b₀⟩, hNeInProof⟩ := Function.ne_iff.1 ne
  have hf : DifferentiableAt ℂ (fun t : ℂ =>
    γ.phaseInProof (Ω + t • Z) (explicitBounds_4 b₀) none) 0 := by
    obtain ⟨b, η, -, hb⟩ := γ.phaseEqMul hP hM h₂ (phaseInProof_10 b₀)
    refine ((diff b).const_mul η).congr_of_eventuallyEq ?_
    filter_upwards [isOpenMemTarget] with t ht
    rw [hb _ ht, (hP g _ ht _).1]
  obtain ⟨c', hc'⟩ := existsHasDerivAt_2 (c := c) (b₀ := b₀)
    (f := fun (b : FactorialCarrier (Fin g) M) (t : ℂ) =>
      γ.phaseInProof (Ω + t • Z) (explicitBounds_4 b) none)
    (w := fun t : ℂ =>
      (M ^ g * (of fun i j => expInProof_3 (explicitBounds (explicitBounds_4 (I i)) a) * γ.phaseInProof
        (Ω + t • Z) (a + explicitBounds_4 (I i)) j).det) ^
      phaseInProof_4 g)
    (fun b => by simpa only [finsuppMembership, zero_smul, add_zero] using hd (I, b)) hf
    (by simpa only [finsuppMembership, zero_smul, add_zero, Function.comp, Pi.zero_apply] using hNeInProof)
  refine h.matrixIsSymm Ω mvPowerSeriesPderiv c' Z hZImpl fun b => ?_
  obtain ⟨b', hb'⟩ :=
    γ.existsEquivApplySymmApply_2 hM h₂ ((phaseInProof_10 b).actionInProof hM hN)
  obtain ⟨η, hη, -, hj⟩ := hb'.mulIdentity_791 hP
  have hu : γ.phase (explicitBounds_4 b') * η ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_mul, γ.phaseEqOne, hη, one_mul]
    exact one_ne_zero
  have row : ∀ Ω', IsSymmPosDefCondition Ω' →
    expInProof_6 Ω' (explicitBounds_4 b) = (γ.phase (explicitBounds_4 b') * η)⁻¹ * γ.phaseInProof Ω'
    (explicitBounds_4 b') none := fun Ω' h' => by
    rw [PhaseMapZeroEvenPhaseData.phaseInProof, hj _ h', (hP g _ h' _).1, ← mul_assoc (γ.phase _), inv_mul_cancel_left₀ hu]
  have key := ((hc' b').const_mul (γ.phase (explicitBounds_4 b') * η)⁻¹).congr_of_eventuallyEq
    (f₁ := fun t : ℂ => expInProof_6 (Ω + t • Z) (explicitBounds_4 b)) (by
      filter_upwards [isOpenMemTarget] with t ht
      exact row _ ht)
  convert key using 1
  rw [row Ω (h.pNeEval Ω mvPowerSeriesPderiv), zero_smul, add_zero]
  ring

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

open QExpansionSystems Filter Topology

variable {g N M R : ℕ} {F : Set (Matrix (Fin g) (Fin g) ℂ)}

theorem MatrixReduceRelationPhaseData.factorialInProof_78 (hP : MatrixIntermediateFieldCondition_5) (hA : MatrixRelationCondition) (hC : MatrixIntermediateFieldCondition_8)
    (hB : MatrixCondition_16)
    (hE : MatrixElimCondition) (h : MatrixReduceRelationPhaseData N R F) (hR : R ≠ 0) (hM : M ≠ 0) (h₄ : 4 ∣ N) (hN : N ∣ M) :
    NumberFieldTangentCondition g N M (systemInProof_2 (factorialInProof_20 g M R)) := by
  have h₂ : Even M := even_iff_two_dvd.2 ((show 2 ∣ 4 by norm_num).trans (h₄.trans hN))
  refine intermediateFieldInProof_52 hP hC hM (h₄.trans hN) fun L _ _ i Ω l χ u w α β mvPowerSeriesPderiv hχ hα hu hw =>
    ?_
  have ha : ArithmeticActionToGrpCondition M (nNeValuation M l) 0 := iffSubZero.2 ⟨l, rfl⟩
  obtain ⟨S, _, δ, card, mod, all⟩ := finrankBound_13 hP hM h₂ hN ha χ
  have red : ∀ Ω, IsSymmPosDefCondition Ω → ∃ s ξ, matrixInProof_94 M ξ ∈ F ∧ ∃ c : ℂ, c ≠ 0 ∧
      finsuppMembership N M (nNeValuation M l) χ (elimInProof_18 Ω) = c • finsuppMembership N M (nNeValuation M l) χ
        ((δ s).phaseInProof (matrixInProof_94 M ξ)) := fun Ω mvPowerSeriesPderiv => by
    obtain ⟨Ω', hF, st⟩ := h.reduce Ω mvPowerSeriesPderiv
    obtain ⟨γ, h₁, h₃⟩ := hA g Ω Ω' mvPowerSeriesPderiv st
    obtain ⟨s, hs⟩ := all γ h₁
    obtain ⟨ξ, rfl⟩ := matrixIdentity_89 hM (h.pNeEval _ hF).1
    exact ⟨s, ξ, hF, hs _ (h.pNeEval _ hF) ▸ h₃.cNeFinsuppMembership hP mvPowerSeriesPderiv (h.pNeEval _ hF)⟩
  have back : ∀ s Ω', IsSymmPosDefCondition Ω' → ∃ Ω, IsSymmPosDefCondition Ω ∧ ∃ c : ℂ, c ≠ 0 ∧
      finsuppMembership N M (nNeValuation M l) χ ((δ s).phaseInProof Ω') = c • finsuppMembership N M (nNeValuation M l) χ (elimInProof_18 Ω) :=
        fun s Ω' h' => by
    obtain ⟨Ω, h₁, h₃⟩ := (mod s).2 Ω' h'
    obtain ⟨c, hc, e⟩ := h₃.cNeFinsuppMembership (N := N) (a := nNeValuation M l) (χ := χ) hP h₁ h'
    exact ⟨Ω, h₁, c⁻¹, inv_ne_zero hc, by rw [e, inv_smul_smul₀ hc]⟩
  let X : System (Sym2 (Fin g)) (PhaseCarrier g N M) S (factorialInProof_20 g M R) :=
    { domain := {ξ | IsSymmPosDefCondition (matrixInProof_94 M ξ)}
      reduced := {ξ | matrixInProof_94 M ξ ∈ F}
      value := fun s ξ => finsuppMembership N M (nNeValuation M l) χ ((δ s).phaseInProof (matrixInProof_94 M ξ))
      pos := by unfold factorialInProof_20; positivity
      cardLePow_3 := by
        rw [Sym2.card, Fintype.card_fin]
        exact (Nat.choose_le_pow _ _).trans (Nat.le_add_left _ _)
      cardBound_10 := card.trans (by unfold factorialInProof_20; omega)
      isOpen := isOpenMatrix
      isPreconnected := isPreconnectedMatrix
      hReducedSubsetDomain := fun ξ hξ => h.pNeEval _ hξ
      lamMemIcc := fun ξ hξ t ht => matrixGtAdd hξ ht
      domainGtNull := fun s i => (factorialGtFinsuppMembership hP hE hM h₂ hN ha i).mono (by
        unfold factorialInProof_20; omega)
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, c, hc, e⟩ := back s _ hξ
        obtain ⟨Ω', h₃, h₅⟩ := (mod s').1 Ω h₁
        obtain ⟨d, hd, e'⟩ := h₅.cNeFinsuppMembership (N := N) (a := nNeValuation M l) (χ := χ) hP h₁ h₃
        obtain ⟨finiteIndexInProof, rfl⟩ := matrixIdentity_89 hM h₃.1
        exact ⟨finiteIndexInProof, h₃, c * d, mul_ne_zero hc hd, by rw [e, e', smul_smul]⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, c, hc, e⟩ := back s _ hξ
        obtain ⟨s', finiteIndexInProof, h₃, d, hd, e'⟩ := red Ω h₁
        exact ⟨s', finiteIndexInProof, h₃, c * d, mul_ne_zero hc hd, by rw [e, e', smul_smul]⟩
      lower := fun ξ hξ t ht => by
        have k := (h.phaseInProof_3 _ hξ).shift hR (B := factorialInProof_20 g M R) (by
          unfold factorialInProof_20; omega) ht
        refine ⟨k.mvPolynomialPolynomial_3 (by positivity), fun s => (finsuppMembershipLeFactorial hB hM hR k).trans ?_⟩
        refine (le_mul_of_one_le_right (Nat.cast_nonneg _)
          (h.oneLeFinsuppMembership (a := nNeValuation M l) (χ := χ) (γ := δ s) hP hM h₂ hN hξ)).trans ?_
        rw [← mul_assoc, mul_comm (factorialInProof_13 g M R : ℝ)]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact_mod_cast show 2 ^ phaseInProof_5 g * factorialInProof_13 g M R ≤ factorialInProof_20 g M R by
          unfold factorialInProof_20; omega }
  have hNM := Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hN
  have hb : M ^ (2 * g * (g + 2)) ≤ factorialInProof_20 g M R := by unfold factorialInProof_20; omega
  obtain ⟨s, ξ, hξ, e⟩ := red Ω mvPowerSeriesPderiv
  refine cardElim _ _ _ _ _ _ X (.inr ∘ .inr) (.inr ∘ .inl) (le_trans ?_ hb) (le_trans ?_ hb)
    (fun s ξ hξ c v hd => ?_) (fun b s ε hε => ?_) L i u w _ ⟨s, ξ, h.pNeEval _ hξ, e⟩ α β hα hu hw
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_option]
    calc (N ^ g * N ^ g) ^ (g + 1) * (M ^ g * M ^ g) ≤
          (M ^ g * M ^ g) ^ (g + 1) * (M ^ g * M ^ g) := by
            gcongr
      _ = _ := by ring
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add]
    exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hM) (by nlinarith)
  · have line : DifferentiableAt ℂ (fun t : ℂ => ξ + t • v) 0 := by fun_prop
    have isOpenMemTarget : ∀ᶠ t : ℂ in 𝓝 0, IsSymmPosDefCondition (matrixInProof_94 M (ξ + t • v)) :=
      line.continuousAt.eventually (isOpenMatrix.mem_nhds (by simpa using h.pNeEval _ hξ))
    refine valueEqZero_80 hM (h.vEqZero_2 (a := nNeValuation M l) (χ := χ)
      (γ := δ s) (c := c)
      hP hM h₂ hN hξ (matrixIsSymm_2 v)
      (by simpa only [matrixIdentity_105] using isOpenMemTarget) (fun b => ?_)
      (h.finsuppMembershipNeZero hP hA hC hM h₂ hN (h.pNeEval _ hξ)) fun j => by
        simp only [← matrixIdentity_105]; exact hd j)
    have analyticAtGtPolynomial := (hE g M b none).choose_spec.1.analyticOnNhdValue isOpenMatrix _ isOpenMemTarget.self_of_nhds
    refine (analyticAtGtPolynomial.differentiableAt.comp 0 line).congr_of_eventuallyEq (isOpenMemTarget.mono fun t ht => ?_)
    simp only [← matrixIdentity_105, Function.comp_apply, Option.elim, one_mul, (hP g _ ht _).1]
  · obtain ⟨r, hr⟩ := h.traceLeR_2 (a := nNeValuation M l) (γ := δ s) hP hB hR hM h₂ hN hχ hε
    obtain ⟨K, k₁, k₂, k₃⟩ := h.compact r
    exact ⟨_, matrixMembership_5 hM k₁, fun ξ hξ => k₂ _ hξ,
      fun ξ hξ => h.finsuppMembershipNeZero hP hA hC hM h₂ hN (k₂ _ hξ), fun ξ hξ k => k₃ _ hξ (hr _ hξ b k)⟩

theorem factorialComputable : ComputableCondition_22 := by
  obtain ⟨N, R, h₁, h₂, h⟩ := mvPolynomialValuation
  refine ⟨N, fun g M => systemInProof_2 (factorialInProof_20 g M (R g)), h₁, computableInProof.comp
    (computableGtFactorial_5 Computable.fst Computable.snd (h₂.comp Computable.fst)), fun g => ?_⟩
  obtain ⟨h₃, h₄, h₅, F, hF⟩ := h g
  exact ⟨h₃, h₄, hF.mulNeZeroProdNeZeroIff addCommInProof reflTail h₃, fun M hM hN =>
    hF.factorialInProof_78 addCommInProof reflTail neIffEvenTwo matrixCondition_15 keyElim h₅ hM
      ((show 4 ∣ 8 by norm_num).trans h₄) hN⟩

end ExplicitAbelianVarieties

end

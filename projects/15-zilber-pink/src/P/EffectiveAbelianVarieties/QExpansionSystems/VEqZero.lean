import P.EffectiveAbelianVarieties.QExpansionSystems.OneLeFinsuppMembership

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)} {a a' : V (Fin g)}
  {χ : toLexInProof (Fin g) 2 → toLexInProof (Fin g) M} {γ : PhaseMapZeroEvenPhaseData (Fin g)}

theorem phaseInProof_11 (b : toLexInProof (Fin g) N) : ArithmeticActionToGrpCondition N (mvPolynomialEqAeval b) (0 : V (Fin g)) := by
  simpa using addSubCancelLeft (0 : V (Fin g)) b

theorem PhaseMapZeroEvenPhaseData.phaseEqNorm (γ : PhaseMapZeroEvenPhaseData (Fin g)) (a : V (Fin g)) (j : Option (Fin g)) :
    ‖γ.phaseInProof Ω a j‖ = ‖supportMemIdeal Ω (γ.map a) j‖ := by
  rw [PhaseMapZeroEvenPhaseData.phaseInProof, norm_mul, γ.phaseEqOne, one_mul]

theorem finsuppMembershipEqPhase (I : Option (Fin g) → toLexInProof (Fin g) N) (b : toLexInProof (Fin g) M) :
    ‖finsuppMembership N M a χ (γ.phaseInProof Ω) (.inr (.inr (I, b)))‖ =
      (M ^ g * ‖detInProof Ω fun i => γ.map (a + mvPolynomialEqAeval (I i))‖) ^ phaseInProof_4 g * ‖γ.phaseInProof Ω (mvPolynomialEqAeval b) none‖ := by
  have e : (of fun i j => ex (sym (mvPolynomialEqAeval (I i)) a) * γ.phaseInProof Ω (a + mvPolynomialEqAeval (I i)) j) =
      of fun i j => (ex (sym (mvPolynomialEqAeval (I i)) a) * γ.phase (a + mvPolynomialEqAeval (I i))) * supportMemIdeal Ω (γ.map (a + mvPolynomialEqAeval (I i))) j := by
    ext i j
    simp only [of_apply, PhaseMapZeroEvenPhaseData.phaseInProof, mul_assoc]
  have p : ‖∏ i, ex (sym (mvPolynomialEqAeval (I i)) a) * γ.phase (a + mvPolynomialEqAeval (I i))‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun i _ => by rw [norm_mul, normEqOne_4, γ.phaseEqOne, one_mul]
  simp only [finsuppMembership]
  rw [e, detIdentity_28, norm_mul, norm_pow, norm_mul, norm_mul, p, one_mul, norm_pow, Complex.norm_natCast]

theorem PhaseMapZeroEvenPhaseData.toLexEqDet (hP : MatrixIntermediateFieldCondition_5) (γ : PhaseMapZeroEvenPhaseData (Fin g)) (hN : N ≠ 0) (mvPowerSeriesPderiv : subringMvPolynomial Ω) (a : V (Fin g))
    (I : Option (Fin g) → toLexInProof (Fin g) N) : ∃ J : Option (Fin g) → toLexInProof (Fin g) N,
      ‖detInProof Ω fun i => γ.map (a + mvPolynomialEqAeval (J i))‖ = ‖detInProof Ω fun i => γ.map a + mvPolynomialEqAeval (I i)‖ := by
  choose J hJImpl using fun i => γ.cDistinct a hN (I i)
  exact ⟨J, detIdentity_17 hP mvPowerSeriesPderiv hJImpl⟩

theorem existsHasDerivAt_2 {κ : Type} {w : ℂ → ℂ} {f : κ → ℂ → ℂ} {c : ℂ} {b₀ : κ}
    (hd : ∀ b, HasDerivAt (fun t => w t * f b t) (c * (w 0 * f b 0)) 0) (hb : DifferentiableAt ℂ (f b₀) 0)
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

theorem MatrixReduceRelationPhaseData.finsuppMembershipNeZero (hP : MatrixIntermediateFieldCondition_5) (hA : MatrixRelationCondition) (hC : MatrixIntermediateFieldCondition_8) (h : MatrixReduceRelationPhaseData N R F)
    (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M) (mvPowerSeriesPderiv : subringMvPolynomial Ω) : finsuppMembership N M a χ (γ.phaseInProof Ω) ∘ .inr ∘ .inr ≠ 0 := by
  have hN₀ : N ≠ 0 := ne_zero_of_dvd_ne_zero hM hN
  obtain ⟨I, hI⟩ := h.detNeZero_8 hP hA hN₀ mvPowerSeriesPderiv (γ.map a)
  obtain ⟨J, hJImpl⟩ := γ.toLexEqDet hP hN₀ mvPowerSeriesPderiv a I
  obtain ⟨q, hq, hq₀⟩ := hC g Ω mvPowerSeriesPderiv 0
  obtain ⟨b, hb⟩ := γ.existsEquivApplySymmApply hM h₂ (hq.actionInProof hM h₂.two_dvd)
  obtain ⟨η, hη, -, hj⟩ := hb.mulIdentity_215 hP
  intro e
  have e' : ‖finsuppMembership N M a χ (γ.phaseInProof Ω) (.inr (.inr (J, b)))‖ = 0 := norm_eq_zero.2 (congrFun e (J, b))
  rw [finsuppMembershipEqPhase, hJImpl, γ.phaseEqNorm, hj Ω mvPowerSeriesPderiv, norm_mul, hη, one_mul, (hP g Ω mvPowerSeriesPderiv q).1] at e'
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hM)) (norm_ne_zero_iff.2 hI)))
    (norm_ne_zero_iff.2 hq₀) e'

theorem MatrixReduceRelationPhaseData.traceLeR_2 (hP : MatrixIntermediateFieldCondition_5) (hB : MatrixCondition_16) (h : MatrixReduceRelationPhaseData N R F) (hR : R ≠ 0) (hM : M ≠ 0)
    (h₂ : Even M) (hN : N ∣ M) (hχ : PhaseCondition χ) {δ : ℝ} (hδ : 0 < δ) : ∃ r : ℝ, ∀ Ω ∈ F, ∀ b,
      δ * ‖finsuppMembership N M a χ (γ.phaseInProof Ω) ∘ .inr ∘ .inr‖ ≤ ‖finsuppMembership N M a χ (γ.phaseInProof Ω) (.inr (.inl b))‖ → Ω.trace.im ≤ r := by
  have hN₀ : N ≠ 0 := ne_zero_of_dvd_ne_zero hM hN
  obtain ⟨c, C, s, t, hc, hst, hd⟩ := h.decay
  rw [Fintype.card_fin] at hst
  set B : ℝ := (10 * R) ^ (g + 1) with hBdefImpl
  set A : ℝ := δ * ((M ^ g * c) ^ phaseInProof_4 g * (1 / 2)) with hAEqAdd
  set K : ℝ := (C * B ^ (Fintype.card (toLexInProof (Fin g) 2) - 1)) ^ 4 * B ^ ((g + 2) * phaseInProof_4 g + 1) with hLogIdentity_4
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
    rw [γ.phaseEqNorm]
    exact hB g R Ω hR himImpl _ _
  have low : A * Real.exp (-(phaseInProof_4 g * s) * T) ≤ δ * ‖finsuppMembership N M a χ (γ.phaseInProof Ω) ∘ .inr ∘ .inr‖ := by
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
    have small : ‖γ.phaseInProof Ω (mvPolynomialEqAeval (χ c₀)) none‖ ≤ C * Real.exp (-t * T) := by
      rw [γ.phaseEqNorm, (hP g Ω hS _).1]
      exact hT _ hc₀
    have sumMemSubmodule_2 : ∏ c ∈ Finset.univ.erase c₀, ‖γ.phaseInProof Ω (mvPolynomialEqAeval (χ c)) none‖ ≤ B ^ (Fintype.card (toLexInProof (Fin g) 2) - 1) := by
      rw [← Finset.card_univ, ← Finset.card_erase_of_mem (Finset.mem_univ c₀), ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => mulLeAdd _
    have all : ‖∏ c, γ.phaseInProof Ω (mvPolynomialEqAeval (χ c)) none‖ ≤ C * Real.exp (-t * T) * B ^ (Fintype.card (toLexInProof (Fin g) 2) - 1) := by
      rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ c₀)]
      exact mul_le_mul small sumMemSubmodule_2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans small)
    have e : K * Real.exp (-(4 * t) * T) = (C * Real.exp (-t * T) * B ^ (Fintype.card (toLexInProof (Fin g) 2) - 1)) ^ 4 *
        B ^ ((g + 2) * phaseInProof_4 g + 1) := by
      rw [show -(4 * t) * T = (4 : ℕ) * (-t * T) by push_cast; ring, Real.exp_nat_mul, hLogIdentity_4]
      simp only [mul_pow]
      ring
    rw [e]
    simp only [finsuppMembership]
    rw [norm_mul, norm_pow, norm_pow]
    have := mulLeAdd (mvPolynomialEqAeval b)
    gcongr
  have key : A * Real.exp ((4 * t - phaseInProof_4 g * s) * T) ≤ K := by
    have := mul_le_mul_of_nonneg_right (low.trans (hb.trans up)) (Real.exp_pos (4 * t * T)).le
    rw [mul_assoc A, mul_assoc K, ← Real.exp_add, ← Real.exp_add, show -(4 * t) * T + 4 * t * T = 0 by ring,
      Real.exp_zero, mul_one] at this
    rwa [show (4 * t - phaseInProof_4 g * s) * T = -(phaseInProof_4 g * s) * T + 4 * t * T by ring]
  rw [le_div_iff₀ hu, le_div_iff₀ hToRealEqENNReal]
  have := Real.add_one_le_exp ((4 * t - phaseInProof_4 g * s) * T)
  nlinarith

theorem MatrixReduceRelationPhaseData.vEqZero_2 (hP : MatrixIntermediateFieldCondition_5) (h : MatrixReduceRelationPhaseData N R F) (hM : M ≠ 0) (h₂ : Even M)
    (hN : N ∣ M) (mvPowerSeriesPderiv : Ω ∈ F) {Z : Matrix (Fin g) (Fin g) ℂ} (hZImpl : Z.IsSymm)
    (isOpenMemTarget : ∀ᶠ t : ℂ in nhds 0, subringMvPolynomial (Ω + t • Z))
    (diff : ∀ b : toLexInProof (Fin g) M, DifferentiableAt ℂ (fun t : ℂ => intermediateFieldInProof (Ω + t • Z) (mvPolynomialEqAeval b)) 0)
    (ne : finsuppMembership N M a χ (γ.phaseInProof Ω) ∘ .inr ∘ .inr ≠ 0) {c : ℂ}
    (hd : ∀ l, HasDerivAt (fun t : ℂ => finsuppMembership N M a χ (γ.phaseInProof (Ω + t • Z)) (.inr (.inr l)))
      (c * finsuppMembership N M a χ (γ.phaseInProof Ω) (.inr (.inr l))) 0) : Z = 0 := by
  obtain ⟨⟨I, b₀⟩, hNeInProof⟩ := Function.ne_iff.1 ne
  have hf : DifferentiableAt ℂ (fun t : ℂ => γ.phaseInProof (Ω + t • Z) (mvPolynomialEqAeval b₀) none) 0 := by
    obtain ⟨b, η, -, hb⟩ := γ.phaseEqMul hP hM h₂ (phaseInProof_11 b₀)
    refine ((diff b).const_mul η).congr_of_eventuallyEq ?_
    filter_upwards [isOpenMemTarget] with t ht
    rw [hb _ ht, (hP g _ ht _).1]
  obtain ⟨c', hc'⟩ := existsHasDerivAt_2 (c := c) (b₀ := b₀)
    (f := fun (b : toLexInProof (Fin g) M) (t : ℂ) => γ.phaseInProof (Ω + t • Z) (mvPolynomialEqAeval b) none)
    (w := fun t : ℂ => (M ^ g * (of fun i j => ex (sym (mvPolynomialEqAeval (I i)) a) * γ.phaseInProof (Ω + t • Z) (a + mvPolynomialEqAeval (I i)) j).det) ^
      phaseInProof_4 g)
    (fun b => by simpa only [finsuppMembership, zero_smul, add_zero] using hd (I, b)) hf
    (by simpa only [finsuppMembership, zero_smul, add_zero, Function.comp, Pi.zero_apply] using hNeInProof)
  refine h.matrixIsSymm Ω mvPowerSeriesPderiv c' Z hZImpl fun b => ?_
  obtain ⟨b', hb'⟩ := γ.existsEquivApplySymmApply hM h₂ ((phaseInProof_11 b).actionInProof hM hN)
  obtain ⟨η, hη, -, hj⟩ := hb'.mulIdentity_215 hP
  have hu : γ.phase (mvPolynomialEqAeval b') * η ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_mul, γ.phaseEqOne, hη, one_mul]
    exact one_ne_zero
  have row : ∀ Ω', subringMvPolynomial Ω' → intermediateFieldInProof Ω' (mvPolynomialEqAeval b) = (γ.phase (mvPolynomialEqAeval b') * η)⁻¹ * γ.phaseInProof Ω' (mvPolynomialEqAeval b') none := fun Ω' h' => by
    rw [PhaseMapZeroEvenPhaseData.phaseInProof, hj _ h', (hP g _ h' _).1, ← mul_assoc (γ.phase _), inv_mul_cancel_left₀ hu]
  have key := ((hc' b').const_mul (γ.phase (mvPolynomialEqAeval b') * η)⁻¹).congr_of_eventuallyEq
    (f₁ := fun t : ℂ => intermediateFieldInProof (Ω + t • Z) (mvPolynomialEqAeval b)) (by
      filter_upwards [isOpenMemTarget] with t ht
      exact row _ ht)
  convert key using 1
  rw [row Ω (h.pNeEval Ω mvPowerSeriesPderiv), zero_smul, add_zero]
  ring

end ExplicitAbelianVarieties

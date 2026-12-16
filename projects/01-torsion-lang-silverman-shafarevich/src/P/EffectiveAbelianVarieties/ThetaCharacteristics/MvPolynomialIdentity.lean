import P.EffectiveAbelianVarieties.ThetaCharacteristics.FoundationsLemmas
import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsPrimitiveRootCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.FinFunctionFinEquivPiFinset
import P.EffectiveAbelianVarieties.ThetaCharacteristics.Submodule
import P.EffectiveAbelianVarieties.ThetaCharacteristics.PadicAlgClCondition2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.ExistsPrime
import P.EffectiveAbelianVarieties.ThetaCharacteristics.XMemRange
import P.EffectiveAbelianVarieties.ThetaCharacteristics.SurjectiveIffValuation2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.RingAut
import P.EffectiveAbelianVarieties.ThetaCharacteristics.InlIdentity
import P.EffectiveAbelianVarieties.ThetaCharacteristics.SymOne
import P.EffectiveAbelianVarieties.AnalyticCones.PNeEval
import P.EffectiveAbelianVarieties.ComplexTori.TEqZero

namespace submoduleInProof_12.H

open Matrix Complex Filter Topology ThetaCharacteristics.K ThetaCharacteristics.K.SpanBoundArithmeticActionCondition
variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω Ω' : Matrix ν ν ℂ}

omit [DecidableEq ν] in
theorem mulApplyOfRealAdd {k k' : ℝ} {F G : V ν → ℂ} (h : OpensDifferentiableAtToMulData Ω k F) (h' : OpensDifferentiableAtToMulData Ω k' G) :
    OpensDifferentiableAtToMulData Ω (k + k') (F * G) := by
  obtain ⟨f, f1, f2⟩ := h
  obtain ⟨g, g1, g2⟩ := h'
  exact ⟨f * g, f1.mul g1, fun a => by
    simp only [Pi.mul_apply, f2, g2, ofReal_add, add_mul, addEqMul]; ring⟩

theorem symIdentity_49 (a b : V ν) (F) : algebraicIndependentEqZero 1 a (algebraicIndependentEqZero 1 b F) = ex (2 * sym b a) • algebraicIndependentEqZero 1 b (algebraicIndependentEqZero 1 a F) := by
  rw [symIdentity_6, symIdentity_6, smul_smul, ← addEqMul, symIdentity_4 a, add_comm a]
  congr 2
  push_cast
  ring

theorem botLtIdentity {K : ℕ} (s : subringMvPolynomial Ω) (K0 : K ≠ 0) (e : Even K) {F : V ν → ℂ} (h₂ : OpensDifferentiableAtToMulData Ω K F)
    (h₃ : ∀ l, algebraicIndependentEqZero K (weierstrassPIdentity l) F = F) {G} (hG : G = fun y : V ν => F (y.1, (K : ℝ)⁻¹ • y.2)) :
    subringMvPolynomial ((K : ℂ) • Ω) ∧ ∀ b : toLexInProof ν K, ∃ c : ℂ, P b G = c • algebraicIndependentEqZero 1 (mvPolynomialEqAeval b) (intermediateFieldInProof ((K : ℂ) • Ω)) ∧
      (P b G ≠ 0 → b.2 = fun _ => ⟨0, K0.bot_lt⟩) := by
  have := NeZero.mk K0
  have mvPolynomialInProof : (K : ℝ) ≠ 0 := NeZero.ne _
  have k1Impl : (K : ℂ) ≠ 0 := NeZero.ne _
  have s' : subringMvPolynomial ((K : ℂ) • Ω) := ⟨s.1.smul _, by
    convert s.2.smul (a := (K : ℝ)) (by positivity) using 1
    ext
    simp⟩
  have t : ∀ l : (ν → ℤ) × (ν → ℤ), algebraicIndependentEqZero 1 (weierstrassPIdentity (l.1, (K : ℤ) • l.2)) G = G := fun l => funext fun y => by
    have := congrFun (h₃ l) (y.1, (K : ℝ)⁻¹ • y.2)
    rw [hG]
    convert this using 1
    simp only [algebraicIndependentEqZero]
    congr 2
    · simp only [sym, weierstrassPIdentity, dotProduct, Pi.smul_apply, smul_eq_mul, ← ofReal_mul, mul_sub,
        Finset.mul_sum]
      congr 2 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> push_cast <;> field_simp
    · ext i <;> simp [weierstrassPIdentity, mul_add, mvPolynomialInProof]
  have g : OpensDifferentiableAtToMulData ((K : ℂ) • Ω) 1 G := by
    obtain ⟨f, f₁, f₂⟩ := h₂
    refine ⟨fun z => f ((K : ℂ)⁻¹ • z), f₁.comp (by fun_prop), fun y => ?_⟩
    have : mapsToIdentity ((K : ℂ) • Ω) y = (K : ℂ) • mapsToIdentity Ω (y.1, (K : ℝ)⁻¹ • y.2) := by
      simp [mapsToIdentity, symEq_2, smul_mulVec, smul_smul, k1Impl]
    simp only [hG, f₂, this, inv_smul_smul₀ k1Impl, dotProduct_smul, smul_eq_mul, ofReal_one, one_mul,
      ofReal_natCast]
  refine ⟨s', fun b => (intermediateFieldIdentity_5 s' e g (fun l => ?_) b).imp fun c hc => ⟨hc, fun ne => funext fun i => ?_⟩⟩
  · convert t ((K : ℤ) • l.1, l.2) using 2
    ext <;> simp [weierstrassPIdentity]
  have p := t (Pi.single i 2, 0)
  rw [smul_zero] at p
  have q : algebraicIndependentEqZero 1 (weierstrassPIdentity (Pi.single i 2, 0)) (P b G) = P b G := by
    rw [P, sumIdentity_44]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [S, symEq_3, symEq_3, symIdentity_49, p, symEqSub, ofReal_intCast, mulEqOne_10, one_smul]
  have p' := t (Pi.single i 1, 0)
  rw [smul_zero] at p'
  have q' : algebraicIndependentEqZero 1 (weierstrassPIdentity (Pi.single i 1, 0)) (P b G) = P b G := by
    rw [P, sumIdentity_44]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [S, symEq_3, symEq_3, symIdentity_49, p', symEqSub, ofReal_intCast, mulEqOne_10, one_smul]
  conv_lhs at q' => rw [hc, symEq_3, symIdentity_49, s'.intermediateFieldIdentity_2, dotProduct_zero, zpow_zero, one_smul,
    smul_comm, ← hc]
  obtain ⟨j, hj⟩ := rEqK (r := sym (mvPolynomialEqAeval b) (weierstrassPIdentity (Pi.single i 1, 0))) (by
    push_cast
    exact smul_left_injective ℂ ne (q'.trans (one_smul _ _).symm))
  rw [singleIdentity_30] at hj
  simp only [sym, mvPolynomialEqAeval, dotProduct_zero, dotProduct_single, mul_one, zero_sub] at hj
  have : ((b.2 i : ℕ) : ℤ) = K * -j := by
    field_simp at hj
    exact_mod_cast (by push_cast; linear_combination -hj : ((b.2 i : ℕ) : ℝ) = K * (-j : ℤ))
  exact Fin.ext (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 ⟨_, this⟩) (b.2 i).2)

theorem mulNeZero_21 (s : subringMvPolynomial Ω) (k : ℕ) : ∃ F, OpensDifferentiableAtToMulData Ω (2 * k : ℕ) F ∧
    (∀ l, algebraicIndependentEqZero (2 * k : ℕ) (weierstrassPIdentity l) F = F) ∧ F 0 ≠ 0 := by
  obtain ⟨u, hu⟩ := Function.ne_iff.1 s.intermediateFieldNeZero_2
  induction k with
  | zero => exact ⟨1, ⟨1, differentiable_const _, by simp [oneIdentity]⟩,
      fun l => funext fun a => by simp [algebraicIndependentEqZero, oneIdentity], one_ne_zero⟩
  | succ k ih =>
    obtain ⟨F, a, b, c⟩ := ih
    refine ⟨F * (algebraicIndependentEqZero 1 u (intermediateFieldInProof Ω) * algebraicIndependentEqZero 1 (-u) (intermediateFieldInProof Ω)), ?_, fun l => funext fun y => ?_, ?_⟩
    · convert mulApplyOfRealAdd a (mulApplyOfRealAdd (s.differentiableAtGtTop.algebraicIndependentEqZero s u) (s.differentiableAtGtTop.algebraicIndependentEqZero s (-u))) using 1
      push_cast
      ring
    · have e₁ := congrFun (symIdentity_49 (weierstrassPIdentity l) u (intermediateFieldInProof Ω)) y
      have e₂ := congrFun (symIdentity_49 (weierstrassPIdentity l) (-u) (intermediateFieldInProof Ω)) y
      have e₃ := congrFun (b l) y
      rw [s.intermediateFieldIdentity_2, symEq_3, smul_smul, Pi.smul_apply, smul_eq_mul, algebraicIndependentEqZero] at e₁ e₂
      rw [algebraicIndependentEqZero] at e₃
      have e₄ : ex (2 * sym u (weierstrassPIdentity l)) * ex (2 * sym (-u) (weierstrassPIdentity l)) = 1 := by
        rw [← addEqMul, symIdentity_10, ← oneIdentity]
        congr 1
        push_cast
        ring
      rw [algebraicIndependentEqZero, show (((2 * (k + 1) : ℕ) : ℝ) : ℂ) * sym (weierstrassPIdentity l) y = ((2 * k : ℕ) : ℝ) * sym (weierstrassPIdentity l) y +
        (((1 : ℝ) : ℂ) * sym (weierstrassPIdentity l) y + (1 : ℝ) * sym (weierstrassPIdentity l) y) by push_cast; ring, addEqMul, addEqMul]
      simp only [Pi.mul_apply]
      rw [mul_mul_mul_comm, mul_mul_mul_comm (ex _) (ex _), e₁, e₂, e₃, mul_mul_mul_comm,
        mul_mul_mul_comm (ex _), e₄, powEqOne_19, one_mul, one_mul]
    · simpa [algebraicIndependentEqZero, c, valueNeZero, intermediateFieldIdentity_6] using hu

theorem fEqZero_22 (s : subringMvPolynomial Ω) {k m : ℕ} (h₀ : m ≠ 0) (h₁ : 2 * k ∣ m) {F : V ν → ℂ}
    (h₂ : OpensDifferentiableAtToMulData Ω (2 * k : ℕ) F) (h₃ : ∀ l, algebraicIndependentEqZero (2 * k : ℕ) (weierstrassPIdentity l) F = F)
    (h₄ : ∀ a, ValuationLamCondition m a → F a = 0) : F = 0 := by
  obtain ⟨H, a₁, a₂, a₃⟩ := mulNeZero_21 s k
  obtain ⟨d, rfl⟩ := h₁
  have e := even_two_mul k
  generalize 2 * k = K at *
  have K0 := left_ne_zero_of_mul h₀
  have := NeZero.mk K0
  have mvPolynomialInProof : (K : ℝ) ≠ 0 := NeZero.ne _
  have c0 : (Fintype.card (toLexInProof ν K) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  by_contra ne
  obtain ⟨G, hG⟩ : ∃ G, G = fun y : V ν => F (y.1, (K : ℝ)⁻¹ • y.2) := ⟨_, rfl⟩
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((sumEqCard_2 (m := K) (F := G)).trans_ne (smul_ne_zero c0 fun z => ne (funext fun y => by
      simpa [hG, mvPolynomialInProof] using congrFun z (y.1, (K : ℝ) • y.2))))
  obtain ⟨c, p, q⟩ := (botLtIdentity s K0 e h₂ h₃ hG).2 b
  have z : ∀ b' : toLexInProof ν K, (b'.2 = fun _ => ⟨0, K0.bot_lt⟩) → intermediateFieldInProof ((K : ℂ) • Ω) (mvPolynomialEqAeval b') = 0 :=
    fun b' q' => by
      have := congrFun p (mvPolynomialEqAeval b' - mvPolynomialEqAeval b)
      rw [P, Finset.sum_apply, Finset.sum_eq_zero fun x _ => by
        rw [Pi.smul_apply, S, Pi.smul_apply, algebraicIndependentEqZero, hG]
        beta_reduce
        rw [h₄ _ ⟨h₀, (fun i => d * ((b'.1 i : ℕ) - (b.1 i : ℕ) + K * (x.1 i : ℕ)),
          fun i => d * (x.2 i : ℕ)), by
            ext i <;> simp [mvPolynomialEqAeval, weierstrassPIdentity, up, q', q hb] <;> field_simp⟩]
        simp, Pi.smul_apply, algebraicIndependentEqZero, sub_add_cancel, smul_eq_mul, eq_comm] at this
      simpa [valueNeZero, show c ≠ 0 from fun z => hb (by rw [p, z, zero_smul])] using this
  have := congrFun (sumEqCard_2 (m := K) (F := fun y : V ν => H (y.1, (K : ℝ)⁻¹ • y.2))) 0
  rw [Finset.sum_apply, Finset.sum_eq_zero fun b' _ => by
    obtain ⟨c', p', q'⟩ := (botLtIdentity s K0 e a₁ a₂ rfl).2 b'
    by_contra n
    exact n (by rw [p', Pi.smul_apply, algebraicIndependentEqZero, zero_add, z b' (q' fun w => n (congrFun w 0))]; simp)] at this
  exact mul_ne_zero c0 a₃ (by simpa using! this.symm)

theorem analyticOnNhdUniv (s : subringMvPolynomial Ω) : AnalyticOnNhd ℂ (periodPair 2 Ω) Set.univ :=
  analyticOnNhdGt (Ω := fun _ => Ω) (z := fun z => z) isOpen_univ (fun _ _ => differentiableOn_const _)
    differentiableOn_id (fun _ _ => s) 2

theorem cNeInlIdentity (s : subringMvPolynomial Ω) (a : V ν) : ∃ c : ℂ, c ≠ 0 ∧ periodPair 2 Ω (mapsToIdentity Ω a) = c • inlIdentity 2 Ω a :=
  ⟨_, inv_ne_zero (valueNeZero _), by rw [s.inlIdentityEqPow, inv_smul_smul₀ (valueNeZero _)]⟩

theorem valueNeZero_162 (s : subringMvPolynomial Ω) (z) : periodPair 2 Ω z ≠ 0 := by
  obtain ⟨P, hP⟩ := s.algebraMapEqAeval
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨c, p, q⟩ := cNeInlIdentity s a
  rw [hP, q]
  exact smul_ne_zero p (s.valueNeZero_10 even_two two_ne_zero a)

theorem addIff_2 (s : subringMvPolynomial Ω) {z w} :
    (∃ c : ℂ, periodPair 2 Ω z = c • periodPair 2 Ω w) ↔ ∃ l, z = w + mapsToIdentity Ω (weierstrassPIdentity l) := by
  obtain ⟨P, hP⟩ := s.algebraMapEqAeval
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨b, rfl⟩ := P.surjective w
  obtain ⟨c, p, q⟩ := cNeInlIdentity s a
  obtain ⟨c', p', q'⟩ := cNeInlIdentity s b
  rw [hP, q, q']
  refine ⟨fun ⟨x, e⟩ => (s.injectiveInlIdentity (c := c⁻¹ * (x * c')) (by
    rw [mul_smul, mul_smul, ← e, inv_smul_smul₀ p])).imp fun l e => by rw [e, addIdentity_23],
    fun ⟨l, e⟩ => ?_⟩
  rw [← addIdentity_23, ← hP] at e
  exact ⟨_, by rw [P.injective e, s.inlIdentityEqSym even_two, smul_smul, smul_smul, inv_mul_cancel_right₀ p']⟩

theorem isCompactEqAdd_2 (s : subringMvPolynomial Ω) : ∃ K, IsCompact K ∧ ∀ z, ∃ x ∈ K, ∃ l, z = x + mapsToIdentity Ω (weierstrassPIdentity l) := by
  obtain ⟨P, hP⟩ := s.algebraMapEqAeval
  refine ⟨P '' Metric.closedBall 0 1, (isCompact_closedBall _ _).image P.continuous, fun z => ?_⟩
  obtain ⟨a, rfl⟩ := P.surjective z
  have k : ∀ x : ℝ, ‖Int.fract x‖ ≤ 1 := fun x => by
    rw [Real.norm_of_nonneg (Int.fract_nonneg x)]; exact (Int.fract_lt_one x).le
  refine ⟨_, ⟨(fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i)), ?_, rfl⟩,
    (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋), ?_⟩
  · rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
    exact ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => k _,
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => k _⟩
  · rw [← hP, ← map_add]
    congr 1
    ext i <;> simp [weierstrassPIdentity]

theorem mvPolynomialIdentity_236 (s : subringMvPolynomial Ω) {d : ℕ} {Q : MvPolynomial (toLexInProof ν 2) ℂ} (h : Q.IsHomogeneous d) :
    OpensDifferentiableAtToMulData Ω (2 * (2 * d) : ℕ) (fun a => MvPolynomial.eval (inlIdentity 2 Ω a) Q) ∧ ∀ l,
      algebraicIndependentEqZero (2 * (2 * d) : ℕ) (weierstrassPIdentity l) (fun a => MvPolynomial.eval (inlIdentity 2 Ω a) Q) =
        fun a => MvPolynomial.eval (inlIdentity 2 Ω a) Q := by
  have p : ∀ t : ℂ, ex t ^ d = ex (d * t) := fun t => by rw [ex, ex, ← exp_nat_mul, mul_left_comm]
  refine ⟨⟨fun z => MvPolynomial.eval (periodPair 2 Ω z) Q, fun z => ?_, fun a => ?_⟩,
    fun l => funext fun a => ?_⟩
  · exact (AnalyticAt.aeval_mvPolynomial (fun i => analyticAt_pi_iff.1 (analyticOnNhdUniv s z trivial) i)
      Q).differentiableAt
  · beta_reduce
    rw [s.inlIdentityEqPow, subringMvPolynomial.mvPolynomialIdentity_13 h, p]
    congr 2
    push_cast
    ring
  · rw [algebraicIndependentEqZero, s.inlIdentityEqSym even_two, subringMvPolynomial.mvPolynomialIdentity_13 h, p, ← mul_assoc, ← addEqMul, symIdentity_4 a]
    convert one_mul _
    rw [← oneIdentity]
    congr 1
    push_cast
    ring

end submoduleInProof_12.H

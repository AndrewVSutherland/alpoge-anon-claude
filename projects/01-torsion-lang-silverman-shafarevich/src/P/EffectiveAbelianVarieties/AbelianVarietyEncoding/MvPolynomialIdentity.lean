import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.Cover
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.KeyIntermediateField
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.RangeGtIcc

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ThetaCharacteristics.K.SpanBoundArithmeticActionCondition Matrix MvPolynomial

variable {g q m : ℕ} {C : Type} [AddCommGroup C] {X : UniformlyEncardCondition g q C ⊥} {ψ : Fin m → V (Fin g) → ℂ}

section
variable {Ω : Matrix (Fin g) (Fin g) ℂ}

private noncomputable def isThetaInProof (F G : V (Fin g) → ℂ) (x : V (Fin g)) : ℂ :=
  F ((2 : ℝ)⁻¹ • x) * G ((2 : ℝ)⁻¹ • x) ^ 3

private theorem symExpNatMulEq (F G : V (Fin g) → ℂ) (w : V (Fin g)) :
    algebraicIndependentEqZero 1 ((2 : ℝ) • w) (isThetaInProof F G) = isThetaInProof (algebraicIndependentEqZero 1 w F) (algebraicIndependentEqZero 1 w G) := by
  funext x
  have e : ex ((1 : ℝ) * sym ((2 : ℝ) • w) x) = ex ((1 : ℝ) * sym w ((2 : ℝ)⁻¹ • x)) ^ 4 := by
    rw [ex, ex, ← Complex.exp_nat_mul, symIdentity, symIdentity_3]
    congr 1
    push_cast
    ring
  simp only [algebraicIndependentEqZero, isThetaInProof, e, smul_add, inv_smul_smul₀ (two_ne_zero' ℝ)]
  ring

private theorem powIdentity_280 (a b : ℂ) (F G : V (Fin g) → ℂ) :
    isThetaInProof (a • F) (b • G) = (a * b ^ 3) • isThetaInProof F G := by
  funext x
  simp only [isThetaInProof, Pi.smul_apply, smul_eq_mul]
  ring

private theorem funPropSmulFstGt {F : V (Fin g) → ℂ} (hF : OpensDifferentiableAtToMulData Ω 1 F) :
    OpensDifferentiableAtToMulData Ω (1 / 4) fun x => F ((2 : ℝ)⁻¹ • x) := by
  obtain ⟨f, hf, val⟩ := hF
  refine ⟨fun z => f ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • z), by fun_prop, fun x => ?_⟩
  simp only [val, Prod.smul_fst, symEq_2, smulFstSmulSndEq, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  congr 2
  push_cast
  ring

private theorem hfMulApply {k k' : ℝ} {F G : V (Fin g) → ℂ} (hF : OpensDifferentiableAtToMulData Ω k F) (hG : OpensDifferentiableAtToMulData Ω k' G) :
    OpensDifferentiableAtToMulData Ω (k + k') (F * G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨f', hf', e'⟩ := hG
  refine ⟨f * f', hf.mul hf', fun a => ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, e, e', Complex.ofReal_add, add_mul, addEqMul]
  ring

private theorem intermediateFieldNeZero_9 (h : subringMvPolynomial Ω) (p u : V (Fin g)) : OpensDifferentiableAtToMulData Ω 1 (isThetaInProof (algebraicIndependentEqZero 1 p (intermediateFieldInProof Ω)) (algebraicIndependentEqZero 1 u (intermediateFieldInProof Ω))) ∧
    isThetaInProof (algebraicIndependentEqZero 1 p (intermediateFieldInProof Ω)) (algebraicIndependentEqZero 1 u (intermediateFieldInProof Ω)) ≠ 0 := by
  have differentiableAtGtTop (t) := funPropSmulFstGt (h.differentiableAtGtTop.algebraicIndependentEqZero h t)
  have ne (t) : (fun x => algebraicIndependentEqZero 1 t (intermediateFieldInProof Ω) ((2 : ℝ)⁻¹ • x)) ≠ 0 := fun z => h.intermediateFieldNeZero_2 (funext fun y => by
    have := congrFun z ((2 : ℝ) • (y - t))
    rw [inv_smul_smul₀ two_ne_zero, algebraicIndependentEqZero, sub_add_cancel] at this
    exact (mul_eq_zero.1 this).resolve_left (valueNeZero _))
  have h₂ := hfMulApply (differentiableAtGtTop u) (differentiableAtGtTop u)
  have h₃ := hfMulApply h₂ (differentiableAtGtTop u)
  have e : isThetaInProof (algebraicIndependentEqZero 1 p (intermediateFieldInProof Ω)) (algebraicIndependentEqZero 1 u (intermediateFieldInProof Ω)) = _ * (_ * _ * _) := funext fun x =>
    congrArg (algebraicIndependentEqZero 1 p (intermediateFieldInProof Ω) ((2 : ℝ)⁻¹ • x) * ·) (pow_three' (algebraicIndependentEqZero 1 u (intermediateFieldInProof Ω) ((2 : ℝ)⁻¹ • x)))
  rw [e]
  exact ⟨by simpa only [show (1 / 4 : ℝ) + (1 / 4 + 1 / 4 + 1 / 4) = 1 by norm_num] using hfMulApply (differentiableAtGtTop p) h₃,
    (differentiableAtGtTop p).valueNeZero_20 h h₃ (ne p) (h₂.valueNeZero_20 h (differentiableAtGtTop u) ((differentiableAtGtTop u).valueNeZero_20 h (differentiableAtGtTop u) (ne u) (ne u)) (ne u))⟩

private theorem intermediateFieldEqSym_5 (h : subringMvPolynomial Ω) (l) (p : V (Fin g)) : algebraicIndependentEqZero 1 (weierstrassPIdentity l) (algebraicIndependentEqZero 1 p (intermediateFieldInProof Ω)) =
    (ex (2 * sym p (weierstrassPIdentity l)) * ex (l.1 ⬝ᵥ l.2 : ℤ)) • algebraicIndependentEqZero 1 p (intermediateFieldInProof Ω) := by
  have e := symIdentity_6 1 p (weierstrassPIdentity l) (intermediateFieldInProof Ω)
  rw [h.intermediateFieldIdentity_2, symEq_3, ← mulEqPow] at e
  rw [mul_smul, e, symIdentity_6, add_comm p, smul_smul, ← addEqMul, symIdentity_4 (weierstrassPIdentity l)]
  congr 2
  push_cast
  ring

private theorem intermediateFieldMemSubmodule_2 (h : subringMvPolynomial Ω) (t : V (Fin g)) : algebraicIndependentEqZero 1 t (intermediateFieldInProof Ω) ∈ Submodule.span ℂ (Set.range fun l =>
    isThetaInProof (algebraicIndependentEqZero 1 ((2 : ℝ) • t + (4 : ℝ)⁻¹ • weierstrassPIdentity l) (intermediateFieldInProof Ω)) (algebraicIndependentEqZero 1 ((4 : ℝ)⁻¹ • weierstrassPIdentity l) (intermediateFieldInProof Ω))) := by
  obtain ⟨differentiableAtGtTop, ne⟩ := intermediateFieldNeZero_9 h ((3 / 2 : ℝ) • t) ((-1 / 2 : ℝ) • t)
  choose c hc using intermediateFieldIdentity_5 (m := 2) h even_two differentiableAtGtTop fun l => by
    rw [Nat.cast_ofNat, symExpNatMulEq, intermediateFieldEqSym_5 h, intermediateFieldEqSym_5 h, powIdentity_280, pow_three', symIdentity,
      symIdentity]
    simp only [← addEqMul]
    rw [mulOneMulRightCancelEq (t := 0) (2 * (l.1 ⬝ᵥ l.2)) (by push_cast; ring), oneIdentity, one_smul]
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((sumEqCard_2 (m := 2)).trans_ne (smul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) ne))
  have c₀ : c b ≠ 0 := fun z => hb (by rw [hc, z, zero_smul])
  have e := congrArg (algebraicIndependentEqZero 1 (t - mvPolynomialEqAeval b)) (hc b)
  rw [symEq_3, symIdentity_6, sub_add_cancel, smul_smul, ← inv_smul_eq_iff₀ (mul_ne_zero c₀ (valueNeZero _)), P, sumIdentity_44] at e
  rw [← e]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun d _ => ?_)
  have w : t - mvPolynomialEqAeval b + weierstrassPIdentity (up d) = (2 : ℝ) • ((2 : ℝ)⁻¹ • t + (4 : ℝ)⁻¹ • weierstrassPIdentity ((2 : ℤ) • up d + (-1 : ℤ) • up b)) := by
    rw [addIdentity_8, symEq, symEq, wittVectorIdentity]
    push_cast
    module
  rw [S, symEq_3, symEq_3, symIdentity_6, w, symExpNatMulEq, symIdentity_6, symIdentity_6, powIdentity_280]
  iterate 4 refine Submodule.smul_mem _ _ ?_
  refine Submodule.subset_span ⟨(2 : ℤ) • up d + (-1 : ℤ) • up b, ?_⟩
  beta_reduce
  congr 2 <;> module

end

private theorem aevalModularForm (Q : MvPolynomial (Fin m) ℂ) (x : V (Fin g)) : aeval ψ Q x = eval (fun i => ψ i x) Q := by
  induction Q using MvPolynomial.induction_on <;> simp [*]

private theorem UniformlyEncardCondition.IsThetaGenEvalIdentityActionData.intermediateFieldMemHomogeneous (s : X.IsThetaGenEvalIdentityActionData ψ) (j : ℕ) {t : V (Fin g)}
    (ht : DetIdentityCondition X.map.ker ((16 : ℝ) • (2 : ℝ) ^ j • t)) : (fun x => algebraicIndependentEqZero 1 t (intermediateFieldInProof X.Ω) ((2 : ℝ) ^ j • x)) ∈
      (homogeneousSubmodule (Fin m) ℂ (4 ^ j)).map (aeval ψ).toLinearMap := by
  induction j generalizing t with
  | zero =>
    simp only [pow_zero, one_smul] at ht ⊢
    obtain ⟨c, hc⟩ := s.isOfFinOrderEqIntermediateField_2 ht
    have : (fun x => algebraicIndependentEqZero 1 t (intermediateFieldInProof X.Ω) x) = ∑ i, c i • ψ i := funext fun x => by
      rw [hc, Finset.sum_apply]
      rfl
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ⟨MvPolynomial.X i, isHomogeneous_X _ _, aeval_X _ _⟩
  | succ j ih =>
    refine (Submodule.span_le (p := Submodule.comap (LinearMap.funLeft ℂ ℂ fun x => (2 : ℝ) ^ (j + 1) • x)
      ((homogeneousSubmodule (Fin m) ℂ (4 ^ (j + 1))).map (aeval ψ).toLinearMap))).2 ?_ (intermediateFieldMemSubmodule_2 X.pNeEval t)
    rintro _ ⟨l, rfl⟩
    have dual : DetIdentityCondition X.map.ker ((16 : ℝ) • (2 : ℝ) ^ j • (4 : ℝ)⁻¹ • weierstrassPIdentity l) := fun y hy => by
      obtain ⟨l', rfl⟩ := X.integral y hy
      rw [symIdentity, symIdentity, symIdentity, symEqSub]
      generalize l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 = z
      exact ⟨4 * 2 ^ j * z, by push_cast; ring⟩
    obtain ⟨Q, hQ, e⟩ := ih (t := (2 : ℝ) • t + (4 : ℝ)⁻¹ • weierstrassPIdentity l) (by
      rw [smul_add, smul_add, smul_smul _ 2, ← pow_succ]
      exact ht.add dual)
    obtain ⟨R, hR, e'⟩ := ih dual
    refine ⟨Q * R ^ 3, ?_, funext fun x => ?_⟩
    · rw [show 4 ^ (j + 1) = 4 ^ j + 4 ^ j * 3 by ring]
      exact IsHomogeneous.mul hQ (IsHomogeneous.pow hR 3)
    · rw [AlgHom.toLinearMap_apply] at e e' ⊢
      rw [map_mul, map_pow, e, e', LinearMap.funLeft_apply]
      simp only [isThetaInProof, smul_smul, pow_succ' (2 : ℝ), inv_mul_cancel_left₀ (two_ne_zero' ℝ)]
      rfl

theorem UniformlyEncardCondition.IsThetaGenEvalIdentityActionData.isHomogeneousEqEval_7 (s : X.IsThetaGenEvalIdentityActionData ψ) (j : ℕ) {F : V (Fin g) → ℂ} (differentiableAtGtTop : OpensDifferentiableAtToMulData X.Ω 1 F)
    (period : ∀ l, X.map l = 0 → algebraicIndependentEqZero 1 ((16 * 2 ^ j) • l) F = F) : ∃ Q : MvPolynomial (Fin m) ℂ,
      Q.IsHomogeneous (4 ^ j) ∧ ∀ x, F (2 ^ j • x) = eval (fun i => ψ i x) Q := by
  have cast (x : V (Fin g)) : 2 ^ j • x = (2 : ℝ) ^ j • x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, Nat.cast_ofNat]
  have r₀ : (2 : ℝ) ^ j ≠ 0 := by positivity
  obtain ⟨Y, mvPowerSeriesPderiv, -, hY⟩ := X.algebraMapDistinct_5 (n := 2 ^ j) (by positivity)
  rw [Nat.cast_pow, Nat.cast_ofNat] at hY
  have mem := keyIntermediateField _ _ _ _ Y F ⟨mvPowerSeriesPderiv ▸ differentiableAtGtTop, fun l hl => by
    have := period _ ((hY l).symm.trans hl)
    rwa [mul_smul, cast, smul_inv_smul₀ r₀] at this⟩
  obtain ⟨Q, hQ, e⟩ := (Submodule.span_le (p := Submodule.comap (LinearMap.funLeft ℂ ℂ fun x => (2 : ℝ) ^ j • x)
    ((homogeneousSubmodule (Fin m) ℂ (4 ^ j)).map (aeval ψ).toLinearMap))).2 (by
      rintro _ ⟨b, rfl⟩
      unfold UniformlyEncardCondition.evalIdentity_10
      split_ifs with d
      · rw [mvPowerSeriesPderiv]
        refine s.intermediateFieldMemHomogeneous j fun y hy => ?_
        obtain ⟨n, hn⟩ := d ((2 : ℝ) ^ j • y) ((hY _).trans (by rwa [inv_smul_smul₀ r₀]))
        exact ⟨n, by rw [← hn, smul_comm, symIdentity, symIdentity_3]⟩
      · exact Submodule.zero_mem _) mem
  exact ⟨Q, hQ, fun x => by rw [cast, ← aevalModularForm]; exact (congrFun e x).symm⟩

theorem UniformlyEncardCondition.IsThetaGenEvalIdentityActionData.mvPolynomialIdentity_59 (s : X.IsThetaGenEvalIdentityActionData ψ) : ∃ D : Fin m → MvPolynomial (Fin m) ℂ,
    ∀ i, (D i).IsHomogeneous 4 ∧ ∀ x, ψ i (2 • x) = eval (fun i => ψ i x) (D i) := by
  choose D hD using fun i => s.isHomogeneousEqEval_7 1 (s.isTheta i).1 fun l hl => by
    rw [mul_smul]
    exact (s.isTheta i).2 _ (by rw [map_nsmul, hl, smul_zero])
  exact ⟨D, hD⟩

end ExplicitAbelianVarieties

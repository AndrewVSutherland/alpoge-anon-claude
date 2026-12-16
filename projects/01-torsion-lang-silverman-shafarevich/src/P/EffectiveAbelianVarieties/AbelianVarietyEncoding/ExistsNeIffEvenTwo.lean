import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.MvPolynomialIdentity

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ThetaCharacteristics.K.SpanBoundArithmeticActionCondition Matrix MvPolynomial

variable {g q k m m' d : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C'] {Γ : Subgroup (RingAut ℂ)}
  {Y : SubgroupRingAutCoverCoverData g q m C Γ} {Y' : SubgroupRingAutCoverCoverData g q m' C' Γ}

private theorem intermediateFieldIdentity_45 {Ω : Matrix (Fin g) (Fin g) ℂ} (mvPowerSeriesPderiv : subringMvPolynomial Ω) (β : toLexInProof (Fin g) 2) (l) :
    algebraicIndependentEqZero 1 (16 • weierstrassPIdentity l) (algebraicIndependentEqZero 1 (mvPolynomialEqAeval β) (intermediateFieldInProof Ω)) = algebraicIndependentEqZero 1 (mvPolynomialEqAeval β) (intermediateFieldInProof Ω) := by
  funext x
  obtain ⟨w, hw⟩ := existsSmulInvSmulCastNeZero β
  have e : 16 • weierstrassPIdentity l = weierstrassPIdentity ((16 : ℤ) • l) := by
    rw [symEq, ← Nat.cast_smul_eq_nsmul ℝ]
    norm_num
  rw [algebraicIndependentEqZero, e, intermediateFieldEqSym mvPowerSeriesPderiv, ← mulEqPow, ← addEqMul, ← addEqMul, ← mul_assoc, ← addEqMul, ← symIdentity,
    show (2 : ℝ) • mvPolynomialEqAeval β = weierstrassPIdentity w from hw, symEqSub]
  refine (congrArg (· * _) ((mulOneMulRightCancelEq (128 * (l.1 ⬝ᵥ l.2) + 8 * (w.1 ⬝ᵥ l.2 - w.2 ⬝ᵥ l.1)) ?_).trans oneIdentity)).trans
    (one_mul _)
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  ring

theorem SubgroupRingAutCoverCoverData.LinearMatrixCoverCoverData.existsNeIffEvenTwo {U W : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : Y.LinearMatrixCoverCoverData Y' U)
    {Ω T : Matrix (Fin g) (Fin g) ℂ} (mvPowerSeriesPderiv : subringMvPolynomial Ω) (linear : ∀ a, mapsToIdentity Ω (W a) = T *ᵥ mapsToIdentity Y.cover.Ω a)
    (integral : ∀ a, Y.cover.map a = 0 → ∃ l, W a = weierstrassPIdentity l) {j : ℕ}
    (form : ∀ a b, sym (U a) (U b) + sym (W a) (W b) = 4 ^ j * sym a b) :
    ∃ G, Y.ArithmeticAbelianHeightsCondition_4 Y' (4 ^ j) (Y.evalDistinctEqComapSubmodule Y' U) G := by
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 (valuationIdentityNeZero mvPowerSeriesPderiv even_two two_ne_zero 0)
  rw [valuationIdentityEqIntermediate mvPowerSeriesPderiv] at hβ
  replace hβ : algebraicIndependentEqZero 1 (mvPolynomialEqAeval β) (intermediateFieldInProof Ω) 0 ≠ 0 := by simpa using hβ
  obtain ⟨T', linear'⟩ := h.linear
  have two : (2 : ℝ) ^ j ≠ 0 := by positivity
  let r : ℝ := ((2 : ℝ) ^ j)⁻¹
  have sumIdentity_21 (a b) : sym (r • U a) (r • U b) + sym (r • W a) (r • W b) = sym a b := by
    simp only [symIdentity, symIdentity_3, ← mul_add, form, r]
    rw [show (4 : ℝ) ^ j = 2 ^ j * 2 ^ j by rw [← mul_pow]; norm_num]
    field_simp
  have scale (n : ℕ) (x : V (Fin g)) : r • ((n * 2 ^ j) • x) = n • x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    simp only [r]
    push_cast
    field_simp
  have key (i) : ∃ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous (4 ^ j) ∧ ∀ x,
      Y'.ψ i (r • U (2 ^ j • x)) * algebraicIndependentEqZero 1 (mvPolynomialEqAeval β) (intermediateFieldInProof Ω) (r • W (2 ^ j • x)) = eval (fun i => Y.ψ i x) Q := by
    refine Y.evalIffGtMul.isHomogeneousEqEval_7 j (F := fun x => Y'.ψ i (r • U x) * algebraicIndependentEqZero 1 (mvPolynomialEqAeval β) (intermediateFieldInProof Ω) (r • W x)) ?_ fun l hl => ?_
    · have differentiableAtGtTop := OpensDifferentiableAtToMulData.inlMemInr (k := 1) Y.cover.pNeEval (W := ![Y'.cover.Ω, Ω]) (l := fun _ => 1)
        (G := ![Y'.ψ i, algebraicIndependentEqZero 1 (mvPolynomialEqAeval β) (intermediateFieldInProof Ω)]) (Fin.forall_fin_two.2 ⟨Y'.cover.pNeEval, mvPowerSeriesPderiv⟩)
        (Fin.forall_fin_two.2 ⟨(Y'.evalIffGtMul.isTheta i).1, mvPowerSeriesPderiv.differentiableAtGtTop.algebraicIndependentEqZero mvPowerSeriesPderiv _⟩) ![r • U, r • W] ![r • T', r • T]
        (Fin.forall_fin_two.2 ⟨fun a => by simp [smulFstSmulSndEq, linear', smul_mulVec],
          fun a => by simp [smulFstSmulSndEq, linear, smul_mulVec]⟩)
        fun a b => by simpa using sumIdentity_21 a b
      simpa using differentiableAtGtTop
    · funext x
      obtain ⟨l', e⟩ := integral l hl
      have p := congrFun ((Y'.evalIffGtMul.isTheta i).2 _ (h.kernel l hl)) (r • U x)
      have p' := congrFun (intermediateFieldIdentity_45 mvPowerSeriesPderiv β l') (r • W x)
      rw [← p, ← p', algebraicIndependentEqZero, algebraicIndependentEqZero.eq_1 1 (16 • U l), algebraicIndependentEqZero.eq_1 1 (16 • weierstrassPIdentity l'), ← sumIdentity_21, map_add, map_add, smul_add, smul_add, map_nsmul, map_nsmul,
        scale, scale, e, Complex.ofReal_add, mul_add, addEqMul]
      ring
  choose Q hQ value using key
  have value' (a i) : eval (Y.valueIdentity a) (Q i) = algebraicIndependentEqZero 1 (mvPolynomialEqAeval β) (intermediateFieldInProof Ω) (W (16 • a)) * Y'.valueIdentity (U a) i := by
    have := value i (16 • a)
    rw [map_nsmul U, map_nsmul W, ← one_mul (2 ^ j), scale, scale, one_smul, one_smul, map_nsmul U, mul_comm] at this
    exact this.symm
  refine ⟨Q, hQ, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 (Y'.valueIdentityNeZero (U 0))
    exact ⟨i, by rw [value', smul_zero, map_zero W]; exact mul_ne_zero hβ hi⟩
  · rintro a a' ⟨b, hb⟩
    obtain ⟨c, hc⟩ := coverIffValueIdentity.1 (congrArg Prod.fst hb).symm
    obtain ⟨c', hc'⟩ := coverIffValueIdentity.1 (congrArg Prod.snd hb)
    refine ⟨c ^ 4 ^ j * (algebraicIndependentEqZero 1 (mvPolynomialEqAeval β) (intermediateFieldInProof Ω) (W (16 • b)) * c'), fun i => ?_⟩
    rw [show Y.valueIdentity a = fun i => c * Y.valueIdentity b i from funext hc, mvPolynomialIdentity_21 (hQ i),
      value', hc']
    ring

end ExplicitAbelianVarieties

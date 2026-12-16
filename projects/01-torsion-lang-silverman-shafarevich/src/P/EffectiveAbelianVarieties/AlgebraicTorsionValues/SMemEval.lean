import P.EffectiveAbelianVarieties.LatticePeriodicFunctions.Base
set_option autoImplicit false

namespace CanonicalHeights.P.IsWeightedHomogeneousWeightedTotal
open ThetaCharacteristics.K
open Matrix hiding vec
theorem ofNatCond (x : Fin 4) : ∃ (y : Fin 4) (z : ℤ), -(((x : ℕ) : ℝ) / (4 : ℕ)) = ((y : ℕ) : ℝ) / (4 : ℕ) + z := by
  fin_cases x
  exacts [⟨0, 0, by norm_num⟩, ⟨3, -1, by norm_num⟩, ⟨2, -1, by norm_num⟩, ⟨1, -1, by norm_num⟩]
theorem existsCharZeroIsAlgClosed {h : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} (s : subringMvPolynomial W) (b : toLexInProof (Fin h) 4) :
    ∃ (b' : toLexInProof (Fin h) 4) (t : ℚ), ∀ a, inlIdentity 4 W (-a) b = ex t * inlIdentity 4 W a b' := by
  choose y z c using ofNatCond
  let b' : toLexInProof (Fin h) 4 := (y ∘ b.1, y ∘ b.2)
  let l : (Fin h → ℤ) × (Fin h → ℤ) := (z ∘ b.1, z ∘ b.2)
  have q : -mvPolynomialEqAeval b = mvPolynomialEqAeval b' + weierstrassPIdentity l := Prod.ext (funext fun i => c _) (funext fun i => c _)
  obtain ⟨t, ht⟩ : ∃ t : ℚ, sym (weierstrassPIdentity l) (mvPolynomialEqAeval b') = t :=
    ⟨(fun i => (l.1 i : ℚ)) ⬝ᵥ (ChartsAndUniformization.natDegreeEqEval b').2 - (fun i => (l.2 i : ℚ)) ⬝ᵥ (ChartsAndUniformization.natDegreeEqEval b').1, by simp [sym, weierstrassPIdentity, mvPolynomialEqAeval, ChartsAndUniformization.natDegreeEqEval, dotProduct]⟩
  refine ⟨b', (l.1 ⬝ᵥ l.2 : ℤ) - t, fun a => ?_⟩
  have k := congrFun (symIdentity_6 1 (mvPolynomialEqAeval b') (weierstrassPIdentity l) (ThetaCharacteristics.K.intermediateFieldInProof W)) (((4 : ℕ) : ℝ) • a)
  rw [s.intermediateFieldIdentity_2, ← q, ht] at k
  have e1 : inlIdentity 4 W (-a) b = algebraicIndependentEqZero 1 (-mvPolynomialEqAeval b) (ThetaCharacteristics.K.intermediateFieldInProof W) (((4 : ℕ) : ℝ) • a) := by
    have : sym (mvPolynomialEqAeval b) (-(((4 : ℕ) : ℝ) • a)) = sym (-mvPolynomialEqAeval b) (((4 : ℕ) : ℝ) • a) := by simp [sym]
    unfold inlIdentity algebraicIndependentEqZero
    rw [smul_neg, this, ← intermediateFieldIdentity_6, neg_add, neg_neg]
  refine mul_left_cancel₀ (valueNeZero_7 ((1 : ℝ) * ((t : ℝ) : ℂ))) ?_
  rw [e1, ← mul_assoc, ← addEqMul_2, show ((1 : ℝ) * ((t : ℝ) : ℂ) + (((l.1 ⬝ᵥ l.2 : ℤ) - t : ℚ) : ℂ)) = ((l.1 ⬝ᵥ l.2 : ℤ) : ℂ) by
    rw [Rat.cast_sub, Rat.cast_intCast, Complex.ofReal_ratCast, Complex.ofReal_one]; ring, powIdentity_69]
  refine k.symm.trans ?_
  simp only [inlIdentity, algebraicIndependentEqZero, Pi.smul_apply, smul_eq_mul]
  ring
theorem sMemEval : UniformBoundsCondition fun x _ _ => ∃ J : Matrix _ _ Q, (∀ a, IdealIndRenameBindData (x (-a)) (J *ᵥ x a)) ∧ ∀ a, 2 • a = 0 → J *ᵥ x a = x a := by
  intro h e W c ε θ minpolyIdentity T _ x τ ρ P
  choose σ t ht using IsWeightedHomogeneousWeightedTotal.existsCharZeroIsAlgClosed minpolyIdentity.sg
  let J : Matrix (toLexInProof (Fin h) 4) (toLexInProof (Fin h) 4) Q := of fun b j => if j = σ b then ε (t b) else 0
  have hJImpl : ∀ y b, (J *ᵥ y) b = ε (t b) * y (σ b) := fun y b => by simp [J, mulVec, dotProduct]
  have ne : ∀ {v} {s : ℂ} {y}, inlIdentity 4 W v = s • y → s ≠ 0 := fun {v s y} k z =>
    minpolyIdentity.sg.valueNeZero_10 (m := 4) (by decide) (by norm_num) v (by rw [k, z, zero_smul])
  have key : ∀ a v (s : ℂ), inlIdentity 4 W v = s • (e ∘ x a) → ∀ b, inlIdentity 4 W (-v) b = s * e ((J *ᵥ x a) b) := fun a v s k b => by
    rw [ht, k, hJImpl, map_mul, minpolyIdentity.ex]
    simp only [Pi.smul_apply, Function.comp, smul_eq_mul]
    ring
  refine ⟨J, fun a => ?_, fun a a2 => ?_⟩ <;> obtain ⟨v, hvImpl⟩ := QuotientAddGroup.mk_surjective (ρ a) <;>
    obtain ⟨s, k⟩ := P.val a v hvImpl.symm
  · obtain ⟨s', k'⟩ := P.val (-a) (-v) (by rw [map_neg, ← hvImpl]; rfl)
    have w : ∀ b, s' * e (x (-a) b) = s * e ((J *ᵥ x a) b) := fun b => (congrFun k' b).symm.trans (key a v s k b)
    obtain ⟨b, b0Impl⟩ := Function.ne_iff.1 (minpolyIdentity.sg.valueNeZero_10 (m := 4) (by decide) (by norm_num) (-v))
    have b1Impl : s' * e (x (-a) b) ≠ 0 := fun z => b0Impl ((congrFun k' b).trans z)
    have b2Impl : (J *ᵥ x a) b ≠ 0 := fun z => b1Impl (by rw [w, z, map_zero, mul_zero])
    refine ⟨x (-a) b / (J *ᵥ x a) b, div_ne_zero (fun z => b1Impl (by rw [z, map_zero, mul_zero])) b2Impl, funext fun i => e.injective
      (mul_left_cancel₀ (ne k') ?_)⟩
    rw [Pi.smul_apply, smul_eq_mul, map_mul, map_div₀, ← mul_assoc, ← mul_div_assoc, w, w, mul_div_cancel_right₀ _ ((map_ne_zero e).2 b2Impl)]
  · have m : v + v ∈ ComplexTori.T.addSubgroupInProof h := (QuotientAddGroup.eq_zero_iff _).1 (by
      rw [QuotientAddGroup.mk_add, hvImpl, ← map_add, ← two_nsmul, a2, map_zero])
    obtain ⟨l, hl⟩ : ∃ l, weierstrassPIdentity l = v + v := AddSubgroup.closure_induction (fun _ m => m) ⟨0, by ext <;> simp [weierstrassPIdentity]⟩
      (by rintro _ _ - - ⟨l, rfl⟩ ⟨l', rfl⟩; exact ⟨l + l', by ext <;> simp [weierstrassPIdentity]⟩)
      (by rintro _ - ⟨l, rfl⟩; exact ⟨-l, by ext <;> simp [weierstrassPIdentity]⟩) m
    have w := minpolyIdentity.sg.inlIdentityEqSym (m := 4) (by decide) (-v) l
    have z : sym (-v) (v + v) = 0 := by simp [sym, dotProduct_comm v.1 v.2]
    rw [hl, neg_add_cancel_left, z, Complex.ofReal_zero, mul_zero, oneIdentity_14, one_smul] at w
    exact funext fun b => e.injective (mul_left_cancel₀ (ne k) ((key a v s k b).symm.trans (congrFun (w.symm.trans k) b)))
end CanonicalHeights.P.IsWeightedHomogeneousWeightedTotal

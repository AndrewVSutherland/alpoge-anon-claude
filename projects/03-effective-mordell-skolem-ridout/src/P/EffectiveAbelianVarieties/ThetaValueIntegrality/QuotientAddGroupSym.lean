import P.EffectiveAbelianVarieties.ComputableUniformBounds.Tangent
import P.EffectiveAbelianVarieties.ComplexTori.TEqZero

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

def DetIdentityCondition (Λ : AddSubgroup (V ν)) (b : V ν) : Prop := ∀ l ∈ Λ, ∃ n : ℤ, sym b l = n

theorem xIdentity_35 {x : V ν} (h : ∀ l, ∃ n : ℤ, sym (weierstrassPIdentity l) x = n) : ∃ l, x = weierstrassPIdentity l := by
  choose n hn using h
  refine ⟨(fun i => -n (0, Pi.single i 1), fun i => n (Pi.single i 1, 0)), ?_⟩
  ext i
  · simpa [sym, weierstrassPIdentity, dotProduct, Pi.single_apply, neg_eq_iff_eq_neg] using hn (0, Pi.single i 1)
  · simpa [sym, weierstrassPIdentity, dotProduct, Pi.single_apply] using hn (Pi.single i 1, 0)

theorem xMembership_14 {Λ : AddSubgroup (V ν)} (hΛ : ∀ y ∈ Λ, ∃ l, y = weierstrassPIdentity l) {x : V ν}
    (h : ∀ b, DetIdentityCondition Λ b → ∃ n : ℤ, sym b x = n) : x ∈ Λ := by
  obtain ⟨x, rfl⟩ := xIdentity_35 fun l => h _ fun y hy => (hΛ y hy).elim fun l' e => ⟨_, e ▸ SpanBoundArithmeticActionCondition.symEqSub l l'⟩
  let H := Λ.comap (AddMonoidHom.mk' weierstrassPIdentity SpanBoundArithmeticActionCondition.addIdentity_8)
  by_contra hx
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (a := (x : _ ⧸ H)) (mt (QuotientAddGroup.eq_zero_iff x).1 hx)
  let χ : _ →+ AddCircle (1 : ℚ) := AddMonoidHom.comp c (QuotientAddGroup.mk' H)
  choose q hq using fun l => QuotientAddGroup.mk_surjective (χ l)
  have key (l : (ν → ℤ) × (ν → ℤ)) : (∃ n : ℤ, sym (fun i => q (0, Pi.single i 1), fun i => -q (Pi.single i 1, 0))
      (weierstrassPIdentity l) = n) ↔ χ l = 0 := by
    have e : l = ∑ i, l.2 i • ((0, Pi.single i 1) : (ν → ℤ) × (ν → ℤ)) + ∑ i, l.1 i • (Pi.single i 1, 0) := by
      ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
    have e' : χ l = (∑ i, l.2 i • q (0, Pi.single i 1) + ∑ i, l.1 i • q (Pi.single i 1, 0) : ℚ) := by
      conv_lhs => rw [e]
      simp only [map_add, map_sum, map_zsmul, hq, QuotientAddGroup.mk_add, QuotientAddGroup.mk_sum,
        QuotientAddGroup.mk_zsmul]
    rw [e', AddCircle.coe_eq_zero_iff]
    refine exists_congr fun n => ?_
    rw [eq_comm, ← Rat.cast_inj (α := ℝ)]
    simp [sym, weierstrassPIdentity, dotProduct, mul_comm]
  refine hc ((key x).1 (h _ fun y hy => ?_))
  obtain ⟨l, rfl⟩ := hΛ y hy
  exact (key l).2 ((congrArg c ((QuotientAddGroup.eq_zero_iff l).2 hy)).trans c.map_zero)

theorem smulSmulSymIdentity {Λ : AddSubgroup (V ν)} (hΛ : ∀ y ∈ Λ, ∃ l, y = weierstrassPIdentity l) (b : toLexInProof ν 2) :
    DetIdentityCondition Λ ((16 : ℝ) • mvPolynomialEqAeval b) := fun y hy => by
  obtain ⟨l, rfl⟩ := hΛ y hy
  rw [SpanBoundArithmeticActionCondition.wittVectorIdentity, smul_smul, SpanBoundArithmeticActionCondition.symIdentity, SpanBoundArithmeticActionCondition.symEqSub]
  generalize (SpanBoundArithmeticActionCondition.up b).1 ⬝ᵥ l.2 - (SpanBoundArithmeticActionCondition.up b).2 ⬝ᵥ l.1 = n
  exact ⟨8 * n, by push_cast; ring⟩

omit [DecidableEq ν] in
theorem DetIdentityCondition.add {Λ : AddSubgroup (V ν)} {b b' : V ν} (h : DetIdentityCondition Λ b) (h' : DetIdentityCondition Λ b') : DetIdentityCondition Λ (b + b') :=
  fun y hy => (h y hy).elim fun n e => (h' y hy).elim fun n' e' =>
    ⟨n + n', by rw [SpanBoundArithmeticActionCondition.symIdentity_8, e, e', Int.cast_add]⟩

theorem subMembership_18 {Ω : Matrix ν ν ℂ} (h : subringMvPolynomial Ω) {Λ : AddSubgroup (V ν)} (hΛ : ∀ y ∈ Λ, ∃ l, y = weierstrassPIdentity l)
    {a a' : V ν} {c : ℂ} (k : ∀ t, DetIdentityCondition Λ ((16 : ℝ) • t) →
      algebraicIndependentEqZero 1 t (intermediateFieldInProof Ω) ((16 : ℝ) • a) = c * algebraicIndependentEqZero 1 t (intermediateFieldInProof Ω) ((16 : ℝ) • a')) : a - a' ∈ Λ := by
  have e (y : V ν) : ((2 : ℕ) : ℝ) • (8 : ℝ) • y = (16 : ℝ) • y := by
    rw [smul_smul]
    norm_num
  obtain ⟨l, hl⟩ := h.injectiveInlIdentity (a := (8 : ℝ) • a) (a' := (8 : ℝ) • a') (c := c)
    (funext fun b => by simpa only [ThetaCharacteristics.K.inlIdentity, e, Pi.smul_apply, smul_eq_mul] using k _ (smulSmulSymIdentity hΛ b))
  have e' : (16 : ℝ) • a = (16 : ℝ) • a' + weierstrassPIdentity ((2 : ℤ) • l) := by
    rw [← e, hl, smul_add, e, SpanBoundArithmeticActionCondition.symEq]
    norm_num
  have key (t) (ht : DetIdentityCondition Λ ((16 : ℝ) • t)) : (-1 : ℂ) ^ (((2 : ℤ) • l).1 ⬝ᵥ ((2 : ℤ) • l).2) *
      ex (-(sym (weierstrassPIdentity ((2 : ℤ) • l)) ((16 : ℝ) • a') : ℝ)) * ex ((2 * sym t (weierstrassPIdentity ((2 : ℤ) • l)) : ℝ) : ℂ) = c := by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (h.valueNeZero_10 even_two two_ne_zero ((2 : ℝ)⁻¹ • ((16 : ℝ) • a' + t)))
    have h₁ := k (t + mvPolynomialEqAeval b) (smul_add (16 : ℝ) t _ ▸ ht.add (smulSmulSymIdentity hΛ b))
    have h₂ : algebraicIndependentEqZero 1 (t + mvPolynomialEqAeval b) (intermediateFieldInProof Ω) ((16 : ℝ) • a') ≠ 0 := mul_ne_zero (SpanBoundArithmeticActionCondition.valueNeZero _) fun z => hb (by
      simp [ThetaCharacteristics.K.inlIdentity, algebraicIndependentEqZero, smul_smul, add_assoc, z])
    rw [e', intermediateFieldEqSym h, mul_left_inj' h₂] at h₁
    rw [← h₁, SpanBoundArithmeticActionCondition.symIdentity_8, SpanBoundArithmeticActionCondition.wittVectorIdentity, SpanBoundArithmeticActionCondition.symIdentity _ _ (_⁻¹), SpanBoundArithmeticActionCondition.symEq, SpanBoundArithmeticActionCondition.symIdentity_3 (weierstrassPIdentity _), SpanBoundArithmeticActionCondition.symEqSub]
    generalize (SpanBoundArithmeticActionCondition.up b).1 ⬝ᵥ l.2 - (SpanBoundArithmeticActionCondition.up b).2 ⬝ᵥ l.1 = n
    congr 1
    refine (SpanBoundArithmeticActionCondition.mulOneMulRightCancelEq n ?_).symm
    push_cast
    ring
  refine xMembership_14 hΛ fun b hb => ?_
  have h₁ := (key ((16 : ℝ)⁻¹ • b) (by simpa [smul_smul] using hb)).trans
    (key 0 fun y _ => ⟨0, by simp [sym]⟩).symm
  rw [mul_right_inj' (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (SpanBoundArithmeticActionCondition.valueNeZero _))] at h₁
  obtain ⟨n, hn⟩ := rEqK (h₁.trans (by simp [sym, ex]))
  refine ⟨n, ?_⟩
  rw [← hn, ← sub_eq_iff_eq_add'.2 e', ← smul_sub, SpanBoundArithmeticActionCondition.symIdentity, SpanBoundArithmeticActionCondition.symIdentity_3, inv_mul_cancel_left₀ (by norm_num)]

end ExplicitAbelianVarieties

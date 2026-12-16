module

public import P.Framework.DyadicCycleBound.EqualityGadgets.Deduction
public import P.Framework.DyadicCycleBound.EqualityGadgets.DPort

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {l T T' z D₀ finsuppAntidiagIffDegree km σ₁ valInProof_36 : ℕ} [hz : Fact (2 ≤ z)] {𝓜 : IntermediateFieldBaseSubmoduleSum l} {vanishingIdealMvPolynomial : Val}
  {Pl U C : Type} [Fintype Pl]
  [Fintype U] [Fintype C]

abbrev existsSubalgebraSingle (h : RelativeInequalityAtSubmodule 𝓜 vanishingIdealMvPolynomial) (D₀ finsuppAntidiagIffDegree z : ℕ) [Fact (2 ≤ z)] (P : FrameFrameNormData) (p : AddMonoidAlgebraData) (km σ₁ valInProof_36 : ℕ)
    {submoduleInProof_23 : Type} [Fintype submoduleInProof_23] (f : (submoduleInProof_23 → submoduleInProof_6 l) → submoduleInProof_3) : SubmoduleFinAttributeCandData :=
  ⟨relativeInequalityAtMono h D₀ finsuppAntidiagIffDegree, submoduleInProof_23, z, ⟨1, 0, z, .refl _, le_rfl⟩, P, p, 0, km, σ₁, valInProof_36, f⟩

def argInProof_2.optionEquivLeftEqAeval_3 {A : Type} (ε : zMod T' × zMod l ≃+ zMod T) (arg : C → A → zMod T × (Pl ⊕ U))
    (φ : C → (A → F) → submoduleInProof_3) (t₀ : A) : argInProof_2 C A Pl U → Bool → (Option A → submoduleInProof_6 l) → submoduleInProof_3
  | .inl c, false => fun a => adjoinEqTop (a (some c.2) = a none)
  | .inl c, true => if c.2 = t₀ then
      fun a => ∏ q, φ c.1 fun r => a (some r) (q + (ε.symm (arg c.1 r).1).2) else 1
  | .inr _, _ => 1

lemma argInProof_2.argEqInl {A : Type} [Fintype A] (ε : zMod T' × zMod l ≃+ zMod T)
    (arg : C → A → zMod T × (Pl ⊕ U)) (φ : C → (A → F) → submoduleInProof_3) (t₀ : A)
    (a : argInProof_2 C A Pl U × zMod T' → Option A → submoduleInProof_6 l) :
    ∏ v, ∏ b, argInProof_2.optionEquivLeftEqAeval_3 ε arg φ t₀ v.1 b (a v) =
      adjoinEqTop (∀ c t g, a (.inl (c, t), g) (some t) = a (.inl (c, t), g) none) *
      ∏ g, ∏ c, ∏ q, φ c fun r => a (.inl (c, t₀), g) (some r) (q + (ε.symm (arg c r).1).2) := by
  rw [Fintype.prod_prod_type_right]
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool, argInProof_2.optionEquivLeftEqAeval_3, prod_ite_eq',
    mem_univ, if_true, ite_apply, Pi.one_apply, prod_const_one, mul_one, prod_mul_distrib, prodIdentity]
  rw [mul_comm]
  exact congrArg₂ _ (propextExactsEq ⟨fun h c t g => h g (c, t), fun h g addBound_2 => h addBound_2.1 addBound_2.2 g⟩) rfl

lemma cardEqAdd_13 : card (@NumberFieldFinrankCondition_4 vanishingIdealMvPolynomial) = vanishingIdealMvPolynomial.a + 3 := by
  simp [NumberFieldFinrankCondition_4, add_comm]

lemma submoduleGtArg (h : RelativeInequalityAtSubmodule 𝓜 vanishingIdealMvPolynomial) (hm : 2 * 2 ^ l ≤ finsuppAntidiagIffDegree) (ha : vanishingIdealMvPolynomial.a + 3 ≤ z) {P : FrameFrameNormData} {p : AddMonoidAlgebraData}
    (hV : vanishingIdealMvPolynomial.SubringLamCondition D₀ 0 P.i₀) (ε : zMod T' × zMod l ≃+ zMod T) (arg : C → @NumberFieldFinrankCondition_4 vanishingIdealMvPolynomial → zMod T × (Pl ⊕ U))
    (rel : C → @MatrixOverCondition vanishingIdealMvPolynomial) {f : (zMod T → Pl → F) → submoduleInProof_3}
    (hf : ∀ x, f x = ∑ u : zMod T → U → F, ∏ g, ∏ c, @MatrixOverCondition.ev vanishingIdealMvPolynomial (rel c) fun t =>
      Sum.elim (x (g + (arg c t).1)) (u (g + (arg c t).1)) (arg c t).2)
    {σ : Equiv.Perm (argInProof_2 C (@NumberFieldFinrankCondition_4 vanishingIdealMvPolynomial) Pl U)} {ρ : Equiv.Perm (@NumberFieldFinrankCondition_4 vanishingIdealMvPolynomial)}
    (s1 : ∀ p, argInProof_2.inrGt_3 arg (σ p) = argInProof_2.inrGt_3 arg p)
    (s2 : ∀ (β : Type) (w : _ → β), (∀ p, w p = w (σ p)) →
      ∀ p q, argInProof_2.inrGt_3 arg q = argInProof_2.inrGt_3 arg p → w p = w q)
    (r2 : ∀ (β : Type) (w : _ → β), (∀ t, w t = w (ρ t)) → ∀ t t', w t = w t')
    (TwoFamGenSymData : (Empty → F) → Prop)
    {f' : (Pl × zMod T' → submoduleInProof_6 l) → submoduleInProof_3}
    (hf' : ∀ x, f' x = f fun g q => x (q, (ε.symm g).1) (ε.symm g).2) :
    mvPolynomialInProof_2 (existsSubalgebraSingle h D₀ finsuppAntidiagIffDegree z P p km σ₁ valInProof_36 f') 0 (card (argInProof_2 C (@NumberFieldFinrankCondition_4 vanishingIdealMvPolynomial) Pl U × zMod T') * (vanishingIdealMvPolynomial.a + 6))
      TwoFamGenSymData (fun _ => f')
      fun _ (a : argInProof_2 C (@NumberFieldFinrankCondition_4 vanishingIdealMvPolynomial) Pl U × zMod T' → Option (@NumberFieldFinrankCondition_4 vanishingIdealMvPolynomial) → submoduleInProof_6 l) =>
        adjoinEqTop ((∀ p g, a (p, g) none = a (σ p, g + (argInProof_2.existsMvPolynomialAeval ε arg p - argInProof_2.existsMvPolynomialAeval ε arg (σ p))) none) ∧
          ∀ p g r, a (p, g) (some r) = a (argInProof_2.aevalIdentity_12 ρ p, g) (some r)) := by
  have hz' := hz.out
  refine ⟨Bool, inferInstance, fun v i _ => argInProof_2.mulEqDiagonal v i,
    fun v b _ => argInProof_2.optionEquivLeftEqAeval_3 ε arg (fun c => (rel c).ev) (.inl 0) v.1 b,
    by simp [RealDepData.logHeightLeFinrank_2, cardEqAdd_13]; omega, by simp [RealDepData.logHeightLeFinrank_2]; omega,
    fun _ _ => (idealMvPowerSeries.const _).mono (by simp [RealDepData.logHeightLeFinrank_2]) zero_le',
    fun _ _ => (idealMvPowerSeries.const _).mono (by simp [RealDepData.logHeightLeFinrank_2]) zero_le',
    ?_, ?_, fun _ o => argInProof_2.existsInrInl_2 o, ?_⟩
  · rintro ⟨c | p, g⟩ (_ | _) κ
    · exact RelativeInequalityAtCondition_3.eq h _ _
    · dsimp only [argInProof_2.optionEquivLeftEqAeval_3]
      split_ifs
      · exact RelativeInequalityAtCondition_3.cardEqAlgebraMap h hV hm (rel c.1) some _
      · exact RelativeInequalityAtCondition_3.ackMembership
    all_goals exact RelativeInequalityAtCondition_3.ackMembership
  · intro κ _
    refine (sum_le_card_nsmul _ _ (vanishingIdealMvPolynomial.a + 6) fun v _ => ?_).trans (by rw [card_univ, smul_eq_mul])
    unfold subgroupEquivEval
    refine (Nat.add_le_add (card_le_univ _) (card_le_univ _)).trans ?_
    simp only [Fintype.card_option, Fintype.card_bool, cardEqAdd_13]
    omega
  · intro κ x
    simp only [hf', hf]
    rw [Fintype.sum_congr _ _ fun u => (argInProof_2.argInlEqElim ε arg x (fun c => (rel c).ev) (.inl 0) u).symm,
      argInProof_2.argInlEqDeduction ε arg x s1 s2 r2 fun a => ∏ g, ∏ c, ∏ q, (rel c).ev fun r =>
        a (.inl (c, .inl 0), g) (some r) (q + (ε.symm (arg c r).1).2)]
    refine Fintype.sum_congr _ _ fun a => ?_
    rw [prod_mul_distrib, prodIdentity, argInProof_2.argEqInl, ← mul_assoc, mulIdentity_11, mul_right_comm, mulIdentity_11]
    exact congrArg (· * _) (propextExactsEq ⟨fun h => ⟨⟨h.sat, h.own⟩, h.var, h.fac⟩,
      fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩⟩)

lemma cardBound_176 {A : Type} [Fintype A] {y : ℕ} (hA : 3 ≤ card A) (hy : 1 ≤ y) (hP : card Pl ≤ y)
    (hU : card U ≤ y) (hC : card C ≤ y) : card (argInProof_2 C A Pl U) ≤ 2 * card A * y := by
  simp only [argInProof_2, Fintype.card_sum, Fintype.card_prod, Fintype.card_option]
  nlinarith [mul_le_mul_of_nonneg_right hC (Nat.zero_le (card A)),
    mul_le_mul_of_nonneg_right hA (Nat.zero_le y)]

theorem elimInr_14 (h : RelativeInequalityAtSubmodule 𝓜 vanishingIdealMvPolynomial) (hm : 2 * 2 ^ l ≤ finsuppAntidiagIffDegree) (ha : vanishingIdealMvPolynomial.a + 3 ≤ z) {P : FrameFrameNormData} {p : AddMonoidAlgebraData}
    (hV : vanishingIdealMvPolynomial.SubringLamCondition D₀ 0 P.i₀) {D : Type} [Fintype D] (hD : 4 ≤ card D)
    (ε : zMod T' × zMod l ≃+ zMod T) {y : ℕ}
    (hy : 1 ≤ y) (hP : card Pl ≤ y) {f : (zMod T → Pl → F) → submoduleInProof_3} (hf : @subalgebraInProof_7 vanishingIdealMvPolynomial _ _ y f) {B : ℕ}
    (hB : B = card D * (2 * ((vanishingIdealMvPolynomial.a + 3) ^ 2 * y * 2 ^ T'))) :
    submoduleInProof_10 (existsSubalgebraSingle h D₀ finsuppAntidiagIffDegree z P p km σ₁ valInProof_36 fun x : Pl × zMod T' → submoduleInProof_6 l =>
             f fun g q => x (q, (ε.symm g).1) (ε.symm g).2)
      0 D 0 B (vanishingIdealMvPolynomial.a + 3) (2 * (vanishingIdealMvPolynomial.a + 3) * y) T' B (B ^ 2) := by
  subst hB
  obtain ⟨U, C, _, _, arg, rel, hU, hC, hf⟩ := hf
  obtain ⟨σ, s1, s2⟩ := existsEquivPerm_3 (argInProof_2.inrGt_3 (Pl := Pl) arg)
  obtain ⟨ρ, r2⟩ := existsEquivPerm (@NumberFieldFinrankCondition_4 vanishingIdealMvPolynomial)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Bool) (β := D) (by simp; omega)
  obtain ⟨β, hβ⟩ : ∃ β : D → Bool, β.Surjective := ⟨_, Function.invFun_surjective e.injective⟩
  let en : Fin (vanishingIdealMvPolynomial.a + 3) ≃ @NumberFieldFinrankCondition_4 vanishingIdealMvPolynomial := (Fintype.equivFinOfCardEq cardEqAdd_13).symm
  have hX : card (argInProof_2 C (@NumberFieldFinrankCondition_4 vanishingIdealMvPolynomial) Pl U) ≤ 2 * (vanishingIdealMvPolynomial.a + 3) * y := by
    have := cardBound_176 (A := @NumberFieldFinrankCondition_4 vanishingIdealMvPolynomial) (by rw [cardEqAdd_13]; omega) hy hP hU hC
    rwa [cardEqAdd_13] at this
  let π' := fun b : Bool => Equiv.prodShear (cond b (argInProof_2.aevalIdentity_12 ρ) σ)
    fun p => Equiv.addRight (cond b 0 (argInProof_2.existsMvPolynomialAeval ε arg p - argInProof_2.existsMvPolynomialAeval ε arg (σ p)))
  let cell : Bool → Fin z → Option (@NumberFieldFinrankCondition_4 vanishingIdealMvPolynomial) := fun b j =>
    cond b (if hj : j.1 < vanishingIdealMvPolynomial.a + 3 then some (en ⟨j, hj⟩) else none) none
  have hXB : card (argInProof_2 C (@NumberFieldFinrankCondition_4 vanishingIdealMvPolynomial) Pl U × zMod T') * (vanishingIdealMvPolynomial.a + 3) ≤
      2 * ((vanishingIdealMvPolynomial.a + 3) ^ 2 * y * 2 ^ T') := by
    rw [Fintype.card_prod, show card (zMod T') = 2 ^ T' by simp]
    nlinarith [Nat.mul_le_mul_right (2 ^ T') hX]
  refine ⟨_, inferInstance, ⟨(.inr none, 0)⟩, fun k => π' (β k),
    card D * card (argInProof_2 C (@NumberFieldFinrankCondition_4 vanishingIdealMvPolynomial) Pl U × zMod T') * ((vanishingIdealMvPolynomial.a + 3 : ℕ) : ℝ) ^ 2, ?_,
    ⟨_, inferInstance, Equiv.refl _, hX, fun k => addIdentity_146.2 ⟨_,
      fun p => cond (β k) 0 (argInProof_2.existsMvPolynomialAeval ε arg p - argInProof_2.existsMvPolynomialAeval ε arg (σ p)),
      fun _ _ => rfl⟩⟩,
    ⟨Empty, Option (@NumberFieldFinrankCondition_4 vanishingIdealMvPolynomial), inferInstance, inferInstance, fun k _ => cell (β k),
      fun k _ _ => cond (β k) (vanishingIdealMvPolynomial.a + 3) 1, nofun, _, by simp, DepSubmoduleSubgroupEquivDepData.reflImpl _, ?_,
      fun _ _ => MonoCondition.const _,
      fun k _ _ => by show cond _ _ _ ≤ _; cases β k <;> simp, fun ω _ => ?_⟩, ?_⟩
  · exact_mod_cast (Nat.le_mul_of_pos_right _ (by omega)).trans
      ((Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.mul_le_mul_left _ hXB))
  · refine ((submoduleGtArg h hm ha hV ε arg rel hf s1 s2 r2 _ fun _ => rfl).mono le_rfl ?_).congr
      fun ω a => propextExactsEq ?_
    · refine le_trans ?_ (Nat.mul_le_mul_right _ (show 2 ≤ card D by omega))
      nlinarith
    refine ⟨fun H => ⟨fun p g => ?_, fun p g r => ?_⟩, fun ⟨H1, H2⟩ k ⟨p, g⟩ j hj => ?_⟩
    · obtain ⟨k, hk⟩ := hβ false
      simpa [valuationLtOne_3, hk, cell, π'] using H k (p, g) ⟨0, by show 0 < z; omega⟩ (by simp [hk])
    · obtain ⟨k, hk⟩ := hβ true
      simpa [valuationLtOne_3, hk, cell, π', en] using
        H k (p, g) ⟨(en.symm r).1, by show _ < z; have := (en.symm r).2; omega⟩ (by simp [hk])
    · cases hk : β k
      · simpa [valuationLtOne_3, hk, cell, π'] using H1 p g
      · simp only [hk, cond_true] at hj
        simpa [valuationLtOne_3, hk, cell, π', hj] using H2 p g _
  · have : ∀ k, cond (β k) (vanishingIdealMvPolynomial.a + 3) 1 ≤ vanishingIdealMvPolynomial.a + 3 := fun k => by
      cases β k <;> simp
    exact (sum_le_sum fun k _ => sum_le_sum fun o _ =>
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 (this k)) 2).trans (by simp [mul_assoc])
  · have := Nat.cast_le (α := ℝ).2
      (pow_le_pow_left₀ zero_le' (Nat.mul_le_mul_left (card D) hXB) 2)
    push_cast at this ⊢
    nlinarith [this]
end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction

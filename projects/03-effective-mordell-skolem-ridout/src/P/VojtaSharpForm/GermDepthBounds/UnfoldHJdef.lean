import P.VojtaSharpForm.GermDepthBounds.Depth

noncomputable section
namespace Arithmetic.V.SharpForm
open NumberField Module Height Arithmetic.V.EffectiveForm
open Fintype (card)

namespace LangCondition_12

theorem sizeBound_2 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem sizeBound_3 (L : ℕ) : L ≤ size L :=
  Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le

theorem dimPos (a k : ℕ) : 0 < dimInProof a k := by unfold dimInProof; positivity

theorem dimBound_2 (a : ℕ) {k k' : ℕ} (h : k ≤ k') : dimInProof a k ≤ dimInProof a k' :=
  Nat.pow_le_pow_right (by omega) h

theorem exceptionalInProof {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : e ≤ e')
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  refine ⟨H, hH, ?_, hz⟩
  unfold Bounded at hb ⊢
  exact ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem powBoundInProof_646 (a β : ℕ) : a ^ 2 ≤ arithmeticInProof_35 a β := by
  unfold arithmeticInProof_35
  calc a ^ 2 ≤ (a + 11) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + 11) ^ 163 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ ≤ (a + 11) ^ 163 * (β + 1) := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ 2 ^ ((a + 11) ^ 163 * (β + 1)) := Nat.lt_two_pow_self.le

theorem valuePos_283 (a β : ℕ) : 0 < arithmeticInProof_35 a β := by
  unfold arithmeticInProof_35
  positivity

theorem unfoldLeRflLe_4 (hM : LogFinInfCondition) (a β : ℕ) : arithmeticInProof_35 a β ≤ arithmeticExplicitInequalities_2 a β := by
  unfold arithmeticExplicitInequalities_2
  exact (hM.1 0 0 _ _ le_rfl le_rfl).2.2.1.trans (Nat.le_self_pow (by norm_num) _)

theorem depthPos (hM : LogFinInfCondition) (a β : ℕ) : 0 < depth a β := by
  unfold depth
  exact Nat.mul_pos (dimPos _ _) (hM.1 _ _ _ _ le_rfl le_rfl).2.2.2.2.1

theorem dimLeDepth (hM : LogFinInfCondition) (a β : ℕ) : dimInProof (arithmeticExplicitInequalities_2 a β) 3 ≤ depth a β := by
  unfold depth
  exact (dimBound_2 _ (by norm_num)).trans
    (Nat.le_mul_of_pos_right _ (hM.1 _ _ _ _ le_rfl le_rfl).2.2.2.2.1)

theorem depthBound_9 (hM : LogFinInfCondition) {a β n : ℕ} (hn : n ≤ a ^ 2) :
    depth a β ^ (2 * n + 2) * arithmeticExplicitInequalities_2 a β ≤ depthInProof_12 a β := by
  unfold depthInProof_12
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (depthPos hM a β) (by omega))

theorem powBoundInProof_1011 (hM : LogFinInfCondition) (a β : ℕ) : a ^ 2 ≤ depthInProof_12 a β :=
  ((powBoundInProof_646 a β).trans (unfoldLeRflLe_4 hM a β)).trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (depthPos hM a β)))

end LangCondition_12

open LangCondition_12 in
theorem unfoldHJdef : LangCondition_12 := by
  unfold LangCondition_12
  intro hMin _ sumElimInProof_5 hM depthInProof_20 hTypeInProof_9
  unfold NumberFieldMvPolynomialCondition_112
  intro F σ _ _ _ _ a β r R x V hP hJImpl
  generalize hJdef : ∑ i, logHeight₁ (x (.inl i)) = J at hJImpl ⊢
  have hdim : card σ + finrank ℚ F ≤ a := by
    unfold CardFinrankCondition at hP
    exact hP.1
  have hτ : card (σ × Fin (finrank ℚ F)) ≤ a ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hBallMembership : a ^ 2 ≤ arithmeticExplicitInequalities_2 a β := (powBoundInProof_646 a β).trans (unfoldLeRflLe_4 hM a β)
  have hpos : 0 < arithmeticExplicitInequalities_2 a β := (valuePos_283 a β).trans_le (unfoldLeRflLe_4 hM a β)
  have hE := depthBound_9 (β := β) hM hτ
  obtain ⟨germInProof_17, hs0, hMaxNonnegativeEqBy⟩ := sumElimInProof_5.2
  have h0 := hMaxNonnegativeEqBy (arithmeticExplicitInequalities_2 a β) (arithmeticExplicitInequalities_2 a β)
    (depth a β ^ (2 * card (σ × Fin (finrank ℚ F)) + 2) * arithmeticExplicitInequalities_2 a β) J le_rfl hpos
    (le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (sizeBound_2 hE)) hJImpl)
  obtain ⟨𝒢', ε, c, X', L', -, -, hL', -, hc, hT, maxNonnegative_10⟩ :=
    depthInProof_20 germInProof_17 (arithmeticExplicitInequalities_2 a β) 2 (arithmeticExplicitInequalities_2 a β) (depth a β) J (σ × Fin (finrank ℚ F)) (minpolyInl x)
      (by rw [hs0, zero_add]; exact hτ.trans hBallMembership) (dimLeDepth hM a β) h0
  have isPreconnectedInProof_12 : ∀ k, 𝒢'.T k ∈ Set.range c := by
    intro k
    apply hT
    rintro ⟨i, -⟩
    have := i.isLt
    omega
  have hh : ∀ k, logHeight₁ (minpolyInl x k) ≤ 2 * J := by
    rintro ⟨i, m⟩
    have hminImpl := hMin F (x (.inl i)) m
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    simp only [AbcStatement.ht, finrank_self, Nat.cast_one, div_one] at hminImpl
    rw [mul_add, mul_div_cancel₀ _ hd.ne', mul_one] at hminImpl
    have hi : logHeight₁ (x (.inl i)) ≤ J :=
      hJdef ▸ Finset.single_le_sum (fun j _ => zero_le_logHeight₁ (x (.inl j))) (Finset.mem_univ i)
    have ha : (finrank ℚ F : ℝ) ≤ J := by
      refine le_trans ?_ hJImpl
      exact_mod_cast (show finrank ℚ F ≤ 2 ^ size (depthInProof_12 a β) by
        calc finrank ℚ F ≤ a ^ 2 := (by omega : finrank ℚ F ≤ a).trans (Nat.le_self_pow (by norm_num) a)
          _ ≤ depthInProof_12 a β := powBoundInProof_1011 hM a β
          _ ≤ size (depthInProof_12 a β) := sizeBound_3 _
          _ ≤ 2 ^ size (depthInProof_12 a β) := Nat.lt_two_pow_self.le)
    change logHeight₁ ((minpoly ℚ (x (.inl i))).coeff m) ≤ 2 * J
    linarith
  rcases hTypeInProof_9 F σ a β X' L' r J R x V 𝒢' c hP maxNonnegative_10 isPreconnectedInProof_12 (fun k => ⟨(hc k).1, (hc k).2, hh k⟩) with hx | hx
  · left
    refine exceptionalInProof (Nat.pow_le_pow_right (by norm_num) (sizeBound_2 ?_)) hx
    calc depth a β * L' ≤ depth a β * (depth a β ^ (2 * card (σ × Fin (finrank ℚ F)) + 1) * arithmeticExplicitInequalities_2 a β) :=
          Nat.mul_le_mul_left _ hL'
      _ = depth a β ^ (2 * card (σ × Fin (finrank ℚ F)) + 2) * arithmeticExplicitInequalities_2 a β := by ring
      _ ≤ depthInProof_12 a β := hE
  · exact Or.inr hx

end Arithmetic.V.SharpForm

import P.PointedCurveHeights.FamilyHeightBounds.PairDiscLe
import P.PointedCurveHeights.FamilyHeightBounds.ReduceLogBound

noncomputable section
namespace Arithmetic.SmoothCurve
open MilnorWood Module NumberField Polynomial

theorem degSum {G G' : ℕ → ℕ} (fin : FiniteBad) (uniformMordellCountSharpEqRoot : PerfectFieldPairCondition) (le : ∀ s, G' s ≤ G s)
    (lines : ∀ s : ℕ, ∀ n ≤ s, LineHeightWith n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (G s))
    (baseIdealMembership : ∀ s g n : ℕ, 0 < g → g + n ≤ s → PairHeightAt g n s (1 / (s + 1)) (G' s)) : DiscMordell G := by
  intro s F _ _ P deg sum
  have one : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have key (B : ℕ) (hB : B ≤ G s) : bound (fin F P).toFinset (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) B ≤
      finrank ℚ F * ((1 + 1 / (s + 1)) * P.conductor + G s) := by
    rw [(finEqFinrank (fin F P) _ _).2, mul_add (finrank ℚ F : ℝ)]
    exact add_le_add le_rfl ((Nat.cast_le.2 hB).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) one))
  have good := (finEqFinrank (fin F P) 0 0).1
  refine ⟨fun E _ _ _ u f n α hu hf => ?_, fun j I pos hj hI => ?_⟩
  · have card : n = P.degree := by
      rw [← (((uniformMordellCountSharpEqRoot F).1 P).2 u f hu).2, ← natDegree_map (algebraMap F E), hf, natDegree_finsetProd_X_sub_C_eq_card]
      simp
    have := (div_le_iff₀' (Nat.cast_pos.2 finrank_pos)).1
      ((lines s n (by omega) F E P u f α _ deg hu hf good).trans (key _ le_rfl))
    rwa [← mul_assoc, ← Nat.cast_mul, mul_comm (finrank F E), finrank_mul_finrank] at this
  · obtain ⟨E, _, _, _, χ, μ, ν, h₁, h₂, h₃, h₄, h₅, h₆⟩ := baseIdealMembership s _ _ pos sum F P j I _ deg rfl rfl hj hI good
    exact ⟨E, _, ‹_›, _, χ, μ, ν, h₁, h₂, h₃, h₄, h₅,
      h₆.trans (mul_le_mul_of_nonneg_left (key _ (le s)) (Nat.cast_nonneg _))⟩

theorem reducePres {G : ℕ → ℕ} (rangeIdentity_21 : WeilOfDiscs) (metricStrictBound : DiscMordell G) : SharpMordellWith G := by
  rintro γ n hn hyp h ⟨Φ, ν, ν', s, r, k, c, reduceInProof, -, hk, presImpl, all⟩
  obtain ⟨c', hc⟩ := rangeIdentity_21 γ (n - 1) (by omega) Φ ν ν' s r k reduceInProof hk presImpl
  refine ⟨c + c', fun d F _ _ deg le P gen card => ?_⟩
  obtain ⟨w, hw, isOpenMemTarget⟩ := all F P gen card
  linarith [(abs_le.1 isOpenMemTarget).2, hc F P w gen hw _ (metricStrictBound d F P deg (by omega))]

theorem xLeJump {G : ℕ → ℕ} (h : ∀ b, b < G b) (b : ℕ) : G b ≤ V.EffectiveForm.jump G b := by
  have le (n b : ℕ) : b ≤ G^[n] b := Function.id_le_iterate_of_id_le (fun b => (h b).le) n b
  have pos : 0 < G^[99] b := ((Nat.zero_le b).trans_lt (h b)).trans_le (le 98 (G b))
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.2 pos
  rw [V.EffectiveForm.jump, hn]
  exact le n (G b)

theorem addBound_342 (n b : ℕ) : nestedBound n b ≤ nestedBound (n + 1) b := by
  have succ (n : ℕ) : nestedBound (n + 1) = V.EffectiveForm.jump (nestedBound n) := Function.iterate_succ_apply' _ _ _
  have lt (n : ℕ) : ∀ b, b < nestedBound n b := by
    induction n with
    | zero => exact fun b => (Nat.le_add_right b 5).trans_lt (lt_ack_right _ _)
    | succ n ih => exact fun b => succ n ▸ (ih b).trans_le (xLeJump ih b)
  exact succ n ▸ xLeJump (lt n) b

end Arithmetic.SmoothCurve

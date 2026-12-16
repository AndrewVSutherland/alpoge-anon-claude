import P.VojtaSharpForm.GermDepthBounds.TowerConditionTowerCondition

noncomputable section
namespace Arithmetic.V.SharpForm
open NumberField Module Arithmetic.V.EffectiveForm Arithmetic.CompleteVarieties
open AbcStatement (tower)

namespace TowerConditionArithmeticCondition_2

private theorem exceptionalInProof {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : e ≤ e')
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem errInProof_12 {e e' : ℕ → ℕ → ℕ} {err err' : ℕ → ℕ → ℝ → ℝ} (h : NumberFieldDimCondition_4 e err)
    (he : ∀ g d, e g d ≤ e' g d) (hErrBound : ∀ g d L, 1 ≤ d → 0 ≤ L → err g d L ≤ err' g d L) :
    NumberFieldDimCondition_4 e' err' := by
  intro g k _ _ V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F _ _ _ P hP
  rcases h g k V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F P hP with hx | hb
  · exact Or.inl (exceptionalInProof (he _ _) hx)
  · refine Or.inr fun c T D hh hc hD =>
      (hb c T D hh hc hD).trans (add_le_add le_rfl (hErrBound _ _ _ ?_ ?_))
    · exact Module.finrank_pos
    · apply Real.log_nonneg
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private theorem errInProof_6 {e e' : ℕ → ℕ → ℕ → ℕ} {err err' : ℕ → ℕ → ℕ → ℝ → ℝ} (h : NumberFieldDimCondition_2 e err)
    (he : ∀ g j d, e g j d ≤ e' g j d) (hErrBound : ∀ g j d L, 1 ≤ d → 0 ≤ L → err g j d L ≤ err' g j d L) :
    NumberFieldDimCondition_2 e' err' := by
  intro g j k _ _ V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F _ _ _ P hP
  rcases h g j k V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F P hP with hx | hb
  · exact Or.inl (exceptionalInProof (he _ _ _) hx)
  · refine Or.inr fun c T D hh hc hD =>
      (hb c T D hh hc hD).trans (add_le_add le_rfl (hErrBound _ _ _ _ ?_ ?_))
    · exact Module.finrank_pos
    · apply Real.log_nonneg
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private theorem sLePow (n : ℕ) : n ≤ 2 ^ n := (Nat.lt_two_pow_self (n := n)).le

private theorem powBoundInProof_1803 {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    2 ^ x + 2 ^ y ≤ 2 ^ (x + y) := by
  have h1 : 2 ≤ 2 ^ x := by simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) hx
  have h2 : 2 ≤ 2 ^ y := by simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) hy
  rw [pow_add]
  nlinarith

private theorem yLeTower : ∀ (h x : ℕ), x ≤ tower h x
  | 0, _ => le_rfl
  | h + 1, x => (yLeTower h x).trans (sLePow _)

private theorem monotoneTower : ∀ (h : ℕ) {x y : ℕ}, x ≤ y → tower h x ≤ tower h y
  | 0, _, _, hxy => hxy
  | h + 1, _, _, hxy => Nat.pow_le_pow_right (by norm_num) (monotoneTower h hxy)

private theorem towerBoundInProof_2 :
    ∀ (h : ℕ) {x y : ℕ}, 1 ≤ x → 1 ≤ y → tower h x + tower h y ≤ tower h (x + y)
  | 0, _, _, _, _ => le_rfl
  | h + 1, x, y, hx, hy =>
    (powBoundInProof_1803 (hx.trans (yLeTower h x)) (hy.trans (yLeTower h y))).trans
      (Nat.pow_le_pow_right (by norm_num) (towerBoundInProof_2 h hx hy))

private theorem towerBoundInProof_13 (h : ℕ) {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    tower (h + 1) x * tower (h + 1) y ≤ tower (h + 1) (x + y) := by
  change 2 ^ tower h x * 2 ^ tower h y ≤ 2 ^ tower h (x + y)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (towerBoundInProof_2 h hx hy)

private theorem towerIdentity_2 (h x : ℕ) : tower (h + 1) x = tower h (2 ^ x) := by
  induction h with
  | zero => rfl
  | succ h ih => exact congrArg (2 ^ ·) ih

private theorem towerIdentity_5 (x : ℕ) : tower 5 x = tower 4 (2 ^ x) := towerIdentity_2 4 x

private theorem oneLeLog_3 (g k : ℕ) : 1 ≤ dimInProof g k := by
  have : 0 < dimInProof g k := by unfold dimInProof; positivity
  omega

private theorem uniformBoundsLeCard {g b : ℕ} (h : g ≤ b) :
    10 ^ 4 * (b + 1) ^ 3 + dimInProof g 5 + dimInProof g 4 + 2 * b + 160 ≤ 2 * 10 ^ 15 * (b + 1) ^ 5 := by
  unfold dimInProof
  have hq : 1000 * (g + 1) ≤ 1000 * (b + 1) := by omega
  have hb : b ≤ b + 1 := by omega
  have hp : 1 ≤ b + 1 := by omega
  generalize b + 1 = p at hq hb hp ⊢
  have h5 : (1000 * (g + 1)) ^ 5 ≤ 1000 ^ 5 * p ^ 5 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hq 5
  have h4 : (1000 * (g + 1)) ^ 4 ≤ 1000 ^ 4 * p ^ 4 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hq 4
  have hPowEqPowLePowRight_2 : p ^ 4 ≤ p ^ 5 := Nat.pow_le_pow_right hp (by norm_num)
  have dualCondition_5 : p ^ 3 ≤ p ^ 5 := Nat.pow_le_pow_right hp (by norm_num)
  have depInProof_131 : p ≤ p ^ 5 := by simpa using Nat.pow_le_pow_right hp (show 1 ≤ 5 by norm_num)
  nlinarith

private theorem towerBoundInProof_30 {z z' x y j n : ℕ} (hz : 1 ≤ z) (hz' : 1 ≤ z') (he : z + z' = Nat.log 2 (j + 1) * x + y)
    (h : x + y ≤ n) : tower 4 z + tower 4 z' ≤ tower 3 ((j + 2) ^ n) := by
  have hl : 2 ^ Nat.log 2 (j + 1) ≤ j + 2 := (Nat.pow_log_le_self 2 (by omega)).trans (by omega)
  refine (towerBoundInProof_2 4 hz hz').trans ?_
  rw [he, towerIdentity_2 3]
  refine monotoneTower 3 (le_trans ?_ (Nat.pow_le_pow_right (by omega) h))
  rw [pow_add, pow_add, pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hl _) (Nat.pow_le_pow_left (by omega) _)

private theorem towerBoundInProof_25 {u c e y j : ℕ} (he : 1 ≤ e) (h : u + (c + 2) + e ≤ y) :
    tower 4 (2 ^ u * (2 ^ c + (Nat.log 2 (j + 1) + 1) + 1)) + tower 4 e ≤ tower 3 ((j + 2) ^ 2 ^ y) := by
  refine towerBoundInProof_30 (x := 2 ^ u) (y := 2 ^ u * (2 ^ c + 2) + e) (Nat.one_le_iff_ne_zero.mpr (by positivity)) he
    (by ring) ?_
  have h1 : 2 ^ u + 2 ^ u * (2 ^ c + 2) ≤ 2 ^ (u + (c + 2)) := by
    have : 0 < 2 ^ c := by positivity
    rw [pow_add, pow_add]
    nlinarith [Nat.zero_le (2 ^ u), Nat.mul_le_mul_left (2 ^ u) this]
  calc _ ≤ 2 ^ (u + (c + 2)) + 2 ^ e := by
        have := sLePow e
        omega
    _ ≤ 2 ^ (u + (c + 2) + e) := powBoundInProof_1803 (by omega) he
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h

private theorem towerLeAdd (g j d : ℕ) :
    towerInProof (g + d) (dimLog g j) + (d + 1) * tower 4 (dimInProof g 4) ≤ threeFold (g + d) j := by
  have h4 := oneLeLog_3 g 4
  have hm : (d + 1) * tower 4 (dimInProof g 4) ≤ tower 4 (d + 1 + dimInProof g 4) :=
    (Nat.mul_le_mul_right _ (yLeTower 4 (d + 1))).trans (towerBoundInProof_13 3 (by omega) h4)
  have hs := uniformBoundsLeCard (show g ≤ g + d by omega)
  rw [towerInProof, dimLog, threeFold]
  generalize 10 ^ 4 * (g + d + 1) ^ 3 = u at hs ⊢
  generalize 2 * 10 ^ 15 * (g + d + 1) ^ 5 = y at hs ⊢
  generalize dimInProof g 5 = c at hs ⊢
  generalize dimInProof g 4 = e at hs h4 hm ⊢
  exact (Nat.add_le_add_left hm _).trans (towerBoundInProof_25 (by omega) (by omega))

private theorem leSelfPowLe {b j : ℕ} (h : j ≤ b) : threeFold b j ≤ fiveExponentials b := by
  have hs : j + 2 + 2 * 10 ^ 15 * (b + 1) ^ 5 ≤ 10 ^ 16 * (b + 1) ^ 5 := by
    have : b + 1 ≤ (b + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
    generalize (b + 1) ^ 5 = q at this ⊢
    omega
  rw [threeFold, fiveExponentials]
  generalize 2 * 10 ^ 15 * (b + 1) ^ 5 = y at hs ⊢
  generalize 10 ^ 16 * (b + 1) ^ 5 = z at hs ⊢
  rw [towerIdentity_5, towerIdentity_2 3]
  refine monotoneTower 3 ((Nat.pow_le_pow_left (sLePow _) _).trans ?_)
  rw [← pow_mul]
  refine Nat.pow_le_pow_right (by norm_num) ((Nat.mul_le_mul_right _ (sLePow _)).trans ?_)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) hs

private theorem towerBoundInProof_40 (g : ℕ) : tower 3 (dimInProof g 3) ≤ tower 4 (dimInProof g 4) := by
  have h : dimInProof g 3 ≤ dimInProof g 4 := by
    unfold dimInProof
    exact Nat.pow_le_pow_right (by positivity) (by norm_num)
  exact (monotoneTower 3 h).trans (sLePow _)

private theorem addBound_736 {A B C E d : ℕ} (hB : B ≤ C) (h : A + (d + 1) * C ≤ E) :
    A + B ≤ E ∧ ∀ L : ℝ, L + A + ((d * C : ℕ) : ℝ) ≤ L + E := by
  rw [add_mul, one_mul] at h
  refine ⟨by omega, fun L => ?_⟩
  have h' : ((A + d * C : ℕ) : ℝ) ≤ (E : ℝ) := Nat.cast_le.2 (by omega)
  rw [Nat.cast_add] at h'
  linarith

end TowerConditionArithmeticCondition_2

open TowerConditionArithmeticCondition_2 in
theorem hbalancedTower : TowerConditionArithmeticCondition_2 := by
  intro hAD hbalanced hBC
  have h : ArithmeticCondition_32 :=
    errInProof_6 (hAD (fun n β d => towerInProof (n + d) β) (fun n β d L => L + towerInProof (n + d) β) hbalanced)
      (fun g j d => (addBound_736 (towerBoundInProof_40 g) (towerLeAdd g j d)).1)
      fun g j d L _ _ => (addBound_736 (towerBoundInProof_40 g) (towerLeAdd g j d)).2 L
  refine ⟨h, errInProof_12 h.errGt (fun g d => ?_) fun g d _ _ _ =>
    add_le_add le_rfl (Nat.cast_le.2 (leSelfPowLe (Nat.le_add_right g d))), hBC⟩
  rw [atSum]
  exact leSelfPowLe (Nat.le_add_right g d)

end Arithmetic.V.SharpForm

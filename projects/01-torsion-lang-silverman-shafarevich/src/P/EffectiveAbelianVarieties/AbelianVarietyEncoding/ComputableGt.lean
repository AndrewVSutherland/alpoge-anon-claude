import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.BoundedDegree

namespace ExplicitAbelianVarieties.AckCondition

open BotLtDvdMulTheory RealInnerProductSpaceRealInnerSmulTheory StarRingStarSubalgebraTheory
open private computableFactorial_4 from P.EffectiveAbelianVarieties.RiemannForms.MulEqFactorial2

attribute [local irreducible] Computable

attribute [local fun_prop] computableTowerConst computableInProof_2 computableFactorial
  computableFactorial_3 computableFactorial_9 computableFactorial_7 computableFactorial_4

@[fun_prop] theorem computableSum : Computable sumInProof_2 :=
  AlgebraicNumberSetting.affineHeightIdeal.computableGtSum (AlgebraicNumberSetting.affineHeightIdeal.map computableGtPow_2 (AlgebraicNumberSetting.affineHeightIdeal.computableGt_3 .snd))

@[fun_prop] theorem computableInProof_38 : Computable toRowsInProof := by
  unfold toRowsInProof
  fun_prop

@[fun_prop] theorem computableFactorial_19 : Computable factorialInProof_21 := by
  unfold factorialInProof_21
  fun_prop

@[fun_prop] theorem computableFactorial_23 : Computable factorialInProof_4 := by
  unfold factorialInProof_4
  fun_prop

@[fun_prop] theorem computableFactorial_16 : Computable factorialInProof_30 := by
  unfold factorialInProof_30
  fun_prop

@[fun_prop] theorem computableFactorial_6 : Computable factorialInProof_52 := by
  unfold factorialInProof_52
  fun_prop

@[fun_prop] theorem computableFactorial_22 : Computable factorialInProof_42 := by
  unfold factorialInProof_42
  fun_prop

@[fun_prop] theorem computableInProof_22 : Computable ackCondition_2 := by
  unfold ackCondition_2
  fun_prop

@[fun_prop] theorem computableInProof_24 : Computable ackCondition := by
  unfold ackCondition
  fun_prop

@[fun_prop] theorem computableFactorial_12 : Computable factorialInProof_29 := by
  unfold factorialInProof_29
  fun_prop

@[fun_prop] theorem computableFactorial_17 : Computable factorialInProof_33 := by
  unfold factorialInProof_33
  fun_prop

@[fun_prop] theorem computableFactorial_27 : Computable factorialInProof_38 := by
  unfold factorialInProof_38
  fun_prop

@[fun_prop] theorem computableSum_2 : Computable sumInProof_8 := by
  unfold sumInProof_8
  fun_prop

variable {α : Type} [Primcodable α] {b n S k : α → ℕ} (hb : Computable b) (hS : Computable S)
include hb hS

@[fun_prop] theorem computableGt_103 : Computable fun a => towerConstFactorial_2 (b a) (S a) := by
  unfold towerConstFactorial_2
  fun_prop

@[fun_prop] theorem computableGt_75 : Computable fun a => denseInProof (b a) (S a) := by
  unfold denseInProof
  fun_prop

@[fun_prop] theorem computableGt_95 : Computable fun a => actionInProof_2 (b a) (S a) := by
  unfold actionInProof_2
  fun_prop

@[fun_prop] theorem computableGt_96 : Computable fun a => framesInProof (b a) (S a) := by
  unfold framesInProof
  fun_prop

@[fun_prop] theorem computableGtFactorial_7 : Computable fun a => factorialInProof_12 (b a) (S a) := by
  unfold factorialInProof_12 factorialInProof_43
  fun_prop

@[fun_prop] theorem computableGtFactorial_6 (hk : Computable k) : Computable fun a => factorialInProof_44 (b a) (S a) (k a) := by
  unfold factorialInProof_44 ackConditionFactorial
  fun_prop

@[fun_prop] theorem computableGtSum_6 (hk : Computable k) : Computable fun a => sumInProof_5 (b a) (S a) (k a) := by
  simp only [sumInProof_5, ← sumInProof_2.eq_1]
  fun_prop

@[fun_prop] theorem computableGtRangeFactorial (hk : Computable k) :
    Computable fun a => rangeFactorial_4 (b a) (S a) (k a) := by
  have s : ∀ m (f : ℕ → ℕ), ∑ g ∈ .range m, f g = ((List.range m).map f).sum := fun _ _ => rfl
  simp only [rangeFactorial_4, s]
  fun_prop

variable (hn : Computable n)
include hn

@[fun_prop] theorem computableGt_21 : Computable fun a => towerConstFactorial (b a) (n a) (S a) := by
  simp only [towerConstFactorial]
  fun_prop

@[fun_prop] theorem computableGt_45 (hk : Computable k) :
    Computable fun a => framesInProof_2 (b a) (n a) (k a) (S a) := by
  unfold framesInProof_2
  fun_prop

@[fun_prop] theorem computableGt_113 (hk : Computable k) :
    Computable fun a => factorialTowerConst_2 (b a) (n a) (S a) (k a) := by
  have u : Computable fun B => B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + ackCondition B := by fun_prop
  have v : Computable fun x : ℕ × ℕ => x.2 + 3 ^ (towerConstImpl x.2 * (x.1 * x.1.factorial + x.1 + 1)) := by fun_prop
  have d : Computable fun a => (((16 * k a) ^ 2) ^ (2 * b a)).factorial * b a + (16 * k a) ^ 2 := by fun_prop
  have w : Computable fun a => factorialInProof_44 (b a) (S a) (k a) + (b a + b a + 1 + k a) := by fun_prop
  simpa only [factorialTowerConst_2] using u.comp (AlgebraicNumberSetting.affineHeightIdeal.add (AlgebraicNumberSetting.affineHeightIdeal.add (v.comp (hn.pair d))
    (v.comp (hn.pair (computableFactorial_23.comp (AlgebraicNumberSetting.affineHeightIdeal.add hb hk))))) w)

theorem computableGtFactorial_13 : Computable fun a => factorialInProof_59 (b a) (n a) (S a) := by
  unfold factorialInProof_59
  fun_prop

theorem computableGtFactorial_12 : Computable fun a => factorialInProof_22 (b a) (n a) (S a) := by
  have k := AlgebraicNumberSetting.affineHeightIdeal.instFactorialMax (computableGtFactorial_7 hb hS)
  have l := computableGt_96 hb k
  have B := computableGt_113 hb hS hn l
  have D := AlgebraicNumberSetting.affineHeightIdeal.add (AlgebraicNumberSetting.affineHeightIdeal.add (computableGt_45 hb B hn k)
    (AlgebraicNumberSetting.affineHeightIdeal.mul (AlgebraicNumberSetting.affineHeightIdeal.mul hn B) (AlgebraicNumberSetting.affineHeightIdeal.mul (.const 2) (AlgebraicNumberSetting.affineHeightIdeal.pow l (.const 2))))) B
  have u : Computable fun H => (H * H) ^ H * 2 ^ H * H ^ H + H := by fun_prop
  simpa only [factorialInProof_22] using
    AlgebraicNumberSetting.affineHeightIdeal.add (u.comp (AlgebraicNumberSetting.affineHeightIdeal.pow (.const 3) (AlgebraicNumberSetting.affineHeightIdeal.mul D D))) (AlgebraicNumberSetting.affineHeightIdeal.add (AlgebraicNumberSetting.affineHeightIdeal.add k D) D)

theorem computableGt_24 : Computable fun a => rangeFactorialFactorial (b a) (n a) (S a) := by
  unfold rangeFactorialFactorial
  fun_prop

end ExplicitAbelianVarieties.AckCondition

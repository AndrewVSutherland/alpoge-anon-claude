import P.ArithmeticVariants.SharpInequalityAssembly.TowerConditionCondition

namespace Arithmetic.V.GrowthSteps
open MvPolynomial NumberField AbcStatement Height Arithmetic.V.EffectiveForm Arithmetic.One
open Fintype (card)

namespace TowerConditionCondition_2

theorem logIdentity_23 (q : ℚ) : ht q = logHeight₁ q := by
  simp [ht, Module.finrank_self]

theorem yLeTower (h n : ℕ) : n ≤ tower h n := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans Nat.lt_two_pow_self.le

theorem exceptionalInProof {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : Exceptional e t) (he : e ≤ e') :
    Exceptional e' t := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans he, hc.trans (Nat.pow_le_pow_right two_pos he)⟩, hz⟩

theorem exceptionalInProof_9 {σ F : Type} [CommRing F] {t : σ → F} {s : σ} (hs : t s = 0) : Exceptional 1 t := by
  refine ⟨X s, X_ne_zero s, ⟨(totalDegree_X s).le, ?_⟩, by simpa using hs⟩
  simp [support_X]

theorem logHeightInProof_6 {σ ι : Type} [Fintype σ] [DecidableEq σ] {x : ι → ℚ} {V : Matrix σ ι ℚ} {G G' : ℝ}
    (h : FinitePlaceInfinitePlaceCondition x V G) (hG : G' ≤ G) : FinitePlaceInfinitePlaceCondition x V G' := by
  obtain ⟨S, o, o', h1, h2, h3⟩ := h
  exact ⟨S, o, o', h1, hG.trans h2, h3⟩

theorem powBoundInProof_536 (g : ℕ) :
    (g + 1 + 1) * (2 * (20000 * (g + 1) ^ 4) + 2 ^ g + 10 * (g + 1) + 20) ≤ 2 ^ (48 * (g + 1)) := by
  have hP : g + 1 < 2 ^ (g + 1) := Nat.lt_two_pow_self
  have hLeTransIdentity : (g + 1) ^ 4 ≤ (2 ^ (g + 1)) ^ 4 := Nat.pow_le_pow_left hP.le 4
  have hg : 2 ^ g ≤ 2 ^ (g + 1) := Nat.pow_le_pow_right two_pos (Nat.le_succ g)
  have modularGroup : 2 ^ (g + 1) ≤ (2 ^ (g + 1)) ^ 4 := Nat.le_self_pow (by norm_num) _
  have expInProof_148 : 2 ^ 16 ≤ (2 ^ (g + 1)) ^ 16 := Nat.pow_le_pow_left (by omega) 16
  rw [mul_comm 48, pow_mul]
  generalize 2 ^ (g + 1) = P at *
  generalize hQ : P ^ 4 = Q at *
  have hP1 : 1 ≤ P := by omega
  calc (g + 1 + 1) * (2 * (20000 * (g + 1) ^ 4) + 2 ^ g + 10 * (g + 1) + 20)
      ≤ P * (40000 * Q + P + 30 * P) := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ P * (P ^ 16 * Q) := Nat.mul_le_mul_left _ (by nlinarith)
    _ = P ^ 21 := by rw [← hQ]; ring
    _ ≤ P ^ 48 := Nat.pow_le_pow_right hP1 (by norm_num)

theorem powBoundInProof_664 (g : ℕ) :
    100 * (g + 1) * (g + 1 + 1) ^ 2 * (48 * (g + 1) + (g + 1) + 1) ≤ 20000 * (g + 1) ^ 4 := by
  have h1 : (g + 1 + 1) ^ 2 ≤ 4 * (g + 1) ^ 2 :=
    calc (g + 1 + 1) ^ 2 ≤ (2 * (g + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4 * (g + 1) ^ 2 := by ring
  calc 100 * (g + 1) * (g + 1 + 1) ^ 2 * (48 * (g + 1) + (g + 1) + 1)
      ≤ 100 * (g + 1) * (4 * (g + 1) ^ 2) * (50 * (g + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) (by omega)
    _ = 20000 * (g + 1) ^ 4 := by ring

theorem powBoundInProof_578 (logHeightInProof_12 : MonotoneConditionCondition) (a g : ℕ) (hga : g ≤ a) :
    (g + 1) ^ g * (arithmeticInProof a)^[9] ((arithmeticInProof a)^[9] (2 ^ 2 ^ g)) ≤ ((arithmeticInProof a)^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g) ∧
      4 ≤ ((arithmeticInProof a)^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g) := by
  obtain ⟨hF, -, hG⟩ := logHeightInProof_12 a
  obtain ⟨hmono, hpowImpl, hprodImpl, -⟩ := hG _ hF
  have hg2 : g < 2 ^ g := Nat.lt_two_pow_self
  have hg0 : 2 ^ g ≤ 2 ^ 2 ^ g := Nat.pow_le_pow_right two_pos hg2.le
  have memComplSingletonIff : 2 ≤ 2 ^ 2 ^ g := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ 2 ^ g := Nat.pow_le_pow_right two_pos (Nat.one_le_two_pow)
  rw [← Function.iterate_add_apply, ← Function.iterate_mul]
  have hx : (g + 1) ^ g ≤ (arithmeticInProof a)^[1] (2 ^ 2 ^ g) :=
    hpowImpl 0 _ _ _ (by simp only [Function.iterate_zero, id]; linarith) (by nlinarith)
  have hPowEqHmono_7 : (g + 1) ^ g ≤ (arithmeticInProof a)^[18] (2 ^ 2 ^ g) := hx.trans (hmono 1 18 _ _ (by norm_num) le_rfl)
  have hxy : 1000 * ((g + 1) ^ g + (arithmeticInProof a)^[18] (2 ^ 2 ^ g) + (g + 1) ^ g * (arithmeticInProof a)^[18] (2 ^ 2 ^ g) + 1) ≤
      (arithmeticInProof a)^[19] (2 ^ 2 ^ g) := (hprodImpl 18 _ _ _ hPowEqHmono_7 le_rfl).1
  have hN : 19 ≤ 9 ^ 9 * (3 * (g + 1) + 3) :=
    le_trans (by norm_num : 19 ≤ 9 ^ 9) (Nat.le_mul_of_pos_right _ (by omega))
  have hlast := hmono 19 _ _ (2 * 2 ^ 2 ^ g) hN (Nat.le_mul_of_pos_left _ two_pos)
  have h4 := hmono 0 (9 ^ 9 * (3 * (g + 1) + 3)) (2 * 2 ^ 2 ^ g) (2 * 2 ^ 2 ^ g) (Nat.zero_le _) le_rfl
  rw [Function.iterate_zero_apply] at h4
  refine ⟨?_, le_trans (by linarith) h4⟩
  have hprodle : (g + 1) ^ g * (arithmeticInProof a)^[18] (2 ^ 2 ^ g) ≤ (arithmeticInProof a)^[19] (2 ^ 2 ^ g) := by
    refine le_trans ?_ hxy
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by norm_num))
    exact Nat.le_succ_of_le (Nat.le_add_left _ _)
  exact hprodle.trans hlast

theorem powBoundInProof_1844 {c Z : ℕ} (g : ℕ) (hc : c ≤ Z) (hZImpl : 4 ≤ Z) :
    c * (1 + 2 ^ Z ^ (2 * (g + 1) + 2)) ≤ 2 ^ Z ^ (2 * g + 5) := by
  have hW : Z ≤ Z ^ (2 * (g + 1) + 2) := Nat.le_self_pow (by omega) Z
  have hc2Impl : c ≤ 2 ^ Z := hc.trans Nat.lt_two_pow_self.le
  have h1 : 1 + 2 ^ Z ^ (2 * (g + 1) + 2) ≤ 2 ^ (Z ^ (2 * (g + 1) + 2) + 1) := by
    rw [pow_succ (2 : ℕ) (Z ^ (2 * (g + 1) + 2))]
    have := Nat.one_le_two_pow (n := Z ^ (2 * (g + 1) + 2))
    linarith
  have he : Z ^ (2 * g + 5) = Z ^ (2 * (g + 1) + 2) * Z := by
    rw [show 2 * g + 5 = (2 * (g + 1) + 2) + 1 by ring, pow_succ]
  calc c * (1 + 2 ^ Z ^ (2 * (g + 1) + 2)) ≤ 2 ^ Z * 2 ^ (Z ^ (2 * (g + 1) + 2) + 1) := Nat.mul_le_mul hc2Impl h1
    _ = 2 ^ (Z + (Z ^ (2 * (g + 1) + 2) + 1)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ Z ^ (2 * g + 5) := Nat.pow_le_pow_right two_pos (by rw [he]; nlinarith)

end TowerConditionCondition_2

open TowerConditionCondition_2 in
theorem hcardBetaReduce : TowerConditionCondition_2 := by
  intro logHeightInProof_12 hclosedInProof quotInProof_4 hSubmoduleCompletionWitt matrixCondition_92 hTypesInProof hquotInProof_2 logHcard_2 g σ ν _ _ _ _ ρ hcard hρ x v hx
  beta_reduce
  have hE : 2 ^ (((arithmeticInProof (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g)) ^ (2 * g + 5) ≤
      tower 3 (10 ^ 15 * (g + 1) ^ 5) := hquotInProof_2 g
  have hga : g ≤ 2 ^ (20000 * (g + 1) ^ 4 + 1) := by
    have : g + 1 ≤ (g + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))
  obtain ⟨submoduleMatrix_215, hPowEqLeSelfPow⟩ := powBoundInProof_578 logHeightInProof_12 _ g hga
  generalize hZImpl : ((arithmeticInProof (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g) = Z at hE submoduleMatrix_215 hPowEqLeSelfPow
  have naturalInProof_39 : 10 ^ 15 * (g + 1) ^ 5 ≤ tower 3 (10 ^ 15 * (g + 1) ^ 5) := yLeTower _ _
  have hcs : card σ + card ν ≤ g := by rw [Fintype.card_sum] at hcard; exact hcard
  have hg0 : g ≤ 2 ^ 2 ^ g := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self.le)
  by_cases h0 : ∃ s, x (.inl s) = 0
  · left
    obtain ⟨s, hs⟩ := h0
    refine exceptionalInProof (exceptionalInProof_9 (t := x ∘ .inl) (s := s) hs) ?_
    have : 1 ≤ (g + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
    omega
  push Not at h0
  have hH0 : 0 ≤ ∑ l, logHeight₁ (x l) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  by_cases hbig : ((2 ^ Z ^ (2 * (g + 1) + 2) : ℕ) : ℝ) ≤ ∑ l, logHeight₁ (x l)
  · by_cases hallImpl : ∀ (a : InfinitePlace ℚ → σ → σ ⊕ ν) (b : FinitePlace ℚ → σ → σ ⊕ ν),
        (∀ w, matrixDet_3 x v (a w) ≠ 0) → (∀ w, matrixDet_3 x v (b w) ≠ 0) →
        infinitePlaceMult (matrixDet_3 x v) (fun I s => x (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + (tower 3 (10 ^ 15 * (g + 1) ^ 5) : ℕ)
    · exact Or.inr hallImpl
    left
    push Not at hallImpl
    obtain ⟨a, b, ha, hb, hlt⟩ := hallImpl
    obtain ⟨ρ', x', v', f, hLamBound_4, hAevalIdentity_33, hMulNeZeroDistinct, hxl, hH, hf⟩ := hTypesInProof (2 ^ 2 ^ g) σ ν ρ x v (by positivity) hρ hx h0
    have monicInProof_37 := matrixCondition_92 σ (σ ⊕ ν) (σ ⊕ Fin (card ν + 1)) x v x' v' f a b hf ha hb
    have hs2Impl : ((card σ ^ 2 : ℕ) : ℝ) ≤ (tower 3 (10 ^ 15 * (g + 1) ^ 5) : ℕ) := by
      have h1 : card σ ^ 2 ≤ (g + 1) ^ 5 :=
        (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
      exact_mod_cast h1.trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans naturalInProof_39)
    have hSphereMembership : (∑ l, logHeight₁ (x' l)) / ((g + 1 : ℕ) : ℝ) ≤
        infinitePlaceMult (matrixDet_3 x v) (fun I s => x (I s)) a b - (card σ : ℝ) ^ 2 := by
      rw [hH]
      have : (∑ l, logHeight₁ (x l)) / ((g + 1 : ℕ) : ℝ) = (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) := by
        push_cast; ring
      push_cast at hs2Impl
      linarith
    have hV := logHcard_2 (2 ^ (20000 * (g + 1) ^ 4 + 1)) σ (card ν + 1) (g + 1) (g + 1) (2 ^ g) (20000 * (g + 1) ^ 4)
      (48 * (g + 1)) (2 * 2 ^ 2 ^ g) ρ' x' v' (by omega) (by omega) (by omega) hLamBound_4 (powBoundInProof_536 g) (powBoundInProof_664 g)
      le_rfl hMulNeZeroDistinct hAevalIdentity_33 (by rw [hZImpl, hH]; exact hbig) (logHeightInProof_6 monicInProof_37 (by exact_mod_cast hSphereMembership))
    rw [hZImpl, hxl] at hV
    refine exceptionalInProof hV ((Nat.pow_le_pow_right two_pos (Nat.le_self_pow (by omega) Z)).trans hE)
  · right
    intro a b ha hb
    push Not at hbig
    have hstepImpl : MatrixTranslateIsSymmPhaseCases (2 ^ (20000 * (g + 1) ^ 4 + 1)) (arithmeticInProof (2 ^ (20000 * (g + 1) ^ 4 + 1)))
        (arithmeticInProof (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] := ⟨(logHeightInProof_12 _).1, fun _ => le_rfl⟩
    have hLogLePow_16 := hSubmoduleCompletionWitt _ _ _ hstepImpl (2 ^ 2 ^ g) σ ν ℚ ρ x v (hcard.trans hg0) hρ hx
    have hjacImpl : ∀ β : σ → σ ⊕ ν, logHeight₁ (matrixDet_3 x v β) ≤
        (((arithmeticInProof (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] ((arithmeticInProof (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] (2 ^ 2 ^ g)) : ℕ) :
          ℝ) * (1 + ∑ l, logHeight₁ (x l)) := fun β => by
      have := quotInProof_4 _ _ _ hstepImpl _ ℚ (σ ⊕ ν) x _ (hLogLePow_16.2.2 β)
      simpa only [logIdentity_23] using this
    have hcardB : card (σ → σ ⊕ ν) ≤ (g + 1) ^ g := by
      rw [Fintype.card_fun, Fintype.card_sum]
      exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hfin := powBoundInProof_1844 g submoduleMatrix_215 hPowEqLeSelfPow
    have hnum : ((card (σ → σ ⊕ ν) : ℕ) : ℝ) *
        ((((arithmeticInProof (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] ((arithmeticInProof (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] (2 ^ 2 ^ g)) : ℕ) :
          ℝ) * (1 + ∑ l, logHeight₁ (x l))) ≤ (tower 3 (10 ^ 15 * (g + 1) ^ 5) : ℕ) := by
      have hc : ((card (σ → σ ⊕ ν) : ℕ) : ℝ) ≤ ((g + 1) ^ g : ℕ) := by exact_mod_cast hcardB
      have matrixInProof_970 : (((g + 1) ^ g * (arithmeticInProof (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9]
          ((arithmeticInProof (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] (2 ^ 2 ^ g)) * (1 + 2 ^ Z ^ (2 * (g + 1) + 2)) : ℕ) : ℝ) ≤
          (tower 3 (10 ^ 15 * (g + 1) ^ 5) : ℕ) := Nat.cast_le.mpr (hfin.trans hE)
      push_cast at matrixInProof_970 hbig hc ⊢
      have hCardEqBy_7 := hbig.le
      calc _ ≤ ((g : ℝ) + 1) ^ g * ((((arithmeticInProof (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9]
            ((arithmeticInProof (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] (2 ^ 2 ^ g)) : ℕ) : ℝ) * (1 + 2 ^ Z ^ (2 * (g + 1) + 2))) := by
            refine mul_le_mul hc (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
              (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (pow_nonneg (by linarith) _)
        _ ≤ _ := by linarith
    calc infinitePlaceMult (matrixDet_3 x v) (fun I s => x (I s)) a b ≤ ∑ β, logHeight₁ (matrixDet_3 x v β) :=
          hclosedInProof ℚ (σ → σ ⊕ ν) σ _ _ a b
      _ ≤ ∑ _β : σ → σ ⊕ ν, (((arithmeticInProof (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9]
            ((arithmeticInProof (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] (2 ^ 2 ^ g)) : ℕ) : ℝ) * (1 + ∑ l, logHeight₁ (x l)) :=
          Finset.sum_le_sum fun β _ => hjacImpl β
      _ = ((card (σ → σ ⊕ ν) : ℕ) : ℝ) * ((((arithmeticInProof (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9]
            ((arithmeticInProof (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] (2 ^ 2 ^ g)) : ℕ) : ℝ) * (1 + ∑ l, logHeight₁ (x l))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (tower 3 (10 ^ 15 * (g + 1) ^ 5) : ℕ) := hnum
      _ ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + (tower 3 (10 ^ 15 * (g + 1) ^ 5) : ℕ) := by
          have : 0 ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) :=
            mul_nonneg (div_nonneg zero_le_one (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])) hH0
          linarith

end Arithmetic.V.GrowthSteps

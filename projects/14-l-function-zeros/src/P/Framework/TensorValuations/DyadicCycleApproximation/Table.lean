module

public import P.Framework.TensorValuations.DyadicCycleApproximation.SubLoc
public import P.Framework.TensorValuations.DyadicCycleApproximation.LoadPos
import P.Framework.TensorValuations.DyadicCycleApproximation.SignTypeAcc

@[expose] public section

open Finset Filter

namespace ArithmeticProofFramework

namespace GridTensorNetworks

theorem sumIdentity_155 {M : Type} [AddCommMonoid M] {A : Fin 4 → Type} [∀ i, Fintype (A i)]
    (f : A 0 → A 1 → A 2 → A 3 → M) :
    ∑ y : ∀ i, A i, f (y 0) (y 1) (y 2) (y 3) = ∑ a, ∑ b, ∑ c, ∑ d, f a b c d := by
  have key : ∀ {n : ℕ} (B : Fin (n + 1) → Type) [∀ i, Fintype (B i)] (g : (∀ i, B i) → M),
      ∑ y, g y = ∑ a, ∑ y : ∀ i : Fin n, B i.succ, g (Fin.cons a y) := fun B _ g => by
    rw [← (Fin.consEquiv B).sum_comp, Fintype.sum_prod_type]; rfl
  simp only [key, Fintype.sum_unique]
  rfl

variable {u : ℕ}

def tableInProof_11 (t : DyadicFourCycleTable u) (z : weierstrassCurveSubmodule → Fin (2 ^ u)) : ℤ :=
  ∑ hAbel, ∑ i₂₃, ∑ signType_10, ∑ signType_9, (t.table 0 (z (loadInProof_2 0)) hAbel signType_10 : ℤ) *
    (t.table 1 (z (loadInProof_2 1)) hAbel signType_9 : ℤ) *
    (t.table 2 (z (loadInProof_2 2)) i₂₃ signType_9 : ℤ) * (t.table 3 (z (loadInProof_2 3)) i₂₃ signType_10 : ℤ)

theorem valueEqTable (t : DyadicFourCycleTable u) (z : weierstrassCurveSubmodule → Fin (2 ^ u)) :
    t.contract (fun v => z (loadInProof_2 v)) = tableInProof_11 t z / 2 ^ t.h := by
  simp [DyadicFourCycleTable.contract, tableInProof_11]

theorem tableLePow (t : DyadicFourCycleTable u) (z : weierstrassCurveSubmodule → Fin (2 ^ u)) :
    |(tableInProof_11 t z : ℝ)| ≤ 2 ^ (2 * u) := by
  have h := ForAllDataTranscendentalCondition.ProdUnivFourSignTypeTheory.cardSignType t.table fun v => z (loadInProof_2 v)
  rw [Fintype.card_fin, Fintype.card_fin, ← pow_add, Nat.add_sub_cancel' t.hp] at h
  change |tableInProof_11 t z| ≤ _ at h
  calc |(tableInProof_11 t z : ℝ)| ≤ ((2 : ℝ) ^ u) ^ 2 := by exact_mod_cast h
    _ = 2 ^ (2 * u) := by ring

theorem tableGt (t : DyadicFourCycleTable u) : MaxCondition (fun z => (tableInProof_11 t z : ℚ))
    (logIdentity loadInProof fun i => Fin (2 ^ ![t.p, t.p, u - t.p, u - t.p] i)) := by
  refine MaxCondition.logIdentity_11 loadInProof_2
    ![fun x y => t.table 0 x (y 0) (y 2), fun x y => t.table 1 x (y 0) (y 3),
      fun x y => t.table 2 x (y 1) (y 3), fun x y => t.table 3 x (y 1) (y 2)] ?_ fun z => ?_
  · intro f x y y' h
    fin_cases f
    · simp [h 0 false (by decide), h 2 false (by decide)]
    · simp [h 0 true (by decide), h 3 false (by decide)]
    · simp [h 1 false (by decide), h 3 true (by decide)]
    · simp [h 1 true (by decide), h 2 true (by decide)]
  · simp only [tableInProof_11, Fin.prod_univ_four, Int.cast_sum, Int.cast_mul]
    exact (sumIdentity_155 (A := fun i => Fin (2 ^ ![t.p, t.p, u - t.p, u - t.p] i)) fun a b c d =>
      ((t.table 0 (z (loadInProof_2 0)) a c : ℤ) : ℚ) * ((t.table 1 (z (loadInProof_2 1)) a d : ℤ) : ℚ) *
        ((t.table 2 (z (loadInProof_2 2)) b d : ℤ) : ℚ) * ((t.table 3 (z (loadInProof_2 3)) b c : ℤ) : ℚ)).symm

theorem cutAndInteriorCoordinatesIdentity (z : weierstrassCurveSubmodule → Fin (2 ^ u)) :
    cutAndInteriorCoordinates _ z = oppositePairIndicator u fun v => z (loadInProof_2 v) := by
  unfold cutAndInteriorCoordinates oppositePairIndicator
  push_cast
  exact if_congr (by simp [Fin.forall_fin_two, loadInProof_2, eq_comm]) rfl rfl

theorem sumLeCard_13 {T : (weierstrassCurveSubmodule → Fin (2 ^ u)) → ℚ} {b : ℝ} (h : ∀ z, |(T z : ℝ)| ≤ b) :
    ∑ z, |(T z : ℝ)| ≤ 2 ^ (4 * u) * b := by
  refine (sum_le_sum fun z _ => h z).trans_eq ?_
  simp [pow_mul']

theorem tableIdentity {J C₀ : ℕ} (hu : 2 ≤ u) (hJImpl : (J : ℝ) ≤ 2 ^ u)
    (h : HasDyadicCycleApproximation u J (1 / 2) (1 / 2 ^ ((C₀ + 5) * u))) :
    ∃ (L : Fin 3 → (weierstrassCurveSubmodule → Fin (2 ^ u)) → ℚ) (t : Fin J → DyadicFourCycleTable u),
      L 0 = ∑ j, (2 / 2 ^ (t j).h : ℚ) • (fun z => (tableInProof_11 (t j) z : ℚ)) ∧
        ArithmeticCondition L (1 / 2 ^ (C₀ * u)) (2 ^ (8 * u)) := by
  obtain ⟨t, Z, hZImpl⟩ := h
  have h4 : (4 : ℝ) ≤ 2 ^ u := by linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hu]
  have one : ∀ n, (1 : ℝ) / 2 ^ n ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have factorialBound : ∀ c : ℝ, c ≤ 2 ^ u → 2 ^ (4 * u) * (c * 2 ^ (3 * u)) ≤ 2 ^ (8 * u) := fun c hc => by
    rw [show (2 : ℝ) ^ (8 * u) = 2 ^ (4 * u) * (2 ^ u * 2 ^ (3 * u)) by ring]; gcongr
  set D : (weierstrassCurveSubmodule → Fin (2 ^ u)) → ℚ := ∑ j, (2 / 2 ^ (t j).h : ℚ) • fun z => (tableInProof_11 (t j) z : ℚ)
  set Z' := fun z : weierstrassCurveSubmodule → Fin (2 ^ u) => 2 * (Z fun v => z (loadInProof_2 v) : ℚ)
  have key : ∀ z, |((D z : ℚ) : ℝ)| ≤ 2 * 2 ^ (3 * u) ∧
      |(((cutAndInteriorCoordinates (Fin (2 ^ u)) - D - Z') z : ℚ) : ℝ)| ≤ 2 * (1 / 2 ^ ((C₀ + 5) * u)) ∧
      |((Z' z : ℚ) : ℝ)| ≤ 4 * 2 ^ (3 * u) := fun z => by
    set x := fun v => z (loadInProof_2 v)
    have hs : |∑ j, (t j).contract x| ≤ 2 ^ (3 * u) := by
      calc _ ≤ ∑ _j : Fin J, (2 : ℝ) ^ (2 * u) := (abs_sum_le_sum_abs _ _).trans <| sum_le_sum
            fun j _ => by
              rw [valueEqTable, abs_div, abs_pow, abs_two]
              exact (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))).trans
                (tableLePow _ _)
        _ ≤ 2 ^ u * 2 ^ (2 * u) := by simp; gcongr
        _ = 2 ^ (3 * u) := by ring
    have hD : (D z : ℝ) = 2 * ∑ j, (t j).contract x := by
      simp [D, x, valueEqTable, mul_sum, div_mul_eq_mul_div, mul_div_assoc']
    have h3 : (2 : ℝ) ≤ 2 ^ (3 * u) := le_self_pow₀ (by norm_num) (by omega)
    have hc : (0 : ℝ) ≤ oppositePairIndicator u x ∧ (oppositePairIndicator u x : ℝ) ≤ 1 := by
      unfold oppositePairIndicator; split_ifs <;> norm_num
    obtain ⟨a₁, a₂⟩ := abs_le.1 (hZImpl x)
    obtain ⟨b₁, b₂⟩ := abs_le.1 hs
    have := one ((C₀ + 5) * u)
    simp only [Pi.sub_apply, Z', cutAndInteriorCoordinatesIdentity, abs_le]
    push_cast [hD]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  refine ⟨![D, cutAndInteriorCoordinates _ - D - Z', Z'], t, rfl, ⟨?_, fun z => ⟨Z _, rfl⟩,
    (sumLeCard_13 fun z => (key z).2.1).trans ?_, one _, one_le_pow₀ (by norm_num),
    (sumLeCard_13 fun z => (key z).1).trans (factorialBound 2 (by linarith)),
    (sumLeCard_13 fun z => (key z).2.2).trans (factorialBound 4 h4)⟩⟩
  · show D + (cutAndInteriorCoordinates _ - D - Z') + Z' = cutAndInteriorCoordinates _
    abel
  · rw [show (2 : ℝ) ^ ((C₀ + 5) * u) = 2 ^ (C₀ * u) * 2 ^ (4 * u) * 2 ^ u by ring]
    have : (0 : ℝ) < 2 ^ (C₀ * u) := by positivity
    field_simp
    nlinarith

end GridTensorNetworks

end ArithmeticProofFramework

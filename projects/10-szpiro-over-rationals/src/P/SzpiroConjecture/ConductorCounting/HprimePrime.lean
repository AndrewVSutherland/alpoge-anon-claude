module

public import P.SzpiroConjecture.ConductorCounting.CorollariesConductorCountCondition2

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConductorCountBounds

private lemma cIdentity_42 {m : ℕ} (hm : m ≠ 0) (c : ℝ) :
    rangeInProof_10 m (fun _ _ => c) = c := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  simp only [rangeInProof_10, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

private lemma unfoldGcongrLe_12 {m : ℕ} {φ ψ : ℤ → ℤ → ℝ} (h : ∀ A B, φ A B ≤ ψ A B) :
    rangeInProof_10 m φ ≤ rangeInProof_10 m ψ := by
  unfold rangeInProof_10
  gcongr with a _ b _
  exact h _ _

private lemma valueNonneg_436 {m : ℕ} {φ : ℤ → ℤ → ℝ} (h : ∀ A B, 0 ≤ φ A B) :
    0 ≤ rangeInProof_10 m φ :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => h _ _) (by positivity)

private lemma mulIdentity_1238 (m : ℕ) (c : ℝ) (φ : ℤ → ℤ → ℝ) :
    rangeInProof_10 m (fun A B => c * φ A B) = c * rangeInProof_10 m φ := by
  simp only [rangeInProof_10, ← Finset.mul_sum, mul_div_assoc]

private lemma valueNonneg_362 (P : Prop) : 0 ≤ corollariesConductorCount P := by
  unfold corollariesConductorCount
  split_ifs <;> norm_num

private lemma powIdentity_960 (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    rangeFactorizationProd f (p ^ e) = rangeInProof_10 (p ^ (6 * e)) fun A B =>
      (corollariesInProof_19 p e A B : ℝ) * corollariesConductorCount_2 f p e A B ^ ((5 : ℝ) / 6) := by
  have hLtInProof_10 (A B : ℤ) : factorizationProd (p ^ e) A B = corollariesInProof_19 p e A B := by
    rw [factorizationProd, hp.factorization_pow, Finsupp.prod_single_index]
    simp [corollariesInProof_19]
  have evalEqNatDegree (A B : ℤ) : factorizationProd_2 f (p ^ e) A B = corollariesConductorCount_2 f p e A B := by
    rw [factorizationProd_2, hp.factorization_pow, Finsupp.prod_single_index]
    simp [corollariesConductorCount_2]
  simp only [rangeFactorizationProd, hLtInProof_10, evalEqNatDegree]
  rw [show (p ^ e) ^ 6 = p ^ (6 * e) by ring]

private lemma powIdentity_1014 (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (hPBound : p < 5)
    (k : ℕ) (A B : ℤ) :
    (corollariesInProof_19 p (k + 2) A B : ℝ) * corollariesConductorCount_2 f p (k + 2) A B ^ ((5 : ℝ) / 6) =
      corollariesConductorCount (negCubicDiscr A B ≠ 0 ∧ CorollariesConductorCountCondition p A B ∧ padicValIntInProof_2 p A B = k) *
        ((p : ℝ) ^ k / (p : ℝ) ^ f p A B) ^ ((5 : ℝ) / 6) := by
  have hs : CorollariesCondition_20 p A B := Or.inl hPBound
  have ht : corollariesInProof_14 p A B = 0 := by simp [corollariesInProof_14, hPBound]
  have evalEqNatDegree : corollariesConductorCount_2 f p (k + 2) A B = (p : ℝ) ^ k / (p : ℝ) ^ f p A B := by
    simp [corollariesConductorCount_2, hPBound]
  rw [evalEqNatDegree, corollariesInProof_19, corollariesConductorCount, corollariesInProof_31, ht, Nat.sub_zero]
  split_ifs <;> first | omega | simp_all

theorem hprimePrime_4 : RangeConditionCondition_6 := by
  intro hd f p hp
  have hprime : p.Prime := by rcases hp with rfl | rfl <;> norm_num
  have hPBound : p < 5 := by rcases hp with rfl | rfl <;> norm_num
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hnn (k : ℕ) (A B : ℤ) : 0 ≤ corollariesConductorCount (negCubicDiscr A B ≠ 0 ∧ CorollariesConductorCountCondition p A B ∧
      padicValIntInProof_2 p A B = k) * ((p : ℝ) ^ k / (p : ℝ) ^ f p A B) ^ ((5 : ℝ) / 6) :=
    mul_nonneg (valueNonneg_362 _) (by positivity)
  refine ⟨?_, fun k => ?_, fun k => ⟨valueNonneg_436 (hnn k), ?_⟩, ?_⟩
  · conv_lhs => rw [← pow_one p]
    rw [powIdentity_960 f hprime]
    have h (A B : ℤ) : (corollariesInProof_19 p 1 A B : ℝ) * corollariesConductorCount_2 f p 1 A B ^ ((5 : ℝ) / 6) = -1 := by
      simp [corollariesInProof_19, corollariesConductorCount_2, CorollariesCondition_20, hPBound]
    simp only [h]
    exact cIdentity_42 (pow_ne_zero _ hprime.ne_zero) _
  · rw [powIdentity_960 f hprime, rangeInProof_43]
    congr 1
    funext A B
    exact powIdentity_1014 f hPBound k A B
  · have hptImpl (A B : ℤ) : corollariesConductorCount (negCubicDiscr A B ≠ 0 ∧ CorollariesConductorCountCondition p A B ∧
          padicValIntInProof_2 p A B = k) * ((p : ℝ) ^ k / (p : ℝ) ^ f p A B) ^ ((5 : ℝ) / 6) ≤
        ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6) *
          corollariesConductorCount (CorollariesConductorCountCondition p A B ∧ (p : ℤ) ^ k ∣ negCubicDiscr A B) := by
      unfold corollariesConductorCount
      split_ifs with h1 h2
      · rw [mul_one, one_mul]
        exact Real.rpow_le_rpow (by positivity)
          (div_le_self (by positivity) (one_le_pow₀ hp1.le)) (by norm_num)
      · exact absurd ⟨h1.2.1, h1.2.2 ▸ padicValInt_dvd _⟩ h2
      · rw [zero_mul, mul_one]
        positivity
      · simp
    have hexpImpl : ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6) = (p : ℝ) ^ k * (p : ℝ) ^ (-(k : ℝ) / 6) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le, ← Real.rpow_add hp0]
      ring_nf
    calc rangeInProof_43 f p k
        ≤ ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6) * rangeInProof_10 (p ^ (6 * (k + 2))) fun A B =>
            corollariesConductorCount (CorollariesConductorCountCondition p A B ∧ (p : ℤ) ^ k ∣ negCubicDiscr A B) := by
          rw [← mulIdentity_1238]
          exact unfoldGcongrLe_12 hptImpl
      _ ≤ ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6) * ((p : ℝ) ^ 12 / (p : ℝ) ^ k) := by
          gcongr
          exact hd p hp k _ (by omega)
      _ = (p : ℝ) ^ 12 * (p : ℝ) ^ (-(k : ℝ) / 6) := by
          rw [hexpImpl]
          field_simp
  · have hm : 1 < p ^ (6 * (0 + 2)) := Nat.one_lt_pow (by norm_num) hprime.one_lt
    have h31 : negCubicDiscr 1 1 = 31 := by norm_num [negCubicDiscr]
    have hred : CorollariesConductorCountCondition p 1 1 := by
      rcases hp with rfl | rfl <;> norm_num [CorollariesConductorCountCondition]
    have hordImpl : padicValIntInProof_2 p 1 1 = 0 := by
      rw [padicValIntInProof_2, h31]
      exact padicValInt.eq_zero_of_not_dvd (by rcases hp with rfl | rfl <;> norm_num)
    refine div_pos (Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => hnn _ _ _)
      ⟨1, Finset.mem_range.2 hm, Finset.sum_pos' (fun _ _ => hnn _ _ _)
        ⟨1, Finset.mem_range.2 hm, ?_⟩⟩) (by positivity)
    have hD : negCubicDiscr 1 1 ≠ 0 := by rw [h31]; norm_num
    simp only [Nat.cast_one, corollariesConductorCount, hD, hred, hordImpl, ne_eq, not_false_eq_true, and_self,
      ↓reduceIte, one_mul]
    positivity

end Corollaries.ConductorCount

import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
import P.EffectiveFunctionFields.DivisorialForms.DegreeOfLeE
import P.EffectiveFunctionFields.DivisorialForms.TraceMemAdjoin
import P.EffectiveFunctionFields.DivisorialForms.IntermediateFieldIdentity
import P.EffectiveFunctionFields.DivisorialForms.CutOutInWeight

noncomputable section

namespace Arithmetic.MilnorWood.TupleHeightInequality

open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm
open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm

namespace liftCondition_121

theorem aevalBound {K : Type} [Field K] (O : ValuationSubring K) {ι : Type} (y : ι → K)
    (Δ : MvPolynomial ι ℤ) (c : O.ValueGroup) (hc : 1 ≤ c) (hy : ∀ i, O.valuation (y i) ≤ c)
    (L : ℕ) (hΔ : Δ.totalDegree ≤ L) : O.valuation (aeval y Δ) ≤ c ^ L := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  apply Valuation.map_sum_le
  intro s hs
  rw [map_mul, map_prod]
  have h1 : O.valuation ((algebraMap ℤ K) (Δ.coeff s)) ≤ 1 := by
    rw [eq_intCast, O.valuation_le_one_iff]
    exact intCast_mem O _
  have h2 : ∏ i ∈ s.support, O.valuation (y i ^ s i) ≤ c ^ L := by
    calc ∏ i ∈ s.support, O.valuation (y i ^ s i) ≤ ∏ i ∈ s.support, c ^ s i := by
          apply Finset.prod_le_prod
          intro i _
          rw [map_pow]
          exact pow_le_pow_left' (hy i) _
      _ = c ^ (∑ i ∈ s.support, s i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ c ^ L := by
          apply pow_le_pow_right' hc
          have := MvPolynomial.le_totalDegree hs
          exact le_trans this hΔ
  calc O.valuation ((algebraMap ℤ K) (Δ.coeff s)) * ∏ i ∈ s.support, O.valuation (y i ^ s i)
      ≤ 1 * c ^ L := mul_le_mul' h1 h2
    _ = c ^ L := one_mul _

theorem algebraMapMemO_2 {K : Type} [Field K] [CharZero K] (O : ValuationSubring K) {ι : Type} (y : ι → K)
    (hO : ArithmeticCondition_2 O y) (x : K) (hx : x ∈ Algebra.adjoin ℚ (Set.range y)) : x ∈ O := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hO.2 i
  | algebraMap r =>
      rw [eq_ratCast]
      exact hO.1 r
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

end liftCondition_121

theorem liftCondition_121 : LiftCondition_183 := by
  intro hSP d L m j X b Δ hb hΔ hden a O hO
  by_cases hG : X.ValuationCondition O
  · have hyO : ∀ i, O.valuation (X.y i) ≤ 1 := fun i => (O.valuation_le_one_iff _).2 (hG.1.2 i)
    have hLe_59 : O.valuation (aeval X.y Δ) ≤ 1 := by
      have := liftCondition_121.aevalBound O X.y Δ 1 le_rfl hyO L hΔ
      rwa [one_pow] at this
    obtain ⟨u, hu, hle | ⟨π, hValueNeZero, primrecSuccPolynomial, algebraMapInProof_156⟩⟩ := hb.2 O hG
    · refine ⟨u, fun _ => hu, ?_⟩
      unfold LocMeasureCondition.Le at hle ⊢
      rw [map_mul, map_mul, map_pow, map_pow]
      calc O.valuation (X.y a) ^ (j * L) * (O.valuation b ^ L * O.valuation (aeval X.y Δ))
          ≤ 1 * ((O.valuation (eNNReal_2 X.D u) ^ m) ^ L * 1) :=
            mul_le_mul' (pow_le_one' (hyO a) _) (mul_le_mul' (pow_le_pow_left' hle L) hLe_59)
        _ = (O.valuation (eNNReal_2 X.D u) ^ m) ^ L := by rw [one_mul, mul_one]
        _ = O.valuation (eNNReal_2 X.D u) ^ (m * L) := (pow_mul _ _ _).symm
    · cases L with
      | zero =>
        refine ⟨u, fun _ => hu, ?_⟩
        unfold LocMeasureCondition.Le
        simpa using hLe_59
      | succ L' =>
        obtain ⟨u₀, minimalPeriodInProof, hFiniteIndexSubmoduleFrame⟩ := hSP d X O π hO hValueNeZero primrecSuccPolynomial
        obtain ⟨u', hu'⟩ := hb.1 1 O hO
        refine ⟨u₀, fun _ => minimalPeriodInProof, ?_⟩
        unfold LocMeasureCondition.Le at hu' hFiniteIndexSubmoduleFrame ⊢
        rw [X.one, one_pow, one_mul] at hu'
        have h2 := hFiniteIndexSubmoduleFrame u
        have h3 := hFiniteIndexSubmoduleFrame u'
        rw [pow_one, map_mul] at h2 h3
        have h5 : O.valuation (aeval X.y Δ * b) ≤ 1 :=
          (O.valuation_le_one_iff _).2 (liftCondition_121.algebraMapMemO_2 O X.y hG.1 _ hden)
        rw [map_mul] at h5 algebraMapInProof_156
        rw [map_pow] at algebraMapInProof_156
        have hA : 1 ≤ O.valuation π ^ L' * O.valuation (eNNReal_2 X.D u₀) :=
          calc (1 : O.ValueGroup)
              ≤ O.valuation π ^ (L' + 1) * O.valuation (eNNReal_2 X.D u) := algebraMapInProof_156
            _ = O.valuation π ^ L' * (O.valuation π * O.valuation (eNNReal_2 X.D u)) := by
                rw [pow_succ, mul_assoc]
            _ ≤ O.valuation π ^ L' * O.valuation (eNNReal_2 X.D u₀) := mul_le_mul_right h2 _
        have hB := pow_le_pow_left' h3 L'
        have hW : O.valuation (eNNReal_2 X.D u') ^ L' ≤ O.valuation (eNNReal_2 X.D u₀) ^ (L' + 1) :=
          calc O.valuation (eNNReal_2 X.D u') ^ L'
              = O.valuation (eNNReal_2 X.D u') ^ L' * 1 := (mul_one _).symm
            _ ≤ O.valuation (eNNReal_2 X.D u') ^ L' *
                (O.valuation π ^ L' * O.valuation (eNNReal_2 X.D u₀)) := mul_le_mul_right hA _
            _ = (O.valuation π * O.valuation (eNNReal_2 X.D u')) ^ L' *
                O.valuation (eNNReal_2 X.D u₀) := by
                rw [mul_pow]; ac_rfl
            _ ≤ O.valuation (eNNReal_2 X.D u₀) ^ L' * O.valuation (eNNReal_2 X.D u₀) :=
                mul_le_mul_left hB _
            _ = O.valuation (eNNReal_2 X.D u₀) ^ (L' + 1) := (pow_succ _ _).symm
        rw [map_mul, map_mul, map_pow, map_pow]
        calc O.valuation (X.y a) ^ (j * (L' + 1)) *
              (O.valuation b ^ (L' + 1) * O.valuation (aeval X.y Δ))
            = O.valuation (X.y a) ^ (j * (L' + 1)) *
              (O.valuation b ^ L' * (O.valuation (aeval X.y Δ) * O.valuation b)) := by
              rw [pow_succ, mul_assoc (O.valuation b ^ L'), mul_comm (O.valuation b)]
          _ ≤ 1 * (O.valuation b ^ L' * 1) :=
              mul_le_mul' (pow_le_one' (hyO a) _) (mul_le_mul_right h5 _)
          _ = O.valuation b ^ L' := by rw [one_mul, mul_one]
          _ ≤ (O.valuation (eNNReal_2 X.D u') ^ m) ^ L' := pow_le_pow_left' hu' L'
          _ = (O.valuation (eNNReal_2 X.D u') ^ L') ^ m := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ (O.valuation (eNNReal_2 X.D u₀) ^ (L' + 1)) ^ m := pow_le_pow_left' hW m
          _ = O.valuation (eNNReal_2 X.D u₀) ^ (m * (L' + 1)) := by rw [← pow_mul, mul_comm]
  · obtain ⟨a', ha'⟩ := Finite.exists_max (fun i => O.valuation (X.y i))
    have hc : 1 ≤ O.valuation (X.y a') := by
      have := ha' 1
      rwa [X.one, map_one] at this
    obtain ⟨u, hu⟩ := hb.1 a' O hO
    refine ⟨u, fun h => absurd h hG, ?_⟩
    unfold LocMeasureCondition.Le at hu ⊢
    have coeffInProof_63 := liftCondition_121.aevalBound O X.y Δ _ hc ha' L hΔ
    rw [map_mul, map_pow] at hu
    rw [map_mul, map_mul, map_pow, map_pow]
    calc O.valuation (X.y a) ^ (j * L) * (O.valuation b ^ L * O.valuation (aeval X.y Δ))
        ≤ O.valuation (X.y a') ^ (j * L) * (O.valuation b ^ L * O.valuation (X.y a') ^ L) :=
          mul_le_mul' (pow_le_pow_left' (ha' a) _) (mul_le_mul_right coeffInProof_63 _)
      _ = (O.valuation (X.y a') ^ (j + 1) * O.valuation b) ^ L := by
          rw [mul_pow, ← pow_mul, add_one_mul, pow_add, mul_comm (O.valuation b ^ L), ← mul_assoc]
      _ ≤ (O.valuation (eNNReal_2 X.D u) ^ m) ^ L := pow_le_pow_left' hu L
      _ = O.valuation (eNNReal_2 X.D u) ^ (m * L) := (pow_mul _ _ _).symm

end Arithmetic.MilnorWood.TupleHeightInequality

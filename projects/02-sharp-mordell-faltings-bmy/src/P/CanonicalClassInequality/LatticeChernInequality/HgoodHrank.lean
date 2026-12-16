import P.CanonicalClassInequality.LatticeChernInequality.FixedDegree
import P.CanonicalClassInequality.LatticeChernInequality.StatementEqProofType

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem idealBound_2 {Ω K F : Type} [Field Ω] [Field K] [Field F] [Algebra Ω F] [Algebra F K] {l : List F}
    (h : AlgebraMapCondition_6 Ω l) (m : ℕ) : ∃ z : List F, AlgebraMapCondition_6 Ω z ∧ sumInProof_7 K z = (m : ℚ) • sumInProof_7 K l ∧ z.length = m * l.length := by
  induction m with
  | zero => exact ⟨[], by simp [AlgebraMapCondition_6], by simp [sumEqZero_5], by simp⟩
  | succ m ih =>
    obtain ⟨z, h1, h2, h3⟩ := ih
    refine ⟨z ++ l, fun u hu => (List.mem_append.mp hu).elim (h1 u) (h u), ?_, by rw [List.length_append, h3]; ring⟩
    rw [sumIdentity_101, h2]; push_cast; module

theorem monoNonneg {K σ : Type} [Field K] [Fintype σ] (f : IsPrimeTrdegCondition K →ₗ[ℚ] ℝ) (M : σ → IsPrimeTrdegCondition K) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ α : σ →₀ ℕ, |f (mono M α)| ≤ c * (∑ i, α i : ℕ) := by
  refine ⟨∑ i, |f (M i)|, by positivity, fun α => ?_⟩
  rw [mono, map_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul, Rat.smul_def, abs_mul, mul_comm, Rat.cast_natCast, Nat.abs_cast]
  gcongr
  exact Finset.single_le_sum (f := fun i => α i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem hgoodHrank : LiftConeConditionCondition_2 := by
  intro ⟨hC, hA⟩ lengthAppend symplecticGroupInProof_20 liftInProof_39 hStepIdentity_2 withTopInProof_4 hTop dualInProof_79 L Ω K _ _ _ _ _ t x ht hx B hB W σ _ _ _ o G e M hc hσ X
  have := hx.closed
  obtain ⟨F, _, _, _, _, _, y, l, H, H', hy, matrixIdentity_5, hH, -, hd⟩ := liftInProof_39 L Ω K t x ht hx B hB W σ o G e M hc o M hc X
  obtain ⟨S₀, hW⟩ := hStepIdentity_2 Ω F σ _ fun i => ⟨(hH i).2.1, (hd i).1⟩
  have n0 := (hW hσ.some).1
  obtain ⟨l₀, R, hMatrix_41, nR, matrixInProof_54⟩ := symplecticGroupInProof_20 L Ω K t x ht hx F y hy S₀ n0
  obtain ⟨C₁, hT⟩ := hTop L Ω K t x ht hx B hB F y hy W σ o G e M hc hσ _ H hH S₀ hW
  obtain ⟨D, hD⟩ : ∃ D, D = isAlgClosedIsLocalRing K S₀ - sumInProof_7 K l₀ := ⟨_, rfl⟩
  obtain ⟨c, c0, hc'⟩ := monoNonneg (B D) fun i => M i + X
  have d1 := finrankBound_5 hC hx hy
  refine ⟨2 * genusImpl Ω F + |B (ringHomBound K t) D| + (2 * c + |B D D| + 2 * (|C₁| + l₀.length + l.length)),
    fun m I hI h1 h2 => ?_⟩
  obtain ⟨z, z1Impl, z2Impl, powMemAddSubmonoid⟩ := idealBound_2 (K := K) matrixIdentity_5 m
  have matrixInProof_52 : ∀ α : I, mono M α + ((m : ℚ) • X + D) = mono (fun i => M i + X) α + D := fun α => by
    rw [monoIdentity_2, (hI α α.2).1, add_assoc]
  have eD : (m : ℚ) • X + D + sumInProof_7 K (l₀ ++ z) = isAlgClosedIsLocalRing K S₀ + (m : ℚ) • (X + sumInProof_7 K l) := by
    rw [sumIdentity_101, z2Impl, hD]; module
  obtain ⟨ν, U, k1Impl, -, k3⟩ := dualInProof_79 L Ω K t x ht hx B hB F y hy _ I _ _
    (withTopInProof_4 L Ω K t x ht hx F W σ o G e M hc m I).1 (l₀ ++ z) ((m : ℚ) • X + D) _ trivial
    (fun u hu => (List.mem_append.mp hu).elim (hMatrix_41 u) (z1Impl u)) (fun α => by
      rw [matrixInProof_52]
      refine ⟨(submoduleInProof_43.mono (fun i => ((submoduleInProof_139 (hH i).2.1).intermediateFieldGt (submoduleInProof_412 l)).congr fun V hV => ?_) _).add
        (hD ▸ (submoduleInProof_139 n0).intermediateFieldGt (submoduleInProof_412 l₀)), ?_⟩
      · rw [subIdentity_14, (hH i).2.2 V hV, ← subIdentity_14]; congr 1; abel
      · have a1 := h1 α α.2
        have a2 := neg_abs_le (B (ringHomBound K t) D)
        have a3 : 0 ≤ 2 * c + |B D D| + 2 * (|C₁| + l₀.length + l.length) := by positivity
        have a4Impl : (0 : ℝ) ≤ genusImpl Ω F := by positivity
        rw [inlIdentity_2, map_add]
        nlinarith) (by rw [eD]; exact hT m I hI)
  have SubDegCondition : (1 : ℝ) ≤ I.card := by
    rcases I.eq_empty_or_nonempty with rfl | h
    · simp at h2
    · exact_mod_cast h.card_pos
  have k4 : ∑ α ∈ I, B (mono (fun i => M i + X) α) (mono (fun i => M i + X) α) - (2 * c * m + |B D D|) * I.card ≤
      ∑ α : I, B (mono M α + ((m : ℚ) • X + D)) (mono M α + ((m : ℚ) • X + D)) := by
    have : (2 * c * m + |B D D|) * I.card = ∑ _α : I, (2 * c * m + |B D D|) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm]
    rw [this, ← Finset.sum_coe_sort I, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun α _ => ?_
    have a1 := (abs_le.mp (hc' α)).1
    rw [(hI α α.2).1] at a1
    rw [matrixInProof_52]
    generalize mono (fun i => M i + X) α = N at a1 ⊢
    simp only [map_add, LinearMap.add_apply, hB.symm N D]
    linarith [neg_abs_le (B D D)]
  obtain ⟨φ, h0, hφ⟩ := lengthAppend L Ω K t x ht hx _ _ ν U k1Impl (by
    refine lt_of_lt_of_le ?_ k3
    simp only [inlIdentity_2]
    rw [← Finset.sum_div, ← Finset.mul_sum, List.length_append, powMemAddSubmonoid]
    push_cast
    generalize ∑ α : I, B (mono M α + ((m : ℚ) • X + D)) (mono M α + ((m : ℚ) • X + D)) = Q at k4 ⊢
    have m0 : (0 : ℝ) ≤ m := by positivity
    have a0 : 0 ≤ (2 * genusImpl Ω F + |B (ringHomBound K t) D|) * (m + 1) * I.card := by positivity
    have a1 : 0 ≤ (2 * c + |B D D| * m) * I.card := by positivity
    have a2 : 2 * (|C₁| + l₀.length + l.length) * (m + 1) * I.card < Q := by linarith
    have a3 : C₁ * (m + 1) * I.card ≤ |C₁| * (m + 1) * I.card := by gcongr; exact le_abs_self _
    have a4Impl : ((l₀.length : ℝ) + l.length) * (m + 1) * 1 ≤ (l₀.length + l.length) * (m + 1) * I.card := by gcongr
    have ackBound_2 : 0 ≤ Q := le_trans (by positivity) a2.le
    have ackBound_3 : (0 : ℝ) ≤ l₀.length * m + l.length := by positivity
    nlinarith [mul_le_mul_of_nonneg_right d1 ackBound_2])
  obtain ⟨r, hr, tendstoGtAtTop⟩ := id nR
  refine ⟨algebraMap F K r • map (algebraMap F K) φ, smul_ne_zero (by simpa using tendstoGtAtTop)
    (fun h => h0 (map_injective _ (algebraMap F K).injective (by rw [h, map_zero]))), fun V hV => ?_⟩
  refine smulIff _ ?_ (hφ V hV).2
  rw [addBound_14, hD, subIdentity_14, matrixInProof_54 V hV, addBound_14, div_mul_cancel_left₀ (valueNeZero_25 _ V), mul_left_comm]
  exact mul_le_of_le_one_right' (mul_inv_le_one_of_le₀ (valuationBound_27 nR V hr) zero_le)

end Arithmetic.Parshin.LatticeChernInequality

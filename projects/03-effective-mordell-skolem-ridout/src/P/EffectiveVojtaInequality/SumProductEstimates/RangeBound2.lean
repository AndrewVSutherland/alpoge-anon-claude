module
public import P.EffectiveVojtaInequality.SumProductEstimates.SuppBound2
public import P.EffectiveVojtaInequality.SumProductEstimates.EvalIff
public import P.EffectiveVojtaInequality.SumProductEstimates.RangeLeMul
public import P.EffectiveVojtaInequality.SumProductEstimates.FilterLeMul

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.LogNonposSuppTheory
open Finset Real SuppLamTheory
open scoped Classical

private lemma unfoldMatrixLe_2 {Ω : Type} (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.arithmeticOrder E ≤ μ.arithmeticOrder F := by
  unfold matrixInProof_18.arithmeticOrder
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)

private lemma valueNonneg_44 {Ω : Type} (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) (E : Ω → Prop) : 0 ≤ μ.arithmeticOrder E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

theorem rangeBound_38 (bGt : MatrixLogCondition) (ε : ℝ) (hε : 0 < ε) (hSubMemPow : ε ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ ∀ {Ω δ γ : Type} (μ : matrixInProof_18 Ω) (Z V : Ω → ℤ) (c : Ω → δ) (W : Ω → γ), μ.SuppCondition →
    (∀ (A : δ → ℤ → Prop) (B : ℤ → Prop), μ.arithmeticOrder (fun ω => A (c ω) (Z ω) ∧ B (V ω)) =
      μ.arithmeticOrder (fun ω => A (c ω) (Z ω)) * μ.arithmeticOrder (fun ω => B (V ω))) →
    μ.SuppCondition_2 W (fun ω => (c ω, Z ω + V ω)) →
    ∀ r R : ℕ, 1 ≤ R → (r : ℝ) ≤ θ * R → μ.arithmeticOrder (fun ω => V ω < -(r : ℤ)) ≤ θ → μ.arithmeticOrder (fun ω => (r : ℤ) < V ω) ≤ θ →
    ∀ η : ℝ, 0 < η →
    ∑ j ∈ range R, μ.suppInProof (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) W ≤
      R * (3 * ε / 256 * (∑ l ∈ μ.supp.image c, μ.arithmeticOrder (fun ω => c ω = l) *
        logInProof_22 (μ.arithmeticOrder (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.arithmeticOrder (fun ω => c ω = l)) +
        μ.arithmeticOrder (fun ω => (R : ℤ) < V ω)) + η) := by
  obtain ⟨θ, hθ, hLe_81, hW⟩ := NegMulLogZeroDivSqrtTheory.logPos_6 ε hε hSubMemPow
  refine ⟨θ, hθ, hLe_81, ?_⟩
  intro Ω δ γ μ Z V c W hμ hind hdetImpl r R hR hrR hneg logNonpos_4 η hη
  have hw' := hμ.1
  have sqrtCard_3 : r ≤ R := by
    have h1 : θ * (R : ℝ) ≤ R := by nlinarith [show (0 : ℝ) ≤ R from by positivity]
    exact_mod_cast hrR.trans h1
  have hcvImpl : ∀ (n : ℕ) (z : ℤ), ((n : ℝ) + 1 / 2 < (z : ℝ)) ↔ (n : ℤ) < z := by
    intro n z
    have := MaxSubMinEqAbsLeMapSumTheory.addIff_17 (n : ℤ) z
    push_cast at this
    exact this
  set w := μ.arithmeticOrder (fun ω => (R : ℤ) < V ω) with algebraMapInProof_188
  have hw0 : 0 ≤ w := valueNonneg_44 μ hμ _
  have hAlgebraMapIdentity_13 : w ≤ θ := (MaxSubMinEqAbsLeMapSumTheory.unfoldMatrixLe μ hw' fun ω _ h => by omega).trans logNonpos_4
  have hM : ∀ l, 0 ≤ μ.arithmeticOrder (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.arithmeticOrder (fun ω => c ω = l) ∧
      μ.arithmeticOrder (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.arithmeticOrder (fun ω => c ω = l) ≤ 1 := by
    intro l
    refine ⟨div_nonneg (valueNonneg_44 μ hμ _) (valueNonneg_44 μ hμ _), div_le_one_of_le₀ ?_ (valueNonneg_44 μ hμ _)⟩
    exact unfoldMatrixLe_2 μ hμ fun ω h => h.1
  have hex : ∀ l, ∃ t q : ℝ, 0 < t ∧ t < 1 ∧ 0 < q ∧ q < 1 ∧
      2 * θ * (μ.arithmeticOrder (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.arithmeticOrder (fun ω => c ω = l)) * -Real.log t +
        -Real.log (1 - t) +
        (μ.arithmeticOrder (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.arithmeticOrder (fun ω => c ω = l)) * -Real.log q +
        (2 * θ * (μ.arithmeticOrder (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.arithmeticOrder (fun ω => c ω = l)) + w) *
          -Real.log (1 - q) ≤
      3 * ε / 256 * (logInProof_22 (μ.arithmeticOrder (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.arithmeticOrder (fun ω => c ω = l)) + w)
        + η :=
    fun l => hW _ w η (hM l).1 (hM l).2 hw0 hAlgebraMapIdentity_13 hη
  choose t q ht0Impl ht1Impl hq0Impl hq1Impl hbound using hex
  have step : ∀ j ∈ range R, μ.suppInProof (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) W ≤ _ :=
    fun j _ => SumPropEqIffIffTheory.suppBound_3 bGt μ Z V c W hμ hdetImpl _ t q ht0Impl ht1Impl hq0Impl hq1Impl
  refine (Finset.sum_le_sum step).trans ?_
  rw [Finset.sum_comm]
  have hLogBound_61 : ∑ l ∈ μ.supp.image c, μ.arithmeticOrder (fun ω => c ω = l) = 1 := by
    have := ConcaveOnIdConcaveOnTheory.suppIdentity μ (fun _ => True) c
    simp only [true_and] at this
    rw [this]
    unfold matrixInProof_18.arithmeticOrder
    simpa using hμ.2
  have mapsToIdentity : ∀ l ∈ μ.supp.image c, ∑ j ∈ range R,
      ((μ.arithmeticOrder fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) * -Real.log (t l) +
        (μ.arithmeticOrder fun ω => c ω = l) * -Real.log (1 - t l) +
        (μ.arithmeticOrder fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) * -Real.log (q l) +
        (μ.arithmeticOrder fun ω => c ω = l ∧ ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) * -Real.log (1 - q l)) ≤
      (R : ℝ) * (μ.arithmeticOrder (fun ω => c ω = l) * (3 * ε / 256 * (logInProof_22
        (μ.arithmeticOrder (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.arithmeticOrder (fun ω => c ω = l)) + w) + η)) := by
    intro l _
    set m := μ.arithmeticOrder (fun ω => c ω = l) with hm
    set A := μ.arithmeticOrder (fun ω => c ω = l ∧ (R : ℝ) < Z ω) with toFinsetInProof_2
    set P := A / m with lmulCharpoly_5
    have hm0 : 0 ≤ m := valueNonneg_44 μ hμ _
    have hA0Impl : 0 ≤ A := valueNonneg_44 μ hμ _
    have isCoprimeAlgebraMap_2 : A ≤ m := unfoldMatrixLe_2 μ hμ fun ω h => h.1
    have hA : A = m * P := by
      rcases hm0.eq_or_lt with h0 | h0
      · rw [← h0]; simp only [zero_mul]; exact le_antisymm (h0 ▸ isCoprimeAlgebraMap_2) hA0Impl
      · rw [lmulCharpoly_5]; field_simp
    have k1Impl : 0 ≤ -Real.log (t l) := by linarith [Real.log_nonpos (ht0Impl l).le (ht1Impl l).le]
    have k2Impl : 0 ≤ -Real.log (1 - t l) := by
      linarith [Real.log_nonpos (by linarith [ht1Impl l] : 0 ≤ 1 - t l) (by linarith [ht0Impl l])]
    have k3 : 0 ≤ -Real.log (q l) := by linarith [Real.log_nonpos (hq0Impl l).le (hq1Impl l).le]
    have k4 : 0 ≤ -Real.log (1 - q l) := by
      linarith [Real.log_nonpos (by linarith [hq1Impl l] : 0 ≤ 1 - q l) (by linarith [hq0Impl l])]
    have Sc : ∑ j ∈ range R, (μ.arithmeticOrder fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) ≤ R * A := by
      have : ∀ j ∈ range R, (μ.arithmeticOrder fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) ≤ A :=
        fun j _ => unfoldMatrixLe_2 μ hμ fun ω h => by
          refine ⟨h.1, ?_⟩
          have := (hcvImpl _ _).mp h.2
          have h2 : (R : ℤ) < Z ω := by omega
          exact_mod_cast h2
      refine (Finset.sum_le_sum this).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hE2Impl : (μ.arithmeticOrder fun ω => (c ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ V ω < -(r : ℤ)) ≤ A * θ := by
      rw [hind (fun l' z => l' = l ∧ (R : ℝ) < (z : ℝ)) (fun v => v < -(r : ℤ))]
      exact mul_le_mul_of_nonneg_left hneg hA0Impl
    have hMap_7 : (μ.arithmeticOrder fun ω => (c ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ (r : ℤ) < V ω) ≤ A * θ := by
      rw [hind (fun l' z => l' = l ∧ (R : ℝ) < (z : ℝ)) (fun v => (r : ℤ) < v)]
      exact mul_le_mul_of_nonneg_left logNonpos_4 hA0Impl
    have fullCondition : (μ.arithmeticOrder fun ω => c ω = l ∧ (R : ℤ) < V ω) = m * w :=
      hind (fun l' _ => l' = l) (fun v => (R : ℤ) < v)
    have hLogNonpos := IfFalseSumFilterTheory.rangeLeMul_3 μ hμ R r
      (fun j ω => c ω = l ∧ ((2 * R : ℤ) + (j : ℤ) < Z ω ∧ Z ω ≤ (2 * R : ℤ) + (j : ℤ) + r))
      (fun ω => c ω = l ∧ (R : ℝ) < Z ω)
      (fun j ω h => ⟨h.1, by have := h.2.1; have h2 : (R : ℤ) < Z ω := by omega
                             exact_mod_cast h2⟩)
      (fun ω => (Finset.card_le_card fun j hj => by
        simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.2⟩).trans
          (IccCardCondition.filterLeMul R r (2 * R) (Z ω)))
    have hCountIdentity_2 := IfFalseSumFilterTheory.rangeLeMul_3 μ hμ R r
      (fun j ω => c ω = l ∧ ((2 * R : ℤ) + (j : ℤ) < Z ω + r ∧ Z ω + r ≤ (2 * R : ℤ) + (j : ℤ) + r))
      (fun ω => c ω = l ∧ (R : ℝ) < Z ω)
      (fun j ω h => ⟨h.1, by have := h.2.1; have h2 : (R : ℤ) < Z ω := by omega
                             exact_mod_cast h2⟩)
      (fun ω => (Finset.card_le_card fun j hj => by
        simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.2⟩).trans
          (IccCardCondition.filterLeMul R r (2 * R) (Z ω + r)))
    have genSubgroupEquiv : ∑ j ∈ range R, (μ.arithmeticOrder fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) ≤ 2 * θ * R * A := by
      have : ∀ j ∈ range R, (μ.arithmeticOrder fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) ≤
          (μ.arithmeticOrder fun ω => c ω = l ∧ ((2 * R : ℤ) + (j : ℤ) < Z ω ∧ Z ω ≤ (2 * R : ℤ) + (j : ℤ) + r)) +
          μ.arithmeticOrder (fun ω => (c ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ V ω < -(r : ℤ)) :=
        fun j _ => MaxSubMinEqAbsLeMapSumTheory.addBound_91 μ hw' fun ω _ h => by
          have h1 := (hcvImpl _ _).mp h.2.1
          have h2 : ¬ ((2 * R + j : ℕ) : ℤ) < Z ω + V ω := fun h' => h.2.2 ((hcvImpl _ _).mpr h')
          by_cases h3 : Z ω ≤ (2 * R : ℤ) + (j : ℤ) + r
          · exact Or.inl ⟨h.1, by omega, h3⟩
          · refine Or.inr ⟨⟨h.1, ?_⟩, by omega⟩
            have h4 : (R : ℤ) < Z ω := by omega
            exact_mod_cast h4
      refine (Finset.sum_le_sum this).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h5 : (r : ℝ) * A ≤ θ * R * A := mul_le_mul_of_nonneg_right hrR hA0Impl
      have h6Impl := mul_le_mul_of_nonneg_left hE2Impl (show (0 : ℝ) ≤ R by positivity)
      nlinarith
    have CoeffConstantZeroCondition : ∑ j ∈ range R, (μ.arithmeticOrder fun ω => c ω = l ∧ ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) ≤ R * (2 * θ * A + m * w) := by
      have : ∀ j ∈ range R, (μ.arithmeticOrder fun ω => c ω = l ∧ ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) ≤
          (μ.arithmeticOrder fun ω => c ω = l ∧ ((2 * R : ℤ) + (j : ℤ) < Z ω + r ∧ Z ω + r ≤ (2 * R : ℤ) + (j : ℤ) + r)) +
          (μ.arithmeticOrder (fun ω => (c ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ (r : ℤ) < V ω) +
            μ.arithmeticOrder (fun ω => c ω = l ∧ (R : ℤ) < V ω)) := by
        intro j _
        refine (MaxSubMinEqAbsLeMapSumTheory.addBound_91 μ hw' fun ω _ h => ?_).trans
          (add_le_add le_rfl (MaxSubMinEqAbsLeMapSumTheory.addBound_91 μ hw' fun ω _ h => h))
        have h1 : ¬ ((2 * R + j : ℕ) : ℤ) < Z ω := fun h' => h.2.1 ((hcvImpl _ _).mpr h')
        have h2 := (hcvImpl _ _).mp h.2.2
        by_cases h3 : (2 * R : ℤ) + (j : ℤ) < Z ω + r
        · exact Or.inl ⟨h.1, h3, by omega⟩
        · by_cases h4 : (R : ℤ) < Z ω
          · exact Or.inr (Or.inl ⟨⟨h.1, by exact_mod_cast h4⟩, by omega⟩)
          · exact Or.inr (Or.inr ⟨h.1, by omega⟩)
      refine (Finset.sum_le_sum this).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, fullCondition]
      have h5 : (r : ℝ) * A ≤ θ * R * A := mul_le_mul_of_nonneg_right hrR hA0Impl
      have h6Impl := mul_le_mul_of_nonneg_left hMap_7 (show (0 : ℝ) ≤ R by positivity)
      have h7 : ∀ x y : ℝ, (R : ℝ) * (x + y) = R * x + R * y := fun x y => by ring
      nlinarith
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hb := mul_le_mul_of_nonneg_left (hbound l) (mul_nonneg (show (0 : ℝ) ≤ R by positivity) hm0)
    rw [← toFinsetInProof_2, ← hm, ← lmulCharpoly_5] at hb
    have f1 := mul_le_mul_of_nonneg_right genSubgroupEquiv k1Impl
    have f3Impl := mul_le_mul_of_nonneg_right Sc k3
    have f4 := mul_le_mul_of_nonneg_right CoeffConstantZeroCondition k4
    rw [hA] at f1 f3Impl f4
    have e : (R : ℝ) * m * (2 * θ * P * -Real.log (t l) + -Real.log (1 - t l) + P * -Real.log (q l) +
        (2 * θ * P + w) * -Real.log (1 - q l)) = 2 * θ * R * (m * P) * -Real.log (t l) + R * m * -Real.log (1 - t l) +
        R * (m * P) * -Real.log (q l) + R * (2 * θ * (m * P) + m * w) * -Real.log (1 - q l) := by ring
    have e2 : (R : ℝ) * (m * (3 * ε / 256 * (logInProof_22 P + w) + η)) =
        R * m * (3 * ε / 256 * (logInProof_22 P + w) + η) := by ring
    rw [e2]
    linarith
  calc _ ≤ ∑ l ∈ μ.supp.image c, (R : ℝ) * (μ.arithmeticOrder (fun ω => c ω = l) * (3 * ε / 256 * (logInProof_22
        (μ.arithmeticOrder (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.arithmeticOrder (fun ω => c ω = l)) + w) + η)) := Finset.sum_le_sum mapsToIdentity
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hLogBound_61, one_mul, Finset.mul_sum]
      congr 2
      exact Finset.sum_congr rfl fun l _ => by ring

end Corollaries.SumProduct.LogNonposSuppTheory

import P.EffectiveVojtaInequality.DegreeOneTransfer.EffectiveFormLiftCondition
import P.EffectiveVojtaInequality.DegreeOneCharPStep.WittVectorDivisibility

noncomputable section
namespace Arithmetic.V.EffectiveForm.ModelProximityRelations
open Arithmetic.V.DegreeOneTransfer Arithmetic.V.EffectiveForm.ModelProximityRelations.RelationsTotalDegreeMonomialTheory

theorem wideAlgebra : EffectiveFormLiftCondition_7 := by
  intro finrankCastPos G G' lamTop wide algebra short bound γ α β σ _ _ _ _ den num e u n k d a a' κ E g
    r₁ hn hsize hden hnum hr₁
  classical
  have hG : ValuationCondition G := lamTop.1
  have hg1 : 1 ≤ g := by omega
  set r : ℝ := min r₁ 1 with aevalCoeff_6
  have hMulBound_24 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have hr : 1 ≤ g * r := by
    rcases min_cases r₁ 1 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [aevalCoeff_6, h] <;> linarith
  have hr1 : r ≤ 1 := min_le_right _ _
  have hr0 : 0 < r := lt_of_not_ge fun h => by
    have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg g : (0 : ℝ) ≤ g)
    linarith
  let _ : Fintype (DegreeCarrier_2 σ κ) :=
    @Fintype.ofFinite _ (Finsupp.finite_of_degree_eq κ).to_subtype
  set m : ℕ := Fintype.card (DegreeCarrier_2 σ κ) with hm
  have hmle : m ≤ (κ + 1) ^ Fintype.card σ := cardBound_64 σ κ
  set c₀ := (algebra d g n k a a' κ E hn).choose with hc₀
  have hMinLeRightIdentity_2 : c₀ ≤ G (d + g + n + k + a + a' + κ + E) :=
    (algebra d g n k a a' κ E hn).choose_spec.1
  set addSubgroupLam : ℕ := G (d + m) with shortInProof_3
  have hCLeSetoidSmul : (short d (DegreeCarrier_2 σ κ)).choose ≤ addSubgroupLam :=
    (short d (DegreeCarrier_2 σ κ)).choose_spec.1
  set N₂ : ℕ := G (g + 1) with hN₂
  set W₀ : ℕ := κ * k + addSubgroupLam + 2 with monicInProof_36
  set PullBindCondition : ℕ := G g * (k + 1) + 2 * d with hSumMemRange
  set T : ℕ := k + a * k + (d + 1 + E) * PullBindCondition + 2 * W₀ with hT
  set A : ℕ := c₀ * T + 1 + a' * W₀ + d * a' * W₀ with hA
  set Γ : ℕ → ℕ := fun j => 4 * A * g * (4 * W₀ * d * g + 1) ^ j with hΓ
  have hPullEqSubmoduleSystem : ∀ j, (A : ℝ) + W₀ * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j :=
    rangeLeMul_2 A W₀ d g hr
  set rangeInProof_120 : ℕ := ∑ j ∈ Finset.range d, Γ j with hRangeEqBy_7
  set K₁ : ℕ := k + d * (2 * PullBindCondition + W₀ + m * W₀ + m.factorial) with hK₁
  set k₀ : ℕ := G (d + g + n + k + a + a' + κ + E + rangeInProof_120) with hk₀
  set k' : ℕ := k₀ + k + 2 + T + rangeInProof_120 + N₂ + K₁ with hk'
  have hValuePos_46 : 0 < k' := by omega
  set ρ' := (wide d (ArithmeticCarrier_2 α β (DegreeCarrier_2 σ κ))
    (β ⊕ Bool ⊕ (DegreeCarrier_2 σ κ) × (DegreeCarrier_2 σ κ)) n (d + 1) k' hn hValuePos_46).choose with hLamBound_4
  have hWideIdentity := (wide d (ArithmeticCarrier_2 α β (DegreeCarrier_2 σ κ))
    (β ⊕ Bool ⊕ (DegreeCarrier_2 σ κ) × (DegreeCarrier_2 σ κ)) n (d + 1) k' hn hValuePos_46).choose_spec.1
  set X : ℕ := d + Fintype.card (ArithmeticCarrier_2 α β (DegreeCarrier_2 σ κ)) +
    Fintype.card (β ⊕ Bool ⊕ (DegreeCarrier_2 σ κ) × (DegreeCarrier_2 σ κ)) + n +
    (d + 1) + k' with hX
  set R : ℕ := 4 * g * (addSubgroupLam + 1) + (8 * E * d ^ 2 + 1) + (N₂ + 1) * G X with hR
  have isOfFinAddOrderInProof_5 : R ≤ G' g := by
    have h0 : ∀ x, x ≤ g → x ≤ G^[0] g := fun x h => h
    have hd0Impl := h0 d (by omega)
    have hn0Impl := h0 n (by omega)
    have hk0Impl := h0 k (by omega)
    have ha0 := h0 a (by omega)
    have hSubtypeDistinct := h0 a' (by omega)
    have hValueNonneg_22 := h0 κ (by omega)
    have hE0 := h0 E (by omega)
    have hα0 := h0 (Fintype.card α) (by omega)
    have filterInProof_54 := h0 (Fintype.card β) (by omega)
    have algebraMapInProof_146 := h0 (Fintype.card σ) (by omega)
    have h1 := bLePow hG 1 g
    have h2 := bLePow hG 2 g
    have h4 := bLePow hG 4 g
    have h8Impl := bLePow hG 8 g
    have hMBound : m ≤ G^[3] g := hmle.trans (derivIdealSheafIterate_pow_le hG (add_memInProof hG hValueNonneg_22 h1) algebraMapInProof_146)
    have hPowEqPowBound_47 : addSubgroupLam ≤ G^[5] g := powBoundInProof_4 hG (xLePow_4 hG (add_memInProof hG hd0Impl hMBound) le_rfl)
    have hPowEqPowBound_52 : N₂ ≤ G^[3] g := powBoundInProof_4 hG (add_memInProof hG (h0 g le_rfl) h1)
    have hHmonoIdentity_5 : c₀ ≤ G^[2] g :=
      hMinLeRightIdentity_2.trans (powBoundInProof_4 hG (xLePow_4 hG (add_memInProof hG (h0 g le_rfl) (h0 g le_rfl))
        le_rfl |>.trans' (by omega)))
    have hPowEqAddMem_7 : W₀ ≤ G^[7] g := add_memInProof hG (add_memInProof hG (mulLeMax hG hValueNonneg_22 hk0Impl) hPowEqPowBound_47) h2 |>.trans
      (powBoundInProof_6 hG (by norm_num) g)
    have hPowEqAddMem_15 : PullBindCondition ≤ G^[4] g := (add_memInProof hG (mulLeMax hG (powBoundInProof_4 hG (h0 g le_rfl))
      (add_memInProof hG hk0Impl h1)) (mulLeMax hG h2 hd0Impl)).trans (powBoundInProof_6 hG (by norm_num) g)
    have hPowLeT_3 : T ≤ G^[9] g := (add_memInProof hG (add_memInProof hG (add_memInProof hG hk0Impl (mulLeMax hG ha0 hk0Impl))
      (mulLeMax hG (add_memInProof hG (add_memInProof hG hd0Impl h1) hE0) hPowEqAddMem_15)) (mulLeMax hG h2 hPowEqAddMem_7)).trans
      (powBoundInProof_6 hG (by norm_num) g)
    have hPowEqAddMem_3 : A ≤ G^[13] g := (add_memInProof hG (add_memInProof hG (add_memInProof hG (mulLeMax hG hHmonoIdentity_5 hPowLeT_3) h1)
      (mulLeMax hG hSubtypeDistinct hPowEqAddMem_7)) (mulLeMax hG (mulLeMax hG hd0Impl hSubtypeDistinct) hPowEqAddMem_7)).trans
      (powBoundInProof_6 hG (by norm_num) g)
    have hPowEqAddMem_16 : 4 * W₀ * d * g + 1 ≤ G^[11] g := (add_memInProof hG (mulLeMax hG (mulLeMax hG
      (mulLeMax hG h4 hPowEqAddMem_7) hd0Impl) (h0 g le_rfl)) h1).trans (powBoundInProof_6 hG (by norm_num) g)
    have hRangeEqBy_7 : rangeInProof_120 ≤ G^[17] g := by
      have hle : rangeInProof_120 ≤ d * (4 * A * g * (4 * W₀ * d * g + 1) ^ d) := by
        refine (Finset.sum_le_card_nsmul (Finset.range d) Γ (4 * A * g * (4 * W₀ * d * g + 1) ^ d)
          fun j hj => ?_).trans_eq (by rw [Finset.card_range, smul_eq_mul])
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
          (Finset.mem_range.mp hj).le)
      exact hle.trans ((mulLeMax hG hd0Impl (mulLeMax hG (mulLeMax hG (mulLeMax hG h4 hPowEqAddMem_3) (h0 g le_rfl))
        (derivIdealSheafIterate_pow_le hG hPowEqAddMem_16 hd0Impl))).trans (powBoundInProof_6 hG (by norm_num) g))
    have hPowEqPowBound_40 : k₀ ≤ G^[19] g := powBoundInProof_4 hG ((add_memInProof hG (xLePow_4 hG
      (add_memInProof hG (h0 g le_rfl) (h0 g le_rfl)) (by norm_num : 1 ≤ 1) |>.trans' (by omega)) hRangeEqBy_7).trans
      (powBoundInProof_6 hG (by norm_num) g))
    have hPowEqAddMem_12 : K₁ ≤ G^[12] g := (add_memInProof hG hk0Impl (mulLeMax hG hd0Impl (add_memInProof hG (add_memInProof hG (add_memInProof hG
      (mulLeMax hG h2 hPowEqAddMem_15) hPowEqAddMem_7) (mulLeMax hG hMBound hPowEqAddMem_7)) (factorialLeExp hG hMBound)))).trans
      (powBoundInProof_6 hG (by norm_num) g)
    have hPowEqAddMem_17 : k' ≤ G^[25] g := (add_memInProof hG (add_memInProof hG (add_memInProof hG (add_memInProof hG (add_memInProof hG
      (add_memInProof hG hPowEqPowBound_40 hk0Impl) h2) hPowLeT_3) hRangeEqBy_7) hPowEqPowBound_52) hPowEqAddMem_12).trans
      (powBoundInProof_6 hG (by norm_num) g)
    have hcard1 : Fintype.card (ArithmeticCarrier_2 α β (DegreeCarrier_2 σ κ)) ≤ G^[8] g := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      exact (add_memInProof hG (add_memInProof hG hα0 filterInProof_54) (add_memInProof hG h4 (add_memInProof hG hMBound
        (mulLeMax hG hMBound (mulLeMax hG hMBound h2))))).trans (powBoundInProof_6 hG (by norm_num) g)
    have hcard2 : Fintype.card (β ⊕ Bool ⊕ (DegreeCarrier_2 σ κ) ×
        (DegreeCarrier_2 σ κ)) ≤ G^[6] g := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
      exact (add_memInProof hG filterInProof_54 (add_memInProof hG h2 (mulLeMax hG hMBound hMBound))).trans
        (powBoundInProof_6 hG (by norm_num) g)
    have hRangeInclusionIdentity_2 : X ≤ G^[30] g := (add_memInProof hG (add_memInProof hG (add_memInProof hG (add_memInProof hG (add_memInProof hG hd0Impl
      hcard1) hcard2) hn0Impl) (add_memInProof hG hd0Impl h1)) hPowEqAddMem_17).trans (powBoundInProof_6 hG (by norm_num) g)
    have hR : R ≤ G^[40] g := (add_memInProof hG (add_memInProof hG (mulLeMax hG (mulLeMax hG h4 (h0 g le_rfl))
      (add_memInProof hG hPowEqPowBound_47 h1)) (add_memInProof hG (mulLeMax hG (mulLeMax hG h8Impl hE0) (derivIdealSheafIterate_pow_le hG hd0Impl h2)) h1))
      (mulLeMax hG (add_memInProof hG hPowEqPowBound_52 h1) (powBoundInProof_4 hG hRangeInclusionIdentity_2))).trans
      (powBoundInProof_6 hG (by norm_num) g)
    have hj := lamTop.2 g
    rw [Function.iterate_one] at hj
    exact hR.trans ((powLeJump_2 hG (by norm_num) g).trans hj)
  have hIdealEqPosOfNeZero : (0 : ℝ) < R := by positivity
  have hCardLeR : (R : ℝ) = 4 * g * (addSubgroupLam + 1) + (8 * E * d ^ 2 + 1) + (N₂ + 1) * G X := by
    rw [hR]
    push_cast
    ring
  have hValuePos_38 : 0 < ρ' := pos_of_mul_pos_right (one_pos.trans_le hWideIdentity) (Nat.cast_nonneg _)
  set ρ : ℝ := 1 / R with hρ
  have kInProof : 0 < ρ := by positivity
  have hR₁ : (0 : ℝ) ≤ 4 * g * (addSubgroupLam + 1) := by positivity
  have hR₂ : (0 : ℝ) ≤ 8 * E * d ^ 2 := by positivity
  have hMonoIdentity_6 : (0 : ℝ) ≤ (N₂ + 1) * G X := by positivity
  have algebraMapInProof_148 : ρ ≤ 1 := by
    rw [hρ, div_le_one hIdealEqPosOfNeZero, hCardLeR]
    linarith
  have matroidInProof_2 : (4 * g * (addSubgroupLam + 1) : ℝ) ≤ R := by
    rw [hCardLeR]
    linarith
  have algebraMapInProof_170 : ρ ≤ r / (4 * (addSubgroupLam + 1)) := by
    rw [hρ, div_le_div_iff₀ hIdealEqPosOfNeZero (by positivity), one_mul]
    have h1 : r * (4 * g * (addSubgroupLam + 1)) ≤ r * R := mul_le_mul_of_nonneg_left matroidInProof_2 hr0.le
    have h2 := mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ 4 * (addSubgroupLam + 1))
    linarith
  have hEqInProof_46 : ρ ≤ 1 / (8 * E * d ^ 2 + 1) := by
    rw [hρ]
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [hCardLeR]
    linarith
  have hWideBound : ρ ≤ ρ' / (N₂ + 1) := by
    rw [hρ, div_le_div_iff₀ hIdealEqPosOfNeZero (by positivity), one_mul]
    have h1 : ((N₂ + 1) * G X : ℝ) ≤ R := by
      rw [hCardLeR]
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hValuePos_38.le
    have h3 := mul_le_mul_of_nonneg_left hWideIdentity (by positivity : (0 : ℝ) ≤ N₂ + 1)
    linarith
  refine ⟨ρ, ?_, wittVectorDivisibility_2 finrankCastPos hG wide algebra short bound den num e u hn hg1
    (by omega) (by omega) hden hnum hr0 hr1 (min_le_left _ _) hCLeSetoidSmul monicInProof_36 hSumMemRange hT hA hPullEqSubmoduleSystem hK₁ le_rfl
    hValuePos_46 kInProof algebraMapInProof_148 algebraMapInProof_170 hEqInProof_46 hWideBound⟩
  rw [hρ, mul_one_div, le_div_iff₀ hIdealEqPosOfNeZero, one_mul]
  exact_mod_cast isOfFinAddOrderInProof_5

end Arithmetic.V.EffectiveForm.ModelProximityRelations

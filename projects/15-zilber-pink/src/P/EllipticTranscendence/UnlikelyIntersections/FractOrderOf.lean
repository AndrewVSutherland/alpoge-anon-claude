import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.AffineHeight
import P.EllipticTranscendence.IsogenyEstimates.HeightDistinct
import P.EllipticTranscendence.UnlikelyIntersections.RingKrullDimRingKrullDimEqOfRingEquiv
import P.EllipticTranscendence.UnlikelyIntersections.SetTrdeg
import P.EllipticTranscendence.UnlikelyIntersections.IdealInlCondition
import P.EllipticTranscendence.UnlikelyIntersections.CoefficientNorm

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.HeightInequalities.AbsLogHeightAbsMulHeightTheory_3

open UnlikelyIntersections UnlikelyIntersections.HeightInequalities

noncomputable section

theorem fractRange_2 : UnlikelyIntersections.HeightInequalities.EvalEvalCondition_4 := by
  intro k θ Q hQ
  have hQPos : (0 : ℝ) < Q := by exact_mod_cast hQ
  let f : ℕ → (Fin k → ℤ) := fun u j => ⌊Int.fract ((u : ℝ) * θ j) * (Q : ℝ)⌋
  let s : Finset ℕ := Finset.range (Q ^ k + 1)
  let t : Finset (Fin k → ℤ) := Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) (Q : ℤ)
  have ht : t.card = Q ^ k := by simp [t, Fintype.card_piFinset, Int.card_Ico]
  have hmaps : ∀ u ∈ s, f u ∈ t := by
    intro u _
    simp only [t, f, Fintype.mem_piFinset, Finset.mem_Ico]
    intro j
    refine ⟨Int.floor_nonneg.mpr (mul_nonneg (Int.fract_nonneg _) hQPos.le), ?_⟩
    rw [Int.floor_lt]
    push_cast
    calc Int.fract ((u : ℝ) * θ j) * (Q : ℝ) < 1 * (Q : ℝ) :=
          mul_lt_mul_of_pos_right (Int.fract_lt_one _) hQPos
      _ = (Q : ℝ) := one_mul _
  have hc : t.card < s.card := by rw [ht, Finset.card_range]; omega
  obtain ⟨u1, hu1, primrecGtUnpair, hu2, hNeInProof, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hmaps
  have key : ∀ v w : ℕ, v ∈ s → w ∈ s → v < w → f v = f w →
      ∃ (u : ℕ) (b : Fin k → ℤ), 1 ≤ u ∧ u ≤ Q ^ k ∧
        ∀ j : Fin k, |(u : ℝ) * θ j - (b j : ℝ)| < 1 / (Q : ℝ) := by
    intro v w hvImpl hw hvw hf
    refine ⟨w - v, fun j => ⌊(w : ℝ) * θ j⌋ - ⌊(v : ℝ) * θ j⌋, by omega, ?_, ?_⟩
    · simp only [s, Finset.mem_range] at hvImpl hw; omega
    · intro j
      have h1 : ⌊Int.fract ((v : ℝ) * θ j) * (Q : ℝ)⌋ = ⌊Int.fract ((w : ℝ) * θ j) * (Q : ℝ)⌋ :=
        congrFun hf j
      have h2 := Int.abs_sub_lt_one_of_floor_eq_floor h1
      have h3 : |Int.fract ((v : ℝ) * θ j) * (Q : ℝ) - Int.fract ((w : ℝ) * θ j) * (Q : ℝ)| =
          |Int.fract ((w : ℝ) * θ j) - Int.fract ((v : ℝ) * θ j)| * (Q : ℝ) := by
        rw [← sub_mul, abs_mul, abs_of_pos hQPos, abs_sub_comm]
      have e : ((w - v : ℕ) : ℝ) * θ j - (((⌊(w : ℝ) * θ j⌋ - ⌊(v : ℝ) * θ j⌋ : ℤ)) : ℝ) =
          Int.fract ((w : ℝ) * θ j) - Int.fract ((v : ℝ) * θ j) := by
        rw [Nat.cast_sub hvw.le]; push_cast; unfold Int.fract; ring
      rw [e, lt_div_iff₀ hQPos]
      linarith
  rcases Nat.lt_or_gt_of_ne hNeInProof with h | h
  · exact key u1 primrecGtUnpair hu1 hu2 h heq
  · exact key primrecGtUnpair u1 hu2 hu1 h heq.symm

theorem inrIdentity_47 {n k : ℕ} (P : Fin n ⊕ Fin k → ℂ) (hP : ∀ j, P (Sum.inr j) ≠ 0) (s t : ℤ)
    (a a' : Fin k → ℤ) :
    inrInProof_13 (fun l => s * a l + t * a' l) P = inrInProof_13 a P ^ s * inrInProof_13 a' P ^ t := by
  unfold inrInProof_13
  rw [← Finset.prod_zpow, ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [zpow_add₀ (hP j), mul_comm s, mul_comm t, zpow_mul, zpow_mul]

theorem valueNeZero_565 {k : ℕ} (a a' : Fin k → ℤ) (hind : LinearIndependent ℤ ![a, a']) :
    ∃ i i' : Fin k, evalEvalInProof_6 a a' i i' ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  have ha0 : a ≠ 0 := by simpa using hind.ne_zero 0
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha0
  have hrel : a' i • a + (-(a i)) • a' = 0 := by
    funext l
    have := hcon i l
    unfold evalEvalInProof_6 at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linear_combination -this
  have := (LinearIndependent.pair_iff.mp hind) (a' i) (-(a i)) hrel
  exact hi (by simpa using this.2)

theorem haExistsMaxImage : UnlikelyIntersections.HeightInequalities.InrLinearIndependentCondition_2 := by
  intro n k P a a' hP hind ha ha'
  obtain ⟨i0, naturalInProof_87, hi0Impl⟩ := valueNeZero_565 a a' hind
  obtain ⟨⟨j, j'⟩, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k × Fin k))
    (fun p => |evalEvalInProof_6 a a' p.1 p.2|) ⟨(i0, naturalInProof_87), Finset.mem_univ _⟩
  have hmax' : ∀ l l' : Fin k, |evalEvalInProof_6 a a' l l'| ≤ |evalEvalInProof_6 a a' j j'| :=
    fun l l' => hmax (l, l') (Finset.mem_univ _)
  have hM : evalEvalInProof_6 a a' j j' ≠ 0 := by
    intro h0
    have := hmax' i0 naturalInProof_87
    rw [h0, abs_zero] at this
    exact hi0Impl (abs_nonpos_iff.mp this)
  have hjj : j ≠ j' := by
    rintro rfl
    apply hM
    unfold evalEvalInProof_6; ring
  refine ⟨j, j', fun l => a' j' * a l + (-(a j')) * a' l, fun l => a j * a' l + (-(a' j)) * a l,
    hjj, hM, hmax', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold evalEvalInProof_6; ring
  · ring
  · ring
  · unfold evalEvalInProof_6; ring
  · intro l
    have e : a' j' * a l + (-(a j')) * a' l = evalEvalInProof_6 a a' l j' := by unfold evalEvalInProof_6; ring
    show |a' j' * a l + (-(a j')) * a' l| ≤ _
    rw [e]; exact hmax' l j'
  · intro l
    have e : a j * a' l + (-(a' j)) * a l = evalEvalInProof_6 a a' j l := by unfold evalEvalInProof_6; ring
    show |a j * a' l + (-(a' j)) * a l| ≤ _
    rw [e]; exact hmax' j l
  · rw [inrIdentity_47 P hP, ha, ha', one_zpow, one_zpow, one_mul]
  · rw [inrIdentity_47 P hP, ha, ha', one_zpow, one_zpow, one_mul]

theorem affineHeightNonneg_2 {F : Type*} [Field F] [CharZero F] (t : F) : 0 ≤ IsogenyEstimates.affineHeightImpl t := by
  unfold IsogenyEstimates.affineHeightImpl NumberField.absLogHeight₁
  apply Real.log_nonneg
  unfold NumberField.absMulHeight₁
  split_ifs with h
  · have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {t}) :=
      IntermediateField.adjoin.finiteDimensional h
    have : NumberField (IntermediateField.adjoin ℚ {t}) := {}
    exact Real.one_le_rpow (Height.one_le_mulHeight₁ _) (by positivity)
  · exact le_refl _

theorem affineHeightBound_10 {n k : ℕ} (P : Fin n ⊕ Fin k → ℂ) (hP0 : ∀ j, P (Sum.inr j) ≠ 0)
    (halg : ∀ j, IsAlgebraic ℚ (P (Sum.inr j))) (b e : Fin k → ℤ) (m : ℕ)
    (hm : inrInProof_13 b P ^ m = inrInProof_13 e P) :
    (m : ℝ) * IsogenyEstimates.affineHeightImpl (inrInProof_13 b P) ≤ ∑ j, |(e j : ℝ)| * IsogenyEstimates.affineHeightImpl (P (Sum.inr j)) := by
  classical
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range fun j => P (Sum.inr j))
  have hS : ∀ z ∈ Set.range (fun j => P (Sum.inr j)), IsIntegral ℚ z := by
    rintro _ ⟨j, rfl⟩; exact (halg j).isIntegral
  haveI : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin hS
  haveI : NumberField K := {}
  let x : Fin k → K := fun j => ⟨P (Sum.inr j), IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩
  have hx : ∀ j, algebraMap K ℂ (x j) = P (Sum.inr j) := fun j => rfl
  have hyP : ∀ c : Fin k → ℤ, inrInProof_13 c P = algebraMap K ℂ (∏ j, x j ^ c j) := by
    intro c; unfold inrInProof_13; rw [map_prod]; simp only [map_zpow₀, hx]
  have hbrImpl : ∀ z : K, IsogenyEstimates.affineHeightImpl (algebraMap K ℂ z) = IsogenyEstimates.affineHeightImpl z :=
    fun z => IsogenyEstimates.G.affineHeightIdentity_2 K ℂ (algebraMap K ℂ) z
  have hb1 : ∀ z : K, Height.logHeight₁ z = (Module.finrank ℚ K : ℝ) * IsogenyEstimates.affineHeightImpl z :=
    IsogenyEstimates.G.heightEqFinrank_2 K
  have hD : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
    have := Module.finrank_pos (R := ℚ) (M := K); exact_mod_cast this
  have hpowImpl : (∏ j, x j ^ b j) ^ m = ∏ j, x j ^ e j := by
    apply (algebraMap K ℂ).injective
    rw [map_pow, ← hyP, ← hyP, hm]
  have hL : (m : ℝ) * Height.logHeight₁ (∏ j, x j ^ b j) ≤
      ∑ j, |(e j : ℝ)| * Height.logHeight₁ (x j) := by
    rw [← Height.logHeight₁_pow, hpowImpl]
    refine le_trans (Height.logHeight₁_prod_le _ _) (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Height.logHeight₁_zpow, Nat.cast_natAbs, Int.cast_abs]
  rw [hb1] at hL
  simp only [hb1] at hL
  rw [hyP b, hbrImpl]
  have hxj : ∀ j, IsogenyEstimates.affineHeightImpl (P (Sum.inr j)) = IsogenyEstimates.affineHeightImpl (x j) := fun j => by rw [← hx j, hbrImpl]
  simp only [hxj]
  have e1 : (m : ℝ) * ((Module.finrank ℚ K : ℝ) * IsogenyEstimates.affineHeightImpl (∏ j, x j ^ b j)) =
      (Module.finrank ℚ K : ℝ) * ((m : ℝ) * IsogenyEstimates.affineHeightImpl (∏ j, x j ^ b j)) := by ring
  have e2 : ∑ j, |(e j : ℝ)| * ((Module.finrank ℚ K : ℝ) * IsogenyEstimates.affineHeightImpl (x j)) =
      (Module.finrank ℚ K : ℝ) * ∑ j, |(e j : ℝ)| * IsogenyEstimates.affineHeightImpl (x j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  rw [e1, e2] at hL
  exact le_of_mul_le_mul_left hL hD

theorem divLeOneNeIff : UnlikelyIntersections.HeightInequalities.EvalEvalCondition_3 := by
  intro fractInProof_4 n k P a H Q hP0 hIsAlgebraicIdentity_11 coeffInProof_61 ha0 ha1Impl hQ
  classical
  have hQPos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQ1Impl : 1 / (Q : ℝ) ≤ 1 := by rw [div_le_one hQPos]; exact_mod_cast hQ
  obtain ⟨i0, hi0Impl⟩ := Function.ne_iff.mp ha0
  have hA1 : 1 ≤ univSup_15 a := le_trans (Int.natAbs_pos.mpr hi0Impl) (natAbsLeUnivSup a i0)
  have hToRealEqENNReal : (0 : ℝ) < (univSup_15 a : ℝ) := by exact_mod_cast hA1
  have hUnivSupEqBy : ∀ j, |(a j : ℝ)| ≤ (univSup_15 a : ℝ) := by
    intro j
    have h := natAbsLeUnivSup a j
    have h' : ((a j).natAbs : ℝ) ≤ (univSup_15 a : ℝ) := by exact_mod_cast h
    rwa [Nat.cast_natAbs, Int.cast_abs] at h'
  obtain ⟨matrixMvPolynomial, -, hjm⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin k))
    ⟨i0, Finset.mem_univ _⟩ (fun j => (a j).natAbs)
  obtain ⟨u, b, hu1, hCastRingHomEqMvPolynomial, hb⟩ := fractInProof_4 k (fun j => (a j : ℝ) / (univSup_15 a : ℝ)) Q hQ
  have hPlaceIdentity_3 : (1 : ℝ) ≤ u := by exact_mod_cast hu1
  have hbz : ∀ j, a j = 0 → b j = 0 := by
    intro j hj
    have h := hb j
    simp only [hj, Int.cast_zero, zero_div, mul_zero, zero_sub, abs_neg] at h
    have h' : |(b j : ℝ)| < 1 := lt_of_lt_of_le h hQ1Impl
    have h'' : |b j| < 1 := by exact_mod_cast h'
    exact Int.abs_lt_one_iff.mp h''
  have hNatAbsUnivSup : ∀ j, (a j).natAbs = univSup_15 a → b j ≠ 0 := by
    intro j hj hb0Impl
    have h := hb j
    rw [hb0Impl, Int.cast_zero, sub_zero, abs_mul, abs_div, abs_of_pos hToRealEqENNReal] at h
    have h2 : |(a j : ℝ)| = (univSup_15 a : ℝ) := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs, hj]
    rw [h2, div_self hToRealEqENNReal.ne', mul_one, abs_of_pos (by linarith)] at h
    linarith
  refine ⟨b, ?_, ?_, hbz, hNatAbsUnivSup, ?_⟩
  · intro h0
    have hsup : univSup_15 a = (a matrixMvPolynomial).natAbs := hjm
    exact hNatAbsUnivSup matrixMvPolynomial hsup.symm (by rw [h0]; rfl)
  · intro j
    have h := hb j
    have hx : |(u : ℝ) * ((a j : ℝ) / (univSup_15 a : ℝ))| ≤ (u : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ u), abs_div, abs_of_pos hToRealEqENNReal]
      calc (u : ℝ) * (|(a j : ℝ)| / (univSup_15 a : ℝ)) ≤ (u : ℝ) * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [div_le_one hToRealEqENNReal]; exact hUnivSupEqBy j
        _ = u := mul_one _
    have hr : |(b j : ℝ)| < ((Q : ℝ) ^ k) + 1 := by
      have hPowIdentity_741 : (u : ℝ) ≤ (Q : ℝ) ^ k := by exact_mod_cast hCastRingHomEqMvPolynomial
      have := abs_sub_abs_le_abs_sub ((u : ℝ) * ((a j : ℝ) / (univSup_15 a : ℝ))) (b j : ℝ)
      rw [abs_sub_comm] at this
      have h3 := abs_sub_abs_le_abs_sub (b j : ℝ) ((u : ℝ) * ((a j : ℝ) / (univSup_15 a : ℝ)))
      rw [abs_sub_comm] at h3
      linarith
    have hr' : |b j| < (Q : ℤ) ^ k + 1 := by exact_mod_cast hr
    exact Int.lt_add_one_iff.mp hr'
  · let e : Fin k → ℤ := fun l => (univSup_15 a : ℤ) * b l + (-(u : ℤ)) * a l
    have hm : inrInProof_13 b P ^ (univSup_15 a) = inrInProof_13 e P := by
      rw [inrIdentity_47 P hP0, ha1Impl, one_zpow, mul_one, zpow_natCast]
    have hle := affineHeightBound_10 P hP0 hIsAlgebraicIdentity_11 b e (univSup_15 a) hm
    have he : ∀ j, |(e j : ℝ)| ≤ (univSup_15 a : ℝ) / (Q : ℝ) := by
      intro j
      have h := hb j
      have e1 : (e j : ℝ) = -((univSup_15 a : ℝ) * ((u : ℝ) * ((a j : ℝ) / (univSup_15 a : ℝ)) - (b j : ℝ))) := by
        simp only [e]; push_cast; field_simp; ring
      rw [e1, abs_neg, abs_mul, abs_of_pos hToRealEqENNReal]
      have : (univSup_15 a : ℝ) * |(u : ℝ) * ((a j : ℝ) / (univSup_15 a : ℝ)) - (b j : ℝ)| <
          (univSup_15 a : ℝ) * (1 / (Q : ℝ)) := mul_lt_mul_of_pos_left h hToRealEqENNReal
      rw [mul_one_div] at this
      exact this.le
    have hsum : ∑ j, |(e j : ℝ)| * IsogenyEstimates.affineHeightImpl (P (Sum.inr j)) ≤
        ∑ _j : Fin k, (univSup_15 a : ℝ) / (Q : ℝ) * H := by
      refine Finset.sum_le_sum fun j _ => ?_
      exact mul_le_mul (he j) (coeffInProof_61 j) (affineHeightNonneg_2 _) (by positivity)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    rw [le_div_iff₀ hQPos]
    have h6Impl : (univSup_15 a : ℝ) * (IsogenyEstimates.affineHeightImpl (inrInProof_13 b P) * (Q : ℝ)) ≤ (univSup_15 a : ℝ) * ((k : ℝ) * H) := by
      calc (univSup_15 a : ℝ) * (IsogenyEstimates.affineHeightImpl (inrInProof_13 b P) * (Q : ℝ))
          = ((univSup_15 a : ℝ) * IsogenyEstimates.affineHeightImpl (inrInProof_13 b P)) * (Q : ℝ) := by ring
        _ ≤ ((k : ℝ) * ((univSup_15 a : ℝ) / (Q : ℝ) * H)) * (Q : ℝ) :=
            mul_le_mul_of_nonneg_right (le_trans hle hsum) hQPos.le
        _ = (univSup_15 a : ℝ) * ((k : ℝ) * H) := by field_simp
    exact le_of_mul_le_mul_left h6Impl hToRealEqENNReal

theorem fractRange : UnlikelyIntersections.HeightInequalities.TendstoFilterCondition_8 := divLeOneNeIff fractRange_2

theorem nNRealLipschitzOnWith (h1 : UnlikelyIntersections.HeightInequalities.coefficientNormImpl) (h2 : UnlikelyIntersections.HeightInequalities.TendstoFilterCondition) : UnlikelyIntersections.HeightInequalities.TendstoFilterCondition_9 := by
  intro n k P a H Q d F finiteDimensionalInProof_43 hLinearIndependentGt overInProof_24 hP0 coeffInProof_61 ha0 ha1Impl hQ hCardIdentity_19
  classical
  have hint : ∀ z : ℂ, z ∈ F → IsIntegral ℚ z := fun z hz =>
    (IntermediateField.isIntegral_iff (x := (⟨z, hz⟩ : F))).mp (IsIntegral.of_finite ℚ _)
  have halg : ∀ j, IsAlgebraic ℚ (P (Sum.inr j)) := fun j => (hint _ (overInProof_24 j)).isAlgebraic
  obtain ⟨b, hb0Impl, hBMemRoots, hbz, hNatAbsUnivSup, tendstoInProof_16⟩ := fractRange n k P a H Q hP0 halg coeffInProof_61 ha0 ha1Impl hQ
  have hQPos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hHjj_3 : inrInProof_13 b P ∈ F := by
    unfold inrInProof_13
    exact prod_mem fun j _ => zpow_mem (overInProof_24 j) (b j)
  have hα0 : inrInProof_13 b P ≠ 0 := by
    unfold inrInProof_13
    exact Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hP0 j)
  have hdegImpl : (minpoly ℚ (inrInProof_13 b P)).natDegree ≤ d := by
    have e : minpoly ℚ (inrInProof_13 b P) = minpoly ℚ (⟨inrInProof_13 b P, hHjj_3⟩ : F) :=
      minpoly.algebraMap_eq (algebraMap F ℂ).injective (⟨inrInProof_13 b P, hHjj_3⟩ : F)
    rw [e]
    exact le_trans (minpoly.natDegree_le _) hLinearIndependentGt
  have hMinpolyIdentity_2 : 1 ≤ (minpoly ℚ (inrInProof_13 b P)).natDegree := minpoly.natDegree_pos (hint _ hHjj_3)
  have hd1Impl : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_trans hMinpolyIdentity_2 hdegImpl
  have hruImpl : ∃ m : ℕ, 0 < m ∧ inrInProof_13 b P ^ m = 1 := by
    by_contra hcon
    push_neg at hcon
    have hL := h1 (inrInProof_13 b P) hα0 (hint _ hHjj_3).isAlgebraic hcon
    have he1 : (1 : ℝ) ≤ ((minpoly ℚ (inrInProof_13 b P)).natDegree : ℝ) := by exact_mod_cast hMinpolyIdentity_2
    have hed : ((minpoly ℚ (inrInProof_13 b P)).natDegree : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdegImpl
    have hlt : (k : ℝ) * H / (Q : ℝ) < 1 / (50 * (d : ℝ) ^ 3) := by
      rw [div_lt_div_iff₀ hQPos (by positivity)]
      have : (k : ℝ) * H * (50 * (d : ℝ) ^ 3) = 50 * (k : ℝ) * H * (d : ℝ) ^ 3 := by ring
      linarith
    have hle : 1 / (50 * (d : ℝ) ^ 3) ≤ 1 / (50 * ((minpoly ℚ (inrInProof_13 b P)).natDegree : ℝ) ^ 3) := by
      apply one_div_le_one_div_of_le (by positivity)
      gcongr
    linarith
  obtain ⟨m, hm, hAestronglyMeasurableIdentity⟩ := hruImpl
  have hfin : IsOfFinOrder (inrInProof_13 b P) := isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hAestronglyMeasurableIdentity⟩
  have ho : 0 < orderOf (inrInProof_13 b P) := hfin.orderOf_pos
  have hFinrankEqBy_5 : orderOf (inrInProof_13 b P) ≤ 2 * d ^ 2 := h2 (inrInProof_13 b P) m d hm hAestronglyMeasurableIdentity hdegImpl
  have hOrderOfIdentity_2 : ((orderOf (inrInProof_13 b P) : ℕ) : ℤ) ≤ 2 * (d : ℤ) ^ 2 := by exact_mod_cast hFinrankEqBy_5
  refine ⟨fun j => (orderOf (inrInProof_13 b P) : ℤ) * b j, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    apply hb0Impl
    funext j
    have hj := congrFun h0 j
    simp only [Pi.zero_apply, mul_eq_zero, Nat.cast_eq_zero] at hj
    rcases hj with h' | h'
    · omega
    · exact h'
  · have e : inrInProof_13 (fun j => (orderOf (inrInProof_13 b P) : ℤ) * b j) P = inrInProof_13 b P ^ orderOf (inrInProof_13 b P) := by
      unfold inrInProof_13
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only
      rw [mul_comm, zpow_mul, zpow_natCast]
    rw [e]
    exact pow_orderOf_eq_one _
  · intro j
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul hOrderOfIdentity_2 (hBMemRoots j) (abs_nonneg _) (by positivity)
  · intro j hj
    simp [hbz j hj]
  · intro j hj
    exact mul_ne_zero (by exact_mod_cast ho.ne') (hNatAbsUnivSup j hj)

theorem natAbsEqUnivSup {k : ℕ} (c : Fin k → ℤ) (j : Fin k) (h : ∀ l, |c l| ≤ |c j|) :
    (c j).natAbs = univSup_15 c := by
  apply le_antisymm (natAbsLeUnivSup c j)
  unfold univSup_15
  apply Finset.sup_le
  intro l _
  have := h l
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at this
  exact_mod_cast this

theorem haInProof_2 (h1 : UnlikelyIntersections.HeightInequalities.coefficientNormImpl) (h2 : UnlikelyIntersections.HeightInequalities.TendstoFilterCondition) : UnlikelyIntersections.HeightInequalities.IntermediateFieldFiniteDimensional_15 := by
  intro n k P a a' H Q d F finiteDimensionalInProof_43 hLinearIndependentGt overInProof_24 hP0 coeffInProof_61 hind ha ha' hQ hCardIdentity_19
  obtain ⟨j, j', c, c', hjj, hM, -, hcj, hNormEqBy_7, hFract_6, hFract_5, hclImpl, hFract_4, hyc, hPointSubmoduleIdentity⟩ :=
    haExistsMaxImage n k P a a' hP0 hind ha ha'
  have hc0 : c ≠ 0 := fun h0 => hM (by rw [← hcj, h0]; rfl)
  have hValueNonneg_36 : c' ≠ 0 := fun h0 => hM (by rw [← hFract_5, h0]; rfl)
  obtain ⟨e, -, hyeImpl, getDInProof_2, hValueEqZero_24, hFract_2⟩ :=
    nNRealLipschitzOnWith h1 h2 n k P c H Q d F finiteDimensionalInProof_43 hLinearIndependentGt overInProof_24 hP0 coeffInProof_61 hc0 hyc hQ hCardIdentity_19
  obtain ⟨e', -, hFract_3, hPointIdentity_2, hMulEqBy_67, hFract_7⟩ :=
    nNRealLipschitzOnWith h1 h2 n k P c' H Q d F finiteDimensionalInProof_43 hLinearIndependentGt overInProof_24 hP0 coeffInProof_61 hValueNonneg_36 hPointSubmoduleIdentity hQ hCardIdentity_19
  refine ⟨j, j', e, e', hjj, ?_, hValueEqZero_24 j' hNormEqBy_7, hMulEqBy_67 j hFract_6, ?_, getDInProof_2, hPointIdentity_2, hyeImpl, hFract_3⟩
  · exact hFract_2 j (natAbsEqUnivSup c j (by rw [hcj]; exact hclImpl))
  · exact hFract_7 j' (natAbsEqUnivSup c' j' (by rw [hFract_5]; exact hFract_4))

end

end UnlikelyIntersections.HeightInequalities.AbsLogHeightAbsMulHeightTheory_3

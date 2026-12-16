import P.PointedCurveHeights.MarkedCurveCells.TableLinear

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace Arithmetic.MilnorWood.MarkedCurves.ProofTable.CoeffSingleSameSinglePowTheory
open Arithmetic.MilnorWood.GenusImpl
open HahnSeries (single)

variable {R R' : Type} [CommRing R] [CommRing R']

private theorem coeffCondition_41 {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : CoeffCondition_4 1 Φ) {k : ℕ} {y : R⸨X⸩}
    (hy : CoeffCondition_2 k y) : CoeffCondition_2 k (Φ y) := by
  obtain ⟨h0, h1⟩ := hΦ (-(k : ℤ)) y hy.2
  refine ⟨?_, h0⟩
  rw [h1, hy.1]
  simp

private theorem coeffConditionSingle (k : ℕ) : CoeffCondition_2 k (single (-(k : ℤ)) (1 : R)) :=
  ⟨HahnSeries.coeff_single_same _ _, fun _ hn => HahnSeries.coeff_single_of_ne hn.ne⟩

private theorem singleIdentity_72 (k : ℕ) : (single (-1 : ℤ) (1 : R)) ^ k = single (-(k : ℤ)) 1 := by
  rw [HahnSeries.single_pow]
  simp

private theorem singleIdentity_56 (ρ : R →+* R') (n : ℤ) : (single n (1 : R)).map ρ = single n (1 : R') := by
  ext m
  simp only [HahnSeries.map_coeff, HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem coeffIdentity_188 {g : ℕ} {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) (l : ℕ) {i : ℕ} (hi : 2 * g ≤ i) :
    (C.f l).coeff (-(i : ℤ)) = if i = l then 1 else 0 := by
  have hi' : i ∉ C.cardLeDistBound := fun h => by
    have := (hC.range i h).2
    omega
  by_cases hl : l ∈ C.cardLeDistBound
  · have := (hC.range l hl).2
    rw [hC.zero l hl]
    simp [show i ≠ l by omega]
  · exact hC.mvPolynomialEqCoeff l hl i hi'

private def rangeInProof_82 {g : ℕ} (C : MvPolynomialPolynomialConstBallData R g) (j : ℕ) (c : ℕ → R) : R⸨X⸩ :=
  C.f j + ∑ l ∈ Finset.range j, c l • C.f l

private theorem rangeMembership_26 {g : ℕ} (C : MvPolynomialPolynomialConstBallData R g) (j : ℕ) (c : ℕ → R) :
    rangeInProof_82 C j c ∈ C.ring := by
  have hf : ∀ l, C.f l ∈ C.ring := fun l => Algebra.subset_adjoin (Set.mem_range_self l)
  exact add_mem (hf j) (Subalgebra.sum_mem _ fun l _ => aMembership_4 _ _ (hf l))

private theorem coeffConditionRange {g : ℕ} {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) {j : ℕ} (hj : 2 * g ≤ j)
    (c : ℕ → R) : CoeffCondition_2 j (rangeInProof_82 C j c) := by
  have key : ∀ i : ℕ, j ≤ i → (rangeInProof_82 C j c).coeff (-(i : ℤ)) = if i = j then 1 else 0 := by
    intro i hi
    simp only [rangeInProof_82, HahnSeries.coeff_add, HahnSeries.coeff_sum, HahnSeries.coeff_smul,
      smul_eq_mul]
    rw [coeffIdentity_188 hC j (by omega), Finset.sum_eq_zero, add_zero]
    intro l hl
    have : i ≠ l := by simp at hl; omega
    rw [coeffIdentity_188 hC l (by omega)]
    simp [this]
  refine ⟨by simpa using key j le_rfl, fun n hn => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
  rw [key i (by omega)]
  simp only [ite_eq_right_iff]
  omega

private theorem rangeIdentity_117 {g : ℕ} (C : MvPolynomialPolynomialConstBallData R g) (ρ : R →+* R') (j : ℕ) (c : ℕ → R) :
    (rangeInProof_82 C j c).map ρ = rangeInProof_82 (C.map ρ) j (fun l => ρ (c l)) := by
  ext n
  simp [rangeInProof_82, MvPolynomialPolynomialConstBallData.map, HahnSeries.coeff_sum, map_sum]

theorem coeffConditionEqValue (coreInProof_3 : DegreeMvPolynomialCondition) (freeRingFilterCondition : MetricDistPData) {O : Type} [CommRing O]
    [IsLocalRing O] {g n : ℕ} {D : CellData O g n} (hg : 0 < g) (finsuppSingle_53 : IsUnit (small g : O)) (hD : D.IsAdmissibleImpl)
    (hUnivGtGood : (D.map (residue O)).notInPrime) :
    ∃ (Ψ : O⸨X⸩ ≃ₐ[O] O⸨X⸩) (y : ℕ → O⸨X⸩) (L : O⸨X⸩), CoeffCondition_4 1 Ψ ∧
      SubmoduleLenCondition g (D.ring.map (Ψ : O⸨X⸩ →ₐ[O] O⸨X⸩)) y ∧
      (∀ j ∈ Set.Icc (2 * g) (4 * g + 1), LowStepFtopData (maximalIdeal O : Set O) (y j - single (-(j : ℤ)) 1)) ∧
      L ∈ D.ring ∧ Ψ L = y (2 * g) ∧ ∀ i, valueImpl (D.val i) L ∈ maximalIdeal O := by
  have hS := coreInProof_3.cells.rootIff
  obtain ⟨T, hT, hMaxIdentity⟩ := hUnivGtGood
  have hValueEqZero_19 : (D.toMvPolynomialPolynomialConstBallData.map (residue O)).IsAdmissibleImpl :=
    ((hS.genusInProof O g D.toMvPolynomialPolynomialConstBallData hD.1).2.2.2.2.2.1 (ResidueField O) (residue O)).1
  obtain ⟨Φ₁, ⟨hΦ₁, hRootResidueField⟩, -⟩ := hS.root (ResidueField O) 1 T one_pos (by simp) hT
  have hSingleIdentity_11 : Φ₁ T = single (-1 : ℤ) 1 := by simpa using hRootResidueField
  have hCoeffConditionEqBy_2 : CoeffCondition_4 1 Φ₁.symm := by
    simpa using (((hS.genusInProof_2 (ResidueField O)).2 1).2 Φ₁ hΦ₁).1
  have hTeqImpl : ∀ j : ℕ, T ^ j = Φ₁.symm (single (-(j : ℤ)) 1) := by
    intro j
    rw [← singleIdentity_72, ← hSingleIdentity_11, ← map_pow, AlgEquiv.symm_apply_apply]
  have hCoeffConditionIdentity_2 : ∀ j : ℕ, CoeffCondition_2 j (T ^ j) := fun j => by
    rw [hTeqImpl j]
    exact coeffCondition_41 hCoeffConditionEqBy_2 (coeffConditionSingle j)
  have hPowEqSingle : ∀ j : ℕ, Φ₁ (T ^ j) = single (-(j : ℤ)) 1 := fun j => by
    rw [hTeqImpl j, AlgEquiv.apply_symm_apply]
  have hMulBound_61 : ∀ j, 2 * g ≤ j →
      T ^ j = rangeInProof_82 (D.toMvPolynomialPolynomialConstBallData.map (residue O)) j (fun l => (T ^ j).coeff (-(l : ℤ))) := by
    intro j hj
    have hexpImpl := ((hS.genusInProof _ g _ hValueEqZero_19).1 (T ^ j)).1 (hMaxIdentity j hj).1
    rw [finsum_eq_sum_of_support_subset (s := Finset.range (j + 1))] at hexpImpl
    · conv_lhs => rw [hexpImpl]
      rw [Finset.sum_range_succ, (hCoeffConditionIdentity_2 j).1, one_smul, add_comm]
      rfl
    · intro l hl
      simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hl ⊢
      by_contra hlj
      exact hl (by rw [(hCoeffConditionIdentity_2 j).2 _ (by omega), zero_smul])
  let σ := Function.surjInv (residue_surjective (R := O))
  let L : ℕ → O⸨X⸩ := fun j => rangeInProof_82 D.toMvPolynomialPolynomialConstBallData j (fun l => σ ((T ^ j).coeff (-(l : ℤ))))
  have hSubtypeEqMvPolynomial : ∀ j, 2 * g ≤ j → (L j).map (residue O) = T ^ j := by
    intro j hj
    rw [rangeIdentity_117]
    simp only [σ, Function.surjInv_eq]
    exact (hMulBound_61 j hj).symm
  have hCoeffConditionIdentity : ∀ j, 2 * g ≤ j → CoeffCondition_2 j (L j) := fun j hj => coeffConditionRange hD.1 hj _
  have hunit : IsUnit ((2 * g : ℕ) : O) := by
    refine isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) ?_)) finsuppSingle_53
    calc 2 * g ≤ 4 * g + 2 := by omega
      _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  obtain ⟨Θ, ⟨hΘ, hSingleIdentity_4⟩, -⟩ := hS.root O (2 * g) (L (2 * g)) (by omega) hunit (hCoeffConditionIdentity _ le_rfl)
  obtain ⟨carrierInProof, hCarrierBound, hCarrier⟩ :=
    (((hS.genusInProof_2 O).2 1).2 Θ hΘ).2.2.1 (ResidueField O) (residue O)
  rw [map_one] at hCarrierBound
  have hCarrierIdentity_3 : carrierInProof = Φ₁ := by
    have hIsUnitEqBy_8 : IsUnit ((2 * g : ℕ) : ResidueField O) := by
      rw [← map_natCast (residue O)]
      exact hunit.map _
    obtain ⟨Φ₀, -, huniq⟩ := hS.root (ResidueField O) (2 * g) (T ^ (2 * g)) (by omega) hIsUnitEqBy_8 (hCoeffConditionIdentity_2 _)
    have h1 : carrierInProof = Φ₀ := huniq carrierInProof ⟨hCarrierBound, by
      rw [← hSubtypeEqMvPolynomial _ le_rfl, hCarrier, hSingleIdentity_4, singleIdentity_56]⟩
    have h2 : Φ₁ = Φ₀ := huniq Φ₁ ⟨hΦ₁, by rw [hPowEqSingle]⟩
    rw [h1, h2]
  have hred : ∀ j, 2 * g ≤ j → (Θ (L j)).map (residue O) = single (-(j : ℤ)) 1 := by
    intro j hj
    rw [← hCarrier, hSubtypeEqMvPolynomial j hj, hCarrierIdentity_3, hPowEqSingle]
  refine ⟨Θ, fun j => Θ (L j), L (2 * g), hΘ, ⟨hSingleIdentity_4, fun j hj => ⟨Subalgebra.mem_map.2 ⟨L j,
    rangeMembership_26 D.toMvPolynomialPolynomialConstBallData _ _, rfl⟩, coeffCondition_41 hΘ (hCoeffConditionIdentity j hj.1)⟩⟩, fun j hj n => ?_,
    rangeMembership_26 D.toMvPolynomialPolynomialConstBallData _ _, rfl, fun i => ?_⟩
  · have hn := congrArg (fun y : (ResidueField O)⸨X⸩ => y.coeff n) (hred j hj.1)
    simp only [HahnSeries.map_coeff] at hn
    show (Θ (L j) - single (-(j : ℤ)) 1).coeff n ∈ maximalIdeal O
    rw [← residue_eq_zero_iff, HahnSeries.coeff_sub, map_sub, hn, ← singleIdentity_56 (residue O), HahnSeries.map_coeff,
      sub_self]
  · rw [← residue_eq_zero_iff]
    have hvImpl := ((freeRingFilterCondition O g D.toMvPolynomialPolynomialConstBallData hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.1 (ResidueField O) (residue O)
    rw [← hvImpl.2, hSubtypeEqMvPolynomial _ le_rfl]
    exact (hMaxIdentity (2 * g) le_rfl).2 i

end Arithmetic.MilnorWood.MarkedCurves.ProofTable.CoeffSingleSameSinglePowTheory

module
public import P.NumberFieldHouses.WeightedWittVectors.PrimeMvPolynomialCondition2

public section

noncomputable section
namespace Arithmetic.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.BinaryForms

namespace CardPrimeCondition_6

section SubgroupCoreConditionCondition
variable {K : Type} [Field K] {d r : ℕ}

def valuationEqAlgebraMap (zMemO : ℕ) (E : ℕ → ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (j : ℕ) (i : Fin d) :
    MvPolynomial (IhCases r × Fin d) K :=
  if j ≤ (i : ℕ) then mvPolynomialInProof_361 K d r zMemO h i else mvPolynomialInProof_82 K d r zMemO (E ((i : ℕ) + 1)) δ i

theorem mvPolynomialEqProd_4 (zMemO : ℕ) (E : ℕ → ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (j : ℕ) :
    mvPolynomialInProof_43 K d r zMemO E h δ j = ∏ i, valuationEqAlgebraMap (r := r) zMemO E h δ j i := by
  unfold mvPolynomialInProof_43 valuationEqAlgebraMap
  rw [Finset.prod_ite]
  congr 2
  ext i
  simp [not_le]

theorem mvPolynomialEqUniv_2 (zMemO : ℕ) (E : ℕ → ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) {j : ℕ}
    (hj : j < d) :
    mvPolynomialInProof_43 K d r zMemO E h δ j = mvPolynomialInProof_361 K d r zMemO h ⟨j, hj⟩ *
        ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, valuationEqAlgebraMap (r := r) zMemO E h δ j i ∧
      mvPolynomialInProof_43 K d r zMemO E h δ (j + 1) = mvPolynomialInProof_82 K d r zMemO (E (j + 1)) δ ⟨j, hj⟩ *
        ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, valuationEqAlgebraMap (r := r) zMemO E h δ j i := by
  refine ⟨?_, ?_⟩ <;> rw [mvPolynomialEqProd_4, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
  · simp [valuationEqAlgebraMap]
  · congr 1
    · simp [valuationEqAlgebraMap]
    · refine Finset.prod_congr rfl fun i hmem => ?_
      have hNeInProof : (i : ℕ) ≠ j := fun e => (Finset.mem_erase.1 hmem).1 (Fin.ext e)
      simp only [valuationEqAlgebraMap]
      by_cases h1 : j ≤ (i : ℕ)
      · simp [h1, show j + 1 ≤ (i : ℕ) by omega]
      · simp [h1, show ¬j + 1 ≤ (i : ℕ) by omega]

theorem totalDegreeLeAdd_2 {σ : Type} {x y : MvPolynomial σ K} {m n : ℕ} (hx : x.totalDegree ≤ m)
    (hy : y.totalDegree ≤ n) : (x * y).totalDegree ≤ m + n :=
  (totalDegree_mul x y).trans (add_le_add hx hy)

theorem mvPolynomialNonpos_6 {σ : Type} (c : K) (n : ℕ) : (C c ^ n : MvPolynomial σ K).totalDegree ≤ 0 := by
  rw [← map_pow, totalDegree_C]

theorem mvPolynomialBound_41 (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (i : Fin d)
    (hh : (h i).IsHomogeneous (δ i)) : (mvPolynomialInProof_63 K d r h i).totalDegree ≤ δ i := by
  have e : mvPolynomialInProof_63 K d r h i = rename ![(IhCases.polynomialMvPolynomial_4, i), (IhCases.valuationEqSubring, i)] (h i) := by
    unfold mvPolynomialInProof_63
    congr 1
    exact algHom_ext fun k => by fin_cases k <;> simp
  rw [e]
  refine (totalDegree_rename_le _ _).trans ?_
  by_cases h0 : h i = 0
  · simp [h0]
  · exact (hh.totalDegree h0).le

theorem mvPolynomialLeD_2 (s : Finset (Fin d)) :
    (∏ i ∈ s, (X (IhCases.polynomialMvPolynomial_4, i) : MvPolynomial (IhCases r × Fin d) K)).totalDegree ≤ d := by
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans ?_
  · rw [totalDegree_X]
  · simpa using Finset.card_le_univ s

theorem totalDegreeLeAdd_18 (zMemO : ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (i : Fin d)
    (hh : (h i).IsHomogeneous (δ i)) : (mvPolynomialInProof_361 K d r zMemO h i).totalDegree ≤ zMemO + δ i :=
  totalDegreeLeAdd_2 (totalDegree_X_pow _ _).le (mvPolynomialBound_41 h δ i hh)

theorem mvPolynomialLeAdd_22 (zMemO e : ℕ) (δ : Fin d → ℕ) (i : Fin d) :
    (mvPolynomialInProof_82 K d r zMemO e δ i).totalDegree ≤ zMemO + δ i + e * d :=
  totalDegreeLeAdd_2 (totalDegree_X_pow _ _).le
    ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (mvPolynomialLeD_2 _)))

end SubgroupCoreConditionCondition

theorem grpOverMemSubmoduleDep_3 {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ}
    (h0 : ∀ l, 1 ≤ dep l) {K : Type} [Field K] (f : MvPolynomial ι K) {n : ℕ} (hf : f.totalDegree ≤ n) :
    grpOver p dep K f ∈ submoduleDep p dep K 1 (n : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine depIffSupport.2 fun b hb => ?_
  rw [depIffSupport_2.1 (grpOverMemSubmoduleDep (p := p) h0 (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)

theorem finrankBound_10 (q s l m κ d r : ℕ) (hd : 1 ≤ d) (hq : 1 ≤ q) (hr : 2 ≤ r) {j : ℕ} (hj : j < d) :
    submoduleMaxBeta q s l m ≤ submoduleMaxBeta_5 q s l m κ ∧ κ + 1 ≤ submoduleMaxBeta_5 q s l m κ ∧
      submoduleMaxBeta_5 q s l m κ ≤ submoduleMaxBeta_3 d q s l m κ (j + 1) ∧
      (∀ i < j, submoduleMaxBeta_3 d q s l m κ (i + 1) ≤ submoduleMaxBeta_3 d q s l m κ (j + 1)) ∧
      8 * d * submoduleMaxBeta_3 d q s l m κ (j + 1) ≤ submoduleMaxBeta_3 d q s l m κ (d + 1) ∧
      50 * d * submoduleMaxBeta_3 d q s l m κ (d + 1) ≤ cardInProof d q r s l m κ / 2 := by
  have h8Impl : 1 ≤ 8 * d := by omega
  refine ⟨by unfold submoduleMaxBeta_5; omega, by unfold submoduleMaxBeta_5; omega, ?_, fun i hi => ?_, ?_, ?_⟩
  · simp only [submoduleMaxBeta_3]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos h8Impl)
  · simp only [submoduleMaxBeta_3]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right h8Impl (by omega))
  · simp only [submoduleMaxBeta_3]
    calc 8 * d * ((8 * d) ^ (j + 1) * submoduleMaxBeta_5 q s l m κ) = (8 * d) ^ (j + 2) * submoduleMaxBeta_5 q s l m κ := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right h8Impl (by omega))
  · rw [Nat.le_div_iff_mul_le (by norm_num)]
    have h4 : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
    have hqr : 1 ≤ q * r ^ 4 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    unfold cardInProof
    calc 50 * d * submoduleMaxBeta_3 d q s l m κ (d + 1) * 2 = 100 * d * 1 * submoduleMaxBeta_3 d q s l m κ (d + 1) := by ring
      _ ≤ 100 * d * (q * r ^ 4) * (submoduleMaxBeta_2 q m + submoduleMaxBeta_4 s l m + submoduleMaxBeta q s l m + submoduleMaxBeta_3 d q s l m κ (d + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hqr) (Nat.le_add_left _ _)
      _ = _ := by ring

theorem grpOverMemSubmodule_14 (arithmeticAllDegreesForm : PrimeCharPCondition_15) (totalDegreeXPow : PrimeSubmoduleCondition_2) (p : ℕ) [Fact p.Prime] (d q r m k K' : ℕ)
    (hk : 1 ≤ k) (L : LocalResolutionData p (ResidueGeometry.PrimeFieldClosure p) d q) (i : Fin d) :
    grpOver p (arithmeticInProof_34 d r m) _ (mvPolynomialInProof_157 (ResidueGeometry.PrimeFieldClosure p) d r (residualByPow p (ResidueGeometry.PrimeFieldClosure p) m (L.wittVector_61 i 2)) i) ∈
      submoduleInProof_128 p (ResidueGeometry.PrimeFieldClosure p) d r m k (L.evalEqZero_4 r K') := by
  obtain ⟨hmapImpl, hEqInProof_34, -⟩ := totalDegreeXPow p (ResidueGeometry.PrimeFieldClosure p) d r m k (L.evalEqZero_4 r K') i
  have e : mvPolynomialInProof_157 (ResidueGeometry.PrimeFieldClosure p) d r (residualByPow p (ResidueGeometry.PrimeFieldClosure p) m (L.wittVector_61 i 2)) i =
      rename (fun y => (y, i)) (map (residualByPow p (ResidueGeometry.PrimeFieldClosure p) m) (L.evalEqZero_4 r K' i 4)) := by
    simp [mvPolynomialInProof_157, LocalResolutionData.evalEqZero_4, hNeBoundedDegree]
  rw [e, ← hEqInProof_34]
  exact hmapImpl (Submodule.mem_map_of_mem (arithmeticAllDegreesForm p (ResidueGeometry.PrimeFieldClosure p) r m k (L.evalEqZero_4 r K' i) 4 hk))

end CardPrimeCondition_6

open CardPrimeCondition_6 in
theorem hbasisApplyFinrankBound : CardPrimeCondition_6 := by
  intro arithmeticAllDegreesForm totalDegreeXPow hL0Impl q s l m κ d r k hd hq hr hk p _ hkp L h δ hh j hj
  obtain ⟨depInProof_135, hHbasisApplyFinrankBound, hbasisApply, hEi, liftInProof_38, hN⟩ := finrankBound_10 q s l m κ d r hd hq hr hj
  set i0 : Fin d := ⟨j, hj⟩
  set subfieldInProof := ResidueGeometry.PrimeFieldClosure p
  set depInProof_5 := submoduleMaxBeta q s l m
  set E := submoduleMaxBeta_3 d q s l m κ (j + 1)
  set G' := submoduleMaxBeta_3 d q s l m κ (d + 1)
  set B := submoduleMaxBeta_5 q s l m κ
  set N := cardInProof d q r s l m κ / 2
  set c := residualByPow p subfieldInProof m (L.wittVector_61 i0 2)
  have hc : c ≠ 0 := ((L.valuationEqOne_40 i0 2).map (residualByPow p subfieldInProof m)).ne_zero
  obtain ⟨Q₁, Q₂, Q₃, h1, h2, h3, hE⟩ := hL0Impl subfieldInProof d r h δ E c i0 (hh i0).1 (hh i0).2.1 hc
  obtain ⟨subfieldInProof_128, hAddEqPow_3⟩ := mvPolynomialEqUniv_2 (K := subfieldInProof) (r := r) depInProof_5 (submoduleMaxBeta_3 d q s l m κ) h δ hj
  set R := ∏ i ∈ Finset.univ.erase i0, valuationEqAlgebraMap (K := subfieldInProof) (r := r) depInProof_5 (submoduleMaxBeta_3 d q s l m κ) h δ j i
  set P := ∏ i ∈ Finset.univ.erase i0, (X (IhCases.polynomialMvPolynomial_4, i) : MvPolynomial (IhCases r × Fin d) subfieldInProof) with hP
  set a := (X (IhCases.polynomialMvPolynomial_4, i0) : MvPolynomial (IhCases r × Fin d) subfieldInProof) with ha
  set u := (C c⁻¹ ^ E : MvPolynomial (IhCases r × Fin d) subfieldInProof) with hu
  have hprodImpl : (∏ i, (X (IhCases.polynomialMvPolynomial_4, i) : MvPolynomial (IhCases r × Fin d) subfieldInProof)) ^ E = a ^ E * P ^ E := by
    rw [← mul_pow, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
  have hu1 : u * C c ^ E = 1 := by
    rw [hu, ← mul_pow, ← C_mul, inv_mul_cancel₀ hc, C_1, one_pow]
  have key : mvPolynomialInProof_43 subfieldInProof d r depInProof_5 (submoduleMaxBeta_3 d q s l m κ) h δ (j + 1) =
      mvPolynomialInProof_43 subfieldInProof d r depInProof_5 (submoduleMaxBeta_3 d q s l m κ) h δ j * (u * P ^ E * Q₁) +
        (∏ i, (X (IhCases.polynomialMvPolynomial_4, i) : MvPolynomial (IhCases r × Fin d) subfieldInProof)) ^ E * (u * a ^ depInProof_5 * R * Q₂) +
        mvPolynomialInProof_157 subfieldInProof d r c i0 * (u * a ^ depInProof_5 * P ^ E * R * Q₃) := by
    rw [hAddEqPow_3, subfieldInProof_128, hprodImpl]
    simp only [mvPolynomialInProof_82, mvPolynomialInProof_361]
    rw [← hP, ← ha]
    linear_combination (u * (a ^ depInProof_5 * P ^ E * R)) * hE - (a ^ δ i0 * (a ^ depInProof_5 * P ^ E * R)) * hu1
  have hδ : δ i0 ≤ κ := (hh i0).2.2
  have hfac : ∀ i : Fin d, (valuationEqAlgebraMap (K := subfieldInProof) (r := r) depInProof_5 (submoduleMaxBeta_3 d q s l m κ) h δ j i).totalDegree ≤
      2 * B + E * d := by
    intro i
    have hi := (hh i).2.2
    unfold valuationEqAlgebraMap
    split_ifs with hji
    · have := totalDegreeLeAdd_18 (r := r) depInProof_5 h δ i (hh i).2.1
      nlinarith
    · have e1 := mvPolynomialLeAdd_22 (K := subfieldInProof) (r := r) depInProof_5 (submoduleMaxBeta_3 d q s l m κ ((i : ℕ) + 1)) δ i
      have e2 := Nat.mul_le_mul_right d (hEi i (by omega))
      omega
  have hInsertNotMem : R.totalDegree ≤ 2 * (d * B) + d * (E * d) := by
    rw [show 2 * (d * B) + d * (E * d) = d * (2 * B + E * d) by ring]
    refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => hfac i).trans ?_)
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simp))
  have hNatDegreeLeN : (P ^ E).totalDegree ≤ E * d :=
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (mvPolynomialLeD_2 _))
  have haK : (a ^ depInProof_5).totalDegree ≤ depInProof_5 := (totalDegree_X_pow _ _).le
  have hu0 : u.totalDegree ≤ 0 := mvPolynomialNonpos_6 _ _
  have hLeMulOfPosLeftIdentity : E ≤ G' := (Nat.le_mul_of_pos_left E (by omega)).trans liftInProof_38
  have realInProof_112 : B ≤ G' := hbasisApply.trans hLeMulOfPosLeftIdentity
  have detFinThree_13 : E * d ≤ G' :=
    ((Nat.mul_le_mul_left E (show d ≤ 8 * d by omega)).trans (le_of_eq (by ring))).trans liftInProof_38
  have hDLeCard : d * (E * d) ≤ d * G' := Nat.mul_le_mul_left d detFinThree_13
  have hdB : d * B ≤ d * G' := Nat.mul_le_mul_left d realInProof_112
  have hMulEqLeMulOfPosLeft_2 : G' ≤ d * G' := Nat.le_mul_of_pos_left _ hd
  have hN' : 50 * (d * G') ≤ N := (le_of_eq (by ring)).trans hN
  have h0 : ∀ y : IhCases r × Fin d, 1 ≤ arithmeticInProof_34 d r m y := fun _ => Nat.succ_pos m
  have hD : ∀ y : MvPolynomial (IhCases r × Fin d) subfieldInProof, y.totalDegree ≤ N →
      grpOver p (arithmeticInProof_34 d r m) _ y ∈ submoduleDep p (arithmeticInProof_34 d r m) _ 1 (N : ℝ) := fun y hy => grpOverMemSubmoduleDep_3 h0 y hy
  have hk1Impl : 1 ≤ k := by
    have : 1 ≤ B := by omega
    have : 1 ≤ G' := by omega
    have : 50 * d * G' ≤ cardInProof d q r s l m κ := hN.trans (Nat.div_le_self _ _)
    have : 1 ≤ d * G' := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    have : 50 * d * G' = 50 * (d * G') := by ring
    omega
  rw [key, map_add, map_add]
  refine add_mem (add_mem ?_ ?_) ?_ <;> rw [map_mul] <;> refine Submodule.mul_mem_mul ?_ (hD _ ?_)
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · have := totalDegreeLeAdd_2 (totalDegreeLeAdd_2 hu0 hNatDegreeLeN) h1
    omega
  · refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
    rw [map_pow, map_prod]
    exact Submodule.mem_span_singleton_self _
  · have := totalDegreeLeAdd_2 (totalDegreeLeAdd_2 (totalDegreeLeAdd_2 hu0 haK) hInsertNotMem) h2
    omega
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (grpOverMemSubmodule_14 arithmeticAllDegreesForm totalDegreeXPow p d q r m k _ hk1Impl L i0))
  · have := totalDegreeLeAdd_2 (totalDegreeLeAdd_2 (totalDegreeLeAdd_2 (totalDegreeLeAdd_2 hu0 haK) hNatDegreeLeN) hInsertNotMem) h3
    omega

end Arithmetic.BinaryForms.WittVectorWeights

import P.AbcPolynomialMethod.AbcNullCertificates.MvPolynomialMvPolynomialCondition
import P.AbcPolynomialMethod.AbcNullCertificates.AddLeLamIdentity

noncomputable section
namespace Arithmetic.A
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard

section alg
variable {K : Type} [Field K] {d r : ℕ}

def singleEqFactorial (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) (i : Fin d) : MvPolynomial (LtImpl r × Fin d) K :=
  if j ≤ (i : ℕ) then mvPolynomialInProof_63 K d r h i else mvPolynomialInProof_82 K d r κ δ i

theorem mvPolynomialEqProd_8 (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) :
    mvPolynomialInProof_43 K d r h κ δ j = ∏ i, singleEqFactorial (r := r) h κ δ j i := by
  unfold mvPolynomialInProof_43 singleEqFactorial
  rw [Finset.prod_ite]
  congr 2
  ext i
  simp [not_le]

theorem mvPolynomialIdentity_558 (h : MvPolynomial (Fin 2) K) (κ δ : ℕ) {j : ℕ} (hj : j < d) :
    mvPolynomialInProof_43 K d r h κ δ j = mvPolynomialInProof_63 K d r h ⟨j, hj⟩ * ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, singleEqFactorial (r := r) h κ δ j i ∧
    mvPolynomialInProof_43 K d r h κ δ (j + 1) = mvPolynomialInProof_82 K d r κ δ ⟨j, hj⟩ * ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, singleEqFactorial (r := r) h κ δ j i := by
  constructor
  · rw [mvPolynomialEqProd_8, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
    simp [singleEqFactorial]
  · rw [mvPolynomialEqProd_8, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
    congr 1
    · simp [singleEqFactorial]
    · refine Finset.prod_congr rfl fun i hmem => ?_
      have hNeInProof : (i : ℕ) ≠ j := fun e => (Finset.mem_erase.1 hmem).1 (Fin.ext e)
      simp only [singleEqFactorial]
      by_cases h1 : j ≤ (i : ℕ)
      · rw [if_pos (by omega), if_pos h1]
      · rw [if_neg (by omega), if_neg h1]

theorem mvPolynomialLeCard_10 (s : Finset (Fin d)) (y : LtImpl r) :
    (∏ i ∈ s, (X (y, i) : MvPolynomial (LtImpl r × Fin d) K)).totalDegree ≤ s.card := by
  refine (totalDegree_finset_prod _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
  rw [totalDegree_X]

theorem mvPolynomialBound_40 (h : MvPolynomial (Fin 2) K) {δ : ℕ} (hh : h.IsHomogeneous δ) (i : Fin d) :
    (mvPolynomialInProof_63 K d r h i).totalDegree ≤ δ := by
  have H : (mvPolynomialInProof_63 K d r h i).IsHomogeneous (1 * δ) := by
    unfold mvPolynomialInProof_63
    rw [aeval_def]
    refine hh.eval₂ _ _ (fun c => isHomogeneous_C _ c) (fun k => ?_)
    fin_cases k
    · exact isHomogeneous_X _ _
    · exact (isHomogeneous_X _ _).sub (isHomogeneous_X _ _)
  rw [one_mul] at H
  exact H.totalDegree_le

theorem mvPolynomialLeAdd_26 (κ δ : ℕ) (i : Fin d) :
    (mvPolynomialInProof_82 K d r κ δ i).totalDegree ≤ δ + subgroupEquivMvPolynomial d κ i + subgroupEquivMvPolynomial d κ i * d := by
  unfold mvPolynomialInProof_82
  refine (totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans (add_le_add ?_ ?_)) ?_)
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one])
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one])
  · refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ((mvPolynomialLeCard_10 _ _).trans ?_))
    exact (Finset.card_le_univ _).trans (by simp)

end alg

theorem grpOverMemDep {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ}
    (h0 : ∀ l, 1 ≤ dep l) {K : Type} [Field K] (f : MvPolynomial ι K) {N : ℕ} (hf : f.totalDegree ≤ N) :
    grpOver p dep K f ∈ submoduleDep p dep K 1 (N : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine depIffSupport.2 fun b hb => ?_
  rw [depIffSupport_2.1 (grpOverMemSubmoduleDep (p := p) h0 (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)

theorem subgroupEquivBound_4 {d : ℕ} (hd : 1 ≤ d) {r : ℕ} (hr : 2 ≤ r) (s l m κ : ℕ) {j : ℕ} (hj : j < d) :
    d * (κ + (d + 1) * subgroupEquiv d κ j) + subgroupEquiv d κ (j + 1) * d + 3 * subgroupEquiv d κ (j + 1) + κ ≤ powEqMul d r s l m κ / 2 := by
  have hG : subgroupEquiv d κ (j + 1) = 8 * d * subgroupEquiv d κ j := by unfold subgroupEquiv; ring
  have hgeImpl := addLeSubgroupEquiv hd κ j
  have hmono := subgroupEquivBound hd κ (show j + 1 ≤ d + 1 by omega)
  have h1r : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hkA : 50 * d * subgroupEquiv d κ (d + 1) ≤ powEqMul d r s l m κ / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have e1 := Nat.mul_le_mul_right (subgroupEquiv d κ (d + 1)) (Nat.mul_le_mul_left (100 * d) h1r)
    have e2 : 100 * d * r ^ 4 * subgroupEquiv d κ (d + 1) ≤ powEqMul d r s l m κ := by
      unfold powEqMul
      exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    calc 50 * d * subgroupEquiv d κ (d + 1) * 2 = 100 * d * 1 * subgroupEquiv d κ (d + 1) := by ring
      _ ≤ _ := e1.trans e2
  have ha : (d + 1) * subgroupEquiv d κ j ≤ subgroupEquiv d κ (j + 1) := by
    rw [hG]; exact Nat.mul_le_mul_right _ (by omega)
  have hb := Nat.mul_le_mul_left d ha
  have hc : subgroupEquiv d κ (j + 1) ≤ d * subgroupEquiv d κ (j + 1) := Nat.le_mul_of_pos_left _ hd
  have hDLeCard := Nat.mul_le_mul_left (50 * d) hmono
  nlinarith

theorem subfieldSubgroupEquiv : PrimeMvPolynomialCondition_41 := by
  intro arithmeticAllDegreesForm depInProof_139 hL0Impl s l m κ d r k hd hr hl hk p _ hkp h δ listHeightLog hh hδ j hj
  have hB := subgroupEquivBound_4 hd hr s l m κ hj
  obtain ⟨Q₁, Q₂, Q₃, Q₄, h1, h2, h3, h4, hE⟩ :=
    hL0Impl (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) d r h δ (subgroupEquiv d κ (j + 1)) ⟨j, hj⟩ listHeightLog hh
  obtain ⟨subfieldInProof_128, hAddEqPow_3⟩ := mvPolynomialIdentity_558 (K := ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (r := r) h κ δ hj
  set i0 : Fin d := ⟨j, hj⟩ with hi0Impl
  set G := subgroupEquiv d κ (j + 1) with hGdef
  set R := ∏ i ∈ Finset.univ.erase i0, singleEqFactorial (K := ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (r := r) h κ δ j i with hR
  set C' := (∏ i' ∈ Finset.univ.erase i0,
    (X (LtImpl.c, i') : MvPolynomial (LtImpl r × Fin d) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p))) ^ G with hC'
  have hmi : mvPolynomialInProof_82 (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) d r κ δ i0 = X (LtImpl.c, i0) ^ δ * X (LtImpl.m, i0) ^ G * C' := rfl
  have rangeConst : (X (LtImpl.c, i0) : MvPolynomial (LtImpl r × Fin d) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)) ^ G * C' =
      (∏ i, X (LtImpl.c, i)) ^ G := by
    rw [hC', ← mul_pow]
    exact congrArg (· ^ G) (Finset.mul_prod_erase Finset.univ
      (fun i => (X (LtImpl.c, i) : MvPolynomial (LtImpl r × Fin d) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p))) (Finset.mem_univ i0))
  have key : mvPolynomialInProof_43 (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) d r h κ δ (j + 1) =
      mvPolynomialInProof_43 (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) d r h κ δ j * (C' * Q₁) + (∏ i, X (LtImpl.c, i)) ^ G * (R * Q₂) +
      mvPolynomialInProof_297 (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) d r 4 i0 * (R * C' * Q₃) + mvPolynomialInProof_297 (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) d r 5 i0 * (R * C' * Q₄) := by
    rw [hAddEqPow_3, subfieldInProof_128, hmi, hE, ← rangeConst]; ring
  have hk1Impl : 1 ≤ k := by
    have := (powLeAdd_13 s l m κ hd hr).2.1
    omega
  have hrel : ∀ t : Fin 7, grpOver p (arithmeticInProof_59 d r m) _ (mvPolynomialInProof_297 (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) d r t i0) ∈
      submoduleInProof_128 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) d r m k := by
    intro t
    have a1 := arithmeticAllDegreesForm p r m k t hk1Impl
    obtain ⟨b1Impl, b2Impl, -⟩ := depInProof_139 p d r m k i0
    have a2 := b1Impl (Submodule.mem_map_of_mem a1)
    rw [AlgHom.toLinearMap_apply, b2Impl] at a2
    exact a2
  have hTopIdentity_6 : ∀ i : Fin d, (singleEqFactorial (K := ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (r := r) h κ δ j i).totalDegree ≤ κ + (d + 1) * subgroupEquiv d κ j := by
    intro i
    unfold singleEqFactorial
    split_ifs with hji
    · exact (mvPolynomialBound_40 h hh i).trans (by omega)
    · refine (mvPolynomialLeAdd_26 κ δ i).trans ?_
      have : subgroupEquivMvPolynomial d κ i ≤ subgroupEquiv d κ j := subgroupEquivBound hd κ (by omega)
      have := Nat.mul_le_mul_right d this
      unfold subgroupEquivMvPolynomial at *
      nlinarith
  have hInsertNotMem : R.totalDegree ≤ d * (κ + (d + 1) * subgroupEquiv d κ j) := by
    refine (totalDegree_finset_prod _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => hTopIdentity_6 i).trans ?_)
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simp))
  have carrierInProof_16 : C'.totalDegree ≤ G * d := by
    refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ((mvPolynomialLeCard_10 _ _).trans ?_))
    exact (Finset.card_le_univ _).trans (by simp)
  have h0 : ∀ l : LtImpl r × Fin d, 1 ≤ arithmeticInProof_59 d r m l := fun _ => Nat.succ_pos m
  have hD : ∀ y : MvPolynomial (LtImpl r × Fin d) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p),
      y.totalDegree ≤ powEqMul d r s l m κ / 2 →
      grpOver p (arithmeticInProof_59 d r m) _ y ∈ submoduleDep p (arithmeticInProof_59 d r m) _ 1 ((powEqMul d r s l m κ / 2 : ℕ) : ℝ) :=
    fun y hy => grpOverMemDep h0 y hy
  rw [key, map_add, map_add, map_add]
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;> rw [map_mul] <;> refine Submodule.mul_mem_mul ?_ (hD _ ?_)
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · exact (totalDegree_mul _ _).trans (by omega)
  · refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
    rw [map_pow, map_prod]
    exact Submodule.mem_span_singleton_self _
  · exact (totalDegree_mul _ _).trans (by omega)
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (hrel 4))
  · have e1 := totalDegree_mul (R * C') Q₃
    have e2 := totalDegree_mul R C'
    omega
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (hrel 5))
  · have e1 := totalDegree_mul (R * C') Q₄
    have e2 := totalDegree_mul R C'
    omega

end Arithmetic.A

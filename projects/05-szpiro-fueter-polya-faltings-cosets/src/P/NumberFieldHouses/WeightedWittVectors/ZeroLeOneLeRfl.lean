import P.NumberFieldHouses.WeightedWittVectors.PrimeMvPolynomialCondition2
import P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep

noncomputable section
namespace Arithmetic.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.BinaryForms

namespace PrimeMvPolynomialCondition_38

section General
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem depMembership_2 (ω : ι → ℝ) : (1 : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω 0 := by
  simpa using powMemDep (Submodule.zero_mem (submoduleDep p dep K ω 0)) 0

theorem depBound {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep p dep K ω γ) :
    Q ∈ submoduleDep p dep K ω γ' :=
  depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h

theorem prodMemDep {σ : Type} (s : Finset σ) (f : σ → idealMvPowerSeries K dep) (g : σ → ℝ) {ω : ι → ℝ}
    (h : ∀ i ∈ s, f i ∈ submoduleDep p dep K ω (g i)) : (∏ i ∈ s, f i) ∈ submoduleDep p dep K ω (∑ i ∈ s, g i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using depMembership_2 (p := p) (K := K) (dep := dep) ω
  · intro a s ha ih h
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mulMemDep (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem submoduleDepMembership_9 {σ : Type} (φ : MvPolynomial σ K →ₐ[K] idealMvPowerSeries K dep) {ω : ι → ℝ} {M : ℝ}
    (hX : ∀ i, φ (X i) ∈ submoduleDep p dep K ω M) {f : MvPolynomial σ K} {δ : ℕ} (hf : f.IsHomogeneous δ) :
    φ f ∈ submoduleDep p dep K ω (δ * M) := by
  classical
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun e he => ?_
  have hdegImpl : ∑ i ∈ e.support, (e i : ℝ) = δ := by
    have h1 := hf (mem_support_iff.1 he)
    have h2 : ∑ i ∈ e.support, e i = δ := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using h1
    exact_mod_cast h2
  rw [monomial_eq, map_mul, algHom_C, Finsupp.prod, map_prod, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul]
  refine Submodule.smul_mem _ _ ?_
  rw [← hdegImpl, Finset.sum_mul]
  exact prodMemDep _ _ _ fun i _ => by rw [map_pow]; exact powMemDep (hX i) (e i)

omit [Fact p.Prime] in
theorem finsuppEqMul (ω : ι → ℝ) (v : elimInr dep) (k : ℕ) :
    asIdealEqP p ω (Finsupp.single v k) = k * (ω v.1.1 * natDegreeBound p v) := by
  rw [asIdealEqP, Finsupp.weight_single, nsmul_eq_mul]

variable {m : ℕ}

theorem depMembership_4 (ω : ι → ℝ) (l : ι) :
    grpOver p (fun _ : ι => m + 1) K (X l) ∈ submoduleDep p (fun _ : ι => m + 1) K ω (ω l) := by
  have hvImpl : (0 : ℕ) < (fun _ : ι => m + 1) l := Nat.succ_pos m
  have e : grpOver p (fun _ : ι => m + 1) K (X l) =
      X (⟨(l, 0), hvImpl⟩ : elimInr (fun _ : ι => m + 1)) ^ p ^ (m + 1 - 1) := by
    rw [grpOver, aeval_X, DepWittVectorTheory.aevalIdentityIdentity (p := p) (K := K) (dep := fun _ : ι => m + 1) (l := l) hvImpl]
    rfl
  rw [e]
  refine depIffSupport.2 fun a ha => ?_
  rw [X_pow_eq_monomial] at ha
  have ha' := Finset.mem_singleton.1 (support_monomial_subset ha)
  subst ha'
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine le_of_eq ?_
  refine (finsuppEqMul (p := p) ω _ _).trans ?_
  simp only [natDegreeBound, Nat.add_sub_cancel, Nat.cast_pow, zero_add, pow_one]
  field_simp
  ring

end General

section SubgroupCoreConditionCondition
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d r m : ℕ}

theorem grpOverMemSubmoduleDep_27 (ω : IhCases r × Fin d → ℝ) {M : ℝ} (h : Fin d → MvPolynomial (Fin 2) K) {δ : ℕ}
    (i : Fin d) (hh : (h i).IsHomogeneous δ) (ha : ω (IhCases.polynomialMvPolynomial_4, i) ≤ M) (hb : ω (IhCases.valuationEqSubring, i) ≤ M) :
    grpOver p (arithmeticInProof_34 d r m) K (mvPolynomialInProof_63 K d r h i) ∈ submoduleDep p (arithmeticInProof_34 d r m) K ω (δ * M) := by
  refine submoduleDepMembership_9
    ((grpOver p (arithmeticInProof_34 d r m) K).comp (aeval ![X (IhCases.polynomialMvPolynomial_4, i), X (IhCases.valuationEqSubring, i)])) ?_ hh
  intro k
  fin_cases k
  · simpa using depBound ha (depMembership_4 (p := p) (K := K) (m := m) ω (IhCases.polynomialMvPolynomial_4, i))
  · simpa using depBound hb (depMembership_4 (p := p) (K := K) (m := m) ω (IhCases.valuationEqSubring, i))

theorem grpOverMemSubmoduleDep_35 (ω : IhCases r × Fin d → ℝ) {M : ℝ} (zMemO : ℕ) (h : Fin d → MvPolynomial (Fin 2) K)
    {δ : ℕ} (i : Fin d) (hh : (h i).IsHomogeneous δ) (ha : ω (IhCases.polynomialMvPolynomial_4, i) ≤ M)
    (hb : ω (IhCases.valuationEqSubring, i) ≤ M) :
    grpOver p (arithmeticInProof_34 d r m) K (mvPolynomialInProof_361 K d r zMemO h i) ∈
      submoduleDep p (arithmeticInProof_34 d r m) K ω (((zMemO : ℝ) + δ) * M) := by
  rw [mvPolynomialInProof_361, map_mul, map_pow]
  refine depBound (le_of_eq (by ring)) (mulMemDep (powMemDep (depBound ha
    (depMembership_4 (p := p) (K := K) (m := m) ω (IhCases.polynomialMvPolynomial_4, i))) zMemO) (grpOverMemSubmoduleDep_27 ω h i hh ha hb))

theorem grpOverMemSubmoduleDep_22 (ω : IhCases r × Fin d → ℝ) {M : ℝ} (zMemO E : ℕ) (δ : Fin d → ℕ) (i : Fin d)
    (ha : ∀ i', ω (IhCases.polynomialMvPolynomial_4, i') ≤ M) :
    grpOver p (arithmeticInProof_34 d r m) K (mvPolynomialInProof_82 K d r zMemO E δ i) ∈
      submoduleDep p (arithmeticInProof_34 d r m) K ω (((zMemO : ℝ) + δ i) * M + E * (((d : ℝ) - 1) * M)) := by
  rw [mvPolynomialInProof_82, map_mul, map_pow, map_pow, map_prod]
  have hP := prodMemDep (p := p) (Finset.univ.erase i)
    (fun i' => grpOver p (arithmeticInProof_34 d r m) K (X (IhCases.polynomialMvPolynomial_4, i'))) (fun _ => M)
    fun i' _ => depBound (ha i') (depMembership_4 (p := p) (K := K) (m := m) ω (IhCases.polynomialMvPolynomial_4, i'))
  have hd : 1 ≤ d := Fin.pos i
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one] at hP
  have H := mulMemDep (powMemDep (depBound (ha i) (depMembership_4 (p := p) (K := K) (m := m) ω (IhCases.polynomialMvPolynomial_4, i)))
    (zMemO + δ i)) (powMemDep hP E)
  refine depBound (le_of_eq ?_) H
  push_cast
  ring

theorem rangeIdentity_42 {j : ℕ} (hj : j ≤ d) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), f i = ∑ i ∈ Finset.range j, f i := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i < j then f i else 0) d, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem univEqMul_6 {j : ℕ} (c : ℝ) :
    ∑ _i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), c +
      ∑ _i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), c = d * c := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun (i : Fin d) _ =>
    show (if j ≤ (i : ℕ) then c else 0) + (if (i : ℕ) < j then c else 0) = c by
      split_ifs <;> first | omega | simp]
  simp

theorem grpOverMemSubmoduleDep_36 (ω : IhCases r × Fin d → ℝ) {M : ℝ} (hM : 0 ≤ M) (zMemO κ : ℕ) (E : ℕ → ℕ)
    (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (hh : ∀ i, (h i).IsHomogeneous (δ i) ∧ δ i ≤ κ)
    (ha : ∀ i, ω (IhCases.polynomialMvPolynomial_4, i) ≤ M) (hb : ∀ i, ω (IhCases.valuationEqSubring, i) ≤ M) {j : ℕ} (hj : j ≤ d) :
    grpOver p (arithmeticInProof_34 d r m) K (mvPolynomialInProof_43 K d r zMemO E h δ j) ∈ submoduleDep p (arithmeticInProof_34 d r m) K ω
      (((d : ℝ) * ((zMemO : ℝ) + κ) + ((d : ℝ) - 1) * ∑ i ∈ Finset.range j, (E (i + 1) : ℝ)) * M) := by
  have hδ : ∀ i, ((zMemO : ℝ) + δ i) * M ≤ ((zMemO : ℝ) + κ) * M := fun i =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left (hh i).2 zMemO) hM
  rw [mvPolynomialInProof_43, map_mul, map_prod, map_prod]
  have h1 := prodMemDep (p := p) (Finset.univ.filter fun i : Fin d => j ≤ (i : ℕ))
    (fun i => grpOver p (arithmeticInProof_34 d r m) K (mvPolynomialInProof_361 K d r zMemO h i)) (fun _ => ((zMemO : ℝ) + κ) * M)
    fun i _ => depBound (hδ i) (grpOverMemSubmoduleDep_35 ω zMemO h i (hh i).1 (ha i) (hb i))
  have h2 := prodMemDep (p := p) (Finset.univ.filter fun i : Fin d => (i : ℕ) < j)
    (fun i => grpOver p (arithmeticInProof_34 d r m) K (mvPolynomialInProof_82 K d r zMemO (E ((i : ℕ) + 1)) δ i))
    (fun i => ((zMemO : ℝ) + κ) * M + (E ((i : ℕ) + 1) : ℝ) * (((d : ℝ) - 1) * M))
    fun i _ => depBound (add_le_add_left (hδ i) _) (grpOverMemSubmoduleDep_22 ω zMemO (E ((i : ℕ) + 1)) δ i ha)
  refine depBound (le_of_eq ?_) (mulMemDep h1 h2)
  rw [Finset.sum_add_distrib, ← add_assoc, univEqMul_6,
    rangeIdentity_42 hj (fun i => (E (i + 1) : ℝ) * (((d : ℝ) - 1) * M)), ← Finset.sum_mul]
  ring

end SubgroupCoreConditionCondition

theorem rangeLeCard_6 {q s l m κ d r : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) (hr : 2 ≤ r) {j : ℕ} (hj : j + 1 ≤ d) :
    d * (submoduleMaxBeta q s l m + κ) + (d - 1) * ∑ i ∈ Finset.range (j + 1), submoduleMaxBeta_3 d q s l m κ (i + 1) ≤
      cardInProof d q r s l m κ := by
  set P := (8 * d) ^ d * submoduleMaxBeta_5 q s l m κ with hPdef
  have hpowImpl : 1 ≤ (8 * d) ^ d := Nat.one_le_pow _ _ (by omega)
  have hK : submoduleMaxBeta q s l m + κ ≤ P := by
    have : submoduleMaxBeta q s l m + κ ≤ submoduleMaxBeta_5 q s l m κ := by unfold submoduleMaxBeta_5; omega
    exact this.trans (Nat.le_mul_of_pos_left _ hpowImpl)
  have htermImpl : ∀ i ∈ Finset.range (j + 1), submoduleMaxBeta_3 d q s l m κ (i + 1) ≤ P := fun i hi => by
    have hi' : i + 1 ≤ d := by have := Finset.mem_range.1 hi; omega
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hi')
  have hS : ∑ i ∈ Finset.range (j + 1), submoduleMaxBeta_3 d q s l m κ (i + 1) ≤ d * P := by
    refine (Finset.sum_le_card_nsmul _ _ _ htermImpl).trans ?_
    rw [Finset.card_range, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hj
  have hlast : submoduleMaxBeta_3 d q s l m κ (d + 1) = 8 * d * P := by
    simp only [submoduleMaxBeta_3, hPdef, pow_succ]
    ring
  have hqr : 1 ≤ q * r ^ 4 := Nat.mul_le_mul hq (Nat.one_le_pow _ _ (by omega))
  have hbig : 100 * d * q * r ^ 4 * submoduleMaxBeta_3 d q s l m κ (d + 1) ≤ cardInProof d q r s l m κ := by
    unfold cardInProof
    exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have hsub : (d - 1) * ∑ i ∈ Finset.range (j + 1), submoduleMaxBeta_3 d q s l m κ (i + 1) ≤ d * (d * P) :=
    Nat.mul_le_mul (Nat.sub_le d 1) hS
  have hdP : d * P + d * (d * P) ≤ 100 * d * q * r ^ 4 * (8 * d * P) := by
    have e1 : d * P ≤ d * (8 * d * P) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
    have e2 : d * (d * P) ≤ d * (8 * d * P) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    have e3Impl : 2 * (d * (8 * d * P)) ≤ 100 * (q * r ^ 4) * (d * (8 * d * P)) :=
      Nat.mul_le_mul_right _ (by omega)
    calc d * P + d * (d * P) ≤ 2 * (d * (8 * d * P)) := by omega
      _ ≤ 100 * (q * r ^ 4) * (d * (8 * d * P)) := e3Impl
      _ = 100 * d * q * r ^ 4 * (8 * d * P) := by ring
  rw [hlast] at hbig
  calc d * (submoduleMaxBeta q s l m + κ) + (d - 1) * ∑ i ∈ Finset.range (j + 1), submoduleMaxBeta_3 d q s l m κ (i + 1)
      ≤ d * P + d * (d * P) := Nat.add_le_add (Nat.mul_le_mul_left _ hK) hsub
    _ ≤ _ := hdP.trans hbig

end PrimeMvPolynomialCondition_38

open PrimeMvPolynomialCondition_38 in
theorem zeroLeOneLeRfl : PrimeMvPolynomialCondition_38 := by
  intro q s l m κ d r hd hq hr p _ K _ h δ hh τ hτ j hj1 hjd
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  refine ⟨?_, ?_⟩
  · have H := grpOverMemSubmoduleDep_36 (p := p) (K := K) (r := r) (m := m) (1 : IhCases r × Fin d → ℝ) zero_le_one
      (submoduleMaxBeta q s l m) κ (submoduleMaxBeta_3 d q s l m κ) h δ hh (fun _ => le_rfl) (fun _ => le_rfl) hjd
    refine depBound ?_ H
    have hN := rangeLeCard_6 (s := s) (l := l) (m := m) (κ := κ) hd hq hr (j := j) hjd
    have hR : ((d * (submoduleMaxBeta q s l m + κ) + (d - 1) * ∑ i ∈ Finset.range (j + 1), submoduleMaxBeta_3 d q s l m κ (i + 1) : ℕ) :
        ℝ) ≤ (cardInProof d q r s l m κ : ℝ) := by exact_mod_cast hN
    push_cast [Nat.cast_sub hd] at hR
    linarith
  · have hM : 0 ≤ maxBeta q r τ := (hτ _).trans (le_max_left _ _)
    have H := grpOverMemSubmoduleDep_36 (p := p) (K := K) (d := d) (r := r) (m := m) (fun x => τ x.1) hM
      (submoduleMaxBeta q s l m) κ (submoduleMaxBeta_3 d q s l m κ) h δ hh (fun _ => le_max_left _ _)
      (fun _ => (le_max_left _ _).trans (le_max_right _ _)) hjd
    refine depBound (le_of_eq ?_) H
    simp only [inlInProof_4]

end Arithmetic.BinaryForms.WittVectorWeights

import P.AbcPolynomialMethod.AbcNullCertificates.MvPolynomialMvPolynomialCondition
import P.AbcPolynomialMethod.AbcNullCertificates.AddLeLamIdentity
import P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep

noncomputable section
namespace Arithmetic.A
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard

section gen
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem depMembership_36 (ω : ι → ℝ) : (1 : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω 0 := by
  simpa using powMemDep (Submodule.zero_mem (submoduleDep p dep K ω 0)) 0

theorem qMemDep_14 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep p dep K ω γ) :
    Q ∈ submoduleDep p dep K ω γ' :=
  depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h

theorem prodMemDep_5 {σ : Type} (s : Finset σ) (f : σ → idealMvPowerSeries K dep) (g : σ → ℝ) {ω : ι → ℝ}
    (h : ∀ i ∈ s, f i ∈ submoduleDep p dep K ω (g i)) : (∏ i ∈ s, f i) ∈ submoduleDep p dep K ω (∑ i ∈ s, g i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using depMembership_36 (p := p) (K := K) (dep := dep) ω
  · intro a s ha ih h
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mulMemDep (h a (Finset.mem_insert_self a s)) (ih fun i mvPolynomialInProof_63 => h i (Finset.mem_insert_of_mem mvPolynomialInProof_63))

theorem depMembership_37 {σ : Type} (φ : MvPolynomial σ K →ₐ[K] idealMvPowerSeries K dep) {ω : ι → ℝ} {M : ℝ}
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
  exact prodMemDep_5 _ _ _ fun i _ => by rw [map_pow]; exact powMemDep (hX i) (e i)

omit [Fact p.Prime] in
theorem finsuppEqMul_6 (ω : ι → ℝ) (v : elimInr dep) (k : ℕ) :
    asIdealEqP p ω (Finsupp.single v k) = k * (ω v.1.1 * natDegreeBound p v) := by
  rw [asIdealEqP, Finsupp.weight_single, nsmul_eq_mul]

variable {m : ℕ}

theorem addMembership_34 (ω : ι → ℝ) (l : ι) :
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
  refine (finsuppEqMul_6 (p := p) ω _ _).trans ?_
  simp only [natDegreeBound, Nat.add_sub_cancel, Nat.cast_pow, zero_add, pow_one]
  field_simp
  ring

end gen

section F
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d r m : ℕ}

theorem mulMembership_60 (ω : LtImpl r × Fin d → ℝ) {M : ℝ} (h : MvPolynomial (Fin 2) K) {δ : ℕ} (hh : h.IsHomogeneous δ)
    (i : Fin d) (ha : ω (LtImpl.a, i) ≤ M) (hc : ω (LtImpl.c, i) ≤ M) :
    grpOver p (arithmeticInProof_59 d r m) K (mvPolynomialInProof_63 K d r h i) ∈ submoduleDep p (arithmeticInProof_59 d r m) K ω (δ * M) := by
  refine depMembership_37 ((grpOver p (arithmeticInProof_59 d r m) K).comp (aeval ![X (LtImpl.a, i), X (LtImpl.c, i) - X (LtImpl.a, i)])) ?_ hh
  intro j
  fin_cases j
  · simpa using qMemDep_14 ha (addMembership_34 (p := p) (K := K) (m := m) ω (LtImpl.a, i))
  · simpa using Submodule.sub_mem _ (qMemDep_14 hc (addMembership_34 (p := p) (K := K) (m := m) ω (LtImpl.c, i)))
      (qMemDep_14 ha (addMembership_34 (p := p) (K := K) (m := m) ω (LtImpl.a, i)))

theorem univMembership_10 (ω : LtImpl r × Fin d → ℝ) (κ δ : ℕ) (i : Fin d) :
    grpOver p (arithmeticInProof_59 d r m) K (mvPolynomialInProof_82 K d r κ δ i) ∈ submoduleDep p (arithmeticInProof_59 d r m) K ω
      (δ * ω (LtImpl.c, i) + (subgroupEquivMvPolynomial d κ i : ℝ) * (ω (LtImpl.m, i) + ∑ i' ∈ Finset.univ.erase i, ω (LtImpl.c, i'))) := by
  simp only [mvPolynomialInProof_82, map_mul, map_pow, map_prod]
  have hP := prodMemDep_5 (p := p) (Finset.univ.erase i) (fun i' => grpOver p (arithmeticInProof_59 d r m) K (X (LtImpl.c, i')))
    (fun i' => ω (LtImpl.c, i')) fun i' _ => addMembership_34 (p := p) (K := K) (m := m) ω (LtImpl.c, i')
  have := mulMemDep (mulMemDep (powMemDep (addMembership_34 (p := p) (K := K) (m := m) ω (LtImpl.c, i)) δ)
    (powMemDep (addMembership_34 (p := p) (K := K) (m := m) ω (LtImpl.m, i)) (subgroupEquivMvPolynomial d κ i))) (powMemDep hP (subgroupEquivMvPolynomial d κ i))
  convert this using 2
  ring

theorem univEqRange_3 {d j : ℕ} (hj : j ≤ d) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), f i = ∑ i ∈ Finset.range j, f i := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i < j then f i else 0) d, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem univEqMul_4 {d : ℕ} (hd : 1 ≤ d) (i : Fin d) (c : ℝ) :
    ∑ _i' ∈ Finset.univ.erase i, c = ((d : ℝ) - 1) * c := by
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one]

theorem univEqMul_5 {d j : ℕ} (c : ℝ) :
    ∑ _i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), c +
      ∑ _i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), c = d * c := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun (i : Fin d) _ => show (if j ≤ (i : ℕ) then c else 0) + (if (i : ℕ) < j then c else 0) = c by
    split_ifs <;> first | omega | simp]
  simp

theorem univMembership_11 (ω : LtImpl r × Fin d → ℝ) {M E : ℝ} (κ : ℕ) (h : MvPolynomial (Fin 2) K) {δ : ℕ}
    (hh : h.IsHomogeneous δ) (ha : ∀ i, ω (LtImpl.a, i) ≤ M) (hc : ∀ i, ω (LtImpl.c, i) ≤ M)
    (hE : ∀ i, ω (LtImpl.m, i) + ∑ i' ∈ Finset.univ.erase i, ω (LtImpl.c, i') ≤ E) (j : ℕ) :
    grpOver p (arithmeticInProof_59 d r m) K (mvPolynomialInProof_43 K d r h κ δ j) ∈ submoduleDep p (arithmeticInProof_59 d r m) K ω
      (d * δ * M + E * ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), (subgroupEquivMvPolynomial d κ i : ℝ)) := by
  rw [mvPolynomialInProof_43, map_mul, map_prod, map_prod]
  have h1 := prodMemDep_5 (p := p) (Finset.univ.filter fun i : Fin d => j ≤ (i : ℕ))
    (fun i => grpOver p (arithmeticInProof_59 d r m) K (mvPolynomialInProof_63 K d r h i)) (fun _ => (δ : ℝ) * M)
    fun i _ => mulMembership_60 ω h hh i (ha i) (hc i)
  have h2 := prodMemDep_5 (p := p) (Finset.univ.filter fun i : Fin d => (i : ℕ) < j)
    (fun i => grpOver p (arithmeticInProof_59 d r m) K (mvPolynomialInProof_82 K d r κ δ i)) (fun i => (δ : ℝ) * M + (subgroupEquivMvPolynomial d κ i : ℝ) * E)
    fun i _ => qMemDep_14 (add_le_add (mul_le_mul_of_nonneg_left (hc i) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (hE i) (Nat.cast_nonneg _))) (univMembership_10 ω κ δ i)
  refine qMemDep_14 (le_of_eq ?_) (mulMemDep h1 h2)
  rw [Finset.sum_add_distrib, ← add_assoc, univEqMul_5, ← Finset.sum_mul]
  ring

end F

theorem univFilter_46 : PrimeMvPolynomialCondition_48 := by
  intro s l m κ d r hd hr p _ h δ hh hδ τ hτ j hj1 hjd
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j + 1), (subgroupEquivMvPolynomial d κ i : ℝ) =
      ∑ k ∈ Finset.range (j + 1), (subgroupEquiv d κ (k + 1) : ℝ) :=
    univEqRange_3 hjd (fun k => (subgroupEquiv d κ (k + 1) : ℝ))
  refine ⟨?_, ?_⟩
  · have H := univMembership_11 (p := p) (K := ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (r := r) (m := m) (1 : LtImpl r × Fin d → ℝ) (M := 1)
      (E := d) κ h hh (fun _ => by simp) (fun _ => by simp)
      (fun i => by simp only [Pi.one_apply]; rw [univEqMul_4 hd]; linarith) (j + 1)
    refine qMemDep_14 ?_ H
    rw [hsum]
    have h1 := rangeLeSubgroupEquiv hd κ (j + 1)
    have h2 := subgroupEquivBound hd κ (show j + 1 + 1 ≤ d + 1 by omega)
    have h3 := addLeSubgroupEquiv hd κ d
    have h4 : d * δ ≤ d * κ := Nat.mul_le_mul_left d hδ
    have h5 : 2 * subgroupEquiv d κ (d + 1) ≤ powEqMul d r s l m κ := by
      have h6Impl : 0 < d * r ^ 4 := Nat.mul_pos (by omega) (by positivity)
      have h7 := Nat.mul_le_mul_right (submoduleInProof_26 m * (l + s + 1) + subgroupEquiv d κ (d + 1)) h6Impl
      unfold powEqMul
      nlinarith
    have hN : d * δ + d * ∑ k ∈ Finset.range (j + 1), subgroupEquiv d κ (k + 1) ≤ powEqMul d r s l m κ := by nlinarith
    have hR : ((d * δ + d * ∑ k ∈ Finset.range (j + 1), subgroupEquiv d κ (k + 1) : ℕ) : ℝ) ≤ (powEqMul d r s l m κ : ℝ) := by
      exact_mod_cast hN
    push_cast at hR
    linarith
  · have hM : 0 ≤ max (τ LtImpl.a) (max (τ LtImpl.b) (τ LtImpl.c)) := (hτ _).trans (le_max_left _ _)
    have H := univMembership_11 (p := p) (K := ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (d := d) (r := r) (m := m) (fun x => τ x.1)
      (M := max (τ LtImpl.a) (max (τ LtImpl.b) (τ LtImpl.c))) (E := ((d : ℝ) - 1) * τ LtImpl.c + τ LtImpl.m) κ h hh
      (fun _ => le_max_left _ _) (fun _ => (le_max_right _ _).trans (le_max_right _ _))
      (fun (i : Fin d) => by simp only [univEqMul_4 hd i]; linarith) (j + 1)
    refine qMemDep_14 ?_ H
    simp only [gam]
    rw [hsum]
    have h1 : (d : ℝ) * δ * max (τ LtImpl.a) (max (τ LtImpl.b) (τ LtImpl.c)) ≤ d * κ * max (τ LtImpl.a) (max (τ LtImpl.b) (τ LtImpl.c)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hδ) (Nat.cast_nonneg d)) hM
    linarith

end Arithmetic.A

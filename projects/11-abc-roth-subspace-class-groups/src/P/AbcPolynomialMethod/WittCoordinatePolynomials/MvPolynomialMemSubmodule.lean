import P.AbcPolynomialMethod.WittCoordinatePolynomials.DenMemSubmoduleDep

open scoped BigOperators
noncomputable section

namespace ExplicitBounds.WittVectorCharPTheory

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section zifyInProof

variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

private theorem depMembership_19 (ω : ι → ℝ) (x : K) : (C x : idealMvPowerSeries K dep) ∈ submoduleDep_2 p dep K ω 0 :=
  depIffSupport_2.2 fun a ha => by
    rw [aEqZero_6 ha]
    simp [asIdealEqP]

private theorem depMemSubmoduleDep_27 [Nontrivial K] (v : elimInr dep) :
    (X v : idealMvPowerSeries K dep) ∈ submoduleDep_2 p dep K 1 (natDegreeBound p v) :=
  depIffSupport_2.2 fun a ha => by
    classical
    rw [MvPolynomial.support_X, Finset.mem_singleton] at ha
    subst ha
    simp [asIdealEqP, Finsupp.weight_single]

private theorem mvPolynomialMemSubmoduleDep_7 {σ : Type} (ω : ι → ℝ) (v : σ) (a : σ →₀ ℕ) :
    (X v : MvPolynomial σ (idealMvPowerSeries K dep)).coeff a ∈ submoduleDep p dep K ω 0 := by
  classical
  rw [MvPolynomial.coeff_X]
  split_ifs
  · exact depMembership_2 le_rfl
  · exact zero_mem _

variable (p K dep) in
private def addSubgroupMvPolynomial_7 (σ : Type) (ω : ι → ℝ) (t : ℝ) :
    AddSubgroup (MvPolynomial σ (idealMvPowerSeries K dep)) where
  carrier := {P | ∀ a, P.coeff a ∈ submoduleDep p dep K ω t}
  add_mem' hP hQ a := by simpa using add_mem (hP a) (hQ a)
  zero_mem' a := by simp
  neg_mem' hP a := by simpa using neg_mem (hP a)

omit [Fact p.Prime] in
private theorem depIffCoeff_2 {σ : Type} {ω : ι → ℝ} {t : ℝ} {P : MvPolynomial σ (idealMvPowerSeries K dep)} :
    P ∈ addSubgroupMvPolynomial_7 p K dep σ ω t ↔ ∀ a, P.coeff a ∈ submoduleDep p dep K ω t := Iff.rfl

variable (p K dep) in
private def mvPolynomialDep_6 (σ : Type) (ω : ι → ℝ) (c : ℝ) :
    WittVectorDegrees.MulCompatibleAddSubgroups (MvPolynomial σ (idealMvPowerSeries K dep)) where
  F k := addSubgroupMvPolynomial_7 p K dep σ ω (c * k)
  one := depIffCoeff_2.2 fun a => by
    classical
    rw [← MvPolynomial.C_1, MvPolynomial.coeff_C]
    split_ifs
    · simpa using depMembership_2 (p := p) (K := K) (dep := dep) (ω := ω) le_rfl
    · exact zero_mem _
  mul := by
    classical
    intro x y P Q hP hQ
    refine depIffCoeff_2.2 fun a => ?_
    rw [MvPolynomial.coeff_mul]
    refine sum_mem fun b _ => ?_
    have h := mulMemDep (depIffCoeff_2.1 hP b.1) (depIffCoeff_2.1 hQ b.2)
    rwa [← mul_add, ← Int.cast_add] at h

variable (p) in
private def depInProof_128 (R : Type) [CommRing R] (dep : ι → ℕ) (c : ℝ) :
    WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries R dep) where
  F k := (submoduleDep_2 p dep R 1 (c * k)).toAddSubgroup
  one := by
    rw [Submodule.mem_toAddSubgroup, Int.cast_zero, mul_zero, ← MvPolynomial.C_1]
    exact depMembership_19 1 1
  mul hP hQ := by
    have h := mulMemDep_3 ((Submodule.mem_toAddSubgroup _).1 hP) ((Submodule.mem_toAddSubgroup _).1 hQ)
    rwa [Submodule.mem_toAddSubgroup, Int.cast_add, mul_add]

private theorem depIffSubmoduleDep_4 {R : Type} [CommRing R] {c : ℝ} {k : ℤ} {P : idealMvPowerSeries R dep} :
    P ∈ (depInProof_128 p R dep c).F k ↔ P ∈ submoduleDep_2 p dep R 1 (c * k) :=
  Submodule.mem_toAddSubgroup _

end zifyInProof

section Universal

variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι κ : Type} {dep : ι → ℕ}

private theorem depGtAevalIdentity_4 (N m : ℕ) (ω : ι → ℝ) (c : ℝ) (i : κ) :
    WittVectorDegrees.AnalyticAtCondition (mvPolynomialDep_6 p K dep (elimInr fun _ : κ => N) ω c) 0 m
      (aevalIdentity p (fun _ : κ => N) (idealMvPowerSeries K dep) i) := by
  classical
  intro k _
  refine depIffCoeff_2.2 fun a => ?_
  simp only [aevalIdentity, WittVector.coeff_mk]
  split_ifs
  · simpa using mvPolynomialMemSubmoduleDep_7 (p := p) (K := K) (dep := dep) ω _ a
  · simp

private theorem depGtAevalIdentity_3 [Nontrivial K] (N m : ℕ) (i : κ) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_128 p K (fun _ : κ => N) ((p : ℝ) / (p : ℝ) ^ N)) 1 m
      (aevalIdentity p (fun _ : κ => N) K i) := by
  intro k _
  rw [depIffSubmoduleDep_4]
  simp only [aevalIdentity, WittVector.coeff_mk]
  split_ifs with h
  · have e : natDegreeBound (dep := fun _ : κ => N) p ⟨(i, k), h⟩ =
        (p : ℝ) / (p : ℝ) ^ N * (((1 : ℤ) * (p : ℤ) ^ k : ℤ) : ℝ) := by
      simp only [natDegreeBound]
      push_cast
      ring
    rw [← e]
    exact depMemSubmoduleDep_27 _
  · exact zero_mem _

private theorem depWittVector_6 {R : Type} [CommRing R] (m : ℕ) (c : ℝ)
    (Z : WittVector p R) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_128 p R dep c) 0 m (WittVector.map (C : R →+* idealMvPowerSeries R dep) Z) := by
  intro k _
  rw [depIffSubmoduleDep_4, WittVector.map_coeff]
  simpa using depMembership_19 (p := p) (dep := dep) 1 (Z.coeff k)

end Universal

section Evaluation

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type}

private theorem wittVectorGt_11 (m : ℕ) (σ : Type) (ω : ι → ℝ) (γ : ℝ)
    (Z : WittVector p (SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1) ι))
    (hZImpl : ∀ k < m + 1, Z.coeff k ∈ submoduleDep p _ K ω (γ * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1)))) :
    WittVectorDegrees.AnalyticAtCondition
      (mvPolynomialDep_6 p K (fun _ : ι => m + 1) σ ω (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)))) 1 m
      (WittVector.map (C : SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1) ι →+* MvPolynomial σ
          (SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1) ι)) Z) := by
  classical
  intro k hk
  refine depIffCoeff_2.2 fun a => ?_
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs
  · convert hZImpl k (by omega) using 2
    push_cast
    ring
  · exact zero_mem _

private theorem mvPolynomialMemSubmodule_9 {n : ℕ} (r : Pt p κ (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι))
    (ω : ι → ℝ) (w γ : ℝ) (P : idealMvPowerSeries (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι) fun _ : κ => n)
    (h1 : ∀ a, P.coeff a ∈ submoduleDep p (fun _ : ι => n) K ω γ)
    (h2 : P ∈ submoduleDep_2 p (fun _ : κ => n) (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι) 1 w) :
    MvPolynomial.eval (fun v : elimInr (fun _ : κ => n) => (r v.1.1).coeff v.1.2) P ∈
      submoduleInProof_200 p K n w r * submoduleDep p _ K ω γ := by
  classical
  rw [MvPolynomial.eval_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [mul_comm (P.coeff a)]
  refine Submodule.mul_mem_mul ⟨monomial a 1, depIffSupport_2.2 fun b hb => ?_, ?_⟩ (h1 a)
  · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)]
    exact depIffSupport_2.1 h2 a ha
  · change MvPolynomial.aeval (fun v : elimInr (fun _ : κ => n) => (r v.1.1).coeff v.1.2)
      (monomial a (1 : K)) = _
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    rfl

private theorem coeffEqMvPolynomial_4 {m : ℕ} (r : Pt p κ (SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1) ι)) (i : κ)
    (Z : WittVector p (SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1) ι)) {j : ℕ} (hj : j ≤ m) :
    (r i * Z).coeff j =
      MvPolynomial.eval (fun v : elimInr (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
        ((aevalIdentity p (fun _ : κ => m + 1) (SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1) ι) i *
          WittVector.map (C : SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1) ι →+*
            idealMvPowerSeries (SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1) ι) fun _ : κ => m + 1) Z).coeff
            j) := by
  set e := MvPolynomial.eval fun v : elimInr (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2
  rw [← WittVector.map_coeff, map_mul]
  have hZImpl : WittVector.map e (WittVector.map C Z) = Z := by
    ext k
    simp [e, WittVector.map_coeff]
  have hY : ∀ k ≤ m, (r i).coeff k =
      (WittVector.map e
        (aevalIdentity p (fun _ : κ => m + 1) (SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1) ι) i)).coeff k := by
    intro k hk
    have hk' : k < m + 1 := by omega
    rw [WittVector.map_coeff]
    change (r i).coeff k = e (if h : k < m + 1 then
      (X (⟨(i, k), h⟩ : elimInr fun _ : κ => m + 1) :
        idealMvPowerSeries (SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1) ι) fun _ : κ => m + 1) else 0)
    simp only [hk', ↓reduceDIte]
    exact (MvPolynomial.eval_X (f := fun v : elimInr (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (⟨(i, k), hk'⟩ : elimInr fun _ : κ => m + 1)).symm
  rw [hZImpl]
  refine WittVectorDegrees.wittVectorIffCoeff.1 ?_ j hj
  rw [map_mul, map_mul, WittVectorDegrees.wittVectorIffCoeff.2 hY]

end Evaluation

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}

omit [CharP K p] in
theorem coeffMemSubmodule_6 {ι κ : Type}
    (r : Pt p κ (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι)) (i : κ)
    {Z : WittVector p (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι)} {ω : ι → ℝ} {γ : ℝ}
    (hZImpl : ∀ j < n, Z.coeff j ∈ submoduleDep p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)))
    {j : ℕ} (hj : j < n) :
    (r i * Z).coeff j ∈ submoduleInProof_200 p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) r *
      submoduleDep p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hj' : j ≤ m := by omega
  have h1 := (depGtAevalIdentity_4 (p := p) (K := K) (dep := fun _ : ι => m + 1) (m + 1)
    m ω (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1))) i).mul
    (wittVectorGt_11 m (elimInr fun _ : κ => m + 1) ω γ Z hZImpl) j hj'
  have h2 := (depGtAevalIdentity_3 (p := p) (K := SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1) ι)
      (m + 1) m i).mul
    (depWittVector_6 (dep := fun _ : κ => m + 1) m ((p : ℝ) / (p : ℝ) ^ (m + 1)) Z)
    j hj'
  rw [coeffEqMvPolynomial_4 r i Z hj']
  refine mvPolynomialMemSubmodule_9 r ω _ _ _ (fun a => ?_) ?_
  · convert depIffCoeff_2.1 h1 a using 2
    push_cast
    ring
  · convert depIffSubmoduleDep_4.1 h2 using 2
    push_cast
    ring

theorem mvPolynomialMemSubmodule_5 {α β : Type}
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) {c : ℕ}
    (hden : den.totalDegree ≤ c) (hnum : ∀ l, (num l).totalDegree ≤ c) (l : β) {j : ℕ}
    (hj : j < n) :
    (mvPolynomialInProof_89 p K n den num (.inr l)).coeff j ∈
      submoduleInProof_200 p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) (SharpInequalityReduction.aevalIdentityInl_5 p K n den num)
          *
        submoduleDep p _ K 1 (((n : ℝ) - 1) * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
  have hD : ∀ j < n, (wittVector_43 p K n (β := β) den).coeff j ∈
      submoduleDep p _ K (1 : α ⊕ β → ℝ) ((c : ℝ) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := fun j hj => by
    simpa using denCoeff (n := n) (β := β) den (τ := 1) hden zero_le_one
      (fun _ => ⟨zero_le_one, le_rfl⟩) hj
  exact coeffMemSubmodule_6 _ _
    (fun j hj => coeffMemSubmoduleDep_10 hD hj) hj

end ExplicitBounds.WittVectorCharPTheory

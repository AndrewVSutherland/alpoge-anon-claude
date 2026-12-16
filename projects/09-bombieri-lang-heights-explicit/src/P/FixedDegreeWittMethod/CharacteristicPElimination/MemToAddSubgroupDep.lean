module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.ArithmeticSubmoduleMatrixCondition

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.CharPElimination
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof

section zifyInProof
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

theorem depMembership_8 (ω : ι → ℝ) : (1 : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω 0 :=
  depIffSupport.2 fun a ha => by
    rw [← MvPolynomial.C_1] at ha
    rw [WittVectorDegrees.WeightedHomogeneousComponentEqZeroTheory.aEqZero_4 ha]
    simp [asIdealEqP]

theorem depMembership_19 (ω : ι → ℝ) (x : K) : (C x : idealMvPowerSeries K dep) ∈ submoduleDep_2 p dep K ω 0 :=
  depIffSupport_2.2 fun a ha => by
    rw [WittVectorDegrees.WeightedHomogeneousComponentEqZeroTheory.aEqZero_4 ha]
    simp [asIdealEqP]

theorem depMembership_12 [Nontrivial K] (v : elimInr dep) : (X v : idealMvPowerSeries K dep) ∈ submoduleDep_2 p dep K 1 (natDegreeBound p v) :=
  depIffSupport_2.2 fun a ha => by
    classical
    rw [MvPolynomial.support_X, Finset.mem_singleton] at ha
    subst ha
    simp [asIdealEqP, Finsupp.weight_single]

theorem mvPolynomialMemDep {σ : Type} (ω : ι → ℝ) (v : σ) (a : σ →₀ ℕ) :
    (X v : MvPolynomial σ (idealMvPowerSeries K dep)).coeff a ∈ submoduleDep p dep K ω 0 := by
  classical
  rw [MvPolynomial.coeff_X]
  split_ifs
  · exact depMembership_8 ω
  · exact zero_mem _

variable (p K dep) in
def addSubgroupMvPolynomial_5 (σ : Type) (ω : ι → ℝ) (t : ℝ) : AddSubgroup (MvPolynomial σ (idealMvPowerSeries K dep)) where
  carrier := {P | ∀ a, P.coeff a ∈ submoduleDep p dep K ω t}
  add_mem' {P Q} hP hQ a := by
    have h : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
    rw [h]; exact add_mem (hP a) (hQ a)
  zero_mem' a := by
    have h : (0 : MvPolynomial σ (idealMvPowerSeries K dep)).coeff a = 0 := by simp
    rw [h]; exact zero_mem _
  neg_mem' {P} hP a := by
    have h : (-P).coeff a = -P.coeff a := by simp
    rw [h]; exact neg_mem (hP a)

omit [Fact p.Prime] in
theorem depIffCoeff {σ : Type} {ω : ι → ℝ} {t : ℝ} {P : MvPolynomial σ (idealMvPowerSeries K dep)} :
    P ∈ addSubgroupMvPolynomial_5 p K dep σ ω t ↔ ∀ a, P.coeff a ∈ submoduleDep p dep K ω t := Iff.rfl

variable (p K dep) in
def mvPolynomialDep (σ : Type) (ω : ι → ℝ) (c : ℝ) : WittVectorDegrees.MulCompatibleAddSubgroups (MvPolynomial σ (idealMvPowerSeries K dep)) where
  F k := addSubgroupMvPolynomial_5 p K dep σ ω (c * k)
  one := depIffCoeff.2 fun a => by
    classical
    rw [← MvPolynomial.C_1, MvPolynomial.coeff_C]
    split_ifs
    · simpa using depMembership_8 (p := p) (K := K) (dep := dep) ω
    · exact zero_mem _
  mul := by
    classical
    intro x y P Q hP hQ
    refine depIffCoeff.2 fun a => ?_
    rw [MvPolynomial.coeff_mul]
    refine sum_mem fun b _ => ?_
    have h := mulMemDep (depIffCoeff.1 hP b.1) (depIffCoeff.1 hQ b.2)
    rwa [← mul_add, ← Int.cast_add] at h

variable (p) in
def depInProof_82 (R : Type) [CommRing R] (dep : ι → ℕ) (c : ℝ) : WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries R dep) where
  F k := (submoduleDep_2 p dep R 1 (c * k)).toAddSubgroup
  one := by
    rw [Submodule.mem_toAddSubgroup, Int.cast_zero, mul_zero, ← MvPolynomial.C_1]
    exact depMembership_19 1 1
  mul := by
    intro x y P Q hP hQ
    have h := mulMemDep_3 ((Submodule.mem_toAddSubgroup _).1 hP) ((Submodule.mem_toAddSubgroup _).1 hQ)
    rw [Submodule.mem_toAddSubgroup, Int.cast_add, mul_add]
    exact h

theorem depIff_3 {R : Type} [CommRing R] {c : ℝ} {k : ℤ} {P : idealMvPowerSeries R dep} :
    P ∈ (depInProof_82 p R dep c).F k ↔ P ∈ submoduleDep_2 p dep R 1 (c * k) := Submodule.mem_toAddSubgroup _

end zifyInProof

section Universal
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι κ : Type} {dep : ι → ℕ}

theorem depGtAevalIdentity (N m : ℕ) (ω : ι → ℝ) (c : ℝ) (i : κ) :
    WittVectorDegrees.AnalyticAtCondition (mvPolynomialDep p K dep (elimInr fun _ : κ => N) ω c) 0 m (aevalIdentity p (fun _ : κ => N) (idealMvPowerSeries K dep) i) := by
  intro k _
  refine depIffCoeff.2 fun a => ?_
  simp only [aevalIdentity, WittVector.coeff_mk]
  split_ifs
  · simpa using mvPolynomialMemDep (p := p) (K := K) (dep := dep) ω _ a
  · have h : (0 : MvPolynomial (elimInr fun _ : κ => N) (idealMvPowerSeries K dep)).coeff a = 0 := by simp
    rw [h]; exact zero_mem _

theorem depGtAevalIdentity_2 [Nontrivial K] (N m : ℕ) (i : κ) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_82 p K (fun _ : κ => N) ((p : ℝ) / (p : ℝ) ^ N)) 1 m (aevalIdentity p (fun _ : κ => N) K i) := by
  intro k _
  rw [depIff_3]
  simp only [aevalIdentity, WittVector.coeff_mk]
  split_ifs with h
  · have e : natDegreeBound (dep := fun _ : κ => N) p ⟨(i, k), h⟩ =
        (p : ℝ) / (p : ℝ) ^ N * (((1 : ℤ) * (p : ℤ) ^ k : ℤ) : ℝ) := by
      simp only [natDegreeBound]; push_cast; ring
    rw [← e]
    exact depMembership_12 _
  · exact zero_mem _

theorem depWittVector {R : Type} [CommRing R] (m : ℕ) (c : ℝ) (Z : WittVector p R) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_82 p R dep c) 0 m (WittVector.map (C : R →+* idealMvPowerSeries R dep) Z) := by
  intro k _
  rw [depIff_3, WittVector.map_coeff]
  simpa using depMembership_19 (p := p) (dep := dep) 1 (Z.coeff k)

end Universal

section Evaluation
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type}

theorem wittVectorGt_5 (m : ℕ) (σ : Type) (ω : ι → ℝ) (γ : ℝ) (Z : WittVector p (MatrixCoeffCarrier K (m + 1) ι))
    (hZImpl : ∀ k < m + 1, Z.coeff k ∈ submoduleDep p _ K ω (γ * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1)))) :
    WittVectorDegrees.AnalyticAtCondition (mvPolynomialDep p K (fun _ : ι => m + 1) σ ω (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)))) 1 m
      (WittVector.map (C : MatrixCoeffCarrier K (m + 1) ι →+* MvPolynomial σ (MatrixCoeffCarrier K (m + 1) ι)) Z) := by
  intro k hk
  refine depIffCoeff.2 fun a => ?_
  classical
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs
  · have e : γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)) * (((1 : ℤ) * (p : ℤ) ^ k : ℤ) : ℝ) =
        γ * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1)) := by
      push_cast; ring
    rw [e]
    exact hZImpl k (by omega)
  · exact zero_mem _

theorem mvPolynomialMemSubmodule_3 {n : ℕ} (r : Pt p κ (MatrixCoeffCarrier K n ι)) (ω : ι → ℝ) (w γ' : ℝ)
    (P : idealMvPowerSeries (MatrixCoeffCarrier K n ι) fun _ : κ => n) (h1 : ∀ a, P.coeff a ∈ submoduleDep p (fun _ : ι => n) K ω γ')
    (h2 : P ∈ submoduleDep_2 p (fun _ : κ => n) (MatrixCoeffCarrier K n ι) 1 w) :
    MvPolynomial.eval (fun v : elimInr (fun _ : κ => n) => (r v.1.1).coeff v.1.2) P ∈
      submoduleInProof_57 p K n w r * submoduleDep p _ K ω γ' := by
  classical
  rw [MvPolynomial.eval_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [mul_comm (P.coeff a)]
  refine Submodule.mul_mem_mul ⟨monomial a 1, depIffSupport_2.2 fun b hb => ?_, ?_⟩ (h1 a)
  · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)]
    exact depIffSupport_2.1 h2 a ha
  · show MvPolynomial.aeval (fun v : elimInr (fun _ : κ => n) => (r v.1.1).coeff v.1.2) (monomial a (1 : K)) = _
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    rfl

theorem coeffEqMvPolynomial_4 {m : ℕ} (r : Pt p κ (MatrixCoeffCarrier K (m + 1) ι)) (i : κ) (Z : WittVector p (MatrixCoeffCarrier K (m + 1) ι))
    {j : ℕ} (hj : j ≤ m) :
    (r i * Z).coeff j = MvPolynomial.eval (fun v : elimInr (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      ((aevalIdentity p (fun _ : κ => m + 1) (MatrixCoeffCarrier K (m + 1) ι) i *
        WittVector.map (C : MatrixCoeffCarrier K (m + 1) ι →+* idealMvPowerSeries (MatrixCoeffCarrier K (m + 1) ι) fun _ : κ => m + 1) Z).coeff j) := by
  rw [← WittVector.map_coeff, map_mul]
  have hZImpl : WittVector.map (MvPolynomial.eval fun v : elimInr (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (WittVector.map (C : MatrixCoeffCarrier K (m + 1) ι →+* idealMvPowerSeries (MatrixCoeffCarrier K (m + 1) ι) fun _ : κ => m + 1) Z) = Z := by
    ext k
    simp [WittVector.map_coeff]
  have hY : ∀ k ≤ m, (r i).coeff k = (WittVector.map
      (MvPolynomial.eval fun v : elimInr (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (aevalIdentity p (fun _ : κ => m + 1) (MatrixCoeffCarrier K (m + 1) ι) i)).coeff k := by
    intro k hk
    rw [WittVector.map_coeff]
    have hk' : k < m + 1 := by omega
    show (r i).coeff k = MvPolynomial.eval (fun v : elimInr (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (if h : k < m + 1 then
        (X (⟨(i, k), h⟩ : elimInr fun _ : κ => m + 1) : idealMvPowerSeries (MatrixCoeffCarrier K (m + 1) ι) fun _ : κ => m + 1) else 0)
    simp only [hk', ↓reduceDIte]
    exact (MvPolynomial.eval_X (f := fun v : elimInr (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (⟨(i, k), hk'⟩ : elimInr fun _ : κ => m + 1)).symm
  rw [hZImpl]
  refine WittVectorDegrees.wittVectorIffCoeff.1 ?_ j hj
  rw [map_mul, map_mul, WittVectorDegrees.wittVectorIffCoeff.2 hY]

end Evaluation

theorem hjDep : PrimeCharPCondition_77 := by
  intro p _ K _ _ n ι κ r i Z ω γ hZImpl j hj
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hj' : j ≤ m := by omega
  have h1 := (depGtAevalIdentity (p := p) (K := K) (dep := fun _ : ι => m + 1) (m + 1) m ω
    (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1))) i).mul
    (wittVectorGt_5 m (elimInr fun _ : κ => m + 1) ω γ Z hZImpl) j hj'
  have h2 := (depGtAevalIdentity_2 (p := p) (K := MatrixCoeffCarrier K (m + 1) ι) (m + 1) m i).mul
    (depWittVector (dep := fun _ : κ => m + 1) m ((p : ℝ) / (p : ℝ) ^ (m + 1)) Z) j hj'
  rw [coeffEqMvPolynomial_4 r i Z hj']
  have e1 : γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)) * ((((0 : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) =
      γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1)) := by
    push_cast; ring
  have e2 : (p : ℝ) / (p : ℝ) ^ (m + 1) * ((((1 : ℤ) + 0) * (p : ℤ) ^ j : ℤ) : ℝ) =
      (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1) := by
    push_cast; ring
  rw [depIff_3, e2] at h2
  have h1Impl := depIffCoeff.1 h1
  rw [e1] at h1Impl
  exact mvPolynomialMemSubmodule_3 r ω _ _ _ h1Impl h2

end Arithmetic.WittVectorMethod.CharPElimination

import P.NumberFieldAbc.CharPElimination.ArithmeticSubmoduleMatrixCondition
import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction

section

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
    WittVectorDegrees.AnalyticAtCondition (mvPolynomialDep p K dep (elimInr fun _ : κ => N) ω c) 0 m
        (aevalIdentity p (fun _ : κ => N) (idealMvPowerSeries K dep) i) := by
  intro k _
  refine depIffCoeff.2 fun a => ?_
  simp only [aevalIdentity, WittVector.coeff_mk]
  split_ifs
  · simpa using mvPolynomialMemDep (p := p) (K := K) (dep := dep) ω _ a
  · have h : (0 : MvPolynomial (elimInr fun _ : κ => N) (idealMvPowerSeries K dep)).coeff a = 0 := by simp
    rw [h]; exact zero_mem _

theorem depGtAevalIdentity_2 [Nontrivial K] (N m : ℕ) (i : κ) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_82 p K (fun _ : κ => N) ((p : ℝ) / (p : ℝ) ^ N)) 1 m
        (aevalIdentity p (fun _ : κ => N) K i) := by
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

theorem wittVectorGt_5 (m : ℕ) (σ : Type) (ω : ι → ℝ) (γ : ℝ)
    (Z : WittVector p (MatrixCoeffCarrier K (m + 1) ι))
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
  · show MvPolynomial.aeval (fun v : elimInr (fun _ : κ => n) => (r v.1.1).coeff v.1.2)
        (monomial a (1 : K)) = _
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    rfl

theorem coeffEqMvPolynomial_4 {m : ℕ} (r : Pt p κ (MatrixCoeffCarrier K (m + 1) ι)) (i : κ)
    (Z : WittVector p (MatrixCoeffCarrier K (m + 1) ι))
    {j : ℕ} (hj : j ≤ m) :
    (r i * Z).coeff j = MvPolynomial.eval
        (fun v : elimInr (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      ((aevalIdentity p (fun _ : κ => m + 1) (MatrixCoeffCarrier K (m + 1) ι) i *
        WittVector.map (C : MatrixCoeffCarrier K (m + 1) ι →+* idealMvPowerSeries (MatrixCoeffCarrier K (m + 1) ι) fun _ : κ => m + 1) Z).coeff
            j) := by
  rw [← WittVector.map_coeff, map_mul]
  have hZImpl : WittVector.map (MvPolynomial.eval fun v : elimInr (fun _ : κ => m + 1) =>
      (r v.1.1).coeff v.1.2)
      (WittVector.map (C : MatrixCoeffCarrier K (m + 1) ι →+* idealMvPowerSeries (MatrixCoeffCarrier K (m + 1) ι) fun _ : κ => m + 1) Z) = Z := by
    ext k
    simp [WittVector.map_coeff]
  have hY : ∀ k ≤ m, (r i).coeff k = (WittVector.map
      (MvPolynomial.eval fun v : elimInr (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (aevalIdentity p (fun _ : κ => m + 1) (MatrixCoeffCarrier K (m + 1) ι) i)).coeff k := by
    intro k hk
    rw [WittVector.map_coeff]
    have hk' : k < m + 1 := by omega
    show (r i).coeff k = MvPolynomial.eval
        (fun v : elimInr (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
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

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.CharPElimination
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.WittVectorMethod.Core

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem depIdentity_67 {n : ℕ} {ι : Type} (a : ProjectiveVarietiesCondition fun _ : ι => n) :
    asIdealEqP p 1 a = (depInProof_2 p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  rw [asIdealEqP, depInProof_2, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
      Nat.cast_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [natDegreeBound, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring

private theorem depLePow_2 {n : ℕ} {ι : Type} (hn : 0 < n)
    {a : ProjectiveVarietiesCondition fun _ : ι => n} {b : ℕ}
    (h : asIdealEqP p 1 a ≤ b) : depInProof_2 p a ≤ p ^ (n - 1) * b := by
  rw [depIdentity_67] at h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [Nat.add_sub_cancel]
  have e : (depInProof_2 p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) =
      (depInProof_2 p a : ℝ) / (p : ℝ) ^ m := by
    rw [pow_succ]
    field_simp
  rw [e, div_le_iff₀ (by positivity)] at h
  exact_mod_cast (by linarith : (depInProof_2 p a : ℝ) ≤ (p : ℝ) ^ m * b)

private theorem depIdentity_60 {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S]
    [Algebra K S] (c : S)
    (y : Pt p ι S) (a : ProjectiveVarietiesCondition dep) :
    ev K dep (fun l => WittVector.teichmuller p c * y l) (monomial a 1) =
      c ^ depInProof_2 p a * ev K dep y (monomial a 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, WittVectorDegrees.wittVectorEqCoeff, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [depInProof_2, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← pow_mul, smul_eq_mul, mul_comm]

private theorem wittVectorIdentity_76 {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
    (φ : S →ₐ[K] S') {γ : Type} (z : γ → WittVector p S) (P : MvPolynomial γ (WittVector p K)) :
    mvPolynomialWittVector p K (fun a => WittVector.map (φ : S →+* S') (z a)) P =
      WittVector.map (φ : S →+* S') (mvPolynomialWittVector p K z P) := by
  have h : mvPolynomialWittVector p K (fun a => WittVector.map (φ : S →+* S') (z a)) =
      (WittVector.map (φ : S →+* S')).comp (mvPolynomialWittVector p K z) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp only [RingHom.comp_apply, mvPolynomialWittVector, coe_eval₂Hom, eval₂_C]
      ext j
      simp [WittVector.map_coeff]
    · simp [mvPolynomialWittVector]
  exact RingHom.congr_fun h P

private theorem wittVectorIdentity_43 {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (m : ℕ)
    (D : WittVector p S) : WittVector.map f (wittVector_15 m D) = wittVector_15 m (WittVector.map f D) := by
  simp [wittVector_15, map_sum, map_mul, map_pow, map_sub, map_neg, map_one, WittVector.map_teichmuller,
    WittVector.map_coeff]

private theorem coeffIdentity_212 {S : Type} [CommRing S] {m : ℕ} {Y T : WittVector p S}
    (h : rowInProof m Y T)
    (η : WittVector p S) {j : ℕ} (hj : j < m) : (η * Y).coeff j = (η * T).coeff j := by
  have ht : WittVector.truncate m Y = WittVector.truncate m T :=
    TruncatedWittVector.ext fun i => by rw [WittVector.coeff_truncate, WittVector.coeff_truncate];
                                          exact h i i.2
  have h2 : WittVector.truncate m (η * Y) = WittVector.truncate m (η * T) := by
    rw [map_mul, map_mul, ht]
  have h3 := congrArg (fun Z : TruncatedWittVector p m S => Z.coeff ⟨j, hj⟩) h2
  simpa only [WittVector.coeff_truncate] using h3

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type}
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

private theorem denWittVector (hE : PrimeCharPCondition_48) {S : Type} [CommRing S] [Algebra K S]
    [CharP S p]
    (φ : MatrixCoeffCarrier K n (α ⊕ β) →ₐ[K] S) (l : β) (y : WittVector p S)
    (hy : WittVector.map (φ : MatrixCoeffCarrier K n (α ⊕ β) →+* S) (wittVector_30 p K n (β := β) den) * y =
      WittVector.map (φ : MatrixCoeffCarrier K n (α ⊕ β) →+* S)
          (mvPolynomialWittVector p K (fun a => aevalIdentity p _ K (.inl a)) (num l)))
    {j : ℕ} (hj : j < n) :
    φ ((mvPolynomialInProof_89 p K n den num (.inr l)).coeff j) =
      (φ ((wittVector_30 p K n (β := β) den).coeff 0) ^ n) ^ p ^ j *
        (y - WittVector.map (φ : MatrixCoeffCarrier K n (α ⊕ β) →+* S) (aevalIdentity p _ K (.inr l))).coeff j := by
  have key : WittVector.map (φ : MatrixCoeffCarrier K n (α ⊕ β) →+* S) (mvPolynomialInProof_89 p K n den num (.inr l)) =
      (y - WittVector.map (φ : MatrixCoeffCarrier K n (α ⊕ β) →+* S) (aevalIdentity p _ K (.inr l))) *
        (WittVector.map (φ : MatrixCoeffCarrier K n (α ⊕ β) →+* S) (wittVector_30 p K n (β := β) den) *
          wittVector_15 n (WittVector.map (φ : MatrixCoeffCarrier K n (α ⊕ β) →+* S)
              (wittVector_30 p K n (β := β) den))) := by
    simp only [mvPolynomialInProof_89, Sum.elim_inr, rel, map_mul, map_neg, map_sub, wittVectorIdentity_43]
    rw [← hy]
    simp only [wittVector_30]
    ring
  have hEImpl := hE p S n (WittVector.map (φ : MatrixCoeffCarrier K n (α ⊕ β) →+* S) (wittVector_30 p K n (β := β) den))
  have hc : φ ((mvPolynomialInProof_89 p K n den num (.inr l)).coeff j) =
      (WittVector.map (φ : MatrixCoeffCarrier K n (α ⊕ β) →+* S) (mvPolynomialInProof_89 p K n den num (.inr l))).coeff j :=
    (WittVector.map_coeff _ _ _).symm
  rw [hc, key, coeffIdentity_212 hEImpl _ hj, ← map_pow, mul_comm, WittVectorDegrees.wittVectorEqCoeff,
      WittVector.map_coeff]
  all_goals rfl

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type} [Fintype α]
  [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

private theorem supportSubsetDep {b : ℕ} {A : MatrixCoeffCarrier K n (α ⊕ β)} (hA : A ∈ submoduleDep p _ K 1 b) :
    (isRelPrimeBind p _ K A).support ⊆ depInProof_30 p (fun _ : α ⊕ β => n) b := by
  classical
  intro I hI
  unfold depInProof_30
  rw [Set.Finite.mem_toFinset]
  show asIdealEqP p 1 I ≤ b
  by_contra hlt
  push_neg at hlt
  apply MvPolynomial.mem_support_iff.mp hI
  show D p K I A = 0
  by_contra hNeInProof
  obtain ⟨a, ha⟩ := MvPolynomial.ne_zero_iff.mp hNeInProof
  have h1 := (depIffSupport.1 (depMembership I hA)) a (MvPolynomial.mem_support_iff.mpr ha)
  have h2 : 0 ≤ asIdealEqP p (1 : α ⊕ β → ℝ) a := degreeNonneg (fun _ => by simp) a
  linarith

private theorem denSubmoduleDep_3 (hE : PrimeCharPCondition_48) {S : Type} [Field S] [Algebra K S]
    [CharP S p]
    (φ : MatrixCoeffCarrier K n (α ⊕ β) →ₐ[K] S) (hφ : Function.Injective φ) {b : ℕ} {A : MatrixCoeffCarrier K n (α ⊕ β)}
    (hn : 0 < n)
    (hden : aevalIdentityInl p K n (β := β) den ≠ 0) (hA : A ∈ submoduleDep p _ K 1 b)
    (hV : EvalCondition p K n den num A) :
    ∑ I ∈ depInProof_30 p (fun _ : α ⊕ β => n) b, D p K I A * ((wittVector_30 p K n (β := β) den).coeff 0 ^
      (n * (p ^ (n - 1) * b - depInProof_2 p I)) * ev K _ (mvPolynomialInProof_89 p K n den num)
          (monomial I 1)) = 0 := by
  have hc0 : (wittVector_30 p K n (β := β) den).coeff 0 ≠ 0 := by
    intro h
    apply hden
    show (wittVector_30 p K n (β := β) den).coeff 0 ^ p ^ (n - 1) = 0
    rw [h, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  obtain ⟨d0, hd0Impl⟩ : ∃ d0, φ ((wittVector_30 p K n (β := β) den).coeff 0) = d0 := ⟨_, rfl⟩
  have hD0NeMapZero : d0 ≠ 0 := fun h => hc0 (hφ (by rw [hd0Impl, h, map_zero]))
  let X : Pt p (α ⊕ β) S := Pt.map (φ : MatrixCoeffCarrier K n (α ⊕ β) →+* S) (aevalIdentity p _ K)
  let TrdegOverCondition : WittVector p S := WittVector.map (φ : MatrixCoeffCarrier K n (α ⊕ β) →+* S) (wittVector_30 p K n (β := β) den)
  have hCoeffIdentity_19 : TrdegOverCondition.coeff 0 = d0 := by
    rw [WittVector.map_coeff]
    exact hd0Impl
  have hU : IsUnit TrdegOverCondition := WittVector.isUnit_of_coeff_zero_ne_zero TrdegOverCondition (by rw [hCoeffIdentity_19]; exact hD0NeMapZero)
  let y : β → WittVector p S := fun l =>
    WittVector.map (φ : MatrixCoeffCarrier K n (α ⊕ β) →+* S)
        (mvPolynomialWittVector p K (fun a => aevalIdentity p _ K (.inl a)) (num l)) * ↑hU.unit⁻¹
  have hy : ∀ l, TrdegOverCondition * y l =
      WittVector.map (φ : MatrixCoeffCarrier K n (α ⊕ β) →+* S)
          (mvPolynomialWittVector p K (fun a => aevalIdentity p _ K (.inl a)) (num l)) := fun l => by
    show TrdegOverCondition * (_ * ↑hU.unit⁻¹) = _
    rw [mul_left_comm, hU.mul_val_inv, mul_one]
  let η : Pt p (α ⊕ β) S := Sum.elim 0 fun l => y l - X (.inr l)
  have hxl : (X + η) ∘ Sum.inl = fun a =>
      WittVector.map (φ : MatrixCoeffCarrier K n (α ⊕ β) →+* S) (aevalIdentity p _ K (.inl a)) := by
    funext a
    simp [η, X, Pt.map]
  have hProdEqDerivation : mvPolynomialWittVector p K ((X + η) ∘ Sum.inl) den = TrdegOverCondition := by
    rw [hxl, wittVectorIdentity_76]
    all_goals rfl
  have hDerivationEqAeval : ∀ l, mvPolynomialWittVector p K ((X + η) ∘ Sum.inl) (num l) =
      WittVector.map (φ : MatrixCoeffCarrier K n (α ⊕ β) →+* S)
          (mvPolynomialWittVector p K (fun a => aevalIdentity p _ K (.inl a)) (num l)) := fun l => by
    rw [hxl, wittVectorIdentity_76]
  have hvan : ev K _ (X + η) A = 0 := hV S (X + η) (by rw [hProdEqDerivation, hCoeffIdentity_19]; exact hD0NeMapZero) fun l => by
    rw [hProdEqDerivation, hDerivationEqAeval, ← hy l]
    simp [η]
  have hWittVector_11 : ∀ Q, φ Q = ev K _ X Q := fun Q => by
    have h := subfieldIdentity (p := p) φ (aevalIdentity p (fun _ : α ⊕ β => n) K) Q
    rwa [depEqQ] at h
  have hDenIdentity_5 : ∀ I : ProjectiveVarietiesCondition fun _ : α ⊕ β => n, φ (ev K _ (mvPolynomialInProof_89 p K n den num) (monomial I 1)) =
      (d0 ^ n) ^ depInProof_2 p I * ev K _ η (monomial I 1) := by
    intro I
    rw [subfieldIdentity, ← depIdentity_60 (d0 ^ n) η I]
    congr 1
    refine evalIdentity_5 fun l => TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    rcases l with a | l
    · simp [mvPolynomialInProof_89, Pt.map, η]
    · rw [show (Pt.map (φ : MatrixCoeffCarrier K n (α ⊕ β) →+* S) (mvPolynomialInProof_89 p K n den num) (.inr l)).coeff
          (i : ℕ) =
          φ ((mvPolynomialInProof_89 p K n den num (.inr l)).coeff (i : ℕ)) from WittVector.map_coeff _ _ _,
        denWittVector den num hE φ l (y l) (hy l) i.2, WittVectorDegrees.wittVectorEqCoeff, hd0Impl]
      all_goals rfl
  have hP : ∀ I ∈ depInProof_30 p (fun _ : α ⊕ β => n) b, depInProof_2 p I ≤ p ^ (n - 1) * b :=
      fun I hI => by
    unfold depInProof_30 at hI
    rw [Set.Finite.mem_toFinset] at hI
    exact depLePow_2 hn hI
  apply hφ
  rw [map_zero, map_sum]
  calc ∑ I ∈ depInProof_30 p (fun _ : α ⊕ β => n) b, φ (D p K I A * ((wittVector_30 p K n (β := β) den).coeff 0 ^
        (n * (p ^ (n - 1) * b - depInProof_2 p I)) * ev K _ (mvPolynomialInProof_89 p K n den num)
            (monomial I 1)))
      = ∑ I ∈ depInProof_30 p (fun _ : α ⊕ β => n) b,
          d0 ^ (n * (p ^ (n - 1) * b)) * (ev K _ X (D p K I A) * ev K _ η (monomial I 1)) := by
        refine Finset.sum_congr rfl fun I hI => ?_
        rw [map_mul, map_mul, map_pow, hDenIdentity_5 I, hWittVector_11 (D p K I A), hd0Impl]
        have e : n * (p ^ (n - 1) * b - depInProof_2 p I) + n * depInProof_2 p I =
            n * (p ^ (n - 1) * b) := by
          rw [← mul_add, Nat.sub_add_cancel (hP I hI)]
        rw [← e, pow_add, ← pow_mul d0 n (depInProof_2 p I)]
        ring
    _ = d0 ^ (n * (p ^ (n - 1) * b)) * ev K _ (X + η) A := by
        rw [← Finset.mul_sum, aevalIdentity_10 X η A (supportSubsetDep hA)]
    _ = 0 := by rw [hvan, mul_zero]

end

end Arithmetic.WittVectorMethod.CharPElimination

theorem Arithmetic.WittVectorMethod.CharPElimination.arithmeticSubmoduleMatrix_12 : Arithmetic.WittVectorMethod.CharPElimination.ArithmeticSubmoduleMatrixCondition_10 := by
  intro hE p _ K _ _ n α β _ _ den num b A hn hden hA hV
  haveI : CharP (FractionRing (Arithmetic.WittVectorMethod.RationalPointInProof.MatrixCoeffCarrier K n (α ⊕ β))) p :=
    charP_of_injective_algebraMap (algebraMap K
        (FractionRing (Arithmetic.WittVectorMethod.RationalPointInProof.MatrixCoeffCarrier K n (α ⊕ β)))).injective p
  exact Arithmetic.WittVectorMethod.CharPElimination.denSubmoduleDep_3 den num hE
    (IsScalarTower.toAlgHom K (Arithmetic.WittVectorMethod.RationalPointInProof.MatrixCoeffCarrier K n (α ⊕ β))
        (FractionRing (Arithmetic.WittVectorMethod.RationalPointInProof.MatrixCoeffCarrier K n (α ⊕ β))))
    (IsFractionRing.injective _ _) hn hden hA hV

end

end

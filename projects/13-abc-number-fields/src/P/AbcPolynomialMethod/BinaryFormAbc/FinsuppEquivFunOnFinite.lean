import P.AbcPolynomialMethod.BinaryFormAbc.ResidualByPow
import P.NumberFieldHouses.WeightedWittVectors.WittPolynomialVerschiebung

section

noncomputable section
namespace Arithmetic.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

namespace PrimeDepCondition

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem depBound {γ γ' : ℝ} (h : γ ≤ γ') {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep p dep K ω γ) :
    Q ∈ submoduleDep p dep K ω γ' :=
  depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h

theorem depMembership_5 (c : K) : (C c : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω 0 := by
  classical
  refine depIffSupport.2 fun a ha => ?_
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]
    exact (map_zero (Finsupp.weight fun v : elimInr dep => ω v.1.1 * natDegreeBound p v)).le
  · exact absurd rfl ha

theorem prodMemDep_3 {σ : Type} (s : Finset σ) (f : σ → idealMvPowerSeries K dep) (e : σ → ℕ) (c : σ → ℝ)
    (h : ∀ v ∈ s, f v ∈ submoduleDep p dep K ω (c v)) : ∏ v ∈ s,
        f v ^ e v ∈ submoduleDep p dep K ω (∑ v ∈ s, (e v : ℝ) * c v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using depMembership_5 (p := p) (dep := dep) (ω := ω) (1 : K)
  | insert v s hvImpl ih =>
    rw [Finset.prod_insert hvImpl, Finset.sum_insert hvImpl]
    exact mulMemDep (powMemDep (h v (Finset.mem_insert_self v s)) (e v))
      (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

theorem aevalMemDep {σ : Type} (P : MvPolynomial σ ℤ) (f : σ → idealMvPowerSeries K dep) (c : σ → ℝ) (γ : ℝ)
    (hf : ∀ v ∈ P.vars, f v ∈ submoduleDep p dep K ω (c v))
    (hP : ∀ a ∈ P.support, ∑ v ∈ a.support, (a v : ℝ) * c v ≤ γ) : aeval f P ∈ submoduleDep p dep K ω γ := by
  classical
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [eq_intCast, ← zsmul_eq_mul]
  refine zsmul_mem (depBound (hP a ha) (prodMemDep_3 _ _ _ _ fun v hvImpl => hf v ?_)) _
  exact (mem_vars_iff_mem_support v).2 ⟨a, ha, hvImpl⟩

theorem finsuppIdentity_2 {σ : Type} (w : σ → ℕ) (a : σ →₀ ℕ) :
    (Finsupp.weight w a : ℝ) = ∑ v ∈ a.support, (a v : ℝ) * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  push_cast
  simp [smul_eq_mul]

theorem wittVectorMemDep_3 (m j : ℕ) (hj : j ≤ m) (φ : MvPolynomial (Fin 2 × ℕ) ℤ)
    (hφ : φ.vars ⊆ Finset.univ ×ˢ Finset.range (j + 1)) (x y : WittVector p (idealMvPowerSeries K dep))
    (lam mu γ : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ submoduleDep p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ submoduleDep p dep K ω (mu * p ^ i / p ^ m))
    (hγ : ∀ a ∈ φ.support,
      ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) ≤ γ) :
    WittVector.peval φ ![x.coeff, y.coeff] ∈ submoduleDep p dep K ω γ := by
  refine aevalMemDep φ _ _ γ (fun v hvImpl => ?_) hγ
  obtain ⟨b, i⟩ := v
  have hi : i ≤ m := (Nat.lt_succ_iff.1 (Finset.mem_range.1
      (Finset.mem_product.1 (hφ hvImpl)).2)).trans hj
  fin_cases b
  · simpa using hx i hi
  · simpa using hy i hi

omit [Fact p.Prime] in
theorem supportEqFinsupp_5 (δ ε : ℕ) (a : Fin 2 × ℕ →₀ ℕ) :
    ∑ v ∈ a.support, (a v : ℝ) * (((if v.1 = 0 then δ else ε : ℕ) : ℝ) * (p : ℝ) ^ v.2) =
      (Finsupp.weight (Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl.Loc.arithmeticAllDegreesForm_10 p δ ε) a : ℝ) := by
  rw [finsuppIdentity_2]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl.Loc.arithmeticAllDegreesForm_10]
  push_cast
  ring

theorem isWeightedHomogeneousArithmetic_2 (n : ℕ) :
    IsWeightedHomogeneous (Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl.Loc.arithmeticAllDegreesForm_10 p 1 1) (WittVector.wittSub p n)
        (1 * p ^ n) := by
  refine Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl.Loc.isWeightedHomogeneous_4 p
      (Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl.Loc.arithmeticAllDegreesForm_10 p 1 1) 1
    (WittVector.wittSub p)
    (fun n => rename (Prod.mk 0) (wittPolynomial p ℤ n) - rename (Prod.mk 1) (wittPolynomial p ℤ n))
    (fun n => ?_) (fun n => ?_) n
  · change bind₁ (wittStructureInt p (X 0 - X 1)) (wittPolynomial p ℤ n) = _
    rw [wittStructureInt_prop, map_sub, bind₁_X_right, bind₁_X_right]
  · have h0 := Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl.Loc.isWeightedHomogeneousEqPow p 1 1 0 n
    have h1 := Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl.Loc.isWeightedHomogeneousEqPow p 1 1 1 n
    rw [ite_self] at h0 h1
    exact (mem_weightedHomogeneousSubmodule ℤ _ _ _).1 (Submodule.sub_mem _
      ((mem_weightedHomogeneousSubmodule ℤ _ _ _).2 h0)
          ((mem_weightedHomogeneousSubmodule ℤ _ _ _).2 h1))

omit [Fact p.Prime] in
theorem supportLeMax (m j : ℕ) (a : Fin 2 × ℕ →₀ ℕ)
    (h : Finsupp.weight (Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl.Loc.arithmeticAllDegreesForm_10 p 1 1) a = 1 * p ^ j) (lam mu : ℝ) :
    ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) ≤
      max lam mu * p ^ j / p ^ m := by
  have e := supportEqFinsupp_5 (p := p) 1 1 a
  rw [h] at e
  calc ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m)
      ≤ ∑ v ∈ a.support, (a v : ℝ) * (max lam mu / p ^ m *
          (((if v.1 = 0 then 1 else 1 : ℕ) : ℝ) * (p : ℝ) ^ v.2)) := by
        refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hq : (0 : ℝ) ≤ (p : ℝ) ^ v.2 / (p : ℝ) ^ m := by positivity
        rw [ite_self, Nat.cast_one, one_mul, div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc]
        split_ifs
        · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hq
        · exact mul_le_mul_of_nonneg_right (le_max_right _ _) hq
    _ = max lam mu / p ^ m * ∑ v ∈ a.support, (a v : ℝ) *
          (((if v.1 = 0 then 1 else 1 : ℕ) : ℝ) * (p : ℝ) ^ v.2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ = max lam mu * p ^ j / p ^ m := by
        rw [e]
        push_cast
        ring

theorem coeffMemDep_5 (m j : ℕ) (hj : j ≤ m) (x y : WittVector p (idealMvPowerSeries K dep)) (lam mu : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ submoduleDep p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ submoduleDep p dep K ω (mu * p ^ i / p ^ m)) :
    (x * y).coeff j ∈ submoduleDep p dep K ω ((lam + mu) * p ^ j / p ^ m) := by
  rw [WittVector.mul_coeff]
  refine wittVectorMemDep_3 m j hj _ (WittVector.wittMul_vars p j) x y lam mu _ hx hy fun a ha =>
      le_of_eq ?_
  have e0 := supportEqFinsupp_5 (p := p) 1 0 a
  have e1 := supportEqFinsupp_5 (p := p) 0 1 a
  rw [Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl.Loc.isWeightedHomogeneousWittVector p 1 0 j (mem_support_iff.1 ha)] at e0
  rw [Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl.Loc.isWeightedHomogeneousWittVector p 0 1 j (mem_support_iff.1 ha)] at e1
  have hsplit : ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) =
      lam / p ^ m * ∑ v ∈ a.support, (a v : ℝ) *
          (((if v.1 = 0 then 1 else 0 : ℕ) : ℝ) * (p : ℝ) ^ v.2) +
      mu / p ^ m * ∑ v ∈ a.support, (a v : ℝ) *
          (((if v.1 = 0 then 0 else 1 : ℕ) : ℝ) * (p : ℝ) ^ v.2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> push_cast <;> ring
  rw [hsplit, e0, e1]
  push_cast
  ring

theorem coeffMemDep_8 (m j : ℕ) (hj : j ≤ m) (x y : WittVector p (idealMvPowerSeries K dep)) (lam mu : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ submoduleDep p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ submoduleDep p dep K ω (mu * p ^ i / p ^ m)) :
    (x + y).coeff j ∈ submoduleDep p dep K ω (max lam mu * p ^ j / p ^ m) := by
  rw [WittVector.add_coeff]
  exact wittVectorMemDep_3 m j hj _ (WittVector.wittAdd_vars p j) x y lam mu _ hx hy fun a ha =>
    supportLeMax m j a (Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl.Loc.isWeightedHomogeneousWittVector_2 p 1 j
        (mem_support_iff.1 ha)) lam mu

theorem coeffMemDep_9 (m j : ℕ) (hj : j ≤ m) (x y : WittVector p (idealMvPowerSeries K dep)) (lam mu : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ submoduleDep p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ submoduleDep p dep K ω (mu * p ^ i / p ^ m)) :
    (x - y).coeff j ∈ submoduleDep p dep K ω (max lam mu * p ^ j / p ^ m) := by
  rw [WittVector.sub_coeff]
  exact wittVectorMemDep_3 m j hj _ (WittVector.wittSub_vars p j) x y lam mu _ hx hy fun a ha =>
    supportLeMax m j a (isWeightedHomogeneousArithmetic_2 j (mem_support_iff.1 ha)) lam mu

theorem wittVectorMemDep (m : ℕ) (c : idealMvPowerSeries K dep) (lam : ℝ) (hc : c ∈ submoduleDep p dep K ω (lam / p ^ m))
    (j : ℕ) :
    (WittVector.teichmuller p c).coeff j ∈ submoduleDep p dep K ω (lam * p ^ j / p ^ m) := by
  cases j with
  | zero => simpa using hc
  | succ j =>
    rw [WittVector.teichmuller_coeff_pos p c (j + 1) (Nat.succ_pos j)]
    exact Submodule.zero_mem _

theorem wittVectorMemDep_2 (c : WittVector p K) (j : ℕ) :
    (WittVector.map (C : K →+* idealMvPowerSeries K dep) c).coeff j ∈ submoduleDep p dep K ω 0 := by
  rw [WittVector.map_coeff]
  exact depMembership_5 _

theorem depMembership_6 (v : elimInr dep) : (X v : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω (ω v.1.1 * natDegreeBound p v) := by
  classical
  refine depIffSupport.2 fun a ha => le_of_eq ?_
  rw [mem_support_iff, coeff_X] at ha
  split_ifs at ha with h
  swap
  · exact absurd rfl ha
  subst h
  simp [asIdealEqP, Finsupp.weight_apply]

theorem aevalIdentityMemDep (m : ℕ) (l : ι) (hl : dep l = m + 1) (j : ℕ) (hj : j ≤ m) :
    (aevalIdentity p dep K l).coeff j ∈ submoduleDep p dep K ω (ω l * p ^ j / p ^ m) := by
  have hjl : j < dep l := by omega
  have hcoeff : (aevalIdentity p dep K l).coeff j = (X ⟨(l, j), hjl⟩ : idealMvPowerSeries K dep) := by
    simp only [aevalIdentity, WittVector.coeff_mk, hjl, ↓reduceDIte]
  rw [hcoeff]
  refine depBound (le_of_eq ?_) (depMembership_6 _)
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  change ω l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ dep l) = _
  rw [hl, pow_succ, pow_succ, mul_div_mul_right _ _ hp, mul_div_assoc]

end PrimeDepCondition

open PrimeDepCondition in
theorem depLam : PrimeDepCondition := by
  intro p _ K _ ι dep m ω _
  exact ⟨fun x y lam mu _ _ hx hy j hj =>
      ⟨coeffMemDep_5 m j hj x y lam mu hx hy, coeffMemDep_8 m j hj x y lam mu hx hy,
        coeffMemDep_9 m j hj x y lam mu hx hy⟩,
    fun c lam _ hc j _ => wittVectorMemDep m c lam hc j,
    fun c j => wittVectorMemDep_2 c j,
    fun l hl j hj => aevalIdentityMemDep m l hl j hj⟩

end Arithmetic.BinaryForms.WittVectorWeights

end

end

section

noncomputable section
namespace Arithmetic.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.BinaryForms

namespace PrimeMvPolynomialCondition_4

section depInProof_18
variable {σ K : Type} [CommRing K]

def mvPolynomialInProof_473 (w : σ → ℕ) : WittVectorDegrees.MulCompatibleAddSubgroups (MvPolynomial σ K) where
  F γ :=
    { carrier := {b | ∀ d ∈ b.support, (Finsupp.weight w d : ℤ) = γ}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb d hd => by
        classical
        exact (Finset.mem_union.1 (support_add hd)).elim (ha d) (hb d)
      neg_mem' := fun {a} ha d hd => ha d (by rwa [support_neg] at hd) }
  one := by
    intro d hd
    rw [← C_1, C_apply] at hd
    rw [Finset.mem_singleton.1 (support_monomial_subset hd)]; simp
  mul := by
    classical
    intro x y a b ha hb d hd
    obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.1 (support_mul a b hd)
    rw [map_add, Nat.cast_add, ha d₁ hd₁, hb d₂ hd₂]

end depInProof_18

theorem powMembership_4 {S : Type} [CommRing S] (Φ : WittVectorDegrees.MulCompatibleAddSubgroups S) {a : S} {γ : ℤ} (ha : a ∈ Φ.F γ) (n : ℕ) :
    a ^ n ∈ Φ.F (n * γ) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih =>
    have h : ((n + 1 : ℕ) : ℤ) * γ = n * γ + γ := by push_cast; ring
    rw [pow_succ, h]; exact Φ.mul ih ha

theorem prodMembership_5 {S τ : Type} [CommRing S] (Φ : WittVectorDegrees.MulCompatibleAddSubgroups S) (s : Finset τ) (f : τ → S) (g : τ → ℤ)
    (h : ∀ t ∈ s, f t ∈ Φ.F (g t)) : ∏ t ∈ s, f t ∈ Φ.F (∑ t ∈ s, g t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht]
    exact Φ.mul (h t (Finset.mem_insert_self t s))
        (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

section degrees
variable {p : ℕ} {ι κ : Type} {dep : ι → ℕ} {naturalInProof_37 : κ → ℕ} {K : Type} [CommRing K]

theorem depMembership_2 (ω : ι → ℝ) : (1 : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω 0 := by
  intro _ ha
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  show Finsupp.weight _ 0 ≤ (0 : ℝ)
  simp

theorem depBound {ω : ι → ℝ} {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : idealMvPowerSeries K dep} (h : Q ∈ submoduleDep p dep K ω γ) :
    Q ∈ submoduleDep p dep K ω γ' :=
  fun _ ha => le_trans (h ha) hγ

variable [Fact p.Prime]

theorem prodMemSubmoduleDep_6 {τ : Type} {ω : ι → ℝ} (s : Finset τ) (f : τ → idealMvPowerSeries K dep) (γ : τ → ℝ)
    (h : ∀ t ∈ s, f t ∈ submoduleDep p dep K ω (γ t)) : ∏ t ∈ s, f t ∈ submoduleDep p dep K ω (∑ t ∈ s, γ t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using depMembership_2 ω
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht]
    exact mulMemDep (h t (Finset.mem_insert_self t s))
        (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

theorem supportIdentity_6 {m : ℕ} (hDepPos_3 : ∀ l, dep l = m + 1) (a : ProjectiveVarietiesCondition dep) :
    asIdealEqP p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [natDegreeBound, hDepPos_3, pow_succ, pow_succ]
  rw [mul_div_mul_right _ _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)]

theorem depMemSubmoduleDep_13 {m : ℕ} (hDepPos_3 : ∀ l, dep l = m + 1) {ω' : κ → ℝ} {Λ : ℝ}
    (x : Pt p ι (idealMvPowerSeries K naturalInProof_37))
    (hx : ∀ v : elimInr dep, (x v.1.1).coeff v.1.2 ∈ submoduleDep p naturalInProof_37 K ω'
        (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m))
    (a : ProjectiveVarietiesCondition dep) : ev K dep x (monomial a 1) ∈ submoduleDep p naturalInProof_37 K ω' (Λ * asIdealEqP p 1 a) := by
  have h : ev K dep x (monomial a 1) = ∏ v ∈ a.support, (x v.1.1).coeff v.1.2 ^ a v := by
    rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  rw [h, supportIdentity_6 hDepPos_3, Finset.mul_sum]
  refine prodMemSubmoduleDep_6 _ _ _ fun v _ => ?_
  convert powMemDep (hx v) (a v) using 2
  ring

theorem depMemSubmoduleDep {m : ℕ} (hDepPos_3 : ∀ l, dep l = m + 1) {ω' : κ → ℝ} {Λ γ : ℝ} (hΛ : 0 ≤ Λ)
    (x : Pt p ι (idealMvPowerSeries K naturalInProof_37))
    (hx : ∀ v : elimInr dep, (x v.1.1).coeff v.1.2 ∈ submoduleDep p naturalInProof_37 K ω'
        (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m))
    {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep p dep K 1 γ) : ev K dep x Q ∈ submoduleDep p naturalInProof_37 K ω' (Λ * γ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  exact Submodule.smul_mem _ _ (depBound (mul_le_mul_of_nonneg_left (hQ ha) hΛ)
      (depMemSubmoduleDep_13 hDepPos_3 x hx a))

end degrees

section existsMvPolynomialAeval_3
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

abbrev ElimInrCarrier : Type := elimInr (fun _ : Fin 5 => m + 1) ⊕ Fin (m + 1)

def supportSup_2 : ElimInrCarrier m → ℕ := Sum.elim (fun v => p ^ v.1.2) fun _ => 0

def elimInProof_53 : ElimInrCarrier m → ℕ := Sum.elim (fun _ => 0) fun j => p ^ (j : ℕ)

def wittVectorMvPolynomial (j₀ : Fin 5) : WittVector p (MvPolynomial (ElimInrCarrier m) K) :=
  WittVector.mk p fun j => if h : j < m + 1 then X (Sum.inl ⟨(j₀, j), h⟩) else 0

def wittVectorMvPolynomial_2 : WittVector p (MvPolynomial (ElimInrCarrier m) K) :=
  WittVector.mk p fun j => if h : j < m + 1 then X (Sum.inr ⟨j, h⟩) else 0

def mvPolynomialInProof_244 (c' : WittVector p K) (j₀ : Fin 5) : Pt p (Fin 2) (MvPolynomial (ElimInrCarrier m) K) :=
  ![0, WittVector.map C c' * wittVectorMvPolynomial p K m j₀ * wittVectorMvPolynomial_2 p K m]

def formallySmoothIsLocalRing (r : ℕ) (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K))
    (w : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m))) :
    MvPolynomial (ElimInrCarrier m) K →ₐ[K] idealMvPowerSeries K (arithmeticInProof_2 r m) :=
  aeval (Sum.elim (fun v => (aevalAevalIdentity p K r m ρ v.1.1).coeff v.1.2) fun j => w.coeff j)

variable {p K m}

theorem mvPolynomialMembership_52 {σ : Type} (w : σ → ℕ) (c : K) : C c ∈ (mvPolynomialInProof_473 (K := K) w).F 0 := by
  intro d hd
  rw [C_apply] at hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd)]
  simp

theorem mvPolynomialMembership_39 {σ : Type} (w : σ → ℕ) (s : σ) : X s ∈ (mvPolynomialInProof_473 (K := K) w).F (w s) := by
  intro d hd
  have hd' : d ∈ (monomial (Finsupp.single s 1) (1 : K)).support := hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd'), Finsupp.weight_single, smul_eq_mul,
      one_mul]

theorem mvPolynomialInProof_255 {w : ElimInrCarrier m → ℕ} (a b : ℤ) (hab : a + b = 1)
    (hrel : ∀ (j₀ : Fin 5) (j : ℕ) (h : j < m + 1), (w (Sum.inl ⟨(j₀, j), h⟩) : ℤ) =
        a * (p : ℤ) ^ j)
    (hValuedStrictBound : ∀ (j : ℕ) (h : j < m + 1), (w (Sum.inr ⟨j, h⟩) : ℤ) = b * (p : ℤ) ^ j)
    (c' : WittVector p K) (j₀ : Fin 5) (l : Fin 2) :
        WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_473 w) 1 m (mvPolynomialInProof_244 p K m c' j₀ l) := by
  have hc : WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_473 (K := K) w) 0 m (WittVector.map C c') := fun j _ => by
    rw [WittVector.map_coeff, zero_mul]; exact mvPolynomialMembership_52 w _
  have hr : WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_473 (K := K) w) a m (wittVectorMvPolynomial p K m j₀) := fun j hj => by
    simp only [wittVectorMvPolynomial, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
    rw [← hrel j₀ j]
    exact mvPolynomialMembership_39 w _
  have hw : WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_473 (K := K) w) b m (wittVectorMvPolynomial_2 p K m) := fun j hj => by
    simp only [wittVectorMvPolynomial_2, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
    rw [← hValuedStrictBound j]
    exact mvPolynomialMembership_39 w _
  fin_cases l
  · exact WittVectorDegrees.AnalyticAtCondition.aevalIff
  · exact ((hc.mul hr).mul hw).of_eqImpl (by rw [zero_add, hab])

end existsMvPolynomialAeval_3

section special
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
  {ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)}
  {w : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m))} {c' : WittVector p K} {j₀ : Fin 5}

theorem mvPolynomialMonomial_4 {w' : ElimInrCarrier m → ℕ}
    (hMvPolynomialEqK : ∀ l, WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_473 (K := K) w') 1 m (mvPolynomialInProof_244 p K m c' j₀ l))
    (I : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    ev K (depInProof 2 (m + 1)) (mvPolynomialInProof_244 p K m c' j₀) (monomial I 1) ∈
      (mvPolynomialInProof_473 w').F (∑ v ∈ I.support, (I v : ℤ) * (1 * (p : ℤ) ^ v.1.2)) := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact prodMembership_5 _ _ _ _ fun v _ => powMembership_4 _ (hMvPolynomialEqK v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (I v)

theorem weightEqPow {w' : ElimInrCarrier m → ℕ} (hMvPolynomialEqK : ∀ l,
    WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_473 (K := K) w') 1 m (mvPolynomialInProof_244 p K m c' j₀ l))
    (I : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) {d : ElimInrCarrier m →₀ ℕ}
    (hd : d ∈ (ev K (depInProof 2 (m + 1)) (mvPolynomialInProof_244 p K m c' j₀) (monomial I 1)).support) :
    (Finsupp.weight w' d : ℝ) / (p : ℝ) ^ m = asIdealEqP p 1 I := by
  have h := congrArg (Int.cast : ℤ → ℝ) (mvPolynomialMonomial_4 hMvPolynomialEqK I d hd)
  push_cast at h
  rw [h, supportIdentity_6 (fun _ => rfl), Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end special

section algebraMapIff
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
  {ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)}
  {w : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m))} {c' : WittVector p K} {j₀ : Fin 5}

def finsuppEquivFunOnFinite_3 (d : ElimInrCarrier m →₀ ℕ) : ProjectiveVarietiesCondition (fun _ : Fin 5 => m + 1) :=
  Finsupp.equivFunOnFinite.symm fun v => d (Sum.inl v)

theorem finsuppIdentity_29 (d : ElimInrCarrier m →₀ ℕ) :
    asIdealEqP p 1 (finsuppEquivFunOnFinite_3 d) = (Finsupp.weight (supportSup_2 p m) d : ℝ) / (p : ℝ) ^ m := by
  rw [supportIdentity_6 (fun _ => rfl), Finset.sum_subset (Finset.subset_univ _)
    (fun v _ hvImpl => by rw [Finsupp.notMem_support_iff.1 hvImpl, Nat.cast_zero, zero_mul]),
    Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [finsuppEquivFunOnFinite_3, supportSup_2, Finset.sum_div, mul_div_assoc]

end algebraMapIff

end PrimeMvPolynomialCondition_4

end Arithmetic.BinaryForms.WittVectorWeights

end

end

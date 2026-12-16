module
public import P.NumberFieldHouses.WeightedWittVectors.PrimeDepCondition
public import P.NumberFieldHouses.WeightedWittVectors.WittPolynomialVerschiebung

@[expose] public section

noncomputable section
namespace Arithmetic.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

namespace PrimeDepCondition

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem depBound {γ γ' : ℝ} (h : γ ≤ γ') {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep p dep K ω γ) : Q ∈ submoduleDep p dep K ω γ' :=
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
    (h : ∀ v ∈ s, f v ∈ submoduleDep p dep K ω (c v)) : ∏ v ∈ s, f v ^ e v ∈ submoduleDep p dep K ω (∑ v ∈ s, (e v : ℝ) * c v) := by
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
    (hφ : φ.vars ⊆ Finset.univ ×ˢ Finset.range (j + 1)) (x y : WittVector p (idealMvPowerSeries K dep)) (lam mu γ : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ submoduleDep p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ submoduleDep p dep K ω (mu * p ^ i / p ^ m))
    (hγ : ∀ a ∈ φ.support,
      ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) ≤ γ) :
    WittVector.peval φ ![x.coeff, y.coeff] ∈ submoduleDep p dep K ω γ := by
  refine aevalMemDep φ _ _ γ (fun v hvImpl => ?_) hγ
  obtain ⟨b, i⟩ := v
  have hi : i ≤ m := (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 (hφ hvImpl)).2)).trans hj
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
    IsWeightedHomogeneous (Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl.Loc.arithmeticAllDegreesForm_10 p 1 1) (WittVector.wittSub p n) (1 * p ^ n) := by
  refine Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl.Loc.isWeightedHomogeneous_4 p (Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl.Loc.arithmeticAllDegreesForm_10 p 1 1) 1
    (WittVector.wittSub p)
    (fun n => rename (Prod.mk 0) (wittPolynomial p ℤ n) - rename (Prod.mk 1) (wittPolynomial p ℤ n))
    (fun n => ?_) (fun n => ?_) n
  · change bind₁ (wittStructureInt p (X 0 - X 1)) (wittPolynomial p ℤ n) = _
    rw [wittStructureInt_prop, map_sub, bind₁_X_right, bind₁_X_right]
  · have h0 := Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl.Loc.isWeightedHomogeneousEqPow p 1 1 0 n
    have h1 := Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl.Loc.isWeightedHomogeneousEqPow p 1 1 1 n
    rw [ite_self] at h0 h1
    exact (mem_weightedHomogeneousSubmodule ℤ _ _ _).1 (Submodule.sub_mem _
      ((mem_weightedHomogeneousSubmodule ℤ _ _ _).2 h0) ((mem_weightedHomogeneousSubmodule ℤ _ _ _).2 h1))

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
  refine wittVectorMemDep_3 m j hj _ (WittVector.wittMul_vars p j) x y lam mu _ hx hy fun a ha => le_of_eq ?_
  have e0 := supportEqFinsupp_5 (p := p) 1 0 a
  have e1 := supportEqFinsupp_5 (p := p) 0 1 a
  rw [Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl.Loc.isWeightedHomogeneousWittVector p 1 0 j (mem_support_iff.1 ha)] at e0
  rw [Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl.Loc.isWeightedHomogeneousWittVector p 0 1 j (mem_support_iff.1 ha)] at e1
  have hsplit : ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) =
      lam / p ^ m * ∑ v ∈ a.support, (a v : ℝ) * (((if v.1 = 0 then 1 else 0 : ℕ) : ℝ) * (p : ℝ) ^ v.2) +
      mu / p ^ m * ∑ v ∈ a.support, (a v : ℝ) * (((if v.1 = 0 then 0 else 1 : ℕ) : ℝ) * (p : ℝ) ^ v.2) := by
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
    supportLeMax m j a (Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl.Loc.isWeightedHomogeneousWittVector_2 p 1 j (mem_support_iff.1 ha)) lam mu

theorem coeffMemDep_9 (m j : ℕ) (hj : j ≤ m) (x y : WittVector p (idealMvPowerSeries K dep)) (lam mu : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ submoduleDep p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ submoduleDep p dep K ω (mu * p ^ i / p ^ m)) :
    (x - y).coeff j ∈ submoduleDep p dep K ω (max lam mu * p ^ j / p ^ m) := by
  rw [WittVector.sub_coeff]
  exact wittVectorMemDep_3 m j hj _ (WittVector.wittSub_vars p j) x y lam mu _ hx hy fun a ha =>
    supportLeMax m j a (isWeightedHomogeneousArithmetic_2 j (mem_support_iff.1 ha)) lam mu

theorem wittVectorMemDep (m : ℕ) (c : idealMvPowerSeries K dep) (lam : ℝ) (hc : c ∈ submoduleDep p dep K ω (lam / p ^ m)) (j : ℕ) :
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

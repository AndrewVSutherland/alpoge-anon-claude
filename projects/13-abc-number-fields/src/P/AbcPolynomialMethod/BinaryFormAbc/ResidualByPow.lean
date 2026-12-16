import P.NumberFieldHouses.CandidateOrderBounds.NumberFieldLmulCharpolyCondition
import P.AbcPolynomialMethod.BinaryFormAbc.AevalIdentity

section

noncomputable section
namespace Arithmetic.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.BinaryForms

abbrev arithmeticInProof_2 (r m : ℕ) : IhCases r → ℕ := fun _ => m + 1

def residualByPow (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) : WittVector p K →+* K :=
  (iterateFrobenius K p m).comp (WittVector.constantCoeff)

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)

def aevalAevalIdentity (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) :
    Pt p (Fin 5) (idealMvPowerSeries K (arithmeticInProof_2 r m)) :=
  fun j => eval₂ (WittVector.map (C : K →+* idealMvPowerSeries K (arithmeticInProof_2 r m))) (aevalIdentity p (arithmeticInProof_2 r m) K) (ρ j)

end

section SubgroupCoreConditionCondition
variable (K : Type) [Field K] (d r : ℕ)

def mvPolynomialInProof_63 (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) :
    MvPolynomial (IhCases r × Fin d) K :=
  aeval ![X (IhCases.polynomialMvPolynomial_4, i), X (IhCases.valuationEqSubring, i)] (h i)

def mvPolynomialInProof_157 (c : K) (i : Fin d) : MvPolynomial (IhCases r × Fin d) K :=
  X (IhCases.inlInr_9, i) * X (IhCases.polynomialMvPolynomial_4, i) + X (IhCases.inlInr_12, i) * X (IhCases.valuationEqSubring, i) - C c

end SubgroupCoreConditionCondition

end Arithmetic.BinaryForms.WittVectorWeights

end

end

section

noncomputable section
namespace Arithmetic.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.BinaryForms

def depInProof_2 (p : ℕ) {ι : Type} (dep : ι → ℕ) : elimInr dep → ℕ := fun v => p ^ v.1.2

def supportFilter (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {S : Type} [CommRing S] [Algebra K S] (m : ℕ)
    (P : idealMvPowerSeries K (depInProof 2 (m + 1))) (x e : Pt p (Fin 2) S) : S :=
  ∑ I ∈ (isRelPrimeBind p (depInProof 2 (m + 1)) K P).support.filter (fun I => asIdealEqP p 1 I < 1),
    ev K (depInProof 2 (m + 1)) x (D p K I P) * ev K (depInProof 2 (m + 1)) e (monomial I 1)

def PrimeWittVectorCondition_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (R : ℕ)
      (l T s : ℝ)
    (P : idealMvPowerSeries K (depInProof 2 (m + 1))) (N : ℕ), P ∈ submoduleInProof_78 p K m θ R l T s →
    weightedHomogeneousComponent (depInProof_2 p (depInProof 2 (m + 1))) N P ∈ submoduleInProof_78 p K m θ R l T s

def PrimeDepCondition_22 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] {ι : Type} (dep : ι → ℕ) (S : Type) [CommRing S]
      [Algebra K S]
    (x : Pt p ι S) (c : S) (N : ℕ) (P : idealMvPowerSeries K dep), P.IsWeightedHomogeneous (depInProof_2 p dep) N →
    ev K dep (fun l => WittVector.teichmuller p c * x l) P = c ^ N * ev K dep x P

def PrimeCharPCondition_14 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] {ι : Type} (dep : ι → ℕ) (m : ℕ)
    (y : WittVector p (idealMvPowerSeries K dep)), ∃ w : WittVector p (idealMvPowerSeries K dep),
    WittVector.truncate (m + 1) (y * w) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
    (∀ (ω : ι → ℝ) (lam : ℝ), 0 ≤ lam → (∀ l, 0 ≤ ω l) →
      (∀ j ≤ m, y.coeff j ∈ submoduleDep p dep K ω (lam * p ^ j / p ^ m)) →
      ∀ j ≤ m, w.coeff j ∈ submoduleDep p dep K ω (m * lam * p ^ j / p ^ m)) ∧
    ∀ u : elimInr dep, (∀ j ≤ m, u ∉ (y.coeff j).vars) → ∀ j ≤ m, u ∉ (w.coeff j).vars

def PrimeDepCondition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ),
      (∀ l, 0 ≤ ω l) →
    (∀ (x y : WittVector p (idealMvPowerSeries K dep)) (lam mu : ℝ), 0 ≤ lam → 0 ≤ mu →
      (∀ j ≤ m, x.coeff j ∈ submoduleDep p dep K ω (lam * p ^ j / p ^ m)) →
      (∀ j ≤ m, y.coeff j ∈ submoduleDep p dep K ω (mu * p ^ j / p ^ m)) → ∀ j ≤ m,
        (x * y).coeff j ∈ submoduleDep p dep K ω ((lam + mu) * p ^ j / p ^ m) ∧
        (x + y).coeff j ∈ submoduleDep p dep K ω (max lam mu * p ^ j / p ^ m) ∧
        (x - y).coeff j ∈ submoduleDep p dep K ω (max lam mu * p ^ j / p ^ m)) ∧
    (∀ (c : idealMvPowerSeries K dep) (lam : ℝ), 0 ≤ lam → c ∈ submoduleDep p dep K ω (lam / p ^ m) →
      ∀ j ≤ m, (WittVector.teichmuller p c).coeff j ∈ submoduleDep p dep K ω (lam * p ^ j / p ^ m)) ∧
    (∀ (c : WittVector p K) (j : ℕ), (WittVector.map (C : K →+* idealMvPowerSeries K dep) c).coeff j ∈ submoduleDep p dep
        K ω 0) ∧
    ∀ l, dep l = m + 1 → ∀ j ≤ m, (aevalIdentity p dep K l).coeff j ∈ submoduleDep p dep K ω (ω l * p ^ j / p ^ m)

def PrimeDepCondition_9 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ) (n : ℕ)
    (x : Pt p (Fin n) (idealMvPowerSeries K dep)) (Λ D' : ℝ) (Q : idealMvPowerSeries K (depInProof n (m + 1))), 0 ≤ Λ → (∀ l, 0 ≤ ω l) →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ submoduleDep p dep K ω (Λ * p ^ j / p ^ m)) → Q ∈ submoduleDep p _ K 1 D' →
    ev K (depInProof n (m + 1)) x Q ∈ submoduleDep p dep K ω (Λ * D')

def PrimeDepCondition_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ)
    (P : idealMvPowerSeries K (depInProof 2 (m + 1))) (x e : Pt p (Fin 2) (idealMvPowerSeries K dep)) (Λ D' : ℝ), 0 ≤ Λ → (∀ l, 0 ≤ ω l) →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ submoduleDep p dep K ω (Λ * p ^ j / p ^ m) ∧
      (e i).coeff j ∈ submoduleDep p dep K ω (Λ * p ^ j / p ^ m)) →
    P ∈ submoduleDep p _ K 1 D' → supportFilter p K m P x e ∈ submoduleDep p dep K ω (Λ * D')

end Arithmetic.BinaryForms.WittVectorWeights

end

end

section

noncomputable section
namespace Arithmetic.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.BinaryForms

def MvPolynomialIsHomogeneousCondition_16 : Prop :=
  ∀ (K : Type) [Field K] (d r : ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ)
      (c : K) (i : Fin d),
    h i ≠ 0 → (h i).IsHomogeneous (δ i) → c ≠ 0 →
    ∃ Q₁ Q₂ Q₃ : MvPolynomial (IhCases r × Fin d) K,
      Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ i ∧ Q₃.totalDegree ≤ 2 * G + δ i ∧
      C c ^ G * X (IhCases.polynomialMvPolynomial_4, i) ^ δ i =
        mvPolynomialInProof_63 K d r h i * Q₁ + X (IhCases.polynomialMvPolynomial_4, i) ^ G * Q₂ + mvPolynomialInProof_157 K d r c i * Q₃

end Arithmetic.BinaryForms.WittVectorWeights

end

end

section

noncomputable section
namespace Arithmetic.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.BinaryForms

def cardInProof_10 (q r s l m κ : ℕ) : ℕ := cardInProof 1 q r s l m κ / 16

end Arithmetic.BinaryForms.WittVectorWeights

end

end

section

noncomputable section
namespace Arithmetic.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

namespace PrimeDepCondition_9

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem qMemDep {γ γ' : ℝ} (h : γ ≤ γ') {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep p dep K ω γ) :
    Q ∈ submoduleDep p dep K ω γ' :=
  depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h

theorem prodMemDep_3 {σ : Type} (s : Finset σ) (f : σ → idealMvPowerSeries K dep) (a : σ → ℕ) (c : σ → ℝ)
    (hf : ∀ v ∈ s, f v ∈ submoduleDep p dep K ω (c v)) :
    ∏ v ∈ s, f v ^ a v ∈ submoduleDep p dep K ω (∑ v ∈ s, (a v : ℝ) * c v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using powMemDep (p := p) (ω := ω) (γ := 0) (Q := (0 : idealMvPowerSeries K dep)) (zero_mem _) 0
  | insert v s hvImpl ih =>
    rw [Finset.prod_insert hvImpl, Finset.sum_insert hvImpl]
    exact mulMemDep (powMemDep (hf v (Finset.mem_insert_self v s)) _)
      (ih fun w hw => hf w (Finset.mem_insert_of_mem hw))

theorem powIdentity_266 {n m : ℕ} (v : elimInr (depInProof n (m + 1))) : natDegreeBound p v = (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [natDegreeBound]
  simp only [depInProof]
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]

theorem supportIdentity_11 {n m : ℕ} (a : ProjectiveVarietiesCondition (depInProof n (m + 1))) :
    asIdealEqP p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul, powIdentity_266]

end PrimeDepCondition_9

open PrimeDepCondition_9 in
theorem depAsSum : PrimeDepCondition_9 := by
  intro p _ K _ ι dep m ω n x Λ D' Q hΛ _ hx hQ
  classical
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def, Finsupp.prod]
  refine Submodule.smul_mem _ _ (qMemDep ?_ (prodMemDep_3 a.support
    (fun v => (x v.1.1).coeff v.1.2) a (fun v => Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m)
    fun v _ => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)))
  calc ∑ v ∈ a.support, (a v : ℝ) * (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) = Λ * asIdealEqP p 1 a := by
        rw [supportIdentity_11, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ ≤ Λ * D' := mul_le_mul_of_nonneg_left (depIffSupport.1 hQ a ha) hΛ

end Arithmetic.BinaryForms.WittVectorWeights

end

end

noncomputable section
namespace Arithmetic.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

namespace PrimeDepCondition_3

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem qMemDep_2 {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep p dep K ω γ) :
    Q ∈ submoduleDep p dep K ω γ' :=
  depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans hγ

theorem finsuppEqPow_8 (m : ℕ) (v : elimInr (depInProof 2 (m + 1))) (k : ℕ) :
    asIdealEqP p 1 (Finsupp.single v k) = k * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [asIdealEqP, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply, one_mul, natDegreeBound]
  congr 1
  simp only [depInProof, pow_succ]
  field_simp

theorem depMemFinsupp (m : ℕ) (x : Pt p (Fin 2) (idealMvPowerSeries K dep)) (Λ : ℝ)
    (hx : ∀ i, ∀ j ≤ m, (x i).coeff j ∈ submoduleDep p dep K ω (Λ * p ^ j / p ^ m))
    (a : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    ev K (depInProof 2 (m + 1)) x (monomial a 1) ∈ submoduleDep p dep K ω (Λ * asIdealEqP p 1 a) := by
  induction a using Finsupp.induction with
  | zero =>
    have h := powMemDep (Submodule.zero_mem (submoduleDep p dep K ω 0)) 0
    rw [pow_zero, Nat.cast_zero, zero_mul] at h
    rw [monomial_zero', C_1, map_one, asIdealEqP, map_zero, mul_zero]
    exact h
  | single_add v k a _ _ ih =>
    have hvImpl : ev K (depInProof 2 (m + 1)) x (X v) ∈ submoduleDep p dep K ω (Λ * p ^ v.1.2 / p ^ m) := by
      rw [ev, aeval_X]
      exact hx _ _ (Nat.lt_succ_iff.1 v.2)
    have h := mulMemDep (powMemDep hvImpl k) ih
    rw [← mul_one (1 : K), ← monomial_mul_monomial, ← X_pow_eq_monomial, map_mul, map_pow]
    rw [mLeAdd, finsuppEqPow_8]
    refine qMemDep_2 (le_of_eq ?_) h
    ring

theorem evalMemCard (m : ℕ) (x : Pt p (Fin 2) (idealMvPowerSeries K dep)) (Λ δ : ℝ) (hΛ : 0 ≤ Λ)
    (hx : ∀ i, ∀ j ≤ m, (x i).coeff j ∈ submoduleDep p dep K ω (Λ * p ^ j / p ^ m))
    (Q : idealMvPowerSeries K (depInProof 2 (m + 1)))
    (hQ : Q ∈ submoduleDep p _ K 1 δ) : ev K (depInProof 2 (m + 1)) x Q ∈ submoduleDep p dep K ω (Λ * δ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  exact Submodule.smul_mem _ _
    (qMemDep_2 (mul_le_mul_of_nonneg_left (depIffSupport.1 hQ a ha) hΛ) (depMemFinsupp m x Λ hx a))

end PrimeDepCondition_3

open PrimeDepCondition_3 in
theorem depSubmodule : PrimeDepCondition_3 := by
  intro p _ K _ ι dep m ω P x e Λ D' hΛ _ hxe hP
  refine Submodule.sum_mem _ fun I _ => ?_
  have h := mulMemDep
    (evalMemCard m x Λ _ hΛ (fun i j hj => (hxe i j hj).1) _ (depMembership I hP))
    (evalMemCard m e Λ _ hΛ (fun i j hj => (hxe i j hj).2) (monomial I 1)
      (depIffSupport.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]))
  rw [← mul_add, sub_add_cancel] at h
  exact h

end Arithmetic.BinaryForms.WittVectorWeights

end

section

noncomputable section
namespace Arithmetic.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

namespace PrimeDepCondition_22

variable (p : ℕ) [Fact p.Prime]

theorem wittVectorIdentity_82 :
    WittVector.teichmuller p (X none : MvPolynomial (Option ℕ) ℚ) * WittVector.mk p
        (fun i => X (some i)) =
      WittVector.mk p (fun i => X none ^ p ^ i * X (some i)) := by
  apply (WittVector.ghostMap.bijective_of_invertible p (MvPolynomial (Option ℕ) ℚ)).1
  ext1 n
  simp only [WittVector.ghostMap_apply, map_mul, WittVector.ghostComponent_teichmuller]
  simp only [WittVector.ghostComponent_apply, aeval_wittPolynomial, WittVector.coeff_mk,
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hinImpl : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mul_pow, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hinImpl]
  ring

theorem wittVectorIdentity_100 :
    WittVector.teichmuller p (X none : MvPolynomial (Option ℕ) ℤ) * WittVector.mk p
        (fun i => X (some i)) =
      WittVector.mk p (fun i => X none ^ p ^ i * X (some i)) := by
  refine WittVector.map_injective (MvPolynomial.map (Int.castRingHom ℚ))
    (MvPolynomial.map_injective _ Int.cast_injective) ?_
  have hm : ∀ g : ℕ → MvPolynomial (Option ℕ) ℤ,
      WittVector.map (MvPolynomial.map (Int.castRingHom ℚ))
      (WittVector.mk p g) = WittVector.mk p fun i =>
          MvPolynomial.map (Int.castRingHom ℚ) (g i) := by
    intro g; ext i; simp [WittVector.map_coeff]
  rw [map_mul, WittVector.map_teichmuller, map_X, hm, hm]
  simpa using wittVectorIdentity_82 p

theorem wittVectorEqCoeff_29 {S : Type} [CommRing S] (c : S) (y : WittVector p S) (j : ℕ) :
    (WittVector.teichmuller p c * y).coeff j = c ^ p ^ j * y.coeff j := by
  let f : MvPolynomial (Option ℕ) ℤ →+* S := eval₂Hom (Int.castRingHom S) fun o => o.elim c y.coeff
  have hy : WittVector.map f (WittVector.mk p fun i => X (some i)) = y := by
    ext i; simp [f, WittVector.map_coeff]
  have h := congrArg (fun z => (WittVector.map f z).coeff j) (wittVectorIdentity_100 p)
  simp only [map_mul, WittVector.map_teichmuller, hy] at h
  simpa [f, WittVector.map_coeff] using h

theorem aevalIdentity_134 {σ K S : Type} [CommRing K] [CommRing S]
    [Algebra K S]
    (w : σ → ℕ) (g : σ → S) (c : S) {N : ℕ} {P : MvPolynomial σ K}
    (hP : P.IsWeightedHomogeneous w N) :
    aeval (fun v => c ^ w v * g v) P = c ^ N * aeval g P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = N := hP (mem_support_iff.mp hd)
  rw [aeval_monomial, aeval_monomial, ← hw, Finsupp.weight_apply]
  simp only [mul_pow, Finsupp.prod, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
    Finsupp.sum, smul_eq_mul]
  simp only [mul_comm (w _) (d _)]
  ring

end PrimeDepCondition_22

open PrimeDepCondition_22 in
theorem depAevalIdentity_2 : PrimeDepCondition_22 := by
  intro p _ K _ ι dep S _ _ x c N P hP
  have h := aevalIdentity_134 (depInProof_2 p dep)
      (fun v : elimInr dep => (x v.1.1).coeff v.1.2) c hP
  simp only [ev, depInProof_2] at h ⊢
  have hf : (fun v : elimInr dep => (WittVector.teichmuller p c * x v.1.1).coeff v.1.2) =
      fun v => c ^ p ^ v.1.2 * (x v.1.1).coeff v.1.2 :=
    funext fun v => wittVectorEqCoeff_29 p c (x v.1.1) v.1.2
  rw [hf]
  exact h

end Arithmetic.BinaryForms.WittVectorWeights

end

end

section

noncomputable section
namespace Arithmetic.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.BinaryForms

namespace CardPrimeCondition_6

theorem grpOverMemSubmoduleDep_3 {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ}
    (h0 : ∀ l, 1 ≤ dep l) {K : Type} [Field K] (f : MvPolynomial ι K) {n : ℕ}
    (hf : f.totalDegree ≤ n) :
    grpOver p dep K f ∈ submoduleDep p dep K 1 (n : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine depIffSupport.2 fun b hb => ?_
  rw [depIffSupport_2.1 (grpOverMemSubmoduleDep (p := p) h0 (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)

end CardPrimeCondition_6

end Arithmetic.BinaryForms.WittVectorWeights

end

end

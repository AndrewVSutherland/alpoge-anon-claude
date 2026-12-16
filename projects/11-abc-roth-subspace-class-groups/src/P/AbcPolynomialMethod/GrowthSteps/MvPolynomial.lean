import P.AbcPolynomialMethod.GrowthSteps.SizedFibreCondition
import P.AbcPolynomialMethod.DerivativeIdealElimination.GrpOver
import P.AbcPolynomialMethod.DerivativeIdealElimination.NumberFieldEqOne
import P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero
import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction

noncomputable section

namespace ExplicitBounds.WittVectorMonotoneTheory
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section depInProof_2

def depInProof_2 (p : ℕ) {ι : Type} {dep : ι → ℕ} (v : elimInr dep) : ℤ := (p : ℤ) ^ v.1.2

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem finsuppNonneg {ι : Type} {dep : ι → ℕ} (a : ProjectiveVarietiesCondition dep) :
    0 ≤ Finsupp.weight (depInProof_2 p) a := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonneg fun v _ => by simp only [depInProof_2, nsmul_eq_mul]; positivity

theorem oneLeFinsupp {ι : Type} {dep : ι → ℕ} {a : ProjectiveVarietiesCondition dep} (ha : a ≠ 0) :
    1 ≤ Finsupp.weight (depInProof_2 p) a := by
  obtain ⟨v, hvImpl⟩ := Finsupp.support_nonempty_iff.2 ha
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine le_trans ?_ (Finset.single_le_sum (fun w _ => ?_) hvImpl)
  · simp only [depInProof_2, nsmul_eq_mul]
    have h1 : (1 : ℤ) ≤ a v :=
      mod_cast Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hvImpl)
    have h2 : (1 : ℤ) ≤ (p : ℤ) ^ v.1.2 := one_le_pow₀ (mod_cast (Fact.out : p.Prime).one_lt.le)
    nlinarith
  · simp only [depInProof_2, nsmul_eq_mul]; positivity

omit [Fact p.Prime] in
theorem finsuppEqSum_9 {κ : Type} [Fintype κ] [DecidableEq κ] {dep : κ → ℕ}
    (J : ProjectiveVarietiesCondition dep) : Finsupp.weight (depInProof_2 p) J = ∑ l, (mapDomainEqDegree p J l : ℤ) := by
  induction J using Finsupp.induction_linear with
  | zero => simp [mapDomainEqDegree]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by simp only [mapDomainEqDegree, map_add, Nat.cast_add]
  | single v k =>
    rw [Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · simp [mapDomainEqDegree, depInProof_2, Finsupp.weight_single]
    · intro l _ hl
      simp [mapDomainEqDegree, Finsupp.weight_single, Ne.symm hl]
    · simp

theorem powEqFinsupp {ι : Type} (n : ℕ) (a : ProjectiveVarietiesCondition fun _ : ι => n) :
    asIdealEqP p 1 a * (p : ℝ) ^ n = p * (Finsupp.weight (depInProof_2 p) a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [asIdealEqP, depInProof_2, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
    Finset.mul_sum, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Pi.one_apply,
    one_mul, natDegreeBound]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem finsuppIff {ι : Type} {n : ℕ} (hn : 0 < n) (a : ProjectiveVarietiesCondition fun _ : ι => n) (k : ℝ) :
    asIdealEqP p 1 a ≤ k ↔ (Finsupp.weight (depInProof_2 p) a : ℝ) ≤ k * (p : ℝ) ^ (n - 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : (Finsupp.weight (depInProof_2 p) a : ℝ) = asIdealEqP p 1 a * (p : ℝ) ^ m :=
    mul_left_cancel₀ hp.ne' (by rw [← powEqFinsupp, pow_succ]; ring)
  rw [Nat.add_sub_cancel, e]
  exact (mul_le_mul_iff_of_pos_right (pow_pos hp m)).symm

theorem fMemSubmoduleDep {K : Type} [Field K] {ι : Type} {n : ℕ} (hn : 0 < n)
    {f : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι} {x : ℤ} {c : ℕ} (hf : f ∈ (WittVectorDegrees.mvPolynomialInProof_14 K (depInProof_2 p)).F x)
    (hx : x ≤ c * (p : ℤ) ^ (n - 1)) : f ∈ submoduleDep p _ K 1 c := by
  refine depIffSupport.2 fun a ha => (finsuppIff hn a c).2 ?_
  exact_mod_cast (WittVectorDegrees.mvPolynomialIffSupport.1 hf a ha).trans hx

end depInProof_2

section mvPolynomialInProof_29
variable {σ S : Type} [CommRing S]

def mvPolynomialInProof_29 (Φ : WittVectorDegrees.MulCompatibleAddSubgroups S) (w : (σ →₀ ℕ) →+ ℤ) : WittVectorDegrees.MulCompatibleAddSubgroups (MvPolynomial σ S) where
  F x :=
    { carrier := {P | ∀ J, P.coeff J ∈ Φ.F (x + w J)}
      add_mem' := fun {a b} ha hb J => add_mem (ha J) (hb J)
      zero_mem' := fun J => zero_mem _
      neg_mem' := fun {a} ha J => by rw [coeff_neg]; exact neg_mem (ha J) }
  one J := by
    classical
    change (1 : MvPolynomial σ S).coeff J ∈ Φ.F (0 + w J)
    rw [coeff_one]
    split_ifs with h
    · subst h; simpa using Φ.one
    · exact zero_mem _
  mul {x y a b} ha hb J := by
    classical
    change (a * b).coeff J ∈ Φ.F (x + y + w J)
    rw [coeff_mul]
    refine sum_mem fun e he => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at he
    have hxy : x + y + w J = x + w e.1 + (y + w e.2) := by rw [← he, map_add]; ring
    rw [hxy]
    exact Φ.mul (ha e.1) (hb e.2)

theorem mvPolynomialIffCoeff {Φ : WittVectorDegrees.MulCompatibleAddSubgroups S} {w : (σ →₀ ℕ) →+ ℤ} {x : ℤ} {P : MvPolynomial σ S} :
    P ∈ (mvPolynomialInProof_29 Φ w).F x ↔ ∀ J, P.coeff J ∈ Φ.F (x + w J) := Iff.rfl

theorem monotoneMvPolynomial_2 {Φ : WittVectorDegrees.MulCompatibleAddSubgroups S} (hΦ : Monotone Φ.F) (w : (σ →₀ ℕ) →+ ℤ) :
    Monotone (mvPolynomialInProof_29 Φ w).F := fun _ _ h _ hP J =>
  hΦ (by linarith) ((mvPolynomialIffCoeff.1 hP) J)

theorem mvPolynomialMembership_4 {Φ : WittVectorDegrees.MulCompatibleAddSubgroups S} (w : (σ →₀ ℕ) →+ ℤ) {z : S} {x : ℤ} (hz : z ∈ Φ.F x) :
    (C z : MvPolynomial σ S) ∈ (mvPolynomialInProof_29 Φ w).F x := by
  classical
  intro J
  rw [coeff_C]
  split_ifs with h
  · subst h; simpa using hz
  · exact zero_mem _

theorem mvPolynomialMembership_3 {Φ : WittVectorDegrees.MulCompatibleAddSubgroups S} {w : (σ →₀ ℕ) →+ ℤ} {x : ℤ} (v : σ)
    (h1 : x + w (Finsupp.single v 1) = 0) : (X v : MvPolynomial σ S) ∈ (mvPolynomialInProof_29 Φ w).F x := by
  classical
  intro J
  rw [coeff_X]
  split_ifs with h
  · subst h; rw [h1]; exact Φ.one
  · exact zero_mem _

end mvPolynomialInProof_29

section evaluation
variable {p : ℕ} [Fact p.Prime]

theorem addIffWittVector {A : Type} [CommRing A] {n : ℕ} {a b : WittVector p A} :
    SharpInequalityReduction.CoeffCondition_7 n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  refine ⟨fun h => TruncatedWittVector.ext fun i => ?_, fun h i hi => ?_⟩
  · rw [WittVector.coeff_truncate, WittVector.coeff_truncate]; exact h i i.isLt
  · simpa only [WittVector.coeff_truncate] using
      congrArg (TruncatedWittVector.coeff ⟨i, hi⟩) h

theorem depIdentity_5 {K S ι σ : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (z : Pt p ι S) (Q : idealMvPowerSeries K dep) :
    ev K dep (Pt.map (C : S →+* MvPolynomial σ S) z) Q = C (ev K dep z Q) :=
  (subfieldIdentity (IsScalarTower.toAlgHom K S (MvPolynomial σ S)) z Q).symm

variable {K : Type} [Field K]

theorem depEqMonomial {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B]
    (I : ProjectiveVarietiesCondition dep) : ev K dep (aevalIdentity p dep B) (monomial I (1 : K)) = monomial I 1 := by
  have h := depEqQ (p := p) (K := B) (dep := dep) (monomial I (1 : B))
  simp only [ev, aeval_monomial, map_one, one_mul] at h ⊢
  exact h

theorem depIdentity_17 {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B]
    (x : Pt p ι B) (R : idealMvPowerSeries K dep) (I : ProjectiveVarietiesCondition dep) :
    (ev K dep (Pt.map (C : B →+* idealMvPowerSeries B dep) x + aevalIdentity p dep B) R).coeff I = ev K dep x (D p K I R) := by
  classical
  rw [aevalIdentity_10 (Pt.map C x) (aevalIdentity p dep B) R (s := insert I (isRelPrimeBind p dep K R).support)
    (Finset.subset_insert _ _), coeff_sum, Finset.sum_eq_single I]
  · simp [depIdentity_5, depEqMonomial, coeff_C_mul]
  · intro J _ hJImpl
    simp [depIdentity_5, depEqMonomial, coeff_C_mul, coeff_monomial, hJImpl]
  · exact fun h => absurd (Finset.mem_insert_self _ _) h

omit [Fact p.Prime] in
theorem univGt {ι : Type} {dep : ι → ℕ} {R : Type} [CommRing R] (Φ : WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries R dep)) {γ : ℤ}
    (l : ι) (m : ℕ) (h : ∀ v : elimInr dep, v.1.1 = l → X v ∈ Φ.F (γ * (p : ℤ) ^ v.1.2)) :
    WittVectorDegrees.AnalyticAtCondition Φ γ m (aevalIdentity p dep R l) := by
  intro j _
  by_cases hj : j < dep l
  · simpa [aevalIdentity, hj] using h ⟨(l, j), hj⟩ rfl
  · simp [aevalIdentity, hj]

omit [Fact p.Prime] in
theorem depMemFinsupp {ι S : Type} {n : ℕ} [CommRing S] [Algebra K S] (Φ : WittVectorDegrees.MulCompatibleAddSubgroups S)
    (hm : Monotone Φ.F) (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : Pt p ι S} {γ : ℤ}
    (hz : ∀ l, WittVectorDegrees.AnalyticAtCondition Φ γ (n - 1) (z l)) (a : ProjectiveVarietiesCondition fun _ : ι => n) :
    ev K _ z (monomial a (1 : K)) ∈ Φ.F (γ * Finsupp.weight (depInProof_2 p) a) := by
  refine Φ.mvPolynomialLeSupport hm hK (fun v => γ * depInProof_2 p v) _ _ _
    (fun v _ => hz v.1.1 v.1.2 (Nat.le_sub_one_of_lt v.2)) fun b hb => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  exact (Finset.sum_congr rfl fun _ _ => by ring).le

end evaluation

end ExplicitBounds.WittVectorMonotoneTheory

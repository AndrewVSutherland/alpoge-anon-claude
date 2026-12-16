module
public import P.EffectiveVojtaInequality.WittTaylorExpansion.IsPoint
public import P.AbcPolynomialMethod.DerivativeIdealElimination.GrpOver
public import P.AbcPolynomialMethod.DerivativeIdealElimination.NumberFieldEqOne
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction

@[expose] public section

noncomputable section
namespace Arithmetic.V.WittTaylorExpansion.ToAlgHomApplyCoeToAlgHomTheory
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier)

section weights

def depInProof_2 (p : ℕ) {ι : Type} {dep : ι → ℕ} (v : elimInr dep) : ℤ := (p : ℤ) ^ v.1.2

theorem finsuppIdentity_19 {σ : Type} (γ : ℤ) (w : σ → ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => γ * w v) a = γ * Finsupp.weight w a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable {p : ℕ} [Fact p.Prime]

theorem finsuppNonneg {ι : Type} {dep : ι → ℕ} (a : ProjectiveVarietiesCondition dep) :
    0 ≤ Finsupp.weight (depInProof_2 p) a := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonneg fun v _ => by simp only [depInProof_2, nsmul_eq_mul]; positivity

theorem oneLeFinsupp {ι : Type} {dep : ι → ℕ} {a : ProjectiveVarietiesCondition dep} (ha : a ≠ 0) :
    1 ≤ Finsupp.weight (depInProof_2 p) a := by
  obtain ⟨v, hmem⟩ := Finsupp.support_nonempty_iff.2 ha
  have hvImpl := Finsupp.mem_support_iff.1 hmem
  rw [Finsupp.weight_apply, Finsupp.sum]
  have hnn : ∀ w ∈ a.support, 0 ≤ a w • depInProof_2 p w := fun w _ => by
    simp only [depInProof_2, nsmul_eq_mul]; positivity
  refine le_trans ?_ (Finset.single_le_sum hnn hmem)
  simp only [depInProof_2, nsmul_eq_mul]
  have h1 : (1 : ℤ) ≤ a v := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hvImpl
  have h2 : (1 : ℤ) ≤ (p : ℤ) ^ v.1.2 := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  nlinarith

theorem powEqFinsupp {ι : Type} {n : ℕ} (hn : 0 < n) (a : ProjectiveVarietiesCondition fun _ : ι => n) :
    asIdealEqP p 1 a * (p : ℝ) ^ (n - 1) = (Finsupp.weight (depInProof_2 p) a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = p * p ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  induction a using Finsupp.induction_linear with
  | zero => simp [asIdealEqP]
  | add a b ha hb => rw [mLeAdd, add_mul, ha, hb, map_add, Int.cast_add]
  | single v k =>
    rw [asIdealEqP, Finsupp.weight_single, Finsupp.weight_single]
    simp only [Pi.one_apply, one_mul, natDegreeBound, depInProof_2, nsmul_eq_mul]
    push_cast
    rw [hpn, pow_succ]
    field_simp

theorem finsuppLePow {ι : Type} {n : ℕ} (hn : 0 < n) {a : ProjectiveVarietiesCondition fun _ : ι => n} {c : ℕ}
    (h : asIdealEqP p 1 a ≤ c) : Finsupp.weight (depInProof_2 p) a ≤ c * (p : ℤ) ^ (n - 1) := by
  have h1 := powEqFinsupp (p := p) hn a
  have hp : (0 : ℝ) ≤ (p : ℝ) ^ (n - 1) := by positivity
  have h2 : (Finsupp.weight (depInProof_2 p) a : ℝ) ≤ (c : ℝ) * (p : ℝ) ^ (n - 1) := by
    rw [← h1]; exact mul_le_mul_of_nonneg_right h hp
  exact_mod_cast h2

theorem cBound_3 {ι : Type} {n : ℕ} (hn : 0 < n) {a : ProjectiveVarietiesCondition fun _ : ι => n} {c : ℕ}
    (h : Finsupp.weight (depInProof_2 p) a ≤ c * (p : ℤ) ^ (n - 1)) : asIdealEqP p 1 a ≤ c := by
  have h1 := powEqFinsupp (p := p) hn a
  have hp : (0 : ℝ) < (p : ℝ) ^ (n - 1) := by have := (Fact.out : p.Prime).pos; positivity
  have h2 : (Finsupp.weight (depInProof_2 p) a : ℝ) ≤ (c : ℝ) * (p : ℝ) ^ (n - 1) := by exact_mod_cast h
  rw [← h1] at h2
  exact le_of_mul_le_mul_right h2 hp

theorem fMemSubmoduleDep {K : Type} [Field K] {ι : Type} {n : ℕ} (hn : 0 < n) {f : MatrixCoeffCarrier K n ι} {x : ℤ}
    {c : ℕ} (hf : f ∈ (WittVectorDegrees.mvPolynomialInProof_14 K (depInProof_2 p)).F x) (hx : x ≤ c * (p : ℤ) ^ (n - 1)) :
    f ∈ submoduleDep p _ K 1 c :=
  depIffSupport.2 fun a ha => cBound_3 hn ((WittVectorDegrees.mvPolynomialIffSupport.1 hf a ha).trans hx)

end weights

section mvPolynomialInProof_29
variable {σ τ : Type} (K : Type) [CommRing K] (wz : τ → ℤ) (ws : σ → ℤ)

def mvPolynomialInProof_29 : WittVectorDegrees.MulCompatibleAddSubgroups (MvPolynomial σ (MvPolynomial τ K)) where
  F x :=
    { carrier := {f | ∀ b, f.coeff b ∈ (WittVectorDegrees.mvPolynomialInProof_14 K wz).F (x - Finsupp.weight ws b)}
      zero_mem' := by
        intro b
        have h0 : (0 : MvPolynomial σ (MvPolynomial τ K)).coeff b = 0 := rfl
        rw [h0]
        exact zero_mem _
      add_mem' := by
        intro f g hf hg b
        rw [MvPolynomial.coeff_add]
        exact add_mem (hf b) (hg b)
      neg_mem' := by
        intro f hf b
        rw [coeff_neg]
        exact neg_mem (hf b) }
  one := by
    intro b
    classical
    rw [coeff_one]
    split_ifs with h
    · rw [← h, map_zero, sub_zero]
      exact (WittVectorDegrees.mvPolynomialInProof_14 K wz).one
    · exact zero_mem _
  mul := by
    intro x y f g hf hg b
    classical
    rw [coeff_mul]
    refine sum_mem fun c hc => ?_
    have e : x + y - Finsupp.weight ws b = (x - Finsupp.weight ws c.1) + (y - Finsupp.weight ws c.2) := by
      have hb : c.1 + c.2 = b := Finset.HasAntidiagonal.mem_antidiagonal.1 hc
      rw [← hb, map_add]
      ring
    rw [e]
    exact (WittVectorDegrees.mvPolynomialInProof_14 K wz).mul (hf c.1) (hg c.2)

variable {K wz ws}

theorem monotoneMvPolynomial_2 : Monotone (mvPolynomialInProof_29 K wz ws).F := by
  intro x y hxy f hf b
  exact WittVectorDegrees.monotoneMvPolynomial wz (sub_le_sub_right hxy _) (hf b)

theorem mvPolynomialMembership_4 {x : ℤ} {a : MvPolynomial τ K} (ha : a ∈ (WittVectorDegrees.mvPolynomialInProof_14 K wz).F x) :
    (C a : MvPolynomial σ (MvPolynomial τ K)) ∈ (mvPolynomialInProof_29 K wz ws).F x := by
  intro b
  classical
  rw [coeff_C]
  split_ifs with h
  · rw [← h, map_zero, sub_zero]
    exact ha
  · exact zero_mem _

theorem mvPolynomialMembership_3 (v : σ) : (X v : MvPolynomial σ (MvPolynomial τ K)) ∈ (mvPolynomialInProof_29 K wz ws).F (ws v) := by
  intro b
  classical
  rw [coeff_X']
  split_ifs with h
  · rw [← h, Finsupp.weight_single, one_smul, sub_self]
    exact (WittVectorDegrees.mvPolynomialInProof_14 K wz).one
  · exact zero_mem _

end mvPolynomialInProof_29

section taylor
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem depIdentity_5 {ι σ : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (x : Pt p ι B)
    (R : idealMvPowerSeries K dep) : ev K dep (Pt.map (C : B →+* MvPolynomial σ B) x) R = C (ev K dep x R) := by
  have h := subfieldIdentity (IsScalarTower.toAlgHom K B (MvPolynomial σ B)) x R
  rw [IsScalarTower.coe_toAlgHom, algebraMap_eq, IsScalarTower.toAlgHom_apply, algebraMap_eq] at h
  exact h.symm

theorem depEqMonomial {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (I : ProjectiveVarietiesCondition dep) :
    ev K dep (aevalIdentity p dep B) (monomial I (1 : K)) = monomial I 1 := by
  have h := depEqQ (p := p) (K := B) (dep := dep) (monomial I (1 : B))
  simp only [ev, aeval_monomial, map_one, one_mul] at h ⊢
  exact h

theorem depIdentity_17 {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (x : Pt p ι B)
    (R : idealMvPowerSeries K dep) (I : ProjectiveVarietiesCondition dep) :
    (ev K dep (Pt.map (C : B →+* idealMvPowerSeries B dep) x + aevalIdentity p dep B) R).coeff I = ev K dep x (D p K I R) := by
  classical
  rw [aevalIdentity_10 (Pt.map C x) (aevalIdentity p dep B) R (s := insert I (isRelPrimeBind p dep K R).support) (Finset.subset_insert _ _),
    coeff_sum, Finset.sum_eq_single I]
  · rw [depIdentity_5, depEqMonomial, coeff_C_mul, coeff_monomial, if_pos rfl, mul_one]
  · intro J _ hJImpl
    rw [depIdentity_5, depEqMonomial, coeff_C_mul, coeff_monomial, if_neg hJImpl, mul_zero]
  · intro h
    exact absurd (Finset.mem_insert_self _ _) h

theorem univGt {ι : Type} {dep : ι → ℕ} {R : Type} [CommRing R] (Φ : WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries R dep)) {γ : ℤ} (l : ι)
    (m : ℕ) (h : ∀ v : elimInr dep, v.1.1 = l → X v ∈ Φ.F (γ * (p : ℤ) ^ v.1.2)) :
    WittVectorDegrees.AnalyticAtCondition Φ γ m (aevalIdentity p dep R l) := by
  intro j _
  by_cases hj : j < dep l
  · have hc : (aevalIdentity p dep R l).coeff j = X ⟨(l, j), hj⟩ := by simp [aevalIdentity, hj]
    rw [hc]
    exact h ⟨(l, j), hj⟩ rfl
  · have hc : (aevalIdentity p dep R l).coeff j = 0 := by simp [aevalIdentity, hj]
    rw [hc]
    exact zero_mem _

theorem depMemFinsupp {ι S : Type} {n : ℕ} [CommRing S] [Algebra K S] (Φ : WittVectorDegrees.MulCompatibleAddSubgroups S) (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : Pt p ι S} {γ : ℤ} (hz : ∀ l, WittVectorDegrees.AnalyticAtCondition Φ γ (n - 1) (z l))
    (a : ProjectiveVarietiesCondition fun _ : ι => n) :
    ev K _ z (monomial a (1 : K)) ∈ Φ.F (γ * Finsupp.weight (depInProof_2 p) a) := by
  unfold ev
  refine Φ.mvPolynomialLeSupport hm hK (fun v => γ * depInProof_2 p v) _ _ _
    (fun v _ => hz v.1.1 v.1.2 (Nat.le_sub_one_of_lt v.2)) ?_
  intro b hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb), finsuppIdentity_19]

end taylor

end Arithmetic.V.WittTaylorExpansion.ToAlgHomApplyCoeToAlgHomTheory

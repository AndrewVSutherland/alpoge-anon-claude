import Mathlib
import P.AbcPolynomialMethod.CurveHouseBounds.DerivativeCondition

noncomputable section

namespace ExplicitBounds

open Polynomial

variable {R : Type} [CommRing R]

def NatDegreeCoeffCondition_5 (A T : ℕ) (u : R[X][X]) : Prop := u.natDegree ≤ A ∧ ∀ i, (u.coeff i).natDegree ≤ T

def finsuppEquivFunOnFinite (A T : ℕ) (k : Fin ((A + 1) * (T + 1))) : ℕ × ℕ :=
  ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2)

def arithmeticPolynomial (e : ℕ × ℕ) : R[X][X] := monomial e.1 (monomial e.2 1)

def filterRange (P : R[X][X]) (e : ℕ × ℕ) : R := (P.coeff e.1).coeff e.2

theorem filterRangeIdentity (P Q : R[X][X]) (e : ℕ × ℕ) :
    filterRange (P + Q) e = filterRange P e + filterRange Q e := by
  simp [filterRange]

theorem filterRangeIdentity_2 (P : R[X][X]) (e : ℕ × ℕ) : filterRange (-P) e = -filterRange P e := by
  simp [filterRange]

theorem filterRangeEqZero (e : ℕ × ℕ) : filterRange (0 : R[X][X]) e = 0 := by
  simp [filterRange]

theorem filterRangeIdentity_4 {ι : Type} (s : Finset ι) (f : ι → R[X][X]) (e : ℕ × ℕ) :
    filterRange (∑ i ∈ s, f i) e = ∑ i ∈ s, filterRange (f i) e := by
  simp [filterRange]

theorem filterRangeIdentity_3 (c : R) (P : R[X][X]) (e : ℕ × ℕ) :
    filterRange (C (C c) * P) e = c * filterRange P e := by
  simp [filterRange, coeff_C_mul]

theorem filterRangeIdentity_6 (e f : ℕ × ℕ) :
    filterRange (arithmeticPolynomial e : R[X][X]) f = if e = f then 1 else 0 := by
  obtain ⟨e₁, e₂⟩ := e
  obtain ⟨f₁, f₂⟩ := f
  by_cases h₁ : e₁ = f₁ <;> by_cases h₂ : e₂ = f₂ <;>
    simp [filterRange, arithmeticPolynomial, coeff_monomial, h₁, h₂]

theorem filterRangeIdentity_5 {K : Type} [CommRing K] (φ : R →+* K) (P : R[X][X]) (e : ℕ × ℕ) :
    filterRange (P.map (mapRingHom φ)) e = φ (filterRange P e) := by
  simp [filterRange, coeff_map]

theorem mapRingHomIdentity_13 {K : Type} [CommRing K] (φ : R →+* K) (e : ℕ × ℕ) :
    (arithmeticPolynomial e : R[X][X]).map (mapRingHom φ) = arithmeticPolynomial e := by
  simp [arithmeticPolynomial]

theorem injectiveInProof_127 (A T : ℕ) : Function.Injective (finsuppEquivFunOnFinite A T) := by
  intro k l h
  apply finProdFinEquiv.symm.injective
  simp only [finsuppEquivFunOnFinite, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

theorem nBound_15 {A T : ℕ} (k : Fin ((A + 1) * (T + 1))) :
    (finsuppEquivFunOnFinite A T k).1 ≤ A ∧ (finsuppEquivFunOnFinite A T k).2 ≤ T :=
  ⟨Nat.lt_succ_iff.mp (finProdFinEquiv.symm k).1.2,
    Nat.lt_succ_iff.mp (finProdFinEquiv.symm k).2.2⟩

theorem eIdentity_27 {A T : ℕ} {e : ℕ × ℕ} (h1 : e.1 ≤ A) (h2 : e.2 ≤ T) :
    ∃ k, finsuppEquivFunOnFinite A T k = e :=
  ⟨finProdFinEquiv (⟨e.1, Nat.lt_succ_of_le h1⟩, ⟨e.2, Nat.lt_succ_of_le h2⟩),
    by simp [finsuppEquivFunOnFinite]⟩

def explicitBounds_86 (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) : R[X][X] :=
  ∑ k, C (C (v k)) * arithmeticPolynomial (finsuppEquivFunOnFinite A T k)

theorem filterRangeEqSum_2 (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) (e : ℕ × ℕ) :
    filterRange (explicitBounds_86 A T v) e = ∑ k, if finsuppEquivFunOnFinite A T k = e then v k else 0 := by
  simp only [explicitBounds_86, filterRangeIdentity_4, filterRangeIdentity_3, filterRangeIdentity_6, mul_ite, mul_one,
    mul_zero]

theorem filterRangeIdentity_7 (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R)
    (k : Fin ((A + 1) * (T + 1))) :
    filterRange (explicitBounds_86 A T v) (finsuppEquivFunOnFinite A T k) = v k := by
  rw [filterRangeEqSum_2, Finset.sum_eq_single k]
  · simp
  · intro l _ hl
    simp [(injectiveInProof_127 A T).ne hl]
  · simp

theorem filterRangeEqZero_3 {A T : ℕ} (v : Fin ((A + 1) * (T + 1)) → R) {e : ℕ × ℕ}
    (h : ¬ (e.1 ≤ A ∧ e.2 ≤ T)) : filterRange (explicitBounds_86 A T v) e = 0 := by
  rw [filterRangeEqSum_2]
  refine Finset.sum_eq_zero fun k _ => ite_eq_right_iff.mpr fun hk => absurd ?_ h
  exact hk ▸ nBound_15 k

theorem iffFilterRange_2 {A T : ℕ} {P : R[X][X]} :
    NatDegreeCoeffCondition_5 A T P ↔ ∀ e : ℕ × ℕ, filterRange P e ≠ 0 → e.1 ≤ A ∧ e.2 ≤ T := by
  constructor
  · rintro ⟨h₁, h₂⟩ e he
    refine ⟨not_lt.mp fun h => he ?_, not_lt.mp fun h => he ?_⟩
    · simp [filterRange, coeff_eq_zero_of_natDegree_lt (h₁.trans_lt h)]
    · exact coeff_eq_zero_of_natDegree_lt ((h₂ e.1).trans_lt h)
  · intro h
    refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_,
      fun i => natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_⟩
    · ext j
      by_contra hc
      exact (h (i, j) hc).1.not_gt hi
    · by_contra hc
      exact (h (i, j) hc).2.not_gt hj

theorem explicitBounds_112 (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) :
    NatDegreeCoeffCondition_5 A T (explicitBounds_86 A T v) :=
  iffFilterRange_2.mpr fun _ he => by_contra fun h => he (filterRangeEqZero_3 v h)

theorem filterRangeEqP {A T : ℕ} {P : R[X][X]} (hP : NatDegreeCoeffCondition_5 A T P) :
    explicitBounds_86 A T (fun k => filterRange P (finsuppEquivFunOnFinite A T k)) = P := by
  ext i j
  change filterRange _ (i, j) = filterRange P (i, j)
  by_cases h : i ≤ A ∧ j ≤ T
  · obtain ⟨k, hk⟩ := eIdentity_27 (e := (i, j)) h.1 h.2
    rw [← hk, filterRangeIdentity_7]
  · rw [filterRangeEqZero_3 _ h]
    by_contra hc
    exact h (iffFilterRange_2.mp hP (i, j) (Ne.symm hc))

theorem pEqZero_15 {A T : ℕ} {P : R[X][X]} (hP : NatDegreeCoeffCondition_5 A T P)
    (h : ∀ k, filterRange P (finsuppEquivFunOnFinite A T k) = 0) : P = 0 := by
  rw [← filterRangeEqP hP]
  simp [h, explicitBounds_86]

theorem explicitBounds_80 {A T : ℕ} : NatDegreeCoeffCondition_5 A T (0 : R[X][X]) :=
  ⟨by simp, fun _ => by simp⟩

theorem leRflAbsurd (e : ℕ × ℕ) : NatDegreeCoeffCondition_5 e.1 e.2 (arithmeticPolynomial e : R[X][X]) := by
  refine iffFilterRange_2.mpr fun f hf => ?_
  rw [filterRangeIdentity_6] at hf
  split_ifs at hf with h
  · exact h ▸ ⟨le_rfl, le_rfl⟩
  · exact absurd rfl hf

theorem NatDegreeCoeffCondition_5.mono {A T A' T' : ℕ} {u : R[X][X]} (h : NatDegreeCoeffCondition_5 A T u) (hA : A ≤ A')
    (hT : T ≤ T') : NatDegreeCoeffCondition_5 A' T' u :=
  ⟨h.1.trans hA, fun i => (h.2 i).trans hT⟩

theorem NatDegreeCoeffCondition_5.polynomialNatAbs {A T : ℕ} {P : R[X][X]} (c : R) (hP : NatDegreeCoeffCondition_5 A T P) :
    NatDegreeCoeffCondition_5 A T (C (C c) * P) :=
  iffFilterRange_2.mpr fun e he =>
    iffFilterRange_2.mp hP e (right_ne_zero_of_mul (by rwa [filterRangeIdentity_3] at he))

theorem NatDegreeCoeffCondition_5.derivPowerSeries {A T : ℕ} {u : R[X][X]} (h : NatDegreeCoeffCondition_5 A T u) :
    NatDegreeCoeffCondition_5 A T (Polynomial.derivative u) := by
  refine ⟨(natDegree_derivative_le u).trans ((Nat.sub_le _ _).trans h.1), fun i => ?_⟩
  rw [coeff_derivative, ← C_eq_natCast, ← C_1, ← C_add]
  exact (natDegree_mul_C_le _ _).trans (h.2 _)

theorem NatDegreeCoeffCondition_5.supportMonomial_13 {A T : ℕ} {u : R[X][X]} (h : NatDegreeCoeffCondition_5 A T u) :
    NatDegreeCoeffCondition_5 A T (supportMonomial_13 u) := by
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_, fun i => ?_⟩
  · rw [supportMonomialEqDerivative, coeff_eq_zero_of_natDegree_lt (h.1.trans_lt hj), derivative_zero]
  · rw [supportMonomialEqDerivative]
    exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (h.2 i))

theorem NatDegreeCoeffCondition_5.add {A T : ℕ} {u v : R[X][X]} (hu : NatDegreeCoeffCondition_5 A T u) (hvImpl : NatDegreeCoeffCondition_5 A T v) :
    NatDegreeCoeffCondition_5 A T (u + v) := by
  refine ⟨natDegree_add_le_of_degree_le hu.1 hvImpl.1, fun i => ?_⟩
  rw [coeff_add]
  exact natDegree_add_le_of_degree_le (hu.2 i) (hvImpl.2 i)

theorem NatDegreeCoeffCondition_5.existsCharZeroIsAlgClosed {A T : ℕ} {u : R[X][X]} (hu : NatDegreeCoeffCondition_5 A T u) : NatDegreeCoeffCondition_5 A T (-u) :=
  ⟨(natDegree_neg u).trans_le hu.1, fun i => by rw [coeff_neg, natDegree_neg]; exact hu.2 i⟩

theorem NatDegreeCoeffCondition_5.intermediateFieldGt {A T : ℕ} {u v : R[X][X]} (hu : NatDegreeCoeffCondition_5 A T u) (hvImpl : NatDegreeCoeffCondition_5 A T v) :
    NatDegreeCoeffCondition_5 A T (u - v) := by
  rw [sub_eq_add_neg]
  exact hu.add hvImpl.existsCharZeroIsAlgClosed

theorem NatDegreeCoeffCondition_5.mul {A T A₂ T₂ : ℕ} {u v : R[X][X]} (hu : NatDegreeCoeffCondition_5 A T u)
    (hvImpl : NatDegreeCoeffCondition_5 A₂ T₂ v) : NatDegreeCoeffCondition_5 (A + A₂) (T + T₂) (u * v) := by
  refine ⟨natDegree_mul_le.trans (add_le_add hu.1 hvImpl.1), fun i => ?_⟩
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun _ _ =>
    natDegree_mul_le.trans (add_le_add (hu.2 _) (hvImpl.2 _))

def elimInProof_90 (A T A' T' : ℕ) (u w : R[X][X]) :
    Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R :=
  Fin.addCases (motive := fun _ => R) (fun k => filterRange u (finsuppEquivFunOnFinite A T k))
    (fun k => filterRange w (finsuppEquivFunOnFinite A' T' k))

def castAddInProof_3 (A T A' T' : ℕ) (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    R[X][X] :=
  explicitBounds_86 A T fun k => v (Fin.castAdd _ k)

def natAddInProof (A T A' T' : ℕ) (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    R[X][X] :=
  explicitBounds_86 A' T' fun k => v (Fin.natAdd _ k)

section
variable {A T A' T' : ℕ}

theorem castAddEqU {u : R[X][X]} (w : R[X][X]) (hu : NatDegreeCoeffCondition_5 A T u) :
    castAddInProof_3 A T A' T' (elimInProof_90 A T A' T' u w) = u := by
  simpa only [castAddInProof_3, elimInProof_90, Fin.addCases_left] using filterRangeEqP hu

theorem natAddEqW (u : R[X][X]) {w : R[X][X]} (hw : NatDegreeCoeffCondition_5 A' T' w) :
    natAddInProof A T A' T' (elimInProof_90 A T A' T' u w) = w := by
  simpa only [natAddInProof, elimInProof_90, Fin.addCases_right] using filterRangeEqP hw

theorem elimEqV (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    elimInProof_90 A T A' T' (castAddInProof_3 A T A' T' v) (natAddInProof A T A' T' v) = v := by
  funext c
  refine Fin.addCases (fun k => ?_) (fun k => ?_) c <;>
    simp [elimInProof_90, castAddInProof_3, natAddInProof, filterRangeIdentity_7]

theorem elimIdentity_52 (c : R) (u w : R[X][X]) :
    c • elimInProof_90 A T A' T' u w = elimInProof_90 A T A' T' (C (C c) * u) (C (C c) * w) := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [elimInProof_90, filterRangeIdentity_3]

theorem elimEqZero_4 : elimInProof_90 A T A' T' (0 : R[X][X]) 0 = 0 := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [elimInProof_90, filterRangeEqZero]

theorem uIdentity_20 {u w u' w' : R[X][X]} (hu : NatDegreeCoeffCondition_5 A T u) (hw : NatDegreeCoeffCondition_5 A' T' w)
    (hu' : NatDegreeCoeffCondition_5 A T u') (hw' : NatDegreeCoeffCondition_5 A' T' w')
    (h : elimInProof_90 A T A' T' u w = elimInProof_90 A T A' T' u' w') : u = u' ∧ w = w' :=
  ⟨by rw [← castAddEqU w hu, h, castAddEqU w' hu'],
    by rw [← natAddEqW u hw, h, natAddEqW u' hw']⟩

theorem castAddInProof_4 (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    NatDegreeCoeffCondition_5 A T (castAddInProof_3 A T A' T' v) :=
  explicitBounds_112 _ _ _

theorem natAddInProof_2 (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    NatDegreeCoeffCondition_5 A' T' (natAddInProof A T A' T' v) :=
  explicitBounds_112 _ _ _

end

end ExplicitBounds

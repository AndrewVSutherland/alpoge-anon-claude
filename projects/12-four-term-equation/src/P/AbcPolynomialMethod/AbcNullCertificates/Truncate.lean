import P.AbcPolynomialMethod.AbcNullCertificates.PrimeSubfieldCondition
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ElimInrDep
import P.NumberFieldHouses.IdealNormBounds.PolyCanonicalEmbedding

noncomputable section
namespace Arithmetic.A
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard

namespace MainPredTheory

section AnalyticAtCondition
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WittVectorDegrees.MulCompatibleAddSubgroups S} {m : ℕ}

theorem wittVector_34 (c : ℤ) : WittVectorDegrees.AnalyticAtCondition Φ 0 m ((c : WittVector p S)) := by
  induction c using Int.induction_on with
  | zero => rw [Int.cast_zero]; exact WittVectorDegrees.AnalyticAtCondition.aevalIff
  | succ i ih => push_cast; exact ih.add WittVectorDegrees.AnalyticAtCondition.ackMembership
  | pred i ih =>
    rw [Int.cast_sub, Int.cast_one, sub_eq_add_neg]
    exact ih.add WittVectorDegrees.AnalyticAtCondition.ackMembership.existsCharZeroIsAlgClosed

theorem cardMembership_6 {ι : Type} (t : Finset ι) {c : ι → WittVector p S} {γ : ι → ℤ}
    (h : ∀ i ∈ t, WittVectorDegrees.AnalyticAtCondition Φ (γ i) m (c i)) : WittVectorDegrees.AnalyticAtCondition Φ (∑ i ∈ t, γ i) m (∏ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact WittVectorDegrees.AnalyticAtCondition.ackMembership
  | insert i t mvPolynomialInProof_63 ih =>
    rw [Finset.prod_insert mvPolynomialInProof_63, Finset.sum_insert mvPolynomialInProof_63]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem totalDegreeAeval (hm : Monotone Φ.F) {σ : Type} {U : σ → WittVector p S} {e : ℤ} (he : 0 ≤ e)
    (hU : ∀ s, WittVectorDegrees.AnalyticAtCondition Φ e m (U s)) (f : MvPolynomial σ ℤ) :
    WittVectorDegrees.AnalyticAtCondition Φ (f.totalDegree * e) m (aeval U f) := by
  classical
  have hs : aeval U f = ∑ a ∈ f.support, aeval U (monomial a (f.coeff a)) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
  rw [hs]
  refine WittVectorDegrees.AnalyticAtCondition.mprInProof fun a ha => ?_
  rw [aeval_monomial]
  have h1 : WittVectorDegrees.AnalyticAtCondition Φ (∑ n ∈ a.support, ((a n : ℕ) : ℤ) * e) m (∏ n ∈ a.support, U n ^ a n) :=
    cardMembership_6 _ fun n _ => (hU n).pow (a n)
  have h2 := (wittVector_34 (Φ := Φ) (p := p) (m := m) (f.coeff a)).mul h1
  rw [zero_add] at h2
  have h3 : (∑ n ∈ a.support, ((a n : ℕ) : ℤ) * e) ≤ f.totalDegree * e := by
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ he
    have := le_totalDegree ha
    simp only [Finsupp.sum] at this
    exact_mod_cast this
  refine WittVectorDegrees.AnalyticAtCondition.mono hm ?_ h3
  simpa [algebraMap_int_eq, Finsupp.prod] using h2

omit [Fact p.Prime] in
theorem mvPolynomialIdentity_7 {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (g : σ → A)
    (f : MvPolynomial σ ℤ) : φ (aeval g f) = aeval (fun s => φ (g s)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [algebraMap_int_eq]
  | add f f' hf hf' => simp [hf, hf']
  | mul_X f s hf => simp [hf]
end AnalyticAtCondition

section MvPolynomialAevalCondition
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

def aevalIdentityAeval : Pt p (LtImpl r) (idealMvPowerSeries K (arithmeticInProof_2 r m)) := fun y => if y = LtImpl.aevalEqCoeff then aevalIdentity p (arithmeticInProof_2 r m) K LtImpl.aevalEqCoeff + aeval (aevalIdentity p (arithmeticInProof_2 r m) K) (mvPolynomialInProof_269 r)
    else if y = LtImpl.b0Impl then aevalIdentity p (arithmeticInProof_2 r m) K LtImpl.b0Impl + aeval (aevalIdentity p (arithmeticInProof_2 r m) K) (mvPolynomialInProof_246 r) else aevalIdentity p (arithmeticInProof_2 r m) K y
def wittVectorLow : Pt p (LtImpl r) (idealMvPowerSeries K (arithmeticInProof_2 r m)) := fun y => if y = LtImpl.aevalEqCoeff then aevalIdentity p (arithmeticInProof_2 r m) K LtImpl.aevalEqCoeff - aeval (aevalIdentity p (arithmeticInProof_2 r m) K) (mvPolynomialInProof_269 r)
    else if y = LtImpl.b0Impl then aevalIdentity p (arithmeticInProof_2 r m) K LtImpl.b0Impl - aeval (aevalIdentity p (arithmeticInProof_2 r m) K) (mvPolynomialInProof_246 r) else aevalIdentity p (arithmeticInProof_2 r m) K y

theorem mvPolynomialEq : isoLin p K r m = ev (p := p) K (arithmeticInProof_2 r m) (aevalIdentityAeval p K r m) := rfl
theorem mvPolynomialIdentity_663 : mvPolynomialInProof_72 p K r m = ev (p := p) K (arithmeticInProof_2 r m) (wittVectorLow p K r m) := rfl
end MvPolynomialAevalCondition

theorem mvPolynomialDistinct_3 (r : ℕ) : rel r 0 = X LtImpl.aevalEqCoeff - mvPolynomialInProof_269 r := rfl
theorem relEqSub_6 (r : ℕ) : rel r 1 = X LtImpl.b0Impl - mvPolynomialInProof_246 r := rfl

theorem aevalIdentity_432 {r : ℕ} {A : Type} [CommRing A] {f f' : LtImpl r → A}
    (h : ∀ y, y ≠ LtImpl.aevalEqCoeff → y ≠ LtImpl.b0Impl → f y = f' y) : aeval f (mvPolynomialInProof_269 r) = aeval f' (mvPolynomialInProof_269 r) ∧ aeval f (mvPolynomialInProof_246 r) = aeval f' (mvPolynomialInProof_246 r) := by
  have hu : ∀ v j, f (LtImpl.u v j) = f' (LtImpl.u v j) := fun v j => h _ (by simp) (by simp)
  have hq : ∀ i, f (LtImpl.q i) = f' (LtImpl.q i) := fun i => h _ (by simp) (by simp)
  have halImpl : f LtImpl.coeffGt = f' LtImpl.coeffGt := h _ (by simp) (by simp)
  have hbe : f LtImpl.eighthPowerDifference = f' LtImpl.eighthPowerDifference := h _ (by simp) (by simp)
  constructor <;> simp [mvPolynomialInProof_269, mvPolynomialInProof_246, finrankEqSubmodule, map_prod, hu, hq, halImpl, hbe]

end MainPredTheory


namespace MainPredTheory
section Main
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

def truncateInProof_5 (r : ℕ) : Finset (LtImpl r) := {LtImpl.aevalEqCoeff, LtImpl.b0Impl}
def truncateInProof_6 (r : ℕ) (l : LtImpl r) : ℕ := if l ∈ truncateInProof_5 r then 1 + 6 * r ^ 4 else 1
def truncateInProof_4 (r : ℕ) (l : LtImpl r) : ℕ := if l ∈ truncateInProof_5 r then 1 else 0

theorem truncateNe : (LtImpl.b0Impl : LtImpl r) ≠ LtImpl.aevalEqCoeff := by simp

theorem aevalIdentityIdentity_103 {y : LtImpl r} (ha : y ≠ LtImpl.aevalEqCoeff) (hb : y ≠ LtImpl.b0Impl) : wittVectorLow p K r m y = aevalIdentity p (arithmeticInProof_2 r m) K y := by
  simp [wittVectorLow, ha, hb]
theorem aevalIdentityIdentity_102 {y : LtImpl r} (ha : y ≠ LtImpl.aevalEqCoeff) (hb : y ≠ LtImpl.b0Impl) : aevalIdentityAeval p K r m y = aevalIdentity p (arithmeticInProof_2 r m) K y := by
  simp [aevalIdentityAeval, ha, hb]
theorem aevalIdentity_542 : wittVectorLow p K r m LtImpl.aevalEqCoeff = aeval (aevalIdentity p (arithmeticInProof_2 r m) K) (rel r 0) := by
  simp [wittVectorLow, mvPolynomialDistinct_3, map_sub]
theorem aevalIdentity_575 : wittVectorLow p K r m LtImpl.b0Impl = aeval (aevalIdentity p (arithmeticInProof_2 r m) K) (rel r 1) := by
  simp [wittVectorLow, relEqSub_6, map_sub, truncateNe]
theorem aevalIdentityIdentity_112 : aevalIdentityAeval p K r m LtImpl.aevalEqCoeff = aevalIdentity p (arithmeticInProof_2 r m) K LtImpl.aevalEqCoeff + aeval (aevalIdentity p (arithmeticInProof_2 r m) K) (mvPolynomialInProof_269 r) := by
  simp [aevalIdentityAeval]
theorem aevalIdentityIdentity_143 : aevalIdentityAeval p K r m LtImpl.b0Impl = aevalIdentity p (arithmeticInProof_2 r m) K LtImpl.b0Impl + aeval (aevalIdentity p (arithmeticInProof_2 r m) K) (mvPolynomialInProof_246 r) := by
  simp [aevalIdentityAeval, truncateNe]

theorem mvPolynomialEqQ_4 (Q : idealMvPowerSeries K (arithmeticInProof_2 r m)) : mvPolynomialInProof_72 p K r m (isoLin p K r m Q) = Q := by
  set φ : idealMvPowerSeries K (arithmeticInProof_2 r m) →+* idealMvPowerSeries K (arithmeticInProof_2 r m) := (mvPolynomialInProof_72 p K r m : idealMvPowerSeries K (arithmeticInProof_2 r m) →+* idealMvPowerSeries K (arithmeticInProof_2 r m)) with hφ
  set U := aevalIdentity p (arithmeticInProof_2 r m) K
  have hT : ∀ l, WittVector.truncate (m + 1) (WittVector.map φ (U l)) =
      WittVector.truncate (m + 1) (wittVectorLow p K r m l) := fun l => wittVectorIdentity_2 (K := K) (dep := arithmeticInProof_2 r m) (wittVectorLow p K r m) l
  have hR : ∀ R : MvPolynomial (LtImpl r) ℤ, aeval (wittVectorLow p K r m) R = aeval U R →
      WittVector.truncate (m + 1) (WittVector.map φ (aeval U R)) = WittVector.truncate (m + 1) (aeval U R) := by
    intro R toExtInProof_20
    rw [mvPolynomialIdentity_7 (WittVector.map φ) U R, mvPolynomialIdentity_7 (WittVector.truncate (m + 1)) _ R]
    simp only [hT]
    rw [← mvPolynomialIdentity_7 (WittVector.truncate (m + 1)) (wittVectorLow p K r m) R, toExtInProof_20]
  have hRLeA := (aevalIdentity_432 (f := wittVectorLow p K r m) (f' := U) fun y ha hb => aevalIdentityIdentity_103 ha hb)
  have h : ∀ l, WittVector.truncate (arithmeticInProof_2 r m l) (Pt.map φ (aevalIdentityAeval p K r m) l) =
      WittVector.truncate (arithmeticInProof_2 r m l) (U l) := by
    intro l
    show WittVector.truncate (m + 1) (WittVector.map φ (aevalIdentityAeval p K r m l)) = WittVector.truncate (m + 1) (U l)
    by_cases ha : l = LtImpl.aevalEqCoeff
    · subst ha
      rw [aevalIdentityIdentity_112, map_add, map_add, hR _ hRLeA.1, hT]
      rw [show wittVectorLow p K r m LtImpl.aevalEqCoeff = U LtImpl.aevalEqCoeff - aeval U (mvPolynomialInProof_269 r) by simp [wittVectorLow, U], map_sub, sub_add_cancel]
    by_cases hb : l = LtImpl.b0Impl
    · subst hb
      rw [aevalIdentityIdentity_143, map_add, map_add, hR _ hRLeA.2, hT]
      rw [show wittVectorLow p K r m LtImpl.b0Impl = U LtImpl.b0Impl - aeval U (mvPolynomialInProof_246 r) by simp [wittVectorLow, U, truncateNe], map_sub, sub_add_cancel]
    rw [aevalIdentityIdentity_102 ha hb, hT, aevalIdentityIdentity_103 ha hb]
  calc mvPolynomialInProof_72 p K r m (isoLin p K r m Q) = ev K (arithmeticInProof_2 r m) (Pt.map φ (aevalIdentityAeval p K r m)) Q := by
        rw [mvPolynomialEq]; exact subfieldIdentity _ _ _
    _ = ev K (arithmeticInProof_2 r m) U Q := by rw [evalIdentity_5 h]
    _ = Q := depEqQ Q

theorem mvPolynomialEqCoeff_42 (j : ℕ) (hj : j < m + 1) :
    mvPolynomialInProof_72 p K r m (X ⟨(LtImpl.aevalEqCoeff, j), hj⟩) = (aevalAevalIdentity p K r m 0).coeff j := by
  rw [mvPolynomialIdentity_663]
  refine (depEqCoeff (p := p) (K := K) (dep := arithmeticInProof_2 r m) (wittVectorLow p K r m) ⟨(LtImpl.aevalEqCoeff, j), hj⟩).trans ?_
  show (wittVectorLow p K r m LtImpl.aevalEqCoeff).coeff j = _
  rw [aevalIdentity_542]; rfl

theorem mvPolynomialEqCoeff_20 (j : ℕ) (hj : j < m + 1) :
    mvPolynomialInProof_72 p K r m (X ⟨(LtImpl.b0Impl, j), hj⟩) = (aevalAevalIdentity p K r m 1).coeff j := by
  rw [mvPolynomialIdentity_663]
  refine (depEqCoeff (p := p) (K := K) (dep := arithmeticInProof_2 r m) (wittVectorLow p K r m) ⟨(LtImpl.b0Impl, j), hj⟩).trans ?_
  show (wittVectorLow p K r m LtImpl.b0Impl).coeff j = _
  rw [aevalIdentity_575]; rfl

theorem mvPolynomialIdentity_363 (y : LtImpl r) (j : ℕ) (hj : j < m + 1) (ha : y ≠ LtImpl.aevalEqCoeff) (hb : y ≠ LtImpl.b0Impl) :
    mvPolynomialInProof_72 p K r m (X ⟨(y, j), hj⟩) = X ⟨(y, j), hj⟩ := by
  rw [mvPolynomialIdentity_663]
  refine (depEqCoeff (p := p) (K := K) (dep := arithmeticInProof_2 r m) (wittVectorLow p K r m) ⟨(y, j), hj⟩).trans ?_
  show (wittVectorLow p K r m y).coeff j = _
  rw [aevalIdentityIdentity_103 ha hb]
  exact ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.DepWittVectorTheory.aevalIdentityIdentity (p := p) (K := K) (dep := arithmeticInProof_2 r m) (l := y) hj

end Main
end MainPredTheory

namespace MainPredTheory
section TotalDegreeTopCondition
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem submoduleDepOut_2 {T : Finset (LtImpl r)} {g : LtImpl r → ℕ} {z : Pt p (LtImpl r) (idealMvPowerSeries K (arithmeticInProof_2 r m))}
    (hz : ∀ l, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (arithmeticInProof_2 r m) K (m + 1) T) (g l) m (z l))
    {A : idealMvPowerSeries K (arithmeticInProof_2 r m)} {γ : ℝ} (hA : A ∈ submoduleDep p (arithmeticInProof_2 r m) K (fun l => (g l : ℝ)) γ) :
    ev (p := p) K (arithmeticInProof_2 r m) z A ∈ submoduleDep p (arithmeticInProof_2 r m) K (valuationLtOne_2 T) γ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := depMembership_7 (Q := A) (depInProof_4 p (arithmeticInProof_2 r m) K (m + 1) T) SigDepTheory.monotoneDep SigDepTheory.algebraMapMemDep (z := z)
    (g := fun l => (g l : ℤ)) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj))
    (x := ⌊γ * (p : ℝ) ^ (m + 1) / p⌋) fun a ha => by
      have h2 := depIffSupport.1 hA a ha
      rw [depIdentity] at h2
      have e : ∑ l, (g l : ℝ) * ((mapDomainEqDegree p a l : ℝ) * p / (p : ℝ) ^ (arithmeticInProof_2 r m l)) =
          (∑ l, (g l : ℝ) * (mapDomainEqDegree p a l : ℝ)) * p / (p : ℝ) ^ (m + 1) := by
        rw [Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [arithmeticInProof_2]; ring
      rw [e, div_le_iff₀ (by positivity)] at h2
      rw [Int.le_floor, le_div_iff₀ hp]
      push_cast
      linarith
  have h3 := SigDepTheory.qMemSubmoduleDep_4 (fun _ => le_rfl) h1
  refine depIffSupport.2 fun a ha => (depIffSupport.1 h3 a ha).trans ?_
  rw [div_le_iff₀ (by positivity), ← le_div_iff₀ hp]
  exact Int.floor_le _

theorem univGt (T : Finset (LtImpl r)) (l : LtImpl r) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (arithmeticInProof_2 r m) K (m + 1) T) (if l ∈ T then 1 else 0) m (aevalIdentity p (arithmeticInProof_2 r m) K l) :=
  (depMembership_3 (p := p) (dep := arithmeticInProof_2 r m) (K := K) (n := m + 1) T l m).of_eqImpl (by split_ifs <;> simp)

theorem depUniv_4 (l : LtImpl r) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (arithmeticInProof_2 r m) K (m + 1) Finset.univ) 1 m (aevalIdentity p (arithmeticInProof_2 r m) K l) :=
  (univGt (p := p) (K := K) Finset.univ l).of_eqImpl (by simp)

theorem totalDegreeBound_61 (hr : 2 ≤ r) : (mvPolynomialInProof_269 r).totalDegree ≤ 6 * r ^ 4 ∧ (mvPolynomialInProof_246 r).totalDegree ≤ 6 * r ^ 4 := by
  have h1 : 1 ≤ 6 * r ^ 4 := by have : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega); omega
  have singleIdentity : mvPolynomialInProof_269 r = X LtImpl.aevalEqCoeff - rel r 0 := by rw [mvPolynomialDistinct_3]; ring
  have evalIdentity : mvPolynomialInProof_246 r = X LtImpl.b0Impl - rel r 1 := by rw [relEqSub_6]; ring
  constructor
  · rw [singleIdentity]; refine (totalDegree_sub _ _).trans (max_le ?_ (relInProof_5 hr 0).1); rw [totalDegree_X]; exact h1
  · rw [evalIdentity]; refine (totalDegree_sub _ _).trans (max_le ?_ (relInProof_5 hr 1).1); rw [totalDegree_X]; exact h1

theorem depUniv_7 (f : MvPolynomial (LtImpl r) ℤ) {c : ℕ} (hf : f.totalDegree ≤ c) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (arithmeticInProof_2 r m) K (m + 1) Finset.univ) (c : ℤ) m (aeval (aevalIdentity p (arithmeticInProof_2 r m) K) f) :=
  (totalDegreeAeval SigDepTheory.monotoneDep zero_le_one depUniv_4 f).mono SigDepTheory.monotoneDep
    (by rw [mul_one]; exact_mod_cast hf)

theorem mvPolynomialMemSubmoduleDep_8 (hr : 2 ≤ r) (x : ℝ) (Q : idealMvPowerSeries K (arithmeticInProof_2 r m)) (hQ : Q ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 x) :
    mvPolynomialInProof_72 p K r m Q ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (6 * r ^ 4 * x) := by
  have h1 : (1 : ℤ) ≤ ((6 * r ^ 4 : ℕ) : ℤ) := by
    have : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega); push_cast; zify at this; linarith
  have hz : ∀ l, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (arithmeticInProof_2 r m) K (m + 1) Finset.univ) ((6 * r ^ 4 : ℕ) : ℤ) m (wittVectorLow p K r m l) := by
    intro l
    by_cases ha : l = LtImpl.aevalEqCoeff
    · subst ha; rw [aevalIdentity_542]; exact depUniv_7 _ (relInProof_5 hr 0).1
    by_cases hb : l = LtImpl.b0Impl
    · subst hb; rw [aevalIdentity_575]; exact depUniv_7 _ (relInProof_5 hr 1).1
    rw [aevalIdentityIdentity_103 ha hb]
    exact (depUniv_4 l).mono SigDepTheory.monotoneDep h1
  have := SigDepTheory.depMemSubmoduleDep (fun _ => le_rfl) hz hQ
  rw [mvPolynomialIdentity_663]
  convert this using 2
  push_cast; ring

theorem natDegreeLeTotalDegree_3 (hr : 2 ≤ r) (x y : ℝ) (Q : idealMvPowerSeries K (arithmeticInProof_2 r m)) (hy : 0 ≤ y) (hx : Q ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 x)
    (hab : Q ∈ submoduleDep p (arithmeticInProof_2 r m) K (valuationLtOne_2 {LtImpl.aevalEqCoeff, LtImpl.b0Impl}) y) :
    isoLin p K r m Q ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (x + 6 * r ^ 4 * y) ∧
      isoLin p K r m Q ∈ submoduleDep p (arithmeticInProof_2 r m) K (valuationLtOne_2 {LtImpl.aevalEqCoeff, LtImpl.b0Impl}) y := by
  set U := aevalIdentity p (arithmeticInProof_2 r m) K
  obtain ⟨hRLeA, hRb⟩ := totalDegreeBound_61 hr
  have h6Impl : (0 : ℤ) ≤ 6 * (r : ℤ) ^ 4 := by positivity
  constructor
  · have hz : ∀ l, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (arithmeticInProof_2 r m) K (m + 1) Finset.univ) (truncateInProof_6 r l) m (aevalIdentityAeval p K r m l) := by
      intro l
      by_cases ha : l = LtImpl.aevalEqCoeff
      · subst ha
        have hg : ((truncateInProof_6 r LtImpl.aevalEqCoeff : ℕ) : ℤ) = 1 + 6 * r ^ 4 := by simp [truncateInProof_6, truncateInProof_5]
        rw [hg, aevalIdentityIdentity_112]
        refine ((depUniv_4 _).mono SigDepTheory.monotoneDep (by linarith)).add
          ((depUniv_7 (mvPolynomialInProof_269 r) hRLeA).mono SigDepTheory.monotoneDep (by push_cast; linarith))
      by_cases hb : l = LtImpl.b0Impl
      · subst hb
        have hg : ((truncateInProof_6 r LtImpl.b0Impl : ℕ) : ℤ) = 1 + 6 * r ^ 4 := by simp [truncateInProof_6, truncateInProof_5]
        rw [hg, aevalIdentityIdentity_143]
        refine ((depUniv_4 _).mono SigDepTheory.monotoneDep (by linarith)).add
          ((depUniv_7 (mvPolynomialInProof_246 r) hRb).mono SigDepTheory.monotoneDep (by push_cast; linarith))
      have hg : ((truncateInProof_6 r l : ℕ) : ℤ) = 1 := by simp [truncateInProof_6, truncateInProof_5, ha, hb]
      rw [hg, aevalIdentityIdentity_102 ha hb]
      exact depUniv_4 l
    have hA : Q ∈ submoduleDep p (arithmeticInProof_2 r m) K (fun l => ((truncateInProof_6 r l : ℕ) : ℝ)) (x + 6 * r ^ 4 * y) := by
      refine depIffSupport.2 fun a ha => ?_
      have h1 := depIffSupport.1 hx a ha
      have h2 := depIffSupport.1 hab a ha
      have e : asIdealEqP p (fun l => ((truncateInProof_6 r l : ℕ) : ℝ)) a = asIdealEqP p 1 a + 6 * (r : ℝ) ^ 4 * asIdealEqP p (valuationLtOne_2 {LtImpl.aevalEqCoeff, LtImpl.b0Impl}) a := by
        rw [depIdentity, depIdentity, depIdentity, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : l ∈ ({LtImpl.aevalEqCoeff, LtImpl.b0Impl} : Finset (LtImpl r)) <;> simp [truncateInProof_6, truncateInProof_5, valuationLtOne_2, hl] <;> ring
      rw [e]
      have : (0 : ℝ) ≤ 6 * (r : ℝ) ^ 4 := by positivity
      nlinarith
    have := submoduleDepOut_2 hz hA
    rw [SigDepTheory.univEqOne] at this
    rw [mvPolynomialEq]; exact this
  · set U' : LtImpl r → WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m)) := fun s => if s ∈ truncateInProof_5 r then 0 else U s
    have hU' : ∀ s, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (arithmeticInProof_2 r m) K (m + 1) (truncateInProof_5 r)) 0 m (U' s) := by
      intro s
      by_cases hs : s ∈ truncateInProof_5 r
      · simp only [U', if_pos hs]; exact WittVectorDegrees.AnalyticAtCondition.aevalIff
      · simp only [U', if_neg hs]; exact (univGt (truncateInProof_5 r) s).of_eqImpl (by simp [hs])
    have hcong : ∀ y, y ≠ LtImpl.aevalEqCoeff → y ≠ LtImpl.b0Impl → U y = U' y := fun y ha hb => by simp [U', truncateInProof_5, ha, hb]
    have h0 : ∀ R : MvPolynomial (LtImpl r) ℤ, aeval U R = aeval U' R →
        WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (arithmeticInProof_2 r m) K (m + 1) (truncateInProof_5 r)) 1 m (aeval U R) := by
      intro R hR
      rw [hR]
      exact (totalDegreeAeval SigDepTheory.monotoneDep le_rfl hU' R).mono SigDepTheory.monotoneDep (by simp)
    have hc := aevalIdentity_432 hcong
    have hz : ∀ l, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (arithmeticInProof_2 r m) K (m + 1) (truncateInProof_5 r)) (truncateInProof_4 r l) m (aevalIdentityAeval p K r m l) := by
      intro l
      by_cases ha : l = LtImpl.aevalEqCoeff
      · subst ha
        have hg : ((truncateInProof_4 r LtImpl.aevalEqCoeff : ℕ) : ℤ) = 1 := by simp [truncateInProof_4, truncateInProof_5]
        rw [hg, aevalIdentityIdentity_112]
        exact ((univGt (truncateInProof_5 r) _).of_eqImpl (by simp [truncateInProof_5])).add (h0 _ hc.1)
      by_cases hb : l = LtImpl.b0Impl
      · subst hb
        have hg : ((truncateInProof_4 r LtImpl.b0Impl : ℕ) : ℤ) = 1 := by simp [truncateInProof_4, truncateInProof_5]
        rw [hg, aevalIdentityIdentity_143]
        exact ((univGt (truncateInProof_5 r) _).of_eqImpl (by simp [truncateInProof_5])).add (h0 _ hc.2)
      rw [aevalIdentityIdentity_102 ha hb]
      exact (univGt (truncateInProof_5 r) l).of_eqImpl (by simp [truncateInProof_4])
    have hw : (fun l => ((truncateInProof_4 r l : ℕ) : ℝ)) = valuationLtOne_2 (truncateInProof_5 r) := by
      funext l; simp only [truncateInProof_4, valuationLtOne_2]; split_ifs <;> simp
    have := submoduleDepOut_2 hz (hw ▸ hab)
    rw [mvPolynomialEq]; exact this

end TotalDegreeTopCondition
end MainPredTheory

theorem truncateInProof_3 : PrimeMvPolynomialCondition_57 := by
  intro p _ r m hr
  refine ⟨fun Q => MainPredTheory.mvPolynomialEqQ_4 Q, fun j hj => ⟨MainPredTheory.mvPolynomialEqCoeff_42 j hj, MainPredTheory.mvPolynomialEqCoeff_20 j hj⟩,
    fun y j hj ha hb => MainPredTheory.mvPolynomialIdentity_363 y j hj ha hb, fun x Q _ hQ => MainPredTheory.mvPolynomialMemSubmoduleDep_8 hr x Q hQ,
    fun x y Q hy hx hab => MainPredTheory.natDegreeLeTotalDegree_3 hr x y Q hy hx hab⟩

end Arithmetic.A

import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.NcardConditionCondition
import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
import P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ElimInrDep
import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction

noncomputable section
namespace ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic

section General
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem mvPolynomialWittVector_9 {ι : Type} {dep : ι → ℕ} (Φ : WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries K dep))
    (hΦ : ∀ c : K, C c ∈ Φ.F 0) (m : ℕ)
    (c : WittVector p K) : WittVectorDegrees.AnalyticAtCondition Φ 0 m (WittVector.map (C : K →+* idealMvPowerSeries K dep) c) := fun j _ => by
  rw [WittVector.map_coeff, zero_mul]
  exact hΦ _

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem depSubfield (m : ℕ) (l : ι) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
        (aevalIdentity p (fun _ : ι => m + 1) K l) :=
  (depMembership_3 (p := p) (dep := fun _ : ι => m + 1) (K := K) Finset.univ l m).of_eqImpl (by simp)

private theorem pMemSubmoduleDep_2 {m : ℕ} {P : idealMvPowerSeries K fun _ : ι => m + 1} {x : ℤ} {γ : ℝ}
    (hP : P ∈ (depInProof_4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x)
    (hx : (x : ℝ) * p / (p : ℝ) ^ (m + 1) ≤ γ) :
    P ∈ submoduleDep p (fun _ : ι => m + 1) K 1 γ := by
  have h := SigDepTheory.qMemSubmoduleDep_4 (p := p) (fun _ => le_rfl) hP
  simp only [SigDepTheory.univEqOne] at h
  exact depIffSupport.2 fun a ha => (depIffSupport.1 h a ha).trans hx

private theorem pMemDep_7 {m l : ℕ} {P : idealMvPowerSeries K fun _ : ι => m + 1}
    (hP : P ∈ submoduleDep p (fun _ : ι => m + 1) K 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1))) :
    P ∈ (depInProof_4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F (1 * (p : ℤ) ^ l) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine WittVectorDegrees.mvPolynomialIffSupport.2 fun a ha => ?_
  rw [WittVectorDegrees.finsuppIdentity_2, one_mul]
  have h1 := finsuppEqPow (p := p) (dep := fun _ : ι => m + 1) (n := m + 1)
      (fun _ => le_rfl) Finset.univ a
  simp only [SigDepTheory.univEqOne] at h1
  have h2 : asIdealEqP p 1 a ≤ (p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1) := depIffSupport.1 hP a ha
  have h4 : (Finsupp.weight (depInProof_3 p (m + 1) Finset.univ) a : ℝ) * p ≤ (p : ℝ) ^ l * p := by
    rw [h1, ← pow_succ]
    calc asIdealEqP p 1 a * (p : ℝ) ^ (m + 1) ≤ (p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1) * (p :
          ℝ) ^ (m + 1) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (p : ℝ) ^ (l + 1) := div_mul_cancel₀ _ (by positivity)
  have h3 : (Finsupp.weight (depInProof_3 p (m + 1) Finset.univ) a : ℝ) ≤ (p : ℝ) ^ l :=
      le_of_mul_le_mul_right h4 hp
  exact_mod_cast h3

private theorem addMemSubmoduleDep_2 {ι' : Type} [Fintype ι'] [DecidableEq ι'] {m : ℕ}
    (z : Pt p ι (idealMvPowerSeries K fun _ : ι' => m + 1)) (c : ℕ)
    (hz : ∀ l, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : ι' => m + 1) K (m + 1) Finset.univ) (c : ℤ) m (z l))
    {Q : idealMvPowerSeries K fun _ : ι => m + 1} {γ : ℝ} (hQ : Q ∈ submoduleDep p (fun _ : ι => m + 1) K 1 γ) :
    ev K (fun _ : ι => m + 1) z Q ∈ submoduleDep p (fun _ : ι' => m + 1) K 1 (c * γ) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hmem : ev K (fun _ : ι => m + 1) z Q ∈
      (depInProof_4 p (fun _ : ι' => m + 1) K (m + 1) Finset.univ).F ((c : ℤ) * ⌊γ * (p : ℝ) ^ m⌋) := by
    show aeval (fun v : elimInr (fun _ : ι => m + 1) => (z v.1.1).coeff v.1.2) Q ∈ _
    refine WittVectorDegrees.MulCompatibleAddSubgroups.mvPolynomialLeSupport _ SigDepTheory.monotoneDep (fun c' => SigDepTheory.algebraMapMemDep c')
      (fun v : elimInr (fun _ : ι => m + 1) => (c : ℤ) * (depInProof_3 p (m + 1) Finset.univ v : ℤ)) _ _ Q
      (fun v _ => ?_) (fun a ha => ?_)
    · have h := hz v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
      have hw : (depInProof_3 p (m + 1) Finset.univ v : ℤ) = (p : ℤ) ^ v.1.2 := by simp [depInProof_3]
      rw [hw]
      exact h
    · have h1 := finsuppEqPow (p := p) (dep := fun _ : ι => m + 1) (n := m + 1)
          (fun _ => le_rfl) Finset.univ a
      simp only [SigDepTheory.univEqOne] at h1
      have h2 : asIdealEqP p 1 a ≤ γ := depIffSupport.1 hQ a ha
      have h3 : (Finsupp.weight (depInProof_3 p (m + 1) Finset.univ) a : ℝ) ≤ γ * (p : ℝ) ^ m := by
        have h4 : (Finsupp.weight (depInProof_3 p (m + 1) Finset.univ) a : ℝ) * p ≤ γ * (p : ℝ) ^ m * p := by
          rw [h1, mul_assoc, ← pow_succ]
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
        exact le_of_mul_le_mul_right h4 hp
      have h5 : (Finsupp.weight (depInProof_3 p (m + 1) Finset.univ) a : ℤ) ≤ ⌊γ * (p : ℝ) ^ m⌋ :=
        Int.le_floor.2 (by exact_mod_cast h3)
      have h6Impl : Finsupp.weight (fun v : elimInr (fun _ : ι => m + 1) =>
          (c : ℤ) * (depInProof_3 p (m + 1) Finset.univ v : ℤ)) a =
          (c : ℤ) * (Finsupp.weight (depInProof_3 p (m + 1) Finset.univ) a : ℤ) := by
        simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Nat.cast_sum, mul_left_comm]
      rw [h6Impl]
      exact mul_le_mul_of_nonneg_left h5 (by positivity)
  refine pMemSubmoduleDep_2 hmem ?_
  have hf := Int.floor_le (γ * (p : ℝ) ^ m)
  push_cast
  calc (c : ℝ) * ⌊γ * (p : ℝ) ^ m⌋ * p / (p : ℝ) ^ (m + 1) ≤
        c * (γ * (p : ℝ) ^ m) * p / (p : ℝ) ^ (m + 1) := by
        gcongr
    _ = c * γ := by field_simp; ring

private theorem monomialMemSubmoduleDep_3 {κ : Type} {dep : κ → ℕ} (b : ProjectiveVarietiesCondition dep) (x : K) :
    monomial b x ∈ submoduleDep p dep K 1 (asIdealEqP p 1 b) :=
  depIffSupport.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]

omit [Fintype ι] [DecidableEq ι] in
private theorem prodMemDep_3 {m : ℕ} {κ : Type} (s : Finset κ) (f : κ → idealMvPowerSeries K fun _ : ι => m + 1)
    (e : κ → ℕ)
    (g : κ → ℝ) (hf : ∀ k ∈ s, f k ^ e k ∈ submoduleDep p (fun _ : ι => m + 1) K 1 (g k)) :
    ∏ k ∈ s, f k ^ e k ∈ submoduleDep p (fun _ : ι => m + 1) K 1 (∑ k ∈ s, g k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    refine depIffSupport.2 fun a ha => ?_
    have ha' : a ∈ (monomial (0 : ProjectiveVarietiesCondition fun _ : ι => m + 1) (1 : K)).support := ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha')]
    exact le_of_eq (map_zero _)
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk]
    exact mulMemDep (hf k (Finset.mem_insert_self k s))
        (ih fun l hl => hf l (Finset.mem_insert_of_mem hl))
end General

section EtaleCoordinates
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]

private def bottomImpl (m : ℕ) (l : ι) : elimInr fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem aevalIdentityMemSubmoduleDep_3 (m : ℕ) (l : ι) (e : ℕ) :
    (aevalIdentity p (fun _ : ι => m + 1) K l).coeff 0 ^ e ∈
      submoduleDep p (fun _ : ι => m + 1) K 1 ((e : ℝ) * p / (p : ℝ) ^ (m + 1)) := by
  rw [show (aevalIdentity p (fun _ : ι => m + 1) K l).coeff 0 =
      X (bottomImpl m l) by simp [aevalIdentity, bottomImpl], X_pow_eq_monomial]
  refine depIffSupport.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), asIdealEqP, Finsupp.weight_single, nsmul_eq_mul]
  exact le_of_eq
      (by simp only [natDegreeBound, bottomImpl, Pi.one_apply, one_mul, zero_add, pow_one, mul_div_assoc])

private theorem depGtUniv_3 (r m : ℕ) (l : ι) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) (m : ℤ) m
      (wittVector_57 p r m (aevalIdentity p (fun _ : ι => m + 1) K l)) := by
  have hU := depSubfield (p := p) (K := K) m l
  have ht : WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
      (WittVector.teichmuller p ((aevalIdentity p (fun _ : ι => m + 1) K l).coeff 0)) :=
    WittVectorDegrees.AnalyticAtCondition.lamWittVector (by simpa using hU 0 (Nat.zero_le m))
  have hs : WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
      (aevalIdentity p (fun _ : ι => m + 1) K l - WittVector.teichmuller p
          ((aevalIdentity p (fun _ : ι => m + 1) K l).coeff 0)) := by
    rw [sub_eq_add_neg]
    exact hU.add ht.existsCharZeroIsAlgClosed
  refine WittVectorDegrees.AnalyticAtCondition.mprInProof fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hC : WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 0 m
      ((r.choose i : ℕ) : WittVector p (idealMvPowerSeries K fun _ : ι => m + 1)) := by
    rw [← map_natCast (WittVector.map (C : K →+* idealMvPowerSeries K fun _ : ι => m + 1))]
    exact mvPolynomialWittVector_9 _ (fun c => WittVectorDegrees.mvPolynomialMembership _ c) m _
  exact ((hC.mul (ht.pow (m - i))).mul (hs.pow i)).of_eqImpl (by rw [Nat.cast_sub hi']; ring)

private theorem aevalIdentityIdentity_131 [CharP K p] (hS : PrimeCharPCondition_101) {m r : ℕ} (hMLeR_2 : m ≤ r) (l : ι)
    (W : WittVector p (idealMvPowerSeries K fun _ : ι => m + 1)) {j : ℕ} (hj : j ≤ m) :
    (aevalIdentity p (fun _ : ι => m + 1) K l ^ r * W).coeff j =
      (aevalIdentity p (fun _ : ι => m + 1) K l).coeff 0 ^ ((r - m) * p ^ j) *
        (wittVector_57 p r m (aevalIdentity p (fun _ : ι => m + 1) K l) * W).coeff j := by
  have h := hS p (idealMvPowerSeries K fun _ : ι => m + 1) r m hMLeR_2 (aevalIdentity p (fun _ : ι => m + 1) K l)
  have ht := WittVectorDegrees.wittVectorIffCoeff.2 h
  have ht' : WittVector.truncate (m + 1) (aevalIdentity p (fun _ : ι => m + 1) K l ^ r * W) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p
          ((aevalIdentity p (fun _ : ι => m + 1) K l).coeff 0 ^ (r - m)) *
        (wittVector_57 p r m (aevalIdentity p (fun _ : ι => m + 1) K l) * W)) := by
    rw [map_pow (WittVector.teichmuller p), ← mul_assoc, map_mul, map_mul, ht]
  rw [WittVectorDegrees.wittVectorIffCoeff.1 ht' j hj, WittVectorDegrees.wittVectorEqCoeff, ← pow_mul]

private theorem aevalIdentityIdentity_133 [CharP K p] (hS : PrimeCharPCondition_101) {N m r : ℕ} (hMLeR_2 : m ≤ r)
    (u : Fin N → ι)
    (W : Pt p (Fin N) (idealMvPowerSeries K fun _ : ι => m + 1)) (a : ProjectiveVarietiesCondition fun _ : Fin N => m + 1) :
    ev K (fun _ : Fin N => m + 1) (fun k => aevalIdentity p (fun _ : ι => m + 1) K (u k) ^ r * W k)
        (monomial a 1) =
      (∏ k, (aevalIdentity p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ ((r - m) * mapDomainEqDegree p a k)) *
        ev K (fun _ : Fin N => m + 1)
          (fun k => wittVector_57 p r m (aevalIdentity p (fun _ : ι => m + 1) K (u k)) * W k)
              (monomial a 1) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [← C_apply, C_1, map_one, map_one, mul_one]
    refine (Finset.prod_eq_one fun k _ => ?_).symm
    rw [show mapDomainEqDegree p (0 : ProjectiveVarietiesCondition fun _ : Fin N => m + 1) k = 0 from map_zero _, mul_zero, pow_zero]
  | add a b ha hb =>
    have hm : (monomial (a + b) (1 : K) : idealMvPowerSeries K fun _ : Fin N => m + 1) =
        monomial a 1 * monomial b 1 := by
      rw [monomial_mul, one_mul]
    have htwImpl : ∀ k, mapDomainEqDegree p (a + b) k = mapDomainEqDegree p a k + mapDomainEqDegree p b k := fun k => map_add _ _ _
    have hprodImpl : ∏ k, (aevalIdentity p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ ((r - m) * mapDomainEqDegree p (a + b) k) =
        (∏ k, (aevalIdentity p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ ((r - m) * mapDomainEqDegree p a k)) *
          ∏ k, (aevalIdentity p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ ((r - m) * mapDomainEqDegree p b k) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ => by rw [htwImpl k, mul_add, pow_add]
    rw [hm, map_mul, map_mul, ha, hb, hprodImpl]
    ring
  | single v e =>
    have htwImpl : ∀ k, mapDomainEqDegree p (Finsupp.single v e) k = if v.1.1 = k then e * p ^ v.1.2 else 0 :=
        fun k => by
      rw [mapDomainEqDegree, Finsupp.weight_single, smul_eq_mul, mul_ite, mul_zero]
    rw [← X_pow_eq_monomial, map_pow, map_pow, depEqCoeff, depEqCoeff]
    try beta_reduce
    rw [aevalIdentityIdentity_131 p hS hMLeR_2 (u v.1.1) (W v.1.1) (Nat.le_of_lt_succ v.2),
      Finset.prod_eq_single v.1.1 (fun k _ hk => by
          rw [htwImpl, if_neg (Ne.symm hk), mul_zero, pow_zero])
        (fun h => absurd (Finset.mem_univ _) h), htwImpl, if_pos rfl, mul_pow, ← pow_mul,
      mul_assoc, mul_comm (p ^ v.1.2) e]

private theorem powBoundInProof_1322 {N m c : ℕ} {Q : idealMvPowerSeries K fun _ : Fin N => m + 1} (k : Fin N)
    (hQ : Q ∈ submoduleDep_3 p (fun _ : Fin N => m + 1) K (valuationLtOne_2 {k}) c) {a : ProjectiveVarietiesCondition fun _ : Fin N => m + 1}
    (ha : a ∈ Q.support) :
    p ^ m * c ≤ mapDomainEqDegree p a k := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h := depIffSupport_3.1 hQ a ha
  rw [depIdentity, Finset.sum_eq_single k (fun l _ hl => by simp [valuationLtOne_2, hl])
    (fun h => absurd (Finset.mem_univ k) h)] at h
  simp only [valuationLtOne_2, Finset.mem_singleton_self, ↓reduceIte, one_mul] at h
  have h2 : (c : ℝ) * (p : ℝ) ^ (m + 1) ≤ mapDomainEqDegree p a k * p := (le_div_iff₀ (by positivity)).1 h
  have h3 : (c : ℝ) * (p : ℝ) ^ m ≤ mapDomainEqDegree p a k :=
    le_of_mul_le_mul_right (by rw [mul_assoc, ← pow_succ]; exact h2) hp
  have h4 : ((p ^ m * c : ℕ) : ℝ) ≤ mapDomainEqDegree p a k := by push_cast; linarith
  exact_mod_cast h4
end EtaleCoordinates

theorem unfoldCastPos : NcardConditionCondition_9 := by
  unfold NcardConditionCondition_9 MatrixLinearIndependentCondition_3
  intro hS p _ K _ _ ι _ _ N m r c u W Q γ hMLeR_2 hW wittVector_131 hQc
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hcoefImpl : ∀ k, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ)
      ((m + 1 : ℕ) : ℤ) m
      (wittVector_57 p r m (aevalIdentity p (fun _ : ι => m + 1) K (u k)) * W k) := fun k =>
    ((depGtUniv_3 p r m (u k)).mul (fun l hl =>
        pMemDep_7 (hW k l (Nat.lt_succ_of_le hl)))).of_eqImpl
      (by push_cast; ring)
  refine ⟨∑ a ∈ Q.support, Q.coeff a • ((∏ k, (aevalIdentity p (fun _ : ι => m + 1) K (u k)).coeff 0 ^
      ((r - m) * (mapDomainEqDegree p a k - p ^ m * c))) * ev K (fun _ : Fin N => m + 1)
        (fun k => wittVector_57 p r m (aevalIdentity p (fun _ : ι => m + 1) K (u k)) * W k)
            (monomial a 1)), ?_, ?_⟩
  · refine Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ ?_
    have hdegImpl : asIdealEqP p 1 a ≤ γ := depIffSupport.1 wittVector_131 a ha
    have hd0Impl : 0 ≤ asIdealEqP p 1 a := degreeNonneg (fun _ => zero_le_one) a
    have hmem := mulMemDep
      (prodMemDep_3 Finset.univ (fun k => (aevalIdentity p (fun _ : ι => m + 1) K (u k)).coeff 0)
        (fun k => (r - m) * (mapDomainEqDegree p a k - p ^ m * c))
        (fun k => (((r - m) * (mapDomainEqDegree p a k - p ^ m * c) : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1))
        (fun k _ => aevalIdentityMemSubmoduleDep_3 p m (u k) _))
      (addMemSubmoduleDep_2 _ (m + 1) hcoefImpl (monomialMemSubmoduleDep_3 (p := p) a (1 : K)))
    have hsum : ∑ k, (((r - m) * (mapDomainEqDegree p a k - p ^ m * c) : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1) ≤
        ((r - m : ℕ) : ℝ) * asIdealEqP p 1 a := by
      rw [depIdentity]
      simp only [Pi.one_apply, one_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have h1 : (((r - m) * (mapDomainEqDegree p a k - p ^ m * c) : ℕ) : ℝ) ≤ ((r - m : ℕ) : ℝ) * mapDomainEqDegree p a k := by
        exact_mod_cast Nat.mul_le_mul_left (r - m) (Nat.sub_le _ _)
      calc (((r - m) * (mapDomainEqDegree p a k - p ^ m * c) : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)
          ≤ ((r - m : ℕ) : ℝ) * mapDomainEqDegree p a k * p / (p : ℝ) ^ (m + 1) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hp.le) (by positivity)
        _ = ((r - m : ℕ) : ℝ) * ((mapDomainEqDegree p a k : ℝ) * p / (p : ℝ) ^ (m + 1)) := by ring
    have hr : ((r - m : ℕ) : ℝ) = r - m := Nat.cast_sub hMLeR_2
    have h5 : ((r : ℝ) + 1) * asIdealEqP p 1 a ≤ ((r : ℝ) + 1) * γ :=
        mul_le_mul_of_nonneg_left hdegImpl (by positivity)
    refine depIffSupport.2 fun b hb => (depIffSupport.1 hmem b hb).trans ?_
    rw [hr] at hsum
    have hm1 : ((m + 1 : ℕ) : ℝ) = m + 1 := by push_cast; ring
    rw [hm1]
    nlinarith [hsum, h5, hd0Impl]
  · have hmono : ∀ a : ProjectiveVarietiesCondition fun _ : Fin N => m + 1,
        (monomial a (Q.coeff a) : idealMvPowerSeries K fun _ : Fin N => m + 1) =
        Q.coeff a • monomial a 1 := fun a => by rw [smul_monomial, smul_eq_mul, mul_one]
    conv_lhs => rw [Q.as_sum, map_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hmono, map_smul, mul_smul_comm, aevalIdentityIdentity_133 p hS hMLeR_2 u W a, ← mul_assoc,
        ← Finset.prod_mul_distrib]
    congr 2
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [show grpOver p (fun _ : ι => m + 1) K (X (u k)) =
        (aevalIdentity p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ p ^ m from by
      rw [grpOver, aeval_X, Nat.add_sub_cancel], ← pow_mul, ← pow_add]
    congr 1
    have hle := Nat.mul_le_mul_left (r - m) (powBoundInProof_1322 p k (hQc k) ha)
    rw [mul_tsub, show p ^ m * ((r - m) * c) = (r - m) * (p ^ m * c) by ring, Nat.add_sub_of_le hle]

end ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial

module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.PrimeCharPCondition
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.CharPElimination
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof

section Inverse
variable {p : ℕ} [Fact p.Prime]

theorem rangeEqPow_4 {A : Type*} [CommRing A] (t y : A) (n : ℕ) :
    (t + y) * ∑ i ∈ Finset.range n, (-1) ^ i * t ^ (n - 1 - i) * y ^ i = t ^ n - (-y) ^ n := by
  have h := geom_sum₂_mul (-y) t n
  have e : ∑ i ∈ Finset.range n, (-1) ^ i * t ^ (n - 1 - i) * y ^ i =
      ∑ i ∈ Finset.range n, (-y) ^ i * t ^ (n - 1 - i) :=
    Finset.sum_congr rfl fun i _ => by rw [neg_pow]; ring
  rw [e]
  linear_combination (-1 : A) * h

theorem wittVectorIdentity_45 {S : Type} [CommRing S] (n : ℕ) (D : WittVector p S) :
    D * wittVector_15 n D = WittVector.teichmuller p (D.coeff 0) ^ n -
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ n := by
  have h := rangeEqPow_4 (WittVector.teichmuller p (D.coeff 0))
    (D - WittVector.teichmuller p (D.coeff 0)) n
  have e : WittVector.teichmuller p (D.coeff 0) + (D - WittVector.teichmuller p (D.coeff 0)) = D := by abel
  rw [e] at h
  exact h

theorem wittVectorEqZero_8 {S : Type} [CommRing S] [CharP S p] (n : ℕ) (D : WittVector p S) {j : ℕ}
    (hj : j < n) : ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n).coeff j = 0 := by
  have h1 : WittVectorDegrees.ToIMulGeomSumTheory.Z 1 (-(D - WittVector.teichmuller p (D.coeff 0))) := by
    intro i hi
    obtain rfl : i = 0 := by omega
    show WittVector.constantCoeff (-(D - WittVector.teichmuller p (D.coeff 0))) = 0
    rw [map_neg, map_sub]
    show -(D.coeff 0 - (WittVector.teichmuller p (D.coeff 0)).coeff 0) = 0
    rw [WittVector.teichmuller_coeff_zero, sub_self, neg_zero]
  have hpowImpl : ∀ m : ℕ, WittVectorDegrees.ToIMulGeomSumTheory.Z m ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ m) := by
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih => rw [pow_succ]; exact WittVectorDegrees.ToIMulGeomSumTheory.Z.mul ih h1
  exact hpowImpl n j hj

theorem wittVectorIdentity_33 {S : Type} [CommRing S] [CharP S p] (n : ℕ) (D : WittVector p S) :
    WittVector.truncate n (D * wittVector_15 n D) =
      WittVector.truncate n (WittVector.teichmuller p (D.coeff 0) ^ n) := by
  have hz : WittVector.truncate n ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n) =
      WittVector.truncate n (0 : WittVector p S) :=
    DepWittVectorTheory.wittVectorIffCoeff.2 fun j hj => by
      rw [WittVector.zero_coeff]; exact wittVectorEqZero_8 n D hj
  rw [wittVectorIdentity_45, map_sub, hz, map_zero, sub_zero]

theorem wittVectorIdentity_43 {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (n : ℕ) (D : WittVector p S) :
    WittVector.map f (wittVector_15 n D) = wittVector_15 n (WittVector.map f D) := by
  simp only [wittVector_15, map_sum, map_mul, map_pow, map_sub, map_neg, map_one, WittVector.map_teichmuller,
    WittVector.map_coeff]

theorem wittVectorIdentity_105 {S : Type} [CommRing S] {m : ℕ} (hm : 0 < m) (n : ℕ) {D D' : WittVector p S}
    (h : WittVector.truncate m D = WittVector.truncate m D') :
    WittVector.truncate m (wittVector_15 n D) = WittVector.truncate m (wittVector_15 n D') := by
  have h0 : D.coeff 0 = D'.coeff 0 := DepWittVectorTheory.wittVectorIffCoeff.1 h 0 hm
  simp only [wittVector_15, map_sum, map_mul, map_pow, map_sub, map_neg, map_one, h, h0]

theorem wittVector_55 {S : Type} [CommRing S] {Φ : WittVectorDegrees.MulCompatibleAddSubgroups S} {m : ℕ} (n : ℕ) {D : WittVector p S}
    (hD : WittVectorDegrees.AnalyticAtCondition Φ 1 m D) : WittVectorDegrees.AnalyticAtCondition Φ ((n : ℤ) - 1) m (wittVector_15 n D) := by
  have h0 : D.coeff 0 ∈ Φ.F 1 := by simpa using hD 0 (Nat.zero_le _)
  have ht : WittVectorDegrees.AnalyticAtCondition Φ 1 m (WittVector.teichmuller p (D.coeff 0)) := WittVectorDegrees.AnalyticAtCondition.lamWittVector h0
  have hs : WittVectorDegrees.AnalyticAtCondition Φ 1 m (D - WittVector.teichmuller p (D.coeff 0)) := by
    rw [sub_eq_add_neg]; exact hD.add ht.existsCharZeroIsAlgClosed
  have hneg : WittVectorDegrees.AnalyticAtCondition Φ 0 m (-1 : WittVector p S) := (WittVectorDegrees.AnalyticAtCondition.ackMembership (Φ := Φ) (m := m)).existsCharZeroIsAlgClosed
  refine WittVectorDegrees.AnalyticAtCondition.mprInProof fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  exact (((hneg.pow i).mul (ht.pow (n - 1 - i))).mul (hs.pow i)).of_eqImpl (by omega)

end Inverse

section Grading
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

def elimInrDep_3 {ι : Type} (dep : ι → ℕ) (v : elimInr dep) : ℤ := (p : ℤ) ^ v.1.2

def depInProof_74 {ι : Type} (dep : ι → ℕ) : WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries K dep) where
  F γ := (weightedHomogeneousSubmodule K (elimInrDep_3 p dep) γ).toAddSubgroup
  one := show IsWeightedHomogeneous (elimInrDep_3 p dep) (1 : idealMvPowerSeries K dep) 0 from isWeightedHomogeneous_one K _
  mul := fun {_ _ _ _} ha hb => show IsWeightedHomogeneous _ _ _ from IsWeightedHomogeneous.mul ha hb

theorem depIffIsWeightedHomogeneous {ι : Type} (dep : ι → ℕ) {P : idealMvPowerSeries K dep} {γ : ℤ} :
    P ∈ (depInProof_74 p K dep).F γ ↔ IsWeightedHomogeneous (elimInrDep_3 p dep) P γ := Iff.rfl

theorem depMembership_32 {ι : Type} (dep : ι → ℕ) {γ : ℤ} (c : K) {P : idealMvPowerSeries K dep}
    (h : P ∈ (depInProof_74 p K dep).F γ) : c • P ∈ (depInProof_74 p K dep).F γ :=
  Submodule.smul_mem (weightedHomogeneousSubmodule K (elimInrDep_3 p dep) γ) c h

theorem finsuppEqDep_2 {ι : Type} {dep : ι → ℕ} (a : ProjectiveVarietiesCondition dep) :
    Finsupp.weight (elimInrDep_3 p dep) a = (depInProof_2 p a : ℤ) := by
  rw [depInProof_2, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [elimInrDep_3]

theorem depAevalIdentity {ι : Type} (dep : ι → ℕ) (l : ι) (m : ℕ) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_74 p K dep) 1 m (aevalIdentity p dep K l) := fun j _ => by
  by_cases h : j < dep l
  · rw [DepWittVectorTheory.aevalIdentityIdentity h, one_mul]
    exact (depIffIsWeightedHomogeneous p K dep).2 (isWeightedHomogeneous_X K _ _)
  · have h0 : (aevalIdentity p dep K l).coeff j = 0 := by simp [aevalIdentity, WittVector.coeff_mk, h]
    rw [h0]; exact zero_mem _

end Grading

section ConeClosedBallCondition
variable {S : Type} [CommRing S]

theorem powMemMul_2 (Φ : WittVectorDegrees.MulCompatibleAddSubgroups S) {x : S} {γ : ℤ} (hx : x ∈ Φ.F γ) (e : ℕ) : x ^ e ∈ Φ.F (e * γ) := by
  induction e with
  | zero => simpa using Φ.one
  | succ e ih =>
    rw [pow_succ]
    have h := Φ.mul ih hx
    rwa [show (e : ℤ) * γ + γ = ((e + 1 : ℕ) : ℤ) * γ by push_cast; ring] at h

theorem prodMemSum (Φ : WittVectorDegrees.MulCompatibleAddSubgroups S) {σ : Type*} (s : Finset σ) (f : σ → S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ i ∈ s, f i ∈ Φ.F (γ i)) : ∏ i ∈ s, f i ^ e i ∈ Φ.F (∑ i ∈ s, (e i : ℤ) * γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Φ.mul (powMemMul_2 Φ (h i (Finset.mem_insert_self _ _)) _)
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

end ConeClosedBallCondition

section MvPolynomialAlgebraicIndependent
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

theorem depMemFinsupp {κ : Type} {dep : κ → ℕ} {S : Type} [CommRing S] [Algebra K S] (Φ : WittVectorDegrees.MulCompatibleAddSubgroups S) {γ : ℤ}
    (z : Pt p κ S) (hz : ∀ l j, (z l).coeff j ∈ Φ.F (γ * (p : ℤ) ^ j)) (a : ProjectiveVarietiesCondition dep) :
    ev K dep z (monomial a 1) ∈ Φ.F (γ * depInProof_2 p a) := by
  have hprodImpl := prodMemSum Φ a.support (fun v : elimInr dep => (z v.1.1).coeff v.1.2) a
    (fun v => γ * (p : ℤ) ^ v.1.2) (fun v _ => hz _ _)
  have e : γ * (depInProof_2 p a : ℤ) = ∑ v ∈ a.support, (a v : ℤ) * (γ * (p : ℤ) ^ v.1.2) := by
    rw [depInProof_2, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [smul_eq_mul, Nat.cast_mul, Nat.cast_pow]; ring
  rw [e]
  show aeval (fun v : elimInr dep => (z v.1.1).coeff v.1.2) (monomial a 1) ∈ _
  rw [aeval_monomial, map_one, one_mul]
  exact hprodImpl

theorem depIdentity_32 {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S] (c : S)
    (y : Pt p ι S) (a : ProjectiveVarietiesCondition dep) :
    ev K dep (fun l => WittVector.teichmuller p c * y l) (monomial a 1) =
      c ^ depInProof_2 p a * ev K dep y (monomial a 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, WittVectorDegrees.wittVectorEqCoeff, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [depInProof_2, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← pow_mul, smul_eq_mul, mul_comm]

variable {n : ℕ}

theorem sumIdentity_14 {ι : Type} (a : ProjectiveVarietiesCondition fun _ : ι => n) :
    asIdealEqP p 1 a = (depInProof_2 p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  rw [asIdealEqP, depInProof_2, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [natDegreeBound, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring

theorem depLePow_9 {ι : Type} (hn : 0 < n) {a : ProjectiveVarietiesCondition fun _ : ι => n} {k : ℕ} (h : asIdealEqP p 1 a ≤ k) :
    depInProof_2 p a ≤ p ^ (n - 1) * k := by
  rw [sumIdentity_14] at h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp0 : (p : ℝ) ≠ 0 := hp.ne'
  simp only [Nat.add_sub_cancel]
  have e : (depInProof_2 p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) = (depInProof_2 p a : ℝ) / (p : ℝ) ^ m := by
    rw [pow_succ]; field_simp
  rw [e, div_le_iff₀ (by positivity)] at h
  exact_mod_cast (by linarith : (depInProof_2 p a : ℝ) ≤ (p : ℝ) ^ m * k)

theorem pMemSubmoduleDep_7 {ι : Type} {P : MatrixCoeffCarrier K n ι} {W : ℕ}
    (hP : P ∈ (depInProof_74 p K (fun _ : ι => n)).F (W : ℤ)) :
    P ∈ submoduleDep_2 p _ K 1 ((W : ℝ) * ((p : ℝ) / (p : ℝ) ^ n)) := by
  show P ∈ restrictSupport K {a | asIdealEqP p 1 a = _}
  rw [mem_restrictSupport_iff]
  intro a ha
  have hw : Finsupp.weight (elimInrDep_3 p _) a = (W : ℤ) := (depIffIsWeightedHomogeneous p K _).1 hP (mem_support_iff.1 ha)
  rw [finsuppEqDep_2] at hw
  have hW : depInProof_2 p a = W := by exact_mod_cast hw
  show asIdealEqP p 1 a = _
  rw [sumIdentity_14, hW]

theorem powEqMul_30 (hn : 0 < n) (k : ℕ) :
    ((n * (p ^ (n - 1) * k) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = ((n * k : ℕ) : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

end MvPolynomialAlgebraicIndependent

section Clear
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

theorem supportCoeffMemDep {ζ : Type} (k : ℕ) (R : MatrixCoeffCarrier K n ζ) (hn : 0 < n) (hR : R ∈ submoduleDep p _ K 1 k) :
    supportCoeff_11 p K n k R ∈ (depInProof_74 p K (fun _ : Option ζ => n)).F ((n * (p ^ (n - 1) * k) : ℕ) : ℤ) := by
  have hR' : R ∈ restrictSupport K {a | asIdealEqP p 1 a ≤ (k : ℝ)} := hR
  rw [mem_restrictSupport_iff] at hR'
  have hz : ∀ (w : ζ) (j : ℕ), (aevalIdentity p (fun _ : Option ζ => n) K (some w) *
      wittVector_15 n (aevalIdentity p (fun _ : Option ζ => n) K none)).coeff j ∈
        (depInProof_74 p K (fun _ : Option ζ => n)).F ((n : ℤ) * (p : ℤ) ^ j) := by
    intro w j
    have h := ((depAevalIdentity p K (fun _ : Option ζ => n) (some w) j).mul
      (wittVector_55 n (depAevalIdentity p K (fun _ : Option ζ => n) none j))) j le_rfl
    rwa [show (1 : ℤ) + ((n : ℤ) - 1) = n by ring] at h
  have h0 : (aevalIdentity p (fun _ : Option ζ => n) K none).coeff 0 ∈ (depInProof_74 p K (fun _ : Option ζ => n)).F 1 := by
    simpa using depAevalIdentity p K (fun _ : Option ζ => n) none 0 0 le_rfl
  refine AddSubgroup.sum_mem _ fun a ha => depMembership_32 p K _ _ ?_
  have hL : depInProof_2 p a ≤ p ^ (n - 1) * k := depLePow_9 p hn (hR' ha)
  have hm := depMemFinsupp p K (depInProof_74 p K (fun _ : Option ζ => n))
    (fun w => aevalIdentity p (fun _ : Option ζ => n) K (some w) * wittVector_15 n (aevalIdentity p (fun _ : Option ζ => n) K none)) hz a
  have h := (depInProof_74 p K (fun _ : Option ζ => n)).mul (powMemMul_2 _ h0 (n * (p ^ (n - 1) * k - depInProof_2 p a))) hm
  have e : ((n * (p ^ (n - 1) * k - depInProof_2 p a) : ℕ) : ℤ) * 1 + (n : ℤ) * (depInProof_2 p a : ℤ) =
      ((n * (p ^ (n - 1) * k) : ℕ) : ℤ) := by
    rw [mul_one, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.mul_add, Nat.sub_add_cancel hL]
  rwa [e] at h

theorem supportCoeffEqCoeff_6 {ζ : Type} (k : ℕ) (R : MatrixCoeffCarrier K n ζ) (hn : 0 < n) (hR : R ∈ submoduleDep p _ K 1 k)
    (S : Type) [CommRing S] [CharP S p] [Algebra K S] (x : Pt p (Option ζ) S) (y : Pt p ζ S)
    (hxy : ∀ w, x (some w) = x none * y w) :
    ev K _ x (supportCoeff_11 p K n k R) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R := by
  have hR' : R ∈ restrictSupport K {a | asIdealEqP p 1 a ≤ (k : ℝ)} := hR
  rw [mem_restrictSupport_iff] at hR'
  have hu : ∀ l, WittVector.truncate n (WittVector.map (ev K (fun _ : Option ζ => n) x : MatrixCoeffCarrier K n (Option ζ) →+* S)
      (aevalIdentity p (fun _ : Option ζ => n) K l)) = WittVector.truncate n (x l) := fun l =>
    wittVectorIdentity_2 (K := K) (dep := fun _ : Option ζ => n) x l
  have hd0Impl : ev K _ x ((aevalIdentity p (fun _ : Option ζ => n) K none).coeff 0) = (x none).coeff 0 := by
    have h := DepWittVectorTheory.wittVectorIffCoeff.1 (hu none) 0 hn
    simpa only [WittVector.map_coeff, AlgHom.coe_toRingHom, RingHom.coe_coe] using h
  have hz : ∀ w : ζ, WittVector.truncate n (Pt.map (ev K (fun _ : Option ζ => n) x : MatrixCoeffCarrier K n (Option ζ) →+* S)
      (fun w => aevalIdentity p (fun _ : Option ζ => n) K (some w) * wittVector_15 n (aevalIdentity p (fun _ : Option ζ => n) K none)) w) =
        WittVector.truncate n (WittVector.teichmuller p ((x none).coeff 0 ^ n) * y w) := by
    intro w
    show WittVector.truncate n (WittVector.map _ (_ * _)) = _
    rw [map_mul, wittVectorIdentity_43, map_mul, hu, wittVectorIdentity_105 hn n (hu none), ← map_mul, hxy,
      show x none * y w * wittVector_15 n (x none) = y w * (x none * wittVector_15 n (x none)) by ring, map_mul,
      wittVectorIdentity_33, ← map_mul, ← map_pow, mul_comm]
  have hmono : ∀ a : ProjectiveVarietiesCondition fun _ : ζ => n, ev K _ x (ev K _ (fun w => aevalIdentity p (fun _ : Option ζ => n) K (some w) *
      wittVector_15 n (aevalIdentity p (fun _ : Option ζ => n) K none)) (monomial a 1)) =
        (x none).coeff 0 ^ (n * depInProof_2 p a) * ev K _ y (monomial a 1) := by
    intro a
    rw [subfieldIdentity, evalIdentity_5 (z := Pt.map (ev K (fun _ : Option ζ => n) x : MatrixCoeffCarrier K n (Option ζ) →+* S) (fun w => aevalIdentity p (fun _ : Option ζ => n) K
      (some w) * wittVector_15 n (aevalIdentity p (fun _ : Option ζ => n) K none)))
      (z' := fun w => WittVector.teichmuller p ((x none).coeff 0 ^ n) * y w) hz,
      depIdentity_32, ← pow_mul]
  rw [supportCoeff_11, map_sum]
  conv_rhs => rw [R.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hL : depInProof_2 p a ≤ p ^ (n - 1) * k := depLePow_9 p hn (hR' ha)
  have e : n * (p ^ (n - 1) * k - depInProof_2 p a) + n * depInProof_2 p a = p ^ (n - 1) * (n * k) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hL]; ring
  rw [map_smul, map_mul, map_pow, hd0Impl, hmono a,
    show monomial a (R.coeff a) = R.coeff a • monomial a (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul, mul_smul_comm, ← mul_assoc, ← pow_add, e, ← pow_mul]

theorem supportCoeffNeZero {ζ : Type} (k : ℕ) (R : MatrixCoeffCarrier K n ζ) (hn : 0 < n) (hR : R ∈ submoduleDep p _ K 1 k) (h0 : R ≠ 0) :
    supportCoeff_11 p K n k R ≠ 0 := by
  intro hc
  letI : Algebra K (FractionRing (MatrixCoeffCarrier K n ζ)) :=
    ((algebraMap (MatrixCoeffCarrier K n ζ) (FractionRing (MatrixCoeffCarrier K n ζ))).comp (algebraMap K (MatrixCoeffCarrier K n ζ))).toAlgebra
  haveI : CharP (FractionRing (MatrixCoeffCarrier K n ζ)) p :=
    charP_of_injective_algebraMap (algebraMap K (FractionRing (MatrixCoeffCarrier K n ζ))).injective p
  let φ : MatrixCoeffCarrier K n ζ →ₐ[K] FractionRing (MatrixCoeffCarrier K n ζ) :=
    { algebraMap (MatrixCoeffCarrier K n ζ) (FractionRing (MatrixCoeffCarrier K n ζ)) with commutes' := fun _ => rfl }
  have h := supportCoeffEqCoeff_6 p K n k R hn hR (FractionRing (MatrixCoeffCarrier K n ζ))
    (fun o => o.elim 1 (Pt.map (φ : MatrixCoeffCarrier K n ζ →+* FractionRing (MatrixCoeffCarrier K n ζ)) (aevalIdentity p _ K)))
    (Pt.map (φ : MatrixCoeffCarrier K n ζ →+* FractionRing (MatrixCoeffCarrier K n ζ)) (aevalIdentity p _ K)) (fun w => (one_mul _).symm)
  rw [hc, map_zero, ← subfieldIdentity, depEqQ] at h
  simp only [Option.elim, WittVector.one_coeff_zero, one_pow, one_mul] at h
  have h' : algebraMap (MatrixCoeffCarrier K n ζ) (FractionRing (MatrixCoeffCarrier K n ζ)) R =
      algebraMap (MatrixCoeffCarrier K n ζ) (FractionRing (MatrixCoeffCarrier K n ζ)) 0 := by
    rw [map_zero]; exact h.symm
  exact h0 (IsFractionRing.injective _ _ h')

end Clear

theorem clear : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), Arithmetic.WittVectorMethod.RationalPointInProof.AvoidsCenters p K n := by
  intro p _ K _ _ n
  unfold Arithmetic.WittVectorMethod.RationalPointInProof.AvoidsCenters
  intro ζ _ k R hn hR
  refine ⟨supportCoeff_11 p K n k R, ?_, supportCoeffNeZero p K n k R hn hR, ?_⟩
  · have h := pMemSubmoduleDep_7 p K (supportCoeffMemDep p K n k R hn hR)
    rwa [powEqMul_30 p hn] at h
  · intro S _ _ x y _ hxy
    haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
    exact supportCoeffEqCoeff_6 p K n k R hn hR S x y hxy

end Arithmetic.WittVectorMethod.CharPElimination

import P.AbcPolynomialMethod.WittCoordinatePolynomials.PrimeCharPCondition
import P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero
import P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep
import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction2

open scoped BigOperators
noncomputable section

namespace ExplicitBounds.WittVectorCharPTheory

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section Grading

variable (p : ℕ) (K : Type) [Field K]

private def finsuppSingle_32 {ι : Type} (dep : ι → ℕ) (v : elimInr dep) : ℤ := (p : ℤ) ^ v.1.2

private def depInProof_74 {ι : Type} (dep : ι → ℕ) : WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries K dep) where
  F γ := (weightedHomogeneousSubmodule K (finsuppSingle_32 p dep) γ).toAddSubgroup
  one := isWeightedHomogeneous_one K _
  mul ha hb := IsWeightedHomogeneous.mul ha hb

private theorem finsuppEqDep_4 {ι : Type} {dep : ι → ℕ} (a : ProjectiveVarietiesCondition dep) :
    Finsupp.weight (finsuppSingle_32 p dep) a = (depInProof_2 p a : ℤ) := by
  simp [depInProof_2, Finsupp.weight_apply, Finsupp.sum, finsuppSingle_32]

private theorem depAevalIdentity {ι : Type} (dep : ι → ℕ) (l : ι) (m : ℕ) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_74 p K dep) 1 m (aevalIdentity p dep K l) := fun j _ => by
  by_cases h : j < dep l
  · rw [DepWittVectorTheory.aevalIdentityIdentity h, one_mul]
    exact isWeightedHomogeneous_X K _ _
  · have h0 : (aevalIdentity p dep K l).coeff j = 0 := by simp [aevalIdentity, WittVector.coeff_mk, h]
    rw [h0]; exact zero_mem _

end Grading

section ConeClosedBallCondition

variable {S : Type} [CommRing S]

private theorem powMemMul_7 (Φ : WittVectorDegrees.MulCompatibleAddSubgroups S) {x : S} {γ : ℤ} (hx : x ∈ Φ.F γ) (e : ℕ) :
    x ^ e ∈ Φ.F (e * γ) := by
  induction e with
  | zero => simpa using Φ.one
  | succ e ih => simpa [pow_succ, add_mul] using Φ.mul ih hx

private theorem prodMemSum_2 (Φ : WittVectorDegrees.MulCompatibleAddSubgroups S) {σ : Type*} (s : Finset σ) (f : σ → S)
    (e : σ → ℕ) (γ : σ → ℤ) (h : ∀ i ∈ s, f i ∈ Φ.F (γ i)) :
    ∏ i ∈ s, f i ^ e i ∈ Φ.F (∑ i ∈ s, (e i : ℤ) * γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Φ.mul (powMemMul_7 Φ (h i (Finset.mem_insert_self _ _)) _)
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

end ConeClosedBallCondition

section MvPolynomialAlgebraicIndependent

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

omit [Fact p.Prime] in
private theorem depMemFinsupp {κ : Type} {dep : κ → ℕ} {S : Type} [CommRing S] [Algebra K S]
    (Φ : WittVectorDegrees.MulCompatibleAddSubgroups S) {γ : ℤ} (z : Pt p κ S) (hz : ∀ l j, (z l).coeff j ∈ Φ.F (γ * (p : ℤ) ^ j))
    (a : ProjectiveVarietiesCondition dep) : ev K dep z (monomial a 1) ∈ Φ.F (γ * depInProof_2 p a) := by
  have e : γ * (depInProof_2 p a : ℤ) = ∑ v ∈ a.support, (a v : ℤ) * (γ * (p : ℤ) ^ v.1.2) := by
    simp only [depInProof_2, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.mul_sum,
      smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  change aeval (fun v : elimInr dep => (z v.1.1).coeff v.1.2) (monomial a 1) ∈ _
  rw [aeval_monomial, map_one, one_mul]
  exact prodMemSum_2 Φ a.support _ a _ fun v _ => hz _ _

private theorem depIdentity_32 {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S]
    [Algebra K S] (c : S) (y : Pt p ι S) (a : ProjectiveVarietiesCondition dep) :
    ev K dep (fun l => WittVector.teichmuller p c * y l) (monomial a 1) =
      c ^ depInProof_2 p a * ev K dep y (monomial a 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, WittVectorDegrees.wittVectorEqCoeff, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [depInProof_2, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun v _ => by rw [← pow_mul, smul_eq_mul, mul_comm]

variable {n : ℕ}

private theorem pMemSubmoduleDep_10 {ι : Type} {P : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι} {W : ℕ}
    (hP : P ∈ (depInProof_74 p K fun _ : ι => n).F (W : ℤ)) :
    P ∈ submoduleDep_2 p _ K 1 ((W : ℝ) * ((p : ℝ) / (p : ℝ) ^ n)) := by
  change P ∈ restrictSupport K _
  rw [mem_restrictSupport_iff]
  intro a ha
  have hw : Finsupp.weight (finsuppSingle_32 p _) a = (W : ℤ) := hP (mem_support_iff.1 ha)
  rw [finsuppEqDep_4] at hw
  change asIdealEqP p 1 a = _
  rw [powIdentity_39, show depInProof_2 p a = W by exact_mod_cast hw]

end MvPolynomialAlgebraicIndependent

section Clear

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

omit [CharP K p] in
private theorem supportCoeffMemDep_2 {ζ : Type} (k : ℕ) (R : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n
    ζ) (hn : 0 < n)
    (hR : R ∈ submoduleDep p _ K 1 k) : supportCoeff_9 p K n k R ∈
      (depInProof_74 p K fun _ : Option ζ => n).F ((n * (p ^ (n - 1) * k) : ℕ) : ℤ) := by
  have hR' : ∀ a ∈ R.support, asIdealEqP p 1 a ≤ k := fun a ha =>
    (mem_restrictSupport_iff K).1 (show R ∈ restrictSupport K {a | asIdealEqP p 1 a ≤ (k : ℝ)} from hR) ha
  set Φ := depInProof_74 p K fun _ : Option ζ => n
  set u := aevalIdentity p (fun _ : Option ζ => n) K
  have hz : ∀ (w : ζ) (j : ℕ), (u (some w) * wittVector_45 n (u none)).coeff j ∈
      Φ.F ((n : ℤ) * (p : ℤ) ^ j) := fun w j => by
    simpa using ((depAevalIdentity p K _ (some w) j).mul (wittVector_66 n (depAevalIdentity p K _ none j))) j
      le_rfl
  have h0 : (u none).coeff 0 ∈ Φ.F 1 := by simpa using depAevalIdentity p K _ none 0 0 le_rfl
  refine AddSubgroup.sum_mem _ fun a ha => Submodule.smul_mem (weightedHomogeneousSubmodule K _ _)
    _ ?_
  have hL := depLePow_2 hn (hR' a ha)
  have h := Φ.mul (powMemMul_7 Φ h0 (n * (p ^ (n - 1) * k - depInProof_2 p a)))
    (depMemFinsupp p K Φ (fun w => u (some w) * wittVector_45 n (u none)) hz a)
  have e : ((n * (p ^ (n - 1) * k - depInProof_2 p a) : ℕ) : ℤ) * 1 + n * (depInProof_2 p a : ℤ) =
      ((n * (p ^ (n - 1) * k) : ℕ) : ℤ) := by
    rw [mul_one, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.mul_add, Nat.sub_add_cancel hL]
  rwa [e] at h

omit [CharP K p] in
private theorem supportCoeffEqCoeff_9 {ζ : Type} (k : ℕ) (R : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ζ) (hn : 0 <
    n)
    (hR : R ∈ submoduleDep p _ K 1 k) (S : Type) [CommRing S] [CharP S p] [Algebra K S]
    (x : Pt p (Option ζ) S) (y : Pt p ζ S) (hxy : ∀ w, x (some w) = x none * y w) :
    ev K _ x (supportCoeff_9 p K n k R) =
      ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R := by
  have hR' : ∀ a ∈ R.support, asIdealEqP p 1 a ≤ k := fun a ha =>
    (mem_restrictSupport_iff K).1 (show R ∈ restrictSupport K {a | asIdealEqP p 1 a ≤ (k : ℝ)} from hR) ha
  let φ : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n (Option ζ) →+* S := ev K (fun _ : Option ζ => n) x
  have hu : ∀ l, WittVector.truncate n (WittVector.map φ (aevalIdentity p (fun _ : Option ζ => n) K l)) =
      WittVector.truncate n (x l) :=
    fun l => wittVectorIdentity_2 (K := K) (dep := fun _ : Option ζ => n) x l
  have hd0Impl : ev K _ x ((aevalIdentity p (fun _ : Option ζ => n) K none).coeff 0) = (x none).coeff 0 := by
    simpa [φ] using DepWittVectorTheory.wittVectorIffCoeff.1 (hu none) 0 hn
  have hz : ∀ w, WittVector.truncate n (Pt.map φ
      (fun w => aevalIdentity p (fun _ : Option ζ => n) K (some w) *
        wittVector_45 n (aevalIdentity p (fun _ : Option ζ => n) K none)) w) =
        WittVector.truncate n (WittVector.teichmuller p ((x none).coeff 0 ^ n) * y w) := by
    intro w
    change WittVector.truncate n (WittVector.map _ (_ * _)) = _
    rw [map_mul, wittVectorIdentity_81, map_mul, hu, wittVectorIdentity_106 hn n (hu none),
      ← map_mul, hxy, show x none * y w * wittVector_45 n (x none) =
        y w * (x none * wittVector_45 n (x none)) by ring, map_mul,
      wittVectorIdentity_61, ← map_mul, ← map_pow, mul_comm]
  rw [supportCoeff_9, map_sum]
  conv_rhs => rw [R.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have e : n * (p ^ (n - 1) * k - depInProof_2 p a) + n * depInProof_2 p a =
      p ^ (n - 1) * (n * k) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (depLePow_2 hn (hR' a ha))]; ring
  rw [map_smul, map_mul, map_pow, hd0Impl, subfieldIdentity, evalIdentity_5 hz, depIdentity_32, ← pow_mul,
    ← mul_assoc, ← pow_add, e, pow_mul, show monomial a (R.coeff a) =
      R.coeff a • monomial a (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one], map_smul,
    mul_smul_comm]

private theorem supportCoeffNeZero_2 {ζ : Type} (k : ℕ) (R : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ζ) (hn :
    0 < n)
    (hR : R ∈ submoduleDep p _ K 1 k) (h0 : R ≠ 0) : supportCoeff_9 p K n k R ≠ 0 := by
  intro hc
  set F := FractionRing (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ζ)
  let : Algebra K F := ((algebraMap (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ζ) F).comp (algebraMap K
      (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ζ))).toAlgebra
  have : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  let φ : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ζ →ₐ[K] F := { algebraMap (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ζ) F with
      commutes' := fun _ => rfl }
  have h := supportCoeffEqCoeff_9 p K n k R hn hR F
    (fun o => o.elim 1 (Pt.map (φ : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ζ →+* F) (aevalIdentity p _ K)))
    (Pt.map (φ : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ζ →+* F) (aevalIdentity p _ K)) fun w => (one_mul _).symm
  rw [hc, map_zero, ← subfieldIdentity, depEqQ] at h
  simp only [Option.elim, WittVector.one_coeff_zero, one_pow, one_mul] at h
  exact h0 (IsFractionRing.injective (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ζ) F
      (by rw [map_zero]; exact h.symm))

end Clear

theorem clear (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) :
    SharpInequalityReduction.MvPolynomialSpecialiseCondition p K n := by
  intro ζ _ k R hn hR
  refine ⟨supportCoeff_9 p K n k R, ?_, supportCoeffNeZero_2 p K n k R hn hR, ?_⟩
  · have h := pMemSubmoduleDep_10 p K (supportCoeffMemDep_2 p K n k R hn hR)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    convert h using 2
    push_cast
    field_simp
    ring
  · intro S _ _ x y _ hxy
    have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
    exact supportCoeffEqCoeff_9 p K n k R hn hR S x y hxy

end ExplicitBounds.WittVectorCharPTheory

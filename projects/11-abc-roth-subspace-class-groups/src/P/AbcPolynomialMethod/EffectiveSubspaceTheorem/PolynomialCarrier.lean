import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.PrimeCharPCondition2
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.FinsuppWeight
import P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero
import P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep
import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

def finsuppWeight_19 (p : ℕ) {ι : Type} {dep : ι → ℕ} (s : ι → ℕ) (a : ProjectiveVarietiesCondition dep) : ℕ :=
  Finsupp.weight (fun v : elimInr dep => s v.1.1 * p ^ v.1.2) a

abbrev PolynomialCarrier (K : Type) [Field K] (m N : ℕ) : Type := Polynomial (idealMvPowerSeries K fun _ : Fin N => m + 1)

abbrev PolynomialCarrierCarrier (K : Type) [Field K] (m N : ℕ) : Type := idealMvPowerSeries (PolynomialCarrier K m N) fun _ : Fin N => m + 1

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

def polynomialCarrier (m N : ℕ) (j : Fin N) : Pt p (Fin N) (PolynomialCarrier K m N) := fun l =>
  WittVector.teichmuller p (Polynomial.X : PolynomialCarrier K m N) ^ (Pi.single j 1 : Fin N → ℕ) l *
    Pt.map ((Polynomial.CAlgHom : (idealMvPowerSeries K fun _ : Fin N => m + 1) →ₐ[K] PolynomialCarrier K m N) :
      (idealMvPowerSeries K fun _ : Fin N => m + 1) →+* PolynomialCarrier K m N) (aevalIdentity p (fun _ : Fin N => m + 1) K) l

theorem depEqFinsuppWeight_2 {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra
    K B]
    (τ : B) (s : ι → ℕ) (V : Pt p ι B) (a : ProjectiveVarietiesCondition dep) :
    ev K dep (fun l => WittVector.teichmuller p τ ^ s l * V l) (monomial a 1) =
      τ ^ finsuppWeight_19 p s a * ev K dep V (monomial a 1) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [finsuppWeight_19]
  | add a b ha hb =>
    have h : (monomial (a + b) 1 : idealMvPowerSeries K dep) = monomial a 1 * monomial b 1 := by
        rw [monomial_mul_monomial, one_mul]
    have hw : finsuppWeight_19 p s (a + b) = finsuppWeight_19 p s a + finsuppWeight_19 p s b := map_add _ _ _
    rw [h, map_mul, map_mul, ha, hb, hw, pow_add]
    ring
  | single v k =>
    rw [← X_pow_eq_monomial]
    simp only [map_pow, depEqCoeff]
    rw [show WittVector.teichmuller p τ ^ s v.1.1 = WittVector.teichmuller p (τ ^ s v.1.1) from
      (map_pow _ _ _).symm, WittVectorDegrees.wittVectorEqCoeff]
    simp only [finsuppWeight_19, Finsupp.weight_single, smul_eq_mul]
    ring

omit [Fact p.Prime] in
theorem depEqMonomial {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (a : ProjectiveVarietiesCondition
    dep) :
    ev K dep (aevalIdentity p dep B) (monomial a 1 : idealMvPowerSeries K dep) = monomial a 1 := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    have hK : (monomial (a + b) 1 : idealMvPowerSeries K dep) = monomial a 1 * monomial b 1 := by
        rw [monomial_mul_monomial, one_mul]
    have h : (monomial (a + b) 1 : idealMvPowerSeries B dep) = monomial a 1 * monomial b 1 := by
        rw [monomial_mul_monomial, one_mul]
    rw [hK, h, map_mul, ha, hb]
  | single v k =>
    rw [← X_pow_eq_monomial, ← X_pow_eq_monomial, map_pow, depEqCoeff, DepWittVectorTheory.aevalIdentityEqZero]

theorem finsuppWeightEqPow {ι : Type} {m : ℕ} (s : ι → ℕ) (a : ProjectiveVarietiesCondition fun _ : ι => m + 1) :
    (finsuppWeight_19 p s a : ℝ) = asIdealEqP p (fun l => (s l : ℝ)) a * (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [finsuppWeight_19, asIdealEqP]
  | add a b ha hb =>
    have h1 : finsuppWeight_19 p s (a + b) = finsuppWeight_19 p s a + finsuppWeight_19 p s b := map_add _ _ _
    have h2 : asIdealEqP p (fun l => (s l : ℝ)) (a + b) = asIdealEqP p (fun l => (s l : ℝ)) a + asIdealEqP p (fun l =>
        (s l : ℝ)) b :=
      map_add _ _ _
    rw [h1, h2, Nat.cast_add, ha, hb]
    ring
  | single v k =>
    simp only [finsuppWeight_19, asIdealEqP, Finsupp.weight_single, smul_eq_mul, nsmul_eq_mul, natDegreeBound]
    push_cast
    field_simp
    ring

theorem polynomialCarrier_2 {m N : ℕ} (j : Fin N) (b : ProjectiveVarietiesCondition fun _ : Fin N => m + 1) (r : K) :
    ev K _ (polynomialCarrier (p := p) (K := K) m N j) (monomial b r) =
      Polynomial.C (monomial b r) * Polynomial.X ^ finsuppWeight_19 p (Pi.single j 1 : Fin N →
          ℕ) b := by
  have h1 : (monomial b r : idealMvPowerSeries K fun _ : Fin N => m + 1) = C r * monomial b 1 := by
      rw [C_mul_monomial, mul_one]
  have h2 : ev K _ (polynomialCarrier (p := p) (K := K) m N j) (monomial b 1) =
      Polynomial.X ^ finsuppWeight_19 p (Pi.single j 1 : Fin N → ℕ) b *
        ev K _ (Pt.map ((Polynomial.CAlgHom : (idealMvPowerSeries K fun _ : Fin N => m + 1) →ₐ[K] PolynomialCarrier K m N) :
          (idealMvPowerSeries K fun _ : Fin N => m + 1) →+* PolynomialCarrier K m N) (aevalIdentity p (fun _ : Fin N => m + 1)
              K)) (monomial b 1) :=
    depEqFinsuppWeight_2 _ _ _ _
  have h3 : ev K _ (polynomialCarrier (p := p) (K := K) m N j) (C r) = algebraMap K (PolynomialCarrier K m N) r :=
    (ev K (fun _ : Fin N => m + 1) _).commutes r
  rw [h1, map_mul, h2, h3, ← subfieldIdentity, depEqQ, Polynomial.algebraMap_apply,
      MvPolynomial.algebraMap_eq,
    Polynomial.CAlgHom_apply, Polynomial.C_mul]
  ring

theorem polynomialCoeff_4 {m N : ℕ} (j : Fin N) (R : idealMvPowerSeries K fun _ : Fin N => m + 1)
    (a : ProjectiveVarietiesCondition fun _ : Fin N => m + 1) :
    (Polynomial.coeff (ev K _ (polynomialCarrier (p := p) (K := K) m N j) R)
      (finsuppWeight_19 p (Pi.single j 1 : Fin N → ℕ) a)).coeff a = R.coeff a := by
  conv_lhs => rw [R.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff, coeff_sum]
  simp only [polynomialCarrier_2, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single a]
  · simp [coeff_monomial]
  · intro b _ hba
    split_ifs <;> simp [coeff_monomial, hba]
  · intro ha
    simp [notMem_support_iff.1 ha]

end

theorem powPosOut : PrimeCharPCondition_45 := by
  intro p _ K _ _ N m subringMvPolynomial_2 P δ c hdetImpl hP I hI j
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  have hsj : (fun l => ((Pi.single j 1 : Fin N → ℕ) l : ℝ)) = valuationLtOne_2 {j} := by
    funext l
    simp only [valuationLtOne_2, Finset.mem_singleton, Pi.single_apply]
    split_ifs <;> simp
  have h1f : (fun _ : Fin N => ((1 : ℕ) : ℝ)) = 1 := by
    funext l
    simp
  set k := ⌈δ * (p : ℝ) ^ m⌉₊ with hk
  set ι₂ : PolynomialCarrier K m N →ₐ[K] PolynomialCarrierCarrier K m N := IsScalarTower.toAlgHom K _ _ with hι₂
  have hCAlgHom : ∀ b, ι₂ b = C b := fun b => rfl
  set finrankEqLinearMap : PolynomialCarrierCarrier K m N := C Polynomial.X with hEMembership_3
  set τ : WittVector p (PolynomialCarrierCarrier K m N) := WittVector.teichmuller p finrankEqLinearMap with hτ
  set algebraMapInl_3 : Pt p (Fin N) (PolynomialCarrierCarrier K m N) :=
    Pt.map (ι₂ : PolynomialCarrier K m N →+* PolynomialCarrierCarrier K m N) (polynomialCarrier (p := p) (K := K) m N
        j) with hxE
  set subgroupEquiv_3 : Matrix (Fin N) (Fin N) (WittVector p (PolynomialCarrierCarrier K m N)) :=
    subringMvPolynomial_2.map (WittVector.map (algebraMap K (PolynomialCarrierCarrier K m N))) with hCm
  set ε : Pt p (Fin N) (PolynomialCarrierCarrier K m N) := aevalIdentity p (fun _ : Fin N => m + 1) (PolynomialCarrier K m N) with hε
  set ε' : Fin N → WittVector p (PolynomialCarrierCarrier K m N) := Matrix.mulVec subgroupEquiv_3⁻¹ ε with hε'
  set η : Pt p (Fin N) (PolynomialCarrierCarrier K m N) := fun l => τ * ε l with hη
  set hEMembership_4 : Pt p (Fin N) (PolynomialCarrierCarrier K m N) :=
    Pt.map (ev K (fun _ : Fin N => m + 1) algebraMapInl_3 : (idealMvPowerSeries K fun _ : Fin N => m + 1) →+* PolynomialCarrierCarrier K m N)
      (wittVectorAevalIdentity p K m N subringMvPolynomial_2) with hEIdentity_2
  set V : Pt p (Fin N) (PolynomialCarrierCarrier K m N) := fun l =>
    WittVector.map (ι₂ : PolynomialCarrier K m N →+* PolynomialCarrierCarrier K m N)
        (Pt.map ((Polynomial.CAlgHom : (idealMvPowerSeries K fun _ : Fin N => m + 1) →ₐ[K] PolynomialCarrier K m N) :
          (idealMvPowerSeries K fun _ : Fin N => m + 1) →+* PolynomialCarrier K m N) (aevalIdentity p (fun _ : Fin N => m + 1) K) l) +
      (if l = j then 1 else τ) * ε' l with hV
  set W : Pt p (Fin N) (PolynomialCarrierCarrier K m N) := fun l => τ ^ (Pi.single j 1 : Fin N →
      ℕ) l * V l with hW
  have hWx : ∀ l, W l = algebraMapInl_3 l + τ * ε' l := by
    intro l
    simp only [hW, hV, hxE, Pt.map, polynomialCarrier, map_mul, map_pow, WittVector.map_teichmuller,
      RingHom.coe_coe, hCAlgHom, Pi.single_apply]
    split_ifs <;> ring
  have hunit : IsUnit subgroupEquiv_3.det := by
    have h : subgroupEquiv_3.det = WittVector.map (algebraMap K (PolynomialCarrierCarrier K m
        N)) subringMvPolynomial_2.det := (RingHom.map_det _ subringMvPolynomial_2).symm
    rw [h]
    exact (WittVector.isUnit_of_coeff_zero_ne_zero _ hdetImpl).map _
  have hinv : ∀ i, ∑ j', subgroupEquiv_3 i j' * ε' j' = ε i := by
    intro i
    have h : Matrix.mulVec subgroupEquiv_3 ε' = ε := by
      rw [hε', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    exact congrFun h i
  have hptImpl : ∀ i, WittVector.truncate (m + 1)
      (Pt.map (ev K (fun _ : Fin N => m + 1) W : (idealMvPowerSeries K fun _ : Fin N => m + 1) →+* PolynomialCarrierCarrier K m N)
        (wittVectorAevalIdentity p K m N subringMvPolynomial_2) i) = WittVector.truncate (m + 1) ((hEMembership_4 + η) i) := by
    intro i
    rw [Pi.add_apply, map_add, hEIdentity_2, wittVectorIdentity_39, wittVectorIdentity_39, ← map_add]
    congr 1
    simp only [hWx, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [hη]
    beta_reduce
    rw [← hinv i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [hCm, Matrix.map_apply]
    ring
  have hG : ev K _ W (ev K _ (wittVectorAevalIdentity p K m N subringMvPolynomial_2) P) = ev K (fun _ : Fin N => m + 1) (hEMembership_4 +
      η) P := by
    rw [subfieldIdentity]
    exact DFunLike.congr_fun (evalIdentity_5 hptImpl) P
  have hWLePow : ev K _ W (ev K _ (wittVectorAevalIdentity p K m N subringMvPolynomial_2) P) ∈ Ideal.span {finrankEqLinearMap ^ k} := by
    set Q := ev K (fun _ : Fin N => m + 1) (wittVectorAevalIdentity p K m N subringMvPolynomial_2) P with hQ
    rw [Q.as_sum, map_sum]
    refine Ideal.sum_mem _ fun a ha => ?_
    have hka : k ≤ finsuppWeight_19 p (Pi.single j 1 : Fin N → ℕ) a := by
      have h1 : δ ≤ asIdealEqP p (valuationLtOne_2 {j}) a := by
        have h := hP j
        rw [submoduleDep_3, mem_restrictSupport_iff] at h
        exact h (Finset.mem_coe.2 ha)
      have h2 := finsuppWeightEqPow (p := p) (Pi.single j 1 : Fin N → ℕ) a
      rw [hsj] at h2
      exact Nat.ceil_le.2 (by rw [h2]; exact mul_le_mul_of_nonneg_right h1 hp.le)
    have hWa : ev K _ W (monomial a 1) = finrankEqLinearMap ^ finsuppWeight_19 p (Pi.single j 1 : Fin N →
        ℕ) a * ev K _ V (monomial a 1) :=
      depEqFinsuppWeight_2 finrankEqLinearMap _ V a
    rw [show (monomial a (Q.coeff a) : idealMvPowerSeries K fun _ : Fin N => m + 1) = C (Q.coeff a) * monomial a 1 by
      rw [C_mul_monomial, mul_one], map_mul, hWa, ← Nat.add_sub_cancel' hka, pow_add]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _
        (Ideal.mem_span_singleton_self _)))
  have htermImpl : ∀ J, ev K (fun _ : Fin N => m + 1) hEMembership_4 (D p K J P) * ev K _ η (monomial J 1) =
      monomial J (ev K _ (polynomialCarrier (p := p) (K := K) m N j) (ev K _ (wittVectorAevalIdentity p K m N subringMvPolynomial_2) (D p
          K J P)) *
        Polynomial.X ^ finsuppWeight_19 p (fun _ : Fin N => 1) J) := by
    intro J
    have hOneBound_22 : ev K _ η (monomial J 1) = finrankEqLinearMap ^ finsuppWeight_19 p (fun _ : Fin N =>
        1) J * ev K _ ε (monomial J 1) := by
      have h := depEqFinsuppWeight_2 (p := p) (K := K) finrankEqLinearMap (fun _ : Fin N => 1) ε J
      simpa only [pow_one] using h
    rw [hEIdentity_2, ← subfieldIdentity, hxE, ← subfieldIdentity, hOneBound_22, hε, depEqMonomial, hCAlgHom, hEMembership_3, ← C_pow, ← mul_assoc, ←
        C_mul,
      C_mul_monomial, mul_one]
  have hcoefImpl : (ev K (fun _ : Fin N => m + 1) (hEMembership_4 + η) P).coeff I =
      ev K _ (polynomialCarrier (p := p) (K := K) m N j) (ev K _ (wittVectorAevalIdentity p K m N subringMvPolynomial_2) (D p K I P)) *
        Polynomial.X ^ finsuppWeight_19 p (fun _ : Fin N => 1) I := by
    rw [aevalIdentity_10 hEMembership_4 η P (Finset.subset_insert I _), coeff_sum]
    simp only [htermImpl, coeff_monomial, Finset.sum_ite_eq', Finset.mem_insert_self, ite_true]
  obtain ⟨G, differentiableAtInProof_33⟩ := Ideal.mem_span_singleton.1 (hG ▸ hWLePow)
  have hPointSubmoduleEqBy : ev K _ (polynomialCarrier (p := p) (K := K) m N j) (ev K _ (wittVectorAevalIdentity p K m N subringMvPolynomial_2) (D p K
      I P)) *
      Polynomial.X ^ finsuppWeight_19 p (fun _ : Fin N => 1) I = Polynomial.X ^ k * G.coeff I := by
    rw [← hcoefImpl, differentiableAtInProof_33, hEMembership_3, ← C_pow, coeff_C_mul]
  rw [submoduleDep_3, mem_restrictSupport_iff]
  intro a ha
  have ha' : (ev K _ (wittVectorAevalIdentity p K m N subringMvPolynomial_2) (D p K I P)).coeff a ≠ 0 := mem_support_iff.1
      (Finset.mem_coe.1 ha)
  have hk2Impl : k ≤ finsuppWeight_19 p (Pi.single j 1 : Fin N → ℕ) a + finsuppWeight_19 p (fun _ : Fin N =>
      1) I := by
    by_contra hlt
    have h := congrArg (fun f => Polynomial.coeff f
      (finsuppWeight_19 p (Pi.single j 1 : Fin N → ℕ) a + finsuppWeight_19 p (fun _ : Fin N => 1) I)) hPointSubmoduleEqBy
    simp only at h
    rw [Polynomial.coeff_mul_X_pow, mul_comm (Polynomial.X ^ k), Polynomial.coeff_mul_X_pow',
      if_neg hlt] at h
    apply ha'
    rw [← polynomialCoeff_4 (p := p) j, h]
    simp
  have h3 := finsuppWeightEqPow (p := p) (Pi.single j 1 : Fin N → ℕ) a
  have h4 := finsuppWeightEqPow (p := p) (fun _ : Fin N => 1) I
  rw [hsj] at h3
  rw [h1f] at h4
  have h5 : δ * (p : ℝ) ^ m ≤ k := Nat.le_ceil _
  have h6Impl : (k : ℝ) ≤ (asIdealEqP p (valuationLtOne_2 {j}) a + asIdealEqP p 1 I) * (p : ℝ) ^ m := by
    have h := (Nat.cast_le (α := ℝ)).2 hk2Impl
    rw [Nat.cast_add, h3, h4] at h
    linarith
  have h7 : δ ≤ asIdealEqP p (valuationLtOne_2 {j}) a + asIdealEqP p 1 I := le_of_mul_le_mul_right (h5.trans h6Impl) hp
  change δ - c ≤ asIdealEqP p (valuationLtOne_2 {j}) a
  linarith

end ExplicitBounds.SubspaceTheorem

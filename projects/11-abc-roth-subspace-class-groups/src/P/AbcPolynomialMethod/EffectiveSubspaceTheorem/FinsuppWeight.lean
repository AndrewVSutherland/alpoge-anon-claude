import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.PrimeCharPCondition2
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.WittVectorTeichmuller2
import P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero
import P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep
import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

abbrev ArithmeticRothCarrier_5 (K : Type) [Field K] (m N : ℕ) : Type := idealMvPowerSeries K fun _ : Fin (N + 1) => m + 1

abbrev ArithmeticRothCarrier_4 (K : Type) [Field K] (m N : ℕ) : Type := idealMvPowerSeries (ArithmeticRothCarrier_5 K m N) fun _ : Fin N => m + 1

def mvPolynomialIcc (m N : ℕ) : elimInr fun _ : Fin (N + 1) => m + 1 := ⟨(0, 0), Nat.succ_pos m⟩

def finsuppWeight_23 (p : ℕ) {ι : Type} {dep : ι → ℕ} (J : ProjectiveVarietiesCondition dep) : ℕ :=
  Finsupp.weight (fun v : elimInr dep => p ^ v.1.2) J

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem finsuppWeightEqPow_3 {ι : Type} {m : ℕ} (a : ProjectiveVarietiesCondition fun _ : ι => m + 1) :
    (finsuppWeight_23 p a : ℝ) = asIdealEqP p 1 a * (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [finsuppWeight_23, asIdealEqP]
  | add a b ha hb =>
    have h1 : finsuppWeight_23 p (a + b) = finsuppWeight_23 p a + finsuppWeight_23 p b := map_add _ _ _
    have h2 : asIdealEqP p 1 (a + b) = asIdealEqP p 1 a + asIdealEqP p 1 b := map_add _ _ _
    rw [h1, h2, Nat.cast_add, ha, hb]
    ring
  | single v k =>
    simp only [finsuppWeight_23, asIdealEqP, Finsupp.weight_single, smul_eq_mul, nsmul_eq_mul, Pi.one_apply,
        one_mul, natDegreeBound]
    push_cast
    field_simp
    ring

theorem depEqFinsuppWeight {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra
    K B]
    (c : B) (J : ProjectiveVarietiesCondition dep) :
    ev K dep (fun l => WittVector.teichmuller p (C c : idealMvPowerSeries B dep) * aevalIdentity p dep B l) (monomial J 1) =
      C (c ^ finsuppWeight_23 p J) * monomial J 1 := by
  induction J using Finsupp.induction_linear with
  | zero => simp [finsuppWeight_23]
  | add a b ha hb =>
    have hK : (monomial (a + b) 1 : idealMvPowerSeries K dep) = monomial a 1 * monomial b 1 := by
        rw [monomial_mul, one_mul]
    have h : (monomial (a + b) 1 : idealMvPowerSeries B dep) = monomial a 1 * monomial b 1 := by
        rw [monomial_mul, one_mul]
    have hw : finsuppWeight_23 p (a + b) = finsuppWeight_23 p a + finsuppWeight_23 p b := map_add _ _ _
    rw [hK, h, map_mul, ha, hb, hw, pow_add, map_mul]
    ring
  | single v k =>
    rw [← X_pow_eq_monomial, ← X_pow_eq_monomial]
    simp only [map_pow, depEqCoeff]
    rw [WittVectorDegrees.wittVectorEqCoeff, DepWittVectorTheory.aevalIdentityEqZero]
    simp only [finsuppWeight_23, Finsupp.weight_single, smul_eq_mul, map_pow]
    ring

theorem wittVectorIdentity_39 {N m : ℕ} {S : Type} [CommRing S] [Algebra K S]
    (subringMvPolynomial_2 : Matrix (Fin N) (Fin N) (WittVector p K)) (x : Pt p (Fin N) S) (i : Fin N) :
    WittVector.truncate (m + 1)
        (Pt.map (ev K (fun _ : Fin N => m + 1) x : (idealMvPowerSeries K fun _ : Fin N => m + 1) →+* S)
          (wittVectorAevalIdentity p K m N subringMvPolynomial_2) i) =
      WittVector.truncate (m + 1) (∑ j, WittVector.map (algebraMap K S) (subringMvPolynomial_2 i j) * x j) := by
  have hC : ∀ c : WittVector p K,
      WittVector.map (ev K (fun _ : Fin N => m + 1) x : (idealMvPowerSeries K fun _ : Fin N => m + 1) →+* S)
        (WittVector.map (C : K →+* idealMvPowerSeries K fun _ : Fin N => m + 1) c) = WittVector.map (algebraMap K
            S) c := by
    intro c
    ext n
    simp only [WittVector.map_coeff, RingHom.coe_coe]
    exact (ev K (fun _ : Fin N => m + 1) x).commutes _
  simp only [Pt.map, wittVectorAevalIdentity, map_sum, map_mul, hC]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  exact wittVectorIdentity_2 (K := K) (dep := fun _ : Fin N => m + 1) x j

theorem wittVectorIdentity_86 {N m : ℕ} {S : Type} [CommRing S] [Algebra K S] (e : Fin N → ℕ)
    (W : Pt p (Fin (N + 1)) S) (i : Fin N) :
    WittVector.truncate (m + 1)
        (Pt.map (ev K (fun _ : Fin (N + 1) => m + 1) W : (idealMvPowerSeries K fun _ : Fin (N + 1) => m + 1) →+* S)
          (aevalIdentitySucc p K m N e) i) =
      WittVector.truncate (m + 1) (W 0 ^ e i * W i.succ) := by
  simp only [Pt.map, aevalIdentitySucc, map_mul, map_pow]
  congr 1
  · exact congrArg (· ^ e i) (wittVectorIdentity_2 (K := K) (dep := fun _ : Fin (N + 1) => m + 1) W 0)
  · exact wittVectorIdentity_2 (K := K) (dep := fun _ : Fin (N + 1) => m + 1) W i.succ

end

theorem powPosOut_2 : PrimeCharPCondition_110 := by
  intro p _ K _ _ N r₁ m c subringMvPolynomial_2 e P σ hdetImpl he hQ I hI
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  set R := (m + 1) * r₁ with hR
  set k := ⌈σ * (p : ℝ) ^ m⌉₊
  set t : ArithmeticRothCarrier_5 K m N := X (mvPolynomialIcc m N) with ht
  set Q : ArithmeticRothCarrier_5 K m N := ev K _ (aevalIdentitySucc p K m N e) (ev K _ (wittVectorAevalIdentity p K m N subringMvPolynomial_2) P) with hQEqAdd
  have hQa : Q ∈ Ideal.span ((fun s => monomial s (1 : K)) '' {Finsupp.single (mvPolynomialIcc m N) k}) := by
    rw [mem_ideal_span_monomial_image]
    rw [submoduleInProof_130, mem_restrictSupport_iff] at hQ
    intro a ha
    refine ⟨_, rfl, Finsupp.single_le_iff.2 (Nat.ceil_le.2 ?_)⟩
    have h := hQ (Finset.mem_coe.2 ha)
    exact (le_div_iff₀ hp).1 h
  set ι₀ : ArithmeticRothCarrier_5 K m N →ₐ[K] ArithmeticRothCarrier_4 K m N := IsScalarTower.toAlgHom K _ _
  have hTruncate : ∀ b, ι₀ b = C b := fun b => rfl
  set subInProof_14 : WittVector p (ArithmeticRothCarrier_4 K m N) :=
    WittVector.map (ι₀ : ArithmeticRothCarrier_5 K m N →+* ArithmeticRothCarrier_4 K m N) (aevalIdentity p (fun _ : Fin (N + 1) => m + 1) K
        0) with algebraMapRatFunc_6
  set normBoundInProof : Fin N → WittVector p (ArithmeticRothCarrier_4 K m N) := fun j =>
    WittVector.map (ι₀ : ArithmeticRothCarrier_5 K m N →+* ArithmeticRothCarrier_4 K m N) (aevalIdentity p (fun _ : Fin (N + 1) => m + 1) K
        j.succ)
  set τ : WittVector p (ArithmeticRothCarrier_4 K m N) := WittVector.teichmuller p (ι₀ t) with hτ
  set subgroupEquiv_3 : Matrix (Fin N) (Fin N) (WittVector p (ArithmeticRothCarrier_4 K m N)) :=
    subringMvPolynomial_2.map (WittVector.map (algebraMap K (ArithmeticRothCarrier_4 K m N)))
  set ε : Pt p (Fin N) (ArithmeticRothCarrier_4 K m N) := aevalIdentity p (fun _ : Fin N => m + 1) (ArithmeticRothCarrier_5 K m N)
  set ε' : Fin N → WittVector p (ArithmeticRothCarrier_4 K m N) := Matrix.mulVec subgroupEquiv_3⁻¹ ε with hε'
  set Y : Fin N → WittVector p (ArithmeticRothCarrier_4 K m N) := fun j =>
    normBoundInProof j + τ ^ ((m + 1) * (r₁ - e j)) * wittVector_17 p (m + 1) subInProof_14 ^ e j * ε' j with hY
  set W : Pt p (Fin (N + 1)) (ArithmeticRothCarrier_4 K m N) := Fin.cons subInProof_14 Y
  set η : Pt p (Fin N) (ArithmeticRothCarrier_4 K m N) := fun l =>
    WittVector.teichmuller p (C (t ^ R) : ArithmeticRothCarrier_4 K m N) * aevalIdentity p (fun _ : Fin N => m + 1) (ArithmeticRothCarrier_5 K
        m N) l with hη
  set hEMembership_4 : Pt p (Fin N) (ArithmeticRothCarrier_4 K m N) :=
    Pt.map (ev K (fun _ : Fin N => m + 1) (Pt.map (ι₀ : ArithmeticRothCarrier_5 K m N →+* ArithmeticRothCarrier_4 K m N) (aevalIdentitySucc p K
        m N e)) :
      (idealMvPowerSeries K fun _ : Fin N => m + 1) →+* ArithmeticRothCarrier_4 K m N) (wittVectorAevalIdentity p K m N subringMvPolynomial_2) with hEIdentity_2
  have hCoeffIdentity_33 : subInProof_14.coeff 0 = ι₀ t := by
    rw [algebraMapRatFunc_6, WittVector.map_coeff, ht]
    exact congrArg _ (DepWittVectorTheory.aevalIdentityEqZero (p := p) (K := K) (mvPolynomialIcc m N))
  have hstar : WittVector.truncate (m + 1) subInProof_14 * WittVector.truncate (m + 1) (wittVector_17 p (m + 1)
      subInProof_14) =
      WittVector.truncate (m + 1) τ ^ (m + 1) := by
    rw [← map_mul, ← map_pow, DepWittVectorTheory.wittVectorIffCoeff]
    intro j hj
    rw [wittVectorTeichmuller_3 p _ (m + 1) subInProof_14 j hj, hCoeffIdentity_33, hτ]
  have hunit : IsUnit subgroupEquiv_3.det := by
    have h : subgroupEquiv_3.det = WittVector.map (algebraMap K (ArithmeticRothCarrier_4 K m N)) subringMvPolynomial_2.det := (RingHom.map_det _
        subringMvPolynomial_2).symm
    rw [h]
    exact (WittVector.isUnit_of_coeff_zero_ne_zero _ hdetImpl).map _
  have hinv : ∀ i, ∑ j, subgroupEquiv_3 i j * ε' j = ε i := by
    intro i
    have h : Matrix.mulVec subgroupEquiv_3 ε' = ε := by
      rw [hε', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    exact congrFun h i
  have htermImpl : ∀ j, WittVector.truncate (m + 1) (subInProof_14 ^ e j * Y j) =
      WittVector.truncate (m + 1) (subInProof_14 ^ e j * normBoundInProof j) +
        WittVector.truncate (m + 1) (τ ^ R) * WittVector.truncate (m + 1) (ε' j) := by
    intro j
    have hHasFDerivAtIdentity : R = (m + 1) * e j + (m + 1) * (r₁ - e j) := by
      rw [hR, ← mul_add, Nat.add_sub_cancel' (he j)]
    have hWittVectorIdentity_8 : WittVector.truncate (m + 1) τ ^ R =
        (WittVector.truncate (m + 1) subInProof_14 * WittVector.truncate (m + 1) (wittVector_17 p (m + 1)
            subInProof_14)) ^ e j *
          WittVector.truncate (m + 1) τ ^ ((m + 1) * (r₁ - e j)) := by
      rw [hstar, ← pow_mul, ← pow_add, ← hHasFDerivAtIdentity]
    simp only [hY, mul_add, map_add, map_mul, map_pow]
    rw [hWittVectorIdentity_8]
    ring
  have hWittVectorIdentity_8 : WittVector.teichmuller p (C (t ^ R) : ArithmeticRothCarrier_4 K m N) = τ ^ R := by
    have h : (C (t ^ R) : ArithmeticRothCarrier_4 K m N) = ι₀ t ^ R := by rw [hTruncate, map_pow]
    rw [h, map_pow]
  have hptImpl : ∀ i, WittVector.truncate (m + 1)
      (Pt.map (ev K (fun _ : Fin N => m + 1)
        (Pt.map (ev K (fun _ : Fin (N + 1) => m + 1) W : ArithmeticRothCarrier_5 K m N →+* ArithmeticRothCarrier_4 K m N) (aevalIdentitySucc p
            K m N e)) :
          (idealMvPowerSeries K fun _ : Fin N => m + 1) →+* ArithmeticRothCarrier_4 K m N) (wittVectorAevalIdentity p K m N subringMvPolynomial_2) i) =
      WittVector.truncate (m + 1) ((hEMembership_4 + η) i) := by
    intro i
    have hz : WittVector.truncate (m + 1) (hEMembership_4 i) =
        ∑ j, WittVector.truncate (m + 1) (subgroupEquiv_3 i j) * WittVector.truncate (m + 1) (subInProof_14 ^ e j * normBoundInProof
            j) := by
      rw [hEIdentity_2, wittVectorIdentity_39, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]
      congr 1
      simp only [Pt.map, aevalIdentitySucc, map_mul, map_pow]
      rfl
    have existsCongr : η i = τ ^ R * ε i := by rw [hη, hWittVectorIdentity_8]
    calc _ = ∑ j, WittVector.truncate (m + 1) (subgroupEquiv_3 i j) * WittVector.truncate (m + 1) (subInProof_14 ^ e j * Y
           j) := by
          rw [wittVectorIdentity_39, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, wittVectorIdentity_86]
          rfl
      _ = ∑ j, (WittVector.truncate (m + 1) (subgroupEquiv_3 i j) * WittVector.truncate (m + 1) (subInProof_14 ^ e j * normBoundInProof
          j) +
            WittVector.truncate (m + 1) (τ ^ R) *
              (WittVector.truncate (m + 1) (subgroupEquiv_3 i j) * WittVector.truncate (m + 1) (ε' j))) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [htermImpl j]
          ring
      _ = WittVector.truncate (m + 1) ((hEMembership_4 + η) i) := by
          rw [Pi.add_apply, map_add, hz, existsCongr, map_mul, ← hinv i, map_sum, Finset.sum_add_distrib,
              Finset.mul_sum]
          simp only [map_mul]
  have hG : ev K (fun _ : Fin (N + 1) => m + 1) W Q = ev K (fun _ : Fin N => m + 1) (hEMembership_4 + η) P := by
    rw [hQEqAdd, subfieldIdentity, subfieldIdentity]
    exact DFunLike.congr_fun (evalIdentity_5 hptImpl) P
  have hgen : ev K (fun _ : Fin (N + 1) => m + 1) W (monomial (Finsupp.single (mvPolynomialIcc m N) k) 1) =
      C (monomial (Finsupp.single (mvPolynomialIcc m N) k) 1) := by
    rw [← X_pow_eq_monomial, map_pow, map_pow, depEqCoeff]
    congr 1
  have hMvPolynomialIdentity_27 : ev K (fun _ : Fin N => m + 1) (hEMembership_4 + η) P ∈
      Ideal.map (C : ArithmeticRothCarrier_5 K m N →+* ArithmeticRothCarrier_4 K m N)
        (Ideal.span ((fun s => monomial s (1 : K)) '' {Finsupp.single (mvPolynomialIcc m N) k})) := by
    have hWLePow : ev K (fun _ : Fin (N + 1) => m + 1) W Q ∈
        Ideal.map (C : ArithmeticRothCarrier_5 K m N →+* ArithmeticRothCarrier_4 K m N)
          (Ideal.span ((fun s => monomial s (1 : K)) '' {Finsupp.single (mvPolynomialIcc m N) k})) := by
      have hQs : Q ∈ Ideal.span {(monomial (Finsupp.single (mvPolynomialIcc m N) k) 1 : ArithmeticRothCarrier_5 K m N)} := by
        rw [← Set.image_singleton (f := fun s => monomial s (1 : K))]
        exact hQa
      obtain ⟨f, hf⟩ := Ideal.mem_span_singleton'.1 hQs
      rw [show Q = f * monomial (Finsupp.single (mvPolynomialIcc m N) k) 1 from hf.symm, map_mul, hgen]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨_, rfl, rfl⟩))
    exact hG ▸ hWLePow
  have hAddIdentity_167 : ∀ J, ev K (fun _ : Fin N => m + 1) hEMembership_4 (D p K J P) =
      ι₀ (ev K _ (aevalIdentitySucc p K m N e) (ev K _ (wittVectorAevalIdentity p K m N subringMvPolynomial_2) (D p K J P))) := by
    intro J
    rw [subfieldIdentity ι₀ (aevalIdentitySucc p K m N e), subfieldIdentity]
  have hMonomialIdentity_2 : ∀ J, ev K (fun _ : Fin N => m + 1) hEMembership_4 (D p K J P) * ev K _ η (monomial J 1) =
      monomial J (ev K _ (aevalIdentitySucc p K m N e) (ev K _ (wittVectorAevalIdentity p K m N subringMvPolynomial_2) (D p K J P)) *
        (t ^ R) ^ finsuppWeight_23 p J) := by
    intro J
    rw [hAddIdentity_167, hη, depEqFinsuppWeight, hTruncate, ← mul_assoc, ← map_mul, C_mul_monomial,
        mul_one]
  have hcoefImpl : (ev K (fun _ : Fin N => m + 1) (hEMembership_4 + η) P).coeff I =
      ev K _ (aevalIdentitySucc p K m N e) (ev K _ (wittVectorAevalIdentity p K m N subringMvPolynomial_2) (D p K I P)) * (t ^
          R) ^ finsuppWeight_23 p I := by
    rw [aevalIdentity_10 hEMembership_4 η P (Finset.subset_insert I _), coeff_sum]
    simp only [hMonomialIdentity_2, coeff_monomial, Finset.sum_ite_eq', Finset.mem_insert_self, if_true]
  have hMvPolynomialIdentity_15 := MvPolynomial.mem_map_C_iff.1 hMvPolynomialIdentity_27 I
  rw [hcoefImpl, mem_ideal_span_monomial_image] at hMvPolynomialIdentity_15
  rw [submoduleInProof_130, mem_restrictSupport_iff]
  intro a ha
  have hmem : a + Finsupp.single (mvPolynomialIcc m N) (R * finsuppWeight_23 p I) ∈
      (ev K _ (aevalIdentitySucc p K m N e) (ev K _ (wittVectorAevalIdentity p K m N subringMvPolynomial_2) (D p K I P)) *
        (t ^ R) ^ finsuppWeight_23 p I).support := by
    rw [mem_support_iff, ← pow_mul, ht, X_pow_eq_monomial, coeff_mul_monomial, mul_one]
    exact mem_support_iff.1 ha
  obtain ⟨s, hs, hle⟩ := hMvPolynomialIdentity_15 _ hmem
  rw [Set.mem_singleton_iff] at hs
  subst hs
  have hk' : k ≤ a (mvPolynomialIcc m N) + R * finsuppWeight_23 p I := by
    simpa using Finsupp.single_le_iff.1 hle
  have h1 : σ * (p : ℝ) ^ m ≤ k := Nat.le_ceil _
  have h2 : (k : ℝ) ≤ a (mvPolynomialIcc m N) + ((m : ℝ) + 1) * r₁ * (asIdealEqP p 1 I * (p : ℝ) ^ m) := by
    have h := (Nat.cast_le (α := ℝ)).2 hk'
    rw [Nat.cast_add, Nat.cast_mul, finsuppWeightEqPow_3, hR] at h
    push_cast at h
    linarith
  have hdegImpl : ((m : ℝ) + 1) * r₁ * asIdealEqP p 1 I ≤ (m + 1) * (r₁ + 1) * c := by
    have h0 : (0 : ℝ) ≤ ((m : ℝ) + 1) * r₁ := by positivity
    calc ((m : ℝ) + 1) * r₁ * asIdealEqP p 1 I ≤ ((m : ℝ) + 1) * r₁ * c := mul_le_mul_of_nonneg_left hI h0
      _ ≤ _ := by nlinarith
  change _ ≤ (a (mvPolynomialIcc m N) : ℝ) / (p : ℝ) ^ m
  rw [le_div_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_right hdegImpl hp.le]

end ExplicitBounds.SubspaceTheorem

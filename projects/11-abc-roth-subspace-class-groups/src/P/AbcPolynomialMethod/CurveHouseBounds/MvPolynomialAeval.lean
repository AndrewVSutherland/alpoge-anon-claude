import P.AbcPolynomialMethod.MonicCurveModels.AevalIdentity
import P.AbcPolynomialMethod.CurveHouseBounds.FinProdFinEquivAddCases
import P.AbcPolynomialMethod.CurveEquationsModP.IsWeightedHomogeneousZeroPowerBasis
import P.AbcPolynomialMethod.CurveEquationsModP.PrimeIsAlgClosedCondition

noncomputable section

namespace ExplicitBounds.CurvesImpl

open NumberField Polynomial Module ArithmeticProofFramework Arithmetic Arithmetic.D ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

section

def abcStatementLam {F : Type} [Field F] [NumberField F] (G : (subringInProof_4 F)[X]) (α β : F) (lam : subringInProof_4 F) : ℝ :=
  1 + supportCoeff_3 G + AbcStatement.ht α + AbcStatement.ht β + hP lam + Real.log |(discr F : ℝ)|

abbrev subringInProof_40 {F : Type} [Field F] [NumberField F] (matrixSubmoduleZMod : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    (subringInProof_4 F)[X] :=
  matrixSubmoduleZMod.map (MvPolynomial.map (algebraMap (𝓞 F) F))

abbrev subringSubfield {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)) (matrixSubmoduleZMod : (MvPolynomial (Fin 2) (𝓞 F))[X]) : (subringInProof_4 (PrimeFieldClosure p))[X] :=
  (matrixSubmoduleZMod.map (MvPolynomial.map σ)).map (MvPolynomial.map wittVector_23)

theorem mvPolynomialIdentity_42 {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)) (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    subringSubfield σ G = G.map (MvPolynomial.map (wittVector_23.comp σ)) := by
  rw [subringSubfield, Polynomial.map_map]
  congr 1
  ext <;> simp

def mvPolynomialInProof_260 {R : Type} [CommRing R] (G H : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial (Fin 2) R :=
  Algebra.norm (MvPolynomial (Fin 2) R) (AdjoinRoot.mk G H)

end

theorem monicEqMvPolynomial :
    ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (G H : (MvPolynomial (Fin 2) R)[X]),
      G.Monic →
      MvPolynomial.map φ (mvPolynomialInProof_260 G H) =
        mvPolynomialInProof_260 (G.map (MvPolynomial.map φ)) (H.map (MvPolynomial.map φ)) :=
  fun _ _ _ _ φ _ H hG => ExplicitBounds.normIdentity_4 (MvPolynomial.map φ) hG H

section
variable {F : Type} [Field F] [NumberField F]

theorem valueNonneg_2 (x : F) : 0 ≤ AbcStatement.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem valueEqZero_19 : AbcStatement.ht (0 : F) = 0 := by
  simp [AbcStatement.ht]

theorem valueNonneg_107 {σ : Type} (P : MvPolynomial σ F) : 0 ≤ hP P :=
  Finset.sum_nonneg fun _ _ => valueNonneg_2 _

theorem supportCoeffNonneg_2 (G : (subringInProof_4 F)[X]) : 0 ≤ supportCoeff_3 G :=
  Finset.sum_nonneg fun _ _ => valueNonneg_107 _

theorem valueNonneg_312 (f : F[X]) : 0 ≤ hU f :=
  Finset.sum_nonneg fun _ _ => valueNonneg_2 _

end

theorem logNonneg (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))

section
variable {R : Type} [CommRing R]

def mvPolynomialInProof_881 (i : Fin 2) (G : (MvPolynomial (Fin 2) R)[X]) : (MvPolynomial (Fin 2) R)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))

def mvPolynomialInProof_643 (G : (MvPolynomial (Fin 2) R)[X]) (α β : R)
    (lam : MvPolynomial (Fin 2) R) : (MvPolynomial (Fin 2) R)[X] :=
  C (MvPolynomial.C α) * mvPolynomialInProof_881 0 G + C (MvPolynomial.C β) * mvPolynomialInProof_881 1 G +
    C lam * derivative G

private theorem mvPolynomialIdentity_539 (i : Fin 2) (G : (MvPolynomial (Fin 2) R)[X]) (j : ℕ) :
    (mvPolynomialInProof_881 i G).coeff j = MvPolynomial.pderiv i (G.coeff j) := by
  simp only [mvPolynomialInProof_881, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

private theorem coeffEqZero_94 {a N i : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : MvPolynomialMonicMonicWittVectorData_2 a N G) (hi : N < i) : G.coeff i = 0 :=
  coeff_eq_zero_of_natDegree_lt (hG.natDegree_eq ▸ hi)

private theorem mvPolynomialIdentity_452 (j : ℕ) :
    ((j : MvPolynomial (Fin 2) R) + 1) = MvPolynomial.C ((j : R) + 1) := by
  simp

theorem mvPolynomialIdentity_286 (G : (MvPolynomial (Fin 2) R)[X]) (α β : R)
    (lam : MvPolynomial (Fin 2) R) (j : ℕ) :
    (mvPolynomialInProof_643 G α β lam).coeff j =
      MvPolynomial.C α * MvPolynomial.pderiv 0 (G.coeff j) +
        MvPolynomial.C β * MvPolynomial.pderiv 1 (G.coeff j) +
        lam * (G.coeff (j + 1) * ((j : MvPolynomial (Fin 2) R) + 1)) := by
  simp only [mvPolynomialInProof_643, coeff_add, coeff_C_mul, mvPolynomialIdentity_539, coeff_derivative]

theorem mvPolynomialIdentity_218 {S : Type} [CommRing S] (f : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) (α β : R) (lam : MvPolynomial (Fin 2) R) :
    (mvPolynomialInProof_643 G α β lam).map (MvPolynomial.map f) =
      mvPolynomialInProof_643 (G.map (MvPolynomial.map f)) (f α) (f β) (MvPolynomial.map f lam) := by
  ext1 j
  simp only [coeff_map, mvPolynomialIdentity_286, map_add, map_mul, MvPolynomial.map_C,
    MvPolynomial.pderiv_map, map_natCast, map_one]

theorem mvPolynomialEqZero_26 {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : MvPolynomialMonicMonicWittVectorData_2 a N G) {α β : R} {lam : MvPolynomial (Fin 2) R} {i : ℕ} (hi : N ≤ i) :
    (mvPolynomialInProof_643 G α β lam).coeff i = 0 := by
  have hp (k : Fin 2) : MvPolynomial.pderiv k (G.coeff i) = 0 := by
    rcases hi.eq_or_lt with rfl | h
    · rw [← hG.natDegree_eq, hG.monic.coeff_natDegree, Derivation.map_one_eq_zero]
    · rw [coeffEqZero_94 hG h, map_zero]
  simp [mvPolynomialIdentity_286, hp, coeffEqZero_94 hG (Nat.lt_succ_of_le hi)]

theorem mvPolynomialLam_3 {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : MvPolynomialMonicMonicWittVectorData_2 a N G) (ha : 1 ≤ a) {lam : MvPolynomial (Fin 2) R}
    (hlam : lam.IsHomogeneous (a - 1)) (α β : R) (i : ℕ) :
    ((mvPolynomialInProof_643 G α β lam).coeff i).IsHomogeneous (a * N - 1 - a * i) := by
  rcases lt_or_ge i N with hi | hi
  · have h1 : a * (N - i) = a * N - a * i := Nat.mul_sub a N i
    have h2 : a * (N - (i + 1)) = a * N - a * i - a := by rw [Nat.mul_sub, Nat.mul_succ]; omega
    have h3 : a * i + a ≤ a * N := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left a hi
    have hLe_48 := hG.coeffIsHomogeneous i hi.le
    have hd := (hlam.mul ((hG.coeffIsHomogeneous (i + 1) hi).mul (MvPolynomial.isHomogeneous_C _
        ((i : R) + 1))))
    rw [mvPolynomialIdentity_286, mvPolynomialIdentity_452]
    rw [h1] at hLe_48
    rw [h2] at hd
    generalize a * N = y at *
    generalize a * i = x at *
    have hx (c : R) (k : Fin 2) :
        (MvPolynomial.C c * MvPolynomial.pderiv k (G.coeff i)).IsHomogeneous (y - 1 - x) := by
      convert (MvPolynomial.isHomogeneous_C _ c).mul (mvPolynomialPderiv hLe_48 k) using 1
      omega
    refine ((hx α 0).add (hx β 1)).add ?_
    convert hd using 1
    omega
  · rw [mvPolynomialEqZero_26 hG hi]
    exact MvPolynomial.isHomogeneous_zero _ _ _

end

section

theorem mvPolynomialInProof_516 {R K : Type} [CommRing R] [Field K] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : MvPolynomialMonicMonicWittVectorData_2 a N G) (φ : R →+* K) :
    SubfieldWittVectorCondition a N (G.map (MvPolynomial.map φ)) where
  monic := hG.monic.map _
  deg := by rw [hG.monic.natDegree_map, hG.natDegree_eq]
  hom i hi := by
    rw [coeff_map]
    exact (hG.coeffIsHomogeneous i hi).map φ

theorem mvPolynomialInProof_309 {K L : Type} [Field K] [Field L] (f : K →+* L) {a N : ℕ} {G : (subringInProof_4 K)[X]}
    (hG : SubfieldWittVectorCondition a N G) : SubfieldWittVectorCondition a N (G.map (MvPolynomial.map f)) :=
  mvPolynomialInProof_516 ⟨hG.monic, hG.deg, hG.hom⟩ f

end

section
variable {F : Type} [Field F] [NumberField F]

theorem subringInProof_74 {a N : ℕ} {matrixSubmoduleZMod : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : MvPolynomialMonicMonicWittVectorData_2
    a N matrixSubmoduleZMod) :
    SubfieldWittVectorCondition a N (subringInProof_40 matrixSubmoduleZMod) :=
  mvPolynomialInProof_516 hG _

end

section

theorem monicMvPolynomial {R S : Type} [CommRing R] [CommRing S] [Nontrivial S]
    {f : R →+* S} (hf : Function.Injective f) {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (h : MvPolynomialMonicMonicWittVectorData_2 a N (G.map (MvPolynomial.map f))) : MvPolynomialMonicMonicWittVectorData_2 a N G := by
  have hinj := MvPolynomial.map_injective (σ := Fin 2) f hf
  refine ⟨?_, ?_, fun i hi => isHomogeneousInProof_3 hf ?_⟩
  · have h1 : (G.map (MvPolynomial.map f)).leadingCoeff = 1 := h.monic
    rw [leadingCoeff_map_of_injective hinj] at h1
    exact hinj (h1.trans (map_one _).symm)
  · rw [← natDegree_map_eq_of_injective hinj, h.natDegree_eq]
  · rw [← coeff_map]
    exact h.coeffIsHomogeneous i hi

theorem coeffLeMul_7 {R : Type} [CommRing R] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : MvPolynomialMonicMonicWittVectorData_2 a N G) (i : ℕ) :
    (G.coeff i).totalDegree ≤ a * N := by
  rcases le_or_gt i N with hi | hi
  · exact (hG.coeffIsHomogeneous i hi).totalDegree_le.trans (Nat.mul_le_mul_left a (Nat.sub_le N
      i))
  · simp [coeffEqZero_94 hG hi]

end

section
variable {R : Type} [CommRing R]

theorem addEqMul_25 {a N i : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : MvPolynomialMonicMonicWittVectorData_2
    a N G)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ (G.coeff i).support) : i ≤ N ∧ m 0 + m 1 = a * (N - i) := by
  rcases le_or_gt i N with hi | hi
  · exact ⟨hi, addEqQ (hG.coeffIsHomogeneous i hi) hm⟩
  · simp [coeffEqZero_94 hG hi] at hm

theorem addBound_46 {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : MvPolynomialMonicMonicWittVectorData_2 a N G) (i : ℕ) {m : Fin 2 →₀ ℕ} (hm : m ∈ (G.coeff i).support) :
    m 0 + m 1 ≤ a * N :=
  (addEqMul_25 hG hm).2 ▸ Nat.mul_le_mul_left a (Nat.sub_le N i)

end

section
variable {K : Type} [Field K]

theorem derivativeEqMvPolynomial {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X])
    (i : ℕ) : (derivative G).coeff i = MvPolynomial.C ((i : R) + 1) * G.coeff (i + 1) := by
  rw [coeff_derivative, mul_comm, mvPolynomialIdentity_452]

theorem derivativeCoeff {R : Type} [CommRing R] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : MvPolynomialMonicMonicWittVectorData_2 a N G) (i : ℕ) :
    ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [derivativeEqMvPolynomial]
  rcases lt_or_ge i N with hi | hi
  · convert (MvPolynomial.isHomogeneous_C _ _).mul (hG.coeffIsHomogeneous (i + 1) hi) using 1
    rw [zero_add, ← Nat.mul_sub, Nat.sub_sub, Nat.add_comm 1]
  · rw [coeffEqZero_94 hG (Nat.lt_succ_of_le hi), mul_zero]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem derivativeEqZero_7 {R : Type} [CommRing R] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : MvPolynomialMonicMonicWittVectorData_2 a N G) (i : ℕ) (hi : N ≤ i) :
    (derivative G).coeff i = 0 := by
  rw [derivativeEqMvPolynomial, coeffEqZero_94 hG (Nat.lt_succ_of_le hi), mul_zero]

theorem coeffEqMvPolynomial_2 (i : Fin 2) (G : (subringInProof_4 K)[X]) (n : ℕ) :
    (natDegreeBound i G).coeff n = MvPolynomial.pderiv i (G.coeff n) :=
  mvPolynomialIdentity_539 i G n

private theorem monicDeg {a N : ℕ} {G : (subringInProof_4 K)[X]} (hG : SubfieldWittVectorCondition a N G) : MvPolynomialMonicMonicWittVectorData_2 a N
    G :=
  ⟨hG.monic, hG.deg, hG.hom⟩

theorem finrankBoundDerivative {a N : ℕ} {G : (subringInProof_4 K)[X]} (hG : SubfieldWittVectorCondition a N G) :
    (finrankBound G (derivative G)).IsHomogeneous (N * (a * (N - 1))) :=
  finrankBoundIsHomogeneous_2 hG (derivativeCoeff (monicDeg hG)) fun i hi =>
    derivativeEqZero_7 (monicDeg hG) i
        (by have := Nat.lt_of_mul_lt_mul_left hi; omega)

end

section

theorem finrankBoundLam {K : Type} [Field K] {a N : ℕ} {G : (subringInProof_4 K)[X]} (hG : SubfieldWittVectorCondition a N G)
    (ha : 1 ≤ a) {lam : subringInProof_4 K} (hlam : lam.IsHomogeneous (a - 1)) (α β : K) :
    (finrankBound G (mvPolynomialLam G α β lam)).IsHomogeneous (N * (a * N - 1)) := by
  refine finrankBoundIsHomogeneous_2 hG
    (mvPolynomialLam_3 (monicDeg hG) ha hlam α β) fun i hi => ?_
  refine mvPolynomialEqZero_26 (monicDeg hG) (not_lt.1 fun h => ?_)
  have := Nat.mul_le_mul_left a (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at this
  omega

end

section
variable {K : Type} [Field K]

theorem finrankBoundNeZero {a N : ℕ} {G : (subringInProof_4 K)[X]} {α β : K} {lam : subringInProof_4 K}
    (hD : DataImpl a N G α β lam) : finrankBound G (derivative G) ≠ 0 := by
  intro h0
  have ha := hD.a1
  have hN := hD.N2
  have hNle : N ≤ N * (a * N) := Nat.le_mul_of_pos_right N (Nat.mul_pos (by omega) (by omega))
  have e1 : a * N * (N - 1) = N * (a * N) - a * N := by rw [Nat.mul_sub_one, mul_comm N]
  have e2 : N * (a * N - 1) = N * (a * N) - N := Nat.mul_sub_one _ _
  by_cases mvPowerSeriesConstantCoeff_4 : finrankBound G (mvPolynomialLam G α β lam) = 0
  · have h := hD.R (MvPolynomial.X 0 ^ (a * N * N)) (by rw [h0]; exact dvd_zero _)
      (by rw [mvPowerSeriesConstantCoeff_4]; exact dvd_zero _)
    rw [MvPolynomial.totalDegree_X_pow, e1, mul_comm (a * N) N] at h
    omega
  · have h := hD.R _ (by rw [h0]; exact dvd_zero _) dvd_rfl
    rw [(finrankBoundLam hD.form ha hD.hlam α β).totalDegree mvPowerSeriesConstantCoeff_4] at h
    omega

theorem evalIdentity_107 {a N : ℕ} {G : (subringInProof_4 K)[X]} (hG : SubfieldWittVectorCondition a N G) (μ x z y : K) :
    G.eval₂ (MvPolynomial.eval ![μ * x, μ * z]) (μ ^ a * y) =
      μ ^ (a * N) * G.eval₂ (MvPolynomial.eval ![x, z]) y := by
  rw [eval₂_eq_sum_range, eval₂_eq_sum_range, hG.deg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mvPolynomialIdentity_21 (hG.hom i hiN), mul_pow, ← pow_mul,
    show a * N = a * (N - i) + a * i by rw [← mul_add, Nat.sub_add_cancel hiN], pow_add]
  ring

end

section
variable {R : Type} [CommRing R]

def mvPolynomialAeval_29 (G : (MvPolynomial (Fin 2) R)[X]) : R[X][X] :=
  G.map (MvPolynomial.aeval ![(1 : R[X]), (Polynomial.X : R[X])]).toRingHom

end

theorem mvPolynomialEqMapRingHom_2 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) :
    mvPolynomialAeval_29 (G.map (MvPolynomial.map φ)) = (mvPolynomialAeval_29 G).map (mapRingHom
        φ) := by
  rw [mvPolynomialAeval_29, mvPolynomialAeval_29, Polynomial.map_map, Polynomial.map_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => by simp) fun i => ?_
  fin_cases i <;> simp

section
variable {R : Type} [CommRing R]

theorem filterRangeEqCoeff (G : (MvPolynomial (Fin 2) R)[X]) (i j : ℕ) :
    filterRange (mvPolynomialAeval_29 G) (i, j) =
      ∑ m ∈ (G.coeff i).support, if j = m 1 then (G.coeff i).coeff m else 0 := by
  simp only [filterRange, mvPolynomialAeval_29, coeff_map]
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two, algebraMap_eq]

private theorem coeffLeMul_12 {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : MvPolynomialMonicMonicWittVectorData_2 a N G) (i : ℕ) : ((mvPolynomialAeval_29 G).coeff i).natDegree ≤ a * (N
        - i) := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_
  have h := filterRangeEqCoeff G i j
  rw [filterRange] at h
  rw [h]
  refine Finset.sum_eq_zero fun m hm => ite_eq_right_iff.2 fun hjm => absurd hjm ?_
  have := (addEqMul_25 hG hm).2
  have : (a * (N - i) : ℕ) < j := by exact_mod_cast hj
  omega

theorem natDegreeMapLeNatDegreeEq {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : MvPolynomialMonicMonicWittVectorData_2 a N G) : NatDegreeCoeffCondition_5 N (a * N) (mvPolynomialAeval_29 G) :=
  ⟨natDegree_map_le.trans hG.natDegree_eq.le, fun i =>
    (coeffLeMul_12 hG i).trans (Nat.mul_le_mul_left a (Nat.sub_le N i))⟩

end

section

theorem monicEqSubmodule {K : Type} [Field K] {a N : ℕ} {G : (subringInProof_4 K)[X]} (hG : SubfieldWittVectorCondition a N G) :
    (CurvesImpl.mvPolynomialPolynomial_5 G).Monic ∧ (CurvesImpl.mvPolynomialPolynomial_5 G).natDegree = N ∧ NatDegreeCoeffCondition_5 N (a * N)
        (CurvesImpl.mvPolynomialPolynomial_5 G) ∧
      ArithmeticDeductionCondition a (a * N : ℕ) (CurvesImpl.mvPolynomialPolynomial_5 G) := by
  have hdegImpl : (CurvesImpl.mvPolynomialPolynomial_5 G).natDegree = N :=
      by rw [CurvesImpl.mvPolynomialPolynomial_5, hG.monic.natDegree_map, hG.deg]
  refine ⟨hG.monic.map _, hdegImpl, natDegreeMapLeNatDegreeEq (monicDeg hG),
    fun i hi => ?_⟩
  have hiN : i ≤ N := not_lt.1 fun h => hi (coeff_eq_zero_of_natDegree_lt (hdegImpl ▸ h))
  have h1 := coeffLeMul_12 (monicDeg hG) i
  have h2 : a * (N - i) + a * i = a * N := by rw [← mul_add, Nat.sub_add_cancel hiN]
  have h3 : ((CurvesImpl.mvPolynomialPolynomial_5 G).coeff i).natDegree + a * i ≤ a * N := by
    rw [← h2]
    exact Nat.add_le_add_right h1 _
  exact_mod_cast h3

theorem mvPolynomialEqEval_7 {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) (z : Fin 5 → R) :
    MvPolynomial.eval z (mvPolynomialInProof_184 G) = G.eval₂ (MvPolynomial.eval ![z 0, z 2]) (z 1) := by
  rw [mvPolynomialInProof_184, hom_eval₂, MvPolynomial.eval_X]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => by simp) fun i => ?_
  fin_cases i <;> simp

theorem mvPolynomialLeMul {R : Type} [CommRing R] [Nontrivial R] {a N : ℕ} (ha : 1 ≤ a)
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : MvPolynomialMonicMonicWittVectorData_2 a N G) : (mvPolynomialInProof_184
        G).totalDegree ≤ a * N := by
  rw [mvPolynomialInProof_184, eval₂_eq_sum_range, hG.natDegree_eq]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  have hiN : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h1 : (MvPolynomial.rename ![(0 : Fin 5), 2] (G.coeff i)).totalDegree ≤ a * (N - i) :=
    (MvPolynomial.totalDegree_rename_le _ _).trans (hG.coeffIsHomogeneous i hiN).totalDegree_le
  have h2 : ((MvPolynomial.X 1 : MvPolynomial (Fin 5) R) ^ i).totalDegree ≤ i :=
    (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X, mul_one])
  have h3 : a * (N - i) + i ≤ a * N := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hiN
    rw [Nat.add_sub_cancel_left]
    nlinarith
  exact (MvPolynomial.totalDegree_mul _ _).trans ((add_le_add h1 h2).trans h3)

end

end ExplicitBounds.CurvesImpl

module
public import P.BinaryFormInterpolation.BinaryFormHeights.ToFSub
public import P.BinaryFormInterpolation.BinaryFormHeights.LogLeToF
public import P.BinaryFormInterpolation.BinaryFormHeights.SubLeSubmoduleSystem
public import P.GaloisGeometryBaseChange.BaseChangeData.ToFCast
public import P.GaloisGeometryBaseChange.IntegralBasisCoordinates.HouseBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry

namespace AliasDomTheory
open Polynomial NumberField

section Dom
variable {L : Type} [Field L] [NumberField L]

def SubmoduleMvPolynomialCondition (H : ℝ) (N : ℕ) (p : L[X]) : Prop := ∀ n, house (p.coeff n) ≤ H ^ N * (N.choose n : ℝ)

theorem houseEqOne_2 : house (1 : L) = 1 := by
  calc house (1 : L) = house ((1 : L) ^ 0) := by rw [pow_zero]
    _ = 1 := by rw [house_pow, pow_zero]

theorem houseEqZero_3 : house (0 : L) = 0 := by
  have := house_nat_mul (0 : L) 0
  simpa using this

theorem coeffOne (H : ℝ) : SubmoduleMvPolynomialCondition H 0 (1 : L[X]) := by
  intro n
  rcases n with _ | n
  · simp [houseEqOne_2]
  · simp [coeff_one, houseEqZero_3]

theorem coeffMulHouseSumLeSumHouse {H : ℝ} (hH : 0 ≤ H) {a b : ℕ} {p q : L[X]} (hp : SubmoduleMvPolynomialCondition H a p) (hq : SubmoduleMvPolynomialCondition H b q) :
    SubmoduleMvPolynomialCondition H (a + b) (p * q) := by
  intro n
  rw [coeff_mul]
  refine (house_sum_le_sum_house _ _).trans ?_
  calc ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, house (p.coeff x.1 * q.coeff x.2)
      ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, (H ^ a * (a.choose x.1 : ℝ)) * (H ^ b * (b.choose x.2 : ℝ)) := by
        refine Finset.sum_le_sum fun x _ => (house_mul_le _ _).trans ?_
        exact mul_le_mul (hp _) (hq _) (house_nonneg _) (by positivity)
    _ = H ^ (a + b) * ((a + b).choose n : ℝ) := by
        rw [Nat.add_choose_eq, Nat.cast_sum, Finset.mul_sum, pow_add]
        refine Finset.sum_congr rfl fun x _ => ?_
        push_cast
        ring

theorem coeffOneSucc {H : ℝ} (hH : 0 ≤ H) {a : ℕ} {p : L[X]} (m : ℕ) (hp : SubmoduleMvPolynomialCondition H a p) : SubmoduleMvPolynomialCondition H (m * a) (p ^ m) := by
  induction m with
  | zero => simpa using coeffOne (L := L) H
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact coeffMulHouseSumLeSumHouse hH ih hp

theorem sumMemProd_9 {H : ℝ} (hH : 0 ≤ H) {ι : Type} (s : Finset ι) (a : ι → ℕ) (f : ι → L[X])
    (hf : ∀ i ∈ s, SubmoduleMvPolynomialCondition H (a i) (f i)) : SubmoduleMvPolynomialCondition H (∑ i ∈ s, a i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffOne (L := L) H
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact coeffMulHouseSumLeSumHouse hH (hf i (Finset.mem_insert_self i s)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem cardGtSum_2 {H : ℝ} {x : L × L} (h1 : house x.1 ≤ H) (h2 : house x.2 ≤ H) : SubmoduleMvPolynomialCondition H 1 (ZeroFreeHalfPlane.natDegreeLinearLe x) := by
  intro n
  rcases n with _ | _ | n
  · simpa [ZeroFreeHalfPlane.natDegreeLinearLe, coeff_C] using h2
  · simpa [ZeroFreeHalfPlane.natDegreeLinearLe, coeff_C, coeff_X] using h1
  · simp [ZeroFreeHalfPlane.natDegreeLinearLe, coeff_C, coeff_X, houseEqZero_3, Nat.choose_eq_zero_of_lt (show 1 < n + 1 + 1 by omega)]

theorem houseLePow_2 {H : ℝ} (hH : 0 ≤ H) {N : ℕ} {p : L[X]} (hp : SubmoduleMvPolynomialCondition H N p) (n : ℕ) :
    house (p.coeff n) ≤ (2 * H) ^ N := by
  refine (hp n).trans ?_
  rw [mul_pow, mul_comm ((2 : ℝ) ^ N)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hH N)
  exact_mod_cast Nat.choose_le_two_pow N n

end Dom

section IntegralIdentityLogCondition_2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {k : ℕ}

def houseInProof_3 (E : h.SupportMonomialDataMatrixExtData k) (v : Fin k) (a : Fin 2) : 𝓞 L × 𝓞 L := (E.existsIsUnitFactorial v a 0, E.existsIsUnitFactorial v a 1)

def matrixInProof_624 (E : h.SupportMonomialDataMatrixExtData k) (s : Fin k → ℕ) (e : ℕ) :
    Matrix (Fin (e + ∑ v, s v)) (Fin e ⊕ (Σ v, Fin (s v))) (𝓞 L) := fun r c =>
  Sum.elim (fun j : Fin e => ((∏ v, ZeroFreeHalfPlane.natDegreeLinearLe (houseInProof_3 E v 0) ^ s v) * X ^ (j : ℕ)).coeff r)
    (fun p => (ZeroFreeHalfPlane.NatDegreeMulLeReflectMulTheory.supportCoeff_4 s e (houseInProof_3 E) p).coeff r) c

theorem aevalIdentityIdentity_6 (E : h.SupportMonomialDataMatrixExtData k) (v : Fin k) (a b : Fin 2) : E.g v a b = algebraMap (𝓞 L) L (E.existsIsUnitFactorial v a b) := by
  rw [E.cast v]
  rfl

theorem houseEq_2 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : R × R) :
    (ZeroFreeHalfPlane.natDegreeLinearLe x).map f = ZeroFreeHalfPlane.natDegreeLinearLe (f x.1, f x.2) := by
  simp [ZeroFreeHalfPlane.natDegreeLinearLe]

theorem supportCoeffIdentity_9 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (s : Fin k → ℕ) (e : ℕ)
    (q : Fin k → Fin 2 → R × R) (p : Σ v, Fin (s v)) :
    (ZeroFreeHalfPlane.NatDegreeMulLeReflectMulTheory.supportCoeff_4 s e q p).map f = ZeroFreeHalfPlane.NatDegreeMulLeReflectMulTheory.supportCoeff_4 s e (fun v a => (f (q v a).1, f (q v a).2)) p := by
  simp only [ZeroFreeHalfPlane.NatDegreeMulLeReflectMulTheory.supportCoeff_4, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_prod, houseEq_2]

theorem algebraMapIdentity_214 (E : h.SupportMonomialDataMatrixExtData k) :
    IsGaloisSubTheory.NatDegreeMulLeIsGaloisTheory.reflectMul E = fun v a => (algebraMap (𝓞 L) L (houseInProof_3 E v a).1, algebraMap (𝓞 L) L (houseInProof_3 E v a).2) := by
  funext v a
  simp only [IsGaloisSubTheory.NatDegreeMulLeIsGaloisTheory.reflectMul, houseInProof_3, aevalIdentityIdentity_6]

theorem toFEqMatrix_4 (E : h.SupportMonomialDataMatrixExtData k) (s : Fin k → ℕ) (e : ℕ) :
    toF (matrixInProof_624 E s e) = IsGaloisSubTheory.NatDegreeMulLeIsGaloisTheory.matrixInProof_142 E s e := by
  ext r c
  rcases c with j | p
  · show algebraMap (𝓞 L) L (((∏ v, ZeroFreeHalfPlane.natDegreeLinearLe (houseInProof_3 E v 0) ^ s v) * X ^ (j : ℕ)).coeff r) =
      (IsGaloisSubTheory.NatDegreeMulLeIsGaloisTheory.subInProof_47 E s * X ^ (j : ℕ)).coeff r
    rw [← Polynomial.coeff_map, IsGaloisSubTheory.NatDegreeMulLeIsGaloisTheory.reflectMulIdentity, algebraMapIdentity_214]
    simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_pow, houseEq_2, Polynomial.map_X]
  · show algebraMap (𝓞 L) L ((ZeroFreeHalfPlane.NatDegreeMulLeReflectMulTheory.supportCoeff_4 s e (houseInProof_3 E) p).coeff r) =
      (ZeroFreeHalfPlane.NatDegreeMulLeReflectMulTheory.supportCoeff_4 s e (IsGaloisSubTheory.NatDegreeMulLeIsGaloisTheory.reflectMul E) p).coeff r
    rw [← Polynomial.coeff_map, supportCoeffIdentity_9, algebraMapIdentity_214]

theorem houseLeSum (E : h.SupportMonomialDataMatrixExtData k) {s : Fin k → ℕ} {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e)
    (r : Fin (e + ∑ v, s v)) (c : Fin e ⊕ (Σ v, Fin (s v))) :
    house (IsGaloisSubTheory.NatDegreeMulLeIsGaloisTheory.matrixInProof_142 E s e r c) ≤ (2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) := by
  have hH0 : (0 : ℝ) ≤ E.H := Nat.cast_nonneg _
  have hLogEqLogLeLog_2 : (1 : ℝ) ≤ 2 * (E.H : ℝ) := by
    have : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
    linarith
  have hlinImpl : ∀ v a, SubmoduleMvPolynomialCondition (E.H : ℝ) 1 (ZeroFreeHalfPlane.natDegreeLinearLe (IsGaloisSubTheory.NatDegreeMulLeIsGaloisTheory.reflectMul E v a)) := by
    intro v a
    refine cardGtSum_2 ?_ ?_
    · show house (E.g v a 0) ≤ E.H
      rw [aevalIdentityIdentity_6]
      exact E.bound v a 0
    · show house (E.g v a 1) ≤ E.H
      rw [aevalIdentityIdentity_6]
      exact E.bound v a 1
  rcases c with j | p
  · show house ((IsGaloisSubTheory.NatDegreeMulLeIsGaloisTheory.subInProof_47 E s * X ^ (j : ℕ)).coeff r) ≤ _
    have hπ : SubmoduleMvPolynomialCondition (E.H : ℝ) (∑ v, s v) (IsGaloisSubTheory.NatDegreeMulLeIsGaloisTheory.subInProof_47 E s) := by
      rw [IsGaloisSubTheory.NatDegreeMulLeIsGaloisTheory.reflectMulIdentity]
      have := sumMemProd_9 hH0 Finset.univ (fun v => s v * 1)
        (fun v => ZeroFreeHalfPlane.natDegreeLinearLe (IsGaloisSubTheory.NatDegreeMulLeIsGaloisTheory.reflectMul E v 0) ^ s v) (fun v _ => coeffOneSucc hH0 (s v) (hlinImpl v 0))
      simpa using this
    rw [coeff_mul_X_pow']
    split_ifs
    · exact (houseLePow_2 hH0 hπ _).trans (pow_le_pow_right₀ hLogEqLogLeLog_2 (by omega))
    · rw [houseEqZero_3]
      positivity
  · show house ((ZeroFreeHalfPlane.NatDegreeMulLeReflectMulTheory.supportCoeff_4 s e (IsGaloisSubTheory.NatDegreeMulLeIsGaloisTheory.reflectMul E) p).coeff r) ≤ _
    have hc := coeffMulHouseSumLeSumHouse hH0 (coeffMulHouseSumLeSumHouse hH0 (coeffOneSucc hH0 (p.2 : ℕ) (hlinImpl p.1 0))
      (coeffOneSucc hH0 (ZeroFreeHalfPlane.NatDegreeMulLeReflectMulTheory.reflectMul_2 s e p.1 - p.2) (hlinImpl p.1 1)))
      (sumMemProd_9 hH0 (Finset.univ.erase p.1) (fun u => 3 * s u * 1)
        (fun u => ZeroFreeHalfPlane.natDegreeLinearLe (IsGaloisSubTheory.NatDegreeMulLeIsGaloisTheory.reflectMul E u 0) ^ (3 * s u)) fun u _ => coeffOneSucc hH0 _ (hlinImpl u 0))
    simp only [mul_one] at hc
    rw [ZeroFreeHalfPlane.NatDegreeMulLeReflectMulTheory.univEqSum he p] at hc
    exact houseLePow_2 hH0 hc _

theorem injectiveMatrix_27 (E : h.SupportMonomialDataMatrixExtData k) (h₀ : E.subalgebraMvPolynomial (0, 1)) {s : Fin k → ℕ} {e : ℕ}
    (he : 2 * ∑ v, s v + 1 ≤ e) : Function.Injective (matrixInProof_624 E s e).mulVec := by
  intro x y hxy
  have hd : (matrixInProof_624 E s e).mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  have hL : (IsGaloisSubTheory.NatDegreeMulLeIsGaloisTheory.matrixInProof_142 E s e).mulVec (fun i => algebraMap (𝓞 L) L ((x - y) i)) = 0 := by
    rw [← toFEqMatrix_4]
    funext r
    have := RingHom.map_mulVec (algebraMap (𝓞 L) L) (matrixInProof_624 E s e) (x - y) r
    rw [hd] at this
    simpa [toF, Function.comp_def] using this.symm
  have h0 := IsGaloisSubTheory.NatDegreeMulLeIsGaloisTheory.cEqZero_5 E h₀ he hL
  funext i
  have hi : algebraMap (𝓞 L) L ((x - y) i) = algebraMap (𝓞 L) L 0 := by
    simpa using congrFun h0 i
  have := FaithfulSMul.algebraMap_injective (𝓞 L) L hi
  exact sub_eq_zero.1 (by simpa using this)

end IntegralIdentityLogCondition_2

end AliasDomTheory

namespace IsGaloisSubTheory
open AliasDomTheory NumberField
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {k : ℕ}

theorem subalgebraIdentity_7 : ∃ C : ℕ, 1 ≤ C ∧ ∀ {k : ℕ}, 1 ≤ k → ∀ (E : h.SupportMonomialDataMatrixExtData k), E.subalgebraMvPolynomial (0, 1) →
    ∀ {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}, h.SubAntiAntitoneErrData E s W → ∀ (n : ℤ) {e : ℕ}, 2 * ∑ v, s v + 1 ≤ e →
      ∃ subalgebraInProof_8 : Matrix (Fin (e + ∑ v, s v)) (Fin e ⊕ (Σ v, Fin (s v))) (𝓞 L),
        Function.Injective (idealMemAdjoin h.ω subalgebraInProof_8).mulVec ∧
        StepLogCondition_2 (intMatrixCast ℚ (idealMemAdjoin h.ω subalgebraInProof_8)) ((C * (2 * E.H) ^ (e + ∑ v, s v - 1) : ℕ) : ℝ) ∧
        ((subInProof_20 E s n e).directSum (BinaryForms.piSubspace fun p : (Σ v, Fin (s v)) =>
            (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ))).map (toF subalgebraInProof_8) =
          subInProof_20 E s (n + 1) (e + ∑ v, s v) := by
  obtain ⟨c0, hc0, hcoord⟩ := reprNonneg h.ω
  set S : ℝ := ∑ d, house ((h.ω d : 𝓞 L) : L) with hS
  refine ⟨⌈c0 * S⌉₊ + 1, by omega, ?_⟩
  intro k _ E h₀ s W hW n e he
  refine ⟨matrixInProof_624 E s e, injectiveMulVec h.ω (injectiveMatrix_27 E h₀ he), ?_, ?_⟩
  · intro p q
    show |(((h.ω.repr (matrixInProof_624 E s e p.1 q.1 * h.ω q.2) p.2 : ℤ) : ℚ) : ℝ)| ≤ _
    rw [Rat.cast_intCast]
    refine (hcoord _ _).trans ?_
    have hg : house ((matrixInProof_624 E s e p.1 q.1 : 𝓞 L) : L) ≤ (2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) := by
      have := congrFun (congrFun (toFEqMatrix_4 E s e) p.1) q.1
      simp only [toF, Matrix.map_apply] at this
      have hx : ((matrixInProof_624 E s e p.1 q.1 : 𝓞 L) : L) = algebraMap (𝓞 L) L (matrixInProof_624 E s e p.1 q.1) := rfl
      rw [hx, this]
      exact houseLeSum E he p.1 q.1
    have hw : house ((h.ω q.2 : 𝓞 L) : L) ≤ S :=
      Finset.single_le_sum (f := fun d => house ((h.ω d : 𝓞 L) : L)) (fun d _ => house_nonneg _)
        (Finset.mem_univ q.2)
    have hm : house (((matrixInProof_624 E s e p.1 q.1 * h.ω q.2 : 𝓞 L)) : L) ≤ (2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) * S := by
      have hmul : (((matrixInProof_624 E s e p.1 q.1 * h.ω q.2 : 𝓞 L)) : L) =
          ((matrixInProof_624 E s e p.1 q.1 : 𝓞 L) : L) * ((h.ω q.2 : 𝓞 L) : L) := by push_cast; rfl
      rw [hmul]
      exact (house_mul_le _ _).trans (mul_le_mul hg hw (house_nonneg _) (by positivity))
    have hceil : c0 * S ≤ ((⌈c0 * S⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.le_ceil (c0 * S)]
    calc c0 * house (((matrixInProof_624 E s e p.1 q.1 * h.ω q.2 : 𝓞 L)) : L)
        ≤ c0 * ((2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) * S) := mul_le_mul_of_nonneg_left hm hc0
      _ = (c0 * S) * (2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) := by ring
      _ ≤ ((⌈c0 * S⌉₊ + 1 : ℕ) : ℝ) * (2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) :=
          mul_le_mul_of_nonneg_right hceil (by positivity)
      _ = _ := by push_cast; ring
  · rw [toFEqMatrix_4]
    have hstepImpl : ∀ p : Σ v, Fin (s v),
        ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ) = ((n + 1 : ℤ) : ℝ) * s p.1 - p.2 := fun p => by
      push_cast
      ring
    simp only [hstepImpl]
    exact IsGaloisSubTheory.NatDegreeMulLeIsGaloisTheory.submoduleSystemEqSum_2 E h₀ hW n he

end IsGaloisSubTheory

namespace SubIsGaloisTheory

alias subalgebraIdentity_7 := IsGaloisSubTheory.subalgebraIdentity_7

end SubIsGaloisTheory
end ZeroFreeHalfPlane.Field

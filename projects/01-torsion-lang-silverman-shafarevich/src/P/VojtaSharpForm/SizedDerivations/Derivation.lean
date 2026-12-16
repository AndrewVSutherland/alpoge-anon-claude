module
public import P.VojtaSharpForm.SizedDerivations.GermSized

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Height Arithmetic.V.EffectiveForm Arithmetic.V.UltrafilterLogDerivatives MvPolynomial
open Arithmetic.WittVectorMethod.NumberFieldSide (MatrixDerivationCondition supportCoeff)
open Arithmetic.V.SharpForm.SizedCommutatorApplyTheory
open Fintype (card)

namespace LiftBoundConditionCondition_2

section Norm
variable {σ : Type}

theorem supportCoeffBound_3 (P Q : MvPolynomial σ ℤ) : supportCoeff (P + Q) ≤ supportCoeff P + supportCoeff Q := by
  classical
  unfold supportCoeff
  calc ∑ m ∈ (P + Q).support, ((P + Q).coeff m).natAbs
      ≤ ∑ m ∈ P.support ∪ Q.support, ((P + Q).coeff m).natAbs :=
        Finset.sum_le_sum_of_subset_of_nonneg support_add (fun _ _ _ => Nat.zero_le _)
    _ ≤ ∑ m ∈ P.support ∪ Q.support, ((P.coeff m).natAbs + (Q.coeff m).natAbs) :=
        Finset.sum_le_sum fun m _ => by
          rw [show (P + Q).coeff m = P.coeff m + Q.coeff m by simp]; exact Int.natAbs_add_le _ _
    _ = ∑ m ∈ P.support, (P.coeff m).natAbs + ∑ m ∈ Q.support, (Q.coeff m).natAbs := by
        rw [Finset.sum_add_distrib]
        congr 1
        · exact (Finset.sum_subset (s₁ := P.support) Finset.subset_union_left
            (fun m _ hm => by simp [MvPolynomial.notMem_support_iff.mp hm])).symm
        · exact (Finset.sum_subset (s₁ := Q.support) Finset.subset_union_right
            (fun m _ hm => by simp [MvPolynomial.notMem_support_iff.mp hm])).symm

theorem supportCoeffIdentity (P : MvPolynomial σ ℤ) : supportCoeff (-P) = supportCoeff P := by
  simp [supportCoeff, support_neg]

theorem supportCoeffEqOne_2 (i : σ) : supportCoeff (X i : MvPolynomial σ ℤ) = 1 := by
  classical
  simp [supportCoeff, support_X, coeff_X]

theorem supportCoeffLeOne_5 (i j : σ) : supportCoeff (X i * X j : MvPolynomial σ ℤ) = 1 := by
  classical
  rw [MvPolynomial.X, MvPolynomial.X, monomial_mul_monomial, mul_one]
  simp [supportCoeff, support_monomial, coeff_monomial]

theorem supportCoeffLeCard_3 {κ : Type} [Fintype κ] :
    supportCoeff (∑ i : κ, X i : MvPolynomial κ ℤ) ≤ card κ := by
  classical
  rw [Finset.card_univ.symm]
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp [supportCoeff]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    exact (supportCoeffBound_3 _ _).trans (by rw [supportCoeffEqOne_2]; omega)

theorem matrixInProof_192 {X M a : ℕ} (hX : 2 ≤ X) (haM : a ≤ M) (P : MvPolynomial σ ℤ)
    (hd : P.totalDegree ≤ 2)
    (hn : supportCoeff P ≤ a + 2) : MatrixDerivationCondition X (size M) P := by
  refine ⟨hd.trans (sizeBound_4 M), hn.trans ?_⟩
  have h1 : M < 2 ^ M := Nat.lt_two_pow_self
  have h2 : 2 ^ M < 2 ^ 2 ^ M := Nat.lt_two_pow_self
  have h3 : size M < X ^ size M := Nat.lt_pow_self (by omega)
  unfold size at h3 ⊢
  omega
end Norm

section CoeffEvalCondition
variable {𝒢 : Germ ℚ} {a X M : ℕ}

theorem sizeDim {M' k k' : ℕ} (h : 𝒢.IntermediateFieldValMaskMaskData a X M k) (ha : a ≤ M')
    (hle : M' + dimInProof a k' ≤ M + dimInProof a k) :
    𝒢.IntermediateFieldValMaskMaskData a X M' k' := by
  obtain ⟨h1, -, h3, h4⟩ := h
  exact ⟨h1, ha, h3, fun H hH hS => h4 H hH ⟨hS.1.trans (sizeBound_2 hle),
    hS.2.trans (Nat.pow_le_pow_right (by omega) (sizeBound_2 hle))⟩⟩

variable (hR : CharZeroGermCondition)
include hR

theorem polynomialIdentity_5 (hs : 𝒢.s ≤ a) (haM : a ≤ M) (hX : 2 ≤ X) (ha : 1 ≤ a) {f g : 𝒢.K}
    (hf : 𝒢.CoeffEvalCondition X M f) (hg : 𝒢.CoeffEvalCondition X M g) : 𝒢.CoeffEvalCondition X (M + dimInProof a 1) (f * g) := by
  have h := (hR ℚ 𝒢 a X M).2.2.2.1 (Fin 2) ![f, g] (MvPolynomial.X 0 * MvPolynomial.X 1) hs haM hX
    (by simp only [Fintype.card_fin]
        exact (Nat.pow_le_pow_right (by norm_num) ha).trans' (by norm_num))
    (fun l => by fin_cases l <;> simpa) (matrixInProof_192 hX haM _ ((totalDegree_mul _ _).trans (by simp))
      (by rw [supportCoeffLeOne_5]; omega))
  simpa using h

theorem dimInProof_12 (hs : 𝒢.s ≤ a) (haM : a ≤ M) (hX : 2 ≤ X) (ha : 1 ≤ a) {f g : 𝒢.K}
    (hf : 𝒢.CoeffEvalCondition X M f) (hg : 𝒢.CoeffEvalCondition X M g) : 𝒢.CoeffEvalCondition X (M + dimInProof a 1) (f - g) := by
  have h := (hR ℚ 𝒢 a X M).2.2.2.1 (Fin 2) ![f, g] (MvPolynomial.X 0 - MvPolynomial.X 1) hs haM hX
    (by simp only [Fintype.card_fin]
        exact (Nat.pow_le_pow_right (by norm_num) ha).trans' (by norm_num))
    (fun l => by fin_cases l <;> simpa) (matrixInProof_192 hX haM _ ((totalDegree_sub _ _).trans (by simp))
      (by rw [sub_eq_add_neg]
          refine (supportCoeffBound_3 _ _).trans ?_
          rw [supportCoeffIdentity, supportCoeffEqOne_2, supportCoeffEqOne_2]
          omega))
  simpa using h

theorem cardMembership_4 (hs : 𝒢.s ≤ a) (haM : a ≤ M) (hX : 2 ≤ X) {κ : Type} [Fintype κ] (hκ : card κ ≤ a)
    {t : κ → 𝒢.K} (ht : ∀ i, 𝒢.CoeffEvalCondition X M (t i)) : 𝒢.CoeffEvalCondition X (M + dimInProof a 1) (∑ i, t i) := by
  have h := (hR ℚ 𝒢 a X M).2.2.2.1 κ t (∑ i, MvPolynomial.X i) hs haM hX
    (hκ.trans Nat.lt_two_pow_self.le) ht
    (matrixInProof_192 hX haM _ ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => by simp))
      (supportCoeffLeCard_3.trans (by omega)))
  simpa using h

theorem dimInProof_15 {f : 𝒢.K} {d : Derivation ℚ 𝒢.K 𝒢.K} (hr : 𝒢.IntermediateFieldValMaskMaskData a X M 2) (hf : 𝒢.CoeffEvalCondition X M f)
    (hd : ∀ i, 𝒢.CoeffEvalCondition X M (d (𝒢.T i))) : 𝒢.CoeffEvalCondition X (M + dimInProof a 2) (d f) :=
  (hR ℚ 𝒢 a X M).2.2.2.2.2.1 f d hr hf hd

theorem addDistinct {f : 𝒢.K} (hr : 𝒢.IntermediateFieldValMaskMaskData a X M 0) (hf : 𝒢.CoeffEvalCondition X M f) : 𝒢.CoeffEvalCondition X (M + 1) f⁻¹ :=
  ((hR ℚ 𝒢 a X M).2.2.2.2.1 f hr hf).2

theorem valuationNeZero {f : 𝒢.K} (hr : 𝒢.IntermediateFieldValMaskMaskData a X M 0) (hf : 𝒢.CoeffEvalCondition X M f) (h : f ≠ 0) :
    𝒢.z.val f ≠ 0 :=
  ((hR ℚ 𝒢 a X M).2.2.2.2.1 f hr hf).1 h

end CoeffEvalCondition


section Values
variable {𝒢 : Germ ℚ}

theorem pointEq {y : 𝒢.K} (h : y ∈ 𝒢.z.A) : 𝒢.z.val y = 𝒢.z.φ ⟨y, h⟩ := by
  simp [PointImpl.val, h]

theorem addNePadicValRat {y y' : 𝒢.K} (h : y ∈ 𝒢.z.A) (h' : y' ∈ 𝒢.z.A) :
    𝒢.z.val (y + y') = 𝒢.z.val y + 𝒢.z.val y' := by
  rw [pointEq h, pointEq h', pointEq (add_mem h h'), ← map_add]; rfl

theorem algebraMapInProof_2 {y y' : 𝒢.K} (h : y ∈ 𝒢.z.A) (h' : y' ∈ 𝒢.z.A) :
    𝒢.z.val (y * y') = 𝒢.z.val y * 𝒢.z.val y' := by
  rw [pointEq h, pointEq h', pointEq (mul_mem h h'), ← map_mul]; rfl

theorem valuationBound_11 {y y' : 𝒢.K} (h : y ∈ 𝒢.z.A) (h' : y' ∈ 𝒢.z.A) :
    𝒢.z.val (y - y') = 𝒢.z.val y - 𝒢.z.val y' := by
  rw [pointEq h, pointEq h', pointEq (sub_mem h h'), ← map_sub]; rfl

theorem valueEqZero_2 : 𝒢.z.val 0 = 0 := by
  rw [pointEq (zero_mem _), ← map_zero 𝒢.z.φ]; rfl

theorem valuationEqOne : 𝒢.z.val 1 = 1 := by
  rw [pointEq (one_mem _), ← map_one 𝒢.z.φ]; rfl

theorem algebraMapEqSum {β : Type} (s : Finset β) {t : β → 𝒢.K} (h : ∀ j, t j ∈ 𝒢.z.A) :
    (∑ j ∈ s, t j) ∈ 𝒢.z.A ∧ 𝒢.z.val (∑ j ∈ s, t j) = ∑ j ∈ s, 𝒢.z.val (t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp [valueEqZero_2]⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨add_mem (h i) ih.1, by rw [addNePadicValRat (h i) ih.1, ih.2]⟩

theorem eqOrNeInvZeroEq {y : 𝒢.K} (h : y ∈ 𝒢.z.A) (h' : y⁻¹ ∈ 𝒢.z.A) : 𝒢.z.val y⁻¹ = (𝒢.z.val y)⁻¹ := by
  by_cases hy : y = 0
  · simp [hy, valueEqZero_2]
  · refine (eq_inv_of_mul_eq_one_right ?_)
    rw [← algebraMapInProof_2 h h', mul_inv_cancel₀ hy, valuationEqOne]

theorem isLocalMem {y : 𝒢.K} (h : y ∈ 𝒢.z.A) (hvImpl : 𝒢.z.val y ≠ 0) : y⁻¹ ∈ 𝒢.z.A :=
  𝒢.isLocal y h hvImpl

theorem nIdentity_39 (n : ℤ) : (n : 𝒢.K) ∈ 𝒢.z.A ∧ 𝒢.z.val (n : 𝒢.K) = n := by
  refine ⟨intCast_mem _ n, ?_⟩
  rw [pointEq (intCast_mem _ n), show (⟨(n : 𝒢.K), intCast_mem _ n⟩ : 𝒢.z.A) = (n : 𝒢.z.A) from
    Subtype.ext (by simp), map_intCast]

theorem rIdentity_5 (q : ℚ) : (q : 𝒢.K) ∈ 𝒢.z.A ∧ 𝒢.z.val (q : 𝒢.K) = q := by
  obtain ⟨hn, hValuationLeOne⟩ := nIdentity_39 (𝒢 := 𝒢) q.num
  obtain ⟨hd, hRangeNotMem⟩ := nIdentity_39 (𝒢 := 𝒢) q.den
  have hd0Impl : 𝒢.z.val ((q.den : ℤ) : 𝒢.K) ≠ 0 := by rw [hRangeNotMem]; exact_mod_cast q.den_ne_zero
  have hi := isLocalMem hd hd0Impl
  have hq : (q : 𝒢.K) = (q.num : 𝒢.K) * ((q.den : ℤ) : 𝒢.K)⁻¹ := by
    rw [Rat.cast_def, div_eq_mul_inv]; norm_cast
  rw [hq]
  refine ⟨mul_mem hn hi, ?_⟩
  rw [algebraMapInProof_2 hn hi, eqOrNeInvZeroEq hd hi, hValuationLeOne, hRangeNotMem]
  push_cast
  rw [← div_eq_mul_inv, Rat.num_div_den]

theorem mulIdentity_741 (q : ℚ) {y : 𝒢.K} (h : y ∈ 𝒢.z.A) :
    (q : 𝒢.K) * y ∈ 𝒢.z.A ∧ 𝒢.z.val ((q : 𝒢.K) * y) = q * 𝒢.z.val y := by
  obtain ⟨hq, hqv⟩ := rIdentity_5 (𝒢 := 𝒢) q
  exact ⟨mul_mem hq h, by rw [algebraMapInProof_2 hq h, hqv]⟩

theorem lamIdentity_33 {β : Type} [Fintype β] (e : β → ℚ) (v : β → Derivation ℚ 𝒢.K 𝒢.K) (y : 𝒢.K) :
    (∑ j, e j • v j) y = ∑ j, (e j : 𝒢.K) * v j y := by
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  simp [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, Rat.smul_def]

theorem aevalAevalEqAlgebraMap {β : Type} [Fintype β] (e : β → ℚ) (v : β → Derivation ℚ 𝒢.K 𝒢.K) {y : 𝒢.K}
    (h : ∀ j, v j y ∈ 𝒢.z.A) :
    (∑ j, e j • v j) y ∈ 𝒢.z.A ∧ 𝒢.z.val ((∑ j, e j • v j) y) = ∑ j, e j * 𝒢.z.val (v j y) := by
  rw [lamIdentity_33]
  obtain ⟨h1, h2⟩ := algebraMapEqSum (𝒢 := 𝒢) Finset.univ fun j => (mulIdentity_741 (e j) (h j)).1
  exact ⟨h1, by rw [h2]; exact Finset.sum_congr rfl fun j _ => (mulIdentity_741 (e j) (h j)).2⟩

theorem detEqMatrix {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n 𝒢.K)
    (h : ∀ i j, M i j ∈ 𝒢.z.A) :
    𝒢.z.val M.det = (M.map 𝒢.z.val).det := by
  let MA : Matrix n n 𝒢.z.A := Matrix.of fun i j => ⟨M i j, h i j⟩
  have hM : M = 𝒢.z.A.subtype.mapMatrix MA := by ext i j; rfl
  have hdetImpl : M.det = 𝒢.z.A.subtype MA.det := by rw [hM, RingHom.map_det]
  have hmem : 𝒢.z.A.subtype MA.det ∈ 𝒢.z.A := MA.det.2
  rw [hdetImpl, pointEq hmem, show (⟨𝒢.z.A.subtype MA.det, hmem⟩ : 𝒢.z.A) = MA.det from rfl,
    RingHom.map_det]
  congr 1
  ext i j
  simp [MA, pointEq (h i j)]

end Values

section SubgroupCoreConditionCondition
variable {K ι : Type} [Field K] [CharZero K] [Fintype ι]

def derivationInProof_100 (f g : ι → K) : Derivation ℚ K K →ₗ[K] K where
  toFun := aevalInProof_2 f g
  map_add' d e := by
    simp only [aevalInProof_2, Derivation.add_apply, add_div, mul_add, Finset.sum_add_distrib]
  map_smul' k d := by
    simp only [aevalInProof_2, Derivation.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem derivationSmulApplyEq (q : ℚ) (d : Derivation ℚ K K) : q • d = (q : K) • d := by
  ext y; simp [Derivation.smul_apply, Rat.smul_def]

theorem aevalIdentity_355 (f g : ι → K) (q : ℚ) (d : Derivation ℚ K K) :
    aevalInProof_2 f g (q • d) = (q : K) * aevalInProof_2 f g d := by
  rw [derivationSmulApplyEq]; exact (derivationInProof_100 f g).map_smul _ _

theorem aevalIdentity_352 (f g : ι → K) {β : Type} (s : Finset β) (d : β → Derivation ℚ K K) :
    aevalInProof_2 f g (∑ j ∈ s, d j) = ∑ j ∈ s, aevalInProof_2 f g (d j) := map_sum (derivationInProof_100 f g) d s

theorem aevalIdentity_233 (f g : ι → K) (d : Derivation ℚ K K) : aevalInProof_2 f g (-d) = -aevalInProof_2 f g d :=
  map_neg (derivationInProof_100 f g) d

theorem aevalIdentity_391 (f g : ι → K) (c : K) (d : Derivation ℚ K K) :
    aevalInProof_2 f (fun i => g i / c) d = c⁻¹ * aevalInProof_2 f g d := by
  simp only [aevalInProof_2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem aevalIdentity_271 {κ' : Type} [Fintype κ'] (f g : ι → K) (f' g' : κ' → K) {β : Type}
    (b : β → Derivation ℚ K K) (h : ∀ x, aevalInProof_2 f g (b x) = aevalInProof_2 f' g' (b x))
    {d : Derivation ℚ K K} (hd : d ∈ Submodule.span K (Set.range b)) :
    aevalInProof_2 f g d = aevalInProof_2 f' g' d :=
  LinearMap.eqOn_span (f := derivationInProof_100 f g) (g := derivationInProof_100 f' g')
    (by rintro _ ⟨x, rfl⟩; exact h x) hd

end SubgroupCoreConditionCondition

section hFInProof_6
variable {𝒢 : Germ ℚ} {κ : Type} [Fintype κ]

theorem aevalEqSum_7 (F G : κ → 𝒢.K) (d : Derivation ℚ 𝒢.K 𝒢.K) (hG : ∀ i, G i ∈ 𝒢.z.A)
    (hd : ∀ i, d (F i) ∈ 𝒢.z.A) (hF : ∀ i, F i ∈ 𝒢.z.A) (hF' : ∀ i, (F i)⁻¹ ∈ 𝒢.z.A) :
    𝒢.z.val (aevalInProof_2 F G d) = ∑ i, 𝒢.z.val (G i) * (𝒢.z.val (d (F i)) / 𝒢.z.val (F i)) := by
  have he : aevalInProof_2 F G d = ∑ i, G i * (d (F i) * (F i)⁻¹) := by simp [aevalInProof_2, div_eq_mul_inv]
  have hm : ∀ i, d (F i) * (F i)⁻¹ ∈ 𝒢.z.A := fun i => mul_mem (hd i) (hF' i)
  rw [he, (algebraMapEqSum Finset.univ fun i => mul_mem (hG i) (hm i)).2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [algebraMapInProof_2 (hG i) (hm i), algebraMapInProof_2 (hd i) (hF' i), eqOrNeInvZeroEq (hF i) (hF' i), div_eq_mul_inv]

theorem submoduleDerivationEqSum (F G : κ → 𝒢.K) (v h : Derivation ℚ 𝒢.K 𝒢.K) (hFInProof_4 : ∀ i, v (G i) ∈ 𝒢.z.A)
    (hFInProof_3 : ∀ i, h (G i) ∈ 𝒢.z.A) (hFInProof_2 : ∀ i, v (F i) ∈ 𝒢.z.A) (hFInProof_5 : ∀ i, h (F i) ∈ 𝒢.z.A)
    (hF : ∀ i, F i ∈ 𝒢.z.A) (hF' : ∀ i, (F i)⁻¹ ∈ 𝒢.z.A) :
    submoduleDerivation F G v h ∈ 𝒢.z.A ∧ 𝒢.z.val (submoduleDerivation F G v h) =
      ∑ i, (𝒢.z.val (h (G i)) * (𝒢.z.val (v (F i)) / 𝒢.z.val (F i)) -
        𝒢.z.val (v (G i)) * (𝒢.z.val (h (F i)) / 𝒢.z.val (F i))) := by
  have he : submoduleDerivation F G v h =
      ∑ i, (h (G i) * (v (F i) * (F i)⁻¹) - v (G i) * (h (F i) * (F i)⁻¹)) := by
    simp [submoduleDerivation, div_eq_mul_inv]
  have hm : ∀ i, h (G i) * (v (F i) * (F i)⁻¹) - v (G i) * (h (F i) * (F i)⁻¹) ∈ 𝒢.z.A := fun i =>
    sub_mem (mul_mem (hFInProof_3 i) (mul_mem (hFInProof_2 i) (hF' i))) (mul_mem (hFInProof_4 i) (mul_mem (hFInProof_5 i) (hF' i)))
  obtain ⟨h1, h2⟩ := algebraMapEqSum Finset.univ hm
  rw [he]
  refine ⟨h1, h2.trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  rw [valuationBound_11 (mul_mem (hFInProof_3 i) (mul_mem (hFInProof_2 i) (hF' i)))
      (mul_mem (hFInProof_4 i) (mul_mem (hFInProof_5 i) (hF' i))),
    algebraMapInProof_2 (hFInProof_3 i) (mul_mem (hFInProof_2 i) (hF' i)), algebraMapInProof_2 (hFInProof_4 i) (mul_mem (hFInProof_5 i) (hF' i)),
    algebraMapInProof_2 (hFInProof_2 i) (hF' i), algebraMapInProof_2 (hFInProof_5 i) (hF' i), eqOrNeInvZeroEq (hF i) (hF' i), div_eq_mul_inv,
    div_eq_mul_inv]

variable {a X M : ℕ} (hR : CharZeroGermCondition)
include hR

theorem dimAeval (hs : 𝒢.s ≤ a) (haM : a ≤ M) (hX : 2 ≤ X) (ha : 1 ≤ a) (hκ : card κ ≤ a)
    (hr : 𝒢.IntermediateFieldValMaskMaskData a X M 2) {F G : κ → 𝒢.K} (hF : ∀ i, 𝒢.CoeffEvalCondition X M (F i)) (hG : ∀ i, 𝒢.CoeffEvalCondition X M (G i))
    {v : Derivation ℚ 𝒢.K 𝒢.K} (hvImpl : ∀ j, 𝒢.CoeffEvalCondition X M (v (𝒢.T j))) :
    𝒢.CoeffEvalCondition X (M + dimInProof a 2 + 4 * dimInProof a 1) (aevalInProof_2 F G v) := by
  have hr0 : 𝒢.IntermediateFieldValMaskMaskData a X M 0 :=
    sizeDim hr haM (by have := dimBound_2 a (show 0 ≤ 2 by omega); omega)
  have h1 : 1 ≤ dimInProof a 2 := oneLeLog_3 a 2
  have hFInProof_2 : ∀ i, 𝒢.CoeffEvalCondition X (M + dimInProof a 2) (v (F i)) := fun i => dimInProof_15 hR hr (hF i) hvImpl
  have hFi : ∀ i, 𝒢.CoeffEvalCondition X (M + dimInProof a 2) (F i)⁻¹ := fun i =>
    sizedInProof_2 (by omega) le_rfl (by omega) (addDistinct hR hr0 (hF i))
  have ht : ∀ i, 𝒢.CoeffEvalCondition X (M + dimInProof a 2 + dimInProof a 1 + dimInProof a 1) (G i * (v (F i) * (F i)⁻¹)) :=
    fun i =>
    polynomialIdentity_5 hR hs (by omega) hX ha (sizedInProof_2 (by omega) le_rfl (by omega) (hG i))
      (polynomialIdentity_5 hR hs (by omega) hX ha (hFInProof_2 i) (hFi i))
  have hsum := cardMembership_4 hR hs (by omega) hX hκ ht
  have he : aevalInProof_2 F G v = ∑ i, G i * (v (F i) * (F i)⁻¹) := by simp [aevalInProof_2, div_eq_mul_inv]
  rw [he]
  exact sizedInProof_2 (by omega) le_rfl (by omega) hsum

theorem dimSubmoduleDerivation (hs : 𝒢.s ≤ a) (haM : a ≤ M) (hX : 2 ≤ X) (ha : 1 ≤ a) (hκ : card κ ≤ a)
    (hr : 𝒢.IntermediateFieldValMaskMaskData a X M 2) {F G : κ → 𝒢.K} (hF : ∀ i, 𝒢.CoeffEvalCondition X M (F i)) (hG : ∀ i, 𝒢.CoeffEvalCondition X M (G i))
    {v h : Derivation ℚ 𝒢.K 𝒢.K} (hvImpl : ∀ j, 𝒢.CoeffEvalCondition X M (v (𝒢.T j)))
    (hh : ∀ j, 𝒢.CoeffEvalCondition X M (h (𝒢.T j))) :
    𝒢.CoeffEvalCondition X (M + dimInProof a 2 + 4 * dimInProof a 1) (submoduleDerivation F G v h) := by
  have hr0 : 𝒢.IntermediateFieldValMaskMaskData a X M 0 :=
    sizeDim hr haM (by have := dimBound_2 a (show 0 ≤ 2 by omega); omega)
  have h1 : 1 ≤ dimInProof a 2 := oneLeLog_3 a 2
  have hFi : ∀ i, 𝒢.CoeffEvalCondition X (M + dimInProof a 2) (F i)⁻¹ := fun i =>
    sizedInProof_2 (by omega) le_rfl (by omega) (addDistinct hR hr0 (hF i))
  have hq : ∀ (d e : Derivation ℚ 𝒢.K 𝒢.K), (∀ j, 𝒢.CoeffEvalCondition X M (d (𝒢.T j))) →
      (∀ j, 𝒢.CoeffEvalCondition X M (e (𝒢.T j))) →
      ∀ i, 𝒢.CoeffEvalCondition X (M + dimInProof a 2 + dimInProof a 1 + dimInProof a 1) (d (G i) * (e (F i) * (F i)⁻¹)) :=
    fun d e hd he i => polynomialIdentity_5 hR hs (by omega) hX ha
      (sizedInProof_2 (by omega) le_rfl (by omega) (dimInProof_15 hR hr (hG i) hd))
      (polynomialIdentity_5 hR hs (by omega) hX ha (dimInProof_15 hR hr (hF i) he) (hFi i))
  have ht := fun i => dimInProof_12 hR hs (by omega) hX ha (hq h v hh hvImpl i) (hq v h hvImpl hh i)
  have hsum := cardMembership_4 hR hs (by omega) hX hκ ht
  have he : submoduleDerivation F G v h =
      ∑ i, (h (G i) * (v (F i) * (F i)⁻¹) - v (G i) * (h (F i) * (F i)⁻¹)) := by
    simp [submoduleDerivation, div_eq_mul_inv]
  rw [he]
  exact sizedInProof_2 (by omega) le_rfl (by omega) hsum

end hFInProof_6

theorem derivationCommutatorApplyEq_2 {K : Type} [Field K] [CharZero K] (q : ℚ) (d e : Derivation ℚ K K) :
    ⁅q • d, e⁆ = q • ⁅d, e⁆ := by
  ext t
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_sub,
    Derivation.map_smul_of_tower]

theorem derivationCommutatorApplyEq_3 {K : Type} [Field K] [CharZero K] (q : ℚ) (d e : Derivation ℚ K K) :
    ⁅d, q • e⁆ = q • ⁅d, e⁆ := by
  ext t
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_sub,
    Derivation.map_smul_of_tower]

theorem aevalIdentity_354 {K κ : Type} [Field K] [CharZero K] [Fintype κ] {r c : ℕ} (f g : κ → K)
    (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ K K)
    (hradImpl : ∀ a x, aevalInProof_2 f g ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0)
    (isUnitComap toExtInProof_23 : Fin r → ℚ) (y y' : Fin c → ℚ) :
    aevalInProof_2 f g ⁅∑ x, Sum.elim isUnitComap y x • b (.inl x), ∑ x, Sum.elim toExtInProof_23 y' x • b (.inl x)⁆ =
      ∑ i, ∑ j, (y i : K) * ((y' j : K) * aevalInProof_2 f g ⁅b (.inl (.inr i)), b (.inl (.inr j))⁆) := by
  have hAevalIdentity_90 : ∀ i a, aevalInProof_2 f g ⁅b (.inl (.inr i)), b (.inl (.inl a))⁆ = 0 := fun i a => by
    rw [← lie_skew, aevalIdentity_233, hradImpl, neg_zero]
  have hinImpl : ∀ d : Derivation ℚ K K, aevalInProof_2 f g ⁅d, ∑ x, Sum.elim toExtInProof_23 y' x • b (.inl x)⁆ =
      ∑ x, ((Sum.elim toExtInProof_23 y' x : ℚ) : K) * aevalInProof_2 f g ⁅d, b (.inl x)⁆ := fun d => by
    rw [lie_sum, aevalIdentity_352]
    exact Finset.sum_congr rfl fun x _ => by rw [derivationCommutatorApplyEq_3, aevalIdentity_355]
  rw [sum_lie, aevalIdentity_352, Fintype.sum_sum_type]
  have h1 : ∀ a, aevalInProof_2 f g
      ⁅Sum.elim isUnitComap y (.inl a) • b (.inl (.inl a)), ∑ x, Sum.elim toExtInProof_23 y' x • b (.inl x)⁆ = 0 := by
    intro a
    rw [derivationCommutatorApplyEq_2, aevalIdentity_355, hinImpl, Finset.sum_eq_zero fun x _ => by rw [hradImpl, mul_zero],
      mul_zero]
  rw [Finset.sum_eq_zero fun a _ => h1 a, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [derivationCommutatorApplyEq_2, aevalIdentity_355, hinImpl, Fintype.sum_sum_type,
    Finset.sum_eq_zero fun a _ => by rw [hAevalIdentity_90, mul_zero], zero_add, Finset.mul_sum]
  rfl

theorem germInProof_3 {ι κ β : Type} [Fintype κ] [Fintype β] [DecidableEq β] {x : ι → ℚ}
    {V : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {G G' : ℝ} (h : ComputableFactorialCondition x V U G) (hle : G' ≤ G) :
    ComputableFactorialCondition x V U G' := by
  obtain ⟨o, h1, h2, h3⟩ := h
  exact ⟨o, h1, hle.trans h2, h3⟩

theorem mulIdentity_773 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) (n : ℤ) (t : K) :
    D (n * t) = n * D t := by
  rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]

theorem mulIdentity_727 {𝒢 : Germ ℚ} (n : ℤ) {y : 𝒢.K} (h : y ∈ 𝒢.z.A) :
    (n : 𝒢.K) * y ∈ 𝒢.z.A ∧ 𝒢.z.val ((n : 𝒢.K) * y) = n * 𝒢.z.val y := by
  have := mulIdentity_741 (𝒢 := 𝒢) (n : ℚ) h
  push_cast at this
  exact this


end LiftBoundConditionCondition_2
end Arithmetic.V.SharpForm

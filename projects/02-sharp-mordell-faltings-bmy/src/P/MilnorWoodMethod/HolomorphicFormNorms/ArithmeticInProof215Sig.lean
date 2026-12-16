import P.MilnorWoodMethod.HolomorphicFormNorms.MapMulAlgEquivEq
import P.MilnorWoodMethod.HolomorphicFormNorms.Forms

noncomputable section

namespace Arithmetic.MilnorWood.FormsL2Norm

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open GenusImpl PointedCurveAlgebra
open Hyperbolic (Space detIdentity)
open GenusImpl PointedCurveAlgebra
open Hyperbolic (Space detIdentity)

namespace arithmeticInProof_215

def idealEqFinrank (Q : ℂ[X]) (n : ℤ) : ℂ := if 0 ≤ n then Q.coeff n.toNat else 0

def sig (p Z : ℂ⸨X⸩) (n : ℤ) : ℂ := -(Z * p ^ (-n - 1)).coeff (-1)

def conv (P : ℂ[X]) (R : ℤ → ℂ) (n : ℤ) : ℂ :=
  ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * R (n - i)

lemma injectiveInProof_12 {P Q : ℂ[X]} (h : idealEqFinrank P = idealEqFinrank Q) : P = Q := by
  ext n
  have := congrFun h n
  simpa [idealEqFinrank] using this

lemma valueEqZero_1403 (Q : ℂ[X]) {n : ℤ} (h : n < 0) : idealEqFinrank Q n = 0 := by
  simp [idealEqFinrank, not_le.mpr h]

lemma valueEqZero_935 (Q : ℂ[X]) {n : ℤ} (h : (Q.natDegree : ℤ) < n) : idealEqFinrank Q n = 0 := by
  unfold idealEqFinrank
  split_ifs with h0
  · apply Polynomial.coeff_eq_zero_of_natDegree_lt; omega
  · rfl

lemma sumIdentity_610 {ι : Type} (s : Finset ι) (P : ι → ℂ[X]) :
    idealEqFinrank (∑ i ∈ s, P i) = ∑ i ∈ s, idealEqFinrank (P i) := by
  funext n
  simp only [idealEqFinrank, Finset.sum_apply]
  split_ifs <;> simp [Polynomial.finsetSum_coeff]

lemma convEqMul (P Q : ℂ[X]) : conv P (idealEqFinrank Q) = idealEqFinrank (P * Q) := by
  funext n
  unfold conv
  rcases lt_or_ge n 0 with hn | hn
  · rw [valueEqZero_1403 _ hn]
    apply Finset.sum_eq_zero
    intro i _
    rw [valueEqZero_1403 _ (by omega), mul_zero]
  · lift n to ℕ using hn
    have hP : P * Q = (∑ i ∈ Finset.range (P.natDegree + 1), C (P.coeff i) * X ^ i) * Q := by
      rw [← Polynomial.as_sum_range_C_mul_X_pow P]
    simp only [idealEqFinrank, Nat.cast_nonneg, if_true, Int.toNat_natCast]
    rw [hP, Finset.sum_mul, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs with h1 h2 h2
    · congr 2; omega
    · omega
    · omega
    · simp

lemma convIdentity_5 (P : ℂ[X]) (R S : ℤ → ℂ) : conv P (R - S) = conv P R - conv P S := by
  funext n
  simp [conv, mul_sub, Finset.sum_sub_distrib]

lemma convEqZero (P : ℂ[X]) : conv P 0 = 0 := by
  funext n
  simp [conv]

lemma sEqZero_10 {D : ℂ[X]} (hD : D ≠ 0) {S : ℤ → ℂ} (N : ℤ) (hS : ∀ n, N ≤ n → S n = 0)
    (h : conv D S = 0) : S = 0 := by
  classical
  by_contra hNeInProof
  have hex : ∃ m, S m ≠ 0 := by
    by_contra h'
    push_neg at h'
    exact hNeInProof (funext h')
  obtain ⟨M, hM, hIdealComap⟩ := Int.exists_greatest_of_bdd (P := fun m => S m ≠ 0)
    ⟨N, fun m hm => by
      by_contra hlt
      push_neg at hlt
      exact hm (hS m hlt.le)⟩ hex
  have hc := congrFun h (M + D.natDegree)
  unfold conv at hc
  rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, add_sub_cancel_right] at hc
  · exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hD) hM hc
  · intro i hi
    rw [Finset.mem_range] at hi
    have : S (M + D.natDegree - i) = 0 := by
      by_contra hc'
      have := hIdealComap _ hc'
      omega
    rw [this, mul_zero]

lemma rIdentity_16 (R : ℤ → ℂ) (N : ℕ) (h1 : ∀ n < 0, R n = 0) (h2 : ∀ n : ℤ, N ≤ n → R n = 0) :
    ∃ Q : ℂ[X], idealEqFinrank Q = R := by
  classical
  refine ⟨∑ i ∈ Finset.range N, C (R i) * X ^ i, funext fun n => ?_⟩
  unfold idealEqFinrank
  split_ifs with hn
  · rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · congr; omega
    · rw [Finset.mem_range] at h
      exact (h2 n (by omega)).symm
  · exact (h1 n (by omega)).symm

lemma yNeOrder_4 {j : ℕ} {y : ℂ⸨X⸩} (h : CoeffCondition_2 j y) : y ≠ 0 ∧ y.order = -(j : ℤ) := by
  have hNeInProof : y ≠ 0 := by
    intro h0
    have := h.1
    rw [h0] at this
    simp at this
  refine ⟨hNeInProof, le_antisymm
    (HahnSeries.order_le_of_coeff_ne_zero (by rw [h.1]; exact one_ne_zero)) ?_⟩
  by_contra hlt
  push_neg at hlt
  have hl := HahnSeries.leadingCoeff_ne_zero.mpr hNeInProof
  rw [HahnSeries.leadingCoeff_eq] at hl
  exact hl (h.2 _ hlt)

lemma orderIdentity_28 {x : ℂ⸨X⸩} (hx : x ≠ 0) (m : ℤ) : (x ^ m).order = m * x.order := by
  have key : ∀ n : ℕ, (x ^ n).order = n * x.order := fun n => by
    simp [HahnSeries.order_pow, nsmul_eq_mul]
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · simpa using key n
  · rw [zpow_neg, zpow_natCast]
    have hp : x ^ n ≠ 0 := pow_ne_zero _ hx
    have h1 := HahnSeries.order_mul hp (inv_ne_zero hp)
    rw [mul_inv_cancel₀ hp, HahnSeries.order_one, key n] at h1
    push_cast
    linarith

section
variable {p : ℂ⸨X⸩}

lemma sigIdentity_10 (Z W : ℂ⸨X⸩) : sig p (Z - W) = sig p Z - sig p W := by
  funext n
  simp [sig, sub_mul, HahnSeries.coeff_sub]
  ring

lemma iccLeLog_4 {ι : Type} (s : Finset ι) (Z : ι → ℂ⸨X⸩) :
    sig p (∑ i ∈ s, Z i) = ∑ i ∈ s, sig p (Z i) := by
  funext n
  simp [sig, Finset.sum_mul, HahnSeries.coeff_sum, Finset.sum_apply]

lemma algebraMapEqCoeff_5 (c : ℂ) (Z : ℂ⸨X⸩) (n : ℤ) :
    (algebraMap ℂ ℂ⸨X⸩ c * Z).coeff n = c * Z.coeff n := by
  rw [HahnSeries.algebraMap_apply']
  simp [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]

lemma sigIdentity_13 (c : ℂ) (W : ℂ⸨X⸩) (n : ℤ) :
    sig p (algebraMap ℂ ℂ⸨X⸩ c * W) n = c * sig p W n := by
  unfold sig
  rw [mul_assoc, algebraMapEqCoeff_5]
  ring

lemma sigIdentity_11 (hp : p ≠ 0) (i : ℕ) (Z : ℂ⸨X⸩) (n : ℤ) :
    sig p (p ^ i * Z) n = sig p Z (n - i) := by
  unfold sig
  rw [mul_comm (p ^ i) Z, mul_assoc, ← zpow_natCast, ← zpow_add₀ hp]
  congr 4
  ring

lemma sigEqConv (hp : p ≠ 0) (P : ℂ[X]) (Z : ℂ⸨X⸩) : sig p (aeval p P * Z) = conv P (sig p Z) := by
  funext n
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_mul, iccLeLog_4, Finset.sum_apply]
  unfold conv
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, mul_assoc, sigIdentity_13, sigIdentity_11 hp]

lemma sigEqZero_4 {k : ℕ} (hp : p ≠ 0) (hk : 0 < k) (hordImpl : p.order = -(k : ℤ)) (Z : ℂ⸨X⸩) :
    ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n → sig p Z n = 0 := by
  by_cases hZImpl : Z = 0
  · exact ⟨0, fun n _ => by simp [sig, hZImpl]⟩
  refine ⟨(-Z.order).toNat, fun n hn => ?_⟩
  unfold sig
  rw [neg_eq_zero]
  apply HahnSeries.coeff_eq_zero_of_lt_order
  rw [HahnSeries.order_mul hZImpl (zpow_ne_zero _ hp), orderIdentity_28 hp, hordImpl]
  have hk1Impl : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have h0 : -Z.order ≤ n := by omega
  have h1 : 0 ≤ n := by omega
  have : (n + 1) * 1 ≤ (n + 1) * (k : ℤ) := mul_le_mul_of_nonneg_left hk1Impl (by omega)
  nlinarith

lemma sigEqZero_2 {A : Subalgebra ℂ ℂ⸨X⸩} {ω : ℂ⸨X⸩} (hCoeffMemComap : p ∈ A)
    (hω : ∀ y ∈ A, (y * ω).coeff (-1) = 0) {y : ℂ⸨X⸩} (hy : y ∈ A) {n : ℤ} (hn : n < 0) :
    sig p (y * ω) n = 0 := by
  unfold sig
  obtain ⟨t, ht⟩ : ∃ t : ℕ, -n - 1 = t := ⟨(-n - 1).toNat, by omega⟩
  rw [ht, zpow_natCast, neg_eq_zero, mul_right_comm]
  exact hω _ (A.mul_mem hy (A.pow_mem hCoeffMemComap t))

end

lemma powerSeriesEqRange {P Q : ℂ[X]} (h : ∀ᶠ T in cofinite, P.eval T = Q.eval T) : P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  have := (Filter.eventually_cofinite.mp h).infinite_compl
  simpa [Set.compl_setOf] using this

lemma ptsEqK_3 (fl : SubalgebraCoeffConditionCondition) {A : Subalgebra ℂ ℂ⸨X⸩} {γ k : ℕ} {φ f : A} (hA : OrderEncardCondition A γ)
    (hk : 0 < k) (hφ : CoeffCondition_2 k φ.1) (hf : CoeffCondition_2 (k + 1) f.1) :
    ∀ᶠ T in cofinite, (pts φ T).ncard = k := by
  obtain ⟨-, ⟨c, hc, -⟩, -, hu⟩ := fl A γ k φ f hA hk hφ hf
  obtain ⟨hsep, hallImpl⟩ := hu 0 (c, Fin.elim0) hc
  refine hsep.mono fun T hT => ?_
  obtain ⟨-, hdegImpl, hbij⟩ := hallImpl T
  rw [(hbij hT).ncard_eq, Set.ncard_eq_toFinset_card', Set.toFinset_card,
    Polynomial.card_rootSet_eq_natDegree hT (IsAlgClosed.splits _), hdegImpl]

lemma trace (tr : SubalgebraCoeffConditionCondition_5) {A : Subalgebra ℂ ℂ⸨X⸩} {γ k : ℕ} {φ f : A} (hA : OrderEncardCondition A γ)
    (hk : 0 < k) (hφ : CoeffCondition_2 k φ.1) (hf : CoeffCondition_2 (k + 1) f.1) (y : A) :
    ∃ Q : ℂ[X], (∀ T, (pts φ T).ncard = k → ∑ᶠ x ∈ pts φ T, x y = Q.eval T) ∧
      sig φ.1 (y.1 * aevalEqPolynomial φ.1) = idealEqFinrank Q := by
  obtain ⟨Q, h1, h2⟩ := tr A γ k φ f y hA hk hφ hf
  refine ⟨Q, h1, funext fun n => ?_⟩
  simp only [sig, idealEqFinrank, h2 n]
  split_ifs <;> simp

lemma wEqZero {A : Subalgebra ℂ ℂ⸨X⸩} {γ k : ℕ} (existsCastSubmatrix : IsAdmissibleSubalgebraCondition) (hA : OrderEncardCondition A γ) (hk : 0 < k)
    {p : ℂ⸨X⸩} (hp : CoeffCondition_2 k p) (w : ℂ⸨X⸩)
    (h : ∀ y ∈ A, ∀ m : ℤ, (w * y * p ^ m).coeff (-1) = 0) : w = 0 := by
  by_contra hw
  obtain ⟨hp0, hpo⟩ := yNeOrder_4 hp
  set o := w.order with ho
  set M : ℕ := o.natAbs + 2 * γ with hM
  have hk1Impl : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have habs : (o.natAbs : ℤ) = |o| := Int.natCast_natAbs o
  have hPrimrecSuccEqZero_4 : -|o| ≤ o := neg_abs_le o
  have hMc : (M : ℤ) = |o| + 2 * γ := by rw [hM]; push_cast; ring
  have hM0Impl : (0 : ℤ) ≤ M := by positivity
  have hMk : (M : ℤ) ≤ k * M := by nlinarith
  have hj : 0 ≤ 1 + o + k * M := by nlinarith [abs_nonneg o]
  have hj2 : ((2 * γ : ℕ) : ℤ) ≤ 1 + o + k * M := by push_cast; nlinarith [abs_nonneg o]
  obtain ⟨y, hyA, hy⟩ := (existsCastSubmatrix.2 A γ hA).1 (1 + o + k * M).toNat (by omega)
  obtain ⟨hy0, hyo⟩ := yNeOrder_4 hy
  have hq0Impl : p ^ (-(M : ℤ)) ≠ 0 := zpow_ne_zero _ hp0
  have hu0 : y * p ^ (-(M : ℤ)) ≠ 0 := mul_ne_zero hy0 hq0Impl
  have hordImpl : w.order + (y * p ^ (-(M : ℤ))).order = -1 := by
    rw [HahnSeries.order_mul hy0 hq0Impl, orderIdentity_28 hp0, hyo, hpo, Int.toNat_of_nonneg hj]
    ring
  have hc := HahnSeries.coeff_mul_order_add_order w (y * p ^ (-(M : ℤ)))
  rw [hordImpl, ← mul_assoc, h y hyA _] at hc
  exact mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hw)
    (HahnSeries.leadingCoeff_ne_zero.mpr hu0) hc.symm

lemma rangeEqIdeal : ArithmeticAbelianHeightsCondition_75 := by
  intro e tr A γ k φ f ω hA hk hφ hf
  classical
  obtain ⟨hConstantCoeffEqZero, hahnSeries_11⟩ := yNeOrder_4 hφ
  have logHeightLeFinrank := ptsEqK_3 e.leadingInProof_2 hA hk hφ hf
  have hφA : φ.1 ∈ A := φ.2
  refine ⟨fun hω => ⟨?_, ?_⟩, ?_⟩
  · intro D hD
    obtain ⟨b, c, hb, hc, transvectionInProof_6⟩ := hD
    have hD0 : D ≠ 0 := by
      obtain ⟨⟨D₀, ⟨hAlgebraMapIdentity_155, hFactorialIdentity⟩, -⟩, -, h3, -⟩ := e.arithmeticCondition_6 A γ k φ f hA hk hφ hf
      obtain ⟨c', hc', h'⟩ := h3 D₀ b hFactorialIdentity hb
      intro hDz
      have h0 : C c' * D₀ = 0 := powerSeriesEqRange ((transvectionInProof_6.and logHeightLeFinrank).mono fun T hT => by
        rw [eval_mul, eval_C, ← h' T hT.2, hT.1, hDz]
        simp)
      rcases mul_eq_zero.mp h0 with h | h
      · exact hc' (Polynomial.C_eq_zero.mp h)
      · exact hAlgebraMapIdentity_155.ne_zero h
    choose subringInProof_7 hPowEqOneLeRpow_3 subringTrace using fun y : A => trace tr hA hk hφ hf y
    let G : Matrix (Fin k) (Fin k) ℂ[X] := Matrix.of fun i i' => subringInProof_7 (b i * b i')
    have hdetImpl : G.det = C c * D := powerSeriesEqRange ((transvectionInProof_6.and logHeightLeFinrank).mono fun T hT => by
      rw [eval_mul, eval_C, ← hT.1, ← Polynomial.coe_evalRingHom, RingHom.map_det]
      unfold cardEqT
      congr 1
      ext i i'
      simp only [G, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
        Polynomial.coe_evalRingHom]
      rw [← hPowEqOneLeRpow_3 _ T hT.2]
      simp_rw [map_mul])
    have hvImpl : ∀ i, ∃ V : ℂ[X], idealEqFinrank V = sig φ.1 ((b i).1 * ω) := fun i => by
      obtain ⟨N, hN⟩ := sigEqZero_4 hConstantCoeffEqZero hk hahnSeries_11 ((b i).1 * ω)
      exact rIdentity_16 _ N (fun n hn => sigEqZero_2 hφA hω (b i).2 hn) hN
    choose v hvImpl using hvImpl
    let p : Fin k → ℂ[X] := C c⁻¹ • Matrix.vecMul v G.adjugate
    have resInProof_17 : ∀ i, ∑ i', p i' * G i' i = D * v i := by
      intro i
      have h1 : Matrix.vecMul p G = D • v := by
        simp only [p, Matrix.smul_vecMul, Matrix.vecMul_vecMul, Matrix.adjugate_mul, hdetImpl,
          Matrix.vecMul_smul, Matrix.vecMul_one, smul_smul]
        rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
      have := congrFun h1 i
      simpa [Matrix.vecMul, dotProduct] using this
    refine ⟨∑ i, aeval φ (p i) * b i, hD0, ?_⟩
    have ha : ((∑ i, aeval φ (p i) * b i : A) : ℂ⸨X⸩) = ∑ i, aeval φ.1 (p i) * (b i).1 := by
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Subalgebra.coe_mul, Polynomial.aeval_subalgebra_coe]
    rw [ha, Polynomial.aeval_subalgebra_coe, ← sub_eq_zero]
    set w := (∑ i, aeval φ.1 (p i) * (b i).1) * aevalEqPolynomial φ.1 - aeval φ.1 D * ω with hw
    have hwb : ∀ i, sig φ.1 (w * (b i).1) = 0 := by
      intro i
      have e1 : w * (b i).1 = ∑ i', aeval φ.1 (p i') * ((b i' * b i).1 * aevalEqPolynomial φ.1)
          - aeval φ.1 D * ((b i).1 * ω) := by
        rw [hw, sub_mul, Finset.sum_mul, Finset.sum_mul]
        congr 1
        · refine Finset.sum_congr rfl fun i' _ => ?_
          rw [Subalgebra.coe_mul]
          ring
        · ring
      have e2 : ∀ i', sig φ.1 (aeval φ.1 (p i') * ((b i' * b i).1 * aevalEqPolynomial φ.1)) =
          idealEqFinrank (p i' * G i' i) := by
        intro i'
        rw [sigEqConv hConstantCoeffEqZero, subringTrace, convEqMul]
        try rfl
      rw [e1, sigIdentity_10, iccLeLog_4, Finset.sum_congr rfl fun i' _ => e2 i', ← sumIdentity_610, resInProof_17,
        sigEqConv hConstantCoeffEqZero, ← hvImpl i, convEqMul, sub_self]
    apply wEqZero e.arithmeticCondition_3 hA hk hφ
    intro y hy m
    obtain ⟨q, hq, -⟩ := hb ⟨y, hy⟩
    have hy' : y = ∑ j, aeval φ.1 (q j) * (b j).1 := by
      have := congrArg Subtype.val hq
      rw [AddSubmonoidClass.coe_finsetSum] at this
      refine Eq.trans this ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Subalgebra.coe_mul, Polynomial.aeval_subalgebra_coe]
    have hs : sig φ.1 (w * y) = 0 := by
      rw [hy', Finset.mul_sum, iccLeLog_4]
      apply Finset.sum_eq_zero
      intro j _
      rw [show w * (aeval φ.1 (q j) * (b j).1) = aeval φ.1 (q j) * (w * (b j).1) by ring,
        sigEqConv hConstantCoeffEqZero, hwb j, convEqZero]
    have h2 := congrFun hs (-m - 1)
    simp only [sig, Pi.zero_apply, neg_eq_zero] at h2
    rwa [show -(-m - 1) - 1 = m by ring] at h2
  · rintro a D y ⟨hD0, hrep⟩
    rw [Polynomial.aeval_subalgebra_coe] at hrep
    obtain ⟨P, hP1, hP2⟩ := trace tr hA hk hφ hf (y * a)
    obtain ⟨N, hN⟩ := sigEqZero_4 hConstantCoeffEqZero hk hahnSeries_11 (y.1 * ω)
    obtain ⟨Q, hQ⟩ := rIdentity_16 (sig φ.1 (y.1 * ω)) N (fun n hn => sigEqZero_2 hφA hω y.2 hn) hN
    have e1 : (y * a).1 * aevalEqPolynomial φ.1 = aeval φ.1 D * (y.1 * ω) := by
      rw [Subalgebra.coe_mul, mul_assoc, hrep]
      ring
    have hPEqAnd : P = D * Q := injectiveInProof_12 (by rw [← hP2, e1, sigEqConv hConstantCoeffEqZero, ← hQ, convEqMul])
    refine ⟨Q, ?_, ?_⟩
    · have h0 := congrFun hQ 0
      simp only [idealEqFinrank, le_refl, if_true, sig] at h0
      rw [div_eq_mul_inv, ← zpow_neg_one]
      simpa using h0
    · refine logHeightLeFinrank.mono fun T hT => ?_
      rw [← eval_mul, ← hPEqAnd, ← hP1 T hT]
      simp_rw [map_mul]
  · rintro a D ⟨hD0, hrep⟩ hByIdentity_112 y hy
    rw [Polynomial.aeval_subalgebra_coe] at hrep
    obtain ⟨Q, hQ⟩ := hByIdentity_112 ⟨y, hy⟩
    obtain ⟨P, hP1, hP2⟩ := trace tr hA hk hφ hf (⟨y, hy⟩ * a)
    have hPEqAnd : P = D * Q := powerSeriesEqRange ((logHeightLeFinrank.and hQ).mono fun T hT => by
      rw [eval_mul, ← hT.2, ← hP1 T hT.1]
      simp_rw [map_mul])
    have e1 : ((⟨y, hy⟩ * a : A) : ℂ⸨X⸩) * aevalEqPolynomial φ.1 = aeval φ.1 D * (y * ω) := by
      show y * a.1 * aevalEqPolynomial φ.1 = _
      rw [mul_assoc, hrep]
      ring
    obtain ⟨N, hN⟩ := sigEqZero_4 hConstantCoeffEqZero hk hahnSeries_11 (y * ω)
    have hz : sig φ.1 (y * ω) - idealEqFinrank Q = 0 := by
      apply sEqZero_10 hD0 (max (N : ℤ) ((Q.natDegree : ℤ) + 1))
      · intro n hn
        simp only [Pi.sub_apply]
        rw [hN n (by omega), valueEqZero_935 Q (by omega), sub_zero]
      · rw [convIdentity_5, ← sigEqConv hConstantCoeffEqZero, ← e1, hP2, convEqMul, hPEqAnd, sub_self]
    have h1 := congrFun hz (-1)
    simp only [Pi.sub_apply, Pi.zero_apply, valueEqZero_1403 Q (show (-1 : ℤ) < 0 by norm_num), sub_zero,
      sig] at h1
    simpa using h1

end arithmeticInProof_215


theorem arithmeticInProof_215 : ArithmeticAbelianHeightsCondition_75 := by
  exact Arithmetic.MilnorWood.FormsL2Norm.arithmeticInProof_215.rangeEqIdeal

end Arithmetic.MilnorWood.FormsL2Norm

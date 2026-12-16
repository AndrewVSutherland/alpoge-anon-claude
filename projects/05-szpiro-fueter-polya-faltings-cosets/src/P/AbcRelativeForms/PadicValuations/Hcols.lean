module
public import P.AbcRelativeForms.MinimalPolynomialModels.MvPolynomial

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.NumberFieldSide
open MvPolynomial IntermediateField

namespace SumImageSumLeSumOfSubsetOfNonnegTheory

section Siegel
variable {X s : ℕ}

theorem hcolsInProof_6 (scaleInProof_6 : MaxDerivationCondition) (hX : 2 ≤ X) {a c : ℕ} {y : integralClosureIntermediateField s} (h : DerivationMvPolynomialCondition X a y) (hac : a ≤ c) :
    DerivationMvPolynomialCondition X c y := (scaleInProof_6 s X a c y y hX).1 h hac

theorem hcolsInProof_7 (scaleInProof_6 : MaxDerivationCondition) (hX : 2 ≤ X) {a c : ℕ} {y y' : integralClosureIntermediateField s} (h : DerivationMvPolynomialCondition X a y)
    (h' : DerivationMvPolynomialCondition X c y') : DerivationMvPolynomialCondition X (a + c) (y * y') := (scaleInProof_6 s X a c y y' hX).2.2.2.1 h h'

theorem numberFieldEqOne_2 : DerivationMvPolynomialCondition X 0 (1 : integralClosureIntermediateField s) := by
  unfold DerivationMvPolynomialCondition
  intro χ r _ _
  simp

theorem succPowSucc_27 (scaleInProof_6 : MaxDerivationCondition) (hX : 2 ≤ X) {a : ℕ} {y : integralClosureIntermediateField s} (h : DerivationMvPolynomialCondition X a y) (n : ℕ) :
    DerivationMvPolynomialCondition X (n * a) (y ^ n) := by
  induction n with
  | zero => simpa using numberFieldEqOne_2
  | succ n ih =>
    rw [pow_succ, show (n + 1) * a = n * a + a by ring]
    exact hcolsInProof_7 scaleInProof_6 hX ih h

theorem cardMembership_35 (scaleInProof_6 : MaxDerivationCondition) (hX : 2 ≤ X) {a : ℕ} {ι : Type} (S : Finset ι) (f : ι → integralClosureIntermediateField s)
    (h : ∀ i ∈ S, DerivationMvPolynomialCondition X a (f i)) : DerivationMvPolynomialCondition X (S.card * a) (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using numberFieldEqOne_2
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, show (S.card + 1) * a = a + S.card * a by ring]
    exact hcolsInProof_7 scaleInProof_6 hX (h i (Finset.mem_insert_self i S)) (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem sizeInProof_2 {σ : Type} {a c : ℕ} (hX : 2 ≤ X) {P : MvPolynomial σ ℤ} (h : MatrixDerivationCondition X a P) (hac : a ≤ c) :
    MatrixDerivationCondition X c P :=
  ⟨h.1.trans hac, h.2.trans (Nat.pow_le_pow_right (by omega) hac)⟩

def hcolsInProof_3 (b : ℕ) : ℕ := 2 * (b + 1) ^ (2 * b + 1)

def hcolsInProof_4 (b : ℕ) : ℕ := b * b + (b + 1) * hcolsInProof_3 b * b

def hcolsInProof_2 (b : ℕ) : ℕ := hcolsInProof_4 b + b

def hcolsInProof_5 (b : ℕ) : ℕ := 3 * (b + 1) * hcolsInProof_3 b + hcolsInProof_2 b

def hcolsInProof (b : ℕ) : ℕ := hcolsInProof_5 b * hcolsInProof_5 b + hcolsInProof_5 b

theorem filterBound_4 {b : ℕ} (hsbImpl : s ≤ b) :
    2 * ((b + 1) * (hcolsInProof_2 b + 1) ^ s) ≤ (hcolsInProof_3 b + 1) ^ (s + 1) := by
  have hD : hcolsInProof_2 b + 1 ≤ (b + 1) ^ 2 * (hcolsInProof_3 b + 1) := by
    have h : (b + 1) ^ 2 * (hcolsInProof_3 b + 1) = hcolsInProof_2 b + 1 + ((b + 1) * hcolsInProof_3 b + b) := by
      unfold hcolsInProof_2 hcolsInProof_4
      ring
    omega
  have hM : hcolsInProof_3 b = 2 * (b + 1) * ((b + 1) ^ 2) ^ b := by
    unfold hcolsInProof_3
    rw [pow_succ, pow_mul]
    ring
  have hcs : ((b + 1) ^ 2) ^ s ≤ ((b + 1) ^ 2) ^ b := Nat.pow_le_pow_right (by positivity) hsbImpl
  calc 2 * ((b + 1) * (hcolsInProof_2 b + 1) ^ s) ≤ 2 * ((b + 1) * ((b + 1) ^ 2 * (hcolsInProof_3 b + 1)) ^ s) := by
        gcongr
    _ = 2 * (b + 1) * ((b + 1) ^ 2) ^ s * (hcolsInProof_3 b + 1) ^ s := by rw [mul_pow]; ring
    _ ≤ 2 * (b + 1) * ((b + 1) ^ 2) ^ b * (hcolsInProof_3 b + 1) ^ s := by gcongr
    _ = hcolsInProof_3 b * (hcolsInProof_3 b + 1) ^ s := by rw [hM]
    _ ≤ (hcolsInProof_3 b + 1) * (hcolsInProof_3 b + 1) ^ s := Nat.mul_le_mul_right _ (Nat.le_succ _)
    _ = (hcolsInProof_3 b + 1) ^ (s + 1) := by ring

theorem tLeMul_2 {m n : ℕ} {a c t : ℝ} (hmn : 2 * m ≤ n) (hm : 0 < m) (ha : a ≤ c) (hc : 1 ≤ c)
    (ht : t ≤ ((n : ℝ) * max 1 a) ^ ((m : ℝ) / ((n : ℝ) - m))) : t ≤ n * c := by
  have hmn' : ((2 * m : ℕ) : ℝ) ≤ n := by exact_mod_cast hmn
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  push_cast at hmn'
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hbase : 1 ≤ (n : ℝ) * max 1 a := by nlinarith [le_max_left 1 a]
  have he : (m : ℝ) / ((n : ℝ) - m) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  calc t ≤ ((n : ℝ) * max 1 a) ^ ((m : ℝ) / ((n : ℝ) - m)) := ht
    _ ≤ ((n : ℝ) * max 1 a) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hbase he
    _ = (n : ℝ) * max 1 a := Real.rpow_one _
    _ ≤ n * c := by
        gcongr
        exact max_le hc ha

theorem pNeAeval (scaleInProof_6 : MaxDerivationCondition) (hHK : DerivationTotalDegreeCondition) (housePhase : IntermediateFieldFiniteDimensional_5)
    {b : ℕ} {Θ : integralClosureIntermediateField s} (v : Option (Fin s) → (fractionRingAlgebraicClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯) (hX : 2 ≤ X) (hsbImpl : s ≤ b)
    (hΘ : DerivationMvPolynomialCondition X b Θ) (hdegImpl : (minpoly (mvPolynomialFractionRing_2 s) Θ).natDegree ≤ b) (hvImpl : ∀ o, ArithmeticSubmoduleMatrixCondition X b (v o)) :
    ∃ P : MvPolynomial (Option (Fin s)) ℤ, P ≠ 0 ∧ MatrixDerivationCondition X (hcolsInProof_5 b) P ∧ aeval v P = 0 := by
  classical
  have hint : IsIntegral (fractionRingAlgebraicClosure s) (Θ : algebraicClosureIntegralClosure s) := Θ.2.tower_top
  haveI : FiniteDimensional (fractionRingAlgebraicClosure s) (fractionRingAlgebraicClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯ := adjoin.finiteDimensional hint
  have hIsIntegralIdentity_15 : IsIntegral (mvPolynomialFractionRing_2 s) Θ := Algebra.IsIntegral.isIntegral Θ
  have hNatDegreeIdentity_3 : (minpoly (fractionRingAlgebraicClosure s) (Θ : algebraicClosureIntegralClosure s)).natDegree ≤ b := by
    refine le_trans (Polynomial.natDegree_le_natDegree (minpoly.min (fractionRingAlgebraicClosure s) (Θ : algebraicClosureIntegralClosure s)
      ((minpoly.monic hIsIntegralIdentity_15).map (algebraMap (mvPolynomialFractionRing_2 s) (fractionRingAlgebraicClosure s))) ?_)) ?_
    · rw [Polynomial.aeval_map_algebraMap, ← Polynomial.aeval_subalgebra_coe, minpoly.aeval]
      rfl
    · rw [(minpoly.monic hIsIntegralIdentity_15).natDegree_map]
      exact hdegImpl
  have hFinrankEqAdjoin : Module.finrank (fractionRingAlgebraicClosure s) (fractionRingAlgebraicClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯ ≤ b := (adjoin.finrank hint).trans_le hNatDegreeIdentity_3
  have hPowBound_100 : (Θ : algebraicClosureIntegralClosure s) ∈ (fractionRingAlgebraicClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯ := mem_adjoin_simple_self (fractionRingAlgebraicClosure s) (Θ : algebraicClosureIntegralClosure s)
  simp only [ArithmeticSubmoduleMatrixCondition] at hvImpl
  choose y z hIsIntegralIdentity hAdjoinMembership_2 fractionInProof hHsizeIdentity_2 hz0Impl hyz using hvImpl
  have hwK : ∀ (k : Fin (b + 1)) (a : Option (Fin s) → Fin (hcolsInProof_3 b + 1)),
      ((Θ ^ (k : ℕ) * ∏ o, y o ^ (a o : ℕ) * z o ^ (hcolsInProof_3 b - a o) : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s) ∈ (fractionRingAlgebraicClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯ := by
    intro k a
    push_cast
    exact mul_mem (pow_mem hPowBound_100 _) (prod_mem fun o _ => mul_mem (pow_mem (hIsIntegralIdentity o) _) (pow_mem (hAdjoinMembership_2 o) _))
  have hwH : ∀ (k : Fin (b + 1)) (a : Option (Fin s) → Fin (hcolsInProof_3 b + 1)),
      DerivationMvPolynomialCondition X (hcolsInProof_4 b) (Θ ^ (k : ℕ) * ∏ o, y o ^ (a o : ℕ) * z o ^ (hcolsInProof_3 b - a o)) := by
    intro k a
    have hfac : ∀ o ∈ (Finset.univ : Finset (Option (Fin s))),
        DerivationMvPolynomialCondition X (hcolsInProof_3 b * b) (y o ^ (a o : ℕ) * z o ^ (hcolsInProof_3 b - a o)) := by
      intro o _
      have h := hcolsInProof_7 scaleInProof_6 hX (succPowSucc_27 scaleInProof_6 hX (fractionInProof o) (a o : ℕ))
        (succPowSucc_27 scaleInProof_6 hX (hHsizeIdentity_2 o) (hcolsInProof_3 b - a o))
      rwa [← add_mul, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (a o).2)] at h
    have h := hcolsInProof_7 scaleInProof_6 hX (succPowSucc_27 scaleInProof_6 hX hΘ (k : ℕ)) (cardMembership_35 scaleInProof_6 hX Finset.univ _ hfac)
    refine hcolsInProof_6 scaleInProof_6 hX h ?_
    rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin]
    have hk : (k : ℕ) ≤ b := Nat.lt_succ_iff.1 k.2
    have h1 : (k : ℕ) * b ≤ b * b := Nat.mul_le_mul_right _ hk
    have h2 : (s + 1) * (hcolsInProof_3 b * b) ≤ (b + 1) * (hcolsInProof_3 b * b) := Nat.mul_le_mul_right _ (by omega)
    calc (k : ℕ) * b + (s + 1) * (hcolsInProof_3 b * b) ≤ b * b + (b + 1) * (hcolsInProof_3 b * b) := Nat.add_le_add h1 h2
      _ = hcolsInProof_4 b := by unfold hcolsInProof_4; ring
  have htrImpl : ∀ (k : Fin (b + 1)) (a : Option (Fin s) → Fin (hcolsInProof_3 b + 1)), ∃ P : mvPolynomialFractionRing_2 s,
      algebraMap (mvPolynomialFractionRing_2 s) (fractionRingAlgebraicClosure s) P = Algebra.trace (fractionRingAlgebraicClosure s) (fractionRingAlgebraicClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯ ⟨_, hwK k a⟩ ∧
        DerivationMvPolynomialCondition X (hcolsInProof_4 b + b) (derivationInProof_4 P) :=
    fun k a => (housePhase X (hcolsInProof_4 b) b s (fractionRingAlgebraicClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯ _ (hwK k a) hX hFinrankEqAdjoin (hwH k a)).2.2.1
  choose P hPtr coeffInProof_61 using htrImpl
  have hPc : ∀ k a, (P k a).totalDegree ≤ hcolsInProof_2 b ∧ ∀ m, ((P k a).coeff m).natAbs ≤ X ^ hcolsInProof_2 b :=
    fun k a => ⟨(hHK X (hcolsInProof_4 b + b) s (P k a) hX (coeffInProof_61 k a)).1,
      (hHK X (hcolsInProof_4 b + b) s (P k a) hX (coeffInProof_61 k a)).2.1⟩
  let A : Matrix (Fin (b + 1) × (Fin s → Fin (hcolsInProof_2 b + 1))) (Option (Fin s) → Fin (hcolsInProof_3 b + 1)) ℤ :=
    Matrix.of fun r a => (P r.1 a).coeff (Finsupp.equivFunOnFinite.symm fun i => ((r.2 i : ℕ)))
  have hrows : Fintype.card (Fin (b + 1) × (Fin s → Fin (hcolsInProof_2 b + 1))) =
      (b + 1) * (hcolsInProof_2 b + 1) ^ s := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have hcols : Fintype.card (Option (Fin s) → Fin (hcolsInProof_3 b + 1)) = (hcolsInProof_3 b + 1) ^ (s + 1) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_option]
  have h2 := filterBound_4 (s := s) hsbImpl
  have hpos : 0 < (b + 1) * (hcolsInProof_2 b + 1) ^ s := by positivity
  obtain ⟨t, ht0Impl, isIntegralInProof_181, subIff_4⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A
    (by rw [hrows, hcols]; omega) (by rw [hrows]; exact hpos)
  have hAn := (Matrix.norm_le_iff (A := A) (by positivity : (0 : ℝ) ≤ ((X ^ hcolsInProof_2 b : ℕ) : ℝ))).2
    fun r a => by
      simp only [A, Matrix.of_apply]
      rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast (hPc r.1 a).2 _
  have hHrowsIdentity := tLeMul_2 (by rw [hrows, hcols]; exact h2) (by rw [hrows]; exact hpos) hAn
    (by exact_mod_cast Nat.one_le_pow _ _ (by omega)) subIff_4
  rw [hcols] at hHrowsIdentity
  have htbImpl : ∀ a, (t a).natAbs ≤ (hcolsInProof_3 b + 1) ^ (s + 1) * X ^ hcolsInProof_2 b := by
    intro a
    have h := (norm_le_pi_norm t a).trans hHrowsIdentity
    rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs] at h
    exact_mod_cast h
  obtain ⟨ex, hHcols⟩ : ∃ ex : (Option (Fin s) → Fin (hcolsInProof_3 b + 1)) → (Option (Fin s) →₀ ℕ),
      ∀ a o, ex a o = a o := ⟨fun a => Finsupp.equivFunOnFinite.symm fun o => (a o : ℕ), fun a o => by simp⟩
  have hex : Function.Injective ex := by
    intro a a' h
    funext o
    have h' := congrArg (fun f : Option (Fin s) →₀ ℕ => f o) h
    simp only [hHcols] at h'
    exact Fin.ext h'
  obtain ⟨P₀, optionEquivLeftInProof_10⟩ : ∃ P₀ : MvPolynomial (Option (Fin s)) ℤ, P₀ = ∑ a, monomial (ex a) (t a) := ⟨_, rfl⟩
  have hcoeff : ∀ a, P₀.coeff (ex a) = t a := by
    intro a
    rw [optionEquivLeftInProof_10, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ ha'
      rw [if_neg fun h => ha' (hex h)]
    · intro h
      exact absurd (Finset.mem_univ a) h
  have hsupp : ∀ m ∈ P₀.support, ∃ a, ex a = m := by
    intro m hm
    by_contra hno
    push_neg at hno
    apply mem_support_iff.1 hm
    rw [optionEquivLeftInProof_10, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    exact Finset.sum_eq_zero fun a _ => if_neg (hno a)
  have hP₀ : P₀ ≠ 0 := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 ht0Impl
    intro h
    apply ha
    rw [← hcoeff a, h]
    simp
  have hSumEqBy_16 : ∀ a, ((ex a).sum fun _ e => e) ≤ (b + 1) * hcolsInProof_3 b := by
    intro a
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp only [hHcols]
    calc ∑ o, ((a o : ℕ)) ≤ ∑ _o : Option (Fin s), hcolsInProof_3 b :=
          Finset.sum_le_sum fun o _ => Nat.lt_succ_iff.1 (a o).2
      _ = (s + 1) * hcolsInProof_3 b := by simp
      _ ≤ (b + 1) * hcolsInProof_3 b := Nat.mul_le_mul_right _ (by omega)
  have hCastRingHomEqTotalDegree : P₀.totalDegree ≤ (b + 1) * hcolsInProof_3 b := by
    rw [totalDegree]
    refine Finset.sup_le fun m hm => ?_
    obtain ⟨a, rfl⟩ := hsupp m hm
    exact hSumEqBy_16 a
  have hl1Impl : supportCoeff P₀ ≤ ∑ a, (t a).natAbs := by
    unfold supportCoeff
    calc ∑ m ∈ P₀.support, (P₀.coeff m).natAbs ≤ ∑ m ∈ Finset.univ.image ex, (P₀.coeff m).natAbs := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun _ _ _ => Nat.zero_le _
          obtain ⟨a, rfl⟩ := hsupp m hm
          exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
      _ = ∑ a, (t a).natAbs := by
          rw [Finset.sum_image fun a _ a' _ h => hex h]
          simp only [hcoeff]
  have finsuppSingle_53 : MatrixDerivationCondition X (hcolsInProof_5 b) P₀ := by
    have h3 : 3 * (b + 1) * hcolsInProof_3 b = (b + 1) * hcolsInProof_3 b + 2 * ((b + 1) * hcolsInProof_3 b) := by ring
    refine ⟨hCastRingHomEqTotalDegree.trans (by unfold hcolsInProof_5; omega), ?_⟩
    have extInProof_17 : hcolsInProof_3 b + 1 ≤ X ^ hcolsInProof_3 b := addLePow_52 hX _
    have hcard : (hcolsInProof_3 b + 1) ^ (s + 1) ≤ X ^ ((b + 1) * hcolsInProof_3 b) := by
      calc (hcolsInProof_3 b + 1) ^ (s + 1) ≤ (X ^ hcolsInProof_3 b) ^ (s + 1) := Nat.pow_le_pow_left extInProof_17 _
        _ = X ^ ((s + 1) * hcolsInProof_3 b) := by rw [← pow_mul, mul_comm]
        _ ≤ X ^ ((b + 1) * hcolsInProof_3 b) :=
          Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega))
    calc supportCoeff P₀ ≤ ∑ a, (t a).natAbs := hl1Impl
      _ ≤ ∑ _a : Option (Fin s) → Fin (hcolsInProof_3 b + 1), (hcolsInProof_3 b + 1) ^ (s + 1) * X ^ hcolsInProof_2 b :=
          Finset.sum_le_sum fun a _ => htbImpl a
      _ = (hcolsInProof_3 b + 1) ^ (s + 1) * ((hcolsInProof_3 b + 1) ^ (s + 1) * X ^ hcolsInProof_2 b) := by
          rw [Finset.sum_const, Finset.card_univ, hcols, smul_eq_mul]
      _ ≤ X ^ ((b + 1) * hcolsInProof_3 b) * (X ^ ((b + 1) * hcolsInProof_3 b) * X ^ hcolsInProof_2 b) := by
          gcongr
      _ = X ^ (2 * ((b + 1) * hcolsInProof_3 b) + hcolsInProof_2 b) := by rw [← pow_add, ← pow_add]; ring_nf
      _ ≤ X ^ hcolsInProof_5 b := Nat.pow_le_pow_right (by omega) (by unfold hcolsInProof_5; omega)
  obtain ⟨y', hy'⟩ : ∃ y' : Option (Fin s) → (fractionRingAlgebraicClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯, ∀ o, ((y' o : (fractionRingAlgebraicClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯) : algebraicClosureIntegralClosure s) = y o :=
    ⟨fun o => ⟨y o, hIsIntegralIdentity o⟩, fun o => rfl⟩
  obtain ⟨z', hz'⟩ : ∃ z' : Option (Fin s) → (fractionRingAlgebraicClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯, ∀ o, ((z' o : (fractionRingAlgebraicClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯) : algebraicClosureIntegralClosure s) = z o :=
    ⟨fun o => ⟨z o, hAdjoinMembership_2 o⟩, fun o => rfl⟩
  obtain ⟨θ, hθ, hPolynomialEqZero_3⟩ : ∃ θ : (fractionRingAlgebraicClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯, θ = AdjoinSimple.gen (fractionRingAlgebraicClosure s) (Θ : algebraicClosureIntegralClosure s) ∧ (θ : algebraicClosureIntegralClosure s) = Θ :=
    ⟨_, rfl, AdjoinSimple.coe_gen _ _⟩
  have hwe : ∀ k a, (⟨_, hwK k a⟩ : (fractionRingAlgebraicClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯) = θ ^ (k : ℕ) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (hcolsInProof_3 b - a o) := by
    intro k a
    apply Subtype.ext
    push_cast [hy', hz', hPolynomialEqZero_3]
    rfl
  have hSummableNormMulPowIdentity : ∀ k : Fin (b + 1), ∑ a, t a • P k a = 0 := by
    intro k
    refine MvPolynomial.ext _ _ fun m => ?_
    rw [show (0 : mvPolynomialFractionRing_2 s).coeff m = 0 by simp, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_smul, smul_eq_mul]
    by_cases hm : ∀ i, m i ≤ hcolsInProof_2 b
    · have mulLeAdd := congrFun isIntegralInProof_181 (k, fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩)
      simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Pi.zero_apply, Fin.val_mk,
        Finsupp.equivFunOnFinite_symm_coe] at mulLeAdd
      rw [← mulLeAdd]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    · push_neg at hm
      obtain ⟨i, hi⟩ := hm
      refine Finset.sum_eq_zero fun a _ => ?_
      have hc : (P k a).coeff m = 0 := by
        by_contra hc
        have h1 := le_totalDegree (mem_support_iff.2 hc)
        have h2 := sumBound_92 m i
        have h3 := (hPc k a).1
        omega
      rw [hc, mul_zero]
  have hTraceIdentity_7 : ∀ k : Fin (b + 1), Algebra.trace (fractionRingAlgebraicClosure s) (fractionRingAlgebraicClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯
      (θ ^ (k : ℕ) * ∑ a, (t a : (fractionRingAlgebraicClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (hcolsInProof_3 b - a o)) = 0 := by
    intro k
    rw [Finset.mul_sum]
    have htermImpl : ∀ a, θ ^ (k : ℕ) * ((t a : (fractionRingAlgebraicClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (hcolsInProof_3 b - a o)) =
        t a • (⟨_, hwK k a⟩ : (fractionRingAlgebraicClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯) := by
      intro a
      rw [hwe, zsmul_eq_mul]
      ring
    simp only [htermImpl, map_sum, map_zsmul, ← hPtr]
    have h := congrArg (algebraMap (mvPolynomialFractionRing_2 s) (fractionRingAlgebraicClosure s)) (hSummableNormMulPowIdentity k)
    simp only [map_sum, map_zsmul, map_zero] at h
    exact h
  have hE : (∑ a, (t a : (fractionRingAlgebraicClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (hcolsInProof_3 b - a o)) = 0 := by
    have hlinImpl : Algebra.traceForm (fractionRingAlgebraicClosure s) (fractionRingAlgebraicClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯
        (∑ a, (t a : (fractionRingAlgebraicClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (hcolsInProof_3 b - a o)) = 0 := by
      refine (adjoin.powerBasis hint).basis.ext fun i => ?_
      rw [PowerBasis.basis_eq_pow, adjoin.powerBasis_gen, Algebra.traceForm_apply, LinearMap.zero_apply, mul_comm,
        ← hθ]
      have hi : (i : ℕ) < b + 1 := by
        have h : (i : ℕ) < (adjoin.powerBasis hint).dim := i.2
        have h' := adjoin.powerBasis_dim hint
        omega
      exact hTraceIdentity_7 ⟨i, hi⟩
    have hnd := traceForm_nondegenerate (fractionRingAlgebraicClosure s) (fractionRingAlgebraicClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯
    have hz : ∀ n, Algebra.traceForm (fractionRingAlgebraicClosure s) (fractionRingAlgebraicClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯
        (∑ a, (t a : (fractionRingAlgebraicClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (hcolsInProof_3 b - a o)) n = 0 :=
      fun n => by rw [hlinImpl]; rfl
    exact hnd.1 _ hz
  have hValuationEqOne_3 : ∀ o, v o * z' o = y' o := fun o => Subtype.ext (by push_cast [hy', hz']; exact hyz o)
  have hHzDistinct : ∀ o, z' o ≠ 0 := by
    intro o h
    apply hz0Impl o
    have h' : ((z' o : (fractionRingAlgebraicClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯) : algebraicClosureIntegralClosure s) = 0 := by rw [h]; rfl
    rw [hz'] at h'
    exact Subtype.ext h'
  have hrel : aeval v P₀ * ∏ o, z' o ^ hcolsInProof_3 b =
      ∑ a, (t a : (fractionRingAlgebraicClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (hcolsInProof_3 b - a o) := by
    rw [optionEquivLeftInProof_10, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [aeval_monomial, eq_intCast, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), mul_assoc,
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun o _ => ?_
    rw [hHcols, ← hValuationEqOne_3 o, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (a o).2)]
  have hprodImpl : ∏ o, z' o ^ hcolsInProof_3 b ≠ 0 := Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (hHzDistinct o)
  exact ⟨P₀, hP₀, finsuppSingle_53, (mul_eq_zero.1 (hrel.trans hE)).resolve_right hprodImpl⟩

end Siegel

end SumImageSumLeSumOfSubsetOfNonnegTheory

open SumImageSumLeSumOfSubsetOfNonnegTheory in
theorem algebraicIndependentElim_3 : MonotoneConditionCondition_7 := by
  intro scaleInProof_6 _ hHK housePhase subfieldInvFun
  refine ⟨hcolsInProof, fun G _ hG X b s Θ 𝒟 v j hX hsbImpl hΘ hdegImpl hvImpl h1 h2 => ?_⟩
  obtain ⟨P₀, hP₀, hs, hPv⟩ := pNeAeval scaleInProof_6 hHK housePhase v hX hsbImpl hΘ hdegImpl hvImpl
  obtain ⟨P, hPs, hMulIdentity_36, hn, hj⟩ := aevalIdentity_205 subfieldInvFun 𝒟.D v j h1 h2 hX P₀ hP₀ hs hPv
  exact ⟨P, sizeInProof_2 hX hPs (hG b), hMulIdentity_36, hn, hj⟩

end Arithmetic.WittVectorMethod.NumberFieldSide

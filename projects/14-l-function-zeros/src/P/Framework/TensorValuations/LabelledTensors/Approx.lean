module

public import P.Framework.TensorValuations.LabelledTensors.CardBound
public import P.Framework.TensorValuations.LabelledTensors.SignTypeCardConditionTransfer
public import P.Framework.TensorValuations.LabelledTensors.QuadraticLeExpOfNonnegExp

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

namespace AccSumPowTheory

noncomputable def expLeY (T : (∀ v, Y v) → ℚ) : ℝ := ∑ y, |(T y : ℝ)|

theorem valueNonneg_35 (T : (∀ v, Y v) → ℚ) : 0 ≤ expLeY T :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem singleLeSumAbsNonnegLe (T : (∀ v, Y v) → ℚ) (y : ∀ v, Y v) : |(T y : ℝ)| ≤ expLeY T :=
  single_le_sum (f := fun y => |(T y : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ y)

theorem powIdentity_108 (n : ℕ) (T : (∀ v, Y v) → ℚ) : expLeY (tensorPower n T) = expLeY T ^ n := by
  simp only [expLeY, tensorPower, Rat.cast_prod, abs_prod, Fintype.sum_pow]
  exact Fintype.sum_equiv (Equiv.piComm _) _ _ fun _ => rfl

theorem expBound_37 (n : ℕ) (T : (∀ v, Y v) → ℚ) : expLeY (tensorPower n T) ≤ Real.exp (expLeY T * n) :=
  (powIdentity_108 n T).le.trans (powLeExp_2 (valueNonneg_35 T) n)

theorem cardIdentity_26 (X : V → Type) [∀ v, Fintype (X v)] (n : ℕ) :
    Fintype.card (∀ v, Fin n → X v) = Fintype.card (∀ v, X v) ^ n := by
  simp [Fintype.card_pi, prod_pow]

def detGtFromBlocks (l m : ℕ) (A : Type) : (Fin l → Fin m → A) ≃ (Fin (l * m) → A) :=
  (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl A))

theorem mulIdentity_342 (l m : ℕ) (T : (∀ v, Y v) → ℚ) (z : ∀ v, Fin l → Fin m → Y v) :
    tensorPower l (tensorPower m T) z = tensorPower (l * m) T fun v => detGtFromBlocks l m _ (z v) := by
  simp only [tensorPower]
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  simp [detGtFromBlocks]

theorem addEqMul_11 (l m r : ℕ) (S : (∀ v, X v) → ℚ) :
    ∃ (g₀ : ∀ v, (Fin (l * m + r) → X v) → Fin r → X v)
      (g₁ : ∀ v, (Fin (l * m + r) → X v) → Fin l → Fin m → X v),
      ∀ x, tensorPower (l * m + r) S x =
        tensorPower r S (fun v => g₀ v (x v)) * tensorPower l (tensorPower m S) fun v => g₁ v (x v) := by
  refine ⟨fun _ x i => x (Fin.natAdd (l * m) i),
    fun _ x i j => x (Fin.castAdd r (finProdFinEquiv (i, j))), fun x => ?_⟩
  simp only [tensorPower, Fin.prod_univ_add]
  refine (mul_comm _ _).trans (congrArg (_ * ·) ?_)
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]

theorem equivIdentity_10 (n : ℕ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ)
    (z : ∀ v, Fin n → X v × Y v) :
    tensorPower n (tensorKroneckerProduct S T) z =
      tensorKroneckerProduct (tensorPower n S) (tensorPower n T) fun v => Equiv.arrowProdEquivProdArrow _ _ _ (z v) := by
  simp [tensorPower, tensorKroneckerProduct, prod_mul_distrib, Equiv.arrowProdEquivProdArrow]

theorem univMemUniv_2 {A : Type} [DecidableEq A] (n : ℕ) :
    tensorPower n (equalityTensor (A := A) (univ : Finset V)) = equalityTensor (A := Fin n → A) univ := by
  funext z
  simp only [tensorPower, equalityTensor, mem_univ, forall_const, prod_ite_zero, prod_const_one, funext_iff]
  exact if_congr ⟨fun h u v i => h i u v, fun h i u v => h u v i⟩ rfl rfl

end AccSumPowTheory

open AccSumPowTheory

variable {O : MemConstMaxMaxData} [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
  {U : (∀ v, Z v) → ℚ}

theorem SignTypeCardCondition.mono {θ acc acc' : ℝ} {J : ℕ} (h : SignTypeCardCondition θ acc J S T)
    (ha : acc ≤ acc') :
    SignTypeCardCondition θ acc' J S T :=
  h.imp fun _ ⟨e, W, hx⟩ => ⟨e, W, fun x => (hx x).trans ha⟩

theorem MemExpCondition.algebraMapIdentity_20 (hT : Integral T)
    (h : ∀ η : ℝ, 0 < η → ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ, n₀ C ≤ n → ∀ θ : ℝ,
      CardAccCondition θ (Real.exp (-C * n)) (Real.exp (η * n)) (Real.exp (Real.exp (η * n)))
        (tensorPower n S) (tensorPower n T)) :
    MemExpCondition O S T := by
  intro η hη
  set η' := η / (2 * Fintype.card V + 3) with existsCongr
  have h0 : 0 < η' := by positivity
  obtain ⟨n₀, hn₀, hh⟩ :=
    (MemConstMaxMaxData.ChainLiftValidData.mulGt_8 (h η' h0) one_le_two).depGt (O.constLe ((9 + 4 / η' ^ 2) / η'))
  refine ⟨n₀, hn₀, fun C hC n hn θ => ?_⟩
  obtain ⟨⟨h2C, hA⟩, hl⟩ := hh C hC n hn
  obtain ⟨a, ha, hd⟩ := expBound_5 h0 hC (by linarith) hl
  obtain ⟨J, hJImpl, hap⟩ := (hA θ).cardBound_74 (hT.finrankEqSubmodule n) a
  refine ⟨J, hJImpl.trans ?_, hap.mono ?_⟩
  · refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a.cast_nonneg ha _)
      (Real.exp_nonneg _)).trans_eq ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add, existsCongr]
    congr 1
    field_simp
    push_cast
    ring
  · simp only [neg_mul]
    linarith [expBound_15 (a := 2 * C * n) (b := C * n) (by nlinarith) le_rfl]

theorem MemExpCondition.depGtConstLe (hT : Integral T) (r : ℝ)
    (h : ∀ η : ℝ, 0 < η → O.ChainLiftValidData fun C n => ∀ θ : ℝ,
      CardAccCondition θ (Real.exp (-C * n)) (Real.exp (η * n)) (Real.exp (r * n)) (tensorPower n S) (tensorPower n T)) :
    MemExpCondition O S T :=
  MemExpCondition.algebraMapIdentity_20 hT fun η hη =>
    ((h η hη).depGt (MemConstMaxMaxData.constLe O (2 * r / η ^ 2))).mono fun _ _ _ hn θ =>
      (hn.1 θ).mono le_rfl le_rfl (Real.exp_le_exp.2 (mulLeExp hη hn.2))

theorem MemExpCondition.approx (h : MemExpCondition O S T) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ η : ℝ, 0 < η → ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ,
    n₀ C ≤ n → ∀ θ : ℝ,
      CardAccCondition θ (Real.exp (-C * n)) (Real.exp (η * n)) (Real.exp (r * n)) (tensorPower n S) (tensorPower n T) := by
  exact ⟨expLeY T, valueNonneg_35 T, fun η hη => MemConstMaxMaxData.ChainLiftValidData.mono (h η hη) fun _ _ n hn θ =>
    let ⟨_, hJImpl, hA⟩ := hn θ
    (hA.accInProof_2 (Real.one_le_exp (mul_nonneg (valueNonneg_35 T) n.cast_nonneg))
      (expBound_37 n T)).mono le_rfl hJImpl le_rfl⟩

end ArithmeticProofFramework

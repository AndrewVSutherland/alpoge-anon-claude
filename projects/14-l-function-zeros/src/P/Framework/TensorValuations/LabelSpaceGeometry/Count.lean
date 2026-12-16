module

public import P.Framework.TensorValuations.LabelSpaceGeometry.ProtectedSub

@[expose] public section

open Finset

namespace ArithmeticProofFramework.ProjectiveVarietiesCondition_2

open AccSumPowTheory

set_option linter.unusedSectionVars false

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem integralInProof_29 {κ : Type} [Fintype κ] [DecidableEq κ] (T : (∀ v, X v) → ℚ) :
    MaxCondition (integralInProof (X := fun _ : κ => X) fun _ => T) (tensorPower (Fintype.card κ) T) :=
  MaxCondition.sub' (fun _ f => f ∘ (Fintype.equivFin κ).symm) fun _ =>
    ((Fintype.equivFin κ).symm.prod_comp _).symm

theorem accInProof (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (n a c : ι → ℕ) :
    MaxCondition (integralInProof fun i => tensorPower (n i) (tensorKroneckerProduct (tensorPower (a i) S) (tensorPower (c i) T)))
      (tensorKroneckerProduct (tensorPower (∑ i, n i * a i) S) (tensorPower (∑ i, n i * c i) T)) := by
  have e (b : ι → ℕ) : (Σ i, Fin (n i) × Fin (b i)) ≃ Fin (∑ i, n i * b i) :=
    Fintype.equivFinOfCardEq (by simp)
  refine MaxCondition.sub' (fun _ z => (fun p => let s := (e a).symm p; (z s.1 s.2.1).1 s.2.2,
    fun q => let s := (e c).symm q; (z s.1 s.2.1).2 s.2.2)) fun x => ?_
  simp only [integralInProof, tensorPower, tensorKroneckerProduct, prod_mul_distrib, ← Fintype.prod_prod_type']
  simp only [← Fintype.prod_sigma']
  rw [← (e a).symm.prod_comp, ← (e c).symm.prod_comp]

def countImpl {j : ℕ} (ω : Fin j → ι) (i : ι) : ℕ := Fintype.card {l // ω l = i}

theorem countEqSum {j : ℕ} (ω : Fin j → ι) (a : ι → ℕ) :
    ∑ i, countImpl ω i * a i = ∑ l, a (ω l) := by
  rw [← Fintype.sum_fiberwise' ω a]
  simp only [sum_const, card_univ, smul_eq_mul, countImpl]

theorem existsCountIntegral {j : ℕ} (ω : Fin j → ι) (B : ι → (∀ v, X v) → ℚ) :
    ∃ g : ∀ v, (Fin j → X v) → ∀ i, Fin (countImpl ω i) → X v, ∀ x,
      integralInProof (X := fun _ => X) (fun l => B (ω l)) x =
        integralInProof (fun i => tensorPower (countImpl ω i) (B i)) fun v => g v (x v) := by
  refine ⟨fun _ f i k => f ((Fintype.equivFin _).symm k).1, fun x => ?_⟩
  simp only [integralInProof, tensorPower]
  rw [← Fintype.prod_fiberwise ω]
  exact prod_congr rfl fun i _ => Fintype.prod_equiv (Fintype.equivFin _) _ _ fun l => by
    rw [Equiv.symm_apply_apply, l.2]

variable [Nonempty V]

theorem expInProof_82 {T : (∀ v, X v) → ℚ} (hT : Integral T ∧ T ≠ 0) {m n : ℕ} (h : m ≤ n) :
    MaxConditionCondition (Real.exp (expLeY T * n)) (tensorPower m T) (tensorPower n T) :=
  (MaxConditionCondition.existsEqAddOfLeNeIff hT.1 hT.2 (singleLeSumAbsNonnegLe T) h).mono ((powLeExp_2 (valueNonneg_35 T) _).trans
    (Real.exp_le_exp.2 (by gcongr; exacts [valueNonneg_35 T, Nat.sub_le n m])))

theorem ProtectedCondition_2.expIntegral {B : ι → (∀ v, X v) → ℚ} {S : (∀ v, Y v) → ℚ} {T : (∀ v, Z v) → ℚ}
    (hS : Integral S ∧ S ≠ 0) (hT : Integral T ∧ T ≠ 0) {a c : ι → ℕ} {K : ι → ℝ} {η H : ℝ}
    (h : ∀ i (n : ℕ), ProtectedCondition_2 (K i * Real.exp (η * n)) (H ^ n) (tensorPower n (B i))
      (tensorPower n (tensorKroneckerProduct (tensorPower (a i) S) (tensorPower (c i) T))))
    {j : ℕ} (ω : Fin j → ι) {α β : ℕ} (hα : ∑ l, a (ω l) ≤ α) (hβ : ∑ l, c (ω l) ≤ β) :
    ProtectedCondition_2 ((∏ i, K i) * Real.exp (η * j)) (H ^ j * (Real.exp (expLeY S * α) * Real.exp (expLeY T * β)))
      (integralInProof (X := fun _ => X) fun l => B (ω l)) (tensorKroneckerProduct (tensorPower α S) (tensorPower β T)) := by
  obtain ⟨g, hg⟩ := existsCountIntegral ω B
  have hj : ∑ i, countImpl ω i = j := by simpa using countEqSum ω fun _ => 1
  refine ((((ProtectedCondition_2.integralInProof fun i => h i (countImpl ω i)).leRfl_5
    (accInProof S T (countImpl ω) a c)).leMulOfOneLeRightZeroLeOne ((expInProof_82 hS ((countEqSum ω a).trans_le hα)).kroneckerMapEqTrace
    (expInProof_82 hT ((countEqSum ω c).trans_le hβ)))).intermediateFieldGt g hg).mono
    (by rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum, ← Nat.cast_sum, hj])
    (by rw [prod_pow_eq_pow_sum, hj])

end ArithmeticProofFramework.ProjectiveVarietiesCondition_2

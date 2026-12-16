module

public import P.VojtaSharpForm.JacobianHeightDescent.System
public import P.ArithmeticVariants.EtaleCoordinateSystems.SupportCoeff

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm.TopologicalSpaceENNRealCondition
open MvPolynomial Arithmetic.V.EffectiveForm
open Arithmetic.WittVectorMethod.NumberFieldSide (supportCoeff)
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst CharZeroMvPolynomialCondition_8)

namespace LiftConditionDimConditionCondition

theorem aevalIdentity_15 {σ υ : Type} (p : σ → ℚ) (x : υ → ℚ) (P : MvPolynomial (σ ⊕ υ) ℤ) :
    aeval x (subst p P) = aeval (Sum.elim p x) P := by
  unfold subst
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P k h =>
    simp only [map_mul, h]
    rcases k with a | b <;> simp

theorem pderivIdentity_5 {σ υ : Type} [DecidableEq υ] (p : σ → ℚ) (i : υ) (P : MvPolynomial (σ ⊕ υ) ℤ) :
    subst p (pderiv (Sum.inr i) P) = pderiv i (subst p P) := by
  unfold subst
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P k h =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, h]
    rcases k with a | b
    · simp
    · by_cases hb : b = i
      · subst hb
        simp
      · have hb' : (Sum.inr b : σ ⊕ υ) ≠ Sum.inr i := fun e => hb (Sum.inr_injective e)
        simp [pderiv_X_of_ne hb', pderiv_X_of_ne hb]

theorem renameIdentity_6 {σ υ renameIdentityMvPolynomial : Type} (p : σ → ℚ) (f : υ → renameIdentityMvPolynomial) (P : MvPolynomial (σ ⊕ υ) ℤ) :
    subst p (rename (Sum.map id f) P) = rename f (subst p P) := by
  unfold subst
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P k h =>
    simp only [map_mul, h]
    rcases k with a | b <;> simp

theorem foldrIdentity_28 {σ υ : Type} [DecidableEq υ] (p : σ → ℚ) (ℓ : List υ) (P : MvPolynomial (σ ⊕ υ) ℤ) :
    subst p (ℓ.foldr (fun i Q => pderiv (Sum.inr i) Q) P) = ℓ.foldr (fun i Q => pderiv i Q) (subst p P) := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => simp only [List.foldr_cons, pderivIdentity_5, ih]

theorem totalDegreeBound_2 {σ υ : Type} (p : σ → ℚ) (P : MvPolynomial (σ ⊕ υ) ℤ) :
    (subst p P).totalDegree ≤ P.totalDegree := by
  unfold subst
  conv_lhs => rw [P.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans (le_totalDegree hm))
  refine (totalDegree_pow _ _).trans ?_
  rcases k with a | b
  · simp
  · simp [totalDegree_X]

theorem foldrLeTotalDegree {α κ : Type} (e : α → κ) (ℓ : List α) (P : MvPolynomial κ ℤ) :
    (ℓ.foldr (fun i Q => pderiv (e i) Q) P).totalDegree ≤ P.totalDegree ∧
      supportCoeff (ℓ.foldr (fun i Q => pderiv (e i) Q) P) ≤ P.totalDegree ^ ℓ.length * supportCoeff P := by
  induction ℓ with
  | nil => simp
  | cons i ℓ ih =>
    refine ⟨(MvPolynomialBoundedDegreeCondition.pderivEqZero _ _).trans ih.1, ?_⟩
    calc supportCoeff (pderiv (e i) (ℓ.foldr (fun i Q => pderiv (e i) Q) P))
        ≤ (ℓ.foldr (fun i Q => pderiv (e i) Q) P).totalDegree * supportCoeff (ℓ.foldr (fun i Q => pderiv (e i) Q) P) :=
          MvPolynomialBoundedDegreeCondition.supportCoeffLeTotalDegree _ _
      _ ≤ P.totalDegree * (P.totalDegree ^ ℓ.length * supportCoeff P) := Nat.mul_le_mul ih.1 ih.2
      _ = P.totalDegree ^ (i :: ℓ).length * supportCoeff P := by rw [List.length_cons, pow_succ]; ring

end LiftConditionDimConditionCondition

open LiftConditionDimConditionCondition in
theorem hzeroHx : LiftConditionDimConditionCondition := by
  intro hCutEqMin σ τ _ _ p U ρ ω H het hNeInProof hzeroImpl
  have hx' : ∃ x' : U → ℚ, (∀ t : U, (t : τ) ∈ (∅ : Finset τ) → x' t = ω t) ∧ aeval x' (subst p H) ≠ 0 := by
    by_contra hc
    push Not at hc
    refine hNeInProof (MvPolynomial.funext fun x => ?_)
    simpa [MvPolynomial.coe_aeval_eq_eval] using hc x (by simp)
  have hvan : aeval (fun t : U => ω t) (subst p H) = 0 := by
    rw [aevalIdentity_15]
    exact hzeroImpl
  obtain ⟨ℓ, j, -, hlen, hHx_4⟩ := hCutEqMin τ ℚ ℚ U ∅ (fun i => subst p (ρ i)) ω (subst p H) het hx' hvan
  have hsize := foldrLeTotalDegree (Sum.inr : U → σ ⊕ U) ℓ H
  have hD : ℓ.length ≤ H.totalDegree := hlen.trans (totalDegreeBound_2 p H)
  refine ⟨j, j.2, rename (Sum.map id Subtype.val) (ℓ.foldr (fun i Q => pderiv (Sum.inr i) Q) H),
    (totalDegree_rename_le _ _).trans hsize.1, ?_, ?_⟩
  · refine (MvPolynomialBoundedDegreeCondition.supportCoeffBound_9 _ _).trans (hsize.2.trans (Nat.mul_le_mul_right _ ?_))
    rcases Nat.eq_zero_or_pos H.totalDegree with h0 | hpos
    · have hl : ℓ.length = 0 := by omega
      rw [h0, hl]
    · exact Nat.pow_le_pow_right hpos hD
  · have hupd : (fun i => subst p (Function.update ρ (j : τ)
        (rename (Sum.map id Subtype.val) (ℓ.foldr (fun i Q => pderiv (Sum.inr i) Q) H)) i)) =
        Function.update (fun i => subst p (ρ i)) (j : τ)
          (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) (subst p H))) := by
      funext i
      rw [Function.apply_update (fun _ => subst p) ρ (j : τ), renameIdentity_6, foldrIdentity_28]
    rw [hupd]
    exact hHx_4

end Arithmetic.V.SharpForm.TopologicalSpaceENNRealCondition

module
public import P.SerreUniformityBounds.WeilRepresentationForms.ArithmeticVariantsCondition3

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open Corollaries Matrix UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace PrimeZModCondition_48

variable {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)

theorem zModIdentity_28 (φ : (Fin 3 → ZMod p) → ℂ) : zMod_13 ρ 1 φ = φ := by
  funext x
  simp only [zMod_13, map_one, Matrix.one_apply, Finset.prod_boole, Finset.mem_univ, true_implies]
  simp [← funext_iff, Finset.sum_ite_eq]

theorem zModIdentity_317 (g : SL(2, ZMod p)) (c : ℂ) (φ : (Fin 3 → ZMod p) → ℂ)
    (x : Fin 3 → ZMod p) : zMod_13 ρ g (fun y => c * φ y) x = c * zMod_13 ρ g φ x := by
  simp only [zMod_13, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem zModIdentity_278 (g : SL(2, ZMod p)) : zMod_13 ρ g (fun _ => 0) = fun _ => 0 := by
  funext x
  simp [zMod_13]

theorem zModIdentity_259 (k : ℤ) (F : (Fin 3 → ZMod p) → ℍ → ℂ) (g : SL(2, ZMod p)) (c : ℂ)
    (γ : SL(2, ℤ)) (x : Fin 3 → ZMod p) (τ : ℍ) :
    ((fun τ => c * zMod_13 ρ g (fun y => F y τ) x) ∣[k] γ) τ =
      c * zMod_13 ρ g (fun y => (F y ∣[k] γ) τ) x := by
  simp only [ModularForm.SL_slash_apply, zMod_13, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

def ZModSpecialLinearGroupCondition (k : ℤ) (F : (Fin 3 → ZMod p) → ℍ → ℂ) (c : ℂ) (γ : SL(2, ℤ)) : Prop :=
  ∀ x τ, (F x ∣[k] γ) τ =
    c * zMod_13 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (fun y => F y τ) x

theorem ZModSpecialLinearGroupCondition.mul (hm : PrimeZModCondition_32) {k : ℤ} {F : (Fin 3 → ZMod p) → ℍ → ℂ} {c d : ℂ}
    {γ δ : SL(2, ℤ)} (hγ : ZModSpecialLinearGroupCondition ρ k F c γ) (hδ : ZModSpecialLinearGroupCondition ρ k F d δ) : ZModSpecialLinearGroupCondition ρ k F (c * d) (γ * δ) := by
  intro x τ
  have hfunImpl : F x ∣[k] γ = fun τ =>
      c * zMod_13 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (fun y => F y τ) x :=
    funext (hγ x)
  rw [SlashAction.slash_mul, hfunImpl, zModIdentity_259]
  simp only [hδ _ τ, zModIdentity_317, map_mul, hm p ρ]
  ring

theorem ZModSpecialLinearGroupCondition.fderivIdentity (hm : PrimeZModCondition_32) {k : ℤ} {F : (Fin 3 → ZMod p) → ℍ → ℂ} {γ : SL(2, ℤ)}
    (hγ : ZModSpecialLinearGroupCondition ρ k F 1 γ) : ZModSpecialLinearGroupCondition ρ k F 1 γ⁻¹ := by
  intro x τ
  have hback : ∀ y, F y τ = zMod_13 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)
      (fun z => (F z ∣[k] γ⁻¹) τ) y := by
    intro y
    have hfunImpl : F y ∣[k] γ = fun τ =>
        1 * zMod_13 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (fun z => F z τ) y :=
      funext (hγ y)
    have h1 : F y = (F y ∣[k] γ) ∣[k] γ⁻¹ := by
      rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
    rw [congrFun h1 τ, hfunImpl, zModIdentity_259, one_mul]
  rw [one_mul, show (fun y => F y τ) = zMod_13 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)
      (fun z => (F z ∣[k] γ⁻¹) τ) from funext hback, ← hm p ρ, ← map_mul, inv_mul_cancel, map_one,
    zModIdentity_28]

theorem modularGroupIdentity_11 : ModularGroup.S * ModularGroup.T * (ModularGroup.S * ModularGroup.T) *
    (ModularGroup.S * ModularGroup.T) = ModularGroup.S * ModularGroup.S := by
  decide

theorem modularGroupEqOne : ModularGroup.S * ModularGroup.S * (ModularGroup.S * ModularGroup.S) = 1 := by
  decide

theorem algebraMapEqOne (hm : PrimeZModCondition_32) {k : ℤ} {F : (Fin 3 → ZMod p) → ℍ → ℂ} {C : ℂ}
    (hNeInProof : ∃ x τ, F x τ ≠ 0) (hT : ZModSpecialLinearGroupCondition ρ k F 1 ModularGroup.T) (hS : ZModSpecialLinearGroupCondition ρ k F C ModularGroup.S) :
    C = 1 := by
  obtain ⟨x₀, τ₀, h₀⟩ := hNeInProof
  have hST := hS.mul ρ hm hT
  have h3 := (hST.mul ρ hm hST).mul ρ hm hST
  rw [modularGroupIdentity_11] at h3
  have h2 := hS.mul ρ hm hS
  set g := SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (ModularGroup.S * ModularGroup.S)
    with hg
  have hinv : ∀ φ, zMod_13 ρ g (zMod_13 ρ g φ) = φ := by
    intro φ
    rw [← hm p ρ, hg, ← map_mul, modularGroupEqOne, map_one, zModIdentity_28]
  obtain ⟨x, hx⟩ : ∃ x, zMod_13 ρ g (fun y => F y τ₀) x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have e := hinv (fun y => F y τ₀)
    rw [funext hcon, zModIdentity_278] at e
    exact h₀ (congrFun e x₀).symm
  have e : C * 1 * (C * 1) * (C * 1) = C * C := mul_right_cancel₀ hx ((h3 x τ₀).symm.trans (h2 x τ₀))
  have aevalEqEvalEval : C ^ 2 * (C - 1) = 0 := by linear_combination e
  rcases mul_eq_zero.1 aevalEqEvalEval with h | h
  · have hC : C = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h
    have hzeroImpl : F x₀ ∣[k] ModularGroup.S = 0 := funext fun τ => by rw [hS, hC, zero_mul]; rfl
    have hback : F x₀ = (F x₀ ∣[k] ModularGroup.S) ∣[k] ModularGroup.S⁻¹ := by
      rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
    rw [hzeroImpl, SlashAction.zero_slash] at hback
    exact absurd (congrFun hback τ₀) h₀
  · exact sub_eq_zero.1 h

end PrimeZModCondition_48

open PrimeZModCondition_48 in
theorem modularGroupOneMul (h : PrimeZModCondition_32) : PrimeZModCondition_48 := by
  intro p _ k ρ F C hNeInProof hT hS γ x τ
  have locInProof_64 : ZModSpecialLinearGroupCondition ρ k F 1 ModularGroup.T := fun x τ => by rw [hT, one_mul]
  have liftInProof_8 : ZModSpecialLinearGroupCondition ρ k F C ModularGroup.S := hS
  obtain rfl := algebraMapEqOne ρ h hNeInProof locInProof_64 liftInProof_8
  have hallImpl : ∀ γ : SL(2, ℤ), ZModSpecialLinearGroupCondition ρ k F 1 γ := by
    intro γ
    have hmem : γ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
      simp [SpecialLinearGroup.SL2Z_generators]
    induction hmem using Subgroup.closure_induction with
    | mem g hg =>
      rcases hg with rfl | rfl
      · exact liftInProof_8
      · exact locInProof_64
    | one =>
      intro x τ
      simp [zModIdentity_28]
    | mul g g' _ _ hg hg' =>
      have hprodImpl := hg.mul ρ h hg'
      rwa [one_mul] at hprodImpl
    | inv g _ hg => exact hg.fderivIdentity ρ h
  rw [hallImpl γ x τ, one_mul]

end Arithmetic.Variants.ModularFormHeights

module
public import P.EffectiveFunctionFields.BirationalPresentations.MvPolynomialCardCondition
public import P.SmallPlaneModels.BranchClasses.TransitionMap
public import P.SmallPlaneModels.BranchClasses.ExpLtMul
import all P.SmallPlaneModels.BranchClasses.ExpLtMul

@[expose] public section

noncomputable section

open ArithmeticProofFramework NumberField Module AbcStatement Arithmetic.V.EffectiveForm
open Arithmetic.modularFormCard (logDiscr)

namespace Arithmetic.CurveReduction

section SubgroupCoreConditionCondition
variable {A φ : Type} [CommRing A]

def PrimeSubmoduleCondition_6 (k : ℕ) (Z : φ → Set A) (β : φ → A) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ x₀ : IsPointWittVectorCondition p A, ∃ Φ : SubfieldCarrier p A, Φ x₀ ≠ 0 ∧
    ∀ f, ∃ r ∈ submoduleInProof_17 p (Z f) (k * p), Φ = depthInProof_2 p (β f) ^ p * r

theorem PrimeSubmoduleCondition_6.mono {k k' : ℕ} {Z : φ → Set A} {β : φ → A} (h : PrimeSubmoduleCondition_6 k Z β) (hk : k ≤ k') :
    PrimeSubmoduleCondition_6 k' Z β := by
  intro p _ hp x₀
  obtain ⟨Φ, mvPowerSeriesConstantCoeff_4, hΦ⟩ := h p (hk.trans_lt hp) x₀
  refine ⟨Φ, mvPowerSeriesConstantCoeff_4, fun f => ?_⟩
  obtain ⟨r, hr, hHahnSeriesIdentity_5⟩ := hΦ f
  exact ⟨r, monotoneInProof_3 le_rfl (Nat.mul_le_mul_right p hk) hr, hHahnSeriesIdentity_5⟩

private def mvPolynomialInProof_964 {ι : Type} {p : ℕ} [Fact p.Prime] {I : Ideal (MvPolynomial ι ℤ)}
    (x : ι → WittVector p (ResidueGeometry.PrimeFieldClosure p)) (hx : AevalCondition_11 I x) : IsPointWittVectorCondition p (MvPolynomial ι ℤ ⧸ I) :=
  Ideal.Quotient.lift I (MvPolynomial.aeval x).toRingHom hx

private theorem mvPolynomialIdentity_380 {ι : Type} {p : ℕ} [Fact p.Prime] {I : Ideal (MvPolynomial ι ℤ)}
    (x : ι → WittVector p (ResidueGeometry.PrimeFieldClosure p)) (hx : AevalCondition_11 I x) (l : ι) :
    mvPolynomialInProof_964 x hx (Ideal.Quotient.mk I (MvPolynomial.X l)) = x l := by
  simp [mvPolynomialInProof_964]

theorem PrimeSubmoduleCondition_6.mvPolynomialIdeal_7 {ι ζ : Type} [Fintype ζ] {I : Ideal (MvPolynomial ι ℤ)} {k : ℕ}
    {Z : φ → Set (MvPolynomial ι ℤ ⧸ I)} {z : φ → ζ → ι} {β : φ → ι}
    (h : PrimeSubmoduleCondition_6 k Z fun f => Ideal.Quotient.mk I (MvPolynomial.X (β f)))
    (hZImpl : ∀ f, Z f ⊆ Set.range fun a => Ideal.Quotient.mk I (MvPolynomial.X (z f a))) :
    PrimeSubfieldCondition_8 I z β k := by
  intro p _ hp x₀ hx₀ _
  obtain ⟨Φ, mvPowerSeriesConstantCoeff_4, hΦ⟩ := h p hp (mvPolynomialInProof_964 x₀ hx₀)
  choose r hr hHahnSeriesIdentity_5 using hΦ
  have hrep : ∀ f, SubmoduleDepSubfieldCondition p (fun a => Ideal.Quotient.mk I (MvPolynomial.X (z f a))) (k : ℝ) (r f) := fun f => by
    have h := submoduleSpanInduction_6 (hZImpl f) (hr f)
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    rwa [Nat.cast_mul, mul_div_assoc, div_self hp0, mul_one] at h
  choose R hR sqrtCard_3 using hrep
  have key : ∀ x (hx : AevalCondition_11 I x) f, mvPolynomialIteratedPreimage p z β R x f = Φ (mvPolynomialInProof_964 x hx) := by
    intro x hx f
    rw [hHahnSeriesIdentity_5 f]
    simp only [mvPolynomialIteratedPreimage, Pi.mul_apply, Pi.pow_apply, depthEqCoeff, sqrtCard_3 f, mvPolynomialIdentity_380]
  refine ⟨R, hR, fun f => ?_, fun x hx _ f f' => by rw [key x hx f, key x hx f']⟩
  rw [key x₀ hx₀ f]
  exact mvPowerSeriesConstantCoeff_4

end SubgroupCoreConditionCondition

end Arithmetic.CurveReduction

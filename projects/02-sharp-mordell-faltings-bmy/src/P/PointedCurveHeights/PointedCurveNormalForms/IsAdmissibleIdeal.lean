import P.PointedCurveHeights.PointedCurveNormalForms.ExtensionsNormalForm
import P.PointedCurveHeights.PointedCurveNormalForms.EvalEvalLeNatDegree
import P.PointedCurveHeights.PointedCurveNormalForms.XNeOrder
import P.PointedCurveHeights.PointedCurveNormalForms.ToFunAdditive
import P.PointedCurveHeights.PointedCurveNormalForms.RingHomLeIdeal

noncomputable section

open scoped LaurentSeries

namespace Arithmetic.MilnorWood.GenusImpl.NormalForms

open MetricBallTheory.IsAlgClosedIsAdmissibleCondition.IsDedekindDomainIffIsDiscreteTheory MetricBallTheory.IsAlgClosedIsAdmissibleCondition.ModEqIffDvdOrderOneTheory MetricBallTheory.IsAlgClosedIsAdmissibleCondition.SingleZeroMulEqSmulLiftTmulTheory
open MetricBallTheory.IsAlgClosedIsAdmissibleCondition.ApplyMkRestrictScalarsEquivSymmMkTheory

theorem isAdmissibleIdeal : ArithmeticGenusCondition_32 := by
  intro s g
  have hfin : ∀ (L : Type) [Field L] (C : MvPolynomialPolynomialConstBallData L g), C.IsAdmissibleImpl → ∀ x : C.ring, x ≠ 0 →
      Module.Finite L (C.ring ⧸ Ideal.span {x}) := fun L _ C hC x hx =>
    (idealLeOrder s.extensionsInProof C hC x hx).1
  have hcrit : ∀ (L : Type) [Field L] [IsAlgClosed L] (C : MvPolynomialPolynomialConstBallData L g), C.IsAdmissibleImpl →
      (IsIntegrallyClosed C.ring ↔ ∀ χ : C.ring →ₐ[L] L, ∃ y ∈ RingHom.ker χ,
        RingHom.ker χ ≤ Ideal.span {y} ⊔ RingHom.ker χ ^ 2) := by
    intro L _ _ C hC
    have := isNoetherianRingInProof s.genusInProof C hC
    exact isIntegrallyClosedIffRingHom (hfin L C hC) (notIsField s.extensionsInProof C hC)
  refine ⟨fun L _ _ C hC => ⟨hcrit L C hC, fun χ => ?_, fun a y hy hya => ?_⟩, ?_⟩
  · have := isNoetherianRingInProof s.genusInProof C hC
    exact ringHomBound_5 (notIsField s.extensionsInProof C hC) χ
  · obtain ⟨h1, h2⟩ := idealLeOrder s.extensionsInProof C hC y hy
    rw [hya, neg_neg, Int.toNat_natCast] at h2
    exact evalEvalLeNatDegree y a h2
  · intro R _ C hC hS L _ _ ρ
    have hC' : (C.map ρ).IsAdmissibleImpl := ((s.genusInProof R g C hC).2.2.2.2.2.1 L ρ).1
    have : Algebra.FormallySmooth R C.ring := hS.formallySmooth
    have := formallySmoothInProof_6 C hC ρ
    refine (hcrit L (C.map ρ) hC').2 fun χ => ?_
    obtain ⟨x, hx, hx0, hxo⟩ := xNeOrder_2 s.genusInProof (C.map ρ) hC' χ
    refine ringHomLeIdeal_4 χ x hx (2 * g + 1) fun N _ => ?_
    obtain ⟨h1, h2⟩ := idealLeOrder s.extensionsInProof (C.map ρ) hC' (x ^ N) (pow_ne_zero N hx0)
    refine ⟨h1, h2.trans (le_of_eq ?_)⟩
    have hpowImpl : (x ^ N).1.order = N • x.1.order := by
      rw [SubmonoidClass.coe_pow]; exact HahnSeries.order_pow _ _
    have h3 : -(N • -(((2 * g + 1 : ℕ) : ℤ))) = ((N * (2 * g + 1) : ℕ) : ℤ) := by
      rw [nsmul_eq_mul]; push_cast; ring
    rw [hpowImpl, hxo, h3, Int.toNat_natCast]

end Arithmetic.MilnorWood.GenusImpl.NormalForms

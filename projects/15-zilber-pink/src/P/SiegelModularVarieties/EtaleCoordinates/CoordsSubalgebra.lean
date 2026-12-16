import Mathlib
import P.SiegelModularVarieties.EtaleCoordinates.EtaleCoordinates
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelModularVarieties.SequenceOfBlowupsCondition

private theorem mvPolynomialIdentity_498 {X ι : Type} (S : Subalgebra ℂ (X → ℂ)) (f : ι → S)
    (P : MvPolynomial ι ℂ) (x : X) :
    (MvPolynomial.aeval f P : S).1 x = MvPolynomial.eval (fun i => (f i).1 x) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private def subalgebraInProof_190 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {d : Type}
    (D : Set E) (a : E → d → ℂ) (h0 : inlInr_2) : Subalgebra ℂ (D → ℂ) where
  carrier := {s | ∃ F : E → ℂ, AnalyticOnNhd ℂ F D ∧ PolynomialMvPolynomialCondition_2 D a F ∧ ∀ w : D, s w = F w}
  mul_mem' := by
    rintro s t ⟨F, hF, relIntermediateField, iooCarrier⟩ ⟨G, hG, aG, hDLeG⟩
    exact ⟨fun w => F w * G w, hF.mul hG, ((h0 E d D a).2.2.1 F G relIntermediateField aG).2,
      fun w => by simp [iooCarrier, hDLeG]⟩
  add_mem' := by
    rintro s t ⟨F, hF, relIntermediateField, iooCarrier⟩ ⟨G, hG, aG, hDLeG⟩
    exact ⟨fun w => F w + G w, hF.add hG, ((h0 E d D a).2.2.1 F G relIntermediateField aG).1,
      fun w => by simp [iooCarrier, hDLeG]⟩
  algebraMap_mem' := by
    intro c
    refine ⟨fun _ => c, analyticOnNhd_const, ?_, fun w => rfl⟩
    simpa using (h0 E d D a).2.1 (MvPolynomial.C c)

private theorem noZeroDivisorsSubalgebra {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {d : Type} {D : Set E} (a : E → d → ℂ) (h0 : inlInr_2) (hD : IsOpen D)
    (hc : IsPreconnected D) : NoZeroDivisors (subalgebraInProof_190 D a h0) := by
  refine ⟨fun {s t} hst => ?_⟩
  by_contra hNeInProof
  push Not at hNeInProof
  obtain ⟨hs, ht⟩ := hNeInProof
  obtain ⟨F, hF, -, iooCarrier⟩ := s.2
  obtain ⟨G, hG, -, hDLeG⟩ := t.2
  obtain ⟨finsuppStrictBound, hw0⟩ : ∃ w : D, F w ≠ 0 := by
    by_contra h
    push Not at h
    exact hs (Subtype.ext (funext fun w => by simp [iooCarrier, h]))
  have mvPolynomialEval_42 : G =ᶠ[𝓝 (finsuppStrictBound : E)] 0 := by
    filter_upwards [(hF finsuppStrictBound finsuppStrictBound.2).continuousAt.eventually_ne hw0, hD.mem_nhds finsuppStrictBound.2] with w h1 h2
    have hprodImpl := congrFun (congrArg Subtype.val hst) ⟨w, h2⟩
    simp only [Subalgebra.coe_mul, Pi.mul_apply, iooCarrier, hDLeG, ZeroMemClass.coe_zero, Pi.zero_apply,
      mul_eq_zero] at hprodImpl
    exact hprodImpl.resolve_left h1
  have hG0Impl := hG.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc finsuppStrictBound.2 mvPolynomialEval_42
  exact ht (Subtype.ext (funext fun w => by simpa [hDLeG] using hG0Impl w.2))

theorem coordsSubalgebra : InlInrElimCondition := by
  intro h0 E _ _ d κ D a ξ φ R hD hc ha hξ ⟨finsuppStrictBound, hw0, hR⟩ oneLeExpExp
  classical
  have hdom := noZeroDivisorsSubalgebra a h0 hD hc
  let coords : d → subalgebraInProof_190 D a h0 := fun i =>
    ⟨fun w => a w i, fun w => a w i, ha i,
      by simpa using (h0 E d D a).2.1 (MvPolynomial.X i), fun _ => rfl⟩
  let rangeEqTop : κ → subalgebraInProof_190 D a h0 := fun k =>
    ⟨fun w => ξ w k, fun w => ξ w k, (hξ k).1, (hξ k).2, fun _ => rfl⟩
  let _ : Algebra (MvPolynomial d ℂ) (subalgebraInProof_190 D a h0) :=
    (MvPolynomial.aeval coords).toRingHom.toAlgebra
  let point : D → subalgebraInProof_190 D a h0 →+* ℂ := fun w =>
    (Pi.evalRingHom (fun _ : D => ℂ) w).comp (subalgebraInProof_190 D a h0).val.toRingHom
  have hnInProof : ∀ w x, point w x = x.1 w := fun _ _ => rfl
  have hcoords : ∀ w, (point w).comp (algebraMap (MvPolynomial d ℂ) _) =
      MvPolynomial.eval (a w) := fun w => RingHom.ext fun P => by
    simp only [RingHom.coe_comp, Function.comp_apply, hnInProof, RingHom.algebraMap_toAlgebra,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact mvPolynomialIdentity_498 _ coords P w
  have submoduleSpanInProof_54 : ∀ w, (point w).comp (MvPolynomial.aeval rangeEqTop).toRingHom =
      MvPolynomial.eval (ξ w) := fun w => RingHom.ext fun P => by
    simp only [RingHom.coe_comp, Function.comp_apply, hnInProof, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    exact mvPolynomialIdentity_498 _ rangeEqTop P w
  have arithmeticCondition_167 : ∀ (w : D) (p : Polynomial (MvPolynomial d ℂ)) (x : subalgebraInProof_190 D a h0),
      (Polynomial.aeval x p).1 w = subInProof_4 p (a w) (x.1 w) := by
    intro w p x
    rw [← hnInProof, Polynomial.aeval_def, Polynomial.hom_eval₂, hcoords, subInProof_4, Polynomial.eval_map,
      hnInProof]
  have : Algebra.IsAlgebraic (MvPolynomial d ℂ) (subalgebraInProof_190 D a h0) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨F, -, ⟨P, hP0, hP⟩, iooCarrier⟩ := x.2
    refine ⟨P, hP0, Subtype.ext (funext fun w => ?_)⟩
    rw [arithmeticCondition_167, iooCarrier]
    exact hP w w.2
  set f := R.map (MvPolynomial.aeval rangeEqTop).toRingHom with hf
  have hPreEqConstantCoeff : ∀ w, f.map (point w) = R.map (MvPolynomial.eval (ξ w)) := fun w => by
    rw [hf, Polynomial.map_map, submoduleSpanInProof_54]
  have rEqZero : f ≠ 0 := by
    intro h
    apply hR
    rw [← hPreEqConstantCoeff ⟨finsuppStrictBound, hw0⟩, h, Polynomial.map_zero]
  obtain ⟨g, hg0, q, hq⟩ := Polynomial.exists_dvd_map_of_isAlgebraic (R := MvPolynomial d ℂ) rEqZero
  refine ⟨g, hg0, fun w hw => ?_⟩
  have hmapImpl := congrArg (fun p => (p.map (point ⟨w, hw⟩)).eval (φ w)) hq
  simp only [Polynomial.map_map, hcoords, Polynomial.map_mul, Polynomial.eval_mul, hPreEqConstantCoeff] at hmapImpl
  rw [subInProof_4, hmapImpl]
  have := oneLeExpExp w hw
  rw [subInProof_4] at this
  rw [this, zero_mul]

end SiegelModularVarieties.SequenceOfBlowupsCondition

import P.PadicFrobeniusMethod.WeightSupportedMatrices.LeJacobsonBotPad
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.XM
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MatrixSubring
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.FrobeniusLifts
open Matrix Filter PureShimura.PadicFrobenius PureShimura.PadicFrobenius.FrobeniusMatrices
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l m m' m'' p : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ Λ' : ChevalleyGroups.LtImpl l} {R R' R'' A A' : Type} [CommRing R] [CommRing R']
  [CommRing R''] [CommRing A] [CommRing A'] {a : HasDerivAtCondition n m R} {b : HasDerivAtCondition n m' R'} {I : Ideal A} {π : A} {x x' x'' : R →+* A}
  {Y Y' : FlipCondition n A} {u : Fin m → A}
namespace PadEtaleLamValuationBoundLeData
variable (o : PadEtaleLamValuationBoundLeData p H Λ a)
include o
variable (hp : p.Prime) (h : RangeIsAlgClosedCondition p I π)
include hp h
variable (minpolyIdentity : distLeAdd (.span {π}) x x')
include minpolyIdentity
variable (t : PrimrecPrimrecRelCondition H a I x x' Y)
include t
end PadEtaleLamValuationBoundLeData
theorem instMaxMinpolyIdentity : MvPolynomialTopCondition_4 := fun _ _ H s => (matrixSubring_2 s).instMaxInProof fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ I π x x' h minpolyIdentity => by
  have o := valuationBound_17 ok
  refine ⟨o.existsValuationBoundX hp h minpolyIdentity, fun Y t => ?_⟩
  obtain ⟨b1Impl, b2Impl⟩ := o.subalgebraIdeal hp h minpolyIdentity t
  have := h.2.2.1
  exact ⟨b1Impl, fun i j => Ideal.mem_span_singleton.2 (b2Impl i j), fun e => ((g.2 p μ hp l w).2 A I this h.2.2.2.1).existsUnivIdentityConvLhs h.1
    (IsAdicComplete.le_jacobson_bot I h.2.2.2.1) b1Impl (low (e ▸ b2Impl)), fun _ _ => o.xInProof_3 hp h minpolyIdentity t⟩⟩
theorem onePosMinpolyIdentity : MvPolynomialTopCondition_9 := fun _ _ _ _ => ⟨1, one_pos, fun _ _ _ hp _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ _ amInProof fl _ _ _ _ _ _ h minpolyIdentity t =>
  (valuationBound_17 ok).mulIdentity_154 hp h minpolyIdentity t (valuationBound_17 amInProof) fl⟩
theorem instMaxValuationBound : MvPolynomialTopCondition_2 := fun _ _ H s => (matrixSubring_2 s).instMaxInProof fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ φ x pa natDegreeEqQ => by
  have o := valuationBound_17 ok
  have h := spanInProof_2 hp (by have := (g.2 p μ hp l w).1; omega) pa
  have minpolyIdentity := fun x : R →+* A => spanInProof_3 (x := x) natDegreeEqQ ok.pad.2
  have := pa.2
  obtain ⟨Y, t, un⟩ := o.existsValuationBoundX hp h (minpolyIdentity x)
  refine ⟨⟨_, ⟨Y, t, rfl⟩, fun _ ⟨Y', t', e⟩ => un Y' t' ▸ e⟩, ?_⟩
  rintro _ ⟨Y, t, rfl⟩
  obtain ⟨b1Impl, b2Impl⟩ := o.subalgebraIdeal hp h (minpolyIdentity x) t
  obtain ⟨Y', c1, c2⟩ := ((g.2 p μ hp l w).2 A _ this h.2.2.2.1).existsUnivIdentityConvLhs h.1 (IsAdicComplete.le_jacobson_bot _ h.2.2.2.1) b1Impl (low b2Impl)
  obtain ⟨k, k1Impl, k2Impl⟩ := ok.wn
  refine ⟨⟨_, addMemIsUnitNonsingInvIff c1 (aevalIdentity_7 k1Impl x), by rw [k2Impl, Matrix.map_mul, derivationSubmoduleIdentity, ← mul_assoc, c2, mul_assoc]⟩, fun d => flatInProof_2
    (o.flat_map h.2.2.2.1 (flatStarIdentity ok) d) (o.keyMinpolyIdentity hp h (minpolyIdentity x) t (d.map_natCast p) (idealMembership_6 d)), ?_⟩
  rintro x' _ Z ⟨Y₁, t₁, rfl⟩ z
  have prodEqMul : distLeAdd _ (x.comp a.φ) (x'.comp a.φ) := fun f => z.1 (a.φ f)
  obtain ⟨Y₂, t₂, -⟩ := o.existsValuationBoundX hp h prodEqMul
  have z' := elimMono_2 φ (atomBound φ) z
  have t₃ := o.xInProof_3 hp h prodEqMul t₂ (minpolyIdentity x') t₁
  rw [CommuteIsHomogeneousCondition, mul_assoc, ← o.mulIdentity_154 hp h z.1 z o (flatStarIdentity ok) t₂, ← mul_assoc, ← mul_assoc,
    (o.existsValuationBoundX hp h t₃.1).unique t₃ (o.xInProof_3 hp h (minpolyIdentity x) t z'.1 z')]⟩
theorem instMaxElim : MvPolynomialTopCondition_6 := fun _ _ H s => (matrixSubring_2 s).instMaxInProof fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ I π x h =>
  have := h.2.2.1
  have G := (g.2 p μ hp l w).2 A I this h.2.2.2.1
  ⟨ok.flipCondition.elim fun e he => (valuationBound_17 ok).existsIdealSpan_2 hp h G e he x, fun _ => G.existsIdealQuotient h.2.1 (IsAdicComplete.le_jacobson_bot I h.2.2.2.2.1)⟩⟩
end PureShimura.FrobeniusLifts

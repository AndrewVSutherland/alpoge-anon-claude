module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.MvPolynomialIsHomogeneousCondition6Mono
public import P.EffectiveFaltingsCosets.AdditionLawLogForms.RestrictScalarsSpecialises
public import P.EffectiveFaltingsCosets.AdditionLawLogForms.ValueEqZero
public import P.EffectiveFaltingsCosets.AdditionLawLogForms.HomogeneousEqPointSubmodule

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

namespace PointConditionCondition_4

def InjectiveCondition_9 (E : Type) [Field E] {σ K : Type} [Field K] [Algebra E K] (W : σ → K) (w : σ → E) : Prop :=
  ∃ (B : Type) (_ : CommRing B) (_ : Algebra E B) (ι : B →ₐ[E] K) (φ : B →ₐ[E] E) (u : σ → B),
    Function.Injective ι ∧ (∀ l, ι (u l) = W l) ∧ ∀ l, φ (u l) = w l

variable {E : Type} [Field E] {σ τ K L M : Type} [Field K] [Field L] [Field M] [Algebra E K] [Algebra E L]
  [Algebra E M]

theorem aevalIdentity_27 {B C : Type} [CommRing B] [CommRing C] [Algebra E B] [Algebra E C] (f : B →ₐ[E] C)
    (u : σ → B) (q : MvPolynomial σ E) : aeval (fun l => f (u l)) q = f (aeval u q) := by
  exact (DFunLike.congr_fun (MvPolynomial.comp_aeval u f) q).symm

theorem InjectiveCondition_9.aevalIdentityMapZero_2 {W : σ → K} {w : σ → E} (h : InjectiveCondition_9 E W w) : MvPolynomialAevalCondition_3 E W w := by
  obtain ⟨B, _, _, ι, φ, u, hι, hW, hw⟩ := h
  intro q hq
  have e1 : W = fun l => ι (u l) := funext fun l => (hW l).symm
  have e2 : w = fun l => φ (u l) := funext fun l => (hw l).symm
  rw [e1, aevalIdentity_27] at hq
  rw [e2, aevalIdentity_27, hι (hq.trans (map_zero ι).symm), map_zero]

theorem InjectiveCondition_9.aeval {W : σ → K} {w : σ → E} (h : InjectiveCondition_9 E W w) (f : τ → MvPolynomial σ E) :
    InjectiveCondition_9 E (fun t => MvPolynomial.aeval W (f t)) (fun t => MvPolynomial.aeval w (f t)) := by
  obtain ⟨B, _, _, ι, φ, u, hι, hW, hw⟩ := h
  refine ⟨B, inferInstance, inferInstance, ι, φ, fun t => MvPolynomial.aeval u (f t), hι, fun t => ?_, fun t => ?_⟩
  · rw [← aevalIdentity_27]; simp only [hW]
  · rw [← aevalIdentity_27]; simp only [hw]

theorem injectiveCondition_2 {W : σ → K} {w : σ → E} (h : MvPolynomialAevalCondition_3 E W w) : InjectiveCondition_9 E W w := by
  obtain ⟨φ, hφ⟩ := CharZeroMvPolynomialCondition.aevalXIdentity (E := E) W w h
  let A := (MvPolynomial.aeval W : MvPolynomial σ E →ₐ[E] K).range
  exact ⟨A, inferInstance, inferInstance, A.val, φ, fun l => ⟨W l, X l, aeval_X W l⟩, Subtype.val_injective,
    fun l => rfl, hφ⟩

theorem injectiveConditionGtC (c : E) :
    InjectiveCondition_9 E (fun _ : Unit => algebraMap (MvPolynomial Unit E) (FractionRing (MvPolynomial Unit E)) (X ()))
      fun _ => c :=
  ⟨MvPolynomial Unit E, inferInstance, inferInstance,
    IsScalarTower.toAlgHom E (MvPolynomial Unit E) (FractionRing (MvPolynomial Unit E)),
    MvPolynomial.aeval fun _ => c, fun _ => X (), IsFractionRing.injective _ _, fun _ => rfl, fun _ => by simp⟩

theorem InjectiveCondition_9.evalEqZero (i : K →ₐ[E] M) (j : L →ₐ[E] M) (hi : Function.Injective (Algebra.TensorProduct.productMap i j))
    {W : σ → K} {w : σ → E} {W' : τ → L} {w' : τ → E} (h : InjectiveCondition_9 E W w) (h' : InjectiveCondition_9 E W' w') :
    InjectiveCondition_9 E (Sum.elim (fun l => i (W l)) fun l => j (W' l)) (Sum.elim w w') := by
  obtain ⟨B, _, _, ι, φ, u, hι, hW, hw⟩ := h
  obtain ⟨B', _, _, ι', φ', u', hι', hW', hw'⟩ := h'
  let iR : TensorProduct E B B' →ₐ[E] M := Algebra.TensorProduct.productMap (i.comp ι) (j.comp ι')
  have hSMembership_4 : Function.Injective iR := by
    have : iR = (Algebra.TensorProduct.productMap i j).comp (Algebra.TensorProduct.map ι ι') :=
      Algebra.TensorProduct.ext' fun a b => by simp [iR]
    rw [this]
    exact hi.comp (TensorProduct.map_injective_of_flat_flat ι.toLinearMap ι'.toLinearMap hι hι')
  refine ⟨TensorProduct E B B', inferInstance, inferInstance, iR, Algebra.TensorProduct.productMap φ φ',
    Sum.elim (fun l => u l ⊗ₜ 1) fun l => 1 ⊗ₜ u' l, hSMembership_4, ?_, ?_⟩
  · rintro (l | l) <;> simp [iR, hW, hW']
  · rintro (l | l) <;> simp [hw, hw']

end PointConditionCondition_4
end Corollaries.LogCotangent

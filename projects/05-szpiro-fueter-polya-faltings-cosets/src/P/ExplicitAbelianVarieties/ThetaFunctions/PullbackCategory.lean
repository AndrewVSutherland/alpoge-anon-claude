import P.ExplicitAbelianVarieties.AbelianVarietyFoundations.EtaleChart
import P.ExplicitAbelianVarieties.AbelianVarietyFoundations.PrimrecGtPow

section

section
open ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.AbelianVarietyImpl

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
variable {K F : intermediateFieldAlgebraicClosure_2}

def PullbackSpecCondition {A : IrredInlCondition K} {B : IrredInlCondition F} (φ : AlgebraMapCarrier A →+ AlgebraMapCarrier B) :
    Prop :=
  ∃ f : pullback A.X.hom (specInProof_4 (algebraMap K algebraicClosureInProof)) ⟶ B.X.left,
    f ≫ B.X.hom = pullback.snd _ _ ≫ specInProof_4 (algebraMap F algebraicClosureInProof) ∧
    ∀ (P : AlgebraMapCarrier A) (s : Spec (.of algebraicClosureInProof) ⟶ pullback A.X.hom
      (specInProof_4 (algebraMap K algebraicClosureInProof))),
      s ≫ pullback.fst _ _ = P.specInProof_2 → s ≫ pullback.snd _ _ = 𝟙 _ → (φ P).specInProof_2 = s ≫ f

structure AlgSmulAlgebraicClosurePullbackData {A B : IrredInlCondition K} (φ : AlgebraMapCarrier A →+ AlgebraMapCarrier B) : Prop where
  alg : PullbackSpecCondition φ
  smul : ∀ (g : algebraicClosureInProof_2 K) P, φ (g • P) = g • φ P

attribute [instance] SubalgebraValuationCondition.prime

end ExplicitBounds.AbelianVarietyImpl

end

section
open ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.AbelianVarietyImpl

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
variable {K F : intermediateFieldAlgebraicClosure_2}

def OpensCondition_4 : Prop :=
  ∀ (K : intermediateFieldAlgebraicClosure_2) (X : IrredInlCondition K) (U : X.X.left.Opens) (t : Fin (topologicalKrullDimUnbotD_3 X) →
    Γ(X.X.left, U))
    (σ τ : K →+* ℂ) (u : (Fin (topologicalKrullDimUnbotD_3 X) → ℂ) →+ AdditiveOverSpecCarrier_2 X σ), AbelianVarietyToOverOpensToOverData t u →
    ∃ v : (Fin (topologicalKrullDimUnbotD_3 X) → ℂ) →+ AdditiveOverSpecCarrier_2 X τ, AbelianVarietyToOverOpensToOverData t v

end ExplicitBounds.AbelianVarietyImpl

end

section
open ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.AbelianVarietyImpl

open CategoryTheory AlgebraicGeometry Limits MonObj

variable {K F : intermediateFieldAlgebraicClosure_2}

theorem pullbackEqOverSpec {A : IrredInlCondition K} {B : IrredInlCondition F}
    {φ : AlgebraMapCarrier A →+ AlgebraMapCarrier B} : PullbackSpecCondition φ ↔
    ∃ f : Over.mk (pullback.snd A.X.hom (specInProof_4 (algebraMap K algebraicClosureInProof)) ≫ specInProof_4
      (algebraMap F algebraicClosureInProof))
      ⟶ B.X, ∀ (P : AlgebraMapCarrier A) (s : overSpec_4 (algebraMap F algebraicClosureInProof) ⟶ _),
      s.left ≫ pullback.fst _ _ = P.specInProof_2 → s.left ≫ pullback.snd _ _ = 𝟙 _ →
        (φ P).overSpec_3 = s ≫ f :=
  ⟨fun ⟨f, hf, h⟩ => ⟨Over.homMk f hf, fun P s h₁ h₂ => Over.OverMorphism.ext (h P s.left h₁ h₂)⟩,
    fun ⟨f, h⟩ => ⟨f.left, Over.w f, fun P s h₁ h₂ => congrArg CommaMorphism.left
      (h P (Over.homMk s ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) h₂).trans (Category.id_comp _)))) h₁ h₂)⟩⟩

end ExplicitBounds.AbelianVarietyImpl

end

section
open ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.AbelianVarietyImpl

open NumberField CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F M : intermediateFieldAlgebraicClosure_2}

theorem addMonoidHomInProof_2 (A : IrredInlCondition K) : PullbackSpecCondition (AddMonoidHom.id (AlgebraMapCarrier A)) :=
  ⟨pullback.fst _ _, pullback.condition, fun _ _ h _ => h.symm⟩

theorem PullbackSpecCondition.comp {A : IrredInlCondition K} {B : IrredInlCondition F} {C : IrredInlCondition M}
    {ψ : AlgebraMapCarrier B →+ AlgebraMapCarrier C}
    {φ : AlgebraMapCarrier A →+ AlgebraMapCarrier B} (hψ : PullbackSpecCondition ψ) (hφ : PullbackSpecCondition φ) :
      PullbackSpecCondition (ψ.comp φ) := by
  obtain ⟨f, hf, hφ⟩ := hφ
  obtain ⟨f', hf', hψ⟩ := hψ
  refine ⟨pullback.lift f (pullback.snd _ _) hf ≫ f', ?_, fun P s h₁ h₂ => ?_⟩
  · rw [Category.assoc, hf', pullback.lift_snd_assoc]
  · rw [← Category.assoc]
    refine hψ (φ P) _ ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, hφ P s h₁ h₂]
    · rw [Category.assoc, pullback.lift_snd, h₂]

theorem PullbackSpecCondition.add {A : IrredInlCondition K} {B : IrredInlCondition F}
    {φ ψ : AlgebraMapCarrier A →+ AlgebraMapCarrier B} (hφ : PullbackSpecCondition φ)
    (hψ : PullbackSpecCondition ψ) : PullbackSpecCondition (φ + ψ) := by
  rw [pullbackEqOverSpec] at hφ hψ ⊢
  obtain ⟨f, hf⟩ := hφ
  obtain ⟨f', hf'⟩ := hψ
  refine ⟨f * f', fun P s h₁ h₂ => ?_⟩
  rw [MonObj.comp_mul, ← hf P s h₁ h₂, ← hf' P s h₁ h₂]
  rfl

theorem PullbackSpecCondition.existsCharZeroIsAlgClosed {A : IrredInlCondition K} {B : IrredInlCondition F}
    {φ : AlgebraMapCarrier A →+ AlgebraMapCarrier B} (hφ : PullbackSpecCondition φ) :
    PullbackSpecCondition (-φ) := by
  rw [pullbackEqOverSpec] at hφ ⊢
  obtain ⟨f, hf⟩ := hφ
  refine ⟨f⁻¹, fun P s h₁ h₂ => ?_⟩
  rw [GrpObj.comp_inv, ← hf P s h₁ h₂]
  rfl

end ExplicitBounds.AbelianVarietyImpl

end

end

namespace ExplicitBounds.AbelianVarietyImpl

open Filter Topology
section
variable {F S : Type} [Field F] [CommRing S] {n : ℕ}

variable {o : S →+* F} {i : F →+* S} {t : Fin n → S} {a b x : S} {d d' : F}

open TensorProduct Algebra.TensorProduct in
theorem productMapOfId_2 [Algebra F S] {Ω : Type} [Field Ω] [Algebra F Ω]
    (o : S →ₐ[F] F)
    (h : ∀ a, ExplicitBoundsAbelianVariety_2 o.toRingHom (algebraMap F S) t a 0 0) (a : S ⊗[F] Ω) :
    ExplicitBoundsAbelianVariety_2 (productMap ((Algebra.ofId F Ω).comp o) (AlgHom.id F Ω)).toRingHom
      (includeRight (R := F) (A := S)).toRingHom (fun l => t l ⊗ₜ 1) a 0 0 := by
  induction a using TensorProduct.induction_on with
  | zero => exact ⟨0, fun _ _ _ _ _ _ => by simp⟩
  | add a b ha hb => simpa using ha.add hb
  | tmul r q =>
    obtain ⟨c, hc⟩ := h r
    have := ExplicitBoundsAbelianVariety_2.mul (a := r ⊗ₜ[F] (1 : Ω)) (x := 0) (d := 0) (t := fun l =>
      t l ⊗ₜ 1)
      (o := (productMap ((Algebra.ofId F Ω).comp o) (AlgHom.id F Ω)).toRingHom)
      ⟨fun l => algebraMap F Ω (c l), fun e M _ _ D hD => by
        simpa using hc (e.comp (algebraMap F Ω)) M
          (D.comp (includeLeft (R := F) (S := F) (B := Ω)).toAddMonoidHom)
          ⟨fun a b => by simpa using hD.mul (a ⊗ₜ 1) (b ⊗ₜ 1), fun r => by
            simpa [Algebra.algebraMap_eq_smul_one, smul_tmul] using hD.const (algebraMap F Ω r)⟩⟩
      (ExplicitBoundsAbelianVariety_2.const (i := (includeRight (R := F) (A := S)).toRingHom) q)
    simpa using this

end

end ExplicitBounds.AbelianVarietyImpl

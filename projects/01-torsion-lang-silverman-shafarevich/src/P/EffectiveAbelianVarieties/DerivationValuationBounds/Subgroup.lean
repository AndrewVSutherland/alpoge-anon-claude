module
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.Tangent2
public import Mathlib.SetTheory.Cardinal.Subfield
public import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section

noncomputable section
open Arithmetic.AbelianHeights.RelativeForm Arithmetic.AbelianHeights.Dual NumberField IntermediateField Polynomial
open scoped NNReal
namespace Arithmetic.AbelianHeights.RelativeForm.DualSubfieldTheory

variable [Algebra AlgebraicClosureCarrier ℂ]

theorem mvPolynomialMemIdealIdentity (L : GroundImpl) [NumberField L] : ∃ Z : Finset ℂ,
    (∀ z ∈ Z, ∃ q : AlgebraicClosureCarrier, z = algebraMap AlgebraicClosureCarrier ℂ q) ∧
      ∀ N : Subfield ℂ, (∀ z ∈ Z, z ∈ N) → ∀ c, algebraMapIdentity L c ∈ N := by
  classical
  let b := Module.finBasis ℚ L
  refine ⟨Finset.univ.image fun k => algebraMapIdentity L (b k), ?_, ?_⟩
  · intro z hz
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨(b k : AlgebraicClosureCarrier), rfl⟩
  · intro N hN c
    rw [← b.sum_repr c, map_sum]
    refine Subfield.sum_mem N fun k _ => ?_
    rw [map_rat_smul, Rat.smul_def]
    exact N.mul_mem (SubfieldClass.ratCast_mem N _)
      (hN _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩))

theorem mvPolynomialIdentity_108 {L : GroundImpl} {G : ℕ} {ρ : ℂ ≃+* ℂ} (hρ : ArithmeticAbelianHeightsCondition_2 ρ L) {u : Fin G → ℂ}
    (hu : ∀ i, ρ (u i) = u i) {l : MvPolynomial (Fin G) AlgebraicClosureCarrier} (hl : CoeffIsIntegralCondition L l) :
    ρ (MvPolynomial.aeval u l) = MvPolynomial.aeval u l := by
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq', map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_mul, map_prod]
  congr 1
  · exact hρ ⟨l.coeff d, (hl d).1⟩
  · exact Finset.prod_congr rfl fun i _ => by rw [map_pow, hu]

def subgroupInProof_92 (L : GroundImpl) : Subgroup (ℂ ≃+* ℂ) where
  carrier := {σ | ArithmeticAbelianHeightsCondition_2 σ L}
  one_mem' := fun _ => rfl
  mul_mem' := fun {σ τ} hσ hτ c => by
    change σ (τ (algebraMapIdentity L c)) = algebraMapIdentity L c
    rw [hτ c, hσ c]
  inv_mem' := fun {σ} hσ c => by
    change σ.symm (algebraMapIdentity L c) = algebraMapIdentity L c
    rw [RingEquiv.symm_apply_eq, hσ c]

theorem effectiveFaltingsIffRoot (I : Subgroup (ℂ ≃+* ℂ)) (L : GroundImpl) [NumberField L] : ∃ (R : Type) (_ : Fintype R)
    (τ : Option R → ℂ ≃+* ℂ), τ none = 1 ∧ (∀ r, τ r ∈ I) ∧
      (∀ r r', ArithmeticAbelianHeightsCondition_2 ((τ r')⁻¹ * τ r) L → r = r') ∧
      ∀ σ ∈ I, ∃ π : Option R ≃ Option R, ∀ r, ArithmeticAbelianHeightsCondition_2 ((τ (π r))⁻¹ * (σ * τ r)) L := by
  classical
  let H : Subgroup I := (subgroupInProof_92 L).subgroupOf I
  have hmkImpl : ∀ a b : I, (QuotientGroup.mk a : I ⧸ H) = QuotientGroup.mk b ↔
      ArithmeticAbelianHeightsCondition_2 ((a : ℂ ≃+* ℂ)⁻¹ * b) L := fun a b => by
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    rfl
  have hinj : Function.Injective fun q : I ⧸ H => ((q.out : ℂ ≃+* ℂ) : ℂ →+* ℂ).comp (algebraMapIdentity L) := by
    intro q q' h
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', hmkImpl]
    intro c
    have := congrArg (fun f : L →+* ℂ => (q.out : ℂ ≃+* ℂ).symm (f c)) h
    simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
      RingEquiv.symm_apply_apply] at this
    change (q.out : ℂ ≃+* ℂ).symm ((q'.out : ℂ ≃+* ℂ) (algebraMapIdentity L c)) = algebraMapIdentity L c
    exact this.symm
  have : Finite (I ⧸ H) := Finite.of_injective _ hinj
  let R := {q : I ⧸ H // q ≠ QuotientGroup.mk 1}
  let e : Option R ≃ I ⧸ H := Equiv.optionSubtypeNe _
  let elimOut : Option R → I := fun r => r.elim 1 fun q => q.1.out
  have he : ∀ r, (QuotientGroup.mk (elimOut r) : I ⧸ H) = e r := by
    rintro (_ | q)
    · rfl
    · exact QuotientGroup.out_eq' q.1
  refine ⟨R, Fintype.ofFinite R, fun r => elimOut r, rfl, fun r => (elimOut r).2, ?_, ?_⟩
  · intro r r' h
    rw [← hmkImpl, he, he] at h
    exact (e.injective h).symm
  · intro σ hσ
    refine ⟨(e.trans (MulAction.toPerm (⟨σ, hσ⟩ : I))).trans e.symm, fun r => ?_⟩
    have key : (QuotientGroup.mk (elimOut ((e.trans (MulAction.toPerm (⟨σ, hσ⟩ : I))).trans e.symm r)) :
        I ⧸ H) = QuotientGroup.mk (⟨σ, hσ⟩ * elimOut r) := by
      rw [he, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.trans_apply,
        MulAction.toPerm_apply, ← he]
      rfl
    exact (hmkImpl _ _).mp key

end Arithmetic.AbelianHeights.RelativeForm.DualSubfieldTheory

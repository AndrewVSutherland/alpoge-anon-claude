module
public import P.FaltingsHeightBounds.GaussValuationExtensions.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.HeightBaseChange.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.Dual.RelIndexCondition_2

open scoped TensorProduct
open Algebra.TensorProduct MvPolynomial

section Model

variable {K L E E' : Type} [Field K] [Field L] [Algebra K L] [Field E] [Algebra K E]
  [Field E'] [Algebra L E'] [Algebra K E'] [IsScalarTower K L E']
  (R : Subalgebra K E) (φ : E →ₐ[K] E')

def liftOfId : L ⊗[K] R →ₐ[L] E' :=
  lift (Algebra.ofId L E') (φ.comp R.val) fun _ _ => Commute.all _ _

theorem algebraMapIdentity_58 (l : L) (r : R) :
    liftOfId R φ (l ⊗ₜ r) = algebraMap L E' l * φ r := by
  simp [liftOfId]

theorem injectiveInProof_46
    (hlinImpl : ∀ (n : ℕ) (x : Fin n → E), LinearIndependent K x → LinearIndependent L (φ ∘ x)) :
    Function.Injective (liftOfId (L := L) R φ) := by
  let b := Module.Free.chooseBasis K R
  let b' := Algebra.TensorProduct.basis L b
  have hK : LinearIndependent K (fun i => (b i : E)) :=
    b.linearIndependent.map' R.val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have hL : LinearIndependent L (liftOfId R φ ∘ b') := by
    rw [linearIndependent_iff_finset_linearIndependent]
    intro s
    have h := hlinImpl _ _ (hK.comp _ (Subtype.val_injective.comp s.equivFin.symm.injective))
    have h2 := h.comp _ s.equivFin.injective
    convert h2 using 1
    funext i
    simp [b', algebraMapIdentity_58]
  have key : ∀ t, liftOfId R φ t =
      Finsupp.linearCombination L (liftOfId R φ ∘ b') (b'.repr t) := fun t => by
    conv_lhs => rw [← b'.linearCombination_repr t]
    exact Finsupp.apply_linearCombination L (liftOfId R φ).toLinearMap _ _
  intro t₁ t₂ h
  exact b'.repr.injective ((show Function.Injective _ from hL) (by rw [← key, ← key, h]))

def rangeRangeRestrict : R →+* (liftOfId (L := L) R φ).range :=
  (liftOfId R φ).rangeRestrict.toRingHom.comp (includeRight : R →ₐ[K] L ⊗[K] R).toRingHom

theorem arithmeticAbelianHeights_225 (r : R) : (rangeRangeRestrict (L := L) R φ r : E') = φ r := by
  simp [rangeRangeRestrict, algebraMapIdentity_58]

theorem algebraMapRange_2 (k : K) :
    rangeRangeRestrict (L := L) R φ (algebraMap K R k) =
      algebraMap L (liftOfId (L := L) R φ).range (algebraMap K L k) := by
  apply Subtype.ext
  rw [arithmeticAbelianHeights_225]
  change φ (algebraMap K E k) = algebraMap L E' (algebraMap K L k)
  rw [φ.commutes, IsScalarTower.algebraMap_apply K L E']

theorem rangeRestrictEqAlgebraMap (l : L) (r : R) :
    (liftOfId R φ).rangeRestrict (l ⊗ₜ r) =
      algebraMap L (liftOfId (L := L) R φ).range l * rangeRangeRestrict R φ r := by
  apply Subtype.ext
  simp [arithmeticAbelianHeights_225, algebraMapIdentity_58]

theorem algEquivOfInjective (hinj : Function.Injective (liftOfId (L := L) R φ))
    (r : R) : (AlgEquiv.ofInjective _ hinj).symm (rangeRangeRestrict R φ r) = (1 : L) ⊗ₜ r := by
  rw [AlgEquiv.symm_apply_eq]
  apply Subtype.ext
  rw [arithmeticAbelianHeights_225, AlgEquiv.ofInjective_apply, algebraMapIdentity_58, map_one, one_mul]

theorem rangeFiniteType (hR : R.FG) : (liftOfId (L := L) R φ).range.FG := by
  have : Algebra.FiniteType K R := ⟨(Subalgebra.fg_top R).2 hR⟩
  rw [← Algebra.map_top]
  exact (Algebra.FiniteType.out : (⊤ : Subalgebra L (L ⊗[K] R)).FG).map _

theorem isFractionRingInProof_2 (hR : IsFractionRing R E)
    (hgen : Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φ) = ⊤) :
    IsFractionRing (liftOfId (L := L) R φ).range E' := by
  set A := (liftOfId (L := L) R φ).range
  have hφ : ∀ r : R, φ r ∈ A := fun r =>
    arithmeticAbelianHeights_225 (L := L) R φ r ▸ (rangeRangeRestrict (L := L) R φ r).2
  have hclImpl : Subfield.closure (A : Set E') = ⊤ := by
    rw [_root_.eq_top_iff, ← hgen, Subfield.closure_le]
    rintro _ (⟨l, rfl⟩ | ⟨a, rfl⟩)
    · exact Subfield.subset_closure (A.algebraMap_mem l)
    · obtain ⟨r, t, -, rfl⟩ := IsFractionRing.div_surjective (A := R) a
      rw [map_div₀]
      exact div_mem (Subfield.subset_closure (hφ r)) (Subfield.subset_closure (hφ t))
  refine IsFractionRing.of_field A E' fun z => ?_
  have hz : z ∈ Subfield.closure (A : Set E') := hclImpl ▸ Subfield.mem_top z
  obtain ⟨y, hy, w, hw, rfl⟩ := Subfield.mem_closure_iff.1 hz
  have hA : Subring.closure (A : Set E') = A.toSubring := Subring.closure_eq A.toSubring
  rw [hA] at hy hw
  exact ⟨⟨y, hy⟩, ⟨w, hw⟩, rfl⟩

theorem algebraicIndependent_13 {ι : Type} (x : ι → R)
    (hx : AlgebraicIndependent K fun i => (x i : E))
    (hinj : Function.Injective (liftOfId (L := L) R φ)) :
    AlgebraicIndependent L fun i => φ (x i) := by
  rw [algebraicIndependent_iff_injective_aeval] at hx ⊢
  let hSubmoduleBound : MvPolynomial ι K →ₐ[K] R := aeval x
  have haK : Function.Injective hSubmoduleBound := by
    intro p q h
    apply hx
    have h2 := congrArg R.val h
    rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, comp_aeval] at h2
  have hmapImpl : Function.Injective (Algebra.TensorProduct.map (AlgHom.id L L) hSubmoduleBound) :=
    Module.Flat.lTensor_preserves_injective_linearMap hSubmoduleBound.toLinearMap haK
  have heq : (aeval fun i => φ (x i) : MvPolynomial ι L →ₐ[L] E') =
      ((liftOfId R φ).comp (Algebra.TensorProduct.map (AlgHom.id L L) hSubmoduleBound)).comp
        (algebraTensorAlgEquiv (σ := ι) K L).symm.toAlgHom := by
    ext i
    simp [algebraTensorAlgEquiv_symm_X, algebraMapIdentity_58, hSubmoduleBound]
  rw [heq]
  exact (hinj.comp hmapImpl).comp (algebraTensorAlgEquiv (σ := ι) K L).symm.injective

theorem subfieldClosure_9 {ι : Type} (x : ι → R)
    (hx : IsTranscendenceBasis K fun i => (x i : E))
    (hinj : Function.Injective (liftOfId (L := L) R φ))
    (hgen : Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φ) = ⊤) :
    IsTranscendenceBasis L fun i => φ (x i) := by
  have hind := algebraicIndependent_13 R φ x hx.1 hinj
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  refine ⟨hind, ?_⟩
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top, ← algebraicClosure.eq_top_iff,
    _root_.eq_top_iff]
  intro y _
  have hy : y ∈ Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φ) := hgen ▸ trivial
  refine (Subfield.closure_le (t := (algebraicClosure
    (IntermediateField.adjoin L (Set.range fun i => φ (x i))) E').toSubfield)).2 ?_ hy
  rintro _ (⟨l, rfl⟩ | ⟨a, rfl⟩)
  · refine mem_algebraicClosure_iff.2 ?_
    rw [IsScalarTower.algebraMap_apply L (IntermediateField.adjoin L (Set.range fun i => φ (x i)))
      E']
    exact isAlgebraic_algebraMap _
  · refine mem_algebraicClosure_iff.2 (IntermediateField.isAlgebraic_adjoin_iff.2 ?_)
    have ha := (hx.isAlgebraic).isAlgebraic a
    set S := Algebra.adjoin K (Set.range fun i => (x i : E))
    set A := Algebra.adjoin L (Set.range fun i => φ (x i))
    have hle : S ≤ (A.restrictScalars K).comap φ := Algebra.adjoin_le (by
      rintro _ ⟨i, rfl⟩
      exact Algebra.subset_adjoin ⟨i, rfl⟩)
    let ρ : S →+* A := (φ.toRingHom.comp S.val.toRingHom).codRestrict A fun y => hle y.2
    have hρ : Function.Injective ρ := fun y z h =>
      Subtype.val_injective (φ.toRingHom.injective (congrArg Subtype.val h))
    exact ha.ringHom_of_comp_eq ρ φ hρ (RingHom.ext fun _ => rfl)

end Model

section Norm

variable {g : ℕ} {K L E E' : Type} [Field K] [Field L] [Algebra K L] [Field E] [Algebra K E]
  [Field E'] [Algebra L E'] [Algebra K E'] [IsScalarTower K L E'] (φ : E →ₐ[K] E')

abbrev baseChangeImpl (m : TopFormModel K E g)
    (hinj : Function.Injective (liftOfId (L := L) m.ring φ))
    (hgen : Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φ) = ⊤) :
    TopFormModel L E' g where
  ring := (liftOfId m.ring φ).range
  ring_fg := rangeFiniteType m.ring φ m.ring_fg
  isFractionRing := isFractionRingInProof_2 m.ring φ m.isFractionRing hgen
  coord j := rangeRangeRestrict m.ring φ (m.coord j)
  isTranscendenceBasis := by
    convert subfieldClosure_9 m.ring φ m.coord m.isTranscendenceBasis hinj hgen using 1
    funext j
    exact arithmeticAbelianHeights_225 m.ring φ (m.coord j)
  coeff := rangeRangeRestrict m.ring φ m.coeff
  coeff_ne_zero := by
    intro h
    have h2 : φ (m.coeff : E) = 0 := by rw [← arithmeticAbelianHeights_225 (L := L) m.ring φ, h]; rfl
    exact m.coeff_ne_zero (by simpa using h2)

theorem subfieldClosure_8 (m : TopFormModel K E g)
    (hinj : Function.Injective (liftOfId (L := L) m.ring φ))
    (hgen : Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φ) = ⊤) (s : L →+* ℂ) :
    (baseChangeImpl φ m hinj hgen).eNNReal s = m.eNNReal (s.comp (algebraMap K L)) := by
  unfold TopFormModel.eNNReal
  congr 1
  funext z
  let F : {ψ : (baseChangeImpl φ m hinj hgen).ring →+* ℂ //
      ψ.comp (algebraMap L (baseChangeImpl φ m hinj hgen).ring) = s ∧
        ∀ j, ψ ((baseChangeImpl φ m hinj hgen).coord j) = z j} →
      {χ : m.ring →+* ℂ // χ.comp (algebraMap K m.ring) = s.comp (algebraMap K L) ∧
        ∀ j, χ (m.coord j) = z j} := fun ψ =>
    ⟨ψ.1.comp (rangeRangeRestrict m.ring φ), RingHom.ext fun k => by
      simp only [RingHom.comp_apply]
      rw [algebraMapRange_2]
      exact RingHom.congr_fun ψ.2.1 _, fun j => ψ.2.2 j⟩
  have hF : Function.Bijective F := by
    constructor
    · intro ψ₁ ψ₂ h
      have h' : ∀ r, ψ₁.1 (rangeRangeRestrict m.ring φ r) = ψ₂.1 (rangeRangeRestrict m.ring φ r) := fun r =>
        RingHom.congr_fun (congrArg Subtype.val h) r
      apply Subtype.ext
      apply RingHom.ext
      intro y
      obtain ⟨t, rfl⟩ := (liftOfId m.ring φ).rangeRestrict_surjective y
      induction t using TensorProduct.inductionOn with
      | tmul l r =>
        rw [rangeRestrictEqAlgebraMap, map_mul, map_mul, h' r]
        congr 1
        exact (RingHom.congr_fun ψ₁.2.1 l).trans (RingHom.congr_fun ψ₂.2.1 l).symm
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    · intro χ
      let _ : Algebra L ℂ := s.toAlgebra
      let _ : Algebra K ℂ := (s.comp (algebraMap K L)).toAlgebra
      have _ : IsScalarTower K L ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
      let commutesRingHom_2 : m.ring →ₐ[K] ℂ := { χ.1 with commutes' := fun k => RingHom.congr_fun χ.2.1 k }
      let Λ : L ⊗[K] m.ring →ₐ[L] ℂ := lift (Algebra.ofId L ℂ) commutesRingHom_2 fun _ _ => Commute.all _ _
      let ψ : (baseChangeImpl φ m hinj hgen).ring →+* ℂ :=
        Λ.toRingHom.comp (AlgEquiv.ofInjective _ hinj).symm.toAlgHom.toRingHom
      have hψ : ∀ r, ψ (rangeRangeRestrict m.ring φ r) = χ.1 r := fun r => by
        simp only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          AlgEquiv.coe_toAlgHom]
        rw [algEquivOfInjective]
        simp [Λ, commutesRingHom_2]
      refine ⟨⟨ψ, RingHom.ext fun l => ?_, fun j => (hψ _).trans (χ.2.2 j)⟩,
        Subtype.ext (RingHom.ext hψ)⟩
      simp [ψ, Λ, RingHom.algebraMap_toAlgebra]
  exact Equiv.tsum_eq (Equiv.ofBijective F hF) (fun χ => (‖χ.1 m.coeff‖₊ : ENNReal) ^ 2)

end Norm

variable {K L E E' : Type} [Field K] [Field L] [Algebra K L] [Field E] [Algebra K E] [Field E'] [Algebra L E']

theorem letIInProof_72 {φ : E →+* E'}
    (hc : IsCompositum (algebraMap K L) (algebraMap K E) (algebraMap L E') φ) :
    letI : Algebra K E' := ((algebraMap L E').comp (algebraMap K L)).toAlgebra
    ∃ φK : E →ₐ[K] E', (φK : E →+* E') = φ ∧
      (∀ (n : ℕ) (x : Fin n → E), LinearIndependent K x → LinearIndependent L (φK ∘ x)) ∧
      Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φK) = ⊤ := by
  obtain ⟨hsq, hlinImpl, hgen⟩ := hc
  letI : Algebra K E' := ((algebraMap L E').comp (algebraMap K L)).toAlgebra
  refine ⟨{ φ with commutes' := fun k => RingHom.congr_fun hsq k }, rfl, ?_, hgen⟩
  have h₁ : (algebraMap K E).toAlgebra = ‹Algebra K E› := Algebra.algebra_ext _ _ fun _ => rfl
  have h₂ : (algebraMap L E').toAlgebra = ‹Algebra L E'› := Algebra.algebra_ext _ _ fun _ => rfl
  rw [h₁, h₂] at hlinImpl
  exact hlinImpl

theorem coordEqCoeff_2 {g : ℕ} {φ : E →+* E'}
    (hc : IsCompositum (algebraMap K L) (algebraMap K E) (algebraMap L E') φ) (m : TopFormModel K E g) :
    ∃ m' : TopFormModel L E' g, (∀ j, (m'.coord j : E') = φ (m.coord j)) ∧ (m'.coeff : E') = φ m.coeff ∧
      ∀ s : L →+* ℂ, m'.eNNReal s = m.eNNReal (s.comp (algebraMap K L)) := by
  letI : Algebra K E' := ((algebraMap L E').comp (algebraMap K L)).toAlgebra
  haveI : IsScalarTower K L E' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨φK, rfl, hSupportCard, hgen'⟩ := letIInProof_72 hc
  have hinj := injectiveInProof_46 m.ring φK hSupportCard
  exact ⟨baseChangeImpl φK m hinj hgen', fun j => arithmeticAbelianHeights_225 m.ring φK (m.coord j),
    arithmeticAbelianHeights_225 m.ring φK m.coeff, fun s => subfieldClosure_8 φK m hinj hgen' s⟩

theorem algebraicIndependent_24 {ι : Type} {φ : E →+* E'}
    (hc : IsCompositum (algebraMap K L) (algebraMap K E) (algebraMap L E') φ) {x : ι → E}
    (hx : AlgebraicIndependent K x) : AlgebraicIndependent L (φ ∘ x) := by
  letI : Algebra K E' := ((algebraMap L E').comp (algebraMap K L)).toAlgebra
  haveI : IsScalarTower K L E' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨φK, rfl, hSupportCard, -⟩ := letIInProof_72 hc
  have hinj := injectiveInProof_46 (⊤ : Subalgebra K E) φK hSupportCard
  exact algebraicIndependent_13 (⊤ : Subalgebra K E) φK (fun i => ⟨x i, trivial⟩) hx hinj

end Arithmetic.AbelianHeights.Dual.RelIndexCondition_2

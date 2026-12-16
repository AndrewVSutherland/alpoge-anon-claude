module
public import P.FaltingsHeightBounds.GaussValuationExtensions.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.Basis
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.HcoordHcoeff
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.HemptyEval
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.AlgebraMapCoord
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.SubalgebraSup
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.RangeIntermediateField

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
open Module

namespace TopFormModelCoordCondition

variable {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ}

theorem eNNRealIdentity_18 (m : TopFormModel L F g) {φ : F} {x : Fin g → F} (hφ : (m.coeff : F) = φ)
    (hx : ∀ j, (m.coord j : F) = x j) (σ : L →+* ℂ) : topFormModelCoeff σ φ x = m.eNNReal σ := by
  have hR := hcoordHcoeff_4 hemptyEval
  have key : ∀ m' : TopFormModel L F g, (m'.coeff : F) = φ → (∀ j, (m'.coord j : F) = x j) →
      m'.eNNReal σ = m.eNNReal σ := by
    intro m' h₁ h₂
    obtain ⟨n, n', hmn, hc₁, hInjectiveEqEquivFin_3, hSubalgebraSup_2, hc₂, hSubalgebraSup, heq⟩ := subalgebraSup g L F m m'
    rw [hR g L F m n hmn hc₁ hInjectiveEqEquivFin_3 σ, hR g L F m' n' hSubalgebraSup_2 hc₂ hSubalgebraSup σ]
    refine (hR g L F n n' heq.le (fun j => ?_) ?_ σ).symm
    · rw [← hc₁ j, ← hc₂ j, hx j, h₂ j]
    · rw [← hInjectiveEqEquivFin_3, ← hSubalgebraSup, hφ, h₁]
  unfold topFormModelCoeff
  refine le_antisymm (iInf₂_le m ⟨hφ, hx⟩) (le_iInf₂ fun m' h => (key m' h.1 h.2).ge)

theorem finiteDimensionalGtCoord (m : TopFormModel L F g) :
    FiniteDimensional (IntermediateField.adjoin L (Set.range fun j => (m.coord j : F))) F := by
  set E := IntermediateField.adjoin L (Set.range fun j => (m.coord j : F))
  haveI : Algebra.IsAlgebraic E F := m.isTranscendenceBasis.isAlgebraic_field
  obtain ⟨S, hS⟩ := m.ring_fg
  have hL : IntermediateField.adjoin L (S : Set F) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    haveI := m.isFractionRing
    have mem : ∀ r : m.ring, (r : F) ∈ IntermediateField.adjoin L (S : Set F) := fun r =>
      IntermediateField.algebra_adjoin_le_adjoin L (S : Set F) (by rw [hS]; exact r.2)
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := m.ring) f
    exact div_mem (mem a) (mem b)
  have hE : IntermediateField.adjoin E (S : Set F) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    have hf : f ∈ IntermediateField.adjoin L (S : Set F) := by rw [hL]; exact IntermediateField.mem_top
    have hle : IntermediateField.adjoin L (S : Set F) ≤ (IntermediateField.adjoin E (S : Set F)).restrictScalars L :=
      IntermediateField.adjoin_le_iff.mpr fun s hs => IntermediateField.subset_adjoin E (S : Set F) hs
    exact hle hf
  have hfin := IntermediateField.finiteDimensional_adjoin (K := E) (S := (S : Set F))
    fun s _ => (Algebra.IsAlgebraic.isAlgebraic s).isIntegral
  rw [hE] at hfin
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem intermediateFieldEqTop_11 {x : Fin g → F} (hx : BijectiveOfRealCondition L x) :
    ∃ S : Finset F, IntermediateField.adjoin L (S : Set F) = ⊤ := by
  classical
  set E := IntermediateField.adjoin L (Set.range x)
  haveI : FiniteDimensional E F := hx.2
  let b := Module.finBasis E F
  refine ⟨Finset.univ.image x ∪ Finset.univ.image fun i => (b i : F), ?_⟩
  rw [eq_top_iff]
  intro f _
  set A := IntermediateField.adjoin L ((Finset.univ.image x ∪ Finset.univ.image fun i => (b i : F) : Finset F) : Set F)
  have hEAImpl : ∀ e : E, (e : F) ∈ A := fun e =>
    IntermediateField.adjoin.mono L (Set.range x) _ (fun y ⟨j, hj⟩ => by simp [← hj]) e.2
  have hMem_21 : ∀ i, (b i : F) ∈ A := fun i => IntermediateField.subset_adjoin L _ (by simp)
  rw [← b.sum_repr f]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (hEAImpl _) (hMem_21 i)

end TopFormModelCoordCondition

open TopFormModelCoordCondition in
public theorem isTranscendenceBasisInProof_20 : ArithmeticAbelianHeightsCondition_359 := by
  intro L F _ _ _ g
  refine ⟨fun m => ⟨⟨m.isTranscendenceBasis.1, finiteDimensionalGtCoord m⟩,
    fun σ => eNNRealIdentity_18 m rfl (fun _ => rfl) σ⟩, fun φ x hx hφ => ?_⟩
  obtain ⟨S, hS⟩ := intermediateFieldEqTop_11 hx
  obtain ⟨m, hcoImpl, hcf⟩ := rangeIntermediateField L F g S hS x φ
    (CharZeroMatrixCondition.isTranscendenceBasisInProof_4 hx) hφ
  refine ⟨⟨m, hcf, hcoImpl⟩, fun σ c hc => ?_⟩
  rw [eNNRealIdentity_18 m hcf hcoImpl σ, ← algebraMapCoord g L F m c hc σ]
  refine eNNRealIdentity_18 (m.smul c hc) ?_ hcoImpl σ
  simp [TopFormModel.smul, hcf]

end Arithmetic.AbelianHeights.Dual

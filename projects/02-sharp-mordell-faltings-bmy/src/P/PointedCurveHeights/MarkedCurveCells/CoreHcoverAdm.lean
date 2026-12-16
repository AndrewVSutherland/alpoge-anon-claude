import P.PointedCurveHeights.MarkedCurveCells.TableLinear
import P.PointedCurveHeights.MarkedCurveCells.RootIffCore
import P.PointedCurveHeights.MarkedCurveCells.ExistsCoreCells

noncomputable section

open scoped LaurentSeries

namespace Arithmetic.MilnorWood.MarkedCurves.ProofTable

open Arithmetic.MilnorWood Arithmetic.MilnorWood.GenusImpl Arithmetic.MilnorWood.MarkedCurves
open MulFinsumFinsumInductionTheory MulFinsumSumSmulIndexTheory

theorem coreHcoverAdm : ArithmeticGeneratorsCondition_37 := by
  intro coreInProof_3 freeRingFilterCondition coreInProof_112 F _ _ g n A χ hg hA hχ
  obtain ⟨C, Φ, hcoverAdm, hCe, shortInProof_3, carrierInProof_16, hΦ, hCA, -⟩ := coreInProof_3.cells.extensionsInProof_4 F g A hg hA
  let κ : C.ring →ₐ[F] A := AlgHom.codRestrict ((Φ.symm : F⸨X⸩ →ₐ[F] F⸨X⸩).comp C.ring.val) A (fun x => by
    have hx : (x : F⸨X⸩) ∈ A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) := by rw [hCA]; exact x.2
    obtain ⟨a, ha, hax⟩ := Subalgebra.mem_map.1 hx
    change Φ.symm x ∈ A
    rw [← hax]
    simpa using ha)
  have hAbsNormIdentity : ∀ a : A, Φ a.1 ∈ C.ring := fun a => by
    rw [← hCA]
    exact Subalgebra.mem_map.2 ⟨a.1, a.2, rfl⟩
  have hκ : ∀ a : A, κ ⟨Φ a.1, hAbsNormIdentity a⟩ = a := fun a => Subtype.ext (by simp [κ])
  choose p hp hpvImpl using fun i => (freeRingFilterCondition F g C hcoverAdm).1 ((χ i).comp κ)
  have sumSmulIndex : ∀ i (a : A), χ i a = valueImpl (p i) (Φ a) := fun i a => by
    rw [← hpvImpl i ⟨Φ a.1, hAbsNormIdentity a⟩, AlgHom.comp_apply, hκ]
  have hInjectiveEqEquivFin : Function.Injective p := by
    intro i j hij
    refine hχ (AlgHom.ext fun a => ?_)
    rw [sumSmulIndex, sumSmulIndex, hij]
  refine ⟨⟨C, p⟩, ⟨⟨hcoverAdm, hCe, shortInProof_3, rfl⟩, hcoverAdm, hp⟩, ?_, fun w hw => ?_, ?_⟩
  · intro L _ _ ρ
    refine ⟨fun _ => ⟨(carrierInProof_16 L ρ).1 ⟨(), by simp⟩, fun i j hij => hInjectiveEqEquivFin ?_⟩, fun _ => ⟨(), by simp⟩⟩
    funext k
    exact ρ.injective (congrFun hij k)
  · exact rootIffCore coreInProof_3 freeRingFilterCondition χ hg hA C Φ hcoverAdm hΦ hCA p hp sumSmulIndex w hw
  · intro E _ _ D Ψ μ v hD hiso hμ hb
    exact existsCoreCells_2 coreInProof_3 freeRingFilterCondition χ C Φ hcoverAdm hΦ hCA p hp sumSmulIndex D Ψ μ v hD hiso hμ hb

end Arithmetic.MilnorWood.MarkedCurves.ProofTable

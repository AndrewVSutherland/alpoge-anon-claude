module
public import P.SerreUniformityBounds.WeilRepresentationForms.ArithmeticVariantsCondition4

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open Corollaries Matrix

theorem detDistinct_8 {p : ℕ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hJImpl : TraceZModCondition J) : J.det ≠ 0 ∧ J 1 0 ≠ 0 := by
  refine ⟨by simpa using hJImpl.2 0, fun h0 => hJImpl.2 (J 0 0) ?_⟩
  have h11Impl : J 1 1 = -J 0 0 := by
    have h := hJImpl.1
    rw [Matrix.trace_fin_two] at h
    linear_combination h
  rw [Matrix.det_fin_two, h0, h11Impl]
  ring

theorem detDistinct_3 (h : PrimeAddCharCondition_2) : PrimeAddCharCondition_3 := by
  intro p _ K _ ψ J s V Z ν c hψ hp hJImpl hs hNeInProof hg hV traceFinTwo hν hMem_45 hZImpl hc
  obtain ⟨hdetImpl, h10Impl⟩ := detDistinct_8 hJImpl
  exact h p K ψ J s V Z ν c hψ hp hJImpl.1 hdetImpl h10Impl hs hNeInProof hg hV traceFinTwo hν hMem_45 hZImpl hc

end Arithmetic.Variants.ModularFormHeights

import P.ArithmeticMiyaokaYau.FunctionDegrees.DegreeOfIrreducible
import P.ArithmeticMiyaokaYau.FunctionDegrees.SubmoduleGtIrreducible
noncomputable section
namespace Arithmetic.EffectiveFormImpl
open MvPolynomial FunctionFieldCurves IrreducibleIrreducibleIffTheory

theorem ringHomKer_8 : InlConditionCondition_6 := by
  intro _ hL hT
  refine ⟨fun p D h => coeffEqP p D h, fun D y => totalDegreeLeMul D y, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C p
    refine ⟨fun h a ha => ha p h, fun h => ?_⟩
    let I := RingHom.ker (aeval C.z : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] C.K).toRingHom
    have hI : I.IsPrime := RingHom.ker_isPrime _
    have hp : p ∈ vanishingIdeal ℂ (zeroLocus ℂ I) := by
      rw [mem_vanishingIdeal_iff]
      intro a ha
      rw [mem_zeroLocus_iff] at ha
      change eval a p = 0
      exact h a fun q hq => ha q (RingHom.mem_ker.2 hq)
    rw [vanishingIdeal_zeroLocus_eq_radical, hI.radical] at hp
    exact RingHom.mem_ker.1 hp
  · intro C G hG0Impl h0
    let I := RingHom.ker (aeval C.z : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] C.K).toRingHom
    have hI : I.IsPrime := RingHom.ker_isPrime _
    obtain ⟨f, hf, hfG⟩ := WfDvdMonoid.exists_factors G hG0Impl
    obtain ⟨u, hu⟩ := hfG.symm
    have hmem : f.prod ∈ I := by
      rw [← hu]; exact I.mul_mem_right _ (RingHom.mem_ker.2 h0)
    obtain ⟨b, hb, hbIImpl⟩ := (hI.multiset_prod_mem_iff_exists_mem f).1 hmem
    exact ⟨b, hf b hb, (Multiset.dvd_prod hb).trans hfG.dvd, RingHom.mem_ker.1 hbIImpl⟩
  · intro C G hG h0 a
    refine ⟨fun h => h G h0, fun h p hp => ?_⟩
    obtain ⟨r, rfl⟩ := gDvdH_2 C hG h0 hp
    rw [map_mul, h, zero_mul]
  · intro G hG
    exact ⟨rootSharpMordellConjecture_4 G hG, aevalEqZero_79 G hG⟩
  · intro Γ D y a hD hy ha
    exact evalGt_21 hT hD hy ha
  · intro Γ D y hD hy
    exact submoduleGtIrreducible hL hT hD hy

end Arithmetic.EffectiveFormImpl

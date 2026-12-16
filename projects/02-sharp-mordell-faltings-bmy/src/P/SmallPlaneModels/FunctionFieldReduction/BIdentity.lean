module
public import P.SmallPlaneModels.FunctionFieldReduction.EvalMemCard
public import P.SmallPlaneModels.FunctionFieldReduction.SubmoduleEqOfLeOfFinrankLeEq

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open AlgebraicFunctionFields.V FunctionFieldDifferentials IntermediateField Module Polynomial

namespace NumberFieldFinrankCondition

variable {k L cardFactorial FrameCondition : Type} [Field k] [Field L] [Algebra k L] [Field cardFactorial] [Field FrameCondition] [Algebra cardFactorial FrameCondition]
  {R : NumberFieldFinrankCondition k L cardFactorial FrameCondition}
variable [IsAlgClosed k] [submoduleInProof_4 k L] [IsAlgClosed cardFactorial] [submoduleInProof_4 cardFactorial FrameCondition]

variable {t : L}

omit [IsAlgClosed k] [submoduleInProof_4 k L] [IsAlgClosed cardFactorial] [submoduleInProof_4 cardFactorial FrameCondition] in
private theorem valueNeZero_28 {K E : Type} [Field K] [Field E] [Algebra K E] {x : E}
    (hx : Transcendental K x) : x ≠ 0 := fun h => hx (h ▸ isAlgebraic_zero)

theorem MemTranscendentalTranscendentalData.cardFactorialEqDegree (ht : R.MemTranscendentalTranscendentalData t) :
    (natDegreeBound cardFactorial (R.existsPresheafStalk t))⁻.degree = (natDegreeBound k t)⁻.degree := by
  rw [degreeEqFinrank ht.transcendental, degreeEqFinrank (transcendentalInProof ht.transcendental), ht.finrank_eq]

theorem MemTranscendentalTranscendentalData.cardFactorialMembership (ht : R.MemTranscendentalTranscendentalData t) {m : ℕ} {f : L}
    (hf : f ∈ pImpl (m • (natDegreeBound k t)⁻)) : R.existsPresheafStalk f ∈ pImpl (m • (natDegreeBound cardFactorial (R.existsPresheafStalk t))⁻) := by
  have ht0Impl : t ≠ 0 := valueNeZero_28 (transcendentalInProof ht.transcendental)
  have hTranscendentalDistinct_2 : R.existsPresheafStalk t ≠ 0 := valueNeZero_28 ht.transcendental
  by_cases hW : f ∈ R.W
  swap
  · rw [valueEqZero_116 hW]
    exact (pImpl _).zero_mem
  rw [subalgebraIff_2 ht0Impl] at hf
  rw [subalgebraIff_2 hTranscendentalDistinct_2]
  refine ⟨ht.subalgebraMembership_5 hf.1, ?_⟩
  have h2 := ht.fderivIdentity.subalgebraMembership_5 hf.2
  rwa [huHcardIdentity_2 hW (pow_mem ht.fderivIdentity.mem m), powIdentity_31, eqInvOfMulEqOneRightMulInvCancelEq] at h2

theorem MemTranscendentalTranscendentalData.genusLePow (ht : R.MemTranscendentalTranscendentalData t) : genusImpl cardFactorial FrameCondition ≤ genusImpl k L := by
  have hn0Impl : 0 < (natDegreeBound k t)⁻.degree := degreePos (transcendentalInProof ht.transcendental)
  set m : ℕ := 2 * (genusImpl k L + genusImpl cardFactorial FrameCondition) with hm
  have hmn : (m : ℤ) ≤ m * (natDegreeBound k t)⁻.degree := le_mul_of_one_le_right (by positivity) hn0Impl
  have hd : (m • (natDegreeBound k t)⁻).degree = m * (natDegreeBound k t)⁻.degree := by rw [map_nsmul, nsmul_eq_mul]
  have hdb : (m • (natDegreeBound cardFactorial (R.existsPresheafStalk t))⁻).degree = m * (natDegreeBound k t)⁻.degree := by
    rw [map_nsmul, nsmul_eq_mul, ht.cardFactorialEqDegree]
  have hg0 : (0 : ℤ) ≤ genusImpl cardFactorial FrameCondition := Nat.cast_nonneg _
  have hg1 : (0 : ℤ) ≤ genusImpl k L := Nat.cast_nonneg _
  have hmcImpl : (m : ℤ) = 2 * ((genusImpl k L : ℤ) + genusImpl cardFactorial FrameCondition) := by rw [hm]; push_cast; ring
  have e := canonicalHeightsEqDegree (D := m • (natDegreeBound k t)⁻) (by rw [hd]; linarith)
  have evalIdentity := canonicalHeightsEqDegree (D := m • (natDegreeBound cardFactorial (R.existsPresheafStalk t))⁻) (by rw [hdb]; linarith)
  have hle : canonicalHeights_2 (m • (natDegreeBound k t)⁻) ≤ canonicalHeights_2 (m • (natDegreeBound cardFactorial (R.existsPresheafStalk t))⁻) :=
    ht.finrankBound_46 fun _ hf => ht.cardFactorialMembership hf
  have hle' : (canonicalHeights_2 (m • (natDegreeBound k t)⁻) : ℤ) ≤ canonicalHeights_2 (m • (natDegreeBound cardFactorial (R.existsPresheafStalk t))⁻) := by exact_mod_cast hle
  rw [hd] at e
  rw [hdb] at evalIdentity
  have : (genusImpl cardFactorial FrameCondition : ℤ) ≤ genusImpl k L := by linarith
  exact_mod_cast this

theorem MemTranscendentalTranscendentalData.cardFactorialEqB (ht : R.MemTranscendentalTranscendentalData t) (hg : genusImpl k L = genusImpl cardFactorial FrameCondition) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ b ∈ pImpl (m • (natDegreeBound cardFactorial (R.existsPresheafStalk t))⁻),
      ∃ f ∈ pImpl (m • (natDegreeBound k t)⁻), f ∈ R.W ∧ R.existsPresheafStalk f = b := by
  have hn0Impl : 0 < (natDegreeBound k t)⁻.degree := degreePos (transcendentalInProof ht.transcendental)
  refine ⟨2 * genusImpl k L, fun m hm b hb => ?_⟩
  have hm' : ((2 * genusImpl k L : ℕ) : ℤ) ≤ m := by exact_mod_cast hm
  have hmn : (m : ℤ) ≤ m * (natDegreeBound k t)⁻.degree := le_mul_of_one_le_right (by positivity) hn0Impl
  have hd : (m • (natDegreeBound k t)⁻).degree = m * (natDegreeBound k t)⁻.degree := by rw [map_nsmul, nsmul_eq_mul]
  have hdb : (m • (natDegreeBound cardFactorial (R.existsPresheafStalk t))⁻).degree = m * (natDegreeBound k t)⁻.degree := by
    rw [map_nsmul, nsmul_eq_mul, ht.cardFactorialEqDegree]
  push_cast at hm'
  have e := canonicalHeightsEqDegree (D := m • (natDegreeBound k t)⁻) (by rw [hd]; linarith)
  have evalIdentity := canonicalHeightsEqDegree (D := m • (natDegreeBound cardFactorial (R.existsPresheafStalk t))⁻) (by rw [hdb, ← hg]; linarith)
  rw [hd] at e
  rw [hdb, ← hg] at evalIdentity
  have hle : (canonicalHeights_2 (m • (natDegreeBound cardFactorial (R.existsPresheafStalk t))⁻) : ℤ) ≤ canonicalHeights_2 (m • (natDegreeBound k t)⁻) := by linarith
  have hres := ht.submoduleEqOfLeOfFinrankLeEq (E := pImpl (m • (natDegreeBound k t)⁻)) (E' := pImpl (m • (natDegreeBound cardFactorial (R.existsPresheafStalk t))⁻))
    (fun _ hf => ht.cardFactorialMembership hf) (by exact_mod_cast hle)
  rw [← hres, iffSubmoduleSubsetSpan_2] at hb
  exact hb

theorem MemTranscendentalTranscendentalData.bIdentity_11 (ht : R.MemTranscendentalTranscendentalData t) (hg : genusImpl k L = genusImpl cardFactorial FrameCondition) {b : FrameCondition}
    (hb : b ∈ subalgebraInProof_27 cardFactorial (R.existsPresheafStalk t)) : ∃ f ∈ subalgebraInProof_27 k t, f ∈ R.W ∧ R.existsPresheafStalk f = b := by
  have ht0Impl : t ≠ 0 := valueNeZero_28 (transcendentalInProof ht.transcendental)
  obtain ⟨m₀, hm₀⟩ := ht.cardFactorialEqB hg
  obtain ⟨m₁, hm₁⟩ := subalgebraIff_5.mp hb
  obtain ⟨f, hf, hfW, hfb⟩ := hm₀ (max m₀ m₁) (le_max_left _ _) b (hm₁ _ (le_max_right _ _))
  exact ⟨f, ((subalgebraIff_2 ht0Impl _).mp hf).1, hfW, hfb⟩

end NumberFieldFinrankCondition

end Arithmetic.CurveReduction

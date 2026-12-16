module
public import P.SmallPlaneModels.FunctionFieldReduction.ExistsCardFactorial
public import P.SmallPlaneModels.FunctionFieldReduction.SumIdentity
public import P.SmallPlaneModels.FunctionFieldReduction.BIdentity
public import P.SmallPlaneModels.DifferentialsAndResidues.FinrankEqGenus

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open AlgebraicFunctionFields.V FunctionFieldDifferentials IntermediateField Module Polynomial

namespace NumberFieldFinrankCondition

variable {k L : Type} [Field k] [Field L] [Algebra k L] {ι : Type} [Fintype ι] {x : L} {y : ι → L}

theorem sumLeWithZero [IsAlgClosed k] [submoduleInProof_4 k L] {cardFactorial FrameCondition : Type} [Field cardFactorial] [Field FrameCondition] [Algebra cardFactorial FrameCondition]
    [IsAlgClosed cardFactorial] [submoduleInProof_4 cardFactorial FrameCondition] {R : NumberFieldFinrankCondition k L cardFactorial FrameCondition} (hP : R.DependentCondition x) {t : L} (ht : R.MemTranscendentalTranscendentalData t) {n : ℕ}
    {a b : Fin n → L} (ha : ∀ i, a i ∈ subalgebraInProof_27 k t) (hb : ∀ i, b i ∈ subalgebraInProof_27 k t)
    (haW : ∀ i, a i ∈ R.W) (hbW : ∀ i, b i ∈ R.W) {Q : valuationSubringInProof cardFactorial FrameCondition} (hQ : Q.1 (R.existsPresheafStalk t) ≤ 1) :
    Q.1 (R.existsPresheafStalk (∑ i, a i * derivationRatFunc k x (b i))) ≤ WithZero.exp (supportValuationSubring cardFactorial (R.existsPresheafStalk x) Q) := by
  rw [sumIdentity_50 fun i _ => mul_mem (haW i) (hP.hMem_11 _ (hbW i))]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [huHcardIdentity_2 (haW i) (hP.hMem_11 _ (hbW i)), hP.hCardFactorialIdentity _ (hbW i), map_mul]
  exact mul_le_of_le_one_of_le (ht.subalgebraMembership_5 (ha i) Q hQ)
    (withZeroBound_8 hP.cardFactorial_10 (ht.subalgebraMembership_5 (hb i) Q hQ))

theorem genusIdentity_3 [IsAlgClosed k] [submoduleInProof_4 k L] (hx : CoeffSubfieldCondition k x)
    (hy : Submodule.span k⟮x⟯ (Set.range y) = ⊤) :
    ∃ T : Finset k, ∀ (cardFactorial FrameCondition : Type) [Field cardFactorial] [Field FrameCondition] [Algebra cardFactorial FrameCondition] [IsAlgClosed cardFactorial] [submoduleInProof_4 cardFactorial FrameCondition]
      (R : NumberFieldFinrankCondition k L cardFactorial FrameCondition), R.OrthonormalCondition x y → (∀ a ∈ T, a ∈ R.valuationSubringInProof_11) → R.DependentCondition x →
        genusImpl k L = genusImpl cardFactorial FrameCondition := by
  classical
  let e := Module.finBasis k (pImpl (supportValuationSubring k x))
  let u : Fin (finrank k (pImpl (supportValuationSubring k x))) → L := fun i => (e i : L)
  have hu : LinearIndependent k u := e.linearIndependent.map' _ (pImpl (supportValuationSubring k x)).ker_subtype
  have hmem : ∀ i, u i ∈ pImpl (supportValuationSubring k x) := fun i => (e i).2
  have hxi : Transcendental k x⁻¹ := fun h => hx.1 (IsAlgebraic.inv_iff.1 h)
  choose n a b ha hb hab using fun i => sumIdentity_318 hx hx.1 (hmem i)
  choose n' a' b' ha' hb' hab' using fun i => sumIdentity_318 hx hxi (hmem i)
  obtain ⟨T₁, hT₁⟩ := existsCardFactorial hy hu
  let s : Finset L := Finset.univ.biUnion fun i =>
    (Finset.univ.image (a i) ∪ Finset.univ.image (b i)) ∪ (Finset.univ.image (a' i) ∪ Finset.univ.image (b' i))
  obtain ⟨T₂, hT₂⟩ := fMembership_14 hy s
  refine ⟨T₁ ∪ T₂, fun cardFactorial FrameCondition _ _ _ _ _ R hF hT hP => le_antisymm ?_ hF.spanEqTop_2.genusLePow⟩
  have hO := hT₁ cardFactorial FrameCondition R hF fun c hc => hT c (Finset.mem_union_left _ hc)
  have hW := hT₂ cardFactorial FrameCondition R hF fun c hc => hT c (Finset.mem_union_right _ hc)
  have hsIImpl : ∀ i, ∀ {f : L}, f ∈ (Finset.univ.image (a i) ∪ Finset.univ.image (b i)) ∪
      (Finset.univ.image (a' i) ∪ Finset.univ.image (b' i)) → f ∈ s :=
    fun i _ hf => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hf⟩
  have himImpl : ∀ {m : ℕ} {g : Fin m → L} (j : Fin m), g j ∈ Finset.univ.image g :=
    fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hs : ∀ i, (∀ j, a i j ∈ R.W) ∧ (∀ j, b i j ∈ R.W) ∧ (∀ j, a' i j ∈ R.W) ∧ (∀ j, b' i j ∈ R.W) :=
    fun i => ⟨fun j => hW _ (hsIImpl i (Finset.mem_union_left _ (Finset.mem_union_left _ (himImpl j)))),
      fun j => hW _ (hsIImpl i (Finset.mem_union_left _ (Finset.mem_union_right _ (himImpl j)))),
      fun j => hW _ (hsIImpl i (Finset.mem_union_right _ (Finset.mem_union_left _ (himImpl j)))),
      fun j => hW _ (hsIImpl i (Finset.mem_union_right _ (Finset.mem_union_right _ (himImpl j))))⟩
  have hres : ∀ i, R.existsPresheafStalk (u i) ∈ pImpl (supportValuationSubring cardFactorial (R.existsPresheafStalk x)) := by
    intro i Q
    by_cases hQ : Q.1 (R.existsPresheafStalk x) ≤ 1
    · rw [hab i]
      exact sumLeWithZero hP hF.spanEqTop_2 (ha i) (hb i) (hs i).1 (hs i).2.1 hQ
    · have hQ' : Q.1 (R.existsPresheafStalk x⁻¹) ≤ 1 := by
        rw [eqInvOfMulEqOneRightMulInvCancelEq, map_inv₀]
        exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 hQ))
      rw [hab' i]
      exact sumLeWithZero hP hF.spanEqTop_2.fderivIdentity (ha' i) (hb' i) (hs i).2.2.1 (hs i).2.2.2 hQ'
  have hli : LinearIndependent cardFactorial fun i => (⟨R.existsPresheafStalk (u i), hres i⟩ : pImpl (supportValuationSubring cardFactorial (R.existsPresheafStalk x))) :=
    LinearIndependent.of_comp (pImpl (supportValuationSubring cardFactorial (R.existsPresheafStalk x))).subtype hO.linearIndependent
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  have h1 := (degreeEqGenus hx).2
  have h2 := (degreeEqGenus hP.cardFactorial_10).2
  unfold canonicalHeights_2 at h1 h2
  omega

end NumberFieldFinrankCondition

end Arithmetic.CurveReduction

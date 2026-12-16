import P.TranscendenceValuations.DualDerivationBases.UncurryL
import P.TranscendenceValuations.DualDerivationBases.SolveUncurry
set_option autoImplicit false

namespace UniformBoundedness.mvPolynomialMatrix
open MvPolynomial IntermediateField ValuationHeightToolkit

theorem differentiableOnGtEval : IntermediateFieldCountableCondition := fun k Q _ _ _ _ E M δ I F Y hp hI hF nd hY h => by
  obtain ⟨c, F', c0, h1, h2⟩ := algebraMapIdentity_4 hp hI hF nd hY h
  exact ⟨c, F', c0, h1, h2, le_antisymm Ideal.map_comap_le fun P hP => pMemI_2 (E := E) fun φ => Ideal.mem_map_of_mem _
    (coeffMemL hI hY (fun x hx => ⟨(h x hx).1, (h x hx).2.1⟩) φ hP)⟩

variable {Q L ι : Type} [Field Q] [Field L] [Algebra Q L] [Fintype ι] {I : Ideal (MvPolynomial ι Q)} {F : ι → MvPolynomial ι Q} {δ : ℕ}
theorem vanishingIdealIff (hI : Hom I) (hF : ∀ j, (F j).IsHomogeneous δ) (hδ : δ ≠ 0) {N : ι → ℕ} {g : ι → ι → MvPolynomial ι Q}
    (h : ∀ i, X i ^ N i - ∑ j, g i j * F j ∈ I) {x : ι → L} (hx : I ≤ colLeSpan Q x) (i : ι) :
    IsIntegral (adjoin Q (Set.range (matrixInProof_44 F x))) (x i) := by
  refine (D.isIntegralIffMonic (adjoin Q (Set.range (matrixInProof_44 F x))).toSubalgebra (x i)).2 fun O hO => ?_
  rcases eq_or_ne x 0 with rfl | h0
  · exact zero_mem _
  have o a ha := (O.valuation_le_one_iff _).2 (hO a ha)
  have := (valuationEqOne_2 hI hF h O (fun _ _ _ => o _ (Subalgebra.algebraMap_mem _ _)) hx h0).trans
    (mul_le_one' le_rfl (Finset.sup_le fun j _ => o _ (subset_adjoin Q _ ⟨j, rfl⟩)))
  exact (O.valuation_le_one_iff _).1 ((valuationBound_41 O x i).trans ((pow_le_one_iff hδ).1 this))
theorem mvPolynomialEqAdjoin [IsAlgClosed Q] (hp : I.IsPrime) (hI : Hom I) (hF : ∀ j, (F j).IsHomogeneous δ) (hδ : δ ≠ 0)
    (maps : ∀ P ∈ I, bind₁ F P ∈ I) (nd : ∀ x : ι → Q, I ≤ colLeSpan Q x → matrixInProof_44 F x = 0 → x = 0) {G : MvPolynomial ι Q}
    (h : bind₁ F G ∈ I) : G ∈ I := by_contra fun n => by
  obtain ⟨L, _, _, -, x, rfl⟩ := D.valuationIdentity_4 hp
  obtain ⟨N, g, hg⟩ := mvPolynomialMemIsHomogeneous nd
  have e (P) (q : bind₁ F P ∈ colLeSpan Q x) : P ∈ colLeSpan Q (matrixInProof_44 F x) := (aeval_bind₁ x F P).symm.trans q
  have : (colLeSpan Q (matrixInProof_44 F x)).IsPrime := RingHom.ker_isPrime _
  have l := EvenAevalIdentityValuationData.trdegStrictBound (P := colLeSpan Q x) (Q := colLeSpan Q (matrixInProof_44 F x))
    (lt_of_le_of_ne (fun P q => e P (maps P q)) fun q => n (q ▸ e G h))
  rw [← D.trdegIdentity, ← D.trdegIdentity] at l
  refine l.not_ge (trdegBound_8 _ ?_)
  rintro _ ⟨i, rfl⟩
  exact (vanishingIdealIff hI hF hδ hg le_rfl i).isAlgebraic

end UniformBoundedness.mvPolynomialMatrix

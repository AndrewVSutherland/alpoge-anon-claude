module
public import P.BombieriLangHeights.ExplicitHeights.ExistsQuotOfSize
public import P.BombieriLangHeights.ExplicitHeights.ExistsArithmeticEffectiveForm
public import P.BombieriLangHeights.ExplicitHeights.ChartValuation
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.HunitPrimeSpectrum

@[expose] public section

noncomputable section
namespace Arithmetic.ExplicitHeights.PairLiftCondition
open AbcStatement MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm

theorem existsElim_2 (P : Pair) (m k N : ℕ) (f : Fin N → P.K)
    (hf : ∀ i, P.AevalConditionMatrixDetCondition m k (f i)) :
    ∃ g T, QuotOfSizeMatrixDetCondition g P T m k f ∧ TagMatrixIccData g P m k f := by
  classical
  obtain ⟨𝒞⟩ := PairForm.hunitPrimeSpectrum P m k N f hf
  obtain ⟨T, hT⟩ := existsIsTranscendenceBasis_3 P P.x P.hIntermediateFieldEqTop
  let ι : Type :=
    (Fin 𝒞.measurableSetLeVolume × Fin 𝒞.algebraMapIff × Fin m × Fin P.n) ⊕ (Fin (P.M + 1) × Fin (P.M + 1) × Bool)
  let v : ι → P.K := Sum.elim (fun q => 𝒞.u q.1 q.2.1 q.2.2.1 q.2.2.2)
    fun q => if q.2.2 then 1 + P.x q.1 / P.x q.2.1 else P.x q.1 / P.x q.2.1
  let e := Fintype.equivFin ι
  let u := v ∘ e.symm
  have distCone : EqnCondition_2 P m k u f := chartValuation 𝒞 u
    (fun p a l i => ⟨e (.inl (p, a, l, i)), by simp [u, v]⟩)
    fun i b => ⟨⟨e (.inr (i, b, false)), by simp [u, v]⟩, ⟨e (.inr (i, b, true)), by simp [u, v]⟩⟩
  obtain ⟨g₁, hg₁⟩ := existsQuotOfSize_2 P u
  obtain ⟨g₂, hg₂⟩ := existsQuotOfSize_2 P fun i => f i / P.matrixDet (P.x ∘ T) ^ m
  choose g₃ hg₃ using existsArithmeticEffectiveForm P hT
  choose g₄ hg₄ using fun j => boundedDegreeEqAeval (P.g j)
  have h₃ : ∀ b, g₃ b ≤ ∑ b, g₃ b := fun b =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
  have h₄ : ∀ j, g₄ j ≤ ∑ j, g₄ j := fun j =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  obtain ⟨G, hM, hN, ht, hG₁, hG₂, hOneBound_47, hcompHG⟩ : ∃ G, P.M + P.r ≤ G ∧ m + k + N ≤ G ∧
      Fintype.card ι ≤ G ∧ g₁ ≤ G ∧ g₂ ≤ G ∧ (∀ b, g₃ b ≤ G) ∧ ∀ j, g₄ j ≤ G :=
    ⟨P.M + P.r + (m + k + N) + Fintype.card ι + g₁ + g₂ + ∑ b, g₃ b + ∑ j, g₄ j,
      by omega, by omega, by omega, by omega, by omega,
      fun b => by have := h₃ b; omega, fun j => by have := h₄ j; omega⟩
  refine ⟨G, T, ⟨⟨hM, hT.1, fun b => algOfSize (hOneBound_47 b) (hg₃ b),
    fun j => boundedDegree (hcompHG j) (hg₄ j)⟩, hN, fun i => quotOfSize hG₂ (hg₂ i)⟩, _, ht, u,
    fun l => quotOfSize hG₁ (hg₁ l), distCone⟩

end Arithmetic.ExplicitHeights.PairLiftCondition

import P.TranscendenceValuations.CartierOperators.PerfectFieldValuation
import P.TranscendenceValuations.ProjectiveEndomorphisms.ToSUncurry
set_option autoImplicit false

namespace UniformBoundedness.RelativeReductionModP
open IntermediateField Filter ValuationHeightToolkit Submodule
open ReductionModP hiding subringPadicAlgCl Wf KillingFormToSubmoduleCondition CharZeroCardCondition ProCondition ProConditionCharPCondition ProConditionFiniteDimensional FullCondition_2 ValuationCondition Dv SubmoduleCharZeroCondition UniformBoundsGeneralPosition FiniteDimensionalFinrankCondition_2 SubringContainsSpecialLinear FrameValuationCondition FullCondition_3 FullConditionCharZeroCondition ValuationCondition_8
noncomputable section
variable (k : Type) [Field k]
class subringPadicAlgCl (K : Type) [Field K] [Algebra k K] : Prop extends CharZero K where
  fg : (⊤ : IntermediateField k K).FG
  reg : ∀ a : K, IsAlgebraic k a → a ∈ (⊥ : IntermediateField k K)
abbrev Wf := ∀ (K : Type) [Field K] [Algebra k K], ℕ → ValuationSubring K
variable {k} in
structure KillingFormToSubmoduleCondition (W : Wf k) : Prop where
  charPIsLocalRing : ∀ᶠ p in filterInProof, (W k p).valuation p < 1
  mem : ∀ (K : Type) [Field K] [Algebra k K] [subringPadicAlgCl k K] (a : K), ∀ᶠ p in filterInProof, a ∈ W K p
  map : ∀ (K K' : Type) [Field K] [Field K'] [Algebra k K] [subringPadicAlgCl k K] [Algebra k K'] [subringPadicAlgCl k K'] (α : K →ₐ[k] K'),
    ∀ᶠ p in filterInProof, (W K' p).comap (α : K →+* K') = W K p
  ind : ∀ (K K' ι : Type) [Field K] [Field K'] [Algebra k K] [subringPadicAlgCl k K] [Algebra k K'] [subringPadicAlgCl k K'] [Algebra K K'] [IsScalarTower k K K'] [Finite ι] (g : ι → K'), LinearIndependent K g →
    ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W K p) (W K' p)], LinearIndependent (ValuationSubringOverCondition (W K p)) (submoduleInProof_2 (W K' p) ∘ g)
  valuationBound_15 : ∀ (K ι : Type) [Field K] [Algebra k K] [subringPadicAlgCl k K] [Finite ι] (z : ι → K), AlgebraicIndependent k z →
    ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W k p) (W K p)], AlgebraicIndependent (ValuationSubringOverCondition (W k p)) (submoduleInProof_2 (W K p) ∘ z)
def CharZeroCardCondition : Prop := ∃ W : Wf k, KillingFormToSubmoduleCondition W
def ProCondition (P : ∀ (_ : Wf k) (K K' : Type) [Field K] [Field K'] [Algebra k K] [subringPadicAlgCl k K] [Algebra k K'] [subringPadicAlgCl k K'] [Algebra K K'] [IsScalarTower k K K'], Prop) : Prop :=
  ∀ W : Wf k, KillingFormToSubmoduleCondition W → ∀ (K K' : Type) [Field K] [Field K'] [Algebra k K] [subringPadicAlgCl k K] [Algebra k K'] [subringPadicAlgCl k K'] [Algebra K K'] [IsScalarTower k K K'], P W K K'
def ProConditionCharPCondition : Prop := ProCondition k fun W K K' _ _ _ _ _ _ _ _ => (∀ᶠ p in filterInProof, Nonempty (subringMvPolynomial_3 (W K p) (W K' p)) ∧ CharP (ValuationSubringOverCondition (W K p)) p ∧ PerfectField (ValuationSubringOverCondition (W k p))) ∧
  (∀ p [subringMvPolynomial_3 (W K p) (W K' p)] U a, a ∈ grpOver (W K p) (W K' p) U ↔ ∃ g ∈ U, g ∈ W K' p ∧ submoduleInProof_2 _ g = a) ∧
  (∀ s : Set K', s.Finite → ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W K p) (W K' p)], grpOver (W K p) (W K' p) (span K s) = span _ (submoduleInProof_2 _ '' s) ∧
    (adjoin K s = ⊤ → adjoin (ValuationSubringOverCondition (W K p)) (submoduleInProof_2 (W K' p) '' s) = ⊤)) ∧
  ∀ U U' : Submodule K K', U.FG → U'.FG → (∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W K p) (W K' p)], grpOver (W K p) (W K' p) (U * U') = grpOver _ _ U * grpOver _ _ U' ∧
    grpOver (W K p) (W K' p) (U ⊔ U') = grpOver _ _ U ⊔ grpOver _ _ U' ∧ (grpOver (W K p) (W K' p) U ≤ grpOver _ _ U' → U ≤ U')) ∧
    ∀ T : K' →ₗ[K] K', ∀ᶠ p in filterInProof, ∀ g ∈ U, g ∈ W K' p → T g ∈ W K' p ∧
      (submoduleInProof_2 (W K' p) (T g) = 0 → ∃ g' ∈ U, T g' = 0 ∧ submoduleInProof_2 (W K' p) g' = submoduleInProof_2 _ g)
def ProConditionFiniteDimensional : Prop := ProCondition k fun W K K' _ _ _ _ _ _ _ _ => (FiniteDimensional K K' → ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W K p) (W K' p)],
    Module.finrank (ValuationSubringOverCondition (W K p)) (ValuationSubringOverCondition (W K' p)) = Module.finrank K K' ∧ ∀ a ∈ W K' p, Algebra.trace K K' a ∈ W K p ∧
      Algebra.trace (ValuationSubringOverCondition (W K p)) _ (submoduleInProof_2 (W K' p) a) = submoduleInProof_2 _ (Algebra.trace K K' a)) ∧
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D, frameInProof (k := k) z D → ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W k p) (W K p)],
    ∃ D', frameInProof (k := ValuationSubringOverCondition (W k p)) (submoduleInProof_2 (W K p) ∘ z) D' ∧ ∀ i, ∀ a ∈ W K p, D i a ∈ W K p ∧ D' i (submoduleInProof_2 _ a) = submoduleInProof_2 _ (D i a)
def FullCondition_2 : Prop := ∀ W : Wf k, KillingFormToSubmoduleCondition W → ∀ ν a n e (Ω Y R : Type) [Field Ω] [Field Y] [Field R] [Algebra k Ω] [subringPadicAlgCl k Ω] [Algebra k Y] [subringPadicAlgCl k Y] [Algebra k R] [subringPadicAlgCl k R] [Algebra Ω R] [Algebra Ω Y]
  [Algebra Y R] (S : mvPowerSeries_3 ν Ω Y R), S.SubringLamCondition k → S.FullImpl a n e → ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W Ω p) (W R p)] [subringMvPolynomial_3 (W Ω p) (W Y p)] [subringMvPolynomial_3 (W Y p) (W R p)]
    [subringMvPolynomial_3 (W k p) (W Ω p)] [subringMvPolynomial_3 (W k p) (W Y p)] [subringMvPolynomial_3 (W k p) (W R p)], ∃ S' : mvPowerSeries_3 ν (ValuationSubringOverCondition (W Ω p)) (ValuationSubringOverCondition (W Y p)) (ValuationSubringOverCondition (W R p)),
      S'.SubringLamCondition (ValuationSubringOverCondition (W k p)) ∧ S'.FullImpl a n e ∧ S'.t = submoduleInProof_2 _ ∘ S.t ∧ S'.y = submoduleInProof_2 _ ∘ S.y ∧ S'.x = submoduleInProof_2 _ ∘ S.x ∧ S'.E n a = grpOver _ _ (S.E n a)

section
variable {k} {L σ : Type} [Field L] [Algebra k L] [subringPadicAlgCl k L] [Fintype σ] [DecidableEq σ]
def ValuationCondition (W : Wf k) (z : σ → L) (s : ℕ) (G : Submodule k L) (I : Finset ℕ) (H : ℕ → Submodule k L) (U : Set L) : Prop :=
  ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W k p) (W L p)] C, GenLinMonPerfectFieldData p (submoduleInProof_2 (W L p) ∘ z) C → ∀ j, ∀ r ∈ I, p = s * j + r →
    ∀ g ∈ grpOver (W k p) (W L p) G ^ j * grpOver _ _ (H r), C g ∈ submoduleInProof_2 (W L p) '' U
variable (k) in
def Dv {L σ : Type} [Field L] [Algebra k L] (O : ValuationSubring L) (u : σ → L) (i : σ) : Prop := Over k O ∧ O.valuation (u i) < 1 ∧
  ∀ P : MvPolynomial {j // j ≠ i} k, P ≠ 0 → O.valuation (MvPolynomial.aeval (fun j => u j.1) P) = 1
end
def SubmoduleCharZeroCondition (P : ∀ {L σ : Type} [Field L] [Algebra k L] [subringPadicAlgCl k L] [Fintype σ] [DecidableEq σ], (σ → L) → ℕ → Submodule k L → Finset ℕ → (ℕ → Submodule k L) →
    (Set L → Prop) → Prop) : Prop := ∀ W : Wf k, KillingFormToSubmoduleCondition W → ∀ (L σ : Type) [Field L] [Algebra k L] [subringPadicAlgCl k L] [Fintype σ] [DecidableEq σ] (z : σ → L) D s G I H,
  frameInProof (k := k) z D → 0 < s → G.FG → (∀ r, (H r).FG) → P z s G I H (ValuationCondition W z s G I H)
def UniformBoundsGeneralPosition : Prop := SubmoduleCharZeroCondition k fun {L _ _ _ _ _ _} _ _ _ _ _ TwoFamGenSymData => ∃ M : Submodule k L, M.FG ∧ TwoFamGenSymData M
def FiniteDimensionalFinrankCondition_2 : Prop := SubmoduleCharZeroCondition k fun {L _ _ _ _ _ _} z s G I H TwoFamGenSymData => ∀ (M : Submodule k L) O u i D (w : L), M.FG → TwoFamGenSymData M → frameInProof (k := k) u D → Dv k O u i →
  w ≠ 0 → (∀ g ∈ G, O.valuation g < O.valuation w) ∨ ((∀ g ∈ G, O.valuation g ≤ O.valuation w) ∧ ∀ r ∈ I, ∀ η ∈ H r,
    O.valuation (η * arithmeticEqMvPolynomial D z * u i) ^ s < O.valuation w ^ r) → ∀ g ∈ M, O.valuation (g * arithmeticEqMvPolynomial D z * u i) ^ s < O.valuation w ∨
      ∃ M' < M, TwoFamGenSymData M'
def SubringContainsSpecialLinear : Prop := SubmoduleCharZeroCondition k fun {L _ _ _ _ _ _} _ _ _ _ _ TwoFamGenSymData => ∀ (M : Submodule k L) (Ω : Type) [Field Ω] [Algebra k Ω] [subringPadicAlgCl k Ω] [Algebra Ω L] [IsScalarTower k Ω L] (U : Submodule Ω L),
  M.FG → U.FG → TwoFamGenSymData M → TwoFamGenSymData U → TwoFamGenSymData (M ∩ U)
def FrameValuationCondition : Prop := ∀ (L σ : Type) [Field L] [Algebra k L] [Fintype σ] [DecidableEq σ] O (u z : σ → L) i D, frameInProof (k := k) u D → Dv k O u i →
  O.valuation (arithmeticEqMvPolynomial D z * u i) ≤ ∏ j, O.valuation (z j) ∧ ((∀ j, z j ∈ O) → O.valuation (arithmeticEqMvPolynomial D z * u i) < 1)
def FullCondition_3 : Prop := ∀ ν a n e (Ω Y R : Type) [Field Ω] [Field Y] [Field R] [Algebra k Ω] [subringPadicAlgCl k Ω] [Algebra k Y] [subringPadicAlgCl k Y] [Algebra k R] [subringPadicAlgCl k R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R]
  (S : mvPowerSeries_3 ν Ω Y R), S.SubringLamCondition k → S.FullImpl a n e → ∀ (L : Type) [Field L] [Algebra k L] [subringPadicAlgCl k L] [Algebra Ω L] [IsScalarTower k Ω L] m (ι : Fin m → R →ₐ[Ω] L) l (X : Fin l → R) (s c l' : ℕ)
  (b : Fin l' → Ω), (∃ D, frameInProof (k := k) (S.Z ι) D) → 0 < s → span Ω (Set.range X) * S.V ^ c = S.V ^ (s + c) → Set.range S.t ⊆ Set.range b →
  (∀ O : ValuationSubring R, Over k O → (∀ j, algebraMap Ω R (b j) ∈ O) → valueGroupInProof O S.x ^ s ≤ valueGroupInProof O X) →
  ∃ M : Set L, span Ω M = ∏ i, (S.E n a).map (ι i).toLinearMap ∧ ∀ g ∈ M, ∀ O u i D, frameInProof (k := k) u D → Dv k O u i →
    O.valuation (g * arithmeticEqMvPolynomial D (S.Z ι) * u i) ^ s < max 1 (valueGroupInProof O (algebraMap Ω L ∘ b)) ^ ((ν.q + 1) * s) * ∏ j, valueGroupInProof O (ι j ∘ X) ^ a
def FullConditionCharZeroCondition : Prop := DetConditionCharPCondition → MvPolynomialAnalyticOnNhdCondition → ValuationConditionSubCondition → CharZeroCardCondition k → ProConditionCharPCondition k → ProConditionFiniteDimensional k → FullCondition_2 k → UniformBoundsGeneralPosition k → FiniteDimensionalFinrankCondition_2 k → SubringContainsSpecialLinear k → FrameValuationCondition k → FullCondition_3 k
def CsImpl (Ω L : Type) [Field Ω] [Field L] [CharZero L] [Algebra Ω L] : Prop := ∀ a : L, IsAlgebraic ℚ a → a ∈ (⊥ : IntermediateField Ω L)
def CharZeroFullCondition : Prop := ∀ ν a n e (Ω Y R : Type) [Field Ω] [Field Y] [Field R] [CharZero Ω] [CharZero Y] [CharZero R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R]
  (S : mvPowerSeries_3 ν Ω Y R), CsImpl Ω Y → CsImpl Ω R → S.SubringLamCondition ℚ → S.FullImpl a n e → ∀ (L : Type) [Field L] [CharZero L] [Algebra Ω L] m (ι : Fin m → R →ₐ[Ω] L) l (X : Fin l → R) (s c l' : ℕ)
  (b : Fin l' → Ω), CsImpl Ω L → (∃ D, frameInProof (k := ℚ) (S.Z ι) D) → 0 < s → span Ω (Set.range X) * S.V ^ c = S.V ^ (s + c) → Set.range S.t ⊆ Set.range b →
  (∀ O : ValuationSubring R, Over ℚ O → (∀ j, algebraMap Ω R (b j) ∈ O) → valueGroupInProof O S.x ^ s ≤ valueGroupInProof O X) →
  ∃ M : Set L, span Ω M = ∏ i, (S.E n a).map (ι i).toLinearMap ∧ ∀ g ∈ M, ∀ O u i D, frameInProof (k := ℚ) u D → ReductionModP.Dv O u i →
    O.valuation (g * arithmeticEqMvPolynomial D (S.Z ι) * u i) ^ s < max 1 (valueGroupInProof O (algebraMap Ω L ∘ b)) ^ ((ν.q + 1) * s) * ∏ j, valueGroupInProof O (ι j ∘ X) ^ a
def CharZeroIsAlgebraicCondition_7 : Prop := (∀ (k : Type) [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k], FullCondition_3 k) → CharZeroFullCondition
def ValuationCondition_8 : Prop := MvPolynomialEvalCondition_4 → CharZeroFullCondition → S.CharZeroFamCondition_3

end
end UniformBoundedness.RelativeReductionModP

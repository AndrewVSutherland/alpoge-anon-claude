import P.ShafarevichVarieties.GeneralTypeCase.IsSmooth
import P.ShafarevichVarieties.ComputableSearch.ConductorLevelGenConditionSearchData

noncomputable section

open MvPolynomial IsLocalRing SmoothHypersurfaces SmoothHypersurfaces.EffectiveFormImpl ProjectiveVarieties.E ProjectiveVarieties.SmoothCase

namespace ProjectiveVarieties.W

def ModelCondition : Prop := ∀ (N n : ℕ) (A : Type) [CommRing A] (I : Ideal (AddSubmonoidSubmoduleCarrier N A)),
  (∀ d a b, IdealMvPolynomialCutMoveData n d a b I → IsSmooth n I ∧ (∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) ∧
    ∀ D, d ≤ D → IdealMvPolynomialCutMoveData n D a b I) ∧ (IsSmooth n I → (∀ g : GL (Fin N) A, IsSmooth n (move g I)) ∧
      (∀ (B : Type) [CommRing B] (ψ : A →+* B), IsSmooth n (I.map (map ψ))) ∧ (Nontrivial A → n + 1 ≤ N))

def CharZeroTotalDegreeCondition : Prop := affineHeightIdeal fun σ D => ∀ c ≤ σ, ∀ (F L : Type) [Field F] [CharZero F] [Field L] [Algebra F L]
  (G : Fin c → AddSubmonoidSubmoduleCarrier c F) (x : Fin c → L) (t : AddSubmonoidSubmoduleCarrier c F), (∀ j, (G j).totalDegree ≤ σ ∧ aeval x (G j) = 0) →
  aeval x (adjugateEqPerm G id id) ≠ 0 → t.totalDegree ≤ 1 →
    ∃ χ : Polynomial F, χ ≠ 0 ∧ χ.natDegree ≤ D ∧ Polynomial.aeval (aeval x t) χ = 0

def CharZeroValuationSubringCondition_2 : Prop := ∀ (N c D : ℕ) (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L]
  (O : ValuationSubring K) (ξ : Fin N → L) (κ : Fin c → Fin N) (I : Ideal (AddSubmonoidSubmoduleCarrier N O)) (t : Fin N → O)
  (x : Fin N → ResidueField O) (χ : Polynomial (IntermediateField.adjoin K (ξ '' (Set.range κ)ᶜ))),
  (∀ f, f ∈ I ↔ aeval ξ (map O.subtype f) = 0) → (∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) →
  (AlgebraicIndependent K fun i : {i // i ∉ Set.range κ} => ξ i) →
  (∀ i, IsIntegral (Subring.closure (algebraMap K L '' O ∪ ξ '' (Set.range κ)ᶜ)) (ξ i)) → χ ≠ 0 → χ.natDegree ≤ D →
  Polynomial.aeval (∑ i, (t i : K) • ξ i) χ = 0 →
  (∀ (k : Type) [Field k] (φ : ResidueField O →+* k) (z : Fin N → k), (∀ f ∈ I, eval₂ (φ.comp (residue O)) z f = 0) →
    (∀ i ∉ Set.range κ, z i = φ (x i)) → ∑ i, φ (residue O (t i)) * (z i - φ (x i)) = 0 → z = φ ∘ x) →
    ∃ f ∈ I, ∃ m ≤ D, f.IsHomogeneous m ∧ ((∃ g ∈ I, eval₂ (residue O) x g ≠ 0) → eval₂ (residue O) x f ≠ 0) ∧
      ∀ G : Fin c → AddSubmonoidSubmoduleCarrier N O, (∀ j, G j ∈ I) → (∀ g ∈ I, eval₂ (residue O) x g = 0) →
        eval₂ (residue O) x (adjugateEqPerm G id κ) ≠ 0 →
          ∃ u ≠ 0, ∀ j, eval₂ (residue O) x (pderiv (κ j) f) = u * residue O (t (κ j))

def IsAlgClosedIdealCondition_2 : Prop := ∀ (N n : ℕ) (k : Type) [Field k] [IsAlgClosed k] (I : Ideal (AddSubmonoidSubmoduleCarrier N k))
  (w : Fin (n + 1) → Fin N → k), IsSmooth n I → (∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) → LinearIndependent k w →
  ∃ (g : GL (Fin N) k) (κ : Fin (N - (n + 1)) → Fin N), κ.Injective ∧
    (∀ (K : Type) [Field K] (φ : k →+* K) x, subringInProof_3 (move g I) φ x → ∃ i ∉ Set.range κ, x i ≠ 0) ∧
      ∀ v : Fin N → k, g.val.mulVec v ∈ Submodule.span k (Set.range w) → (∀ i ∉ Set.range κ, v i = 0) → v = 0

def IsLocalRingIdealCondition : Prop := ∀ (N : ℕ) (A B : Type) [CommRing A] [IsLocalRing A] [CommRing B] (ι : A →+* B) (I : Ideal (AddSubmonoidSubmoduleCarrier N A))
  (S : Set (Fin N)) (ξ : Fin N → B), (∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) → (∀ f ∈ I, eval₂ ι ξ f = 0) →
  (∀ (k : Type) [Field k] (φ : ResidueField A →+* k) x, subringInProof_3 I (φ.comp (residue A)) x → ∃ i ∈ S, x i ≠ 0) →
    ∀ i, IsIntegral (Subring.closure (Set.range ι ∪ ξ '' S)) (ξ i)

def CharZeroValuationSubringCondition_31 (Q : ∀ (dataInProof_11 N _n : ℕ) (K : Type) [Field K] (O : ValuationSubring K) (_ : Ideal (AddSubmonoidSubmoduleCarrier N O)), Prop) : Prop :=
  affineHeightIdeal fun σ D => σ ≤ D ∧ ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (I : Ideal (AddSubmonoidSubmoduleCarrier N K)),
    N + d ≤ σ → IdealMvPolynomialCutMoveData n d a b I → IsSmooth n (I.comap (map O.subtype)) → Q D N n K O (I.comap (map O.subtype))

def IsAlgClosedResidueFieldCondition : Prop := CharZeroValuationSubringCondition_31 fun D N n K _ O J => IsAlgClosed K → ∀ x : Fin N → ResidueField O, x ≠ 0 →
  (∀ f ∈ J, f.IsHomogeneous D → eval₂ (residue O) x f = 0) → subringInProof_3 J (residue O) x ∧ ∃ (G : Fin (N - (n + 1)) → AddSubmonoidSubmoduleCarrier N O)
    (κ : _), (∀ j, G j ∈ J ∧ (G j).IsHomogeneous D) ∧ eval₂ (residue O) x (adjugateEqPerm G id κ) ≠ 0

def IsDiscreteValuationRingSubmodule : Prop := CharZeroValuationSubringCondition_31 fun D N n _ _ O J => ∀ (q : ℕ) (G : Fin q → AddSubmonoidSubmoduleCarrier N O), IsDiscreteValuationRing O →
  (∀ f, f ∈ Submodule.span O (Set.range G) ↔ f ∈ J ∧ f.IsHomogeneous D) →
    ComplexCarrier (N - (n + 1)) G ∧ ∀ (k : Type) [Field k] (φ : O →+* k) x, subringInProof_3 (gen G) φ x → subringInProof_3 J φ x

def IsDomainIsDiscreteValuationRing_2 : Prop := ∀ (N c : ℕ) (A k : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field k]
  (φ : A →+* k) (G : Fin c → AddSubmonoidSubmoduleCarrier N A) (κ : Fin c → Fin N) (x : Fin N → k), (∀ j, eval₂ φ x (G j) = 0) →
  eval₂ φ x (adjugateEqPerm G id κ) ≠ 0 → ∃ P : Ideal (AddSubmonoidSubmoduleCarrier N A), P.IsPrime ∧ (∀ u, C u ∈ P → u = 0) ∧
    ∀ f, f ∈ P ↔ ∃ h, eval₂ φ x h ≠ 0 ∧ h * f ∈ gen G

def CharZeroValuationSubringCondition_35 (Q : ∀ (N _n _d _a _b : ℕ) (K : Type) [Field K] (O : ValuationSubring K) (_ : Ideal (AddSubmonoidSubmoduleCarrier N O)), Prop) :
    Prop := ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (I : Ideal (AddSubmonoidSubmoduleCarrier N K)),
  IsDiscreteValuationRing O → IdealMvPolynomialCutMoveData n d a b I → IsSmooth n (I.comap (map O.subtype)) →
    Q N n d a b K O (I.comap (map O.subtype))

def CutOutInWeightImpl : Prop := CharZeroValuationSubringCondition_35 fun N n _ _ _ _ _ O J => ∀ (q : ℕ) (G : Fin q → AddSubmonoidSubmoduleCarrier N O), (∀ j, G j ∈ J) →
  ComplexCarrier (N - (n + 1)) G → (∀ (k : Type) [Field k] (φ : O →+* k) x, subringInProof_3 (gen G) φ x → subringInProof_3 J φ x) →
    SubringGenCondition_2 (N - (n + 1)) G ∧ inrBound (gen G) = J

def Order : Prop := CharZeroValuationSubringCondition_35 fun N _ _ _ _ _ _ O J => ∀ π : O, Irreducible π → J.IsPrime ∧ Flat J ∧
  (inrBound (J ⊔ Ideal.span {C π})).IsPrime ∧ ∀ l, X l ∉ inrBound (J ⊔ Ideal.span {C π}) ∧ ∀ (f : AddSubmonoidSubmoduleCarrier N O) (m : ℕ), f ∉ J →
    f.IsHomogeneous m → ∃ (k e : ℕ) (f₀ : AddSubmonoidSubmoduleCarrier N O), f₀.IsHomogeneous (e + m) ∧ f₀ ∉ inrBound (J ⊔ Ideal.span {C π}) ∧
      X l ^ e * f - C π ^ k * f₀ ∈ J

def IsHomogeneousGenCondition_2 : Prop := CharZeroValuationSubringCondition_35 fun N n d a b _ _ O J => ∀ (q : ℕ) (G : Fin q → AddSubmonoidSubmoduleCarrier N O),
  (∀ j, (G j).IsHomogeneous d) → n + 1 ≤ N → SubringGenCondition_2 (N - (n + 1)) G → inrBound (gen G) = J → ∃ e γ, IsHomogeneousEvalCondition n a b e J γ

def CharZeroIdealCondition_4 : Prop := affineHeightIdeal fun σ D => ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (I : Ideal (AddSubmonoidSubmoduleCarrier N K)), N + d ≤ σ →
  IdealMvPolynomialCutMoveData n d a b I → IdealMvPolynomialCutMoveData n D a b I ∧ ∀ O : ValuationSubring K, IsDiscreteValuationRing O → IsSmoothMoveCondition n O I →
    GoodReductionImpl n D a b O I

def EffectiveCaseTorsionCondition : Prop := (EffectiveCaseImpl.TorsionImpl → SmoothCase.TorsionImpl) ∧ (EffectiveCaseImpl.ProjectiveVarietiesCondition_9 → SmoothCase.ProjectiveVarietiesCondition_9)

structure DegBoundPositionResidueData : Prop where
  bGt : CramerGeneratesSolutionsGlobalData → PrimrecFactorialCondition → ModelCondition
  degBound : CramerGeneratesSolutionsGlobalData → PrimrecFactorialCondition → CharZeroTotalDegreeCondition
  strictValuation : CramerGeneratesSolutionsGlobalData → PrimrecFactorialCondition → CharZeroValuationSubringCondition_2
  position : CramerGeneratesSolutionsGlobalData → PrimrecFactorialCondition → InfiniteIdealCondition → IsAlgClosedIdealCondition_2
  submoduleIdentity : CramerGeneratesSolutionsGlobalData → PrimrecFactorialCondition → IsLocalRingIdealCondition
  modelCondition_3 : CramerGeneratesSolutionsGlobalData → PrimrecFactorialCondition → ModelCondition → CharZeroTotalDegreeCondition → CharZeroValuationSubringCondition_2 → IsAlgClosedIdealCondition_2 → IsLocalRingIdealCondition → IsAlgClosedResidueFieldCondition
  modelCondition_2 : CramerGeneratesSolutionsGlobalData → PrimrecFactorialCondition → ModelCondition → IsAlgClosedResidueFieldCondition → IsDiscreteValuationRingSubmodule
  hMap_62 : CramerGeneratesSolutionsGlobalData → PrimrecFactorialCondition → IsDomainIsDiscreteValuationRing_2
  cut : CramerGeneratesSolutionsGlobalData → PrimrecFactorialCondition → ModelCondition → IsDomainIsDiscreteValuationRing_2 → CutOutInWeightImpl
  order : CramerGeneratesSolutionsGlobalData → PrimrecFactorialCondition → Order
  generator : CramerGeneratesSolutionsGlobalData → PrimrecFactorialCondition → IsLocalRingIsHomogeneousCondition → Order → IsHomogeneousGenCondition_2
  cutOutInWeight : CramerGeneratesSolutionsGlobalData → PrimrecFactorialCondition → ModelCondition → IsDiscreteValuationRingSubmodule → CutOutInWeightImpl → IsHomogeneousGenCondition_2 → CharZeroIdealCondition_4
  szpiroCount : CramerGeneratesSolutionsGlobalData → PrimrecFactorialCondition → ComputableMonotoneCondition_2 → CharZeroIdealCondition_4 → EffectiveCaseTorsionCondition

theorem hyperbolicGtAck (o : CramerGeneratesSolutionsGlobalData) (e : PrimrecFactorialCondition) (q : DegBoundPositionResidueData) (residueInProof : InfiniteIdealCondition) (residueInProof_2 : IsLocalRingIsHomogeneousCondition)
    (residueInProof_3 : ComputableMonotoneCondition_2) : EffectiveCaseTorsionCondition :=
  have logHeightInProof_12 := q.bGt o e
  have hDegBoundIdentity := q.degBound o e
  have hStrictValuationIdentity := q.strictValuation o e
  have hPositionIdentity := q.position o e residueInProof
  have hSubmoduleIdentityIdentity_2 := q.submoduleIdentity o e
  have hModelConditionIdentity_4 := q.modelCondition_3 o e logHeightInProof_12 hDegBoundIdentity hStrictValuationIdentity hPositionIdentity hSubmoduleIdentityIdentity_2
  have hModelConditionIdentity_2 := q.modelCondition_2 o e logHeightInProof_12 hModelConditionIdentity_4
  have hResidue_5 := q.hMap_62 o e
  have argumentInProof_3 := q.cut o e logHeightInProof_12 hResidue_5
  have argumentInProof_35 := q.order o e
  have hGeneratorIdentity := q.generator o e residueInProof_2 argumentInProof_35
  have hResidue_3 := q.cutOutInWeight o e logHeightInProof_12 hModelConditionIdentity_2 argumentInProof_3 hGeneratorIdentity
  have hCompInProof_14 := q.szpiroCount o e residueInProof_3 hResidue_3
  hCompInProof_14

end ProjectiveVarieties.W

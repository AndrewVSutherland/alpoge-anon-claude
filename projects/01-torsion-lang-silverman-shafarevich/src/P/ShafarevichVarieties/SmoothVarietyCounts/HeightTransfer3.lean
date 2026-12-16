import P.ShafarevichVarieties.GeneralTypeCase.Smooth
import P.ShafarevichVarieties.ReductionOfIdeals.ComponentsSummandData

noncomputable section

open MvPolynomial NumberField SmoothHypersurfaces ProjectiveVarieties.SmoothCase ProjectiveVarieties.FieldCase

namespace ProjectiveVarieties.F

def Hom {N : ℕ} {A : Type} [CommRing A] (I : Ideal (AddSubmonoidSubmoduleCarrier N A)) : Prop := ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I

def SubmonoidEtaleCoordinatesTargetData {N : ℕ} {A : Type} [CommRing A] (I P : Ideal (AddSubmonoidSubmoduleCarrier N A)) : Prop := P.IsPrime ∧ Hom P ∧ I ≤ P ∧ (∃ l, X l ∉ P) ∧
  ∃ (e : ℕ) (a : Fin N → AddSubmonoidSubmoduleCarrier N A), ∀ l, (a l).IsHomogeneous e ∧ X l ^ e - a l ∈ P ∧ ∀ f ∈ P, IsSaturated I (a l * f)

def CharZeroValuationSubringCondition_37 (Q : ∀ (N _n : ℕ) (K : Type) [Field K] (O : ValuationSubring K) (_ : O) (_ : Ideal (AddSubmonoidSubmoduleCarrier N K))
    (_ : Ideal (AddSubmonoidSubmoduleCarrier N O)), Prop) : Prop := ∀ (N n : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (π : O)
  (I : Ideal (AddSubmonoidSubmoduleCarrier N K)), IsDiscreteValuationRing O → Irreducible π → IsSmooth n I → inrBound I = I → Hom I →
    FieldCase.Smooth n (I.comap (map O.subtype)) → Q N n K O π I (I.comap (map O.subtype))

def IdealCondition_3 : Prop := ∀ (N : ℕ) (k : Type) [Field k] (I : Ideal (AddSubmonoidSubmoduleCarrier N k)), Hom I → ∃ e, IsHomogeneousIsSaturatedCondition e I

def GenCondition_2 : Prop := CharZeroValuationSubringCondition_37 fun N n _ _ O _ _ J => ∀ (q : ℕ) (G : Fin q → AddSubmonoidSubmoduleCarrier N O), gen G = J →
  SubringGenCondition_2 (N - (n + 1)) G

def ArithmeticCondition : Prop := ∀ (N c : ℕ) (k J : Type) [Field k] [IsAlgClosed k] [Fintype J] (G : J → AddSubmonoidSubmoduleCarrier N k) (x : Fin N → k),
  Hom (gen G) → SubringGenCondition_2 c G → subringInProof_3 (gen G) (RingHom.id k) x → ∃ P, SubmonoidEtaleCoordinatesTargetData (gen G) P

def IdealIsPrimeCondition_4 : Prop := ∀ (N c : ℕ) (k : Type) [Field k] (G : Fin c → AddSubmonoidSubmoduleCarrier N k) (κ : Fin c → Fin N) (P : Ideal (AddSubmonoidSubmoduleCarrier N k)),
  P.IsPrime → gen G ≤ P → adjugateEqPerm G id κ ∉ P → (∀ f ∈ P, ∃ h ∉ P, h * f ∈ gen G) →
    ∀ f : MvPolynomial {i // i ∉ Set.range κ} k, rename Subtype.val f ∈ P → f = 0

def IdealSpanCondition_9 : Prop := CharZeroValuationSubringCondition_37 fun N _ _ _ O π _ J => ∀ P, SubmonoidEtaleCoordinatesTargetData (J ⊔ Ideal.span {C π}) P → ∀ m, ∃ j₀, ∀ (f h : AddSubmonoidSubmoduleCarrier N O) (j : ℕ),
  f.IsHomogeneous m → f ∉ J ⊔ Ideal.span {C π} → h ∉ P → h * f ∈ J ⊔ Ideal.span {C π ^ j} → j ≤ j₀

def FixedDegreeImpl : Prop := CharZeroValuationSubringCondition_37 fun _ _ _ _ _ π _ J => ∀ P, SubmonoidEtaleCoordinatesTargetData (J ⊔ Ideal.span {C π}) P → P = inrBound (J ⊔ Ideal.span {C π})

def IsAlgClosedIdealCondition_3 : Prop := ∀ (N : ℕ) (k k₀ k₁ : Type) [Field k] [Field k₀] [IsAlgClosed k₀] [Field k₁] (φ₀ : k →+* k₀)
  (φ₁ : k →+* k₁) (I : Ideal (AddSubmonoidSubmoduleCarrier N k)), (I.map (map φ₀)).IsPrime → (I.map (map φ₁)).IsPrime

def MvPolynomialIsPreconnectedCondition : Prop := CharZeroValuationSubringCondition_37 fun _ _ K _ O _ _ J => ∀ [NumberField K] (k : Type) [Field k] (φ : O →+* k),
  (inrBound (J.map (map φ))).IsPrime

def IsHomogeneousSubtypeCondition {N : ℕ} {K : Type} [Field K] (O : ValuationSubring K) (I : Ideal (AddSubmonoidSubmoduleCarrier N K)) (g : GL (Fin N) K) : Prop :=
  (∀ i j, g.val i j ∈ O) ∧ ∀ i l, ∃ (e : ℕ) (f : AddSubmonoidSubmoduleCarrier N O), f.IsHomogeneous (e + 1) ∧
    X l ^ e * ∑ j, C ((g⁻¹).val i j) * X j - map O.subtype f ∈ I

def HeightTransferImpl : Prop := CharZeroValuationSubringCondition_37 fun _ n _ _ O _ I _ => ∀ g, IsHomogeneousSubtypeCondition O I g → FieldCase.Smooth n ((move g I).comap (map O.subtype))

def AlgHomFilterCondition : Prop := CharZeroValuationSubringCondition_37 fun N _ _ _ O π I J => (inrBound (J ⊔ Ideal.span {C π})).IsPrime → ∃ g, IsHomogeneousSubtypeCondition O I g ∧
  ∀ l : Fin N → O, IsSaturated ((move g I).comap (map O.subtype) ⊔ Ideal.span {C π}) (∑ i, C (l i) * X i) → ∀ i, π ∣ l i

def NumberFieldIdealCondition_2 : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K] (S) (I : Ideal (AddSubmonoidSubmoduleCarrier N K)), IsSmooth n I →
  (∀ f, f ∈ I ↔ IsSaturated (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) → GoodOutside n S I →
    ∀ v ∉ S, IsSmoothMoveCondition n (v.valuation K).valuationSubring I

structure BGtProperSummandNaturalData : Prop extends CramerGeneratesSolutionsGlobalData where
  bGt : W.ModelCondition
  hMap_62 : W.IsDomainIsDiscreteValuationRing_2
  proper : D.IsCompactDomainCondition
  summand : D.ValuationSubringIdealCondition_3

structure IdealConditionGenConditionFixedData : Prop where
  idealCondition_17 : BGtProperSummandNaturalData → IdealCondition_3
  genCondition_3 : BGtProperSummandNaturalData → GenCondition_2
  split : BGtProperSummandNaturalData → ArithmeticCondition
  hMap_232 : BGtProperSummandNaturalData → IdealIsPrimeCondition_4
  genCondition_4 : BGtProperSummandNaturalData → GenCondition_2 → IdealIsPrimeCondition_4 → IdealSpanCondition_9
  lLeSubring : BGtProperSummandNaturalData → IdealCondition_3 → IdealSpanCondition_9 → FixedDegreeImpl
  hMap_171 : BGtProperSummandNaturalData → IsAlgClosedIdealCondition_3
  connected : BGtProperSummandNaturalData → GenCondition_2 → ArithmeticCondition → FixedDegreeImpl → IsAlgClosedIdealCondition_3 → MvPolynomialIsPreconnectedCondition
  transfer : BGtProperSummandNaturalData → HeightTransferImpl
  maximal : BGtProperSummandNaturalData → IdealSpanCondition_9 → AlgHomFilterCondition
  natural : BGtProperSummandNaturalData → MvPolynomialIsPreconnectedCondition → HeightTransferImpl → AlgHomFilterCondition → NumberFieldIdealCondition_2

theorem connectedInProof (o : BGtProperSummandNaturalData) (q : IdealConditionGenConditionFixedData) : NumberFieldIdealCondition_2 :=
  have hIdealConditionIdentity := q.idealCondition_17 o
  have hGenConditionIdentity_3 := q.genCondition_3 o
  have hRootInProof_3 := q.split o
  have hNatural_2 := q.hMap_232 o
  have hGenConditionIdentity_2 := q.genCondition_4 o hGenConditionIdentity_3 hNatural_2
  have hNatural := q.lLeSubring o hIdealConditionIdentity hGenConditionIdentity_2
  have hNatural_3 := q.hMap_171 o
  have hConnectedIdentity := q.connected o hGenConditionIdentity_3 hRootInProof_3 hNatural hNatural_3
  have transferInProof_8 := q.transfer o
  have hMaximalIdentity := q.maximal o hGenConditionIdentity_2
  have hNaturalIdentity_6 := q.natural o hConnectedIdentity transferInProof_8 hMaximalIdentity
  hNaturalIdentity_6

theorem fieldCase (l : W.ModelCondition) (h : NumberFieldIdealCondition_2) {a b : ℕ} {c : ℕ → ℕ → ℕ → ℕ} (w : SmoothCase.LowStepFtopData a b c) :
    FieldCase.LowStepFtopData a b c := fun N n d K _ _ S =>
  (w N n d K S).imp fun _ t => ⟨t.1, t.2.1, fun I m ln g => t.2.2 I m ln (h N n d K S I ((l N n K I).1 d a b m).1 m.cut g)⟩

theorem hyperbolicGtAck (l : W.ModelCondition) (h : NumberFieldIdealCondition_2) : (SmoothCase.TorsionImpl → FieldCase.TorsionImpl) ∧ (SmoothCase.ProjectiveVarietiesCondition_9 → FieldCase.ProjectiveVarietiesCondition_9) ∧
    (ComputableSizedCondition_2.ComputableNumberFieldCondition → FieldCase.CharZeroIntermediateFieldCondition) :=
  ⟨Exists.imp fun _ t => ⟨t.1, fun a ha => fieldCase l h (t.2 a ha)⟩,
    Exists.imp fun _ t => ⟨t.1, fun a b ha hb => fieldCase l h (t.2 a b ha hb)⟩,
    Exists.imp fun _ t => ⟨t.1, fun N n d K _ _ S κ e =>
      ⟨fun I i g => (t.2 N n d K S κ e).1 I ⟨i.1, i.2.1, i.2.2, h N n d K S I i.1 i.2.1 g⟩, (t.2 N n d K S κ e).2.imp
        fun _ u => ⟨u.1, fun I i g => u.2 I ⟨i.1, i.2.1, i.2.2, h N n d K S I i.1 i.2.1 g⟩⟩⟩⟩⟩

end ProjectiveVarieties.F

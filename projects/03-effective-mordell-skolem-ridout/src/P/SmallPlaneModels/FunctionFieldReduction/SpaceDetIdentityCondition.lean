module
public import P.SmallPlaneModels.DifferentialsAndResidues.Submodule

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open AlgebraicFunctionFields.V FunctionFieldDifferentials IntermediateField Module

structure NumberFieldFinrankCondition (k L cardFactorial FrameCondition : Type) [Field k] [Field L] [Algebra k L] [Field cardFactorial] [Field FrameCondition]
    [Algebra cardFactorial FrameCondition] where
  W : ValuationSubring L
  zMod_39 : W →+* FrameCondition
  integerInProof_4 : W.comap (algebraMap k L) →+* cardFactorial
  surjectiveZMod : Function.Surjective zMod_39
  hZModIffValuation : ∀ f : W, zMod_39 f = 0 ↔ W.valuation (f : L) < 1
  surjectiveInteger : Function.Surjective integerInProof_4
  comapAlgebraMap_5 : ∀ a : W.comap (algebraMap k L),
    zMod_39 ⟨algebraMap k L a, a.2⟩ = algebraMap cardFactorial FrameCondition (integerInProof_4 a)

namespace NumberFieldFinrankCondition

variable {k L cardFactorial FrameCondition : Type} [Field k] [Field L] [Algebra k L] [Field cardFactorial] [Field FrameCondition] [Algebra cardFactorial FrameCondition]
  (R : NumberFieldFinrankCondition k L cardFactorial FrameCondition)

abbrev valuationSubringInProof_11 : ValuationSubring k := R.W.comap (algebraMap k L)

abbrev valuationValueGroup : Valuation L R.W.ValueGroup := R.W.valuation

open Classical in
def existsPresheafStalk (f : L) : FrameCondition := if h : f ∈ R.W then R.zMod_39 ⟨f, h⟩ else 0

open Classical in
def cardFactorial_5 (a : k) : cardFactorial := if h : a ∈ R.valuationSubringInProof_11 then R.integerInProof_4 ⟨a, h⟩ else 0

def submoduleCardFactorial (E : Submodule k L) : Submodule cardFactorial FrameCondition := Submodule.span cardFactorial (R.existsPresheafStalk '' (E : Set L))

structure MemTranscendentalTranscendentalData (x : L) : Prop where
  mem : x ∈ R.W
  transcendental : Transcendental cardFactorial (R.existsPresheafStalk x)
  finrank_eq : finrank cardFactorial⟮R.existsPresheafStalk x⟯ FrameCondition = finrank k⟮x⟯ L

structure IsSmoothIsSaturatedCondition : Prop where
  algebraMapInProof_15 : ∃ x, R.MemTranscendentalTranscendentalData x
  genusIdentity : genusImpl k L = genusImpl cardFactorial FrameCondition

structure AlgebraMapGenusIdentityGenusSpanEq (K : Type) [Field K] [Algebra K L] : Prop where
  algebraMapInProof_15 : ∃ x : K, R.MemTranscendentalTranscendentalData (algebraMap K L x)
  genusIdentity : genusImpl k L = genusImpl cardFactorial FrameCondition
  intermediateFieldEqTop : adjoin cardFactorial (Set.range fun f : K => R.existsPresheafStalk (algebraMap K L f)) = ⊤

def AlgebraMapDefsCondition {F : Type} [Field F] [NumberField F] [Algebra F L]
    (l : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) : Prop :=
  ∀ a : F, algebraMap F L a ∈ R.W ↔ l.valuation F a ≤ 1

structure UnivSupCondition_3 {ι : Type} (u : ι → L) : Prop where
  mem : ∀ i, u i ∈ R.W
  linearIndependent : LinearIndependent cardFactorial fun i => R.existsPresheafStalk (u i)

structure OrthonormalCondition {ι : Type} (x : L) (y : ι → L) : Prop where
  spanEqTop_2 : R.MemTranscendentalTranscendentalData x
  mem : ∀ j, y j ∈ R.W
  linearIndependent : LinearIndependent cardFactorial⟮R.existsPresheafStalk x⟯ fun j => R.existsPresheafStalk (y j)
  span_eq_top : Submodule.span cardFactorial⟮R.existsPresheafStalk x⟯ (Set.range fun j => R.existsPresheafStalk (y j)) = ⊤

structure DependentCondition (z : L) : Prop where
  mem : z ∈ R.W
  isSeparating : CoeffSubfieldCondition k z
  cardFactorial_10 : CoeffSubfieldCondition cardFactorial (R.existsPresheafStalk z)
  hMem_11 : ∀ f ∈ R.W, derivationRatFunc k z f ∈ R.W
  hCardFactorialIdentity : ∀ f ∈ R.W, R.existsPresheafStalk (derivationRatFunc k z f) = derivationRatFunc cardFactorial (R.existsPresheafStalk z) (R.existsPresheafStalk f)

def MapDomainCondition (sp : valuationSubringInProof k L → valuationSubringInProof cardFactorial FrameCondition) : Prop :=
  ∀ D : Dv k L, ∀ f ∈ pImpl D, R.existsPresheafStalk f ∈ pImpl (D.mapDomain sp)

end NumberFieldFinrankCondition

def SpaceDetIdentityCondition {F : Type} [Field F] [NumberField F] (K k L : Type) [Field K] [Field k] [Field L] [Algebra F L]
    [Algebra K L] [Algebra k L] (l : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) : Prop :=
  ∃ (cardFactorial FrameCondition : Type) (_ : Field cardFactorial) (_ : Field FrameCondition) (_ : Algebra cardFactorial FrameCondition) (_ : IsAlgClosed cardFactorial) (_ : submoduleInProof_4 cardFactorial FrameCondition)
    (R : NumberFieldFinrankCondition k L cardFactorial FrameCondition), R.AlgebraMapDefsCondition l ∧ R.AlgebraMapGenusIdentityGenusSpanEq K

end Arithmetic.CurveReduction

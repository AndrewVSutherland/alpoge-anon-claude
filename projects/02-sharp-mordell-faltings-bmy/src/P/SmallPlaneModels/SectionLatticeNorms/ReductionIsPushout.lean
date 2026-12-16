module
public import P.SmallPlaneModels.SectionLatticeNorms.ConductorSize
public import P.SmallPlaneModels.SectionLatticeNorms.SubmoduleInfinitePlaceLamNormLeData
public import P.SmallPlaneModels.FunctionFieldReduction.MemSectionsIsSeparating

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open NumberField IsDedekindDomain Module AlgebraicFunctionFields.V FunctionFieldDifferentials

structure SubmoduleNumberFieldCondition {F : Type} [Field F] [NumberField F] (K k L : Type) [Field K] [Field k] [Field L] [Algebra F L]
    [Algebra K L] [Algebra k L] (l : HeightOneSpectrum (𝓞 F)) : Type 1 where
  intermediateFieldInProof_24 : Type
  carrierInProof_9 : Type
  [arithmeticInProof_8 : Field intermediateFieldInProof_24]
  [carrierInProof_39 : Field carrierInProof_9]
  [algebra : Algebra intermediateFieldInProof_24 carrierInProof_9]
  [isAlgClosed : IsAlgClosed intermediateFieldInProof_24]
  [fn : submoduleInProof_4 intermediateFieldInProof_24 carrierInProof_9]
  reduction : NumberFieldFinrankCondition k L intermediateFieldInProof_24 carrierInProof_9
  liesOver : reduction.AlgebraMapDefsCondition l
  good : reduction.AlgebraMapGenusIdentityGenusSpanEq K
  coord : K
  isPrimitive : reduction.DependentCondition (algebraMap K L coord)

attribute [instance] SubmoduleNumberFieldCondition.arithmeticInProof_8 SubmoduleNumberFieldCondition.carrierInProof_39 SubmoduleNumberFieldCondition.algebra SubmoduleNumberFieldCondition.isAlgClosed SubmoduleNumberFieldCondition.fn

def SubmoduleNumberFieldCondition.iffLinearIndependentSubmodule {F K k L : Type} [Field F] [NumberField F] [Field K] [Field k] [Field L] [Algebra F K]
    [Algebra F k] [Algebra F L] [Algebra K L] [Algebra k L] [IsScalarTower F K L] [IsScalarTower F k L]
    {l : HeightOneSpectrum (𝓞 F)} (r : SubmoduleNumberFieldCondition K k L l) (x : K) (n : ℕ) : Submodule (𝓞 F) K where
  carrier := {h | r.reduction.MemSectionsMemAlgebraMapMemData F x r.coord n h}
  zero_mem' := ⟨zero_mem _, by simp⟩
  add_mem' := fun h h' => ⟨add_mem h.1 h'.1, by rw [add_div, map_add]; exact add_mem h.2 h'.2⟩
  smul_mem' := fun a h hh => by
    rw [← algebraMap_smul F a]
    refine ⟨Submodule.smul_mem _ _ hh.1, ?_⟩
    rw [smul_div_assoc, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
    exact mul_mem ((r.liesOver _).2 (l.valuation_le_one a)) hh.2

structure BaseRedAlgebraMapOnFunData (g d : ℕ) : Type 1 where
  F : Type
  K : Type
  L : Type
  [reductionInProof_5 : Field F]
  [numberField : NumberField F]
  [kappa3Impl : Field K]
  [reductionInProof_8 : Field L]
  [reductionInProof_3 : Algebra F K]
  [reductionInProof_6 : Algebra F L]
  [reductionInProof_4 : Algebra K L]
  [algebraicClosureInProof_28 : Algebra (AlgebraicClosure F) L]
  [reductionInProof_9 : IsScalarTower F K L]
  [algebraicClosureInProof_27 : IsScalarTower F (AlgebraicClosure F) L]
  [isPushout : Algebra.IsPushout F K (AlgebraicClosure F) L]
  [fn : submoduleInProof_4 (AlgebraicClosure F) L]
  finrank_eq : finrank ℚ F = d
  genusIdentity : genusImpl (AlgebraicClosure F) L = g
  x : K
  transcendental : Transcendental F x
  S : Finset (HeightOneSpectrum (𝓞 F))
  place : ∀ l ∉ S, SubmoduleNumberFieldCondition K (AlgebraicClosure F) L l

attribute [instance] BaseRedAlgebraMapOnFunData.reductionInProof_5 BaseRedAlgebraMapOnFunData.numberField BaseRedAlgebraMapOnFunData.kappa3Impl BaseRedAlgebraMapOnFunData.reductionInProof_8 BaseRedAlgebraMapOnFunData.reductionInProof_3 BaseRedAlgebraMapOnFunData.reductionInProof_6
  BaseRedAlgebraMapOnFunData.reductionInProof_4 BaseRedAlgebraMapOnFunData.algebraicClosureInProof_28 BaseRedAlgebraMapOnFunData.reductionInProof_9 BaseRedAlgebraMapOnFunData.algebraicClosureInProof_27 BaseRedAlgebraMapOnFunData.isPushout BaseRedAlgebraMapOnFunData.fn

abbrev corollariesLogCotangent (g d : ℕ) : ℕ := (d + 1) * (7 * (g - 1))

namespace BaseRedAlgebraMapOnFunData

variable {g d : ℕ} (X : BaseRedAlgebraMapOnFunData g d)

abbrev existsCharZeroIsAlgClosed_2 : Type := AlgebraicClosure X.F

abbrev bijectiveKer (n : ℕ) : Submodule X.F X.K := specialisesLeLogHeight X.F X.existsCharZeroIsAlgClosed_2 X.L X.x n

abbrev iffLinearIndependentSubmodule (l : HeightOneSpectrum (𝓞 X.F)) (hl : l ∉ X.S) (n : ℕ) : Submodule (𝓞 X.F) X.K :=
  (X.place l hl).iffLinearIndependentSubmodule X.x n

abbrev size : ℝ := conductorSize X.F X.S

def AsIdealCondition_2 (c : ℕ) : Prop := ∀ l ∉ X.S, ∀ i : ℕ, 0 < i → i ≤ c → (i : 𝓞 X.F) ∉ l.asIdeal

structure SpanEqSubmoduleSpanReductionData (J : ℝ) (e : Fin (corollariesLogCotangent g d) → X.K) : Prop where
  span_eq : Submodule.span X.F (Set.range e) = X.bijectiveKer 4
  reductionInProof_2 : AbelianVarietyCondition X.F (8 * g - 8) e J

structure SubmoduleReductionData (J : ℝ) (e : Fin (corollariesLogCotangent g d) → X.K) : Prop extends X.SpanEqSubmoduleSpanReductionData J e where
  hSubmoduleIdentity_2 : ∀ l (hl : l ∉ X.S), submoduleInProof_214 l e = X.iffLinearIndependentSubmodule l hl 4

def GeneratesIntermediateFieldCondition (B : ℝ) : Prop :=
  ∃ (Λ Λ' : Submodule (𝓞 X.F) X.K) (N N' : InfinitePlace X.F → X.K → ℝ) (n' : ℕ)
    (f : Fin (7 * (g - 1)) → X.K) (lam : Fin (7 * (g - 1)) → ℝ) (f' : Fin n' → X.K) (mvPolynomialInProof_1020 : Fin n' → ℝ),
    SubmoduleInfinitePlaceLamNormLeData (X.bijectiveKer 4) Λ N (Real.exp B) f lam ∧
    SubmoduleInfinitePlaceLamNormLeData (X.bijectiveKer (4 * (8 * g - 8))) Λ' N' (Real.exp B) f' mvPolynomialInProof_1020 ∧
    (∀ l (hl : l ∉ X.S), Λ ≤ X.iffLinearIndependentSubmodule l hl 4 ∧
      ∀ s ∈ X.iffLinearIndependentSubmodule l hl 4, ∃ a : 𝓞 X.F, a ∉ l.asIdeal ∧ a • s ∈ Λ) ∧
    (∀ s : Fin (8 * g - 8) → X.K, (∀ i, s i ∈ Λ) → ∏ i, s i ∈ Λ') ∧
    (∀ v, ∀ s ∈ X.bijectiveKer 4, 0 ≤ N v s) ∧
    (∀ v (s : Fin (8 * g - 8) → X.K), (∀ i, s i ∈ X.bijectiveKer 4) → N' v (∏ i, s i) ≤ Real.exp B * ∏ i, N v (s i)) ∧
    (∀ a, lam a ≤ Real.exp B) ∧ ∀ a, Real.exp (-B) ≤ mvPolynomialInProof_1020 a

end BaseRedAlgebraMapOnFunData

def SizeCondition : Prop :=
  ∀ g d : ℕ, 2 ≤ g → ∀ δ > (0 : ℝ), ∃ c : ℕ, ∃ ρ > (0 : ℝ), ∀ X : BaseRedAlgebraMapOnFunData g d, X.AsIdealCondition_2 c →
    ∀ (J : ℝ) (e : Fin (corollariesLogCotangent g d) → X.K), X.SubmoduleReductionData J e → X.size ≤ ρ * J → X.GeneratesIntermediateFieldCondition (δ * J)

end Arithmetic.CurveReduction

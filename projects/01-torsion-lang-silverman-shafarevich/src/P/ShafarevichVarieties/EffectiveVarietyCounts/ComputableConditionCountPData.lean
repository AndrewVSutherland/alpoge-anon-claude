import P.ShafarevichVarieties.GeneralTypeCase.General
import P.ShafarevichVarieties.EffectiveVarietyCounts.ComputableExistsEqLeft
import P.ShafarevichVarieties.SmoothVarietyCounts.HeightTransfer3
import P.ShafarevichVarieties.GeneralTypeCase.ArithmeticPointsLogHeightData

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces SmoothHypersurfaces.EffectiveFormImpl ProjectiveVarieties.E ProjectiveVarieties.B ProjectiveVarieties.C ProjectiveVarieties.K.GeneralPositionImpl

namespace ProjectiveVarieties.L

def NumberFieldHeightCondition_8 : Prop := affineHeightIdeal fun σ c => ∀ (N n d k T p : ℕ) (K J : Type) [Field K] [NumberField K] [Fintype J] (φ : K →+* ℂ)
  (G : J → AddSubmonoidSubmoduleCarrier N K) (y : Fin T → K) (τ : Fin p → K) (B : ℝ), N + n + k + p ≤ σ → 1 ≤ B → BaseConditionTrdegCondition n d G →
  SubalgebraEffectiveFormCondition n k (toAffinePoint φ G) (φ ∘ y) (φ ∘ τ) → (∀ a, Height.logHeight₁ (τ a) ≤ B) →
    NumberFieldFinrankCondition_147 n ((2 * finrank ℚ K) ^ c) ((2 * finrank ℚ K) ^ c * B) (inrBound (gen G))

def NumberFieldInrBoundCondition : Prop := affineHeightIdeal fun σ c => ∀ (N n d s M : ℕ) (K : Type) [Field K] [NumberField K] (G : Fin (s + 1) → AddSubmonoidSubmoduleCarrier N K),
  N + d + s ≤ σ → 0 < M → IdealMvPolynomialCutMoveData n d 0 0 (inrBound (gen G)) → BaseConditionTrdegCondition n d G → (subalgebraMvPolynomial M fun O => SubtypeCondition (N - (n + 1)) O G) →
    NumberFieldFinrankCondition_147 n ((2 * finrank ℚ K) ^ c) ((2 * finrank ℚ K) ^ c * (1 + Real.log M + Real.log |(discr K : ℝ)|)) (inrBound (gen G))

def NumberFieldCondition_52 (Q : ∀ (_c _N _n _d : ℕ) (K : Type) [Field K] [NumberField K] (_ : Finset (HeightOneSpectrum (𝓞 K))), Prop) :
    Prop := affineHeightIdeal fun σ c => ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K] S, N + d ≤ σ → Q c N n d K S

def IdealBirationalCaseCondition_2 : Prop := NumberFieldCondition_52 fun c N n d K _ _ S => ∀ I : Ideal (AddSubmonoidSubmoduleCarrier N K), BirationalCase.IsSmoothIsSaturatedCondition n d S I →
  NumberFieldFinrankCondition_147 n ((2 * finrank ℚ K) ^ c) ((2 * finrank ℚ K) ^ c * SmoothHypersurfaces.EffectiveCase.cond S) I

def IdealCardCondition_3 : Prop := NumberFieldCondition_52 fun c N n d K _ _ S => ∃ T : Finset (Ideal (AddSubmonoidSubmoduleCarrier N K)),
  (T.card : ℝ) ≤ Real.exp ((2 * finrank ℚ K) ^ c * SmoothHypersurfaces.EffectiveCase.cond S) ∧ ∀ I, BirationalCase.IsSmoothIsSaturatedCondition n d S I →
    ∃ J ∈ T, BirationalCase.IsSmoothIsSaturatedCondition n d S J ∧ BirationalCase.Birational (AlgebraicClosure K) I J

def IdealAlgebraicClosureCondition_2 : Prop := NumberFieldCondition_52 fun c N n d K _ _ S => ∀ (I : Ideal (AddSubmonoidSubmoduleCarrier N K)) (R : Type) [Field R]
  [Algebra (AlgebraicClosure K) R] (x : Fin N → R), BirationalCase.IsSmoothIsSaturatedCondition n d S I →
  BirationalCase.IsFunctionField (I.map (map (algebraMap K (AlgebraicClosure K)))) x → ENat.card (R ≃ₐ[AlgebraicClosure K] R) ≤ c

def NumberFieldIsGaloisCondition_38 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (M : ℕ),
  0 < M → (∀ O : ValuationSubring L, (M : L)⁻¹ ∈ O → ∀ σ : L ≃ₐ[K] L, ValuationCondition_2 O σ → σ = 1) →
    (discr L).natAbs ≤ (discr K).natAbs ^ finrank K L * (finrank K L * M) ^ finrank ℚ L

def NumberFieldIsAlgClosureCondition_5 : Prop := affineHeightIdeal fun σ c => ∀ (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  (M : ℕ), 0 < M → ∃ T : Finset (IntermediateField K Ω),
    (T.card : ℝ) ≤ (2 * M * |(discr K : ℝ)|) ^ (2 * finrank ℚ K) ^ c ∧
      ∀ L : IntermediateField K Ω, Module.rank K L ≤ σ → (∀ y ∈ L, ValuationSubringIdealCondition {(M : K)⁻¹} y) → L ∈ T

def IdealCardCondition : Prop := NumberFieldCondition_52 fun c N n d K _ _ S => ∃ T : Finset (Ideal (AddSubmonoidSubmoduleCarrier N K)),
  (T.card : ℝ) ≤ Real.exp ((2 * finrank ℚ K) ^ c * SmoothHypersurfaces.EffectiveCase.cond S) ∧ ∀ I, BirationalCase.IsSmoothIsSaturatedCondition n d S I →
    ∃ J ∈ T, BirationalCase.Birational K I J

structure ComputableConditionCountPData : Prop where
  hMap_231 : ConductorGenConditionEffectiveData → NumberFieldHeightCondition_8
  computableCondition_28 : ConductorGenConditionEffectiveData → GenGeneralTypeCondition → GenIsPrimeCondition → PrimrecNumberFieldCondition → NumberFieldHeightCondition_8 → ValuationSubringCondition_6 → ComputableCondition_4 HFCondition → NumberFieldInrBoundCondition
  hMap_224 : ConductorGenConditionEffectiveData → NumberFieldInrBoundCondition → NumberFieldHeightOneSpectrum_13 → IdealBirationalCaseCondition_2
  hMap_229 : ConductorGenConditionEffectiveData → IdealBirationalCaseCondition_2 → IdealCardCondition_3
  hMap_175 : ConductorGenConditionEffectiveData → IdealAlgebraicClosureCondition_2
  hMap_194 : ConductorGenConditionEffectiveData → NumberFieldIsGaloisCondition_38
  hMap_228 : ConductorGenConditionEffectiveData → NumberFieldIsGaloisCondition_38 → NumberFieldIsAlgClosureCondition_5
  countP : ConductorGenConditionEffectiveData → IdealCardCondition_3 → IdealAlgebraicClosureCondition_2 → NumberFieldIsAlgClosureCondition_5 → CharZeroIsAlgClosureCondition → IdealCardCondition
  projectiveVarieties_2 : ConductorGenConditionEffectiveData → IdealBirationalCaseCondition_2 → IdealCardCondition → F.NumberFieldIdealCondition_2 → G.CharZeroGenerateCondition → G.CharZeroGenerateCondition_2 → G.CharZeroIdealCondition → G.IdealBirationalCondition → GeneralCase.General

theorem summandContent (o : ConductorGenConditionEffectiveData) (f : EffectiveData) (c : GaugeEffectiveData) (q : ComputableConditionCountPData) (starIdentity_2 : E.ComputableConditionCondition) (fb : CharZeroAlgebraicClosureCondition_2) (aevalMemSubmodule_2 : K.CharZeroAdjoinCondition_2)
    (traceEqZero : CharZeroIntermediateFieldCondition_17) (ch : PrimrecNumberFieldCondition) : F.NumberFieldIdealCondition_2 → G.CharZeroGenerateCondition → G.CharZeroGenerateCondition_2 → G.CharZeroIdealCondition → G.IdealBirationalCondition → GeneralCase.General :=
  have ga := c.gauge o
  have sz := q.hMap_224 o (q.computableCondition_28 o (c.hMap_80 o ga (c.dualInProof_17 o)) (c.hMap_99 o) ch (q.hMap_231 o) (c.hMap_85 o)
    (starIdentity_2 _ (arrGt f (c.effectiveData_2 f) (c.effectiveData f)) (all o fb (c.hMap_87 o ga) (c.hMap_99 o) aevalMemSubmodule_2 traceEqZero (c.hMap_101 o) (c.hMap_85 o))))
    (c.hMap_100 o)
  q.projectiveVarieties_2 o sz (q.countP o (q.hMap_229 o sz) (q.hMap_175 o) (q.hMap_228 o (q.hMap_194 o)) (c.hMap_91 o))

end ProjectiveVarieties.L

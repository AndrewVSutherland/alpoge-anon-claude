import Statements.EffectiveFaltingsCosets
import P.EffectiveFaltingsCosets.ExplicitCosetBounds.EffectiveFaltingsCosets

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000

noncomputable section

namespace EffectiveFaltingsCosetsProof

theorem definitions_agree :
    @EffectiveFaltingsCosets.AbelianSetting.Algebraic = @_root_.AbelianSetting.Algebraic ∧
    @EffectiveFaltingsCosets.AbelianSetting.Ground = @_root_.AbelianSetting.Ground ∧
    @EffectiveFaltingsCosets.AbelianSetting.specMap = @_root_.AbelianSetting.specMap ∧
    @EffectiveFaltingsCosets.AbelianSetting.value = @_root_.AbelianSetting.value ∧
    @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.jump = @_root_.Arithmetic.V.EffectiveForm.jump ∧
    @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @_root_.Arithmetic.V.EffectiveForm.Bounded ∧
    @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @_root_.Arithmetic.V.EffectiveForm.Exceptional ∧
    @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @_root_.Arithmetic.V.EffectiveForm.AlgOfSize ∧
    @EffectiveFaltingsCosets.Arithmetic.AmpleCotangent.Tangent = @_root_.Arithmetic.AmpleCotangent.Tangent ∧
    @EffectiveFaltingsCosets.Corollaries.GeneratedCotangent.specialise = @_root_.Corollaries.GeneratedCotangent.specialise ∧
    @EffectiveFaltingsCosets.Corollaries.LogCotangent.Homogeneous = @_root_.Corollaries.LogCotangent.Homogeneous ∧
    @EffectiveFaltingsCosets.Corollaries.LogCotangent.Interior = @_root_.Corollaries.LogCotangent.Interior ∧
    @EffectiveFaltingsCosets.Corollaries.LogCotangent.logValue = @_root_.Corollaries.LogCotangent.logValue ∧
    @EffectiveFaltingsCosets.Corollaries.LogCotangent.Sized = @_root_.Corollaries.LogCotangent.Sized ∧
    @EffectiveFaltingsCosets.Corollaries.LogCotangent.coeffHeight = @_root_.Corollaries.LogCotangent.coeffHeight :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

abbrev rootAbelianSetting_2 {K : Type} [Field K] (A : EffectiveFaltingsCosets.AbelianSetting.AbelianVariety K) :
    _root_.AbelianSetting.AbelianVariety K :=
  { toGrp := A.toGrp, proper := A.proper, integral := A.integral }

abbrev effectiveFaltingsAbelianSetting {K : Type} [Field K] (A : _root_.AbelianSetting.AbelianVariety K) :
    EffectiveFaltingsCosets.AbelianSetting.AbelianVariety K :=
  { toGrp := A.toGrp, proper := A.proper, integral := A.integral }

abbrev rootAbelianSetting {K : EffectiveFaltingsCosets.AbelianSetting.Ground} {A : EffectiveFaltingsCosets.AbelianSetting.AbelianVariety K} {m : ℕ}
    (c : A.Charts m) : _root_.AbelianSetting.AbelianVariety.Charts (K := K) (rootAbelianSetting_2 A) m :=
  ⟨c.domain, c.ratio, c.affine, c.cover, c.ratio_self, c.inf_eq, c.ratio_mul, c.generate⟩

abbrev effectiveFaltingsAbelianSetting_2 {K : _root_.AbelianSetting.Ground} {A : _root_.AbelianSetting.AbelianVariety K} {m : ℕ}
    (c : A.Charts m) : EffectiveFaltingsCosets.AbelianSetting.AbelianVariety.Charts (K := K) (effectiveFaltingsAbelianSetting A) m :=
  ⟨c.domain, c.ratio, c.affine, c.cover, c.ratio_self, c.inf_eq, c.ratio_mul, c.generate⟩

abbrev rootCorollaries_2 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : EffectiveFaltingsCosets.Corollaries.LogCotangent.LogForms ρ) : _root_.Corollaries.LogCotangent.LogForms ρ :=
  ⟨ω.M, ω.g, ω.c, ω.Λ, ω.homogeneous, ω.unit, ω.radial, ω.glue⟩

abbrev rootCorollaries {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : EffectiveFaltingsCosets.Corollaries.LogCotangent.LogForms ρ} (G : ω.GroupLaw) : _root_.Corollaries.LogCotangent.LogForms.GroupLaw (rootCorollaries_2 ω) :=
  ⟨G.group, G.n, G.law, G.complete, G.sound, G.invariant⟩

abbrev effectiveFaltingsCosetsCorollaries {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : _root_.Corollaries.LogCotangent.LogForms ρ) : EffectiveFaltingsCosets.Corollaries.LogCotangent.LogForms ρ :=
  ⟨ω.M, ω.g, ω.c, ω.Λ, ω.homogeneous, ω.unit, ω.radial, ω.glue⟩

abbrev effectiveFaltingsCosetsCorollaries_2 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : _root_.Corollaries.LogCotangent.LogForms ρ} (G : ω.GroupLaw) : EffectiveFaltingsCosets.Corollaries.LogCotangent.LogForms.GroupLaw (effectiveFaltingsCosetsCorollaries ω) :=
  ⟨G.group, G.n, G.law, G.complete, G.sound, G.invariant⟩

theorem bGt :
    EffectiveFaltingsCosets.AbelianSetting.AdditionLawsExist ↔ _root_.AbelianSetting.AdditionLawsExist := by
  constructor
  · intro h K i1Impl A r c
    exact @h K i1Impl (effectiveFaltingsAbelianSetting A) r (effectiveFaltingsAbelianSetting_2 c)
  · intro h K i1Impl A r c
    exact @h K i1Impl (rootAbelianSetting_2 A) r (rootAbelianSetting c)

theorem effectiveFaltingsIffRoot (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) :
    EffectiveFaltingsCosets.AbelianSetting.OffCosetsWith a B ↔ _root_.AbelianSetting.OffCosetsWith a B := by
  constructor
  · intro h g K i1Impl A r c
    exact @h g K i1Impl (effectiveFaltingsAbelianSetting A) r (effectiveFaltingsAbelianSetting_2 c)
  · intro h g K i1Impl A r c
    exact @h g K i1Impl (rootAbelianSetting_2 A) r (rootAbelianSetting c)

open Arithmetic.V.EffectiveForm Arithmetic.VojtaEffective Corollaries.LogCotangent Arithmetic.AckermannBounds.LogCotangentImpl in
theorem effectiveFaltingsCosetsIffRoot (a : ℕ → ℕ) :
    (EffectiveFaltingsCosets.AbelianSetting.OffCosetsWith a fun g d => a (g + d)) ↔ _root_.AbelianSetting.OffCosetsWith a (atSum a) :=
  EffectiveFaltingsCosetsProof.effectiveFaltingsIffRoot a _

theorem uniform (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) :
    EffectiveFaltingsCosets.Corollaries.LogCotangent.CosetsUniform a B ↔ _root_.Corollaries.LogCotangent.CosetsUniform a B := by
  constructor
  · intro h g k i1Impl i2Impl r ι ι' i3Impl i4Impl ρ hρ ω G
    exact @h g k i1Impl i2Impl r ι ι' i3Impl i4Impl ρ hρ (effectiveFaltingsCosetsCorollaries ω) (effectiveFaltingsCosetsCorollaries_2 G)
  · intro h g k i1Impl i2Impl r ι ι' i3Impl i4Impl ρ hρ ω G
    exact @h g k i1Impl i2Impl r ι ι' i3Impl i4Impl ρ hρ (rootCorollaries_2 ω) (rootCorollaries G)

open Arithmetic.V.EffectiveForm Arithmetic.VojtaEffective Corollaries.LogCotangent Arithmetic.AckermannBounds.LogCotangentImpl in
theorem effectiveFaltingsCosetsIffRoot_3 (a : ℕ → ℕ) :
    (EffectiveFaltingsCosets.Corollaries.LogCotangent.CosetsUniform a fun g d => a (g + d)) ↔ _root_.Corollaries.LogCotangent.CosetsUniform a (atSum a) :=
  EffectiveFaltingsCosetsProof.uniform a _

theorem list (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) :
    EffectiveFaltingsCosets.Corollaries.LogCotangent.CosetListWith a B ↔ _root_.Corollaries.LogCotangent.CosetListWith a B := by
  constructor
  · intro h g k i1Impl i2Impl θ r ι ι' i3Impl ρ hρ ω G
    exact @h g k i1Impl i2Impl θ r ι ι' i3Impl ρ hρ (effectiveFaltingsCosetsCorollaries ω) (effectiveFaltingsCosetsCorollaries_2 G)
  · intro h g k i1Impl i2Impl θ r ι ι' i3Impl ρ hρ ω G
    exact @h g k i1Impl i2Impl θ r ι ι' i3Impl ρ hρ (rootCorollaries_2 ω) (rootCorollaries G)

open Arithmetic.V.EffectiveForm Arithmetic.VojtaEffective Corollaries.LogCotangent Arithmetic.AckermannBounds.LogCotangentImpl in
theorem listSum (a : ℕ → ℕ) :
    (EffectiveFaltingsCosets.Corollaries.LogCotangent.CosetListWith a fun g d => a (g + d)) ↔ _root_.Corollaries.LogCotangent.CosetListWith a (atSum a) :=
  EffectiveFaltingsCosetsProof.list a _

theorem effectiveFaltingsCosetsEqRoot_5 : @EffectiveFaltingsCosets.Arithmetic.ConstantTuple.constantSizeC = @_root_.Arithmetic.ConstantTuple.constantSizeC := rfl

theorem effectiveFaltingsCosetsEqRoot_2 : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.ConstantFamily.comparisonConstant = @_root_.Arithmetic.E.ConstantFamily.comparisonConstant := rfl

theorem effectiveFaltingsCosetsEqRoot_16 : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal = @_root_.Arithmetic.E.ConstantFamily.comparisonConstantDiagonal := by
  delta EffectiveFaltingsCosets.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal _root_.Arithmetic.E.ConstantFamily.comparisonConstantDiagonal
  rw [effectiveFaltingsCosetsEqRoot_2]

theorem effectiveFaltingsCosetsEqRoot_10 : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.auxiliaryConstant = @_root_.Arithmetic.E.auxiliaryConstant := rfl

theorem effectiveFaltingsCosetsEqRoot_13 : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantM = @_root_.Arithmetic.E.constantM := rfl

theorem effectiveFaltingsCosetsEqRoot_8 : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantC = @_root_.Arithmetic.E.constantC := by
  delta EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantC _root_.Arithmetic.E.constantC
  rw [effectiveFaltingsCosetsEqRoot_5]

theorem effectiveFaltingsCosetsEqRoot_11 : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantH = @_root_.Arithmetic.E.constantH := rfl

theorem effectiveFaltingsCosetsEqRoot_3 : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.derivativeConstant = @_root_.Arithmetic.E.derivativeConstant := by
  delta EffectiveFaltingsCosets.Arithmetic.BoundConstants.derivativeConstant _root_.Arithmetic.E.derivativeConstant
  rw [effectiveFaltingsCosetsEqRoot_11, effectiveFaltingsCosetsEqRoot_8, effectiveFaltingsCosetsEqRoot_13]

theorem effectiveFaltingsCosetsEqRoot : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantZero = @_root_.Arithmetic.E.constantZero := by
  delta EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantZero _root_.Arithmetic.E.constantZero
  rw [effectiveFaltingsCosetsEqRoot_3, effectiveFaltingsCosetsEqRoot_16, effectiveFaltingsCosetsEqRoot_10]

theorem effectiveFaltingsCosetsEqRoot_14 : @EffectiveFaltingsCosets.Arithmetic.primitiveElementConstant = @_root_.Arithmetic.primitiveElementConstant := rfl

theorem effectiveFaltingsCosetsEqRoot_4 : @EffectiveFaltingsCosets.Arithmetic.normFormConstant = @_root_.Arithmetic.normFormConstant := rfl

theorem effectiveFaltingsCosetsEqRoot_9 : @EffectiveFaltingsCosets.Arithmetic.cRel = @_root_.Arithmetic.kappa1 := rfl

theorem effectiveFaltingsCosetsEqRoot_6 : @EffectiveFaltingsCosets.Arithmetic.blockSize = @_root_.Arithmetic.blockSize := by
  delta EffectiveFaltingsCosets.Arithmetic.blockSize _root_.Arithmetic.blockSize
  rw [effectiveFaltingsCosetsEqRoot_9, effectiveFaltingsCosetsEqRoot_4, effectiveFaltingsCosetsEqRoot_14]

theorem effectiveFaltingsCosetsEqRoot_15 : @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.jump = @_root_.Arithmetic.V.EffectiveForm.jump := rfl

theorem effectiveFaltingsCosetsEqRoot_17 : @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.baseBound = @_root_.Arithmetic.V.EffectiveForm.baseBound := rfl

theorem effectiveFaltingsCosetsEqRoot_7 : @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.vojtaBound = @_root_.Arithmetic.V.EffectiveForm.vojtaBound := by
  delta EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.vojtaBound _root_.Arithmetic.V.EffectiveForm.vojtaBound
  rw [effectiveFaltingsCosetsEqRoot_15, effectiveFaltingsCosetsEqRoot_17]

theorem effectiveFaltingsCosetsEqRoot_12 : @EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst = @_root_.Arithmetic.VojtaEffective.vojtaConst := by
  delta EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst _root_.Arithmetic.VojtaEffective.vojtaConst
  rw [effectiveFaltingsCosetsEqRoot_7, effectiveFaltingsCosetsEqRoot, effectiveFaltingsCosetsEqRoot_6]

theorem effectiveFaltingsCosetsIff : EffectiveFaltingsCosets.ExplicitWith EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst ↔
    ((∀ j : ℕ, Computable (_root_.Arithmetic.V.EffectiveForm.jump^[j] _root_.Arithmetic.VojtaEffective.vojtaConst)) ∧
      (type_of% @_root_.Arithmetic.RetractionTorsionTheory.jump_iterate_vojtaConst_le_ack) ∧
      (type_of% @_root_.AbelianSetting.additionLawsExist) ∧
      (type_of% @_root_.AbelianSetting.offCosetsWith_jump_iterate_vojtaConst) ∧
      (type_of% @_root_.Arithmetic.AckermannBounds.LogCotangentImpl.cosetsUniform_vojtaConst) ∧
      (type_of% @_root_.Arithmetic.AckermannBounds.LogCotangentImpl.cosetListWith_vojtaConst)) := by
  rw [effectiveFaltingsCosetsEqRoot_12]
  unfold EffectiveFaltingsCosets.ExplicitWith
  rw [effectiveFaltingsCosetsEqRoot_15, bGt, effectiveFaltingsCosetsIffRoot (_root_.Arithmetic.V.EffectiveForm.jump^[5] _root_.Arithmetic.VojtaEffective.vojtaConst),
    effectiveFaltingsCosetsIffRoot_3 (_root_.Arithmetic.V.EffectiveForm.jump^[4] _root_.Arithmetic.VojtaEffective.vojtaConst), listSum (_root_.Arithmetic.V.EffectiveForm.jump^[6] _root_.Arithmetic.VojtaEffective.vojtaConst)]

theorem rootIff_9 : EffectiveFaltingsCosets.AckermannBounds ↔
    ((type_of% @_root_.AbelianSetting.offCosetsWith_ack) ∧
      (type_of% @_root_.Arithmetic.AckermannBounds.LogCotangentImpl.cosetListWith_ack)) := by
  unfold EffectiveFaltingsCosets.AckermannBounds
  rw [effectiveFaltingsIffRoot, list]

theorem cut (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (e : ℕ → ℕ) :
    EffectiveFaltingsCosets.AbelianSetting.OffCutCosetsWith a B e ↔ _root_.AbelianSetting.OffCutCosetsWith a B e := by
  constructor
  · intro h g K i1Impl A r c
    exact @h g K i1Impl (effectiveFaltingsAbelianSetting A) r (effectiveFaltingsAbelianSetting_2 c)
  · intro h g K i1Impl A r c
    exact @h g K i1Impl (rootAbelianSetting_2 A) r (rootAbelianSetting c)

theorem effectiveFaltingsCosetsIffRoot_2 : EffectiveFaltingsCosets.CutOutInWeight ↔ (type_of% @_root_.AbelianSetting.offCutCosetsWith_ack) := by
  unfold EffectiveFaltingsCosets.CutOutInWeight
  rw [EffectiveFaltingsCosetsProof.cut]

theorem statement_eq_proof_type : EffectiveFaltingsCosets.Statement ↔
    (((∀ j : ℕ, Computable (_root_.Arithmetic.V.EffectiveForm.jump^[j] _root_.Arithmetic.VojtaEffective.vojtaConst)) ∧
      (type_of% @_root_.Arithmetic.RetractionTorsionTheory.jump_iterate_vojtaConst_le_ack) ∧
      (type_of% @_root_.AbelianSetting.additionLawsExist) ∧
      (type_of% @_root_.AbelianSetting.offCosetsWith_jump_iterate_vojtaConst) ∧
      (type_of% @_root_.Arithmetic.AckermannBounds.LogCotangentImpl.cosetsUniform_vojtaConst) ∧
      (type_of% @_root_.Arithmetic.AckermannBounds.LogCotangentImpl.cosetListWith_vojtaConst)) ∧
      ((type_of% @_root_.AbelianSetting.offCosetsWith_ack) ∧
      (type_of% @_root_.Arithmetic.AckermannBounds.LogCotangentImpl.cosetListWith_ack)) ∧
      (type_of% @_root_.AbelianSetting.offCutCosetsWith_ack)) :=
  and_congr effectiveFaltingsCosetsIff (and_congr rootIff_9 effectiveFaltingsCosetsIffRoot_2)

theorem effectiveFaltingsCosetsExplicit : EffectiveFaltingsCosets.ExplicitWith EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst :=
  effectiveFaltingsCosetsIff.mpr ⟨fun j => (_root_.Arithmetic.AckermannBounds.LogCotangentImpl.computable_jump_iterate_vojtaConst j).1,
    @_root_.Arithmetic.RetractionTorsionTheory.jump_iterate_vojtaConst_le_ack,
    @_root_.AbelianSetting.additionLawsExist,
    @_root_.AbelianSetting.offCosetsWith_jump_iterate_vojtaConst,
    @_root_.Arithmetic.AckermannBounds.LogCotangentImpl.cosetsUniform_vojtaConst,
    @_root_.Arithmetic.AckermannBounds.LogCotangentImpl.cosetListWith_vojtaConst⟩

theorem effectiveFaltingsCosetsAckermann : EffectiveFaltingsCosets.AckermannBounds :=
  rootIff_9.mpr ⟨_root_.AbelianSetting.offCosetsWith_ack, _root_.Arithmetic.AckermannBounds.LogCotangentImpl.cosetListWith_ack⟩

theorem effectiveFaltingsCosetsCutOutIn : EffectiveFaltingsCosets.CutOutInWeight :=
  effectiveFaltingsCosetsIffRoot_2.mpr _root_.AbelianSetting.offCutCosetsWith_ack

theorem theoremProved : EffectiveFaltingsCosets.Statement :=
  ⟨effectiveFaltingsCosetsExplicit, effectiveFaltingsCosetsAckermann, effectiveFaltingsCosetsCutOutIn⟩

end EffectiveFaltingsCosetsProof

end

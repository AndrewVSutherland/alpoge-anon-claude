module
public import P.LogMeasureWeights.WeightFamilyBounds.SpanRangeIdentity
public import P.GaloisReductionEstimates.LiftingModels.MatrixSubmoduleZMod
public import P.Framework.PrimePowerFiltrations.EquivariantRules.GeneralPosition
import P.GaloisReductionEstimates.LiftingModels.Surjective
import P.PrimeDigitModels.DigitModelConstruction.SpanUnivGtAdd

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : MixedSampleSpace → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}


private theorem addGt_95 {E E' : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E E')) :
    IsUniformLocal (pairVariables (fun ω => E ω + E' ω) E') ∧ IsUniformLocal (pairVariables E fun ω => -(E ω + E' ω)) := by
  refine ⟨LevelLift.addGt_2 hE, ?_⟩
  have hf : Function.Involutive (fun x : ZMod (p ^ n) × ZMod (p ^ n) => (x.1, -(x.1 + x.2))) := by
    intro x
    ext <;> simp
  have h := LevelLift.equivOfBijective hE hf.bijective
  convert h using 1
  funext ω
  rfl

private theorem measurableConditionGtMin_4 (ha : MeasurableCondition n a) (θ : ℝ≥0) : MeasurableCondition n (fun i μ => min (a i μ) θ) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).min measurable_const, ⟨B, fun m μ => (min_le_left _ _).trans (hB m μ)⟩,
    fun m μ => min_le_min_right _ (hd m μ), fun m hm' => ?_⟩
  funext μ
  simp [hz m hm']

private theorem measurableConditionGtSub_2 (ha : MeasurableCondition n a) (θ : ℝ≥0) : MeasurableCondition n (fun i μ => a i μ - θ) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).sub measurable_const, ⟨B, fun m μ => tsub_le_self.trans (hB m μ)⟩,
    fun m μ => tsub_le_tsub_right (hd m μ) θ, fun m hm' => ?_⟩
  funext μ
  simp [hz m hm']

private theorem minEqA (a : ℕ → ℝ → ℝ≥0) (θ : ℝ≥0) :
    ((fun i μ => min (a i μ) θ) + fun i μ => a i μ - θ) = a := by
  funext i μ
  simp only [Pi.add_apply]
  rcases le_total (a i μ) θ with h | h
  · rw [min_eq_left h, tsub_eq_zero_of_le h, add_zero]
  · rw [min_eq_right h, add_tsub_cancel_of_le h]

private theorem minEqMul (a : ℕ → ℝ → ℝ≥0) (θ : ℝ≥0) :
    cardEqT p n (fun i μ => min (a i μ) θ) (fun i μ => a i μ - θ) =
      (θ : ℝ) * eNNRealLeMetric p n (fun i μ => a i μ - θ) := by
  simp only [cardEqT, eNNRealLeMetric, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ArithmeticProofFramework.PrimePowerModules.weightInner, ArithmeticProofFramework.PrimePowerModules.weightMass]
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator]
  split_ifs
  · rcases le_total (a i μ) θ with h | h
    · simp [tsub_eq_zero_of_le h]
    · simp [min_eq_right h]
  · simp

omit [W.IsDense] in
private theorem addIdentity_560 (E E' : MixedSampleSpace → ZMod (p ^ n)) :
    entropyFiltration W (fun ω => E ω + -(E ω + E' ω)) = entropyFiltration W E' := by
  have h : (fun ω => E ω + -(E ω + E' ω)) = fun ω => -E' ω := funext fun ω => by abel
  rw [h]
  exact leAntisymmSetoidBoundEq (fun ω ω' hω => by simp [hω]) (fun ω ω' hω => by simpa using hω)

private theorem sumEqCard {A B C Dv mvPolynomialInProof_10 gy valuationBound my f f' t u : ℝ} (h1 : A + t * (valuationBound + t * f) ≤ B)
    (h2 : mvPolynomialInProof_10 + t * valuationBound + (u ^ 2 * f' + u * my) + C ≤ A) (h3 : u * my + Dv ≤ C) (h4 : gy ≤ Dv) :
    mvPolynomialInProof_10 + t ^ 2 * f + 2 * t * valuationBound + (gy + u ^ 2 * f' + 2 * u * my) ≤ B := by
  nlinarith

private theorem dNonpos {l r d : ℝ} (_hd : 0 ≤ d) (h1 : l ≤ r) (h2 : r ≤ (l + r - d ^ 2) / 2) : d ≤ 0 := by
  nlinarith

private theorem coneEqZero_7 {τ : Type} [Fintype τ] [DecidableEq τ] {G : MixedSampleSpace → τ → ZMod (p ^ n)} (hG : IsUniformLocal G) :
    ∃ ℒ : Set W.M.F, SmulBoxMatrixInfixlData ℒ ∧ (∀ α x, Cone (S.rangeEqTop n (fun ω => G ω α)) x → x ∈ ℒ) ∧
      (∀ x ∈ ℒ, IsPolarToInvariants x ∧ IsFixedByStabilizer G x) ∧
      ∀ α α' x x', α ≠ α' → Cone (S.rangeEqTop n (fun ω => G ω α)) x → Cone (S.rangeEqTop n (fun ω => G ω α')) x' →
        conePairing x x' = 0 :=
  S.matrixEqZero_5 (E := fun α ω => G ω α) hG

omit [W.IsDense] in
private theorem evalAddMonoidHomZModGt_2 {τ : Type} [Fintype τ] [DecidableEq τ] {G : MixedSampleSpace → τ → ZMod (p ^ n)} (hG : IsUniformLocal G)
    (α : τ) : IsUniformLocal fun ω => G ω α :=
  ((iffCardSubmoduleIndep (E := fun α ω => G ω α)).1 hG).1 α

private def zMod_153 : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) ≃ (σ ⊕ σ → ZMod (p ^ n)) where
  toFun q := Sum.elim (q.1 + q.2) q.2
  invFun f := (fun α => f (Sum.inl α) - f (Sum.inr α), fun α => f (Sum.inr α))
  left_inv q := by ext <;> simp
  right_inv f := by ext (_ | _) <;> simp

private def zMod_47 : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) ≃ (σ ⊕ σ → ZMod (p ^ n)) :=
  (Equiv.sumArrowEquivProdArrow σ σ (ZMod (p ^ n))).symm

private def zMod_159 : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n) × ZMod (p ^ n)) where
  toFun q α := (q.1 α, q.2 α)
  invFun f := (fun α => (f α).1, fun α => (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [W.IsDense] in
private theorem evalAddMonoidHomZModGt_7 {E E' : MixedSampleSpace → σ → ZMod (p ^ n)} (h : IsUniformLocal (pairVariables E E')) (α : σ) :
    IsUniformLocal (pairVariables (fun ω => E ω α) fun ω => E' ω α) :=
  h.comp (cardEqFintypeCardCardSubtype ((Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α).prodMap
    (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α)) fun q => ⟨(fun _ => q.1, fun _ => q.2), rfl⟩)

theorem addEqMin (ha : MeasurableCondition n a) {θ T : ℝ≥0} (hT : ∀ μ ∈ windowRange p, a 0 μ ≤ T) {E' : MixedSampleSpace → ZMod (p ^ n)}
    (hE : IsUniformLocal (pairVariables E E')) :
    (spanRange S n a (fun ω => E ω + E' ω) ⊞₂ θ • entropyFiltration W E') ⊞₂ T • entropyFiltration W E =
      (spanRange S n (fun i μ => min (a i μ) θ) E ⊞₂ T • entropyFiltration W E) ⊞₂
        (spanRange S n (fun i μ => a i μ - θ) E' ⊞₂ θ • entropyFiltration W E') := by
  obtain ⟨hpX, coprimeCard⟩ := addGt_95 hE
  have hMinInProof_4 := measurableConditionGtMin_4 ha θ
  have hMinInProof_7 := measurableConditionGtSub_2 ha θ
  have subInProof_14 : IsUniformLocal E := hE.computableGt
  have eInProof : IsUniformLocal E' := hE.snd
  have eqvInProof_51 : IsUniformLocal (fun ω => E ω + E' ω) := hpX.computableGt
  have hIndepIdentity_13 : Indep E E' := hE.pEqZero
  have hIndepIdentity_103 : Indep (fun ω => E ω + E' ω) E' := hpX.pEqZero
  have hLamEqLamSubmodule : IsPolarToInvariants (entropyFiltration W E) := matrixCondition subInProof_14.1
  have submoduleZMod_2 : IsFixedByStabilizer E (entropyFiltration W E) := submoduleMatrix_3 subInProof_14.1
  have hPowIdentity_150 : IsPolarToInvariants (entropyFiltration W E') := matrixCondition eInProof.1
  have hSubmoduleMatrixIdentity_34 : IsFixedByStabilizer E' (entropyFiltration W E') := submoduleMatrix_3 eInProof.1
  have mvPolynomialBound_4 := submoduleMatrixIsClosed (X := W.M.F) (fun ω => E ω + E' ω)
  have subalgebraMatrixOfReal := submoduleMatrixIsClosed (X := W.M.F) E
  have hFract := submoduleMatrixIsClosed (X := W.M.F) E'
  have hSubmoduleMatrixEqSmul_2 : IsFixedByStabilizer E (T • entropyFiltration W E) := subalgebraMatrixOfReal.1.smul T _ submoduleZMod_2
  have hSubmoduleMatrixIdentity_11 : IsFixedByStabilizer E' (θ • entropyFiltration W E') := hFract.1.smul θ _ hSubmoduleMatrixIdentity_34
  have hxE := And.intro ((spanRange_4 S hMinInProof_4).isCentered E subInProof_14) ((spanRange_4 S hMinInProof_4).eqv.aevalEqU subInProof_14)
  have hAddLeX := And.intro ((spanRange_4 S hMinInProof_4).isCentered _ eqvInProof_51) ((spanRange_4 S hMinInProof_4).eqv.aevalEqU eqvInProof_51)
  have distInProof_15 := And.intro ((spanRange_4 S hMinInProof_7).isCentered _ eqvInProof_51) ((spanRange_4 S hMinInProof_7).eqv.aevalEqU eqvInProof_51)
  have hTopIdentity_9 := And.intro ((spanRange_4 S hMinInProof_7).isCentered E' eInProof) ((spanRange_4 S hMinInProof_7).eqv.aevalEqU eInProof)
  have hAStrictBound_2 : IsPolarToInvariants (spanRange S n a fun ω => E ω + E' ω) := (spanRange_4 S ha).isCentered _ eqvInProof_51
  have equivFinInProof : ArithmeticProofFramework.PrimePowerModules.Cone (S.rangeEqTop n E) (entropyFiltration W E) := ArithmeticProofFramework.PrimePowerModules.Cone.gen (Or.inr (Or.inr rfl))
  have hConeIdentity : ArithmeticProofFramework.PrimePowerModules.Cone (S.rangeEqTop n E') (entropyFiltration W E') := ArithmeticProofFramework.PrimePowerModules.Cone.gen (Or.inr (Or.inr rfl))
  have hConeIdentity_8 := (S.coneMatrixCondition subInProof_14).2 _ (ArithmeticProofFramework.PrimePowerModules.Cone.box (coneSpanRange S hMinInProof_4) (ArithmeticProofFramework.PrimePowerModules.Cone.smul T equivFinInProof))
  have hMinInProof_2 := (S.coneMatrixCondition subInProof_14).2 _
    (ArithmeticProofFramework.PrimePowerModules.Cone.box (ArithmeticProofFramework.PrimePowerModules.Cone.box (coneSpanRange S hMinInProof_4) (ArithmeticProofFramework.PrimePowerModules.Cone.smul T equivFinInProof)) (coneSpanRange S hMinInProof_4))
  have hMinInProof_12 := (S.coneMatrixCondition eInProof).2 _
    (ArithmeticProofFramework.PrimePowerModules.Cone.box (coneSpanRange S hMinInProof_7 (E := E')) (ArithmeticProofFramework.PrimePowerModules.Cone.smul θ hConeIdentity))
  have hcoordEach : spanRange S n a (fun ω => E ω + E' ω) =
      spanRange S n (fun i μ => min (a i μ) θ) (fun ω => E ω + E' ω) ⊞₂
        spanRange S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) := by
    have h := addEqCastAdd S hMinInProof_4 hMinInProof_7 eqvInProof_51
    rwa [minEqA] at h
  have NumberFieldLamCondition : spanRange S n (fun i μ => min (a i μ) θ) (fun ω => E ω + E' ω) ⊞₂ θ • entropyFiltration W E' =
      spanRange S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • entropyFiltration W E' :=
    spanRangeIdentity_3 S id hMinInProof_4 (fun μ _ => min_le_right _ _) subInProof_14 hIndepIdentity_13
  have hscalarImpl : spanRange S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) ⊞₂ T • entropyFiltration W E =
      spanRange S n (fun i μ => a i μ - θ) E' ⊞₂ T • entropyFiltration W E := by
    have h := spanRangeIdentity_3 S id hMinInProof_7 (ϱ := T) (fun μ hμ => tsub_le_self.trans (hT μ hμ)) eInProof hIndepIdentity_13.symm
    have hX : (fun ω => E' ω + id (E ω)) = fun ω => E ω + E' ω := funext fun ω => add_comm _ _
    rwa [hX] at h
  have FrameCondition_2 : projFixedByStabilizer E (spanRange S n a (fun ω => E ω + E' ω) ⊞₂ θ • entropyFiltration W E') =
      spanRange S n (fun i μ => min (a i μ) θ) E := by
    have h := addIdentity_17 (W := W) (spanRange_4 S ha).eqv θ coprimeCard
    rw [spanRangeIdentity_20 S ha θ subInProof_14, spanRangeIdentity_13 S ha eqvInProof_51, addIdentity_560] at h
    exact h.symm
  have CardMvPolynomialCondition_2 : conePairing (spanRange S n a (fun ω => E ω + E' ω) ⊞₂ θ • entropyFiltration W E') (entropyFiltration W E) ≤
      conePairing (spanRange S n (fun i μ => min (a i μ) θ) E) (entropyFiltration W E) := by
    rw [← FrameCondition_2]
    exact (projIdentity subalgebraMatrixOfReal.1 subalgebraMatrixOfReal.2 _).2.2.1 _ submoduleZMod_2
  have Hp : spanRange S n a (fun ω => E ω + E' ω) ⊞₂ θ • entropyFiltration W E' =
      (spanRange S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • entropyFiltration W E') ⊞₂
        spanRange S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) := by
    have h := (distIdentity_2 hIndepIdentity_103 hAddLeX.1 distInProof_15.1 (by rw [← hcoordEach]; exact hAStrictBound_2) hAddLeX.2 distInProof_15.2 hSubmoduleMatrixIdentity_11 hFract.1.zero).2.2
    rw [boxEqTop, boxEqTop] at h
    rw [hcoordEach, ← h, NumberFieldLamCondition]
  have RelativeInequalityAtEquivCondition : (spanRange S n (fun i μ => min (a i μ) θ) E ⊞₂ T • entropyFiltration W E) ⊞₂
        (spanRange S n (fun i μ => a i μ - θ) E' ⊞₂ θ • entropyFiltration W E') =
      (spanRange S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • entropyFiltration W E') ⊞₂
        (spanRange S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) ⊞₂ T • entropyFiltration W E) := by
    have h := (distIdentity_2 hIndepIdentity_13 hxE.1 (hLamEqLamSubmodule.smul T) hConeIdentity_8.1 hxE.2 hSubmoduleMatrixEqSmul_2 hSubmoduleMatrixIdentity_11 hTopIdentity_9.2).2.2
    rw [boxMidIdentityEq (spanRange S n (fun i μ => a i μ - θ) E'), ← h, boxMidIdentityEq (T • entropyFiltration W E), hscalarImpl]

  have hMinInProof_11 := (S.coneMatrixCondition subInProof_14).1
  have hMinInProof_3 := (S.coneMatrixCondition eInProof).1
  have hSpanRangeIdentity_4 : spanRange S n (fun i μ => min (a i μ) θ) E ∈ {z | ArithmeticProofFramework.PrimePowerModules.Cone (S.rangeEqTop n E) z} := coneSpanRange S hMinInProof_4
  have hConeIdentity_9 : T • entropyFiltration W E ∈ {z | ArithmeticProofFramework.PrimePowerModules.Cone (S.rangeEqTop n E) z} := ArithmeticProofFramework.PrimePowerModules.Cone.smul T equivFinInProof
  have mF : entropyFiltration W E ∈ {z | ArithmeticProofFramework.PrimePowerModules.Cone (S.rangeEqTop n E) z} := equivFinInProof
  have hSpanRangeIdentity_9 : spanRange S n (fun i μ => a i μ - θ) E' ∈ {z | ArithmeticProofFramework.PrimePowerModules.Cone (S.rangeEqTop n E') z} := coneSpanRange S hMinInProof_7 (E := E')
  have hConeIdentity_12 : θ • entropyFiltration W E' ∈ {z | ArithmeticProofFramework.PrimePowerModules.Cone (S.rangeEqTop n E') z} := ArithmeticProofFramework.PrimePowerModules.Cone.smul θ hConeIdentity
  have e1 : radius (spanRange S n (fun i μ => min (a i μ) θ) E) ^ 2 = cardEqT p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) := by rw [← matrixEqPow, matrixIdentity_47 S hMinInProof_4 hMinInProof_4 subInProof_14]
  have e2 : radius (spanRange S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) ^ 2 = cardEqT p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) := by rw [← matrixEqPow, matrixIdentity_47 S hMinInProof_7 hMinInProof_7 eqvInProof_51]
  have e2' : radius (spanRange S n (fun i μ => a i μ - θ) E') ^ 2 = cardEqT p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) := by rw [← matrixEqPow, matrixIdentity_47 S hMinInProof_7 hMinInProof_7 eInProof]
  have e3Impl : conePairing (entropyFiltration W E) (spanRange S n (fun i μ => min (a i μ) θ) E) = eNNRealLeMetric p n (fun i μ => min (a i μ) θ) := matrixIdentity_119 S hMinInProof_4 subInProof_14
  have e4 : conePairing (entropyFiltration W E') (spanRange S n (fun i μ => a i μ - θ) E') = eNNRealLeMetric p n (fun i μ => a i μ - θ) := matrixIdentity_119 S hMinInProof_7 eInProof
  have e5 : conePairing (spanRange S n (fun i μ => min (a i μ) θ) E) (entropyFiltration W E') = 0 := by
    simpa using LevelLift.matrixIdentity_27 hIndepIdentity_13 hxE.1 hxE.2 hFract.1.zero hSubmoduleMatrixIdentity_34
  have e6 : conePairing (spanRange S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • entropyFiltration W E') (spanRange S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) = (θ : ℝ) * eNNRealLeMetric p n (fun i μ => a i μ - θ) := by
    rw [← NumberFieldLamCondition, boxMidIdentityEq, LevelLift.matrixIdentity_27 hIndepIdentity_103.symm (hPowIdentity_150.smul θ) hSubmoduleMatrixIdentity_11 hAddLeX.2 distInProof_15.2, matrixIdentity_47 S hMinInProof_4 hMinInProof_7 eqvInProof_51,
      minEqMul]
  have e7Impl : conePairing (spanRange S n (fun i μ => min (a i μ) θ) E ⊞₂ T • entropyFiltration W E) (spanRange S n (fun i μ => a i μ - θ) E' ⊞₂ θ • entropyFiltration W E') = 0 := by
    simpa using LevelLift.matrixIdentity_27 hIndepIdentity_13 hConeIdentity_8.1 hConeIdentity_8.2 hFract.1.zero hMinInProof_12.2
  have e8 : conePairing ((spanRange S n (fun i μ => min (a i μ) θ) E ⊞₂ T • entropyFiltration W E) ⊞₂ (spanRange S n (fun i μ => a i μ - θ) E' ⊞₂ θ • entropyFiltration W E')) (spanRange S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • entropyFiltration W E') = conePairing (spanRange S n (fun i μ => min (a i μ) θ) E ⊞₂ T • entropyFiltration W E) (spanRange S n (fun i μ => min (a i μ) θ) E) + conePairing (spanRange S n (fun i μ => a i μ - θ) E' ⊞₂ θ • entropyFiltration W E') (θ • entropyFiltration W E') :=
    (distIdentity_2 hIndepIdentity_13 hConeIdentity_8.1 hxE.1 hMinInProof_2.1 hConeIdentity_8.2 hxE.2 hMinInProof_12.2 hSubmoduleMatrixIdentity_11).2.1
  have intermediateFieldIndepConditionMap : conePairing (spanRange S n (fun i μ => min (a i μ) θ) E ⊞₂ T • entropyFiltration W E) (spanRange S n (fun i μ => min (a i μ) θ) E) = cardEqT p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) + (T : ℝ) * eNNRealLeMetric p n (fun i μ => min (a i μ) θ) := by
    rw [matrixIdentity, hMinInProof_11.add _ hSpanRangeIdentity_4 _ hConeIdentity_9 _ hSpanRangeIdentity_4, matrixEqPow, e1, matrixIdentity_2, matrixIdentity, e3Impl]
  have subNeZero : conePairing (spanRange S n (fun i μ => a i μ - θ) E' ⊞₂ θ • entropyFiltration W E') (θ • entropyFiltration W E') = (θ : ℝ) ^ 2 * radius (entropyFiltration W E') ^ 2 + (θ : ℝ) * eNNRealLeMetric p n (fun i μ => a i μ - θ) := by
    rw [matrixIdentity, hMinInProof_3.add _ hSpanRangeIdentity_9 _ hConeIdentity_12 _ hConeIdentity_12, matrixIdentity_4, e4, matrixIdentity_9, matrixEqPow]
    ring
  have e11 : cardEqT p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) ≤ conePairing (spanRange S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (spanRange S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) ⊞₂ T • entropyFiltration W E) := by
    have h1 := matrixBound (spanRange S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (spanRange S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (T • entropyFiltration W E)
    have h2 : 0 ≤ conePairing (spanRange S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (T • entropyFiltration W E) := by
      rw [matrixIdentity_2]
      exact mul_nonneg T.2 (valuePos_11 S hMinInProof_7 eqvInProof_51 (IsFixedByStabilizer.impMono submoduleZMod_2 subInProof_14.1))
    rw [matrixEqPow, e2] at h1
    linarith
  have e12Impl : conePairing ((spanRange S n (fun i μ => min (a i μ) θ) E ⊞₂ T • entropyFiltration W E) ⊞₂ (spanRange S n (fun i μ => a i μ - θ) E' ⊞₂ θ • entropyFiltration W E')) (entropyFiltration W E) = eNNRealLeMetric p n (fun i μ => min (a i μ) θ) + (T : ℝ) * radius (entropyFiltration W E) ^ 2 := by
    rw [boxMidIdentityEq, LevelLift.matrixIdentity_27 hIndepIdentity_13.symm hMinInProof_12.1 hMinInProof_12.2 hConeIdentity_8.2 submoduleZMod_2, matrixIdentity, hMinInProof_11.add _ hSpanRangeIdentity_4 _ hConeIdentity_9 _ mF, e3Impl,
      matrixIdentity_2, matrixEqPow]
  have n1 : radius (spanRange S n (fun i μ => min (a i μ) θ) E ⊞₂ T • entropyFiltration W E) ^ 2 = cardEqT p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) + (T : ℝ) ^ 2 * radius (entropyFiltration W E) ^ 2 + 2 * (T : ℝ) * eNNRealLeMetric p n (fun i μ => min (a i μ) θ) := by
    rw [powEqMatrix, e1, valuationIdentity_3, matrixIdentity_2, matrixIdentity, e3Impl]
    ring
  have n2Impl : radius (spanRange S n (fun i μ => a i μ - θ) E' ⊞₂ θ • entropyFiltration W E') ^ 2 = cardEqT p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) + (θ : ℝ) ^ 2 * radius (entropyFiltration W E') ^ 2 + 2 * (θ : ℝ) * eNNRealLeMetric p n (fun i μ => a i μ - θ) := by
    rw [powEqMatrix, e2', valuationIdentity_3, matrixIdentity_2, matrixIdentity, e4]
    ring
  have nR : radius ((spanRange S n (fun i μ => min (a i μ) θ) E ⊞₂ T • entropyFiltration W E) ⊞₂ (spanRange S n (fun i μ => a i μ - θ) E' ⊞₂ θ • entropyFiltration W E')) ^ 2 = cardEqT p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) + (T : ℝ) ^ 2 * radius (entropyFiltration W E) ^ 2 + 2 * (T : ℝ) * eNNRealLeMetric p n (fun i μ => min (a i μ) θ) +
      (cardEqT p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) + (θ : ℝ) ^ 2 * radius (entropyFiltration W E') ^ 2 + 2 * (θ : ℝ) * eNNRealLeMetric p n (fun i μ => a i μ - θ)) := by
    rw [powEqMatrix, n1, n2Impl, e7Impl]
    ring
  have powBoundInProof_3 : radius (spanRange S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • entropyFiltration W E') ^ 2 = cardEqT p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) + (θ : ℝ) ^ 2 * radius (entropyFiltration W E') ^ 2 := by
    rw [powEqMatrix, e1, valuationIdentity_3, matrixIdentity_2, e5]
    ring
  have toNNRealSubmodule : radius ((spanRange S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • entropyFiltration W E') ⊞₂ spanRange S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) ^ 2 = cardEqT p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) + (θ : ℝ) ^ 2 * radius (entropyFiltration W E') ^ 2 + cardEqT p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) + 2 * ((θ : ℝ) * eNNRealLeMetric p n (fun i μ => a i μ - θ)) := by
    rw [powEqMatrix, powBoundInProof_3, e2, e6]
  have hMatrixLeV : conePairing ((spanRange S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • entropyFiltration W E') ⊞₂ spanRange S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (entropyFiltration W E) ≤ eNNRealLeMetric p n (fun i μ => min (a i μ) θ) := by
    rw [← Hp]
    exact CardMvPolynomialCondition_2.trans (by rw [matrixIdentity, e3Impl])
  have idealInProof_5 : radius (((spanRange S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • entropyFiltration W E') ⊞₂ spanRange S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) ⊞₂ T • entropyFiltration W E) ^ 2 ≤ radius ((spanRange S n (fun i μ => min (a i μ) θ) E ⊞₂ T • entropyFiltration W E) ⊞₂ (spanRange S n (fun i μ => a i μ - θ) E' ⊞₂ θ • entropyFiltration W E')) ^ 2 := by
    rw [powEqMatrix, toNNRealSubmodule, valuationIdentity_3, matrixIdentity_2, nR]
    nlinarith [mul_le_mul_of_nonneg_left hMatrixLeV T.2]
  have hSpanRangeLeMatrix : radius ((spanRange S n (fun i μ => min (a i μ) θ) E ⊞₂ T • entropyFiltration W E) ⊞₂ (spanRange S n (fun i μ => a i μ - θ) E' ⊞₂ θ • entropyFiltration W E')) ^ 2 ≤ conePairing (((spanRange S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • entropyFiltration W E') ⊞₂ spanRange S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) ⊞₂ T • entropyFiltration W E) ((spanRange S n (fun i μ => min (a i μ) θ) E ⊞₂ T • entropyFiltration W E) ⊞₂ (spanRange S n (fun i μ => a i μ - θ) E' ⊞₂ θ • entropyFiltration W E')) := by
    have h1 := matrixBound ((spanRange S n (fun i μ => min (a i μ) θ) E ⊞₂ T • entropyFiltration W E) ⊞₂ (spanRange S n (fun i μ => a i μ - θ) E' ⊞₂ θ • entropyFiltration W E')) ((spanRange S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • entropyFiltration W E') ⊞₂ spanRange S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (T • entropyFiltration W E)
    have h2 := matrixBound ((spanRange S n (fun i μ => min (a i μ) θ) E ⊞₂ T • entropyFiltration W E) ⊞₂ (spanRange S n (fun i μ => a i μ - θ) E' ⊞₂ θ • entropyFiltration W E')) (spanRange S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • entropyFiltration W E') (spanRange S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω))
    have h3 := matrixBound (spanRange S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (spanRange S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • entropyFiltration W E') (spanRange S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) ⊞₂ T • entropyFiltration W E)
    rw [← RelativeInequalityAtEquivCondition] at h3
    rw [matrixIdentity_2, e12Impl] at h1
    rw [e8, intermediateFieldIndepConditionMap, subNeZero] at h2
    rw [matrixIdentity (spanRange S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (spanRange S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • entropyFiltration W E'), e6] at h3
    rw [matrixIdentity (((spanRange S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • entropyFiltration W E') ⊞₂ spanRange S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) ⊞₂ T • entropyFiltration W E), nR]
    rw [matrixIdentity ((spanRange S n (fun i μ => min (a i μ) θ) E ⊞₂ T • entropyFiltration W E) ⊞₂ (spanRange S n (fun i μ => a i μ - θ) E' ⊞₂ θ • entropyFiltration W E')) (spanRange S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω))] at h2
    exact sumEqCard h1 h2 h3 e11
  rw [Hp]
  refine dist_eq_zero.mp (le_antisymm ?_ dist_nonneg)
  unfold conePairing at hSpanRangeLeMatrix
  exact dNonpos dist_nonneg idealInProof_5 hSpanRangeLeMatrix

theorem addEqMin_2 (hA : ∀ α, MeasurableCondition n (A α)) {θ T : ℝ≥0} (hT : ∀ α, ∀ μ ∈ windowRange p, A α 0 μ ≤ T)
    {F F' : MixedSampleSpace → σ → ZMod (p ^ n)} (hF : IsUniformLocal (pairVariables F F')) :
    (lNeCard S n A (fun ω => F ω + F' ω) ⊞₂ θ • entropyFiltration W F') ⊞₂ T • entropyFiltration W F =
      (lNeCard S n (fun α i μ => min (A α i μ) θ) F ⊞₂ T • entropyFiltration W F) ⊞₂
        (lNeCard S n (fun α i μ => A α i μ - θ) F' ⊞₂ θ • entropyFiltration W F') := by
  classical
  have inlInr_6 : IsUniformLocal F := hF.comp (cardEqFintypeCardCardSubtype (AddMonoidHom.fst (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n)))
    fun x => ⟨(x, 0), rfl⟩)
  have hSubmoduleZMod : IsUniformLocal F' := hF.comp (cardEqFintypeCardCardSubtype (AddMonoidHom.snd (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n)))
    fun x => ⟨(0, x), rfl⟩)
  have mvPolynomialInProof_1031 : IsUniformLocal fun ω => zMod_153 (F ω, F' ω) := hF.comp (uniqueApplySymmApply zMod_153)
  have hZModIdentity_33 : IsUniformLocal fun ω => zMod_47 (F ω, F' ω) := hF.comp (uniqueApplySymmApply zMod_47)
  have hUMemZ : IsUniformLocal fun ω => zMod_159 (F ω, F' ω) := hF.comp (uniqueApplySymmApply zMod_159)
  have overIndep_2 : MutuallyIndependent (fun α ω => (F ω α, F' ω α)) :=
    ((iffCardSubmoduleIndep (E := fun α ω => (F ω α, F' ω α))).1 hUMemZ).2
  obtain ⟨ℒ, coneInProof_45, hmem, hN, -⟩ := coneEqZero_7 S mvPolynomialInProof_1031
  obtain ⟨ℒ', hHmemHF, hmemImpl, hN', -⟩ := coneEqZero_7 S hZModIdentity_33
  have eqvInProof_51 : ∀ α, IsUniformLocal fun ω => F ω α + F' ω α := fun α => evalAddMonoidHomZModGt_2 mvPolynomialInProof_1031 (Sum.inl α)
  have hInlInrIdentity_3 : ∀ α, IsUniformLocal fun ω => F ω α := fun α => evalAddMonoidHomZModGt_2 inlInr_6 α
  have hMinInProof_8 : ∀ α, IsUniformLocal fun ω => F' ω α := fun α => evalAddMonoidHomZModGt_2 hSubmoduleZMod α
  have logHeightInProof_10 : entropyFiltration W F = boxSum Finset.univ fun α => entropyFiltration W fun ω => F ω α :=
    spanIdentity_18 (e := fun α ω => F ω α) inlInr_6 Finset.univ fun ω ω' => by simp [funext_iff]
  have hSpanIdentity_11 : entropyFiltration W F' = boxSum Finset.univ fun α => entropyFiltration W fun ω => F' ω α :=
    spanIdentity_18 (e := fun α ω => F' ω α) hSubmoduleZMod Finset.univ fun ω ω' => by simp [funext_iff]
  have gMemIdeal : ∀ α, spanRange S n (A α) (fun ω => F ω α + F' ω α) ∈ ℒ := fun α =>
    hmem (Sum.inl α) _ (coneSpanRange S (hA α))
  have hMvPolynomialIsHomogeneous : ∀ α, θ • entropyFiltration W (fun ω => F' ω α) ∈ ℒ := fun α =>
    coneInProof_45.smul θ _ (hmem (Sum.inr α) _ (Cone.gen (Or.inr (Or.inr rfl))))
  have matrixInProof_8 : ∀ α, spanRange S n (fun i μ => min (A α i μ) θ) (fun ω => F ω α) ∈ ℒ' := fun α =>
    hmemImpl (Sum.inl α) _ (coneSpanRange S (measurableConditionGtMin_4 (hA α) θ))
  have addMembership : ∀ α, T • entropyFiltration W (fun ω => F ω α) ∈ ℒ' := fun α =>
    hHmemHF.smul T _ (hmemImpl (Sum.inl α) _ (Cone.gen (Or.inr (Or.inr rfl))))
  have matrixIdentity_5 : ∀ α, spanRange S n (fun i μ => A α i μ - θ) (fun ω => F' ω α) ∈ ℒ' := fun α =>
    hmemImpl (Sum.inr α) _ (coneSpanRange S (measurableConditionGtSub_2 (hA α) θ))
  have hMinInProof_9 : ∀ α, θ • entropyFiltration W (fun ω => F' ω α) ∈ ℒ' := fun α =>
    hHmemHF.smul θ _ (hmemImpl (Sum.inr α) _ (Cone.gen (Or.inr (Or.inr rfl))))
  have hL : ∀ α, (spanRange S n (A α) (fun ω => F ω α + F' ω α) ⊞₂ θ • entropyFiltration W (fun ω => F' ω α)) ⊞₂
        T • entropyFiltration W (fun ω => F ω α) =
      (spanRange S n (fun i μ => min (A α i μ) θ) (fun ω => F ω α) ⊞₂ T • entropyFiltration W (fun ω => F ω α)) ⊞₂
        (spanRange S n (fun i μ => A α i μ - θ) (fun ω => F' ω α) ⊞₂ θ • entropyFiltration W (fun ω => F' ω α)) := fun α =>
    addEqMin S (E := fun ω => F ω α) (E' := fun ω => F' ω α) (hA α) (hT α) (evalAddMonoidHomZModGt_7 hF α)
  have hSubmoduleIdentity_23 : ∀ α, IsDeterminedBy (fun ω => F ω α + F' ω α) (fun ω => (F ω α, F' ω α)) := fun α ω ω' h => by
    simp only [Prod.mk.injEq] at h
    exact congrArg₂ (· + ·) h.1 h.2
  have hMinInProof_5 : ∀ α, IsDeterminedBy (fun ω => F ω α) (fun ω => (F ω α, F' ω α)) := fun α ω ω' h => by
    simp only [Prod.mk.injEq] at h
    exact h.1
  have hMinInProof_6 : ∀ α, IsDeterminedBy (fun ω => F' ω α) (fun ω => (F ω α, F' ω α)) := fun α ω ω' h => by
    simp only [Prod.mk.injEq] at h
    exact h.2
  have hx : ∀ α, IsPolarToInvariants (spanRange S n (A α) (fun ω => F ω α + F' ω α) ⊞₂ θ • entropyFiltration W (fun ω => F' ω α)) ∧
      IsFixedByStabilizer (fun ω => (F ω α, F' ω α))
        (spanRange S n (A α) (fun ω => F ω α + F' ω α) ⊞₂ θ • entropyFiltration W (fun ω => F' ω α)) := fun α =>
    ⟨(hN _ (coneInProof_45.box _ (gMemIdeal α) _ (hMvPolynomialIsHomogeneous α))).1,
      (submoduleMatrixIsClosed (X := W.M.F) (fun ω => (F ω α, F' ω α))).1.box _
        (IsFixedByStabilizer.mono ((spanRange_4 S (hA α)).eqv.aevalEqU (eqvInProof_51 α)) (hSubmoduleIdentity_23 α)) _
        ((submoduleMatrixIsClosed (X := W.M.F) (fun ω => (F ω α, F' ω α))).1.smul θ _
          (IsFixedByStabilizer.mono (submoduleMatrix_3 (hMinInProof_8 α).1) (hMinInProof_6 α)))⟩
  have hV : ∀ α, IsPolarToInvariants (T • entropyFiltration W (fun ω => F ω α)) ∧ IsFixedByStabilizer (fun ω => (F ω α, F' ω α)) (T • entropyFiltration W (fun ω => F ω α)) :=
    fun α => ⟨(matrixCondition (hInlInrIdentity_3 α).1).smul T,
      (submoduleMatrixIsClosed (X := W.M.F) (fun ω => (F ω α, F' ω α))).1.smul T _ (IsFixedByStabilizer.mono (submoduleMatrix_3 (hInlInrIdentity_3 α).1) (hMinInProof_5 α))⟩
  have hs : ∀ α, IsPolarToInvariants ((spanRange S n (A α) (fun ω => F ω α + F' ω α) ⊞₂ θ • entropyFiltration W (fun ω => F' ω α)) ⊞₂
      T • entropyFiltration W (fun ω => F ω α)) := fun α => by
    rw [hL α]
    exact (hN' _ (hHmemHF.box _ (hHmemHF.box _ (matrixInProof_8 α) _ (addMembership α)) _ (hHmemHF.box _ (matrixIdentity_5 α) _ (hMinInProof_9 α)))).1
  have mvPolynomialEqLam := spanIdentity_41 overIndep_2 hx hV hs 1
  simp only [one_smul] at mvPolynomialEqLam
  have hComputableIdentity : (lNeCard S n A (fun ω => F ω + F' ω) ⊞₂ θ • entropyFiltration W F') ⊞₂ T • entropyFiltration W F =
      boxSum Finset.univ fun α => (spanRange S n (A α) (fun ω => F ω α + F' ω α) ⊞₂ θ • entropyFiltration W (fun ω => F' ω α)) ⊞₂
        T • entropyFiltration W (fun ω => F ω α) := by
    rw [← mvPolynomialEqLam, logHeightInProof_10, hSpanIdentity_11, spanIdentity_3, spanIdentity_3]
    congr 1
    exact (coneInProof_45.spanIdentity_5 (u := fun α => spanRange S n (A α) (fun ω => F ω α + F' ω α))
      (v := fun α => θ • entropyFiltration W (fun ω => F' ω α)) (fun α _ => gMemIdeal α) (fun α _ => hMvPolynomialIsHomogeneous α)).symm
  have hComputableIdentity_2 : (lNeCard S n (fun α i μ => min (A α i μ) θ) F ⊞₂ T • entropyFiltration W F) ⊞₂
        (lNeCard S n (fun α i μ => A α i μ - θ) F' ⊞₂ θ • entropyFiltration W F') =
      boxSum Finset.univ fun α =>
        (spanRange S n (fun i μ => min (A α i μ) θ) (fun ω => F ω α) ⊞₂ T • entropyFiltration W (fun ω => F ω α)) ⊞₂
          (spanRange S n (fun i μ => A α i μ - θ) (fun ω => F' ω α) ⊞₂ θ • entropyFiltration W (fun ω => F' ω α)) := by
    rw [logHeightInProof_10, hSpanIdentity_11, spanIdentity_3, spanIdentity_3]
    simp only [lNeCard]
    rw [← hHmemHF.spanIdentity_5 (u := fun α => spanRange S n (fun i μ => min (A α i μ) θ) (fun ω => F ω α))
        (v := fun α => T • entropyFiltration W (fun ω => F ω α)) (fun α _ => matrixInProof_8 α) (fun α _ => addMembership α),
      ← hHmemHF.spanIdentity_5 (u := fun α => spanRange S n (fun i μ => A α i μ - θ) (fun ω => F' ω α))
        (v := fun α => θ • entropyFiltration W (fun ω => F' ω α)) (fun α _ => matrixIdentity_5 α) (fun α _ => hMinInProof_9 α),
      ← hHmemHF.spanIdentity_5 (fun α _ => hHmemHF.box _ (matrixInProof_8 α) _ (addMembership α)) (fun α _ => hHmemHF.box _ (matrixIdentity_5 α) _ (hMinInProof_9 α))]
  rw [hComputableIdentity, hComputableIdentity_2]
  exact spanIdentity fun α _ => hL α

end ZeroFreeHalfPlane.Cone

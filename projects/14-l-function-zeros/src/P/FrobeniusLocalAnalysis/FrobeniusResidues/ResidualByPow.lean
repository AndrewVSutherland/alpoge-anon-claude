module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.FoundationsLemmas
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.GaloisPrimeEstimates.WitnessUpdates.SubEqSubmoduleSystem
public import P.GaloisPrimeEstimates.ResidueCoordinates.AlgebraMap

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace SubMemKerIffMulLeInfTheory

def residualByPow (p : valuationSubringInProof L) (τ : L ≃ₐ[ℚ] L) : valuationSubringInProof L :=
  ⟨⟨p.1.P, p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)⟩, p.2⟩

theorem residualByPowIdentity_5 (p : valuationSubringInProof L) (τ : L ≃ₐ[ℚ] L) (a : 𝓞 L) : (residualByPow p τ).1.ι a = p.1.ι (τ • a) := rfl

theorem residualByPowEqRingHom (p : valuationSubringInProof L) (τ : L ≃ₐ[ℚ] L) :
    (residualByPow p τ).1.isPrimeIffEval = RingHom.ker (p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) := rfl

theorem cardIdentity_140 (p : valuationSubringInProof L) (τ : L ≃ₐ[ℚ] L) :
    Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Nat.card (𝓞 L ⧸ (residualByPow p τ).1.isPrimeIffEval) := by
  have hr : (residualByPow p τ).1.ι.range = p.1.ι.range := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨τ • x, rfl⟩
    · rintro ⟨x, rfl⟩
      refine ⟨τ⁻¹ • x, ?_⟩
      rw [residualByPowIdentity_5, smul_inv_smul]
  calc Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Nat.card p.1.ι.range :=
        Nat.card_congr (RingHom.quotientKerEquivRange p.1.ι).toEquiv
    _ = Nat.card (residualByPow p τ).1.ι.range := (congrArg (fun S : Subring (AlgebraicClosureZMod (residualByPow p τ).1.P) => Nat.card S) hr).symm
    _ = Nat.card (𝓞 L ⧸ (residualByPow p τ).1.isPrimeIffEval) :=
        (Nat.card_congr (RingHom.quotientKerEquivRange (residualByPow p τ).1.ι).toEquiv).symm

theorem mapIntCastMulSemiringActionNe (σ : L ≃ₐ[ℚ] L) {a : 𝓞 L} (ha : ∀ n : ℤ, a = (n : 𝓞 L) → 0 ≤ n) (n : ℤ)
    (hn : n < 0) : σ • a ≠ (n : 𝓞 L) := by
  intro h
  have hOrderOfIdentity : σ • ((n : ℤ) : 𝓞 L) = (n : 𝓞 L) := map_intCast (MulSemiringAction.toRingHom _ _ σ) n
  rw [← hOrderOfIdentity] at h
  have := ha n (MulAction.injective σ h)
  omega

theorem ringHomKerEq_2 (p : valuationSubringInProof L) {τ τ' : L ≃ₐ[ℚ] L}
    (hkerImpl : RingHom.ker (p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
      RingHom.ker (p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')))
    {a b : 𝓞 L} (h : p.1.ι (τ' • a) = p.1.ι (τ' • b)) : p.1.ι (τ • a) = p.1.ι (τ • b) := by
  have h1 : a - b ∈ RingHom.ker (p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) :=
    (RingHom.sub_mem_ker_iff (p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ'))).2 h
  rw [← hkerImpl] at h1
  exact (RingHom.sub_mem_ker_iff (p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ))).1 h1

theorem idealBound_41 (E : LocalResolutionData L) (τ : L ≃ₐ[ℚ] L) :
    (Ideal.absNorm (residualByPow E.p τ).1.isPrimeIffEval : ℝ) ≤ E.Z := by
  obtain ⟨hN, -, hfd⟩ := QuantitativeImpl.FrobeniusPrimeWitnesses.idealEqLogIdeal (residualByPow E.p τ)
  have hd : Module.finrank ℚ L = Fintype.card E.w.D := Module.finrank_eq_card_basis E.w.b
  have hP1 : (1 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast E.p.1.P.2.one_lt.le
  rw [hN]
  push_cast
  calc ((E.p.1.P : ℕ) : ℝ) ^ logIdeal_5 L (residualByPow E.p τ).1.P (residualByPow E.p τ).1.isPrimeIffEval
      ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := pow_le_pow_right₀ hP1 (hd ▸ hfd)
    _ ≤ E.Z := E.pow_le

theorem finrankCardLe (E : LocalResolutionData L) : ((E.p.1.P : ℕ) : ℝ) ≤ E.Z := by
  have hd : Module.finrank ℚ L = Fintype.card E.w.D := Module.finrank_eq_card_basis E.w.b
  have hP1 : (1 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast E.p.1.P.2.one_lt.le
  have hDPos : 1 ≤ Fintype.card E.w.D := by rw [← hd]; exact Module.finrank_pos
  calc ((E.p.1.P : ℕ) : ℝ) = ((E.p.1.P : ℕ) : ℝ) ^ 1 := (pow_one _).symm
    _ ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := pow_le_pow_right₀ hP1 hDPos
    _ ≤ E.Z := E.pow_le

theorem algebraMapBound_30 (E : LocalResolutionData L) {k : ℕ} (hk : k ≤ 10) : E.w.algebraMapInProof ^ k ≤ E.Z := by
  have hc1 : 1 ≤ E.w.algebraMapInProof := (ModelCondition.algebraMapInProof_12 E.w.algebraMapInProof_5 1).one_le
  exact le_trans (pow_le_pow_right₀ hc1 hk) E.algebraMapLeS

theorem oneBound_334 (E : LocalResolutionData L) (hE : E.SubringLamCondition 1) : 1 ≤ E.Z ∧ E.Z ≤ E.sc.T := by
  refine ⟨le_trans (by norm_num) E.hZBound, ?_⟩
  simpa using hE.2.1

theorem encEqA {D : Type} [Fintype D] (b : Module.Basis D ℤ (𝓞 L)) {c Z : ℝ} (hb : BasisOneLeCardLeHouseData b c)
    (submoduleMatrix_215 : c ^ 3 ≤ Z) {𝔞 : Ideal (𝓞 L)} (hValuationSubringBound : 𝔞 ≠ ⊥) (hN : (Ideal.absNorm 𝔞 : ℝ) ≤ Z ^ 2) (x : 𝓞 L) :
    ∃ y : 𝓞 L, y - x ∈ 𝔞 ∧ NumberField.house (y : L) ≤ Z ^ 3 := by
  obtain ⟨rep, hrep, hRepIdealBound⟩ := hb.idealBound_2 hValuationSubringBound
  have hd : Fintype.card D = Module.finrank ℚ L := by
    rw [← Module.finrank_eq_card_basis b, NumberField.RingOfIntegers.rank]
  have hd1Impl : (1 : ℝ) ≤ Fintype.card D := by
    rw [hd]; exact_mod_cast Module.finrank_pos
  have hc1 : 1 ≤ c := hb.one_le
  have hN1 : (1 : ℝ) ≤ Ideal.absNorm 𝔞 := by
    have : Ideal.absNorm 𝔞 ≠ 0 := (Ideal.absNorm_eq_zero_iff (I := 𝔞)).not.2 hValuationSubringBound
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have oneLeExpExp : (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ Z ^ 2 := by
    calc (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ (Ideal.absNorm 𝔞 : ℝ) ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le hN1
          rw [div_le_one (by linarith)]; exact hd1Impl
      _ ≤ Z ^ 2 := by rw [Real.rpow_one]; exact hN
  refine ⟨rep (Ideal.Quotient.mk 𝔞 x), Ideal.Quotient.eq.1 (hrep _), ?_⟩
  calc NumberField.house ((rep (Ideal.Quotient.mk 𝔞 x) : 𝓞 L) : L)
      ≤ c ^ 2 * univSup_2 b (rep (Ideal.Quotient.mk 𝔞 x)) := hb.numberFieldLeUnivSup _
    _ ≤ c ^ 2 * (c * Z ^ 2) := by
        gcongr
        exact (hRepIdealBound _).trans (mul_le_mul_of_nonneg_left oneLeExpExp (by linarith))
    _ = c ^ 3 * Z ^ 2 := by ring
    _ ≤ Z * Z ^ 2 := by gcongr
    _ = Z ^ 3 := by ring

end SubMemKerIffMulLeInfTheory

open SubMemKerIffMulLeInfTheory

theorem existsLocalResolutionDataRingHom : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ τ τ' : L ≃ₐ[ℚ] L,
    RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C) (c₀ v₁ : C) (ul : C → 𝓞 L),
      ul c₀ = 0 ∧ ul v₁ = 1 ∧ Nat.card (𝓞 L ⧸ RingHom.ker E.p.1.ι) = Fintype.card C ∧
      (Fintype.card C : ℝ) ≤ E.sc.T ∧ Function.Injective (fun v => E.p.1.ι (τ • ul v)) ∧
      Function.Injective (fun v => E.p.1.ι (τ' • ul v)) ∧
      (∀ v (n : ℤ), n < 0 → τ • ul v ≠ (n : 𝓞 L)) ∧ (∀ v (n : ℤ), n < 0 → τ' • ul v ≠ (n : 𝓞 L)) ∧
      ∀ v, NumberField.house (ul v : L) ≤ E.sc.T ^ 62 := by
  classical
  refine ⟨1, fun E hE τ τ' hkerImpl => ?_⟩
  have hb := ModelCondition.algebraMapInProof_12 E.w.algebraMapInProof_5 1
  obtain ⟨C, hC, c₀, ul, h0, hinj, hsurj, hcard, -, logMax_18, hneg⟩ := QuantitativeImpl.FrobeniusPrimeWitnesses.numberFieldDistinct _ hb (residualByPow E.p τ)
  obtain ⟨v₁, hv₁⟩ := hsurj 1
  rw [map_one] at hv₁
  obtain ⟨hZ1, hZT⟩ := oneBound_334 E hE
  have coefficientNormInProof : 1 ≤ E.sc.T := le_trans hZ1 hZT
  let updateInProof_21 : C → 𝓞 L := Function.update ul v₁ 1
  have hι : ∀ v, (residualByPow E.p τ).1.ι (updateInProof_21 v) = (residualByPow E.p τ).1.ι (ul v) := by
    intro v
    by_cases hvImpl : v = v₁
    · subst hvImpl
      simp only [updateInProof_21, Function.update_self, hv₁, map_one]
    · simp only [updateInProof_21, Function.update_of_ne hvImpl]
  have hc₀ : c₀ ≠ v₁ := by
    intro h
    rw [← h, h0, map_zero] at hv₁
    exact zero_ne_one hv₁
  have hinjImpl : Function.Injective (fun v => E.p.1.ι (τ • updateInProof_21 v)) := by
    intro v w hvw
    have h' : (residualByPow E.p τ).1.ι (updateInProof_21 v) = (residualByPow E.p τ).1.ι (updateInProof_21 w) := hvw
    rw [hι, hι] at h'
    exact hinj h'
  have hnn : ∀ v (n : ℤ), updateInProof_21 v = (n : 𝓞 L) → 0 ≤ n := by
    intro v n hn
    by_cases hvImpl : v = v₁
    · subst hvImpl
      simp only [updateInProof_21, Function.update_self] at hn
      have : n = 1 := by exact_mod_cast hn.symm
      omega
    · simp only [updateInProof_21, Function.update_of_ne hvImpl] at hn
      exact hneg v n hn
  have hCardIdentity_11 : (Fintype.card C : ℝ) ≤ E.Z := by
    rw [hcard]; exact idealBound_41 E τ
  refine ⟨C, hC, inferInstance, c₀, v₁, updateInProof_21, ?_, ?_, ?_, le_trans hCardIdentity_11 hZT, hinjImpl, ?_, ?_, ?_, ?_⟩
  · simp only [updateInProof_21, Function.update_of_ne hc₀, h0]
  · simp only [updateInProof_21, Function.update_self]
  · rw [cardIdentity_140 E.p τ, hcard, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  · intro v w hvw
    exact hinjImpl (ringHomKerEq_2 E.p hkerImpl hvw)
  · exact fun v n hn => mapIntCastMulSemiringActionNe τ (hnn v) n hn
  · exact fun v n hn => mapIntCastMulSemiringActionNe τ' (hnn v) n hn
  · intro v
    have hZ2 : E.Z ^ 2 ≤ E.sc.T ^ 62 :=
      le_trans (pow_le_pow_left₀ (by linarith) hZT 2) (pow_le_pow_right₀ coefficientNormInProof (by norm_num))
    by_cases hvImpl : v = v₁
    · subst hvImpl
      simp only [updateInProof_21, Function.update_self]
      have h1 : NumberField.house (((1 : 𝓞 L) : L)) = 1 := by
        simpa using NumberField.house_intCast (K := L) (1 : ℤ)
      rw [h1]
      exact one_le_pow₀ coefficientNormInProof
    · simp only [updateInProof_21, Function.update_of_ne hvImpl]
      calc NumberField.house (ul v : L) ≤ E.w.algebraMapInProof ^ 5 * ((E.p.1.P : ℕ) : ℝ) := logMax_18 v
        _ ≤ E.Z * E.Z := mul_le_mul (algebraMapBound_30 E (by norm_num)) (finrankCardLe E) (by positivity)
            (by linarith)
        _ = E.Z ^ 2 := by ring
        _ ≤ E.sc.T ^ 62 := hZ2

theorem ringHomDistinct : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ τ τ' : L ≃ₐ[ℚ] L,
    RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) ≠
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    ∃ v : 𝓞 L, E.p.1.ι (τ • v) = 0 ∧ E.p.1.ι (τ' • v) = 1 ∧ NumberField.house (v : L) ≤ E.sc.T ^ 62 := by
  refine ⟨1, fun E hE τ τ' hkerImpl => ?_⟩
  have hb := ModelCondition.algebraMapInProof_12 E.w.algebraMapInProof_5 1
  obtain ⟨hZ1, hZT⟩ := oneBound_334 E hE
  have coefficientNormInProof : 1 ≤ E.sc.T := le_trans hZ1 hZT
  have hmax : ∀ σ : L ≃ₐ[ℚ] L, (residualByPow E.p σ).1.isPrimeIffEval.IsMaximal := fun σ =>
    (ringHomKer_2 ((residualByPow E.p σ).1.P : ℕ) (residualByPow E.p σ).1.ι).1
  have hbot : ∀ σ : L ≃ₐ[ℚ] L, (residualByPow E.p σ).1.isPrimeIffEval ≠ ⊥ := by
    intro σ h
    have hmem : (((residualByPow E.p σ).1.P : ℕ) : 𝓞 L) ∈ (residualByPow E.p σ).1.isPrimeIffEval := ringHomMembership _
    rw [h, Ideal.mem_bot] at hmem
    exact (residualByPow E.p σ).1.P.2.ne_zero (by exact_mod_cast hmem)
  have hNeInProof : (residualByPow E.p τ).1.isPrimeIffEval ≠ (residualByPow E.p τ').1.isPrimeIffEval := by
    rw [residualByPowEqRingHom, residualByPowEqRingHom]; exact hkerImpl
  have htop := (hmax τ).coprime_of_ne (hmax τ') hNeInProof
  have hNumEqBy : (1 : 𝓞 L) ∈ (residualByPow E.p τ).1.isPrimeIffEval ⊔ (residualByPow E.p τ').1.isPrimeIffEval := by
    rw [htop]; exact Submodule.mem_top
  obtain ⟨a, ha, b, hb', hab⟩ := Submodule.mem_sup.1 hNumEqBy
  have hResidualByPowNeBot : (residualByPow E.p τ).1.isPrimeIffEval * (residualByPow E.p τ').1.isPrimeIffEval ≠ ⊥ := by
    rw [Ne, Ideal.mul_eq_bot, not_or]; exact ⟨hbot τ, hbot τ'⟩
  have hN : (Ideal.absNorm ((residualByPow E.p τ).1.isPrimeIffEval * (residualByPow E.p τ').1.isPrimeIffEval) : ℝ) ≤ E.Z ^ 2 := by
    rw [map_mul]; push_cast
    rw [pow_two]
    exact mul_le_mul (idealBound_41 E τ) (idealBound_41 E τ') (by positivity) (by linarith)
  obtain ⟨y, hya, hy⟩ := encEqA _ hb (algebraMapBound_30 E (by norm_num)) hResidualByPowNeBot hN a
  have hle1 : (residualByPow E.p τ).1.isPrimeIffEval * (residualByPow E.p τ').1.isPrimeIffEval ≤ (residualByPow E.p τ).1.isPrimeIffEval :=
    Ideal.mul_le_inf.trans inf_le_left
  have hle2 : (residualByPow E.p τ).1.isPrimeIffEval * (residualByPow E.p τ').1.isPrimeIffEval ≤ (residualByPow E.p τ').1.isPrimeIffEval :=
    Ideal.mul_le_inf.trans inf_le_right
  have hy1 : y - a ∈ (residualByPow E.p τ).1.isPrimeIffEval := hle1 hya
  have hy2 : y - a ∈ (residualByPow E.p τ').1.isPrimeIffEval := hle2 hya
  refine ⟨y, ?_, ?_, ?_⟩
  · have hyqImpl : y ∈ RingHom.ker (residualByPow E.p τ).1.ι := by
      have h := (residualByPow E.p τ).1.isPrimeIffEval.add_mem hy1 ha
      rwa [sub_add_cancel] at h
    rw [← residualByPowIdentity_5]
    exact RingHom.mem_ker.1 hyqImpl
  · have hb0Impl : (residualByPow E.p τ').1.ι b = 0 := RingHom.mem_ker.1 (show b ∈ RingHom.ker (residualByPow E.p τ').1.ι from hb')
    have hMaxMatrixIdentity : (residualByPow E.p τ').1.ι y = (residualByPow E.p τ').1.ι a :=
      (RingHom.sub_mem_ker_iff (residualByPow E.p τ').1.ι).1 hy2
    have hab' := congrArg (residualByPow E.p τ').1.ι hab
    rw [map_add, hb0Impl, add_zero, map_one] at hab'
    exact (residualByPowIdentity_5 E.p τ' y).symm.trans (hMaxMatrixIdentity.trans hab')
  · calc NumberField.house (y : L) ≤ E.Z ^ 3 := hy
      _ ≤ E.sc.T ^ 3 := pow_le_pow_left₀ (by linarith) hZT 3
      _ ≤ E.sc.T ^ 62 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)

end ArtinLSeries.LocalResolutionData

end

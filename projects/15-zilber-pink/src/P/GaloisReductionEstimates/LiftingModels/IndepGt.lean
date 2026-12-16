module
public import P.GaloisReductionEstimates.LiftingModels.ExpIdentityEqW
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.BasisOneLeCardLeHouseData

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.TEqIndepTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace PiSplitAtSymmApplyAddLeftTheory

theorem mapSubSubSelfEq_2 {O K : Type} [CommRing O] [CommRing K] {D : Type} [Fintype D] (b : Module.Basis D ℤ O)
    (ι : O →+* K) {q : ℕ} (hq : (q : O) ∈ RingHom.ker ι) {s t : O} (h : expIdentity_2 b q s = expIdentity_2 b q t) : ι s = ι t := by
  have h0 : expIdentity_2 b q (s - t) = 0 := by
    rw [← expIdentityIdentity_2, map_sub, expIdentityIdentity_2, expIdentityIdentity_2, h, sub_self]
  rw [idealIff] at h0
  have hle : Ideal.span {(q : O)} ≤ RingHom.ker ι := (Ideal.span_singleton_le_iff_mem _).2 hq
  have h1 := hle h0
  rwa [RingHom.mem_ker, map_sub, sub_eq_zero] at h1

theorem nDivisibility_4 {w : PairMemDomUpperData L} {c cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ) {N : ℕ} (h : K.NumberFieldCloseLogHeightSetupData N) :
    quantitativeInProof p ∣ N := by
  obtain ⟨-, ⟨⟨-, -, h3, -⟩, -⟩⟩ := K.logBound
  have hT : 1 ≤ sc.T := by rw [K.T_eq]; exact one_le_pow₀ (by linarith [K.hRealBound])
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans h3
  have logInProof_149 : (100 : ℝ) ≤ g.β * realInProof := by nlinarith [K.hRealBound]
  have hmarkedImpl : (100 : ℝ) ^ 3 ≤ (g.β * realInProof) ^ 3 := pow_le_pow_left₀ (by norm_num) logInProof_149 3
  obtain ⟨k, hk⟩ := K.hPowIdentity_2
  have hk0Impl : k ≠ 0 := by
    rintro rfl
    have := K.hRealBound_2
    rw [hk, pow_zero, Nat.cast_one] at this
    linarith
  have hDvdPowSelfIdentity : quantitativeInProof p ∣ K.Γ := hk ▸ dvd_pow_self _ hk0Impl
  exact hDvdPowSelfIdentity.trans ((dvd_pow_self _ two_ne_zero).trans h.2.1)

theorem ringHomMembership_4 {w : PairMemDomUpperData L} {c cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ) {N : ℕ} (h : K.NumberFieldCloseLogHeightSetupData N) :
    ((N : ℕ) : 𝓞 L) ∈ RingHom.ker p.1.ι := by
  obtain ⟨m, hm⟩ := nDivisibility_4 K h
  rw [hm, Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ (ringHomMembership p.1.ι)

end PiSplitAtSymmApplyAddLeftTheory

open PiSplitAtSymmApplyAddLeftTheory in
theorem indepGt_12 {c cF : ℕ} {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ) (α₀ : κ) (N : κ → ℕ)
    [∀ α, NeZero (N α)] (hCardBound_12 : ∀ α, K.NumberFieldCloseLogHeightSetupData (N α)) (Ls : ∀ α, MixedSampleSpace → expIdentity w.D (N α)) (naturalInProof_75 : ℕ) [NeZero naturalInProof_75]
    (X : MixedSampleSpace → expIdentity w.D (N α₀)) (Y : MixedSampleSpace → expIdentity w.D naturalInProof_75) (indepInProof_45 : K.NumberFieldCloseLogHeightSetupData naturalInProof_75)
    (hU : IsUniformLocal (fun o => ((fun α : {α // α ≠ α₀} => Ls α o), X o, Y o)))
    (u : 𝓞 L) (hu : p.1.ι u ≠ 0) (hsh : Ls α₀ = w.submoduleSubfieldZMod 1 X (fun o => u * w.submoduleInProof_5 1 Y o)) :
    IsUniformLocal (fun o α => Ls α o) ∧
      Indep (submoduleInProof_48 p (Ls α₀)) (fun o => (X o, fun α : {α // α ≠ α₀} => Ls α o)) := by
  set W : MixedSampleSpace → ((α : {α // α ≠ α₀}) → expIdentity w.D (N α)) := fun o α => Ls α o
  set b := w.linearIndependentMemSubmodule 1
  have hW := (indepIff.1 hU).1
  have hByIdentity_245 : IsUniformLocal (pairVariables X (pairVariables W Y)) := by
    have := ExportDependsOnTheory.submoduleIndep hU
      { toFun := fun t => (t.2.1, t.1, t.2.2), invFun := fun t => (t.2.1, t.1, t.2.2),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact this
  have hByIdentity_207 : IsUniformLocal (pairVariables Y (pairVariables X W)) := by
    have := ExportDependsOnTheory.submoduleIndep hU
      { toFun := fun t => (t.2.2, t.2.1, t.1), invFun := fun t => (t.2.2, t.2.1, t.1),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact this
  obtain ⟨hXLeExp, -, singleInProof_50⟩ := indepIff.1 hByIdentity_245
  obtain ⟨hYLePow, -, hBallMembership_6⟩ := indepIff.1 hByIdentity_207
  refine ⟨?_, ?_⟩
  ·
    obtain ⟨hValueNonneg_33, isIntegralInProof_182⟩ := Indep.mvPolynomialDvdAeval hXLeExp singleInProof_50
      (fun z => Equiv.addRight (expIdentity_2 b (N α₀) (u * lieLeNorm b z.2)))
    have hL0Impl : Ls α₀ = fun ω => (Equiv.addRight (expIdentity_2 b (N α₀) (u * lieLeNorm b (Y ω)))) (X ω) := by
      rw [hsh]; rfl
    rw [← hL0Impl] at hValueNonneg_33 isIntegralInProof_182
    have subringMembership_2 : Indep (Ls α₀) W := Indep.mono isIntegralInProof_182 (ExportDependsOnTheory.submoduleInjectiveSubmodule _) (ExportDependsOnTheory.submoduleInjective _ _)
    have hP : IsUniformLocal (pairVariables (Ls α₀) W) := indepIff.2 ⟨hValueNonneg_33, hW, subringMembership_2⟩
    have := ExportDependsOnTheory.submoduleIndep hP (Equiv.piSplitAt α₀ (fun α => expIdentity w.D (N α))).symm
    convert this using 1
    funext o α
    simp only [Equiv.piSplitAt_symm_apply]
    split_ifs with h
    · subst h; rfl
    · rfl
  ·
    set 𝔭 : Ideal (𝓞 L) := RingHom.ker p.1.ι
    have hMvPolynomialIdentity_4 : (((p.1.P : ℕ) : ℕ) : 𝓞 L) ∈ 𝔭 := ringHomMembership p.1.ι
    have hNeInProof : 𝔭 ≠ ⊥ := by
      intro h
      rw [h, Ideal.mem_bot, Nat.cast_eq_zero] at hMvPolynomialIdentity_4
      exact p.1.P.2.ne_zero hMvPolynomialIdentity_4
    haveI hprime : 𝔭.IsPrime := RingHom.ker_isPrime _
    haveI hmax : 𝔭.IsMaximal := hprime.isMaximal hNeInProof
    haveI : Fintype (𝓞 L ⧸ 𝔭) := Fintype.ofFinite _
    let ρ : 𝓞 L →+* 𝓞 L ⧸ 𝔭 := Ideal.Quotient.mk 𝔭
    have hkerImpl : ∀ {q : ℕ}, ((q : ℕ) : 𝓞 L) ∈ 𝔭 → ((q : ℕ) : 𝓞 L) ∈ RingHom.ker ρ := by
      intro q hq; rw [Ideal.mk_ker]; exact hq
    have hIndep_6 := hkerImpl (ringHomMembership_4 K indepInProof_45)
    have hIsUnitEqBy_3 : ρ u ≠ 0 := by
      intro h
      exact hu ((RingHom.mem_ker).1 (Ideal.Quotient.eq_zero_iff_mem.1 h))
    have haddImpl : ∀ y y' : expIdentity w.D naturalInProof_75, ρ u * ρ (lieLeNorm b (y + y')) = ρ u * ρ (lieLeNorm b y) + ρ u * ρ (lieLeNorm b y') := by
      intro y y'
      rw [← mul_add, ← map_add]
      congr 1
      exact mapSubSubSelfEq_2 b ρ hIndep_6 (by rw [zModIdentity_2, expIdentityIdentity, zModIdentity_2, zModIdentity_2])
    let f : expIdentity w.D naturalInProof_75 →+ 𝓞 L ⧸ 𝔭 := AddMonoidHom.mk' (fun y => ρ u * ρ (lieLeNorm b y)) haddImpl
    have hf : Function.Surjective f := by
      intro r
      obtain ⟨s, hs⟩ := (Finite.injective_iff_surjective.1 (mul_right_injective₀ hIsUnitEqBy_3)) r
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective s
      refine ⟨expIdentity_2 b naturalInProof_75 t, ?_⟩
      show ρ u * ρ (lieLeNorm b (expIdentity_2 b naturalInProof_75 t)) = r
      rw [← hs]
      show ρ u * ρ (lieLeNorm b (expIdentity_2 b naturalInProof_75 t)) = ρ u * ρ t
      rw [mapSubSubSelfEq_2 b ρ hIndep_6 (zModIdentity_2 b (expIdentity_2 b naturalInProof_75 t))]
    have squarefreeInProof_10 : IsUniformLocal (fun o => f (Y o)) := IsUniformLocal.comp hYLePow (cardEqFintypeCardCardSubtype f hf)
    have hEi : Indep (fun o => f (Y o)) (pairVariables X W) :=
      Indep.mono hBallMembership_6 (fun ω ω' h => by simp only [h]) (ExportDependsOnTheory.submoduleInjectiveSubmodule _)
    obtain ⟨-, hAlgebraicIndependentGt⟩ := Indep.mvPolynomialDvdAeval squarefreeInProof_10 hEi (fun z => Equiv.addLeft (ρ (lieLeNorm b z.1)))
    let ῑ : 𝓞 L ⧸ 𝔭 →+* AlgebraicClosureZMod p.1.P := Ideal.Quotient.lift 𝔭 p.1.ι (fun a ha => (RingHom.mem_ker).1 ha)
    have inlInr := ringHomMembership_4 K (hCardBound_12 α₀)
    have hclImpl : ∀ ω, submoduleInProof_48 p (Ls α₀) ω = ῑ ((Equiv.addLeft (ρ (lieLeNorm b (X ω)))) (f (Y ω))) := by
      intro ω
      have h1 : submoduleInProof_48 p (Ls α₀) ω = p.1.ι (lieLeNorm b (X ω + expIdentity_2 b (N α₀) (u * lieLeNorm b (Y ω)))) := by
        simp only [submoduleInProof_48, hsh]; rfl
      rw [h1, mapSubSubSelfEq_2 b p.1.ι inlInr (s := lieLeNorm b (X ω + expIdentity_2 b (N α₀) (u * lieLeNorm b (Y ω))))
        (t := lieLeNorm b (X ω) + u * lieLeNorm b (Y ω)) (by rw [zModIdentity_2, expIdentityIdentity, zModIdentity_2])]
      show _ = ῑ (ρ (lieLeNorm b (X ω)) + ρ u * ρ (lieLeNorm b (Y ω)))
      simp only [ῑ, ρ, map_add, map_mul, Ideal.Quotient.lift_mk]
    exact Indep.mono hAlgebraicIndependentGt (fun ω ω' h => by rw [hclImpl ω, hclImpl ω', h]) (ExportDependsOnTheory.submoduleInjectiveSubmodule _)

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.TEqIndepTheory

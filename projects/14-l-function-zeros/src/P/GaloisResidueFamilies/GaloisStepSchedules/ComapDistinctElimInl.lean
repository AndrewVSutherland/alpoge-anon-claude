module
public import P.GaloisPrimeEstimates.PrimeDigitElements.NeZeroElim
public import P.GaloisPrimeEstimates.PrimeDigitElements.ProjCardSubtypeLe
public import P.GaloisPrimeEstimates.PrimeDigitElements.ExpIdentityLeCard
public import P.GaloisPrimeEstimates.ModulusChanges.GaloisHuniq
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZModCondition
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
public import P.GaloisResidueFamilies.GaloisStepSchedules.AlgebraMapValuationSubringLabSize

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ArtinLSeries.ResidueInvariance.OneLeLawTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData.ZeroHomSizeLeTheory ArtinLSeries.ResidueInvariance

namespace ExtendApplyExtendTheory

theorem posGt {σ ι D : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι] [Fintype D]
    [DecidableEq D] {m : ℕ} [NeZero m] {E : MixedSampleSpace → ι → expIdentity D m} (hE : IsUniformLocal E) {f : σ → ι}
    (hf : Function.Injective f) : IsUniformLocal (fun o γ => E o (f γ)) := by
  classical
  let φ : (ι → expIdentity D m) →+ (σ → expIdentity D m) :=
    { toFun := fun x γ => x (f γ), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hφ : Function.Surjective φ := fun y =>
    ⟨Function.extend f y 0, funext fun γ => hf.extend_apply y 0 γ⟩
  have h := hE.comp (cardEqFintypeCardCardSubtype φ hφ)
  exact h

theorem addBound_225 {d N m B Q u τ : ℝ} (hd : 0 ≤ d) (hN : 0 ≤ N) (hm : 0 ≤ m) (hQ : 0 < Q) (hu : 0 < u)
    (hQLeB : Q ≤ B) (h1 : 4 * N * d * m / Q ≤ τ / 8) (h2 : 8 * N * d / u ≤ τ) :
    d * (2 * N * m / B + N / u) ≤ τ / 4 := by
  have a1 : d * (2 * N * m / B) ≤ (4 * N * d * m / Q) / 2 := by
    rw [show d * (2 * N * m / B) = 2 * N * d * m / B by ring,
      show (4 * N * d * m / Q) / 2 = 2 * N * d * m / Q by ring]
    exact div_le_div_of_nonneg_left (by positivity) hQ hQLeB
  have a2 : d * (N / u) = (8 * N * d / u) / 8 := by ring
  have h0 : 0 ≤ 8 * N * d / u := by positivity
  rw [mul_add]
  linarith

theorem sqrtBound_15 {d N m B Q u τ : ℝ} (hd : 0 ≤ d) (hN : 1 ≤ N) (hm : 0 ≤ m) (hQ : 0 < Q) (hu : 0 < u)
    (hQLeB : Q ≤ B) (h1 : 4 * N * d * m / Q ≤ τ / 8) (h2 : 8 * N * d / u ≤ τ) :
    d * (2 * N * m / B + 2 * m / Q + N / u) ≤ τ / 4 := by
  have a1 : d * (2 * N * m / B) ≤ (4 * N * d * m / Q) / 2 := by
    rw [show d * (2 * N * m / B) = 2 * N * d * m / B by ring,
      show (4 * N * d * m / Q) / 2 = 2 * N * d * m / Q by ring]
    exact div_le_div_of_nonneg_left (by positivity) hQ hQLeB
  have a3 : d * (2 * m / Q) ≤ (4 * N * d * m / Q) / 2 := by
    rw [show d * (2 * m / Q) = 2 * d * m / Q by ring,
      show (4 * N * d * m / Q) / 2 = 2 * N * d * m / Q by ring]
    apply div_le_div_of_nonneg_right _ hQ.le
    have : 0 ≤ d * m := mul_nonneg hd hm
    nlinarith
  have a2 : d * (N / u) = (8 * N * d / u) / 8 := by ring
  have h0 : 0 ≤ 8 * N * d / u := by have : (0 : ℝ) ≤ N := by linarith
                                    positivity
  rw [mul_add, mul_add]
  linarith

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : BasisPrimesNeZeroData b c)

theorem oneLePowLawLe : (G.MatrixTraceCondition : ℝ) ≤ G.B₀ := by
  have h1 : (1 : ℝ) ≤ c ^ 4 := one_le_pow₀ G.law.one_le
  have h2 : (1 : ℝ) ≤ G.realInProof_12 := G.hOneLeReal
  have hq : (0 : ℝ) ≤ G.MatrixTraceCondition := Nat.cast_nonneg _
  calc (G.MatrixTraceCondition : ℝ) = 1 * 1 * G.MatrixTraceCondition := by ring
    _ ≤ c ^ 4 * G.realInProof_12 * G.MatrixTraceCondition := by gcongr
    _ ≤ G.B₀ := G.hRealBound_3

def comapDistinctElimInl {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) : Fin (G.n + 1) :=
  ⟨comapDistinct G k γ, by
    rcases γ with a | j
    · have := a.2
      simp only [comapDistinct, Sum.elim_inl]
      omega
    · have := j.2
      simp only [comapDistinct, Sum.elim_inr]
      omega⟩

theorem injectiveInProof_72 {k : ℕ} (hk : k < G.n) : Function.Injective (comapDistinctElimInl G hk) := by
  intro γ γ' h
  have h' : comapDistinct G k γ = comapDistinct G k γ' := congrArg Fin.val h
  rcases γ with a | j <;> rcases γ' with a' | j'
  · simp only [comapDistinct, Sum.elim_inl] at h'
    exact congrArg Sum.inl (Fin.ext h')
  · have := a.2
    simp only [comapDistinct, Sum.elim_inl, Sum.elim_inr] at h'
    omega
  · have := a'.2
    simp only [comapDistinct, Sum.elim_inl, Sum.elim_inr] at h'
    omega
  · simp only [comapDistinct, Sum.elim_inr] at h'
    exact congrArg Sum.inr (Fin.ext (by omega))

theorem addNeK {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) : ((comapDistinctElimInl G hk γ : Fin (G.n + 1)) : ℕ) ≠ k := by
  rcases γ with a | j
  · have := a.2
    simp only [comapDistinctElimInl, comapDistinct, Sum.elim_inl]
    omega
  · simp only [comapDistinctElimInl, comapDistinct, Sum.elim_inr]
    omega

end ExtendApplyExtendTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L} {G : BasisPrimesNeZeroData (w.linearIndependentMemSubmodule 1) w.algebraMapInProof}
  {c : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {p₀ : valuationSubringInProof L} {lab : ℕ → (L ≃ₐ[ℚ] L)}

theorem zModGt_18 (hF : AlgebraMapValuationSubringLabSize w G c sc g p₀ lab) {k : ℕ} (hk : k < G.n) {P : Nat.Primes}
    (hP : P ∈ sc.ω.S) :
    ∃ E : (Fin k ⊕ Fin (G.n - k)) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n),
      w.ScCondition P sc.n (sc.τ / 4) E (fun γ => w.submoduleInProof_5 1 (submoduleZMod_28 G k γ)) := by
  classical
  have hP' : P ∈ w.submoduleAddSubmonoid := hF.logBound.2.2.1.2.1 hP
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E₀, distInProof_12, hpr⟩ := G.expIdentityLeCard hk.le ((P : ℕ) ^ sc.n)
  have hU := ExtendApplyExtendTheory.posGt distInProof_12 (ExtendApplyExtendTheory.injectiveInProof_72 G hk)
  have hlab := zModGt_11 (w.valuationCondition P hP') (w.primesZMod P hP' sc.n) (w.linearIndependentMemSubmodule 1) hU
  refine ⟨fun p o => euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) (zMod_58 (w.primesZMod P hP' sc.n)) (E₀ o (ExtendApplyExtendTheory.comapDistinctElimInl G hk p.1)) p.2,
    ?_, ?_⟩
  · convert hlab
  · intro α τ'
    refine le_trans (ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun o ho => ⟨ExtendApplyExtendTheory.comapDistinctElimInl G hk α, ExtendApplyExtendTheory.addNeK G hk α, fun heq => ho ?_⟩)
      (le_trans hpr ?_)
    · have hQLeB := ExtendApplyExtendTheory.oneLePowLawLe G
      have h1 : 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) / (G.MatrixTraceCondition : ℝ) ≤
          sc.τ / 8 := by
        rw [show ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) = ((P : ℕ) : ℝ) ^ sc.n from Nat.cast_pow _ _]
        exact hF.expIdentityBound P hP
      have h2 := hF.hCardBound_4
      have hQ : (0 : ℝ) < G.MatrixTraceCondition := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have hu : (0 : ℝ) < G.u := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      exact ExtendApplyExtendTheory.addBound_225 (by positivity) (by positivity) (by positivity) hQ hu hQLeB h1 h2
    · have hiv : w.submoduleInProof_5 1 (submoduleZMod_28 G k α) o = G.submoduleInProof_84 k (comapDistinct G k α) o := congrFun (submoduleIdentity_17 G hk α) o
      show euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) (zMod_58 (w.primesZMod P hP' sc.n)) (E₀ o (ExtendApplyExtendTheory.comapDistinctElimInl G hk α)) τ' =
        w.fractionRingAlgebraMap P sc.n (τ' • w.submoduleInProof_5 1 (submoduleZMod_28 G k α) o)
      rw [heq, expIdentityIdentity_3, zModIdentity_36, hiv]
      simp only [PairMemDomUpperData.fractionRingAlgebraMap, dif_pos hP']
      rfl

theorem zModGt_16 (hF : AlgebraMapValuationSubringLabSize w G c sc g p₀ lab) {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ}
    (hk : k < G.n) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    ∃ E : (Fin k ⊕ Fin (G.n - k)) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n),
      w.ScCondition P sc.n (sc.τ / 4) E (fun γ => w.submoduleInProof_5 1 (submoduleZMod_32 G c₀ k γ)) := by
  classical
  have hP' : P ∈ w.submoduleAddSubmonoid := hF.logBound.2.2.1.2.1 hP
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E₀, distInProof_12, hpr⟩ := G.expIdentityLeCard_2 hc hk.le ((P : ℕ) ^ sc.n)
  have hU := ExtendApplyExtendTheory.posGt distInProof_12 (ExtendApplyExtendTheory.injectiveInProof_72 G hk)
  have hlab := zModGt_11 (w.valuationCondition P hP') (w.primesZMod P hP' sc.n) (w.linearIndependentMemSubmodule 1) hU
  refine ⟨fun p o => euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) (zMod_58 (w.primesZMod P hP' sc.n)) (E₀ o (ExtendApplyExtendTheory.comapDistinctElimInl G hk p.1)) p.2,
    ?_, ?_⟩
  · convert hlab
  · intro α τ'
    refine le_trans (ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun o ho => ⟨ExtendApplyExtendTheory.comapDistinctElimInl G hk α, ExtendApplyExtendTheory.addNeK G hk α, fun heq => ho ?_⟩)
      (le_trans hpr ?_)
    · have hQLeB := ExtendApplyExtendTheory.oneLePowLawLe G
      have h1 : 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) / (G.MatrixTraceCondition : ℝ) ≤
          sc.τ / 8 := by
        rw [show ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) = ((P : ℕ) : ℝ) ^ sc.n from Nat.cast_pow _ _]
        exact hF.expIdentityBound P hP
      have h2 := hF.hCardBound_4
      have hQ : (0 : ℝ) < G.MatrixTraceCondition := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have hu : (0 : ℝ) < G.u := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have hN : (1 : ℝ) ≤ (G.n : ℝ) + 1 := by linarith [(Nat.cast_nonneg G.n : (0 : ℝ) ≤ G.n)]
      exact ExtendApplyExtendTheory.sqrtBound_15 (by positivity) hN (by positivity) hQ hu hQLeB h1 h2
    · have hiv : w.submoduleInProof_5 1 (submoduleZMod_32 G c₀ k α) o = G.submoduleInProof_97 c₀ k (comapDistinct G k α) o :=
        congrFun (submoduleIdentity_16 G hc hk α) o
      show euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) (zMod_58 (w.primesZMod P hP' sc.n)) (E₀ o (ExtendApplyExtendTheory.comapDistinctElimInl G hk α)) τ' =
        w.fractionRingAlgebraMap P sc.n (τ' • w.submoduleInProof_5 1 (submoduleZMod_32 G c₀ k α) o)
      rw [heq, expIdentityIdentity_3, zModIdentity_36, hiv]
      simp only [PairMemDomUpperData.fractionRingAlgebraMap, dif_pos hP']
      rfl

end ArtinLSeries.ResidueInvariance.OneLeLawTheory

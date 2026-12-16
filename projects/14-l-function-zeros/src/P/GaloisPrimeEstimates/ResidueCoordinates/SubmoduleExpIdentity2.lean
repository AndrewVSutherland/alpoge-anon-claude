module

public import P.GaloisPrimeEstimates.ResidueCoordinates.IntegralEqSum
public import P.GaloisPrimeEstimates.ResidueCoordinates.ExpIdentity2
public import P.GaloisPrimeEstimates.ResidueCoordinates.ModAddDivAddRight

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ArtinLSeries.CoeAddRightZifyTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : BasisPrimesNeZeroData b c)

def expIdentity_23 (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)] (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') :
    expIdentity D ((G.q₀ : ℕ) ^ G.n) × expIdentity D M' ≃ expIdentity D (G.M 0) :=
  RingEquivCongrModEqOfLtTheory.expIdentity_43 _ _ _ hM.symm

def submoduleExpIdentity_28 (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)] (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') :
    MixedSampleSpace → expIdentity D ((G.q₀ : ℕ) ^ G.n) :=
  fun ω => ((expIdentity_23 G M' hM).symm (BasisLamTheory.top G 0 ω)).1

def submoduleExpIdentity_27 (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)] (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (j : ℕ) :
    MixedSampleSpace → expIdentity D M' :=
  fun ω => ((expIdentity_23 G M' hM).symm (BasisLamTheory.top G j ω)).2

namespace CoeAddRightZifyTheory_2

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : BasisPrimesNeZeroData b c)

theorem topEqExpIdentity_2 (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)]
    (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (j : ℕ) (ω : MixedSampleSpace) :
    BasisLamTheory.top G j ω = expIdentity_23 G M' hM (eCImpl G (fun k => G.X k ω),
      mvPolynomialBound G M' (fun k => G.X k ω) + elimInr_13 G M' (G.unpairPair j ω) (G.ZcImpl j ω)) := by
  funext d
  rw [topEqRange G hπ, expIdentity_23, RingEquivCongrModEqOfLtTheory.expIdentityEqZMod]
  simp only [eCImpl, mvPolynomialBound, elimInr_13, Pi.add_apply, ← Nat.cast_add, ZMod.val_natCast]
  obtain ⟨w, starInProof_8⟩ : ∃ w, w = rangeInProof_47 G (fun k => G.X k ω) d / (G.q₀ : ℕ) ^ G.n +
      (mulSumProdUnivTwo G * (G.unpairPair j ω d).val + (G.q₀ : ℕ) ^ mvPolynomialInProof_5 G * (G.ZcImpl j ω d).val) := ⟨_, rfl⟩
  rw [← starInProof_8]
  have hL := Nat.mod_add_div (rangeInProof_47 G (fun k => G.X k ω) d) ((G.q₀ : ℕ) ^ G.n)
  have hw := Nat.mod_add_div w M'
  have key : rangeInProof_47 G (fun k => G.X k ω) d + (G.q₀ : ℕ) ^ G.n * mulSumProdUnivTwo G * (G.unpairPair j ω d).val + G.S * (G.ZcImpl j ω d).val =
      rangeInProof_47 G (fun k => G.X k ω) d % (G.q₀ : ℕ) ^ G.n + (G.q₀ : ℕ) ^ G.n * (w % M') + G.M 0 * (w / M') := by
    rw [hM, matrixIdentity_178]
    zify at hL hw starInProof_8 ⊢
    linear_combination -hL - ((G.q₀ : ℕ) : ℤ) ^ G.n * hw - ((G.q₀ : ℕ) : ℤ) ^ G.n * starInProof_8
  rw [key, Nat.cast_add _ (G.M 0 * (w / M')), Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]

theorem unfoldEquivGt (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)]
    (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (ω : MixedSampleSpace) : submoduleExpIdentity_28 G M' hM ω = eCImpl G (fun k => G.X k ω) := by
  unfold submoduleExpIdentity_28
  rw [topEqExpIdentity_2 G hπ M' hM 0 ω, Equiv.symm_apply_apply]

theorem elimInrIdentity_17 (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)]
    (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (j : ℕ) (ω : MixedSampleSpace) :
    submoduleExpIdentity_27 G M' hM j ω = mvPolynomialBound G M' (fun k => G.X k ω) + elimInr_13 G M' (G.unpairPair j ω) (G.ZcImpl j ω) := by
  unfold submoduleExpIdentity_27
  rw [topEqExpIdentity_2 G hπ M' hM j ω, Equiv.symm_apply_apply]

end CoeAddRightZifyTheory_2

theorem finrankBoundKey (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (hN : G.N = 2) (hn : 0 < G.n)
    (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)] (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') :
    IsUniformLocal (fun ω => (submoduleExpIdentity_28 G M' hM ω, submoduleExpIdentity_27 G M' hM 0 ω, submoduleExpIdentity_27 G M' hM 1 ω,
      fun k : {k : Fin G.n // 1 ≤ k.1} => G.X k.1 ω)) := by
  classical
  have hM' := CoeAddRightZifyTheory_2.mvPolynomialIdentity_221 G hM
  have h1 := (indepIff (E := fun ω (k : Fin G.n) => G.X k ω)
    (E' := fun ω => (G.Z ω, G.R ω, fun i : Fin G.N => (G.unpairPair i ω, G.ZcImpl i ω)))).mp G.valuationIdentity_2
  have h2 := (indepIff (E := G.Z)
    (E' := fun ω => (G.R ω, fun i : Fin G.N => (G.unpairPair i ω, G.ZcImpl i ω)))).mp h1.2.1
  have h3 := (indepIff (E := G.R) (E' := fun ω (i : Fin G.N) => (G.unpairPair i ω, G.ZcImpl i ω))).mp h2.2.1
  have inlInr : 0 < G.N := by omega
  have hN1 : 1 < G.N := by omega
  let inrEqB : (Fin G.N → expIdentity D G.MatrixTraceCondition × expIdentity D G.B₀) → (expIdentity D G.MatrixTraceCondition × expIdentity D G.B₀) × (expIdentity D G.MatrixTraceCondition × expIdentity D G.B₀) :=
    fun f => (f ⟨0, inlInr⟩, f ⟨1, hN1⟩)
  have hbij : Function.Bijective inrEqB := by
    constructor
    · intro f g hfg
      funext i
      obtain ⟨v, hvImpl⟩ := i
      have hv' : v = 0 ∨ v = 1 := by omega
      rcases hv' with rfl | rfl
      · exact congrArg Prod.fst hfg
      · exact congrArg Prod.snd hfg
    · intro q
      refine ⟨fun i => if i.1 = 0 then q.1 else q.2, ?_⟩
      simp [inrEqB]
  have hcp : IsUniformLocal (pairVariables (fun ω => (G.unpairPair 0 ω, G.ZcImpl 0 ω)) (fun ω => (G.unpairPair 1 ω, G.ZcImpl 1 ω))) :=
    ExportDependsOnTheory.submoduleIndep h3.2.1 (Equiv.ofBijective inrEqB hbij)
  obtain ⟨hc0, hc1, symbolInProof_7⟩ := indepIff.mp hcp
  have hV0 := CoeAddRightZifyTheory_2.elimInrGt_3 G hn hM'.symm (R := G.unpairPair 0) (Z := G.ZcImpl 0) hc0
  have hV1 := CoeAddRightZifyTheory_2.elimInrGt_3 G hn hM'.symm (R := G.unpairPair 1) (Z := G.ZcImpl 1) hc1
  have hIndepGtElimInr : Indep (fun ω => CoeAddRightZifyTheory_2.elimInr_13 G M' (G.unpairPair 0 ω) (G.ZcImpl 0 ω))
      (fun ω => CoeAddRightZifyTheory_2.elimInr_13 G M' (G.unpairPair 1 ω) (G.ZcImpl 1 ω)) :=
    symbolInProof_7.mono (fun ω ω' e => by obtain ⟨singleIdentity, evalIdentity⟩ := Prod.mk.inj e; simp only [singleIdentity, evalIdentity])
      (fun ω ω' e => by obtain ⟨singleIdentity, evalIdentity⟩ := Prod.mk.inj e; simp only [singleIdentity, evalIdentity])
  have hVV := indepIff.mpr ⟨hV0, hV1, hIndepGtElimInr⟩
  have indepInProof_41 : Indep (fun ω (k : Fin G.n) => G.X k ω) (pairVariables (fun ω => CoeAddRightZifyTheory_2.elimInr_13 G M' (G.unpairPair 0 ω) (G.ZcImpl 0 ω))
      (fun ω => CoeAddRightZifyTheory_2.elimInr_13 G M' (G.unpairPair 1 ω) (G.ZcImpl 1 ω))) :=
    h1.2.2.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule _) (fun ω ω' e => by
      have e3Impl := congrArg (fun p => p.2.2) e
      have singleIdentity := congrFun e3Impl ⟨0, inlInr⟩
      have evalIdentity := congrFun e3Impl ⟨1, hN1⟩
      obtain ⟨hSwapApplyDef_2, hSingleIdentityIdentity⟩ := Prod.mk.inj singleIdentity
      obtain ⟨matrixInj, hBEqFieldSimp⟩ := Prod.mk.inj evalIdentity
      simp only at hSwapApplyDef_2 hSingleIdentityIdentity matrixInj hBEqFieldSimp
      simp only [pairVariables, hSwapApplyDef_2, hSingleIdentityIdentity, matrixInj, hBEqFieldSimp])
  let cF : (∀ k : Fin G.n, expIdentity D (G.submoduleInProof_18 k)) → expIdentity D M' :=
    fun x d => ((CoeAddRightZifyTheory_2.periodPairDerivWeierstrassP_2 G x d / (G.q₀ : ℕ) ^ G.n : ℕ) : ZMod M')
  have hsh := Indep.mvPolynomialDvdAeval hVV indepInProof_41.symm fun x => Equiv.addRight (cF x, cF x)
  have hAevalIdentity_7 : IsUniformLocal (fun ω => CoeAddRightZifyTheory_2.boundedLatticeHomSub_2 G (fun k : Fin G.n => G.X k ω)) :=
    h1.1.comp (cardEqFintypeCardCardSubtype _ (CoeAddRightZifyTheory_2.surjectiveInProof_31 G hn))
  have hind := hsh.2.symm.mono (Y := fun ω => CoeAddRightZifyTheory_2.boundedLatticeHomSub_2 G (fun k : Fin G.n => G.X k ω))
    (fun ω ω' e => congrArg (CoeAddRightZifyTheory_2.boundedLatticeHomSub_2 G) e) (ExportDependsOnTheory.submoduleInjectiveSubmodule _)
  have hP := indepIff.mpr ⟨hAevalIdentity_7, hsh.1, hind⟩
  let expIdentitySubmodule_8 : (expIdentity D ((G.q₀ : ℕ) ^ G.n) × (∀ k : {k : Fin G.n // 1 ≤ k.1}, expIdentity D (G.submoduleInProof_18 k.1))) ×
      (expIdentity D M' × expIdentity D M') ≃ expIdentity D ((G.q₀ : ℕ) ^ G.n) × expIdentity D M' × expIdentity D M' ×
        (∀ k : {k : Fin G.n // 1 ≤ k.1}, expIdentity D (G.submoduleInProof_18 k.1)) :=
    { toFun := fun q => (q.1.1, q.2.1, q.2.2, q.1.2)
      invFun := fun q => ((q.1, q.2.2.2), (q.2.1, q.2.2.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hU := ExportDependsOnTheory.submoduleIndep hP expIdentitySubmodule_8
  have heq : (fun ω => (submoduleExpIdentity_28 G M' hM ω, submoduleExpIdentity_27 G M' hM 0 ω, submoduleExpIdentity_27 G M' hM 1 ω,
      fun k : {k : Fin G.n // 1 ≤ k.1} => G.X k.1 ω)) = fun ω => expIdentitySubmodule_8 (pairVariables
        (fun ω => CoeAddRightZifyTheory_2.boundedLatticeHomSub_2 G (fun k : Fin G.n => G.X k ω))
        (fun ω => (Equiv.addRight (cF fun k : Fin G.n => G.X k ω, cF fun k : Fin G.n => G.X k ω))
          ((pairVariables (fun ω => CoeAddRightZifyTheory_2.elimInr_13 G M' (G.unpairPair 0 ω) (G.ZcImpl 0 ω))
            (fun ω => CoeAddRightZifyTheory_2.elimInr_13 G M' (G.unpairPair 1 ω) (G.ZcImpl 1 ω))) ω)) ω) := by
    funext ω
    have hc : CoeAddRightZifyTheory_2.mvPolynomialBound G M' (fun k => G.X k ω) = cF fun k : Fin G.n => G.X k ω := by
      funext d
      simp only [CoeAddRightZifyTheory_2.mvPolynomialBound, cF, CoeAddRightZifyTheory_2.rangeIdentity_123]
    have he : CoeAddRightZifyTheory_2.eCImpl G (fun k => G.X k ω) = (CoeAddRightZifyTheory_2.boundedLatticeHomSub_2 G fun k : Fin G.n => G.X k ω).1 := by
      funext d
      simp only [CoeAddRightZifyTheory_2.eCImpl, CoeAddRightZifyTheory_2.rangeIdentity_123]
      rfl
    rw [CoeAddRightZifyTheory_2.unfoldEquivGt G hπ M' hM, CoeAddRightZifyTheory_2.elimInrIdentity_17 G hπ M' hM, CoeAddRightZifyTheory_2.elimInrIdentity_17 G hπ M' hM, hc, he]
    simp only [expIdentitySubmodule_8, Equiv.coe_fn_mk, pairVariables, Equiv.coe_addRight, Prod.mk_add_mk, add_comm]
    rfl
  rw [heq]
  exact hU

end ArtinLSeries.CoeAddRightZifyTheory

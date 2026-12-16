module
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.IsoToF
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.ResSubBound
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.NonemptyOfIsPushforward
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.ResResSub2
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubCarrier

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) (p : valuationSubringInProof L)
  {u u' : ∀ (κ : Type) [Fintype κ], (h.A.pl p.1.P).T.Sub (κ × h.D)} {f : ℕ}
  (logIdeal_4 : ClosedBasisPrimesIsoData (h.A.pl p.1.P).T h.ω p.1.P p.1.isPrimeIffEval u f)

theorem resResSub_4 {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) :
    FiniteMassSubmoduleSystem.rank (M := (h.A.res p.1.P).M) (h.resSub p.1.ι S) = FiniteMassSubmoduleSystem.rank S := by
  haveI : p.1.isPrimeIffEval.IsPrime := RingHom.ker_isPrime p.1.ι
  obtain ⟨d⟩ := PrimesIdealIsPrimeExtData.nonempty_of_isPushforward h p.2 p.1.isPrimeIffEval (ringHomMembership p.1.ι)
  have e1 := CardEqOneIffUniqueSubsingletonIffTheory.resResSub h p d.logIdeal_4 d.ε d.hε d.hSubMemPow d.hε0 d.hu d.hu' d.hcard
    (1 : Matrix κ κ (𝓞 L)) S
  rw [Matrix.map_one _ (map_zero _) (map_one _), SubmoduleSystem.Sub.matrixEqS, SubmoduleSystem.Sub.matrixEqS,
    OrderIso.apply_symm_apply] at e1
  rw [e1]
  exact (h.logIdealIdentity_4 p d.logIdeal_4 d.ε d.hε d.hSubMemPow d.hε0 d.hu d.hu' d.hcard S).2

theorem resResSub_3 (ε : ℕ → 𝓞 L) (hε : IdealSpanCondition_2 p.1.P ε) (hSubMemPow : ∀ N : ℕ, ε N - 1 ∈ p.1.isPrimeIffEval ^ N)
    (hε0 : ∀ (N : ℕ) (idealInProof_68 : Ideal (𝓞 L)), idealInProof_68.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ idealInProof_68 → idealInProof_68 ≠ p.1.isPrimeIffEval →
      ε N ∈ idealInProof_68 ^ N)
    (hu : SubCondition (h.A.pl p.1.P).T h.ω ε u) (hu' : SubCondition (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.isPrimeIffEval) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    FiniteMassSubmoduleSystem.rank (M := (h.A.res p.1.P).M) ((h.resSub p.1.ι S).map (t.map p.1.ι)) =
      logIdeal_4.T'.localRank (logIdeal_4.iso κ' (((logIdeal_4.iso κ).symm (h.logIdealSub p logIdeal_4 S)).map t)) := by
  exact CardEqOneIffUniqueSubsingletonIffTheory.resResSub h p logIdeal_4 ε hε hSubMemPow hε0 hu hu' hcard t S

theorem resLeLogIdeal (ε : ℕ → 𝓞 L) (hε : IdealSpanCondition_2 p.1.P ε) (hSubMemPow : ∀ N : ℕ, ε N - 1 ∈ p.1.isPrimeIffEval ^ N)
    (hε0 : ∀ (N : ℕ) (idealInProof_68 : Ideal (𝓞 L)), idealInProof_68.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ idealInProof_68 → idealInProof_68 ≠ p.1.isPrimeIffEval →
      ε N ∈ idealInProof_68 ^ N)
    (hu : SubCondition (h.A.pl p.1.P).T h.ω ε u) (hu' : SubCondition (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.isPrimeIffEval) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    (h.A.res p.1.P).M.rel (h.resSub p.1.ι (S.map (toF t))) ((h.resSub p.1.ι S).map (t.map p.1.ι)) ≤
      logIdeal_4.T'.rel (h.logIdealSub p logIdeal_4 (S.map (toF t))) (logIdeal_4.iso κ' (((logIdeal_4.iso κ).symm (h.logIdealSub p logIdeal_4 S)).map t)) := by
  set Y := h.resSub p.1.ι (S.map (toF t)) with hAlgebraMapEqAeval
  set Z := (h.resSub p.1.ι S).map (t.map p.1.ι) with spaceInProof_38
  set B' := h.logIdealSub p logIdeal_4 (S.map (toF t)) with hB'
  set X := logIdeal_4.iso κ' (((logIdeal_4.iso κ).symm (h.logIdealSub p logIdeal_4 S)).map t) with hAlgebraMapEqEval
  have hZY : Z ≤ Y := h.resSubBound_3 p.1.ι p.2 t S
  have haddImpl := (h.A.res p.1.P).M.rel_add (bot_le : (⊥ : (h.A.res p.1.P).M.toSubmoduleSystem.Sub κ') ≤ Z) hZY
  have hResNeRelDistinct : (h.A.res p.1.P).M.rel Y Z ≠ ⊤ := FiniteMassSubmoduleSystem.relDistinct Y Z
  have hSubsetIdentity : (h.A.res p.1.P).M.rel Z ⊥ ≠ ⊤ := FiniteMassSubmoduleSystem.relDistinct Z ⊥
  have hResIdentity_3 : FiniteMassSubmoduleSystem.rank (M := (h.A.res p.1.P).M) Y = ((h.A.res p.1.P).M.rel Y Z).toReal +
      FiniteMassSubmoduleSystem.rank (M := (h.A.res p.1.P).M) Z := by
    change ((h.A.res p.1.P).M.rel Y ⊥).toReal = _ + ((h.A.res p.1.P).M.rel Z ⊥).toReal
    rw [haddImpl, ENNReal.toReal_add hResNeRelDistinct hSubsetIdentity]
  have hY : FiniteMassSubmoduleSystem.rank (M := (h.A.res p.1.P).M) Y = logIdeal_4.T'.localRank B' := by
    rw [hAlgebraMapEqAeval, h.resResSub_4 p (S.map (toF t))]
    exact (h.logIdealIdentity_4 p logIdeal_4 ε hε hSubMemPow hε0 hu hu' hcard (S.map (toF t))).2.symm
  have hZImpl : FiniteMassSubmoduleSystem.rank (M := (h.A.res p.1.P).M) Z = logIdeal_4.T'.localRank X :=
    CardEqOneIffUniqueSubsingletonIffTheory.resResSub h p logIdeal_4 ε hε hSubMemPow hε0 hu hu' hcard t S
  have hXC : X ∈ logIdeal_4.T'.C κ' := logIdeal_4.matrixInProof_159 t _ (h.logIdealIdentity_4 p logIdeal_4 ε hε hSubMemPow hε0 hu hu' hcard S).1.1
  have hcf : logIdeal_4.T'.rel X (logIdeal_4.T'.scale 1 (logIdeal_4.T'.o.pow κ')) ≠ ⊤ := InfAssocFromRowsTheory.relDistinct_2 hXC 1
  have htriImpl := MeasuredSubmoduleSystem.relBound_2 _ B' X (logIdeal_4.T'.scale 1 (logIdeal_4.T'.o.pow κ'))
  by_cases hb : logIdeal_4.T'.rel B' X = ⊤
  · rw [hb]; exact le_top
  rw [← ENNReal.toReal_le_toReal hResNeRelDistinct hb]
  have h1 : logIdeal_4.T'.localRank B' ≤ (logIdeal_4.T'.rel B' X).toReal + logIdeal_4.T'.localRank X := by
    unfold ClosedSubmoduleSystem.localRank
    rw [← ENNReal.toReal_add hb hcf]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hb, hcf⟩) htriImpl
  linarith

theorem letIInProof_10 {P : Nat.Primes} (ι : 𝓞 L →+* AlgebraicClosureZMod P) {κ : Type} [Fintype κ] (i₁ i₂ : DecidableEq κ)
    (S : h.W.M.Sub κ) : (letI := i₁; h.resSub ι S) = (letI := i₂; h.resSub ι S) := by
  cases Subsingleton.elim i₁ i₂
  rfl

def huHcard (ε : ℕ → 𝓞 L) (hε : IdealSpanCondition_2 p.1.P ε) (hSubMemPow : ∀ N : ℕ, ε N - 1 ∈ p.1.isPrimeIffEval ^ N)
    (hε0 : ∀ (N : ℕ) (idealInProof_68 : Ideal (𝓞 L)), idealInProof_68.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ idealInProof_68 → idealInProof_68 ≠ p.1.isPrimeIffEval →
      ε N ∈ idealInProof_68 ^ N)
    (hu : SubCondition (h.A.pl p.1.P).T h.ω ε u) (hu' : SubCondition (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.isPrimeIffEval) = (p.1.P : ℕ) ^ f) : DepSubalgebraEndDegreeDepData (h.coneInProof_2 p logIdeal_4 ε hε hSubMemPow hε0 hu hu' hcard) p.1.ι (h.A.res p.1.P).M where
  ker := rfl
  hOneIdentity_5 := (h.A.res p.1.P).mass
  red {κ} _ := by
    classical
    exact ⟨h.resSub p.1.ι, fun _ _ hS => h.resSubBound p.1.ι hS⟩
  finrankBoundPolynomialIdentity S := by
    classical
    exact h.resResSub_4 p S
  redEqTop := (h.letIInProof_10 p.1.ι _ _ ⊤).trans (h.resSubEqTop p.1.ι)
  polynomialIdentityIdentity_3 S S' := by
    classical
    exact (h.letIInProof_10 p.1.ι _ _ _).trans (h.resSubIdentity p.1.ι p.2 S S')
  polynomialIdentityBound t S := by
    classical
    exact h.resSubBound_3 p.1.ι p.2 t S
  matrixSub_3 t S := by
    classical
    exact h.resLeLogIdeal p logIdeal_4 ε hε hSubMemPow hε0 hu hu' hcard t S
  matrixSub_9 t S := by
    classical
    exact h.resResSub_3 p logIdeal_4 ε hε hSubMemPow hε0 hu hu' hcard t S

end Ext

end ZeroFreeHalfPlane.Field

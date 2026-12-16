module
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.IsoToF
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.ResResSub
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.ResSubBound
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.SurjectiveEqIdeal
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.ResRed
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.FilterEqMul
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.GrpOverEqLogIdeal

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroFreeHalfPlane.Field.CardEqOneIffUniqueSubsingletonIffTheory
open ArithmeticProofFramework ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) (p : valuationSubringInProof L)
  {u u' : ∀ (κ : Type) [Fintype κ], (h.A.pl p.1.P).T.Sub (κ × h.D)} {f : ℕ}
  (logIdeal_4 : ClosedBasisPrimesIsoData (h.A.pl p.1.P).T h.ω p.1.P p.1.isPrimeIffEval u f)

theorem resResSub (ε : ℕ → 𝓞 L) (hε : IdealSpanCondition_2 p.1.P ε) (hSubMemPow : ∀ N : ℕ, ε N - 1 ∈ p.1.isPrimeIffEval ^ N)
    (hε0 : ∀ (N : ℕ) (idealInProof_68 : Ideal (𝓞 L)), idealInProof_68.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ idealInProof_68 → idealInProof_68 ≠ p.1.isPrimeIffEval →
      ε N ∈ idealInProof_68 ^ N)
    (hu : SubCondition (h.A.pl p.1.P).T h.ω ε u) (hu' : SubCondition (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.isPrimeIffEval) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    FiniteMassSubmoduleSystem.rank (M := (h.A.res p.1.P).M) ((h.resSub p.1.ι S).map (t.map p.1.ι)) =
      logIdeal_4.T'.localRank (logIdeal_4.iso κ' (((logIdeal_4.iso κ).symm (h.logIdealSub p logIdeal_4 S)).map t)) := by
  classical
  have hfin : Finite (𝓞 L →+* AlgebraicClosureZMod p.1.P) := by
    apply Nat.finite_of_card_ne_zero
    rw [cardEqFinrank_2 (L := L) (p.1.P : ℕ) p.2]
    exact Module.finrank_pos.ne'
  letI : Fintype (𝓞 L →+* AlgebraicClosureZMod p.1.P) := Fintype.ofFinite _
  have hsum := h.sumMembership_16 p.2 Finset.univ (fun ι => Finset.mem_univ ι) (ε 1 • t) S
  have hres := ZeroFreeHalfPlane.resRed (A := h.A) p.1.P (idealMemAdjoin h.ω (ε 1 • t)) (h.e κ S)
  have hEqInProof_34 := ZeroFreeHalfPlane.Field.HcomplClosedTheory.grpOverEqLogIdeal h p logIdeal_4 ε hε hSubMemPow hε0 hu hu' hcard t S
  have htermImpl : ∀ ι : 𝓞 L →+* AlgebraicClosureZMod p.1.P,
      FiniteMassSubmoduleSystem.rank (M := (h.A.res p.1.P).M) ((h.resSub ι S).map ((ε 1 • t).map ι)) =
        if RingHom.ker ι = RingHom.ker p.1.ι then
          FiniteMassSubmoduleSystem.rank (M := (h.A.res p.1.P).M) ((h.resSub ι S).map (t.map ι)) else 0 := by
    intro ι
    split_ifs with hk
    · have honeImpl : ι (ε 1) = 1 := by
        have h1 : ε 1 - 1 ∈ RingHom.ker ι := by
          rw [hk]
          have h2 := hSubMemPow 1
          rw [pow_one] at h2
          exact h2
        rwa [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at h1
      have hm : (ε 1 • t).map ι = t.map ι := by
        ext i j
        simp [Matrix.map_apply, Matrix.smul_apply, honeImpl]
      rw [hm]
    · have hzeroImpl : ι (ε 1) = 0 := by
        have h0 := hε0 1 (RingHom.ker ι) (RingHom.ker_isPrime ι) (ringHomMembership ι) hk
        rwa [pow_one, RingHom.mem_ker] at h0
      have hm : (ε 1 • t).map ι = 0 := by
        ext i j
        simp [Matrix.map_apply, Matrix.smul_apply, hzeroImpl]
      rw [hm, SubmoduleSystem.Sub.matrixEqBot]
      exact FiniteMassSubmoduleSystem.rank_bot
  have hColMembership := ZeroFreeHalfPlane.Field.IsFieldOfDomainXPowCardPowSubXNatTheory.filterEqMul Finset.univ (fun ι => Finset.mem_univ ι) p.1.ι hcard
    (fun ι => FiniteMassSubmoduleSystem.rank (M := (h.A.res p.1.P).M) ((h.resSub ι S).map (t.map ι)))
    (fun ι₁ ι₂ h12 => h.resResSub_2 ι₁ ι₂ h12 t S)
  rw [Finset.sum_filter] at hColMembership
  simp_rw [← htermImpl] at hColMembership
  have hkeyImpl : (f : ℝ) * FiniteMassSubmoduleSystem.rank (M := (h.A.res p.1.P).M) ((h.resSub p.1.ι S).map (t.map p.1.ι)) =
      (f : ℝ) * logIdeal_4.T'.localRank (logIdeal_4.iso κ' (((logIdeal_4.iso κ).symm (h.logIdealSub p logIdeal_4 S)).map t)) := by
    rw [← hColMembership, hsum, ← hEqInProof_34]
    exact hres
  have hf : (f : ℝ) ≠ 0 := by
    intro rEqZero
    have hValueEqZero_26 : f = 0 := by exact_mod_cast rEqZero
    rw [hValueEqZero_26, pow_zero] at hcard
    have hsub := (Nat.card_eq_one_iff_unique.mp hcard).1
    rw [Ideal.Quotient.subsingleton_iff] at hsub
    have h1 : (1 : 𝓞 L) ∈ p.1.isPrimeIffEval := hsub ▸ Submodule.mem_top
    simp [Pair.isPrimeIffEval, RingHom.mem_ker] at h1
  exact mul_left_cancel₀ hf hkeyImpl

end ZeroFreeHalfPlane.Field.CardEqOneIffUniqueSubsingletonIffTheory

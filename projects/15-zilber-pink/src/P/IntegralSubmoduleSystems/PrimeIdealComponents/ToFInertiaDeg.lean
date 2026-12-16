module
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.PairConditionRes
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.RelBound2
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.GrpOverIdentity
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.SurjectiveEqIdeal

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem filterLeLogIdeal (P : Nat.Primes) (s : Finset (valuationSubringInProof L)) (hs : ∀ p ∈ s, p.1.P = P)
    (𝔓 : Ideal (𝓞 L)) : (s.filter (fun p => p.1.isPrimeIffEval = 𝔓)).card ≤ logIdeal_5 L P 𝔓 := by
  classical
  rcases (s.filter (fun p => p.1.isPrimeIffEval = 𝔓)).eq_empty_or_nonempty with he | ⟨⟨⟨P₀, ι₀⟩, hg₀⟩, hp₀⟩
  · rw [he]
    exact Nat.zero_le _
  rw [Finset.mem_filter] at hp₀
  obtain ⟨hToF_3, hk⟩ := hp₀
  have hP₀ : P₀ = P := hs _ hToF_3
  subst hP₀
  change RingHom.ker ι₀ = 𝔓 at hk
  subst hk
  haveI : Fact (P₀ : ℕ).Prime := ⟨P₀.2⟩
  let g : Fin ((RingHom.ker ι₀).inertiaDeg ℤ) → Pair (𝓞 L) := fun i =>
    ⟨P₀, (iterateFrobenius (AlgebraicClosureZMod P₀) (P₀ : ℕ) i).comp ι₀⟩
  have h1 : (s.filter (fun p => p.1.isPrimeIffEval = RingHom.ker ι₀)).card ≤ (Finset.univ.image g).card := by
    refine Finset.card_le_card_of_injOn (fun p => p.1) ?_ ?_
    · intro p hp
      rcases p with ⟨⟨P', ι⟩, hg⟩
      simp only [Finset.mem_coe, Finset.mem_filter] at hp
      obtain ⟨hps, hk'⟩ := hp
      have hP' : P' = P₀ := hs _ hps
      subst hP'
      change RingHom.ker ι = RingHom.ker ι₀ at hk'
      have hm : ι ∈ {ι' : 𝓞 L →+* AlgebraicClosure (ZMod (P' : ℕ)) | RingHom.ker ι' = RingHom.ker ι₀} := hk'
      rw [algebraicClosureEqRange (P' : ℕ) ι₀] at hm
      obtain ⟨i, hi⟩ := hm
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨i, congrArg (Pair.mk P') hi⟩
    · intro a _ b _ hab
      exact Subtype.ext hab
  have h2 : (Finset.univ.image g).card ≤ (RingHom.ker ι₀).inertiaDeg ℤ :=
    Finset.card_image_le.trans (by simp)
  obtain ⟨hmax, hlo⟩ := ringHomKer_2 (L := L) (P₀ : ℕ) ι₀
  have h3 : logIdeal_5 L P₀ (RingHom.ker ι₀) = (RingHom.ker ι₀).inertiaDeg ℤ := by
    unfold logIdeal_5
    rw [← Ideal.natAbs_pow_inertiaDeg ((P₀ : ℕ) : ℤ) (RingHom.ker ι₀), Int.natAbs_natCast,
      Nat.log_pow P₀.2.one_lt]
  rw [h3]
  exact h1.trans h2

theorem extMem (P : Nat.Primes) (p : valuationSubringInProof L) (hp : p.1.P = P) : ((P : ℕ) : 𝓞 L) ∈ p.1.isPrimeIffEval := by
  rcases p with ⟨⟨P', ι⟩, hg⟩
  change P' = P at hp
  subst hp
  exact ringHomMembership ι

theorem logIdealEqRel_2 (p : valuationSubringInProof L) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L))
    (S : h.W.M.Sub κ) :
    (logIdeal_5 L p.1.P p.1.isPrimeIffEval : ℝ≥0∞) * (h.pairCondition p).rankLeMinpoly t S =
      (h.A.pl p.1.P).T.rel (h.A.realize p.1.P (h.e κ' (S.map (toF t))) ⊓ (h.haveIIsPrime p).u κ')
        (subInProof_33 (h.A.pl p.1.P).T h.ω t (h.A.realize p.1.P (h.e κ S)) ⊓ (h.haveIIsPrime p).u κ') := by
  classical
  have hT : (h.A.pl p.1.P).T.SubmoduleSystemSubCondition p.1.P := h.extInProof_29 p.1.P
  have hB := (h.A.isPure_and_localRank_eq_rank p.1.P (h.e κ S)).1
  have hBs := h.grpOver_3 p.1.P S
  have key : (h.pairCondition p).rankLeMinpoly t S = (h.haveIIsPrime p).logIdeal_4.T'.rel (h.logIdealSub p (h.haveIIsPrime p).logIdeal_4 (S.map (toF t)))
      ((h.haveIIsPrime p).logIdeal_4.iso κ' ((((h.haveIIsPrime p).logIdeal_4.iso κ).symm (h.logIdealSub p (h.haveIIsPrime p).logIdeal_4 S)).map t)) := rfl
  rw [key, ← (h.haveIIsPrime p).logIdeal_4.hRelIdentity_3, (h.haveIIsPrime p).logIdeal_4.matrixSub_4,
    h.logIdealEqGrpOver p (h.haveIIsPrime p).logIdeal_4 (h.haveIIsPrime p).ε (h.haveIIsPrime p).hε (h.haveIIsPrime p).hSubMemPow (h.haveIIsPrime p).hε0
      (h.haveIIsPrime p).hu (h.haveIIsPrime p).hu' (h.haveIIsPrime p).hcard,
    h.logIdealEqGrpOver p (h.haveIIsPrime p).logIdeal_4 (h.haveIIsPrime p).ε (h.haveIIsPrime p).hε (h.haveIIsPrime p).hSubMemPow (h.haveIIsPrime p).hε0
      (h.haveIIsPrime p).hu (h.haveIIsPrime p).hu' (h.haveIIsPrime p).hcard,
    huSubmoduleSystemEq_2 _ _ hT (h.haveIIsPrime p).hε (h.haveIIsPrime p).hu (h.haveIIsPrime p).hu' t _ hB.1 hBs hB.2.1]

open Classical in
def isPrimeHaveI (P : Nat.Primes) (hP : ValuationCondition L P) (𝔓 : Ideal (𝓞 L)) : ℕ → 𝓞 L :=
  if hIdealMembership : 𝔓.IsPrime ∧ ((P : ℕ) : 𝓞 L) ∈ 𝔓 then
    haveI := hIdealMembership.1
    (h.finiteDimensionalAlgebraicNumbers hP 𝔓 hIdealMembership.2).ε
  else fun _ => 0

open Classical in
def subInProof_155 (P : Nat.Primes) (hP : ValuationCondition L P) (𝔓 : Ideal (𝓞 L)) :
    ∀ (κ : Type) [Fintype κ], (h.A.pl P).T.Sub (κ × h.D) :=
  if hIdealMembership : 𝔓.IsPrime ∧ ((P : ℕ) : 𝓞 L) ∈ 𝔓 then
    haveI := hIdealMembership.1
    (h.finiteDimensionalAlgebraicNumbers hP 𝔓 hIdealMembership.2).u
  else fun (κ : Type) [Fintype κ] => (h.A.pl P).T.o.pow (κ × h.D)

theorem powDistinct_6 (P : Nat.Primes) (hP : ValuationCondition L P) (𝔓 : Ideal (𝓞 L))
    (hIdealMembership : 𝔓.IsPrime ∧ ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    IdealSpanCondition_2 P (h.isPrimeHaveI P hP 𝔓) ∧ (∀ N : ℕ, h.isPrimeHaveI P hP 𝔓 N - 1 ∈ 𝔓 ^ N) ∧
      (∀ (N : ℕ) (𝔔 : Ideal (𝓞 L)), 𝔔.IsPrime → ((P : ℕ) : 𝓞 L) ∈ 𝔔 → 𝔔 ≠ 𝔓 →
        h.isPrimeHaveI P hP 𝔓 N ∈ 𝔔 ^ N) ∧
      SubCondition (h.A.pl P).T h.ω (h.isPrimeHaveI P hP 𝔓) (h.subInProof_155 P hP 𝔓) := by
  haveI := hIdealMembership.1
  unfold isPrimeHaveI subInProof_155
  rw [dif_pos hIdealMembership, dif_pos hIdealMembership]
  exact ⟨(h.finiteDimensionalAlgebraicNumbers hP 𝔓 hIdealMembership.2).hε, (h.finiteDimensionalAlgebraicNumbers hP 𝔓 hIdealMembership.2).hSubMemPow, (h.finiteDimensionalAlgebraicNumbers hP 𝔓 hIdealMembership.2).hε0,
    (h.finiteDimensionalAlgebraicNumbers hP 𝔓 hIdealMembership.2).hu⟩

theorem logIdealEqRel (P : Nat.Primes) (hP : ValuationCondition L P) (𝔓 : Ideal (𝓞 L)) (p : valuationSubringInProof L) (hp : p.1.P = P)
    (hk : p.1.isPrimeIffEval = 𝔓) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    (logIdeal_5 L P 𝔓 : ℝ≥0∞) * (h.pairCondition p).rankLeMinpoly t S =
      (h.A.pl P).T.rel (h.A.realize P (h.e κ' (S.map (toF t))) ⊓ h.subInProof_155 P hP 𝔓 κ')
        (subInProof_33 (h.A.pl P).T h.ω t (h.A.realize P (h.e κ S)) ⊓ h.subInProof_155 P hP 𝔓 κ') := by
  rcases p with ⟨⟨P', ι⟩, hg⟩
  change P' = P at hp
  subst hp
  change RingHom.ker ι = 𝔓 at hk
  subst hk
  refine (h.logIdealEqRel_2 ⟨⟨P', ι⟩, hg⟩ t S).trans ?_
  have hIdealMembership : (RingHom.ker ι).IsPrime ∧ ((P' : ℕ) : 𝓞 L) ∈ RingHom.ker ι :=
    ⟨RingHom.ker_isPrime ι, ringHomMembership ι⟩
  unfold subInProof_155
  rw [dif_pos hIdealMembership]
  rfl

theorem sumBound_53 (P : Nat.Primes) (s : Finset (valuationSubringInProof L)) (hs : ∀ p ∈ s, p.1.P = P) {κ κ' : Type}
    [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    ∑ p ∈ s, (h.pairCondition p).rankLeMinpoly t S ≤ h.A.localImageDefectENNReal P (idealMemAdjoin h.ω t) (h.e κ S) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp
  have hP : ValuationCondition L P := hs p₀ hp₀ ▸ p₀.2
  have hT : (h.A.pl P).T.SubmoduleSystemSubCondition P := h.extInProof_29 P
  have hB := (h.A.isPure_and_localRank_eq_rank P (h.e κ S)).1
  have hBs := h.grpOver_3 P S
  have hX := (h.A.isPure_and_localRank_eq_rank P (h.e κ' (S.map (toF t)))).1
  have hXs := h.grpOver_3 P (S.map (toF t))
  have hY : subInProof_33 (h.A.pl P).T h.ω t (h.A.realize P (h.e κ S)) ∈ (h.A.pl P).T.C (κ' × h.D) :=
    (h.A.pl P).T.map_mem_C _ _ hB.1
  have hYLeS := matrixSmulMul t hBs
  have hYSubsetMulAction : subInProof_33 (h.A.pl P).T h.ω t (h.A.realize P (h.e κ S)) ≤ (h.A.pl P).T.o.pow (κ' × h.D) :=
    (SubmoduleSystem.Sub.monoIdentity _ hB.2.1).trans (submoduleSystemSubLe_3 _)
  have key : h.A.localImageDefectENNReal P (idealMemAdjoin h.ω t) (h.e κ S) = (h.A.pl P).T.rel
      (h.A.realize P (h.e κ' (S.map (toF t)))) (subInProof_33 (h.A.pl P).T h.ω t (h.A.realize P (h.e κ S))) := by
    unfold ArithmeticGaussianGeometry.localImageDefectENNReal subInProof_33
    rw [h.toFEqMatrix]
  rw [key]
  have hs' : ∀ 𝔓 ∈ s.image (fun p : valuationSubringInProof L => p.1.isPrimeIffEval), 𝔓.IsPrime ∧ ((P : ℕ) : 𝓞 L) ∈ 𝔓 := by
    intro 𝔓 hIdealMembership
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hIdealMembership
    exact ⟨isPrimeInProof_2 p, extMem P p (hs p hp)⟩
  calc ∑ p ∈ s, (h.pairCondition p).rankLeMinpoly t S
      = ∑ 𝔓 ∈ s.image (fun p : valuationSubringInProof L => p.1.isPrimeIffEval), ∑ p ∈ s with p.1.isPrimeIffEval = 𝔓, (h.pairCondition p).rankLeMinpoly t S :=
        (Finset.sum_fiberwise_of_maps_to (g := fun p : valuationSubringInProof L => p.1.isPrimeIffEval)
          (by intro p hp; exact Finset.mem_image_of_mem _ hp) _).symm
    _ ≤ ∑ 𝔓 ∈ s.image (fun p : valuationSubringInProof L => p.1.isPrimeIffEval),
          (h.A.pl P).T.rel (h.A.realize P (h.e κ' (S.map (toF t))) ⊓ h.subInProof_155 P hP 𝔓 κ')
            (subInProof_33 (h.A.pl P).T h.ω t (h.A.realize P (h.e κ S)) ⊓ h.subInProof_155 P hP 𝔓 κ') := by
        refine Finset.sum_le_sum fun 𝔓 hIdealMembership => ?_
        haveI := (hs' 𝔓 hIdealMembership).1
        have rEqZero : 0 < logIdeal_5 L P 𝔓 := (logIdealIdentity 𝔓 (hs' 𝔓 hIdealMembership).2).1
        have hF : ∀ p ∈ s.filter (fun p : valuationSubringInProof L => p.1.isPrimeIffEval = 𝔓),
            (logIdeal_5 L P 𝔓 : ℝ≥0∞) * (h.pairCondition p).rankLeMinpoly t S =
              (h.A.pl P).T.rel (h.A.realize P (h.e κ' (S.map (toF t))) ⊓ h.subInProof_155 P hP 𝔓 κ')
                (subInProof_33 (h.A.pl P).T h.ω t (h.A.realize P (h.e κ S)) ⊓ h.subInProof_155 P hP 𝔓 κ') := by
          intro p hp
          rw [Finset.mem_filter] at hp
          exact h.logIdealEqRel P hP 𝔓 p (hs p hp.1) hp.2 t S
        have hcard := filterLeLogIdeal P s hs 𝔓
        have h0 : (logIdeal_5 L P 𝔓 : ℝ≥0∞) ≠ 0 := by exact_mod_cast rEqZero.ne'
        have htop : (logIdeal_5 L P 𝔓 : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
        have hmul : (logIdeal_5 L P 𝔓 : ℝ≥0∞) * ∑ p ∈ s with p.1.isPrimeIffEval = 𝔓, (h.pairCondition p).rankLeMinpoly t S ≤
            (logIdeal_5 L P 𝔓 : ℝ≥0∞) * (h.A.pl P).T.rel (h.A.realize P (h.e κ' (S.map (toF t))) ⊓ h.subInProof_155 P hP 𝔓 κ')
              (subInProof_33 (h.A.pl P).T h.ω t (h.A.realize P (h.e κ S)) ⊓ h.subInProof_155 P hP 𝔓 κ') := by
          rw [Finset.mul_sum, Finset.sum_congr rfl hF, Finset.sum_const, nsmul_eq_mul]
          gcongr
        calc ∑ p ∈ s with p.1.isPrimeIffEval = 𝔓, (h.pairCondition p).rankLeMinpoly t S
            = (logIdeal_5 L P 𝔓 : ℝ≥0∞)⁻¹ * ((logIdeal_5 L P 𝔓 : ℝ≥0∞) * ∑ p ∈ s with p.1.isPrimeIffEval = 𝔓, (h.pairCondition p).rankLeMinpoly t S) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel h0 htop, one_mul]
          _ ≤ (logIdeal_5 L P 𝔓 : ℝ≥0∞)⁻¹ * ((logIdeal_5 L P 𝔓 : ℝ≥0∞) * (h.A.pl P).T.rel (h.A.realize P (h.e κ' (S.map (toF t))) ⊓ h.subInProof_155 P hP 𝔓 κ')
                (subInProof_33 (h.A.pl P).T h.ω t (h.A.realize P (h.e κ S)) ⊓ h.subInProof_155 P hP 𝔓 κ')) := by gcongr
          _ = (h.A.pl P).T.rel (h.A.realize P (h.e κ' (S.map (toF t))) ⊓ h.subInProof_155 P hP 𝔓 κ')
                (subInProof_33 (h.A.pl P).T h.ω t (h.A.realize P (h.e κ S)) ⊓ h.subInProof_155 P hP 𝔓 κ') := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel h0 htop, one_mul]
    _ ≤ _ :=
        relBound_52 _ _ hT (fun N a ha => aMemIdeal hP N a ha) _ hs' (h.isPrimeHaveI P hP)
          (fun 𝔓 hIdealMembership => (h.powDistinct_6 P hP 𝔓 (hs' 𝔓 hIdealMembership)).1)
          (fun 𝔓 hIdealMembership => (h.powDistinct_6 P hP 𝔓 (hs' 𝔓 hIdealMembership)).2.1)
          (fun 𝔓 hIdealMembership => (h.powDistinct_6 P hP 𝔓 (hs' 𝔓 hIdealMembership)).2.2.1) (h.subInProof_155 P hP)
          (fun 𝔓 hIdealMembership => (h.powDistinct_6 P hP 𝔓 (hs' 𝔓 hIdealMembership)).2.2.2) _ _ hX.1 hXs hX.2.1 hY hYLeS hYSubsetMulAction

end Ext

end ZeroFreeHalfPlane.Field


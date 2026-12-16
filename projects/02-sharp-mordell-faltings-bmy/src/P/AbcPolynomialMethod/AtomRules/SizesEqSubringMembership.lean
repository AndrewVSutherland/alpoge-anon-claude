import P.AbcPolynomialMethod.AtomRules.ArithmeticAllDegreesFormCondition

open scoped NNReal
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits Arithmetic.E
open Arithmetic.E.LeFloorIffPrimesTheory (subringMembership leCeilPrimes)

private theorem castNonnegLe {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (W : LeFloorIffPrimesTheory.PairMemDomUpperData d n) :
    (20 : ℝ) ≤ W.t := by
  linarith [W.containsSpecialLinearLog.hLe_6.2.1, Nat.cast_nonneg (α := ℝ) n]

private theorem powBoundInProof_865 {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (W : LeFloorIffPrimesTheory.PairMemDomUpperData d n) {i : ℕ}
    (hi : i ≤ 500) : W.t ^ i ≤ W.J := by
  have hb := W.containsSpecialLinearLog.hBBound
  exact (pow_le_pow_right₀ (by linarith [castNonnegLe W]) (by omega)).trans W.containsSpecialLinearLog.hPowLeJ

private theorem biUnionLePow {n : ℕ} {t J : ℝ} (ht : 0 < t) (hJImpl : 0 < J)
    (htJ : t ^ 3 ≤ J) {𝔖 : Finset ℝ} (hc : 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3)
    (B : ℝ → Fin n → Finset Nat.Primes)
    (hB : ∀ z ∈ 𝔖, ∀ j, ((B z j).card : ℝ) ≤ 2 * t⁻¹ ^ 3 * BoundedDegreeCondition.idealNeZero J + 2 * J ^ 4) :
    ((𝔖.biUnion fun z => Finset.univ.biUnion (B z)).card : ℝ) ≤
      (BoundedDegreeCondition.idealNeZero J : ℝ) / 50 + J ^ 5 := by
  set bound : ℝ := 2 * t⁻¹ ^ 3 * BoundedDegreeCondition.idealNeZero J + 2 * J ^ 4 with hbound
  have hsum : (𝔖.biUnion fun z => Finset.univ.biUnion (B z)).card ≤
      ∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ => Finset.card_biUnion_le)
  have hZModIdentity_12 : ((∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card : ℕ) : ℝ) ≤ 𝔖.card * n * bound := by
    push_cast
    calc ∑ z ∈ 𝔖, ∑ j : Fin n, ((B z j).card : ℝ) ≤ ∑ z ∈ 𝔖, ∑ _j : Fin n, bound :=
          Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun j _ => hB z hz j
      _ = 𝔖.card * n * bound := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hAlgOfSizeIdentity : t ^ 3 * t⁻¹ ^ 3 = 1 := by field_simp
  have hinv : (n : ℝ) * 𝔖.card * t⁻¹ ^ 3 ≤ 1 / 100 := by
    calc (n : ℝ) * 𝔖.card * t⁻¹ ^ 3 ≤ (t ^ 3 / 100) * t⁻¹ ^ 3 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (t ^ 3 * t⁻¹ ^ 3) / 100 := by ring
      _ = 1 / 100 := by rw [hAlgOfSizeIdentity]
  have hprimes := mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg (α := ℝ) (BoundedDegreeCondition.idealNeZero J))
  have extInProof_18 : (n : ℝ) * 𝔖.card * (2 * J ^ 4) ≤ J / 100 * (2 * J ^ 4) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have isCMCondition_4 : 0 ≤ J ^ 5 := by positivity
  calc ((𝔖.biUnion fun z => Finset.univ.biUnion (B z)).card : ℝ) ≤ 𝔖.card * n * bound :=
        le_trans (by exact_mod_cast hsum) hZModIdentity_12
    _ = 2 * ((n : ℝ) * 𝔖.card * t⁻¹ ^ 3 * BoundedDegreeCondition.idealNeZero J) + (n : ℝ) * 𝔖.card * (2 * J ^ 4) := by
        rw [hbound]; ring
    _ ≤ (BoundedDegreeCondition.idealNeZero J : ℝ) / 50 + J ^ 5 := by linarith

private theorem powNonneg_12 {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (W : LeFloorIffPrimesTheory.PairMemDomUpperData d n) :
    0 ≤ W.subringMembershipCard_2 ∧ W.subringMembershipCard_2 ≤ ((leCeilPrimes W.b W.t : ℕ) : ℝ) ^ 2 * W.J / W.t ^ 17 := by
  have hB := W.containsSpecialLinearLog
  have hb := hB.hBBound
  have hLogIdentity_12 := castNonnegLe W
  have ht0Impl : 0 ≤ W.t := by linarith
  have ht1Impl : 1 ≤ W.t := by linarith
  have hc₀ : 0 ≤ W.c₀ := W.hA.nonneg
  have hALeL : W.subringMembershipCard_2 = 2 * W.t ^ 2 *
      (W.t ^ W.b * W.t ^ W.C + 2 * W.c₀ * (W.t ^ W.b * W.t ^ W.b * W.t ^ 10)) := by
    unfold LeFloorIffPrimesTheory.PairMemDomUpperData.subringMembershipCard_2
    ring
  rw [hALeL]
  refine ⟨by positivity, ?_⟩
  have hPowEqBy_210 : 4 * W.t ^ 19 ≤ W.t ^ W.b := by
    calc 4 * W.t ^ 19 ≤ W.t * W.t ^ 19 := by nlinarith [pow_nonneg ht0Impl 19]
      _ = W.t ^ 20 := by ring
      _ ≤ W.t ^ W.b := pow_le_pow_right₀ ht1Impl (by omega)
  have hPowEqBy_185 : 8 * W.t ^ 31 ≤ W.J := by
    calc 8 * W.t ^ 31 ≤ W.t * W.t ^ 31 := by nlinarith [pow_nonneg ht0Impl 31]
      _ = W.t ^ 32 := by ring
      _ ≤ W.J := powBoundInProof_865 W (by norm_num)
  exact LeFloorIffPrimesTheory.PairMemDomUpperData.powBoundInProof_206 W.t (W.t ^ W.b) (W.t ^ W.C) W.J W.c₀ _ ht1Impl hPowEqBy_210
    (pow_nonneg ht0Impl _) hB.hPowLeJ_2 hPowEqBy_185 hc₀ hB.hLe_6.2.2 LeFloorIffPrimesTheory.logBound_17

theorem sizesEqSubringMembership (sizesInProof_7 : PrimesCardCondition_4) (isIntegralInProof_182 : LeFloorIffPrimesTheory.PrimesSupportMonomialCondition_6) (sizesInProof_6 : LeFloorIffPrimesTheory.PrimesCondition_3)
    (hZImpl : LeFloorIffPrimesTheory.SubringMembershipSubmoduleCondition) (hK : LeFloorIffPrimesTheory.SubringMembershipCondition)
    {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (W : LeFloorIffPrimesTheory.PairMemDomUpperData d n) (𝔖 : Finset ℝ)
    (h𝔖 : ∀ z ∈ 𝔖, W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J) (hc : 100 * (n : ℝ) * 𝔖.card ≤ W.t ^ 3) :
    ∃ S : PrimesPminLogPminData d n, PowBoundAddBoundLamSqLeData S W.b W.J W.t ∧ S.sizes = 𝔖 ∧ S.c₀ = W.c₀ ∧ S.ζ = W.ζ ∧ S.ζ' = W.ζ' ∧
      S.W ⊆ primesInProof W.J ∧ S.κ' = PrimePowerModules.zetaInProof (subringMembership W.t) W.Λ ∧ S.lam = (leCeilPrimes W.b W.t : ℝ≥0) := by
  have hB := W.containsSpecialLinearLog
  have hb := hB.hBBound
  have hLogIdentity_12 := castNonnegLe W
  have ht0Impl : 0 ≤ W.t := by linarith
  have htposImpl : 0 < W.t := by linarith
  have hIdealEqBy : 0 < W.J := by linarith [hB.powBoundInProof_9]
  have hJ1 : 1 ≤ W.J := by linarith [hB.powBoundInProof_9]
  have hPowEqBy_246 : (361 : ℝ) ^ 2 ≤ W.J := by
    have h4 : (20 : ℝ) ^ 4 ≤ W.t ^ 4 := pow_le_pow_left₀ (by norm_num) hLogIdentity_12 4
    have := powBoundInProof_865 W (i := 4) (by norm_num)
    norm_num at h4 ⊢
    linarith
  have hPowEqPowBound_30 : W.t ^ 2 ≤ 2 * W.J := by linarith [powBoundInProof_865 W (i := 2) (by norm_num)]
  have hPowEqPowBound_22 : W.t ^ 3 ≤ W.J := powBoundInProof_865 W (by norm_num)
  have hlift : ∀ (z : ℝ) (j : Fin n), ∃ (y : A.M.F) (B : Finset Nat.Primes),
      W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J →
      A.IsFiniteStepGenerated y ∧ BinaryForms.IsIntegerStepWithin y W.subringMembership_7 ∧
        d.D y ≤ (1 + W.subringMembership_2) * ((j : ℕ) + 1) * LeFloorIffPrimesTheory.zilberPinkHeightsIdentity W.t W.Λ * z + W.subringMembershipCard_2 ∧
        (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * BoundedDegreeCondition.idealNeZero W.J + 2 * W.J ^ 4 ∧
        ∀ P ∈ primesInProof W.J, P ∉ B → ∃ E,
          ZModCondition ((P : ℕ) ^ n) (fun _ : Unit => ResidueGeometry.submoduleInProof_60 z 0) E (W.J⁻¹ ^ 4) ∧
            dist (A.reduceFiltration P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.subringMembershipCard := by
    intro z j
    by_cases hz : W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J
    · obtain ⟨y, B, h⟩ := isIntegralInProof_182 W j z hz.1 hz.2
      exact ⟨y, B, fun _ => h⟩
    · obtain ⟨y, B, -⟩ := isIntegralInProof_182 W j (W.t ^ 2) le_rfl hPowEqPowBound_30
      exact ⟨y, B, fun h => absurd h hz⟩
  choose y B hyBImpl using hlift
  set supportLeLog : Finset Nat.Primes := 𝔖.biUnion fun z => Finset.univ.biUnion fun j : Fin n => B z j
  have hUnivGtGood : (supportLeLog.card : ℝ) ≤ (BoundedDegreeCondition.idealNeZero W.J : ℝ) / 50 + W.J ^ 5 :=
    biUnionLePow htposImpl hIdealEqBy hPowEqPowBound_22 hc B fun z hz j => by
      obtain ⟨-, -, -, hcard, -⟩ := hyBImpl z j (h𝔖 z hz)
      exact hcard
  obtain ⟨hcard, hIcoInclusion⟩ := sizesInProof_7 W.J hPowEqBy_246 supportLeLog hUnivGtGood
  have hsub : primesInProof W.J \ supportLeLog ⊆ primesInProof W.J := Finset.sdiff_subset
  have hKW := hK W
  refine ⟨{
    c₀ := W.c₀
    hA := W.hA
    W := primesInProof W.J \ supportLeLog
    pmin := ⌈W.J ^ 10⌉₊
    memOfValuationLeOne := 11 * W.t
    hP := fun P hP => by
      obtain ⟨-, -, hceil, differentiableOnEqExp⟩ := hIcoInclusion P (hsub hP)
      exact ⟨hceil, differentiableOnEqExp.trans (by linarith [hB.logBound_7])⟩
    lam := (leCeilPrimes W.b W.t : ℝ≥0)
    κ := LeFloorIffPrimesTheory.zilberPinkHeightsIdentity W.t W.Λ
    κ₁ := LeFloorIffPrimesTheory.subringMembership_3 W.t W.Λ
    κ' := PrimePowerModules.zetaInProof (subringMembership W.t) W.Λ
    hValueNonneg_3 := le_trans (by positivity) hKW.1
    eXImpl := W.subringMembershipCard_3
    ζ := W.ζ
    ζ' := W.ζ'
    lamInProof_3 := fun P hP => (hZImpl W P (hsub hP)).1
    unit := fun P hP => by
      obtain ⟨-, -, -, hunit⟩ := hZImpl W P (hsub hP)
      exact hunit
    exact := fun P hP => (hZImpl W P (hsub hP)).2.1
    isOpenMemTarget := fun P hP => by
      obtain ⟨-, -, valuationAlgebraMap_5, -⟩ := hZImpl W P (hsub hP)
      exact valuationAlgebraMap_5
    hLamNonneg := W.subringMembershipCard_4
    cbImpl := fun P hP => (sizesInProof_6 W).1 P (hsub hP)
    sizes := 𝔖
    hZNonneg := fun z hz => le_trans (pow_nonneg ht0Impl 2) (h𝔖 z hz).1
    naturalInProof_4 := W.subringMembership_7
    hL := W.subringMembership_2
    reprInProof := W.subringMembershipCard_2
    eL := W.subringMembershipCard
    realInProof_14 := W.J⁻¹ ^ 4
    lift := y
    sizesLift := by
      intro z hz j
      obtain ⟨hfin, hlab, hdegImpl, -, valuationAlgebraMap_5⟩ := hyBImpl z j (h𝔖 z hz)
      refine ⟨hfin, hlab, hdegImpl,
        fun P hP => valuationAlgebraMap_5 P (hsub hP) fun logHeightInProof_8 => (Finset.mem_sdiff.1 hP).2 ?_⟩
      exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, logHeightInProof_8⟩⟩
    ratFuncSubmodule := ⌊W.J ^ (1 / 4 : ℝ)⌋₊
    TrdegOverCondition := W.J ^ 3
    η := W.J⁻¹ ^ 2
    one_le := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hJ1 (by norm_num))
    hValuePos_2 := pow_pos (inv_pos.2 hIdealEqBy) 2 }, ?_, rfl, rfl, rfl, rfl, hsub, rfl, rfl⟩
  refine
    { card := hcard
      subInProof := fun P hP => by
        obtain ⟨hlo, hhi, -, -⟩ := hIcoInclusion P (hsub hP)
        exact ⟨hlo, hhi⟩
      pmin := Nat.le_ceil _
      memOfValuationLeOne := rfl
      c₀ := hB.hLe_6.2.2
      lam := NNReal.coe_natCast _
      zilberPinkHeightsIdentity := ?_
      eXImpl := ?_
      hLamNonneg := ?_
      naturalInProof_4 := Nat.floor_le (pow_nonneg ht0Impl _)
      hL := rfl
      reprInProof := ?_
      eL := ?_
      realInProof_14 := ⟨by positivity, le_rfl⟩
      sizes := h𝔖
      ratFuncSubmodule := rfl
      TrdegOverCondition := rfl
      η := rfl }
  all_goals simp only [NNReal.coe_natCast]
  · exact hKW
  · unfold LeFloorIffPrimesTheory.PairMemDomUpperData.subringMembershipCard_3 subringMembership
    refine ⟨by positivity, le_of_eq ?_⟩
    ring
  · exact (sizesInProof_6 W).2
  · exact powNonneg_12 W
  · unfold LeFloorIffPrimesTheory.PairMemDomUpperData.subringMembershipCard
    have hBernoulliEqBernoulli'EqZeroOfOdd : 5 ≤ W.b := by omega
    refine LeFloorIffPrimesTheory.PairMemDomUpperData.powBoundInProof_237 W.t _ (W.b - 5) hLogIdentity_12 (by omega) ?_
    rw [← pow_add, Nat.sub_add_cancel hBernoulliEqBernoulli'EqZeroOfOdd]
    exact LeFloorIffPrimesTheory.logBound_17

end Arithmetic.AllDegreesForm

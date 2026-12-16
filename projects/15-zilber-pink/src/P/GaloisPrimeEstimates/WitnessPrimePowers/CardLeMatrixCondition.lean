module
public import P.GaloisPrimeEstimates.WitnessPrimePowers.NeZeroLeRflOfApplyPhiData
public import P.GaloisPrimeEstimates.ModulusChanges.TotalDegree
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixEqMul
public import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.RpowNonnegHouse

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CoeffCondition.InvEqOneDivCardAutEqFinrankTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem spanEqZero_12 (w : PairMemDomUpperData L) {ι : Type} (s : Finset ι) (x : ι → w.W.M.F)
    (hx : ∀ i ∈ s, (x i).firstMoment = 0) : (boxSum s x).firstMoment = 0 := by
  unfold boxSum
  have h0 : (0 : w.W.M.F).firstMoment = 0 := (Ext.IsRat.aevalIff : w.IsRat 0 0 0).mean
  have key : ∀ l : List ι, (∀ i ∈ l, (x i).firstMoment = 0) → ((l.map x).foldr (· ⊞₂ ·) 0).firstMoment = 0 := by
    intro l
    induction l with
    | nil => intro _; simpa using h0
    | cons a l ih =>
      intro hl
      simp only [List.map_cons, List.foldr_cons]
      rw [L2Filtration.addIdentity, hl a List.mem_cons_self, ih fun i hi => hl i (List.mem_cons_of_mem _ hi), add_zero]
  exact key _ fun i hi => hx i (Finset.mem_toList.1 hi)

theorem approxEqZero (w : PairMemDomUpperData L) {R B e : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (he : 0 ≤ e) :
    w.IsHomogeneousSubalgebraCondition (0 : w.W.M.F) R B e :=
  ⟨0, (Ext.IsRat.aevalIff : w.IsRat 0 0 0).mono hR hB, by simpa using he⟩

theorem spanInProof_8 (w : PairMemDomUpperData L) {ι : Type} (s : Finset ι) {N : ℕ} (hs : s.card ≤ N) (hN : 1 ≤ N)
    (x : ι → w.W.M.F) (ω : TotalDegreeRegularCondition) (hω : w.subalgebraInProof ω) {X β R₀ B₀ e₀ : ℝ} (hX : 100 ≤ X) (hβ : 1 ≤ β)
    (hR₀ : 1 ≤ R₀) (hXBound_6 : R₀ ≤ X) (hNX : (N : ℝ) ≤ X) (cardInProof_132 : (Fintype.card w.D : ℝ) ≤ X)
    (hcXImpl : w.algebraMapInProof ≤ X) (he₀ : 0 < e₀) (hOneBound_35 : e₀ ≤ 1) (hXBound_5 : e₀⁻¹ ≤ X) (hB₀ : 0 ≤ B₀)
    (hPowBound_119 : B₀ ≤ β * X ^ 8) (hΛ : β * X ^ 20 ≤ ω.Λ) (hx0 : ∀ i ∈ s, (x i).firstMoment = 0)
    (hx : ∀ i ∈ s, w.IsHomogeneousSubalgebraCondition (x i) R₀ B₀ e₀) :
    w.IsHomogeneousSubalgebraCondition (boxSum s x) (X ^ 3) (β * X ^ 10) (20 * N * e₀) := by
  have hClosedBallMembership : 0 ≤ X := by linarith
  have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  have hc1 : 1 ≤ w.algebraMapInProof := hd1Impl.trans w.cardLeAlgebraMap
  have hc0 : 0 ≤ w.algebraMapInProof := by linarith
  set S : ℝ := N * (R₀ + 2) with hSdef
  have hS0 : 0 ≤ S := by positivity
  have hS : S ≤ 2 * X ^ 2 := by
    have : S ≤ X * (X + 2) := mul_le_mul hNX (by linarith) (by linarith) hClosedBallMembership
    nlinarith [mul_nonneg hClosedBallMembership (show 0 ≤ X - 2 by linarith)]
  have hq0Impl : 0 ≤ 2 * S / e₀ := by positivity
  have hq : 2 * S / e₀ ≤ X ^ 4 := by
    rw [div_eq_mul_inv]
    have : 2 * S * e₀⁻¹ ≤ (4 * X ^ 2) * X := mul_le_mul (by linarith) hXBound_5 (by positivity) (by positivity)
    have h3 : 0 ≤ X ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ X by linarith) h3]
  have hAddLeL : Real.log (2 * S / e₀) ≤ X ^ 4 := (Real.log_le_self hq0Impl).trans hq
  have hprodImpl : w.algebraMapInProof * N * S ≤ X * X * (2 * X ^ 2) :=
    mul_le_mul (mul_le_mul hcXImpl hNX inlInr hClosedBallMembership) hS hS0 (by positivity)
  have htermImpl : w.algebraMapInProof * N * S * Real.log (2 * S / e₀) ≤ X * X * (2 * X ^ 2) * X ^ 4 :=
    (mul_le_mul_of_nonneg_left hAddLeL (by positivity)).trans
      (mul_le_mul_of_nonneg_right hprodImpl (by positivity))
  have hNB : (N : ℝ) * B₀ ≤ X * (β * X ^ 8) := mul_le_mul hNX hPowBound_119 hB₀ hClosedBallMembership
  have hPowEqRpowPosOfPos_2 : X ^ 8 ≤ X ^ 9 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hPowEqLtTwoPowSelf : X ^ 9 ≤ β * X ^ 9 := le_mul_of_one_le_left (by positivity) hβ
  have hAlgebraMapEqBy_29 : N * B₀ + w.algebraMapInProof * N * S * Real.log (2 * S / e₀) ≤ β * X ^ 10 := by
    have e1 : X * (β * X ^ 8) = β * X ^ 9 := by ring
    have e2 : X * X * (2 * X ^ 2) * X ^ 4 = 2 * X ^ 8 := by ring
    have e3Impl : β * X ^ 10 = X * (β * X ^ 9) := by ring
    rw [e3Impl]
    rw [e1] at hNB
    rw [e2] at htermImpl
    have hp : 0 ≤ β * X ^ 9 := by positivity
    have k1Impl := mul_le_mul_of_nonneg_right (show (99 : ℝ) ≤ X - 1 by linarith) hp
    have k2Impl : 2 * X ^ 8 ≤ 99 * (β * X ^ 9) := by linarith
    nlinarith
  have hS2 : 2 * S ≤ X ^ 3 := by
    have h2 : 0 ≤ X ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ X by linarith) h2]
  have hPowBound_4 : (N : ℝ) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ inlInr hNX 3
  have expInProof_148 : (16 : ℝ) ≤ X ^ 4 := by
    have := le_self_pow₀ (show (1 : ℝ) ≤ X by linarith) (show 4 ≠ 0 by norm_num)
    linarith
  have hValueNonneg_27 : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * (N * B₀ + w.algebraMapInProof * N * S * Real.log (2 * S / e₀))) /
      1 ^ 3 ≤ ω.Λ := by
    rw [one_pow, div_one]
    have a1 : 8 * S * N ^ 3 * (N * B₀ + w.algebraMapInProof * N * S * Real.log (2 * S / e₀)) ≤
        8 * S * N ^ 3 * (β * X ^ 10) := mul_le_mul_of_nonneg_left hAlgebraMapEqBy_29 (by positivity)
    have a2 : 8 * S * N ^ 3 * (β * X ^ 10) ≤ 8 * (2 * X ^ 2) * X ^ 3 * (β * X ^ 10) := by
      have : 8 * S * (N : ℝ) ^ 3 ≤ 8 * (2 * X ^ 2) * X ^ 3 :=
        mul_le_mul (by linarith) hPowBound_4 (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have a3 : (Fintype.card w.D : ℝ) * (8 * (2 * X ^ 2) * X ^ 3 * (β * X ^ 10)) ≤
        X * (8 * (2 * X ^ 2) * X ^ 3 * (β * X ^ 10)) := mul_le_mul_of_nonneg_right cardInProof_132 (by positivity)
    have a4Impl : X * (8 * (2 * X ^ 2) * X ^ 3 * (β * X ^ 10)) ≤ β * X ^ 20 := by
      have e4 : X * (8 * (2 * X ^ 2) * X ^ 3 * (β * X ^ 10)) = β * (16 * X ^ 16) := by ring
      have e5 : β * X ^ 20 = β * (X ^ 4 * X ^ 16) := by ring
      rw [e4, e5]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right expInProof_148 (by positivity)) (by linarith)
    calc _ ≤ (Fintype.card w.D : ℝ) * (8 * (2 * X ^ 2) * X ^ 3 * (β * X ^ 10)) :=
          mul_le_mul_of_nonneg_left (a1.trans a2) (by positivity)
      _ ≤ _ := a3.trans a4Impl
      _ ≤ _ := hΛ
  obtain ⟨h, -⟩ := w.spanGtDist s hs hN x (fun _ => 1) ω hω hx0 hx (fun _ _ => le_rfl) hR₀ hB₀ he₀ hOneBound_35
    one_pos hSdef hValueNonneg_27
  simp only [one_smul] at h
  exact PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono w h hS2 hAlgebraMapEqBy_29 le_rfl

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CoeffCondition.InvEqOneDivCardAutEqFinrankTheory

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CoeffCondition
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem cardLeMatrixCondition (cH c₂ : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : PairMemDomUpperData L) (sc sc₂ : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (cF : ℕ)
    {ι : Type} [Fintype ι] (x : ι → (L ≃ₐ[ℚ] L) → w.W.M.F), w.RpowNonnegCondition c sc g → QuantitativeCondition_2 w sc sc₂ g c₂ cF →
    (Fintype.card ι : ℝ) ≤ sc.T ^ 4 →
    (∀ i τ', x i τ' = 0 ∨ (IsPolarToInvariants (x i τ') ∧
      w.IsHomogeneousSubalgebraCondition (x i τ') (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) (sc₂.T ^ (c₂ + 10))⁻¹)) →
    w.IsHomogeneousSubalgebraCondition (boxSum Finset.univ fun i => boxSum Finset.univ fun τ' => x i τ') (sc.T ^ c) (g.β * sc.T ^ c)
      (sc.T ^ 20)⁻¹ := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 30 * cH + 30 * c₂ + 301 := ⟨_, rfl⟩
  refine ⟨60 * M, fun c hc w sc sc₂ g cF ι _ x hR hI hcard hx => ?_⟩
  set T : ℝ := sc.T with hTdef
  have hT : 100 ≤ T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : 1 ≤ T := by linarith
  have hT0Impl : 0 < T := by linarith
  have hc1 : 1 ≤ c := by omega
  have hT2Impl : sc₂.T = T ^ 30 := hI.1.2.2.2.2
  have hCStrictBound : T ^ c ≤ g.β := hR.2.1.2.2.1
  have hβ : 1 ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hCStrictBound
  have hValueNonneg_23 : (g.β * T) ^ c ≤ sc.ω.Λ := hR.2.1.2.2.2.2.1
  have hω : w.subalgebraInProof sc.ω := PairMemDomUpperData.SubalgebraIdealCondition.subalgebraInProof_10 w hR.2.2.1
  have hAlgebraMapEqLogBound : w.algebraMapInProof ^ 10 ≤ T := hR.2.2.2
  have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  have hcl1 : 1 ≤ w.algebraMapInProof := hd1Impl.trans w.cardLeAlgebraMap
  have hcTImpl : w.algebraMapInProof ≤ T := (le_self_pow₀ hcl1 (by norm_num)).trans hAlgebraMapEqLogBound
  have hdT : (Fintype.card w.D : ℝ) ≤ T := w.cardLeAlgebraMap.trans hcTImpl
  have hbig : ∀ k ≤ c, g.β * T ^ k ≤ sc.ω.Λ := by
    intro k hk
    have p1 : T ^ k ≤ T ^ c := pow_le_pow_right₀ coefficientNormInProof hk
    have p2 : g.β ≤ g.β ^ c := le_self_pow₀ hβ (by omega)
    calc g.β * T ^ k ≤ g.β ^ c * T ^ c := mul_le_mul p2 p1 (by positivity) (by positivity)
      _ = (g.β * T) ^ c := (mul_pow _ _ _).symm
      _ ≤ _ := hValueNonneg_23
  obtain ⟨X₁, addSubMapInProof_2⟩ : ∃ X : ℝ, X = T ^ M := ⟨_, rfl⟩
  have hLeSelfPowIdentity_11 : T ≤ X₁ := by rw [addSubMapInProof_2]; exact le_self_pow₀ coefficientNormInProof (by omega)
  have hX₁ : 100 ≤ X₁ := hT.trans hLeSelfPowIdentity_11
  have hPowEqPowLePowRight_106 : ∀ k ≤ M, T ^ k ≤ X₁ := fun k hk => addSubMapInProof_2 ▸ pow_le_pow_right₀ coefficientNormInProof hk
  have schemeInProof_20 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    rw [w.cardEqFinrank, ← IsGalois.card_aut_eq_finrank ℚ L, Nat.card_eq_fintype_card]
  obtain ⟨N₁, hN₁⟩ : ∃ N : ℕ, N = Fintype.card (L ≃ₐ[ℚ] L) := ⟨_, rfl⟩
  have hIsRat_2 : (N₁ : ℝ) ≤ T := by rw [hN₁, schemeInProof_20]; exact hdT
  have hOneLeIffNeZeroIdentity_5 : 1 ≤ N₁ := by rw [hN₁]; exact Fintype.card_pos
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 30 * (c₂ + 10) := ⟨_, rfl⟩
  have hPowEqPowMul_11 : (sc₂.T ^ (c₂ + 10))⁻¹ = (T ^ K)⁻¹ := by rw [hT2Impl, ← pow_mul, hK]
  have hTK : (1 : ℝ) ≤ T ^ K := one_le_pow₀ coefficientNormInProof
  have he₀ : 0 < (sc₂.T ^ (c₂ + 10))⁻¹ := by rw [hPowEqPowMul_11]; positivity
  have hOneBound_35 : (sc₂.T ^ (c₂ + 10))⁻¹ ≤ 1 := by rw [hPowEqPowMul_11]; exact inv_le_one_of_one_le₀ hTK
  have hXBound_5 : ((sc₂.T ^ (c₂ + 10))⁻¹)⁻¹ ≤ X₁ := by rw [hPowEqPowMul_11, inv_inv]; exact hPowEqPowLePowRight_106 K (by omega)
  have hPowEqPowMul_5 : sc₂.T ^ cH = T ^ (30 * cH) := by rw [hT2Impl, ← pow_mul]
  have hR₀ : 1 ≤ sc₂.T ^ cH := by rw [hPowEqPowMul_5]; exact one_le_pow₀ coefficientNormInProof
  have hXBound_6 : sc₂.T ^ cH ≤ X₁ := by rw [hPowEqPowMul_5]; exact hPowEqPowLePowRight_106 _ (by omega)
  have hPowBound_119 : g.β * sc₂.T ^ cH ≤ g.β * X₁ ^ 8 :=
    mul_le_mul_of_nonneg_left (hXBound_6.trans (le_self_pow₀ (by linarith) (by norm_num))) (by linarith)
  have cardInProof_133 : g.β * X₁ ^ 20 ≤ sc.ω.Λ := by rw [addSubMapInProof_2, ← pow_mul]; exact hbig _ (by omega)
  have hCastNonnegIdentity_7 : 0 ≤ g.β * sc₂.T ^ cH := mul_nonneg (by linarith) (by linarith)
  have hinImpl : ∀ i, w.IsHomogeneousSubalgebraCondition (boxSum Finset.univ fun τ' => x i τ') (X₁ ^ 3) (g.β * X₁ ^ 10)
      (20 * N₁ * (sc₂.T ^ (c₂ + 10))⁻¹) ∧ (boxSum Finset.univ fun τ' => x i τ').firstMoment = 0 := by
    intro i
    have hm : ∀ τ' ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), (x i τ').firstMoment = 0 := by
      intro τ' _
      rcases hx i τ' with h0 | ⟨hN, -⟩
      · rw [h0]; exact (Ext.IsRat.aevalIff : w.IsRat 0 0 0).mean
      · exact valueEqZero_92 hN
    have ha : ∀ τ' ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
        w.IsHomogeneousSubalgebraCondition (x i τ') (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) (sc₂.T ^ (c₂ + 10))⁻¹ := by
      intro τ' _
      rcases hx i τ' with h0 | ⟨-, h⟩
      · rw [h0]; exact InvEqOneDivCardAutEqFinrankTheory.approxEqZero w (by linarith) hCastNonnegIdentity_7 he₀.le
      · exact h
    exact ⟨InvEqOneDivCardAutEqFinrankTheory.spanInProof_8 w Finset.univ (N := N₁) (Finset.card_univ.trans hN₁.symm).le hOneLeIffNeZeroIdentity_5 (fun τ' => x i τ') sc.ω hω
      hX₁ hβ hR₀ hXBound_6 (hIsRat_2.trans hLeSelfPowIdentity_11) (hdT.trans hLeSelfPowIdentity_11) (hcTImpl.trans hLeSelfPowIdentity_11) he₀ hOneBound_35 hXBound_5 hCastNonnegIdentity_7 hPowBound_119 cardInProof_133 hm ha,
      InvEqOneDivCardAutEqFinrankTheory.spanEqZero_12 w _ _ hm⟩
  obtain ⟨X₂, addSubMapInProof⟩ : ∃ X : ℝ, X = X₁ ^ 3 := ⟨_, rfl⟩
  have hLeAddLeftIdentity_4 : 1 ≤ X₁ := by linarith
  have hLeSelfPowIdentity_14 : X₁ ≤ X₂ := by rw [addSubMapInProof]; exact le_self_pow₀ hLeAddLeftIdentity_4 (by norm_num)
  have hX₂ : 100 ≤ X₂ := hX₁.trans hLeSelfPowIdentity_14
  have hPowMulIdentity : X₂ = T ^ (M * 3) := by rw [addSubMapInProof, addSubMapInProof_2, ← pow_mul]
  obtain ⟨N₂, hMaxCard_2⟩ : ∃ N : ℕ, N = Fintype.card ι + 1 := ⟨_, rfl⟩
  have hPowEqBy_183 : (N₂ : ℝ) ≤ 2 * T ^ 4 := by
    rw [hMaxCard_2]; push_cast
    have : (1 : ℝ) ≤ T ^ 4 := one_le_pow₀ coefficientNormInProof
    linarith
  have hByIdentity_251 : (N₂ : ℝ) ≤ X₂ := by
    have p1 : 2 * T ^ 4 ≤ T * T ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have p2 : T * T ^ 4 = T ^ 5 := by ring
    have p3Impl : T ^ 5 ≤ T ^ (M * 3) := pow_le_pow_right₀ coefficientNormInProof (by omega)
    rw [hPowMulIdentity]; linarith
  have hPowBound_89 : 1 ≤ X₁ ^ 3 := one_le_pow₀ hLeAddLeftIdentity_4
  have memComplSingletonIff : (1 : ℝ) ≤ 20 * N₁ := by
    have : (1 : ℝ) ≤ N₁ := by exact_mod_cast hOneLeIffNeZeroIdentity_5
    linarith
  have hbEq_2 : 0 < 20 * N₁ * (sc₂.T ^ (c₂ + 10))⁻¹ := by positivity
  have hPowEqBy_209 : 20 * N₁ * (sc₂.T ^ (c₂ + 10))⁻¹ ≤ 1 := by
    rw [hPowEqPowMul_11]
    have p1 : (20 : ℝ) * N₁ ≤ T ^ 2 := by nlinarith
    have p2 : T ^ 2 ≤ T ^ K := pow_le_pow_right₀ coefficientNormInProof (by omega)
    have p3Impl : (0 : ℝ) < T ^ K := by positivity
    rw [← div_eq_mul_inv, div_le_one p3Impl]
    linarith
  have hPowEqBy_226 : (20 * N₁ * (sc₂.T ^ (c₂ + 10))⁻¹)⁻¹ ≤ X₂ := by
    have p1 : (sc₂.T ^ (c₂ + 10))⁻¹ ≤ 20 * N₁ * (sc₂.T ^ (c₂ + 10))⁻¹ := le_mul_of_one_le_left he₀.le memComplSingletonIff
    exact ((inv_anti₀ he₀ p1).trans hXBound_5).trans hLeSelfPowIdentity_14
  have hValueNeZero_53 : 0 ≤ g.β * X₁ ^ 10 := mul_nonneg (by linarith) (by positivity)
  have hPowEqBy_173 : g.β * X₁ ^ 10 ≤ g.β * X₂ ^ 8 := by
    rw [addSubMapInProof, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hLeAddLeftIdentity_4 (by norm_num)) (by linarith)
  have cardInProof_135 : g.β * X₂ ^ 20 ≤ sc.ω.Λ := by rw [hPowMulIdentity, ← pow_mul]; exact hbig _ (by omega)
  have hout := InvEqOneDivCardAutEqFinrankTheory.spanInProof_8 w Finset.univ (N := N₂) (by rw [Finset.card_univ]; omega) (by omega)
    (fun i => boxSum Finset.univ fun τ' => x i τ') sc.ω hω hX₂ hβ hPowBound_89 addSubMapInProof.ge hByIdentity_251
    (hdT.trans (hLeSelfPowIdentity_11.trans hLeSelfPowIdentity_14)) (hcTImpl.trans (hLeSelfPowIdentity_11.trans hLeSelfPowIdentity_14)) hbEq_2 hPowEqBy_209 hPowEqBy_226 hValueNeZero_53 hPowEqBy_173 cardInProof_135
    (fun i _ => (hinImpl i).2) (fun i _ => (hinImpl i).1)
  have sqrtInProof_24 : X₂ ^ 3 ≤ T ^ c := by rw [hPowMulIdentity, ← pow_mul]; exact pow_le_pow_right₀ coefficientNormInProof (by omega)
  have hRootInProof_5 : g.β * X₂ ^ 10 ≤ g.β * T ^ c := by
    rw [hPowMulIdentity, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof (by omega)) (by linarith)
  have hA : 400 * (N₂ : ℝ) * N₁ * T ^ 20 ≤ T ^ K := by
    have p1 : (N₂ : ℝ) * N₁ ≤ 2 * T ^ 4 * T := mul_le_mul hPowEqBy_183 hIsRat_2 (by positivity) (by positivity)
    have p2 : (800 : ℝ) ≤ T ^ 2 := by nlinarith
    have p3Impl : T ^ 27 ≤ T ^ K := pow_le_pow_right₀ coefficientNormInProof (by omega)
    calc 400 * (N₂ : ℝ) * N₁ * T ^ 20 = 400 * ((N₂ : ℝ) * N₁) * T ^ 20 := by ring
      _ ≤ 400 * (2 * T ^ 4 * T) * T ^ 20 := by gcongr
      _ = 800 * T ^ 25 := by ring
      _ ≤ T ^ 2 * T ^ 25 := by gcongr
      _ = T ^ 27 := by ring
      _ ≤ T ^ K := p3Impl
  have realInProof_64 : 20 * (N₂ : ℝ) * (20 * N₁ * (sc₂.T ^ (c₂ + 10))⁻¹) ≤ (T ^ 20)⁻¹ := by
    rw [hPowEqPowMul_11, show 20 * (N₂ : ℝ) * (20 * N₁ * (T ^ K)⁻¹) = 400 * N₂ * N₁ / T ^ K by ring, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono w hout sqrtInProof_24 hRootInProof_5 realInProof_64

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CoeffCondition

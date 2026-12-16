module
public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.ResidueBoxFamilies.OrderReduction.ExistsNeZeroLog
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.OrderReduction.ActAevalIff
public import P.ResidueBoxFamilies.UniformVariables.ActMemRange
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict
public import P.ResidueBoxFamilies.UniformVariables.FamGtCard2
public import P.ResidueBoxFamilies.OrderReduction.PowLeExp

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.BijectiveByContradictionTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.Pair

theorem neZeroLeLog_13 (hH : NeZeroMeasurableConditionCondition) : ∃ C c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl hMap : ℕ),
      PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap →
    ∀ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), Function.Injective (matrixInProof_47 𝓔 N) →
    ∀ qInProof : ℝ, (∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) → Real.log qInProof ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, qInProof * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : matrixInProof_2 κ m, w.AtTopMeasureCondition sc (Q α.2) (icoIndicator_2 g i₀ kl hMap α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N₁ →
    (∀ (α : matrixInProof_2 κ m) (Q₂ : ℕ) [NeZero Q₂], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ →
      Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.AtTopMeasureCondition sc Q₂ (icoIndicator_2 g i₀ kl hMap α))) →
    ∀ ζ : ∀ α : matrixInProof_2 κ m, NeZeroFamZModCellData w sc N₁ (icoIndicator_2 g i₀ kl hMap α), (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) →
      Le (fun (p : AffineHeightSubfieldCondition (κ := κ) Q × CoeffEvalCondition 𝓔 N) (D : matrixInProof_2 κ m → ZMod N₁) => (p.1, zMod_15 p.2 D))
        (FamilyOperations.distDistBound 1 Prod.fst (FamilyOperations.comapSubmodule (fun p : AffineHeightSubfieldCondition (κ := κ) Q × CoeffEvalCondition 𝓔 N => zMod_19 1 p.1 p.2) zModToFun
          (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)))
        (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) (ResidueFamilyEstimates.oneInProof sc 5) := by
  refine ⟨0, 4000, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl hMap hS 𝓔 hinj qInProof hToRingEquivEqBy hLogLePow_15 Q _ hQ hLogLePow_11 J N₁ _ hN₁ hN₁' hsup ζ hζ
  rcases 𝓔.eq_empty_or_nonempty with toNatInProof_18 | toNatInProof_18
  · have hE0 : IsEmpty (CoeffEvalCondition 𝓔 N) := ⟨fun x => by have h := x.1.2; simp [toNatInProof_18] at h⟩
    refine ⟨fun D => ⟨fun a => isEmptyElim a, fun a => isEmptyElim a⟩, fun A X _ => ?_⟩
    exact isEmptyElim (A (Classical.arbitrary _))
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hΘ : (100 : ℝ) ≤ Θ := hS.leTransLe
  have hPowEqPowPos_2 : Θ ^ 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hS.hPowBound_7 (show (0 : ℝ) ≤ 1 / 1000 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h
    have e4 : ((4000 : ℕ) : ℝ) * (1 / 1000) = ((4 : ℕ) : ℝ) := by norm_num
    rw [e4, Real.rpow_natCast] at h
    exact h
  have hcard : (Fintype.card (matrixInProof_2 κ m) : ℝ) ≤ Θ ^ 4 := by
    have hc : Fintype.card (matrixInProof_2 κ m) = κ * (m + 1) := by simp [matrixInProof_2, Fintype.card_prod, Fintype.card_fin]
    rw [hc]; push_cast
    have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.hMLeR) hS.r_le
    have hk : (κ : ℝ) ≤ Θ := hS.realInProof_6
    have hk0Impl : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    have h1 := mul_le_mul hk (show (m : ℝ) + 1 ≤ Θ + 1 by linarith) (by positivity) (by linarith)
    have h2 : Θ * (Θ + 1) ≤ Θ ^ 4 := by
      have : Θ + 1 ≤ Θ ^ 3 := by nlinarith [sq_nonneg Θ]
      calc Θ * (Θ + 1) ≤ Θ * Θ ^ 3 := mul_le_mul_of_nonneg_left this (by linarith)
        _ = Θ ^ 4 := by ring
    linarith
  have hTleImpl : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ 10 := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hPowEqBy_682 : ∀ i, (N₁ : ℝ) * sc.T ^ 10 ≤ Q i := by
    intro i
    obtain ⟨e, he⟩ := toNatInProof_18
    have hOneStrictBound_3 : 0 < κ := by rw [hS.hPowIdentity]; exact Nat.ceil_pos.mpr (by have := hS.ε_pos; positivity)
    have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
    have tendstoGtAtTop := hToRingEquivEqBy (⟨e, he⟩, fun _ => 0) (⟨0, hOneStrictBound_3⟩, 0)
    have r1 := hToRingEquivEqBy (⟨e, he⟩, fun _ => ((N - 1 : ℕ) : ZMod N)) (⟨0, hOneStrictBound_3⟩, 0)
    simp only [matrixInProof_47, ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.sub_lt hN1 one_pos)] at tendstoGtAtTop r1
    push_cast [Nat.cast_sub hN1] at tendstoGtAtTop r1
    have hR : (N : ℝ) - 1 ≤ 2 * qInProof := by
      rw [abs_le] at tendstoGtAtTop r1; linarith [tendstoGtAtTop.1, tendstoGtAtTop.2, r1.1, r1.2]
    have hLeTransIdentity_66 : 0 ≤ qInProof := le_trans (abs_nonneg _) tendstoGtAtTop
    have hOneLeIffNeZeroIdentity_5 : (1 : ℝ) ≤ N₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N₁)
    have hExpBound_10 : sc.T ≤ sc.T ^ 10 := le_self_pow₀ coefficientNormInProof (by norm_num)
    have hcoordEach_2 : sc.T ≤ sc.T ^ 4000 := le_self_pow₀ coefficientNormInProof (by norm_num)
    have cardInProof_125 : sc.T ^ 10 ≤ N₁ * sc.T ^ 10 := le_mul_of_one_le_left (by positivity) hOneLeIffNeZeroIdentity_5
    have matroidInProof_2 : qInProof * 4 ≤ qInProof * sc.T ^ 4000 := mul_le_mul_of_nonneg_left (by linarith [sc.tEqLeSelfPowLe]) hLeTransIdentity_66
    linarith [hQ i, sc.tEqLeSelfPowLe]
  have hLogLePow_19 : ∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) := fun i =>
    (hLogLePow_11 i).trans (by have := Real.rpow_nonneg (show (0 : ℝ) ≤ sc.T by linarith [sc.tEqLeSelfPowLe]) (1 / 1000 : ℝ); linarith)
  have hAlgebraMapNeMapNeZero_2 : (0 : ℝ) < sc.T := by linarith
  have hCardEqBy_14 : (10 : ℝ) ^ 8 ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 4]) hPowEqPowPos_2
  have hExpBound_10 : sc.T ^ 10 = (sc.T ^ (1 / 1000 : ℝ)) ^ 10000 := by
    rw [← Real.rpow_natCast (sc.T ^ (1 / 1000 : ℝ)), ← Real.rpow_mul hAlgebraMapNeMapNeZero_2.le, ← Real.rpow_natCast]
    norm_num
  have hT2Impl : sc.T ^ (1 / 2000 : ℝ) = √(sc.T ^ (1 / 1000 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hAlgebraMapNeMapNeZero_2.le]; norm_num
  have h1 : ∀ α : matrixInProof_2 κ m, Le (ResidueFamilyEstimates.zMod_29 (Q α.2) N₁) (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl (ζ α).toFamImpl (ResidueFamilyEstimates.oneInProof sc 1) := by
    intro α
    have hq : (0 : ℝ) < Q α.2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α.2))
    obtain ⟨hA, hB, hC, hD⟩ := powLeExp_20 hCardEqBy_14 hq (hLogLePow_11 α.2)
    have : NeZero ⌊Real.exp (sc.T ^ (1 / 1000 : ℝ))⌋₊ := ⟨by omega⟩
    obtain ⟨J₂⟩ := hsup α ⌊Real.exp (sc.T ^ (1 / 1000 : ℝ))⌋₊ (by rw [hT2Impl]; exact hC) hB
    exact ArtinLSeries.ResidueFamilyEstimates.zMod_52 (fun _ _ => le_rfl) (J α) (J α) (by rw [hExpBound_10]; exact hA) hB J₂ (hζ α)
      (hPowEqBy_682 α.2) (hLogLePow_19 α.2) hE.subfieldIdentity_2
  have h2 := ArtinLSeries.FamilyOperations.actGt_2 h1
  have hbal_2 := zModToFun (κ := κ) (m := m) (N := N) (𝓔 := 𝓔) (Q := Q)
  set F : FamImpl w (AffineHeightSubfieldCondition (κ := κ) Q) := FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl with hF
  set f : AffineHeightSubfieldCondition (κ := κ) Q × CoeffEvalCondition 𝓔 N → AffineHeightSubfieldCondition (κ := κ) Q := fun p => zMod_19 1 p.1 p.2 with hf
  let wrap : CoeffEvalCondition 𝓔 N → (matrixInProof_2 κ m → ZMod N₁) → matrixInProof_2 κ m → ℕ := fun x D α =>
    if N ≤ (x.2 α).val + (D α).val then N else 0
  let matrixZMod_48 : AffineHeightSubfieldCondition (κ := κ) Q × CoeffEvalCondition 𝓔 N → (matrixInProof_2 κ m → ZMod N₁) → AffineHeightSubfieldCondition (κ := κ) Q × CoeffEvalCondition 𝓔 N := fun p D =>
    (fun α => p.1 α + ((wrap p.2 D α : ℕ) : ZMod (Q α.2)), zMod_15 p.2 D)
  have hNatAbs : N₁ ≤ N := by
    have hEncardEqLtOfLeOfLt : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ coefficientNormInProof
    have : (N₁ : ℝ) ≤ N := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hEncardEqLtOfLeOfLt) hN₁
    exact_mod_cast this
  have hBijectiveEqBy_3 : ∀ D, Function.Bijective fun p => matrixZMod_48 p D := by
    intro D
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · have e2 : zMod_15 p.2 D = zMod_15 q.2 D := congrArg Prod.snd h
      have e1 := congrArg Prod.fst h
      have hx : p.2 = q.2 := by
        simp only [zMod_15, Prod.mk.injEq] at e2
        refine Prod.ext e2.1 (funext fun α => ?_)
        have := congrFun e2.2 α
        simp only [zMod_2] at this
        exact add_right_cancel this
      refine Prod.ext (funext fun α => ?_) hx
      have := congrFun e1 α
      simp only [matrixZMod_48, hx] at this
      exact add_right_cancel this
    · set x : CoeffEvalCondition 𝓔 N := (q.2.1, fun α => q.2.2 α - ((D α).val : ZMod N)) with hxdef
      have hsx : zMod_15 x D = q.2 := by
        refine Prod.ext rfl (funext fun α => ?_)
        simp [x, zMod_15, zMod_2]
      refine ⟨(fun α => q.1 α - ((wrap x D α : ℕ) : ZMod (Q α.2)), x), ?_⟩
      refine Prod.ext (funext fun α => ?_) hsx
      simp [matrixZMod_48]
  have hkeyImpl : ∀ (ξ : ZMod N) (d : ZMod N₁),
      (ξ + ((d.val : ℕ) : ZMod N)).val + (if N ≤ ξ.val + d.val then N else 0) = ξ.val + d.val := by
    intro ξ d
    have hξ : ξ.val < N := ZMod.val_lt ξ
    have hd : d.val < N := lt_of_lt_of_le (ZMod.val_lt d) hNatAbs
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hd]
    split_ifs with h
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      simp
  have hcomm : ∀ p D, f (matrixZMod_48 p D) = (fun α => ResidueFamilyEstimates.zMod_29 (Q α.2) N₁ (f p α) (D α)) := by
    intro p D
    funext α
    have hk := congrArg (fun n : ℕ => (n : ZMod (Q α.2))) (hkeyImpl (p.2.2 α) (D α))
    push_cast at hk
    simp only [f, matrixZMod_48, wrap, zMod_19, zMod_15, zMod_2, matrixInProof_47, ResidueFamilyEstimates.zMod_29, one_mul]
    push_cast
    linear_combination hk
  have h3 := ArtinLSeries.FamilyOperations.ActHcommTheory.actComapSubmodule h2 hbal_2 hBijectiveEqBy_3 hcomm
  let matrixIdentity_742 : AffineHeightSubfieldCondition (κ := κ) Q × CoeffEvalCondition 𝓔 N → (matrixInProof_2 κ m → ZMod N₁) → AffineHeightSubfieldCondition (κ := κ) Q × CoeffEvalCondition 𝓔 N := fun p D =>
    (p.1, zMod_15 p.2 D)
  have hshift : ∀ D : matrixInProof_2 κ m → ZMod N₁, Function.Bijective fun x : CoeffEvalCondition 𝓔 N => zMod_15 x D := by
    intro D
    refine ⟨fun x y h => ?_, fun y => ⟨(y.1, fun α => y.2 α - ((D α).val : ZMod N)), ?_⟩⟩
    · simp only [zMod_15, Prod.mk.injEq] at h
      refine Prod.ext h.1 (funext fun α => ?_)
      have := congrFun h.2 α
      simp only [zMod_2] at this
      exact add_right_cancel this
    · refine Prod.ext rfl (funext fun α => ?_)
      simp [zMod_15, zMod_2]
  have hBijectiveEqBy : ∀ D, Function.Bijective fun p => matrixIdentity_742 p D := by
    intro D
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · have e1 := congrArg Prod.fst h
      have e2 := congrArg Prod.snd h
      exact Prod.ext e1 ((hshift D).1 e2)
    obtain ⟨x, hx⟩ := (hshift D).2 q.2
    exact ⟨(q.1, x), Prod.ext rfl hx⟩
  set τ : ℝ := (Fintype.card (matrixInProof_2 κ m) : ℝ) * N₁ / N with matrixInProof_982
  have inlInProof_57 : 0 ≤ τ := by positivity
  have hτ1 : τ ≤ 1 := by
    have inlInr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    rw [matrixInProof_982, div_le_one inlInr]
    calc (Fintype.card (matrixInProof_2 κ m) : ℝ) * N₁ ≤ sc.T ^ 10 * N₁ :=
          mul_le_mul_of_nonneg_right (hcard.trans (hPowEqPowPos_2.trans hTleImpl)) (Nat.cast_nonneg _)
      _ ≤ N := by linarith [hN₁]
  have hτ : (((Finset.univ.filter fun p : (AffineHeightSubfieldCondition (κ := κ) Q × CoeffEvalCondition 𝓔 N) × (matrixInProof_2 κ m → ZMod N₁) =>
      matrixIdentity_742 p.1 p.2 ≠ matrixZMod_48 p.1 p.2).card : ℝ) ≤
      τ * (Fintype.card (AffineHeightSubfieldCondition (κ := κ) Q × CoeffEvalCondition 𝓔 N) * Fintype.card (matrixInProof_2 κ m → ZMod N₁))) := by
    classical
    have inlInr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hα : ∀ α : matrixInProof_2 κ m, ((Finset.univ.filter fun q : (AffineHeightSubfieldCondition (κ := κ) Q × CoeffEvalCondition 𝓔 N) × (matrixInProof_2 κ m → ZMod N₁) =>
        N ≤ (q.1.2.2 α).val + (q.2 α).val).card : ℝ) ≤
        N₁ * (Fintype.card (AffineHeightSubfieldCondition (κ := κ) Q × CoeffEvalCondition 𝓔 N) * Fintype.card (matrixInProof_2 κ m → ZMod N₁)) / N := by
      intro α
      have h := univLeCard_22 N N₁ (fun q : (AffineHeightSubfieldCondition (κ := κ) Q × CoeffEvalCondition 𝓔 N) × (matrixInProof_2 κ m → ZMod N₁) => q.1.2.2 α)
        (fun q => (q.2 α).val) (fun q => (ZMod.val_lt _).le)
        (fun t q => ((q.1.1, (q.1.2.1, q.1.2.2 + Pi.single α t)), q.2)) ?_ ?_ (fun _ _ => rfl)
      · rw [Fintype.card_prod] at h
        rw [le_div_iff₀ inlInr]
        have h' := (Nat.cast_le (α := ℝ)).mpr h
        push_cast at h'
        linarith
      · intro t
        refine ⟨fun a b h => ?_, fun b => ⟨((b.1.1, (b.1.2.1, b.1.2.2 - Pi.single α t)), b.2), ?_⟩⟩
        · simp only [Prod.mk.injEq, add_left_inj] at h
          exact Prod.ext (Prod.ext h.1.1 (Prod.ext h.1.2.1 h.1.2.2)) h.2
        · simp
      · intro t q; simp
    have hsub : (Finset.univ.filter fun p : (AffineHeightSubfieldCondition (κ := κ) Q × CoeffEvalCondition 𝓔 N) × (matrixInProof_2 κ m → ZMod N₁) =>
        matrixIdentity_742 p.1 p.2 ≠ matrixZMod_48 p.1 p.2) ⊆ Finset.univ.biUnion fun α : matrixInProof_2 κ m =>
        Finset.univ.filter fun q : (AffineHeightSubfieldCondition (κ := κ) Q × CoeffEvalCondition 𝓔 N) × (matrixInProof_2 κ m → ZMod N₁) =>
          N ≤ (q.1.2.2 α).val + (q.2 α).val := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hq ⊢
      refine Classical.byContradiction fun hc => hq (Prod.ext (funext fun α => ?_) rfl)
      simp [matrixIdentity_742, matrixZMod_48, wrap, show ¬ N ≤ (q.1.2.2 α).val + (q.2 α).val from fun h => hc ⟨α, h⟩]
    have h1 : ((Finset.univ.filter fun p : (AffineHeightSubfieldCondition (κ := κ) Q × CoeffEvalCondition 𝓔 N) × (matrixInProof_2 κ m → ZMod N₁) =>
        matrixIdentity_742 p.1 p.2 ≠ matrixZMod_48 p.1 p.2).card : ℝ) ≤ ∑ α : matrixInProof_2 κ m,
        ((Finset.univ.filter fun q : (AffineHeightSubfieldCondition (κ := κ) Q × CoeffEvalCondition 𝓔 N) × (matrixInProof_2 κ m → ZMod N₁) =>
          N ≤ (q.1.2.2 α).val + (q.2 α).val).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    refine (h1.trans (Finset.sum_le_sum fun α _ => hα α)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, matrixInProof_982]
    ring
  have hCardEqCardLeOfInjective : (Fintype.card (matrixInProof_2 κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hcard.trans hPowEqPowPos_2
  have conjInProof_2 := ArtinLSeries.ResidueFamilyEstimates.famGtCard hE.subfieldIdentity_2 hCardEqCardLeOfInjective (fun α => hLogLePow_19 α.2) J le_rfl
  have hM := ArtinLSeries.FamilyOperations.comapSubmodule_4 hbal_2 conjInProof_2
  have h4 := ArtinLSeries.FamilyOperations.actInProof_9 h3 hBijectiveEqBy inlInProof_57 hτ1 (by convert hτ) hM
  have h5 := ArtinLSeries.FamilyOperations.ActHcommTheory.actAevalIff_2 (w := w) (Δ := matrixInProof_2 κ m → ZMod N₁) hBijectiveEqBy 1
    (Prod.fst : AffineHeightSubfieldCondition (κ := κ) Q × CoeffEvalCondition 𝓔 N → AffineHeightSubfieldCondition (κ := κ) Q) (fun _ _ => rfl)
  have h6Impl := ArtinLSeries.FamilyOperations.eNNRealBound h4 h5
  have hn1 : FamilyOperations.CondSuccCondition (FamilyOperations.add (FamilyOperations.comapSubmodule f hbal_2 F) (FamilyOperations.distDistBound 1 Prod.fst FamilyOperations.aevalIff))
      (FamilyOperations.distDistBound 1 Prod.fst (FamilyOperations.comapSubmodule f hbal_2 F)) 0 := by
    intro X _
    simp [FamilyOperations.add, FamImpl.famInProof_4, FamilyOperations.distDistBound, FamilyOperations.aevalIff, xIdentity]
  have hn2 : FamilyOperations.CondSuccCondition (FamilyOperations.add (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) FamilyOperations.aevalIff) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) 0 := by
    intro X _
    simp [FamilyOperations.add, FamImpl.famInProof_4, FamilyOperations.aevalIff, boxEqTop]
  have h7 := ArtinLSeries.FamilyOperations.actInProof_2 (ArtinLSeries.FamilyOperations.actInProof_3 h6Impl hn1) hn2
  refine ⟨h7.1, fun A X modInProof => (h7.2 A X modInProof).trans ?_⟩
  have he1 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 1 := by unfold ResidueFamilyEstimates.oneInProof; positivity
  have hsum : √(∑ _α : matrixInProof_2 κ m, ResidueFamilyEstimates.oneInProof sc 1 ^ 2) = ResidueFamilyEstimates.oneInProof sc 1 * √(Fintype.card (matrixInProof_2 κ m) : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq he1, mul_comm]
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hu : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hCardEqBy_69 : τ ≤ sc.T ^ (-9 : ℝ) := by
    have inlInr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hPowEqRpowNonneg_2 : sc.T ^ (-9 : ℝ) * sc.T ^ 10 = sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hT0Impl]; norm_num
    rw [matrixInProof_982, div_le_iff₀ inlInr]
    have hProdNeZeroIffDistinct_2 : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg _
    have hp : 0 ≤ sc.T ^ (-9 : ℝ) := Real.rpow_nonneg hT0Impl.le _
    calc (Fintype.card (matrixInProof_2 κ m) : ℝ) * N₁ ≤ sc.T * N₁ :=
          mul_le_mul_of_nonneg_right (hCardEqCardLeOfInjective.trans hu) hProdNeZeroIffDistinct_2
      _ = sc.T ^ (-9 : ℝ) * (N₁ * sc.T ^ 10) := by
          rw [show sc.T ^ (-9 : ℝ) * (N₁ * sc.T ^ 10) = (sc.T ^ (-9 : ℝ) * sc.T ^ 10) * N₁ by ring, hPowEqRpowNonneg_2]
      _ ≤ sc.T ^ (-9 : ℝ) * N := mul_le_mul_of_nonneg_left hN₁ hp
  have hS : ∑ α : matrixInProof_2 κ m, Real.log (Q α.2) ≤ sc.T := by
    calc ∑ α : matrixInProof_2 κ m, Real.log (Q α.2) ≤ ∑ _α : matrixInProof_2 κ m, sc.T ^ (1 / 1000 : ℝ) :=
          Finset.sum_le_sum fun α _ => hLogLePow_19 α.2
      _ = (Fintype.card (matrixInProof_2 κ m) : ℝ) * sc.T ^ (1 / 1000 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right hCardEqCardLeOfInjective (Real.rpow_nonneg hT0Impl.le _)
      _ = sc.T ^ (2 / 1000 : ℝ) := by rw [← Real.rpow_add hT0Impl]; norm_num
      _ ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hfin := powLeMul_11 hE.subfieldIdentity_2 hCardEqCardLeOfInjective inlInProof_57 hCardEqBy_69 hS
  rw [hsum]
  linarith

end ArtinLSeries.Filter.BijectiveByContradictionTheory

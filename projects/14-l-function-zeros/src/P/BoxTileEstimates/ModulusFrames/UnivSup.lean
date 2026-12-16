module
public import P.BoxTileEstimates.ModulusFrames.Frame
public import P.BoxTileEstimates.ModulusFrames.ZModGtSpanUniv
public import P.BoxTileEstimates.ModulusFrames.InjectiveBound
public import P.BoxTileEstimates.ModulusFrames.SubmoduleIdentity
public import P.BoxTileEstimates.ModulusFrames.OneLeLog
public import P.BoxTileEstimates.TiledBoxFamilies.NeZeroFamZModCellData
public import P.BoxTileEstimates.ModulusFrames.HexDifNeg
public import P.BoxTileEstimates.ModulusFrames.SubmoduleMemCoprime
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.BoxTileEstimates.ModulusFrames.NeZeroMemPow
public import P.BoxTileEstimates.ModulusFrames.NeZeroMemPow4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

namespace SqrtFrameTheory

section Helpers

variable (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ) (q q' submoduleInProof_35 : σ → ℕ)
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (submoduleInProof_35 α)]

theorem submoduleInProof_588 : SubmoduleCondition_3 (onePointSubfield_5 N ch q q' submoduleInProof_35) := by
  intro c
  let e : {p : MatrixDimDimData N ch q submoduleInProof_35 × finrankIdentityLowRange N ch q q' // onePointSubfield_5 N ch q q' submoduleInProof_35 p = c} ≃
      (∀ k : {k : σ × Fin N // k.1 ∈ ch}, ZMod (submoduleInProof_35 k.1.1)) ×
        (∀ k : {k : σ × Fin N // k.1 ∈ ch}, ZMod (q' k.1.1)) :=
    { toFun := fun p => (fun k => (p.1.1 k).2, p.1.2.1)
      invFun := fun ex => ⟨(fun k => (c k.1 - (((ex.1 k).val : ℕ) : ZMod (q k.1.1)) -
          ((submoduleInProof_35 k.1.1 * (ex.2 k).val : ℕ) : ZMod (q k.1.1)), ex.1 k), ex.2, fun k => c k.1), by
        funext k
        by_cases h : k.1 ∈ ch
        · simp only [onePointSubfield_5, dif_pos h]
          abel
        · simp only [onePointSubfield_5, dif_neg h]⟩
      left_inv := by
        rintro ⟨⟨C, X', Z⟩, rfl⟩
        refine Subtype.ext (Prod.ext (funext fun k => Prod.ext ?_ rfl) (Prod.ext rfl (funext fun k => ?_)))
        · simp only [onePointSubfield_5, dif_pos k.2]
          abel
        · simp only [onePointSubfield_5, dif_neg k.2]
      right_inv := fun ex => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.piEquivPiSubtypeProd (fun k : σ × Fin N => k.1 ∈ ch) fun k => ZMod (q k.1))]
  simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card]
  rw [Finset.prod_mul_distrib]
  ring

theorem toFunInvFunMap_4 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] : SubmoduleCondition_3 (Prod.fst : Γ × Δ → Γ) := by
  intro c
  let e : {p : Γ × Δ // p.1 = c} ≃ Δ :=
    { toFun := fun p => p.1.2
      invFun := fun d => ⟨(c, d), rfl⟩
      left_inv := by
        rintro ⟨⟨a, d⟩, rfl⟩
        rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem sumLeLog_15 {σ : Type} [DecidableEq σ] {m : ℕ} (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ)
    (ch : Finset σ) (hA : ∀ j, A j ⊆ ch) (d L : σ → ℝ) (hd : ∀ α, 0 ≤ d α)
    (hL : ∀ α ∈ ch, L α ≤ Real.log (univFilter_6 Q A α)) :
    ∑ α ∈ ch, d α * L α ≤ ∑ j, Real.log (Q j) * ∑ α ∈ A j, d α := by
  have hsplit : ∀ α, Real.log (univFilter_6 Q A α) =
      ∑ j ∈ Finset.univ.filter (fun j => α ∈ A j), Real.log (Q j) := by
    intro α
    unfold univFilter_6
    rw [Nat.cast_prod, Real.log_prod]
    intro j _
    exact_mod_cast (Q j).2.ne_zero
  calc ∑ α ∈ ch, d α * L α ≤ ∑ α ∈ ch, d α * Real.log (univFilter_6 Q A α) :=
        Finset.sum_le_sum fun α hα => mul_le_mul_of_nonneg_left (hL α hα) (hd α)
    _ = ∑ α ∈ ch, ∑ j ∈ Finset.univ.filter (fun j => α ∈ A j), d α * Real.log (Q j) := by
        simp only [hsplit, Finset.mul_sum]
    _ = ∑ j, ∑ α ∈ A j, d α * Real.log (Q j) := by
        rw [Finset.sum_comm' (t' := Finset.univ) (s' := A)]
        intro α j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        exact ⟨fun h => h.2, fun h => ⟨hA j h, h⟩⟩
    _ = ∑ j, Real.log (Q j) * ∑ α ∈ A j, d α := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => mul_comm _ _

end Helpers

end SqrtFrameTheory

section RedData

variable (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ) (q q' submoduleInProof_35 : σ → ℕ)

abbrev ZModSubmoduleCarrier : Type := ∀ k : {k : σ × Fin N // k.1 ∈ ch}, ZMod (q k.1.1) × ZMod (submoduleInProof_35 k.1.1)

abbrev ZModCarrier_4 : Type :=
  (∀ k : {k : σ × Fin N // k.1 ∈ ch}, ZMod (q' k.1.1)) × (∀ k : {k : σ × Fin N // k.1 ∉ ch}, ZMod (q k.1.1))

def zMod_74 (p : ZModSubmoduleCarrier N ch q submoduleInProof_35 × ZModCarrier_4 N ch q q') : ∀ k : σ × Fin N, ZMod (q k.1) := fun k =>
  if h : k.1 ∈ ch then
    (p.1 ⟨k, h⟩).1 + (((p.1 ⟨k, h⟩).2.val : ℕ) : ZMod (q k.1)) + ((submoduleInProof_35 k.1 * (p.2.1 ⟨k, h⟩).val : ℕ) : ZMod (q k.1))
  else p.2.2 ⟨k, h⟩

variable [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (submoduleInProof_35 α)]

theorem zModGt_28 (Z : MixedSampleSpace → ZModSubmoduleCarrier N ch q submoduleInProof_35 × ZModCarrier_4 N ch q q') (hZImpl : IsUniformLocal Z) :
    IsUniformLocal fun o => zMod_74 N ch q q' submoduleInProof_35 (Z o) :=
  IsUniformLocal.comp hZImpl (SqrtFrameTheory.submoduleInProof_588 N ch q q' submoduleInProof_35)

theorem helpersGt (Z : MixedSampleSpace → ZModSubmoduleCarrier N ch q submoduleInProof_35 × ZModCarrier_4 N ch q q') (hZImpl : IsUniformLocal Z) :
    IsUniformLocal fun o => (Z o).1 :=
  IsUniformLocal.comp hZImpl SqrtFrameTheory.toFunInvFunMap_4

def univSup_9 {w : PairMemDomUpperData} (y : FamImpl w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) : FamImpl w (ZModCarrier_4 N ch q q') :=
  FamImpl.proj (FamImpl.famInProof_4 (y.comapSubmodule (zMod_74 N ch q q' submoduleInProof_35) (zModGt_28 N ch q q' submoduleInProof_35))
    ((FamImpl.filterLocal (Γ := ZModSubmoduleCarrier N ch q submoduleInProof_35) ρ).comapSubmodule Prod.fst (helpersGt N ch q q' submoduleInProof_35)))

end RedData

theorem existsNeZeroFrame_3 (hH : NeZeroMeasurableConditionCondition) : ∃ c : ℕ, ∀ (w : PairMemDomUpperData), ValuationSubringDistCondition w.A →
    ∀ (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (S z : ℝ), SubmoduleSubmoduleConditionCondition c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (q α) (a α)) (M : σ → ℕ), (∀ α, (q α : ℝ) * (g.β * sc.T) ^ c ≤ M α) →
      (∀ α, Real.log (M α) + z ≤ sc.T / 2) →
      (∀ α (Q : ℕ) [NeZero Q], M α ≤ Q → Q ≤ M α * q α → Nonempty (w.AtTopMeasureCondition sc Q (a α))) →
    ∀ (ch : Finset σ) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
      (∀ α ∈ ch, (5 : ℝ) ^ sc.n * sc.T ^ c ≤ q' α) → (∀ α ∈ ch, (q' α : ℝ) * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (ζ' : ∀ α, α ∈ ch → NeZeroFamZModCellData w sc (q' α) (a α)),
      (∀ α (h : α ∈ ch) (X : MixedSampleSpace → ZMod (q' α)), IsUniformLocal X →
        |radius ((ζ' α h).Y X) ^ 2 - rangeIoi sc.n (a α) (a α)| ≤ 1 / sc.T) →
    ∀ (y : FamImpl w (∀ k : σ × Fin N, ZMod (q k.1))) (R D o ε : ℝ),
      (∀ X : MixedSampleSpace → ∀ k : σ × Fin N, ZMod (q k.1), IsUniformLocal X → w.IsHomogeneousSubalgebraCondition (y.Y X) R D o ∧
        dist (y.Y X) (w.spanUniv_7 N J fun k ω => X ω k) ≤ ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) →
      1 ≤ R → R ≤ sc.T → 0 ≤ D → D ≤ g.β * sc.T → 0 ≤ o → o ≤ (S ^ 10)⁻¹ → 0 ≤ ε → ε ≤ 1 →
    ∃ (submoduleInProof_35 : σ → ℕ) (_ : ∀ α, NeZero (submoduleInProof_35 α)),
      (∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (submoduleInProof_35 α) P) ∧
      (∀ α ∈ ch, (submoduleInProof_35 α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) ∧
      (∀ α ∈ ch, Real.log (q α) - Real.log (q' α) - (2 * c + 1) * Real.log (g.β * sc.T) ≤ Real.log (submoduleInProof_35 α)) ∧
      ∀ Z : MixedSampleSpace → ZModCarrier_4 N ch q q', IsUniformLocal Z →
        dist ((univSup_9 N ch q q' submoduleInProof_35 y (S ^ 10).toNNReal).Y Z)
            ((FamImpl.box (FamImpl.productSubmodules fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toFamImpl)
              (FamImpl.productSubmodules fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toFamImpl)).Y Z) ≤
          (ε + S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) ∧
        w.IsHomogeneousSubalgebraCondition ((univSup_9 N ch q q' submoduleInProof_35 y (S ^ 10).toNNReal).Y Z)
          (2 * R + S ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T)
          (D - N * ∑ α ∈ ch, rangeIoi_8 sc.n (a α) *
              (Real.log (q α) - Real.log (q' α) - (2 * c + 1) * Real.log (g.β * sc.T)) +
            ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z))
          (o + 2 / sc.T) := by
  obtain ⟨countablePolynomial, hP⟩ := injectiveBound_5 hH
  obtain ⟨spanBoundSubmodule, hI⟩ := SqrtFrameTheory.neZeroMemPow hH
  obtain ⟨cH, hHt⟩ := SqrtFrameTheory.neZeroMemPow_2 hH
  obtain ⟨c, hcP, hCIdentity_3, hCLeH, hc1⟩ : ∃ c : ℕ, countablePolynomial ≤ c ∧ spanBoundSubmodule ≤ c ∧ cH ≤ c ∧ 1 ≤ c :=
    ⟨max (max countablePolynomial spanBoundSubmodule) (max cH 1), by omega, by omega, by omega, by omega⟩
  refine ⟨c, ?_⟩
  intro w hw sc g S z separableInProof_20 σ _ _ N a q Ω _ hLinearIndependentGt J M hM hLogEqBy_33 helpersInProof_2 ch q' _ helpersInProof realInProof_54 ζ' hζ' y R D o ε hy hR1 hRT
    hD0 hMulIdentity_35 hONonneg_2 hPrimrecSuccIdentity hε0 hSubMemPow
  obtain ⟨m, Q, A, hm, hInjectiveEqBy_19, hLogLePow_11, hSpanIdentity_3, hA, hb, hprodImpl⟩ :=
    hP c hcP w hw sc g S z separableInProof_20 σ N a q Ω hLinearIndependentGt J ch q' (fun α => NeZero.one_le) realInProof_54
  have hFilterSubsetIdentity : ∀ j, A j ⊆ ch := fun j => by rw [hA j]; exact Finset.filter_subset _ _
  let submoduleInProof_35 : σ → ℕ := fun α => if α ∈ ch then univFilter_6 Q A α else 1
  have hSubmoduleDistinct_11 : ∀ α, submoduleInProof_35 α ≠ 0 := by
    intro α
    by_cases h : α ∈ ch
    · simp only [submoduleInProof_35, if_pos h, univFilter_6]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => (Q j).2.ne_zero
    · simp only [submoduleInProof_35, if_neg h]
      exact one_ne_zero
  haveI haveINeZero_11 : ∀ α, NeZero (submoduleInProof_35 α) := fun α => ⟨hSubmoduleDistinct_11 α⟩
  have hSubmoduleEqIfPos : ∀ α ∈ ch, submoduleInProof_35 α = univFilter_6 Q A α := fun α h => if_pos h
  have hDisjointUnionIdentity : sc.T < sc.lo := by
    obtain ⟨_, _, _, hPowBound_72, hLoBound_3, _⟩ := separableInProof_20.logBound
    have hT := sc.tEqLeSelfPowLe
    have hc0 : c ≠ 0 := by omega
    have h1 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by linarith) hc0
    have hβ : sc.T ≤ g.β := h1.trans hPowBound_72
    have h2 : g.β * sc.T ≤ (g.β * sc.T) ^ c := le_self_pow₀ (by nlinarith) hc0
    nlinarith
  have hcop : ∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (submoduleInProof_35 α) P := by
    intro α hα P hP'
    rw [hSubmoduleEqIfPos α hα]
    unfold univFilter_6
    apply Nat.Coprime.prod_left
    intro j _
    rw [Nat.coprime_primes (Q j).2 P.2]
    intro hEqImpl
    have h1 : ((Q j : ℕ) : ℝ) ≤ sc.T := (hLogLePow_11 j).2
    have h2 : sc.lo ≤ ((P : ℕ) : ℝ) := (sc.existsComputableEffectiveCase P hP').1
    have h3 : ((Q j : ℕ) : ℝ) = ((P : ℕ) : ℝ) := by exact_mod_cast hEqImpl
    linarith
  have hb1 : ∀ α ∈ ch, (submoduleInProof_35 α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α := fun α h => by
    rw [hSubmoduleEqIfPos α h]; exact (hprodImpl α h).1
  refine ⟨submoduleInProof_35, haveINeZero_11, hcop, hb1, fun α h => by rw [hSubmoduleEqIfPos α h]; exact (hprodImpl α h).2, fun Z hZImpl => ?_⟩
  obtain ⟨C, hC, hPolynomialIdentity_25⟩ := isRatLeSqrt (SqrtFrameTheory.MatrixDimDimData N ch q submoduleInProof_35) hZImpl.1
  have hAddLeZ_2 : IsUniformLocal (pairVariables C Z) := indepIff.mpr ⟨hC, hZImpl, hPolynomialIdentity_25⟩
  have primrecInProof_90 : (univSup_9 N ch q q' submoduleInProof_35 y (S ^ 10).toNNReal).Y Z =
      projFixedByStabilizer Z (SqrtFrameTheory.pre N ch q q' submoduleInProof_35 y (S ^ 10).toNNReal C Z) := by
    rw [univSup_9, FamImpl.projIdentity_3 _ C Z hAddLeZ_2]
    rfl
  rw [primrecInProof_90]
  refine ⟨hI c hCIdentity_3 w hw sc g S z separableInProof_20 σ N a q Ω hLinearIndependentGt J M hM hLogEqBy_33 helpersInProof_2 ch q' helpersInProof realInProof_54 ζ' hζ' y R D o ε hy hR1
    hRT hD0 hMulIdentity_35 hONonneg_2 hPrimrecSuccIdentity hε0 hSubMemPow submoduleInProof_35 hcop hb1 C Z hAddLeZ_2, ?_⟩
  refine PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono _ (hHt c hCLeH w hw sc g S z separableInProof_20 σ N a q Ω hLinearIndependentGt J M hM hLogEqBy_33 helpersInProof_2 ch q' helpersInProof realInProof_54 ζ' hζ' y R D o ε hy hR1
    hRT hD0 hMulIdentity_35 hONonneg_2 hPrimrecSuccIdentity hε0 hSubMemPow m Q A hm hInjectiveEqBy_19 hLogLePow_11 hSpanIdentity_3 hFilterSubsetIdentity hb submoduleInProof_35 hSubmoduleEqIfPos hcop hb1 C Z hAddLeZ_2) le_rfl ?_ le_rfl
  have hd1Impl : ∀ α, 0 ≤ rangeIoi_8 sc.n (a α) := fun α =>
    Finset.sum_nonneg fun _ _ => MeasureTheory.integral_nonneg fun _ => NNReal.coe_nonneg _
  have hL := SqrtFrameTheory.sumLeLog_15 Q A ch hFilterSubsetIdentity (fun α => rangeIoi_8 sc.n (a α))
    (fun α => Real.log (q α) - Real.log (q' α) - (2 * c + 1) * Real.log (g.β * sc.T)) hd1Impl
    (fun α h => (hprodImpl α h).2)
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have := mul_le_mul_of_nonneg_left hL hN
  linarith

end ArtinLSeries

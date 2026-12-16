module
public import P.BoxTileEstimates.ModulusFrames.UnivSup
import P.Framework.PrimePowerFiltrations.EquivariantRules.GeneralPosition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

section Box

variable (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ) (q q' submoduleInProof_35 : σ → ℕ)

def isClosedLe (k : σ × Fin N) : ℕ := if k.1 ∈ ch then q' k.1 else q k.1

variable [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (submoduleInProof_35 α)]

instance instNeZero_12 (k : σ × Fin N) : NeZero (isClosedLe N ch q q' k) :=
  ⟨by unfold isClosedLe; split_ifs <;> exact NeZero.ne _⟩

def zModCarrier_2 (b : ∀ k : σ × Fin N, ZMod (isClosedLe N ch q q' k)) : ZModCarrier_4 N ch q q' :=
  (fun k => ((b k.1).val : ZMod (q' k.1.1)), fun k => ((b k.1).val : ZMod (q k.1.1)))

omit [∀ α, NeZero (submoduleInProof_35 α)] in
theorem injectiveInProof_232 : Function.Injective (zModCarrier_2 N ch q q') := by
  intro b b' hbbImpl
  funext k
  apply ZMod.val_injective
  by_cases h : k.1 ∈ ch
  · have h1 := congrArg (fun x : ZModCarrier_4 N ch q q' => (x.1 ⟨k, h⟩).val) hbbImpl
    simp only [zModCarrier_2, ZMod.val_natCast] at h1
    have hq : isClosedLe N ch q q' k = q' k.1 := by simp [isClosedLe, h]
    rwa [Nat.mod_eq_of_lt ((ZMod.val_lt (b k)).trans_eq hq),
      Nat.mod_eq_of_lt ((ZMod.val_lt (b' k)).trans_eq hq)] at h1
  · have h1 := congrArg (fun x : ZModCarrier_4 N ch q q' => (x.2 ⟨k, h⟩).val) hbbImpl
    simp only [zModCarrier_2, ZMod.val_natCast] at h1
    have hq : isClosedLe N ch q q' k = q k.1 := by simp [isClosedLe, h]
    rwa [Nat.mod_eq_of_lt ((ZMod.val_lt (b k)).trans_eq hq),
      Nat.mod_eq_of_lt ((ZMod.val_lt (b' k)).trans_eq hq)] at h1

theorem cardIdentity_209 :
    Fintype.card (∀ k : σ × Fin N, ZMod (isClosedLe N ch q q' k)) = Fintype.card (ZModCarrier_4 N ch q q') := by
  simp only [Fintype.card_pi, Fintype.card_prod, ZMod.card]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun k : σ × Fin N => k.1 ∈ ch)]
  congr 1
  · exact Finset.prod_congr rfl fun k _ => by simp [isClosedLe, k.2]
  · exact Finset.prod_congr rfl fun k _ => by simp [isClosedLe, k.2]

theorem bijectiveInProof_32 : Function.Bijective (zModCarrier_2 N ch q q') :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨injectiveInProof_232 N ch q q', cardIdentity_209 N ch q q'⟩

theorem bijectiveGt_2 (Z : MixedSampleSpace → ∀ k : σ × Fin N, ZMod (isClosedLe N ch q q' k)) (hZImpl : IsUniformLocal Z) :
    IsUniformLocal fun o => zModCarrier_2 N ch q q' (Z o) :=
  LevelLift.equivOfBijective hZImpl (bijectiveInProof_32 N ch q q')

def famZMod_13 {w : PairMemDomUpperData} (y : FamImpl w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) :
    FamImpl w (∀ k : σ × Fin N, ZMod (isClosedLe N ch q q' k)) :=
  (univSup_9 N ch q q' submoduleInProof_35 y ρ).comapSubmodule (zModCarrier_2 N ch q q') (bijectiveGt_2 N ch q q')

theorem famZModEqZMod {w : PairMemDomUpperData} (y : FamImpl w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0)
    (C : MixedSampleSpace → ZModSubmoduleCarrier N ch q submoduleInProof_35) (Z : MixedSampleSpace → ∀ k : σ × Fin N, ZMod (isClosedLe N ch q q' k)) (h : IsUniformLocal (pairVariables C Z)) :
    (famZMod_13 N ch q q' submoduleInProof_35 y ρ).Y Z =
      projFixedByStabilizer Z (y.Y (fun o => zMod_74 N ch q q' submoduleInProof_35 (C o, zModCarrier_2 N ch q q' (Z o))) ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry C) := by
  have hK : IsUniformLocal (pairVariables C fun o => zModCarrier_2 N ch q q' (Z o)) :=
    LevelLift.equivOfBijective h (Function.bijective_id.prodMap (bijectiveInProof_32 N ch q q'))
  show (univSup_9 N ch q q' submoduleInProof_35 y ρ).Y (fun o => zModCarrier_2 N ch q q' (Z o)) = _
  rw [univSup_9, FamImpl.projIdentity_3 _ C _ hK,
    projMonoEq (Z := fun o => zModCarrier_2 N ch q q' (Z o)) (Z' := Z) (fun ω ω' e => by simp only [e])
      (fun ω ω' e => injectiveInProof_232 N ch q q' e)]
  rfl

end Box

theorem existsNeZeroFrame_2 (hH : NeZeroMeasurableConditionCondition) : ∃ c : ℕ, ∀ (w : PairMemDomUpperData), ValuationSubringDistCondition w.A →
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
      ∀ Z : MixedSampleSpace → (∀ k : σ × Fin N, ZMod (isClosedLe N ch q q' k)), IsUniformLocal Z →
        dist ((famZMod_13 N ch q q' submoduleInProof_35 y (S ^ 10).toNNReal).Y Z)
            (((FamImpl.box (FamImpl.productSubmodules fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toFamImpl)
              (FamImpl.productSubmodules fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toFamImpl)).comapSubmodule
              (zModCarrier_2 N ch q q') (bijectiveGt_2 N ch q q')).Y Z) ≤
          (ε + S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) ∧
        w.IsHomogeneousSubalgebraCondition ((famZMod_13 N ch q q' submoduleInProof_35 y (S ^ 10).toNNReal).Y Z)
          (2 * R + S ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T)
          (D - N * ∑ α ∈ ch, rangeIoi_8 sc.n (a α) *
              (Real.log (q α) - Real.log (q' α) - (2 * c + 1) * Real.log (g.β * sc.T)) +
            ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z))
          (o + 2 / sc.T) := by
  obtain ⟨c, hc⟩ := existsNeZeroFrame_3 hH
  refine ⟨c, fun w hw sc g S z hM σ _ _ N a q Ω _ hF J M hM₁ hM₂ hComputable ch q' _ hq₁ hq₂ ζ' hζ y R D o ε hy
    hR₁ hR₂ hPowBound_73 hPowBound_75 ho₁ ho₂ hε₁ hε₂ => ?_⟩
  obtain ⟨submoduleInProof_35, hNBound_4, h₁, h₂, h₃, h₄⟩ := hc w hw sc g S z hM σ N a q Ω hF J M hM₁ hM₂ hComputable ch q' hq₁ hq₂ ζ' hζ y R D
    o ε hy hR₁ hR₂ hPowBound_73 hPowBound_75 ho₁ ho₂ hε₁ hε₂
  exact ⟨submoduleInProof_35, hNBound_4, h₁, h₂, h₃, fun Z hZImpl => h₄ _ (bijectiveGt_2 N ch q q' Z hZImpl)⟩

end ArtinLSeries

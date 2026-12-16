module
public import P.GaloisPrimeEstimates.WitnessPrimePowers.NeZeroLeRflOfApplyPhiData

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CoeffCondition
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem oneBound_125 (sc : UltrafilterTendstoAtTopRepData) : 1 ≤ sc.Y := by
  obtain ⟨P, errInProof_14⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := sc.ω.expLeAdd
    rw [h, Finset.sum_empty] at h1
    norm_num at h1
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.naturalInProof P errInProof_14
  have hle := (sc.existsComputableEffectiveCase P errInProof_14).2
  have : ((P : ℕ) : ℝ) ≤ sc.Y := hle
  linarith

open Classical in
theorem existsNeZeroLeRfl_5 : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → DepTauCardDepData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.MulSemiringActionCarrier sc (q α) (fun τ' => (leRfl_2 σ (g.leRfl (iA α) (tA α)) (S α) τ').of_applyInProof))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) (V : ∀ α, MixedSampleSpace → Θ α) (Ps : Finset (valuationSubringInProof L)) (s : κ → valuationSubringInProof L → ℝ),
      NeZeroSubmoduleExpIdentityPhiData w c sc g σ iA tA S q X V Ps s →
    ∀ γ : QuantitativeCarrier κ Ps sc.n, elimFind (Ps := Ps) g sc.T sc.n q γ ≠ 0 := by
  refine ⟨16, ?_⟩
  intro c hc w sc g σ κ _ _ iA tA S q _ J Θ _ _ _ X V Ps s hH γ
  rcases γ with α | ⟨⟨p, hp⟩, α, j⟩
  · exact NeZero.ne (q α)
  show findInProof_3 (quantitativeInProof p) (quantitativeInProof_5 g sc.T) sc.n (q α) (j.1 + 1) ≠ 0
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hPowBound_72 : sc.T ^ c ≤ g.β := hH.logBound.1.2.2.2.1
  have hβ : 1 ≤ g.β := (one_le_pow₀ (by linarith)).trans hPowBound_72
  have hTleImpl : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) hβ
  have logInProof_149 : 1 < g.β * sc.T := by linarith
  have hx : 1 < quantitativeInProof_5 g sc.T := one_lt_pow₀ logInProof_149 (by norm_num)
  have hP2 : 2 ≤ quantitativeInProof p := p.1.P.2.two_le
  have hD : 1 ≤ Fintype.card w.D := by
    haveI : Nonempty w.D := w.ω.index_nonempty
    exact Fintype.card_pos
  have hPdimT : ((quantitativeInProof p : ℕ) : ℝ) ≤ sc.T := by
    have h1 := (hH.idealNeZero p hp).2.2.1
    have hP1 : (1 : ℝ) ≤ ((quantitativeInProof p : ℕ) : ℝ) := by
      have : (1 : ℕ) ≤ quantitativeInProof p := by omega
      exact_mod_cast this
    exact (le_self_pow₀ hP1 (by omega)).trans h1
  obtain ⟨hMem_44, hTiles_3, -⟩ := xLeFind hP2 hx
  have hOneBound_42 : (1 : ℝ) ≤ (findInProof (quantitativeInProof p) (quantitativeInProof_5 g sc.T) : ℝ) := by linarith
  have hPowEqOneLePow_34 : (findInProof (quantitativeInProof p) (quantitativeInProof_5 g sc.T) : ℝ) ≤ (g.β * sc.T) ^ 4 := by
    have h3 : (0 : ℝ) ≤ quantitativeInProof_5 g sc.T := by linarith
    have h5 : ((quantitativeInProof p : ℕ) : ℝ) * quantitativeInProof_5 g sc.T ≤ (g.β * sc.T) * (g.β * sc.T) ^ 3 :=
      mul_le_mul (hPdimT.trans hTleImpl) le_rfl h3 (by linarith)
    have h4 : (g.β * sc.T) * (g.β * sc.T) ^ 3 = (g.β * sc.T) ^ 4 := by ring
    linarith
  have hj : j.1 ≤ 2 * sc.n := Nat.lt_succ_iff.mp j.2
  have hle : findInProof_2 (quantitativeInProof p) (quantitativeInProof_5 g sc.T) sc.n * findInProof (quantitativeInProof p) (quantitativeInProof_5 g sc.T) ^ (j.1 + 1) ≤ q α := by
    have hR : ((findInProof_2 (quantitativeInProof p) (quantitativeInProof_5 g sc.T) sc.n * findInProof (quantitativeInProof p) (quantitativeInProof_5 g sc.T) ^ (j.1 + 1) : ℕ) : ℝ) ≤
        (q α : ℝ) := by
      have e1 : ((findInProof_2 (quantitativeInProof p) (quantitativeInProof_5 g sc.T) sc.n * findInProof (quantitativeInProof p) (quantitativeInProof_5 g sc.T) ^ (j.1 + 1) : ℕ) : ℝ) =
          (findInProof (quantitativeInProof p) (quantitativeInProof_5 g sc.T) : ℝ) ^ (sc.n + 3 + (j.1 + 1)) := by
        unfold findInProof_2; push_cast; ring
      rw [e1]
      have s1 : (findInProof (quantitativeInProof p) (quantitativeInProof_5 g sc.T) : ℝ) ^ (sc.n + 3 + (j.1 + 1)) ≤
          (findInProof (quantitativeInProof p) (quantitativeInProof_5 g sc.T) : ℝ) ^ (3 * sc.n + 4) := pow_le_pow_right₀ hOneBound_42 (by omega)
      have s2 : (findInProof (quantitativeInProof p) (quantitativeInProof_5 g sc.T) : ℝ) ^ (3 * sc.n + 4) ≤ ((g.β * sc.T) ^ 4) ^ (3 * sc.n + 4) :=
        pow_le_pow_left₀ (by linarith) hPowEqOneLePow_34 _
      have s3Impl : ((g.β * sc.T) ^ 4) ^ (3 * sc.n + 4) ≤ (g.β * sc.T) ^ (c * (sc.n + 1)) := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ logInProof_149.le (by nlinarith)
      have s4Impl : (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) :=
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ (oneBound_125 sc))
      exact s1.trans (s2.trans (s3Impl.trans (s4Impl.trans (hH.side α))))
    exact_mod_cast hR
  exact (findBound_3 hP2 hx sc.n (q α) (j.1 + 1) hle).2.ne'

open Classical in
theorem submoduleExpIdentity_17 (w : PairMemDomUpperData L) (g : TendstoFinsetSumCondition) (T : ℝ) (n : ℕ) {κ : Type} [Fintype κ] [DecidableEq κ]
    (Ps : Finset (valuationSubringInProof L)) (q : κ → ℕ) [∀ α, NeZero (q α)]
    [∀ γ : QuantitativeCarrier κ Ps n, NeZero (elimFind (Ps := Ps) g T n q γ)] {Θ : κ → Type} [∀ α, Fintype (Θ α)]
    [∀ α, DecidableEq (Θ α)] (X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) (V : ∀ α, MixedSampleSpace → Θ α)
    (indepInProof_41 : IsUniformLocal (fun o α => (X α o, V α o))) :
    ∃ (carrierInProof : Type) (_ : Fintype carrierInProof) (_ : DecidableEq carrierInProof) (Z : MixedSampleSpace → carrierInProof)
      (hExpIdentityIdentity : ∀ γ : QuantitativeCarrier κ Ps n, MixedSampleSpace → expIdentity w.D (elimFind (Ps := Ps) g T n q γ)),
      IsUniformLocal (fun o => ((fun α => (X α o, V α o)), Z o)) ∧ (∀ α, hExpIdentityIdentity (Sum.inl α) = X α) ∧
      (∀ x, ∃ f : carrierInProof → expIdentity w.D (elimFind (Ps := Ps) g T n q (Sum.inr x)), ∀ o, hExpIdentityIdentity (Sum.inr x) o = f (Z o)) ∧
      IsUniformLocal (fun o => ((fun γ => hExpIdentityIdentity γ o), (fun α => V α o))) := by
  haveI hNeInProof : Nonempty (∀ x : Ps × κ × Fin (2 * n + 1), expIdentity w.D (elimFind (Ps := Ps) g T n q (Sum.inr x))) :=
    ⟨fun _ _ => 0⟩
  obtain ⟨Z, hZImpl, hind⟩ :=
    isRatLeSqrt (∀ x : Ps × κ × Fin (2 * n + 1), expIdentity w.D (elimFind (Ps := Ps) g T n q (Sum.inr x))) indepInProof_41.1
  have pairInProof_27 : IsUniformLocal (pairVariables (fun o α => (X α o, V α o)) Z) := indepIff.mpr ⟨indepInProof_41, hZImpl, hind.symm⟩
  let hExpIdentityIdentity : ∀ γ : QuantitativeCarrier κ Ps n, MixedSampleSpace → expIdentity w.D (elimFind (Ps := Ps) g T n q γ) := fun γ =>
    Sum.rec (motive := fun γ => MixedSampleSpace → expIdentity w.D (elimFind (Ps := Ps) g T n q γ)) (fun α => X α)
      (fun x o => Z o x) γ
  let e : ((∀ α, expIdentity w.D (q α) × Θ α) ×
      (∀ x : Ps × κ × Fin (2 * n + 1), expIdentity w.D (elimFind (Ps := Ps) g T n q (Sum.inr x)))) ≃
      ((∀ γ : QuantitativeCarrier κ Ps n, expIdentity w.D (elimFind (Ps := Ps) g T n q γ)) × (∀ α, Θ α)) :=
    { toFun := fun r => (fun γ => Sum.rec (motive := fun γ => expIdentity w.D (elimFind (Ps := Ps) g T n q γ))
          (fun α => (r.1 α).1) (fun x => r.2 x) γ, fun α => (r.1 α).2)
      invFun := fun r => (fun α => (r.1 (Sum.inl α), r.2 α), fun x => r.1 (Sum.inr x))
      left_inv := fun r => rfl
      right_inv := fun r => by
        refine Prod.ext ?_ rfl
        funext γ
        rcases γ with α | x <;> rfl }
  refine ⟨_, inferInstance, inferInstance, Z, hExpIdentityIdentity, pairInProof_27, fun α => rfl, fun x => ⟨fun z => z x, fun o => rfl⟩, ?_⟩
  have hu := ExportDependsOnTheory.submoduleIndep pairInProof_27 e
  have hfunImpl : (fun o => ((fun γ => hExpIdentityIdentity γ o), (fun α => V α o))) =
      fun o => e (pairVariables (fun o α => (X α o, V α o)) Z o) := by
    funext o
    refine Prod.ext ?_ rfl
    funext γ
    rcases γ with α | x <;> rfl
  rw [hfunImpl]
  convert hu using 1

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CoeffCondition

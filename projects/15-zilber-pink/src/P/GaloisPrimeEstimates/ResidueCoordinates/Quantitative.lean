module
public import P.GaloisPrimeEstimates.ResidueCoordinates.SpanLeCard

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field ECardPiTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {lab : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → DepTauCardDepData g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.AtTopMeasureCondition sc lab (q α) (S α).of_applyInProof}
  {p : valuationSubringInProof L} {s : σ → ℝ} {cS : ℕ}

def submoduleZMod_43 (ST : LabNeZeroOfApplyScData w sc g lab S hi q J p s cS) (V₀ : MixedSampleSpace → ∀ _ : σ, expIdentity w.D (ST.h ^ 2))
    (H : MixedSampleSpace → ∀ _ : σ, expIdentity w.D ST.h) (Lt : MixedSampleSpace → ∀ α, expIdentity w.D (ST.D α)) :
    MixedSampleSpace → ∀ α, expIdentity w.D (ST.D α * ST.h ^ 2) :=
  fun ω α j => (((V₀ ω α j + (((H ω α j).val : ℕ) : ZMod (ST.h ^ 2))).val * ST.D α + (Lt ω α j).val : ℕ) :
    ZMod (ST.D α * ST.h ^ 2))

def spanUnivLab (ST : LabNeZeroOfApplyScData w sc g lab S hi q J p s cS) (s₀ : ℝ≥0) (G : MixedSampleSpace → ST.RedData) : w.W.M.F :=
  (w.spanUniv_6 ST.lab_2 (fun α => (s α).toNNReal) (fun α ω => (G ω).1 α) ⊞₂
      w.spanUniv_6 ST.MatrixSuccCondition (fun α => (s α).toNNReal)
        (fun α ω => submoduleZMod_43 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α)) ⊞₂
    s₀ • entropyFiltration w.W G

def quantitativeInProof_6 (ST : LabNeZeroOfApplyScData w sc g lab S hi q J p s cS) : ℝ :=
  binEntropyBound (2 * (4 * (sc.T ^ 40)⁻¹) + 2 * ST.scInProof.τ) ST.scInProof.T

private theorem indepIffMonoGt (ST : LabNeZeroOfApplyScData w sc g lab S hi q J p s cS) {G : MixedSampleSpace → ST.RedData} (hG : IsUniformLocal G) :
    (IsUniformLocal fun ω α => (G ω).1 α) ∧
      IsUniformLocal fun ω α => submoduleZMod_43 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α := by
  let f : ST.RedData →
      (∀ α, expIdentity w.D (ST.hLogBound_2 α)) × ((∀ α, expIdentity w.D (ST.D α * ST.h ^ 2)) × (∀ _ : σ, expIdentity w.D ST.h)) :=
    fun p => (p.1, fun α j => (((p.2.1 α j + (((p.2.2.1 α j).val : ℕ) : ZMod (ST.h ^ 2))).val * ST.D α +
      (p.2.2.2 α j).val : ℕ) : ZMod (ST.D α * ST.h ^ 2)), p.2.2.1)
  have hfb : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, v, hh, l⟩ ⟨u', v', hh', l'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨hu, hy, permInProof_12⟩ := he
      subst hu permInProof_12
      have key : ∀ α j, v α j = v' α j ∧ l α j = l' α j := by
        intro α j
        have e1 := congrFun (congrFun hy α) j
        have hD : 0 < ST.D α := Nat.pos_of_ne_zero (NeZero.ne _)
        have hlt : ∀ (a : ZMod (ST.h ^ 2)) (b : ZMod (ST.D α)), a.val * ST.D α + b.val < ST.D α * ST.h ^ 2 := by
          intro a b
          have h1 : (a.val + 1) * ST.D α ≤ ST.h ^ 2 * ST.D α := Nat.mul_le_mul_right _ a.val_lt
          have h2 := b.val_lt
          nlinarith
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt _ _), Nat.mod_eq_of_lt (hlt _ _)] at e1
        have hdivImpl := congrArg (· / ST.D α) e1
        have hmodImpl := congrArg (· % ST.D α) e1
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt (l α j).val_lt, zero_add,
          Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt (l' α j).val_lt, zero_add] at hdivImpl
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (l α j).val_lt,
          Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (l' α j).val_lt] at hmodImpl
        have hvImpl := ZMod.val_injective _ hdivImpl
        exact ⟨add_right_cancel hvImpl, ZMod.val_injective _ hmodImpl⟩
      exact Prod.ext rfl (Prod.ext (funext fun α => funext fun j => (key α j).1)
        (Prod.ext rfl (funext fun α => funext fun j => (key α j).2)))
    · simp only [LabNeZeroOfApplyScData.RedData, Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const,
        Finset.card_univ, mul_pow, Finset.prod_mul_distrib]
      ring
  have hf := ExportDependsOnTheory.submoduleIndep hG (Equiv.ofBijective f hfb)
  exact ⟨ExportDependsOnTheory.submoduleSubmoduleHA hf, ExportDependsOnTheory.submoduleSubmoduleHA (ExportDependsOnTheory.submoduleHASubmodule hf)⟩

theorem eqvSubmodule_2 (ST : LabNeZeroOfApplyScData w sc g lab S hi q J p s cS) (s₀ : ℝ≥0) :
    Eqv (spanUnivLab ST s₀) ∧ ∀ G : MixedSampleSpace → ST.RedData, IsUniformLocal G → IsPolarToInvariants (spanUnivLab ST s₀ G) ∧ IsFixedByStabilizer G (spanUnivLab ST s₀ G) := by
  refine ⟨fun grImpl G hG => ?_, fun G hG => ?_⟩
  · obtain ⟨hu, hy⟩ := indepIffMonoGt ST hG
    have e1 := PairMemDomUpperData.zModGtSpanUniv w ST.lab_2 (fun α => (s α).toNNReal) grImpl (fun ω α => (G ω).1 α) hu
    have e2 := PairMemDomUpperData.zModGtSpanUniv w ST.MatrixSuccCondition (fun α => (s α).toNNReal) grImpl
      (fun ω α => submoduleZMod_43 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α) hy
    simp only at e1 e2
    unfold spanUnivLab
    rw [isometrySmulLipschitzWithEq, isometrySmulLipschitzWithEq, smul_comm grImpl s₀, locIdentity grImpl hG.1, e1, e2]
    rfl
  · obtain ⟨hu, hy⟩ := indepIffMonoGt ST hG
    have hC := w.toSubmoduleMaskElimMaskData.toExt.isClosedMatrixCondition
    refine ⟨?_, ?_⟩
    · unfold spanUnivLab
      exact hC.2.1 _ _ (hC.2.1 _ _ (PairMemDomUpperData.spanUnivEqZero w _ _ hu) (PairMemDomUpperData.spanUnivEqZero w _ _ hy))
        (hC.2.2 _ _ (matrixCondition hG.1))
    · unfold spanUnivLab
      have h1 : IsFixedByStabilizer G (w.spanUniv_6 ST.lab_2 (fun α => (s α).toNNReal) fun α ω => (G ω).1 α) :=
        (PairMemDomUpperData.submoduleMatrixGtSpanUniv w ST.lab_2 _ hu).mono fun ω ω' h => by simp only [h]
      have h2 : IsFixedByStabilizer G (w.spanUniv_6 ST.MatrixSuccCondition (fun α => (s α).toNNReal) fun α ω =>
          submoduleZMod_43 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α) :=
        (PairMemDomUpperData.submoduleMatrixGtSpanUniv w ST.MatrixSuccCondition _ hy).mono fun ω ω' h => by funext α j; simp only [submoduleZMod_43, h]
      have h3 : IsFixedByStabilizer G (s₀ • entropyFiltration w.W G) := (submoduleMatrixIsClosed G).1.smul _ _ (submoduleMatrix_3 hG.1)
      exact (submoduleMatrixIsClosed G).1.box _ ((submoduleMatrixIsClosed G).1.box _ h1 _ h2) _ h3

theorem spanUnivLeMul (ST : LabNeZeroOfApplyScData w sc g lab S hi q J p s cS)
    (xInProof_13 : ∀ α, (S α).BelowInProof (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (realInProof_68 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T) (X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) (hX : IsUniformLocal fun ω α => X α ω) :
    radius (w.spanUniv_2 J X) ≤ 3 * sc.T := by
  have hI : MutuallyIndependent X := (iffCardSubmoduleIndep.mp hX).2
  have hc : ∀ α, IsPolarToInvariants ((J α).Y (X α)) ∧ IsFixedByStabilizer (X α) ((J α).Y (X α)) := fun α =>
    ⟨(J α).topInProof_2 (X α) ((iffCardSubmoduleIndep.mp hX).1 α), (J α).fix (X α) ((iffCardSubmoduleIndep.mp hX).1 α)⟩
  obtain ⟨-, hn, -⟩ := zMod_8 (h := w.toSubmoduleMaskElimMaskData) hI hc hc
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hsq : radius (w.spanUniv_2 J X) ^ 2 ≤ (3 * sc.T) ^ 2 := by
    unfold PairMemDomUpperData.spanUniv_2
    rw [hn]
    calc ∑ α, radius ((J α).Y (X α)) ^ 2 ≤ ∑ _α : σ, 4 * sc.T := by
          refine Finset.sum_le_sum fun α _ => ?_
          have h := PairMemDomUpperData.AtTopMeasureCondition.filterLeB w (J α) ((iffCardSubmoduleIndep.mp hX).1 α)
          have h0 := valueNonneg ((J α).Y (X α))
          have h4 : (2 * √sc.T) ^ 2 = 4 * sc.T := by
            rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
          nlinarith
      _ = Fintype.card σ * (4 * sc.T) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T * (4 * sc.T) := by gcongr
      _ ≤ (3 * sc.T) ^ 2 := by nlinarith
  have h0 := valueNonneg (w.spanUniv_2 J X)
  nlinarith

theorem spanUnivLeCard (ST : LabNeZeroOfApplyScData w sc g lab S hi q J p s cS)
    (xInProof_13 : ∀ α, (S α).BelowInProof (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (realInProof_68 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T)
    (U : ∀ α, MixedSampleSpace → expIdentity w.D (ST.hLogBound_2 α)) (hU : IsUniformLocal fun ω α => U α ω)
    (Y : ∀ α, MixedSampleSpace → expIdentity w.D (ST.D α * ST.h ^ 2)) (hY : IsUniformLocal fun ω α => Y α ω) :
    radius (w.spanUniv_6 ST.lab_2 (fun α => (s α).toNNReal) U) ≤ s₀ * √(2 * Fintype.card σ * z) ∧
      radius (w.spanUniv_6 ST.MatrixSuccCondition (fun α => (s α).toNNReal) Y) ≤ s₀ * √(2 * Fintype.card σ * z) := by
  have hβ := g.hValuePos
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hs0 : ∀ α, 0 ≤ s α := fun α => by
    rcases hs α with h | ⟨h1, -⟩
    · rw [h]
    · exact le_trans (by positivity) h1
  have hs' : ∀ α, (s α).toNNReal ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.mpr (hs₀ α)
  have hqz : ∀ α, Real.log (q α) ≤ z := fun α =>
    xLeZ w (by linarith [oneLeLog_11 ST α]) (hq α)
  have hg : ∀ α (k : ℕ), rangeIoi ST.scInProof.n (rangeFinDet g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k)
      (rangeFinDet g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k) + 100 * ST.scInProof.e * ST.scInProof.T ≤ 2 * z :=
    fun α k => (rangeIoiLeLog_2 ST hf hs0 α k).trans (by linarith [hqz α])
  exact ⟨spanUnivLeCard_3 w ST.lab_2 hs' (fun α => hg α 0) U hU, spanUnivLeCard_3 w ST.MatrixSuccCondition hs' (fun α => hg α 1) Y hY⟩

theorem spanLeCard_4 (ST : LabNeZeroOfApplyScData w sc g lab S hi q J p s cS)
    (xInProof_13 : ∀ α, (S α).BelowInProof (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (realInProof_68 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T) (𝔫 : Ideal (𝓞 L)) (Ω : σ → ℕ) (hOneBound_33 : ∀ α, 1 ≤ Ω α) {carrierInProof_19 : σ → Type} [∀ α, Fintype (carrierInProof_19 α)]
    [∀ α, Nonempty (carrierInProof_19 α)] [∀ α, DecidableEq (carrierInProof_19 α)] (hvImpl : ∀ α, Real.log (Fintype.card (carrierInProof_19 α)) ≤ z)
    (X : MixedSampleSpace → ∀ α, expIdentity w.D (q α)) (Rx : MixedSampleSpace → ∀ α, carrierInProof_19 α) (G : MixedSampleSpace → ST.RedData)
    (hU : IsUniformLocal (pairVariables (pairVariables X Rx) G)) :
    radius ((boxSum Finset.univ fun α => (s α).toNNReal • entropyFiltration w.W
              (fun ω => (Ideal.Quotient.mk 𝔫 (w.submoduleInProof_5 lab (fun o => X o α) ω), elimInProof_10 (Ω α) (X ω α), Rx ω α))) ⊞₂
            spanUnivLab ST s₀ G) ≤ 10 * s₀ * √(Fintype.card σ * z) ∧
      radius (spanUnivLab ST s₀ G) ≤ 10 * s₀ * √(Fintype.card σ * z) := by
  have hG : IsUniformLocal G := ExportDependsOnTheory.submoduleHASubmodule hU
  have hXR : IsUniformLocal (pairVariables X Rx) := ExportDependsOnTheory.submoduleSubmoduleHA hU
  obtain ⟨hu, hy⟩ := indepIffMonoGt ST hG
  obtain ⟨ha, hb⟩ := spanUnivLeCard ST xInProof_13 hf hP hσ hs hs₀ realInProof_68 hq hz (fun α ω => (G ω).1 α) hu
    (fun α ω => submoduleZMod_43 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α) hy
  have hF := cardBound_56 ST hq hG.1
  have hs' : ∀ α, (s α).toNNReal ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.mpr (hs₀ α)
  have hB : radius (boxSum Finset.univ fun α => (s α).toNNReal • entropyFiltration w.W
      (fun ω => (Ideal.Quotient.mk 𝔫 (w.submoduleInProof_5 lab (fun o => X o α) ω), elimInProof_10 (Ω α) (X ω α), Rx ω α))) ≤
      s₀ * √(2 * Fintype.card σ * z) :=
    spanLeCard_5 w hq hvImpl hs'
      (fun α pr => (Ideal.Quotient.mk 𝔫 (lieLeNorm (w.linearIndependentMemSubmodule lab) pr.1), elimInProof_10 (Ω α) pr.1, pr.2)) X Rx hXR
  have hr0 : 0 ≤ √(Fintype.card σ * z) := Real.sqrt_nonneg _
  have h2 : √(2 * Fintype.card σ * z) = √2 * √(Fintype.card σ * z) := by
    rw [mul_assoc, Real.sqrt_mul (by norm_num)]
  have hsq2 : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hToNNReal_8 : (0 : ℝ) ≤ s₀ := s₀.2
  have hk : (s₀ : ℝ) * √2 * √(Fintype.card σ * z) ≤ (s₀ : ℝ) * (3 / 2) * √(Fintype.card σ * z) := by
    gcongr
  have hR : radius (spanUnivLab ST s₀ G) ≤ 4 * s₀ * √(Fintype.card σ * z) + 2 * s₀ * √(Fintype.card σ * z) := by
    unfold spanUnivLab
    have e1 := addBound_19
      (w.spanUniv_6 ST.lab_2 (fun α => (s α).toNNReal) (fun α ω => (G ω).1 α) ⊞₂ w.spanUniv_6 ST.MatrixSuccCondition (fun α => (s α).toNNReal)
        (fun α ω => submoduleZMod_43 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α))
      (s₀ • entropyFiltration w.W G)
    have e2 := addBound_19 (w.spanUniv_6 ST.lab_2 (fun α => (s α).toNNReal) (fun α ω => (G ω).1 α))
      (w.spanUniv_6 ST.MatrixSuccCondition (fun α => (s α).toNNReal)
        (fun α ω => submoduleZMod_43 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α))
    rw [valuationIdentity_3] at e1
    rw [h2] at ha hb
    have e3Impl : (s₀ : ℝ) * radius (entropyFiltration w.W G) ≤ s₀ * (2 * √(Fintype.card σ * z)) :=
      mul_le_mul_of_nonneg_left hF hToNNReal_8
    nlinarith
  have hsr : 0 ≤ (s₀ : ℝ) * √(Fintype.card σ * z) := mul_nonneg hToNNReal_8 hr0
  refine ⟨?_, by linarith⟩
  rw [h2] at hB
  have e4 := addBound_19 (boxSum Finset.univ fun α => (s α).toNNReal • entropyFiltration w.W
    (fun ω => (Ideal.Quotient.mk 𝔫 (w.submoduleInProof_5 lab (fun o => X o α) ω), elimInProof_10 (Ω α) (X ω α), Rx ω α)))
    (spanUnivLab ST s₀ G)
  linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl

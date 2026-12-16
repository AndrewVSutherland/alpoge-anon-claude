module

public import P.GaloisPrimeEstimates.ScaleParameters.RedData
public import P.GaloisReductionEstimates.PrimeDigitCones.SubmoduleZMod
public import P.GaloisPrimeEstimates.ScaleParameters.CardLeMatrix
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoiLeMul
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry SubLeftInjLtOfLtOfEqTheory

variable {w : PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {σ : Type} [Fintype σ] [DecidableEq σ] {S : σ → DepTauCardDepData g}
  {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.AtTopMeasureCondition sc (q α) (S α).of_applyInProof} {P : Nat.Primes}
  {s : σ → ℝ} {cS : ℕ}

def submoduleZMod_43 (ST : LabNeZeroOfApplyScData w sc g S hi q J P s cS) (V₀ : MixedSampleSpace → ∀ _ : σ, ZMod (ST.h ^ 2))
    (H : MixedSampleSpace → ∀ _ : σ, ZMod ST.h) (L : MixedSampleSpace → ∀ α, ZMod (ST.D α)) : MixedSampleSpace → ∀ α, ZMod (ST.D α * ST.h ^ 2) :=
  fun ω α => (((V₀ ω α + (((H ω α).val : ℕ) : ZMod (ST.h ^ 2))).val * ST.D α + (L ω α).val : ℕ) :
    ZMod (ST.D α * ST.h ^ 2))

def spanUnivLab (ST : LabNeZeroOfApplyScData w sc g S hi q J P s cS) (s₀ : ℝ≥0) (G : MixedSampleSpace → ST.RedData) : w.A.M.F :=
  (w.spanUniv_6 ST.lab_2 (fun α => (s α).toNNReal) (fun α ω => (G ω).1 α) ⊞₂
      w.spanUniv_6 ST.MatrixSuccCondition (fun α => (s α).toNNReal)
        (fun α ω => submoduleZMod_43 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α)) ⊞₂
    s₀ • entropyFiltration w.A.toGaussianGeometry G

def quantitativeInProof_6 (ST : LabNeZeroOfApplyScData w sc g S hi q J P s cS) : ℝ :=
  binEntropyBound (2 * (4 * (sc.T ^ 40)⁻¹) + 2 * ST.scInProof.τ) ST.scInProof.T

private theorem addBound_19 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (x y : X) :
    radius (x ⊞₂ y) ≤ radius x + radius y := by
  have h := distBound x y (0 : X) 0
  have h0 : (0 : X) ⊞₂ 0 = 0 := by simp
  rw [h0] at h
  exact h

private theorem indepIffMonoGt (ST : LabNeZeroOfApplyScData w sc g S hi q J P s cS) {G : MixedSampleSpace → ST.RedData} (hG : IsUniformLocal G) :
    (IsUniformLocal fun ω α => (G ω).1 α) ∧
      IsUniformLocal fun ω α => submoduleZMod_43 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α := by
  let f : ST.RedData → (∀ α, ZMod (ST.hLogBound_2 α)) × ((∀ α, ZMod (ST.D α * ST.h ^ 2)) × (∀ _ : σ, ZMod ST.h)) :=
    fun p => (p.1, fun α => (((p.2.1 α + (((p.2.2.1 α).val : ℕ) : ZMod (ST.h ^ 2))).val * ST.D α +
      (p.2.2.2 α).val : ℕ) : ZMod (ST.D α * ST.h ^ 2)), p.2.2.1)
  have hfb : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, v, hh, l⟩ ⟨u', v', hh', l'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨hu, hy, permInProof_12⟩ := he
      subst hu permInProof_12
      have key : ∀ α, v α = v' α ∧ l α = l' α := by
        intro α
        have e1 := congrFun hy α
        have hD : 0 < ST.D α := Nat.pos_of_ne_zero (NeZero.ne _)
        have hlt : ∀ (a : ZMod (ST.h ^ 2)) (b : ZMod (ST.D α)), a.val * ST.D α + b.val < ST.D α * ST.h ^ 2 := by
          intro a b
          have h1 : (a.val + 1) * ST.D α ≤ ST.h ^ 2 * ST.D α := Nat.mul_le_mul_right _ a.val_lt
          have h2 := b.val_lt
          nlinarith
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt _ _), Nat.mod_eq_of_lt (hlt _ _)] at e1
        have hdivImpl := congrArg (· / ST.D α) e1
        have hmodImpl := congrArg (· % ST.D α) e1
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt (l α).val_lt, zero_add,
          Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt (l' α).val_lt, zero_add] at hdivImpl
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (l α).val_lt,
          Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (l' α).val_lt] at hmodImpl
        have hvImpl := ZMod.val_injective _ hdivImpl
        exact ⟨add_right_cancel hvImpl, ZMod.val_injective _ hmodImpl⟩
      exact Prod.ext rfl (Prod.ext (funext fun α => (key α).1) (Prod.ext rfl (funext fun α => (key α).2)))
    · simp only [LabNeZeroOfApplyScData.RedData, Fintype.card_prod, Fintype.card_pi, ZMod.card]
      rw [Finset.prod_mul_distrib, Finset.prod_pow]
      ring
  have hf := ExportDependsOnTheory.submoduleIndep hG (Equiv.ofBijective f hfb)
  exact ⟨ExportDependsOnTheory.submoduleSubmoduleHA hf, ExportDependsOnTheory.submoduleSubmoduleHA (ExportDependsOnTheory.submoduleHASubmodule hf)⟩

private theorem spanUnivLeCard_3 {sc₁ : UltrafilterTendstoAtTopRepData} {qq : σ → ℕ} [∀ α, NeZero (qq α)] {a : σ → ℕ → ℝ → ℝ≥0}
    (idealInProof_4 : ∀ α, w.AtTopMeasureCondition sc₁ (qq α) (a α)) {s' : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s' α ≤ s₀) {z : ℝ}
    (hg : ∀ α, rangeIoi sc₁.n (a α) (a α) + 100 * sc₁.e * sc₁.T ≤ 2 * z) (Y : ∀ α, MixedSampleSpace → ZMod (qq α))
    (hY : IsUniformLocal fun ω α => Y α ω) : radius (w.spanUniv_6 idealInProof_4 s' Y) ≤ s₀ * √(2 * Fintype.card σ * z) := by
  have hsq := PairMemDomUpperData.spanUnivLeSum w idealInProof_4 hs hY
  have hsum : ∑ α, (rangeIoi sc₁.n (a α) (a α) + 100 * sc₁.e * sc₁.T) ≤ 2 * Fintype.card σ * z := by
    calc ∑ α, (rangeIoi sc₁.n (a α) (a α) + 100 * sc₁.e * sc₁.T) ≤ ∑ _α : σ, 2 * z :=
          Finset.sum_le_sum fun α _ => hg α
      _ = 2 * Fintype.card σ * z := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h2 : radius (w.spanUniv_6 idealInProof_4 s' Y) ^ 2 ≤ (s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z) :=
    hsq.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
  calc radius (w.spanUniv_6 idealInProof_4 s' Y) = √(radius (w.spanUniv_6 idealInProof_4 s' Y) ^ 2) := (Real.sqrt_sq (valueNonneg _)).symm
    _ ≤ √((s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z)) := Real.sqrt_le_sqrt h2
    _ = s₀ * √(2 * Fintype.card σ * z) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg s₀)]

private theorem oneLeLog_11 (ST : LabNeZeroOfApplyScData w sc g S hi q J P s cS) (α : σ) : 1 ≤ Real.log (q α) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hP2 : (2 : ℝ) ≤ (P : ℕ) := by exact_mod_cast P.2.two_le
  have hh1Impl : (1 : ℝ) ≤ ST.h := by
    have hOrderBound : (1 : ℝ) ≤ sc.T ^ 40 := one_le_pow₀ (by linarith)
    exact hOrderBound.trans ST.hPowLeH
  have hD1 : (1 : ℝ) ≤ ST.D α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (ST.D α))
  have hPowEqLeTrans_15 : (100 : ℝ) ≤ sc.T ^ 41 := le_trans hT (le_self_pow₀ (by linarith) (by norm_num))
  have hq : (200 : ℝ) ≤ q α := by
    have := ST.hPowBound_13 α
    have hprodImpl : (2 : ℝ) * 1 * 1 * 100 ≤ (P : ℕ) * (ST.h : ℝ) * ST.D α * sc.T ^ 41 := by gcongr
    linarith
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

private theorem rangeIoiLeLog_2 (ST : LabNeZeroOfApplyScData w sc g S hi q J P s cS) (hf : ∀ α i, (S α).f i ≤ sc.n)
    (hs0 : ∀ α, 0 ≤ s α) (α : σ) (k : ℕ) :
    rangeIoi ST.scInProof.n (rangeFinDet g (S α) (hi α) (s α) P (s α) k)
        (rangeFinDet g (S α) (hi α) (s α) P (s α) k) + 100 * ST.scInProof.e * ST.scInProof.T ≤
      2 * Real.log (q α) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hspec := measurableConditionLeOne sc.n g P (S α) (hi α) (hf α) (hs0 α) le_rfl k
  have hn : ST.scInProof.n = sc.n := ST.hMulIdentity.2.1
  have hg : rangeIoi ST.scInProof.n (rangeFinDet g (S α) (hi α) (s α) P (s α) k)
      (rangeFinDet g (S α) (hi α) (s α) P (s α) k) ≤ Real.log (q α) := by
    calc _ ≤ ST.scInProof.n * (g.K * g.η) := rangeIoiLeMul_2 hspec.2.1 hspec.2.2 hspec.1.1
      _ ≤ Real.log (q α) := by rw [hn, ← mul_assoc]; exact ST.hMulLeLog α
  have he : 100 * ST.scInProof.e * ST.scInProof.T ≤ 1 := by
    rw [ST.e'', ST.hMulIdentity.2.2.2.2]
    have coefficientNormMvPolynomial : 200 * sc.T ≤ sc.T ^ 30 := by
      have h3 : sc.T ^ 3 ≤ sc.T ^ 30 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h2 : 200 ≤ sc.T ^ 2 := by nlinarith
      have h4 : 200 * sc.T ≤ sc.T ^ 2 * sc.T := by nlinarith
      have h5 : sc.T ^ 2 * sc.T = sc.T ^ 3 := by ring
      linarith
    have hpos : 0 < sc.T ^ 30 := by positivity
    rw [show 100 * (sc.T ^ 30)⁻¹ * (2 * sc.T) = 200 * sc.T / sc.T ^ 30 by field_simp; ring,
      div_le_one hpos]
    exact coefficientNormMvPolynomial
  have := oneLeLog_11 ST α
  linarith

private theorem cardBound_56 (ST : LabNeZeroOfApplyScData w sc g S hi q J P s cS) {z : ℝ}
    (hq : ∀ α, Real.log (q α) ≤ z) {G : MixedSampleSpace → ST.RedData} (hG : Loc G) :
    radius (entropyFiltration w.A.toGaussianGeometry G) ≤ 2 * √(Fintype.card σ * z) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hcard : (Fintype.card ST.RedData : ℝ) ≤ ∏ α, (q α : ℝ) ^ 4 := by
    simp only [LabNeZeroOfApplyScData.RedData, Fintype.card_prod, Fintype.card_pi, ZMod.card]
    push_cast
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun α _ => by positivity) fun α _ => ?_
    have hPowEqInvPow : (1 : ℝ) ≤ sc.T ^ 40 := one_le_pow₀ (by linarith)
    have hPowEqLeTrans_15 : (1 : ℝ) ≤ sc.T ^ 41 := one_le_pow₀ (by linarith)
    have hP1 : (1 : ℝ) ≤ (P : ℕ) := by exact_mod_cast P.2.one_lt.le
    have hD1 : (1 : ℝ) ≤ ST.D α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (ST.D α))
    have listHeightLog : (0 : ℝ) ≤ ST.h := Nat.cast_nonneg _
    have hU0Impl : (0 : ℝ) ≤ ST.hLogBound_2 α := Nat.cast_nonneg _
    have hLogLeU : (ST.hLogBound_2 α : ℝ) ≤ q α := by nlinarith [ST.hPowBound_20 α]
    have hLogHeightEqBy_2 : (ST.h : ℝ) * ST.D α ≤ q α := by
      have := ST.hPowBound_13 α
      have hx : 0 ≤ (ST.h : ℝ) * ST.D α := by positivity
      have h1 : (ST.h : ℝ) * ST.D α ≤ (P : ℕ) * (ST.h : ℝ) * ST.D α * sc.T ^ 41 := by
        calc (ST.h : ℝ) * ST.D α = 1 * ((ST.h : ℝ) * ST.D α) * 1 := by ring
          _ ≤ (P : ℕ) * ((ST.h : ℝ) * ST.D α) * sc.T ^ 41 := by gcongr
          _ = _ := by ring
      linarith
    have hh : (ST.h : ℝ) ≤ q α := by nlinarith
    calc (ST.hLogBound_2 α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α)) ≤ q α * ((q α : ℝ) ^ 2 * q α) := by
          gcongr
      _ = (q α : ℝ) ^ 4 := by ring
  have hq0Impl : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have hH : H G ≤ 4 * (Fintype.card σ * z) := by
    calc H G ≤ Real.log (Fintype.card ST.RedData) := logBound_3 hG
      _ ≤ Real.log (∏ α, (q α : ℝ) ^ 4) :=
          Real.log_le_log (by exact_mod_cast Fintype.card_pos) hcard
      _ = ∑ α, 4 * Real.log (q α) := by
          rw [Real.log_prod fun α _ => (pow_pos (hq0Impl α) 4).ne']
          simp [Real.log_pow]
      _ ≤ ∑ _α : σ, 4 * z := Finset.sum_le_sum fun α _ => by linarith [hq α]
      _ = 4 * (Fintype.card σ * z) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h2 : radius (entropyFiltration w.A.toGaussianGeometry G) ^ 2 ≤ 4 * (Fintype.card σ * z) := by rw [radius_sq_entropyFiltration_eq_entropy hG]; exact hH
  calc radius (entropyFiltration w.A.toGaussianGeometry G) = √(radius (entropyFiltration w.A.toGaussianGeometry G) ^ 2) := (Real.sqrt_sq (valueNonneg _)).symm
    _ ≤ √(4 * (Fintype.card σ * z)) := Real.sqrt_le_sqrt h2
    _ = 2 * √(Fintype.card σ * z) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem spanLeCard_5 {z : ℝ} {v : σ → ℕ} [∀ α, NeZero (v α)] (hq : ∀ α, Real.log (q α) ≤ z)
    (hvImpl : ∀ α, Real.log (v α) ≤ z) {s' : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s' α ≤ s₀) (A : ArithmeticGaussianGeometry)
    {Γ : σ → Type} (F : ∀ α, ZMod (q α) × Fin (v α) → Γ α) (X : MixedSampleSpace → ∀ α, ZMod (q α))
    (Rx : MixedSampleSpace → ∀ α, Fin (v α)) (hU : IsUniformLocal (pairVariables X Rx)) :
    radius (boxSum Finset.univ fun α => s' α • entropyFiltration A.toGaussianGeometry (fun ω => F α (X ω α, Rx ω α))) ≤
      s₀ * √(2 * Fintype.card σ * z) := by
  let Z : ∀ α, MixedSampleSpace → ZMod (q α) × Fin (v α) := fun α ω => (X ω α, Rx ω α)
  let e : ((∀ α, ZMod (q α)) × (∀ α, Fin (v α))) ≃ (∀ α, ZMod (q α) × Fin (v α)) :=
    { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hZu : IsUniformLocal fun ω α => Z α ω := ExportDependsOnTheory.submoduleIndep hU e
  have hI : MutuallyIndependent Z := (iffCardSubmoduleIndep.mp hZu).2
  have hL : ∀ α, Loc (Z α) := fun α => ((iffCardSubmoduleIndep.mp hZu).1 α).1
  have hfunImpl : ∀ α, IsDeterminedBy (fun ω => F α (X ω α, Rx ω α)) (Z α) := fun α ω ω' h => by
    simp only [Z] at h
    dsimp only
    rw [h]
  have hLF : ∀ α, Loc (fun ω => F α (X ω α, Rx ω α)) := fun α => Loc.rootSharpMordellConjecture (hL α) (hfunImpl α)
  have hc : ∀ α, (s' α • entropyFiltration A.toGaussianGeometry (fun ω => F α (X ω α, Rx ω α))).firstMoment = 0 ∧
      IsFixedByStabilizer (Z α) (s' α • entropyFiltration A.toGaussianGeometry (fun ω => F α (X ω α, Rx ω α))) := fun α => by
    have hm : (entropyFiltration A.toGaussianGeometry (fun ω => F α (X ω α, Rx ω α))).firstMoment = 0 :=
      (A.toGaussianGeometry.normIdentity (setoidKer (hLF α))).1
    exact ⟨by rw [L2Filtration.mulIdentity_2, hm, mul_zero], (submoduleMatrixIsClosed _).1.smul _ _ ((submoduleMatrix_3 (hLF α)).mono (hfunImpl α))⟩
  obtain ⟨-, hn, -⟩ := zMod_8 hI hc hc
  have hper : ∀ α, radius (s' α • entropyFiltration A.toGaussianGeometry (fun ω => F α (X ω α, Rx ω α))) ^ 2 ≤ (s₀ : ℝ) ^ 2 * (2 * z) := by
    intro α
    have expInProof_149 : H (fun ω => F α (X ω α, Rx ω α)) ≤ H (Z α) := logIdentityCardBoundLe (hL α) (hfunImpl α)
    have hH2 : H (Z α) ≤ Real.log (Fintype.card (ZMod (q α) × Fin (v α))) := logBound_3 (hL α)
    have hq0Impl : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    have hv0Impl : (0 : ℝ) < v α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (v α))
    have hc2Impl : Real.log (Fintype.card (ZMod (q α) × Fin (v α))) = Real.log (q α) + Real.log (v α) := by
      rw [Fintype.card_prod, ZMod.card, Fintype.card_fin, Nat.cast_mul, Real.log_mul hq0Impl.ne' hv0Impl.ne']
    have hs1 : (s' α : ℝ) ≤ s₀ := by exact_mod_cast hs α
    have hs2Impl : (s' α : ℝ) ^ 2 ≤ (s₀ : ℝ) ^ 2 := pow_le_pow_left₀ (s' α).2 hs1 2
    have cardFinset : radius (entropyFiltration A.toGaussianGeometry (fun ω => F α (X ω α, Rx ω α))) ^ 2 ≤ 2 * z := by
      rw [radius_sq_entropyFiltration_eq_entropy (hLF α)]; linarith [hq α, hvImpl α]
    rw [valuationIdentity_3, mul_pow]
    have h0 : 0 ≤ radius (entropyFiltration A.toGaussianGeometry (fun ω => F α (X ω α, Rx ω α))) ^ 2 := sq_nonneg _
    calc (s' α : ℝ) ^ 2 * radius (entropyFiltration A.toGaussianGeometry (fun ω => F α (X ω α, Rx ω α))) ^ 2
        ≤ (s₀ : ℝ) ^ 2 * radius (entropyFiltration A.toGaussianGeometry (fun ω => F α (X ω α, Rx ω α))) ^ 2 :=
          mul_le_mul_of_nonneg_right hs2Impl h0
      _ ≤ (s₀ : ℝ) ^ 2 * (2 * z) := mul_le_mul_of_nonneg_left cardFinset (sq_nonneg _)
  have h2 : radius (boxSum Finset.univ fun α => s' α • entropyFiltration A.toGaussianGeometry (fun ω => F α (X ω α, Rx ω α))) ^ 2 ≤
      (s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z) := by
    rw [hn]
    calc _ ≤ ∑ _α : σ, (s₀ : ℝ) ^ 2 * (2 * z) := Finset.sum_le_sum fun α _ => hper α
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  calc _ = √(radius (boxSum Finset.univ fun α => s' α • entropyFiltration A.toGaussianGeometry (fun ω => F α (X ω α, Rx ω α))) ^ 2) :=
        (Real.sqrt_sq (valueNonneg _)).symm
    _ ≤ √((s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z)) := Real.sqrt_le_sqrt h2
    _ = s₀ * √(2 * Fintype.card σ * z) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg s₀)]

theorem eqvSubmodule_2 (ST : LabNeZeroOfApplyScData w sc g S hi q J P s cS) (s₀ : ℝ≥0) :
    Eqv (spanUnivLab ST s₀) ∧ ∀ G : MixedSampleSpace → ST.RedData, IsUniformLocal G → (spanUnivLab ST s₀ G).firstMoment = 0 ∧ IsFixedByStabilizer G (spanUnivLab ST s₀ G) := by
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
    refine ⟨?_, ?_⟩
    · unfold spanUnivLab
      have hm : (entropyFiltration w.A.toGaussianGeometry G).firstMoment = 0 := (w.A.toGaussianGeometry.normIdentity (setoidKer hG.1)).1
      rw [L2Filtration.addIdentity, L2Filtration.addIdentity, L2Filtration.mulIdentity_2, PairMemDomUpperData.spanUnivEqZero w _ _ hu, PairMemDomUpperData.spanUnivEqZero w _ _ hy, hm]
      simp
    · unfold spanUnivLab
      have h1 : IsFixedByStabilizer G (w.spanUniv_6 ST.lab_2 (fun α => (s α).toNNReal) fun α ω => (G ω).1 α) :=
        (PairMemDomUpperData.submoduleMatrixGtSpanUniv w ST.lab_2 _ hu).mono fun ω ω' h => by dsimp only; rw [h]
      have h2 : IsFixedByStabilizer G (w.spanUniv_6 ST.MatrixSuccCondition (fun α => (s α).toNNReal) fun α ω =>
          submoduleZMod_43 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α) :=
        (PairMemDomUpperData.submoduleMatrixGtSpanUniv w ST.MatrixSuccCondition _ hy).mono fun ω ω' h => by simp only [submoduleZMod_43, h]
      have h3 : IsFixedByStabilizer G (s₀ • entropyFiltration w.A.toGaussianGeometry G) := (submoduleMatrixIsClosed G).1.smul _ _ (submoduleMatrix_3 hG.1)
      exact (submoduleMatrixIsClosed G).1.box _ ((submoduleMatrixIsClosed G).1.box _ h1 _ h2) _ h3

theorem spanUnivLeMul (ST : LabNeZeroOfApplyScData w sc g S hi q J P s cS)
    (xInProof_13 : ∀ α, (S α).BelowInProof (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : (P : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (realInProof_68 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ} (hq : ∀ α, Real.log (q α) ≤ z)
    (hz : z ≤ sc.T) (X : ∀ α, MixedSampleSpace → ZMod (q α)) (hX : IsUniformLocal fun ω α => X α ω) :
    radius (w.spanUniv_2 J X) ≤ 3 * sc.T := by
  have hI : MutuallyIndependent X := (iffCardSubmoduleIndep.mp hX).2
  have hc : ∀ α, ((J α).Y (X α)).firstMoment = 0 ∧ IsFixedByStabilizer (X α) ((J α).Y (X α)) := fun α =>
    ⟨(J α).mean (X α) ((iffCardSubmoduleIndep.mp hX).1 α), (J α).fix (X α) ((iffCardSubmoduleIndep.mp hX).1 α)⟩
  obtain ⟨-, hn, -⟩ := zMod_8 hI hc hc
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

theorem spanUnivLeCard (ST : LabNeZeroOfApplyScData w sc g S hi q J P s cS)
    (xInProof_13 : ∀ α, (S α).BelowInProof (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : (P : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (realInProof_68 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ} (hq : ∀ α, Real.log (q α) ≤ z)
    (hz : z ≤ sc.T) (U : ∀ α, MixedSampleSpace → ZMod (ST.hLogBound_2 α)) (hU : IsUniformLocal fun ω α => U α ω)
    (Y : ∀ α, MixedSampleSpace → ZMod (ST.D α * ST.h ^ 2)) (hY : IsUniformLocal fun ω α => Y α ω) :
    radius (w.spanUniv_6 ST.lab_2 (fun α => (s α).toNNReal) U) ≤ s₀ * √(2 * Fintype.card σ * z) ∧
      radius (w.spanUniv_6 ST.MatrixSuccCondition (fun α => (s α).toNNReal) Y) ≤ s₀ * √(2 * Fintype.card σ * z) := by
  have hβ := g.hValuePos
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hs0 : ∀ α, 0 ≤ s α := fun α => by
    rcases hs α with h | ⟨h1, -⟩
    · rw [h]
    · exact le_trans (by positivity) h1
  have hs' : ∀ α, (s α).toNNReal ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.mpr (hs₀ α)
  have hg : ∀ α (k : ℕ), rangeIoi ST.scInProof.n (rangeFinDet g (S α) (hi α) (s α) P (s α) k)
      (rangeFinDet g (S α) (hi α) (s α) P (s α) k) + 100 * ST.scInProof.e * ST.scInProof.T ≤ 2 * z := fun α k =>
    (rangeIoiLeLog_2 ST hf hs0 α k).trans (by linarith [hq α])
  exact ⟨spanUnivLeCard_3 ST.lab_2 hs' (fun α => hg α 0) U hU, spanUnivLeCard_3 ST.MatrixSuccCondition hs' (fun α => hg α 1) Y hY⟩

theorem spanLeCard_4 (ST : LabNeZeroOfApplyScData w sc g S hi q J P s cS)
    (xInProof_13 : ∀ α, (S α).BelowInProof (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : (P : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (realInProof_68 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ} (hq : ∀ α, Real.log (q α) ≤ z)
    (hz : z ≤ sc.T) (Ω : σ → ℕ) (hOneBound_33 : ∀ α, 1 ≤ Ω α) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (hvImpl : ∀ α, Real.log (v α) ≤ z) (X : MixedSampleSpace → ∀ α, ZMod (q α)) (Rx : MixedSampleSpace → ∀ α, Fin (v α)) (G : MixedSampleSpace → ST.RedData)
    (hU : IsUniformLocal (pairVariables (pairVariables X Rx) G)) :
    radius ((boxSum Finset.univ fun α => (s α).toNNReal • entropyFiltration w.A.toGaussianGeometry
              (fun ω => (((X ω α).val : ZMod (P : ℕ)), (X ω α).val / Ω α, Rx ω α))) ⊞₂ spanUnivLab ST s₀ G) ≤ 10 * s₀ * √(Fintype.card σ * z) ∧
      radius (spanUnivLab ST s₀ G) ≤ 10 * s₀ * √(Fintype.card σ * z) := by
  have hG : IsUniformLocal G := ExportDependsOnTheory.submoduleHASubmodule hU
  have hXR : IsUniformLocal (pairVariables X Rx) := ExportDependsOnTheory.submoduleSubmoduleHA hU
  obtain ⟨hu, hy⟩ := indepIffMonoGt ST hG
  obtain ⟨ha, hb⟩ := spanUnivLeCard ST xInProof_13 hf hP hσ hs hs₀ realInProof_68 hq hz (fun α ω => (G ω).1 α) hu
    (fun α ω => submoduleZMod_43 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α) hy
  have hF := cardBound_56 ST hq hG.1
  have hs' : ∀ α, (s α).toNNReal ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.mpr (hs₀ α)
  have hB := spanLeCard_5 hq hvImpl hs' w.A
    (fun α p => (((p.1.val : ℕ) : ZMod (P : ℕ)), p.1.val / Ω α, p.2)) X Rx hXR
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
      (s₀ • entropyFiltration w.A.toGaussianGeometry G)
    have e2 := addBound_19 (w.spanUniv_6 ST.lab_2 (fun α => (s α).toNNReal) (fun α ω => (G ω).1 α))
      (w.spanUniv_6 ST.MatrixSuccCondition (fun α => (s α).toNNReal)
        (fun α ω => submoduleZMod_43 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α))
    rw [valuationIdentity_3] at e1
    rw [h2] at ha hb
    have e3Impl : (s₀ : ℝ) * radius (entropyFiltration w.A.toGaussianGeometry G) ≤ s₀ * (2 * √(Fintype.card σ * z)) :=
      mul_le_mul_of_nonneg_left hF hToNNReal_8
    nlinarith
  have hsr : 0 ≤ (s₀ : ℝ) * √(Fintype.card σ * z) := mul_nonneg hToNNReal_8 hr0
  refine ⟨?_, by linarith⟩
  rw [h2] at hB
  have e4 := addBound_19 (boxSum Finset.univ fun α => (s α).toNNReal • entropyFiltration w.A.toGaussianGeometry
    (fun ω => (((X ω α).val : ZMod (P : ℕ)), (X ω α).val / Ω α, Rx ω α))) (spanUnivLab ST s₀ G)
  linarith

end ZeroFreeHalfPlane

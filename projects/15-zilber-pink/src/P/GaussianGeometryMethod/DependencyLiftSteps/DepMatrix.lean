import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.E (submoduleInProof_16)
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

private theorem sLeStep_4 {L : Type*} [CompleteRankLattice L] (c : ℝ≥0) (x : L2Filtration L) {S : L}
    (h : S ≤ x.step 0) :
    S ≤ (c • x).step 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [RadialMetricAction.valueEqZero_3, L2Filtration.stepEqBot]
    simp
  · rw [L2Filtration.stepBoundInProof hc, zero_div]
    exact h

private theorem sLeStep_3 {L : Type*} [CompleteRankLattice L] (x y : L2Filtration L) {S : L} (hx : S ≤ x.step 0)
    (hy : S ≤ y.step 0) : S ≤ (x ⊞₂ y).step 0 := by
  have h := L2Filtration.stepBoundInProof_6 x y 0 0
  rw [add_zero] at h
  exact (le_inf hx hy).trans h

private theorem sumLeOne_2 (n c : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = c then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  have h : (Finset.univ.filter fun j : Fin n => (j : ℕ) = c).card ≤ 1 :=
    Finset.card_le_one.2 fun i hi j hj =>
      Fin.ext ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
  exact_mod_cast h

private theorem depInsert {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}
    (r : FamElimInrDepNilData dep → ℝ≥0) (c : FamElimInrDepNilData dep) (s : Finset (FamElimInrDepNilData dep)) (hc : c ∉ s) :
    G.wt (n := n) dep 0 (fun b => if b ∈ insert c s then r b else 0) =
      r c • G.wt (n := n) dep 0 (Pi.single c 1) +
        G.wt (n := n) dep 0 (fun b => if b ∈ s then r b else 0) := by
  funext q
  obtain ⟨⟨β, optionEquivLeftInProof_2⟩, j⟩ := q
  by_cases hβ : β = c
  · subst hβ
    simp only [G.wt, Finset.mem_insert, true_or, ite_true, hc, ite_false, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, Pi.zero_apply]
    split_ifs <;> simp
  · simp only [G.wt, Finset.mem_insert, hβ, false_or, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, ite_false, Pi.zero_apply]
    split_ifs <;> simp

private theorem sLeStep_5 {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Finite ι] [DecidableEq ι]
    {K : RealDepData A n} {dep : ι → ℕ} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {F : 𝒜 → submoduleInProof_16}
    {w : matrixInProof_2 dep → 𝒜 → A.idealMvPowerSeries} (hR : MonoSubgroupEquivLocBotData K F w) (hfr : ∀ P, MatrixCondition_2 P w) (x : FamElimInrDepNilData dep → A.M.F)
    (r : FamElimInrDepNilData dep → ℕ) (N : ℕ) (e : ℝ) (he : 0 ≤ e)
    (hx : ∀ b, K.subsemiringMvPolynomial F w (G.wt dep 0 (Pi.single b 1)) (x b) e 100 1) (hr : ∀ b, r b ≤ N)
    (s : Finset (FamElimInrDepNilData dep)) (hc : s.card * (N + 2) ≤ K.Q ^ 60) :
    ∃ y : A.M.F, K.subsemiringMvPolynomial F w (G.wt dep 0 fun b => if b ∈ s then (r b : ℝ≥0) else 0) y
        (s.card * (N * e + 1)) 100 (s.card * (N + 2)) ∧
      ∀ S : A.M.Sub Unit, (∀ b ∈ s, S ≤ (x b).step 0) → S ≤ y.step 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, fun S _ => ?_⟩
    · have hw : (G.wt (n := n) dep 0 fun b =>
          if b ∈ (∅ : Finset (FamElimInrDepNilData dep)) then (r b : ℝ≥0) else 0) = 0 := by
        funext q
        simp [G.wt]
      rw [hw, Finset.card_empty]
      simpa using hR.zero 100 hfr
    · rw [L2Filtration.stepEqBot]
      simp
  | @insert c s hcs ih =>
    rw [Finset.card_insert_of_notMem hcs] at hc
    obtain ⟨y, hy, hS⟩ := ih (by nlinarith)
    have h₁ : K.subsemiringMvPolynomial F w ((r c : ℝ≥0) • G.wt dep 0 (Pi.single c 1)) ((r c : ℝ≥0) • x c) (N * e) 100
        (N + 1) :=
      hR.mono _ _ _ _ _ _ _ _ (hR.smul _ _ _ _ _ (r c) (hx c))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hr c) he) le_rfl (by simpa using hr c)
    have hle : N + 1 + s.card * (N + 2) ≤ K.Q ^ 60 := by nlinarith
    have h₂ := hR.box _ _ _ _ _ _ 100 _ _ h₁ hy hle
    refine ⟨(r c : ℝ≥0) • x c ⊞₂ y, ?_, fun S hS' => ?_⟩
    · rw [depInsert (fun b => (r b : ℝ≥0)) c s hcs, Finset.card_insert_of_notMem hcs]
      refine hR.mono _ _ _ _ _ _ _ _ h₂ (le_of_eq ?_) le_rfl (le_of_eq ?_)
      · push_cast
        ring
      · ring
    · exact sLeStep_3 _ _ (sLeStep_4 _ _ (hS' c (Finset.mem_insert_self c s)))
        (hS S fun b hb => hS' b (Finset.mem_insert_of_mem hb))

private theorem depLeOne {ι : Type} {dep : ι → ℕ} {n : ℕ} (N : ℕ)
    (t : FamElimInrDepNilData dep → ℝ≥0) (α : matrixInProof_2 dep) :
    ∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
      (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)| ≤ 1 := by
  classical
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (sumLeOne_2 n (G.FamElimInrDepNilData.matrixDep α.1))
  obtain ⟨β, optionEquivLeftInProof_2⟩ := α
  simp only [G.wt, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  split_ifs with hj hb
  · have h₀ : 0 ≤ (N : ℝ) * t β := by positivity
    have h₁ := Nat.floor_le h₀
    have h₂ := Nat.lt_floor_add_one ((N : ℝ) * t β)
    push_cast
    rw [abs_le]
    constructor <;> linarith
  · simp
  · simp

theorem depMatrix_2 : DepConditionCondition_16 := by
  intro finishInProof_9 liouvilleInProof liouvilleInProof_2 liouvilleInProof_6 liouvilleInProof_5 liouvilleInProof_3 A n ι _ _ K dep τ a hN hS V t ht
  have injectiveAlgebraMap_25 := liouvilleInProof K dep τ hN hS
  have hR : MonoSubgroupEquivLocBotData K a.F (K.mvPolynomialIffEval (matrixInProof_2 dep)) := liouvilleInProof_2 K hN a.F (K.mvPolynomialIffEval (matrixInProof_2 dep))
  have hw : ∀ P, MatrixCondition_2 P (K.mvPolynomialIffEval (matrixInProof_2 dep)) := ((liouvilleInProof_6 K).1 (matrixInProof_2 dep)).frame
  have hMatrixBound_9 : Fintype.card (matrixInProof_2 dep) ≤ K.Q ^ 15 := injectiveAlgebraMap_25.card.2.2
  have hCardEqBy_41 : Fintype.card (FamElimInrDepNilData dep) ≤ K.Q ^ 15 := by
    have h := hMatrixBound_9
    rw [Fintype.card_prod, Fintype.card_bool] at h
    omega
  set N : ℕ := K.Q ^ 20 with hXIdentity_2
  have hN1 : 1 ≤ N := hN.oneLePow 20
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hPowEqBy_81 : N + 2 ≤ K.Q ^ 21 := by
    have h₁ := hN.powBoundInProof_13 (i := 20) (j := 21) (by norm_num)
    omega
  have hCardEqBy_60 : (Fintype.card (FamElimInrDepNilData dep) + 1) * (N + 2) ≤ K.Q ^ 59 := by
    have h₁ : Fintype.card (FamElimInrDepNilData dep) + 1 ≤ K.Q ^ 16 := by
      have := hN.powBoundInProof_13 (i := 15) (j := 16) (by norm_num)
      have := hN.oneLePow 15
      omega
    calc (Fintype.card (FamElimInrDepNilData dep) + 1) * (N + 2) ≤ K.Q ^ 16 * K.Q ^ 21 := Nat.mul_le_mul h₁ hPowEqBy_81
      _ = K.Q ^ 37 := by rw [← pow_add]
      _ ≤ K.Q ^ 59 := Nat.pow_le_pow_right (by have := hN.hLe_4; omega) (by norm_num)
  have hPowEqLeTrans_18 : Fintype.card (FamElimInrDepNilData dep) * (N + 2) ≤ K.Q ^ 60 :=
    (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans
      (hCardEqBy_60.trans (Nat.pow_le_pow_right (by have := hN.hLe_4; omega) (by norm_num)))
  let r : FamElimInrDepNilData dep → ℕ := fun b => ⌊(N : ℝ) * t b⌋₊
  have hr : ∀ b, r b ≤ N := fun b => by
    have h : ((r b : ℕ) : ℝ) ≤ N :=
      (Nat.floor_le (by positivity)).trans
        (mul_le_of_le_one_right hNpos.le (by exact_mod_cast ht b))
    exact_mod_cast h
  have hx : ∀ b, K.subsemiringMvPolynomial a.F (K.mvPolynomialIffEval (matrixInProof_2 dep)) (G.wt dep 0 (Pi.single b 1)) (V.x 0 (Pi.single b 1))
      (K.erImpl 60) 100 1 := fun b =>
    (V.rep 0 (Pi.single b 1) fun β => ⟨by simp, by by_cases h : β = b <;> simp [h]⟩).2.1
  obtain ⟨y, hy, hstepImpl⟩ := sLeStep_5 hR hw (fun b => V.x 0 (Pi.single b 1)) r N
    (K.erImpl 60) (hN.valuePos_4 60).le hx hr Finset.univ (by rw [Finset.card_univ]; exact hPowEqLeTrans_18)
  refine ⟨(N : ℝ≥0)⁻¹ • y, ?_, fun S hS' => ?_⟩
  ·
    have hxt : K.subsemiringMvPolynomial a.F (K.mvPolynomialIffEval (matrixInProof_2 dep)) (G.wt dep 0 t) (V.x 0 t) (K.erImpl 60) 100 1 :=
      (V.rep 0 t fun β => ⟨by simp, ht β⟩).2.1
    have isIntegralInProof_183 := hR.smul _ _ _ _ _ N hxt
    have evalEqZero_3 : K.S.FamImpl a.F ((10 : ℕ) * K.π) :=
      ((liouvilleInProof_5 K hN).2 a.F a.wittVector_4 a.hElimGt hMatrixBound_9).1 (fun α => (a.size α).2) 10 (by norm_num)
    have hd := (liouvilleInProof_3 K hN a.F _ _ _ _ _ _ _ _ _ _ _ evalEqZero_3 isIntegralInProof_183 hy (by norm_num) (by norm_num)
      (by rw [Finset.card_univ]; nlinarith)).1
    have hdist := (abs_sub_le_iff.1 hd).1
    have hgd := (finishInProof_9 K.S ((N : ℝ≥0) • G.wt dep 0 t)
      (G.wt dep 0 fun b => if b ∈ Finset.univ then (r b : ℝ≥0) else 0)).1
    simp only [Finset.mem_univ, ite_true] at hgd
    have hsum : ∑ α : matrixInProof_2 dep, (∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
        (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)|) ^ 2 ≤ K.Q ^ 15 := by
      refine le_trans (Finset.sum_le_sum fun α _ =>
        pow_le_one₀ (Finset.sum_nonneg fun j _ => abs_nonneg _)
        (depLeOne N t α)) ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact_mod_cast hMatrixBound_9
    set u := K.erImpl 10 with hu
    have hu1 : 1 ≤ u := hN.oneBound_7 (by norm_num)
    have hlam : K.lam = (K.Q : ℝ) ^ 10 * u := by
      rw [hN.powIdentity_4 (a := 10) (i := 0) (j := 10) rfl, RealDepData.LamLowDepData.lamIdentity_3]
    have hDepBound : valuationLtOne K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) ≤
        (K.Q : ℝ) ^ 18 * u := by
      have hM : 0 ≤ (K.Q : ℝ) ^ 18 * u := by positivity
      have hsq : valuationLtOne K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) ^ 2 ≤
          ((K.Q : ℝ) ^ 18 * u) ^ 2 := by
        refine hgd.trans ?_
        have hk := hN.mulLeLam
        have h₁ : (n : ℝ) * K.S.κ * ∑ α : matrixInProof_2 dep,
            (∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
            (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)|) ^ 2 ≤
            2 / 5 * K.Q * K.lam ^ 2 * (K.Q : ℝ) ^ 15 :=
          mul_le_mul hk hsum (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        refine h₁.trans ?_
        rw [hlam]
        have hQ := hN.starPos
        have : 2 / 5 * (K.Q : ℝ) * ((K.Q : ℝ) ^ 10 * u) ^ 2 * (K.Q : ℝ) ^ 15 =
            2 / 5 * ((K.Q : ℝ) ^ 36 * u ^ 2) := by ring
        rw [this]
        have : ((K.Q : ℝ) ^ 18 * u) ^ 2 = (K.Q : ℝ) ^ 36 * u ^ 2 := by ring
        rw [this]
        have : 0 ≤ (K.Q : ℝ) ^ 36 * u ^ 2 := by positivity
        linarith
      exact (le_abs_self _).trans ((sq_le_sq.1 hsq).trans_eq (abs_of_nonneg hM))
    have hMulIdentity_110 : (N : ℝ) * K.erImpl 60 = K.erImpl 40 := by
      rw [hXIdentity_2, Nat.cast_pow]
      exact hN.powIdentity_4 (a := 20) rfl
    have hPowEqPowIdentity_5 : (K.Q : ℝ) ^ 15 * K.erImpl 40 = K.erImpl 25 := hN.powIdentity_4 (a := 15) rfl
    have hUnivEqHcard : (Fintype.card (FamElimInrDepNilData dep) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast hCardEqBy_41
    have hE : ((Finset.univ : Finset (FamElimInrDepNilData dep)).card : ℝ) * (N * K.erImpl 60 + 1) ≤
        K.erImpl 25 + (K.Q : ℝ) ^ 15 := by
      rw [Finset.card_univ, hMulIdentity_110, ← hPowEqPowIdentity_5]
      have := mul_le_mul_of_nonneg_right hUnivEqHcard (by linarith [hN.valuePos_4 40] : (0 : ℝ) ≤ K.erImpl 40 + 1)
      linarith
    have hOrderBound : K.erImpl 40 ≤ u := hN.powLePowOfLeOneInvPosLe (by norm_num)
    have memComplSingletonIff_5 : K.erImpl 25 ≤ u := hN.powLePowOfLeOneInvPosLe (by norm_num)
    have hPowIdentity_179 : 1 ≤ (K.Q : ℝ) ^ 15 := hN.oneLeLam 15
    have hA : 100 * ((K.Q : ℝ) ^ 18 * u) ≤ (K.Q : ℝ) ^ 20 * u := by
      have := hN.powLeF (i := 18) (j := 20) (by norm_num)
      nlinarith
    have hB : 100 * ((K.Q : ℝ) ^ 15 * u) ≤ (K.Q : ℝ) ^ 20 * u := by
      have := hN.powLeF (i := 15) (j := 20) (by norm_num)
      nlinarith
    have hC : (K.Q : ℝ) ^ 15 ≤ (K.Q : ℝ) ^ 15 * u := le_mul_of_one_le_right (by linarith) hu1
    have hDle : dist ((N : ℝ≥0) • V.x 0 t) y ≤ (K.Q : ℝ) ^ 20 * u := by
      have hD : u ≤ (K.Q : ℝ) ^ 15 * u := le_mul_of_one_le_left (by linarith) hPowIdentity_179
      have hLogEqHdist : dist ((N : ℝ≥0) • V.x 0 t) y ≤
          valuationLtOne K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) +
          ((N : ℝ) * K.erImpl 60 + ((Finset.univ : Finset (FamElimInrDepNilData dep)).card : ℝ) * (N * K.erImpl 60 + 1) +
            1) := by
        simp only [Finset.mem_univ, ite_true] at hdist
        linarith
      rw [hMulIdentity_110] at hLogEqHdist
      rw [hMulIdentity_110] at hE
      linarith
    have hx0 : V.x 0 t = (N : ℝ≥0)⁻¹ • ((N : ℝ≥0) • V.x 0 t) := by
      rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega) : (N : ℝ≥0) ≠ 0), one_smul]
    rw [hx0, RadialMetricAction.distIdentity, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hNpos]
    have realInProof_33 : (N : ℝ) = (K.Q : ℝ) ^ 20 := by rw [hXIdentity_2, Nat.cast_pow]
    rw [realInProof_33]
    exact hDle
  ·
    refine sLeStep_4 _ _ (hstepImpl S fun b _ => ?_)
    have h := hS' b
    have hvalImpl : V.val ⟨0, 0, Pi.single b 1, 0⟩ =
        (V.x 0 (Pi.single b 1)).step (V.subMembership 0 (Pi.single b 1) 0) := by
      change A.cardPos_2 (a.mv 0) _ = _
      rw [a.existsFilter]
      exact A.arithmeticActionImpl.one Unit _
    rw [hvalImpl] at h
    have hl : (0 : ℝ) ≤ (V.subMembership 0 (Pi.single b 1) 0 : ℝ) := by
      have := (V.subInProof 0 (Pi.single b 1) 0).1
      simpa using this
    exact h.trans ((V.x 0 (Pi.single b 1)).anti hl)

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

namespace DepOrderReductionHypothesesCondition

theorem divLeIffLe_2 {a b c ε : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (h : a ≤ b)
    (hε : 3 * b ≤ ε * c) : a / c ≤ ε :=
  (div_le_iff₀ hc).2 (by linarith)

theorem leDivIffLe {a b c ε : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (h : -b ≤ a)
    (hε : 3 * b ≤ ε * c) : -ε ≤ a / c :=
  (le_div_iff₀ hc).2 (by linarith)

theorem divLeIffLe {a b J c ε : ℝ} (hc : 0 < c) (h : a ≤ 3 * b * J)
    (hε : 3 * (b * J) ≤ ε * c) : a / c ≤ ε :=
  (div_le_iff₀ hc).2 (by linarith)

theorem addBound_441 {a b b' c : ℝ} (hc : 0 < c) (h : a ≤ b + b') :
    a / c ≤ b / c + b' / c := by
  rw [← add_div]
  exact div_le_div_of_nonneg_right h hc.le

theorem addBound_320 {a b b' i c : ℝ} (hc : 0 < c) (h : a ≤ b + b' + i) :
    a / c ≤ b / c + b' / c + i / c := by
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right h hc.le

theorem addBound_421 {p₁ p₂ i p₃ p₄ c ε : ℝ} (hc : 0 < c) (h : p₁ + p₂ + i ≤ p₃ + p₄ + 4)
    (hε : 4 ≤ ε * c) : p₁ / c + p₂ / c + i / c ≤ p₃ / c + p₄ / c + ε := by
  have h4 : 4 / c ≤ ε := (div_le_iff₀ hc).2 hε
  have h2 := div_le_div_of_nonneg_right h hc.le
  rw [add_div, add_div, add_div, add_div] at h2
  linarith

theorem mulBoundInProof_381 {l lm g r σ J : ℝ} (hσ : 0 < σ) (hJImpl : 0 < J) (h : l ≤ lm * (g * σ) * r) :
    l / (σ * J) ≤ lm / J * g * r := by
  rw [div_le_iff₀ (mul_pos hσ hJImpl)]
  refine h.trans (le_of_eq ?_)
  field_simp

theorem mulLeAdd_78 {Γ X io Ψ₁ matrixMvPolynomial_41 e σ J ε : ℝ} (hσ : 0 < σ) (hJImpl : 0 < J) (inlInProof_59 : 0 ≤ io)
    (hL : io ≤ Γ * σ * J * X - Ψ₁ - matrixMvPolynomial_41 + e) (he : e ≤ ε * (σ * J)) :
    (0 - Γ) * X ≤ 0 - Ψ₁ / (σ * J) - matrixMvPolynomial_41 / (σ * J) + ε := by
  have hc : 0 < σ * J := mul_pos hσ hJImpl
  refine le_of_mul_le_mul_left ?_ hc
  have eL : σ * J * ((0 - Γ) * X) = -(Γ * σ * J * X) := by ring
  have eRImpl : σ * J * (0 - Ψ₁ / (σ * J) - matrixMvPolynomial_41 / (σ * J) + ε) = -Ψ₁ - matrixMvPolynomial_41 + ε * (σ * J) := by
    field_simp
    ring
  rw [eL, eRImpl]
  linarith

theorem mulLeLen {submoduleCompletionLen g σ J submoduleCompletion memOfValuationLeOne hMem_40 len io X Γ Ψ₁ matrixMvPolynomial_41 e e' ε : ℝ} (hσ : 0 < σ) (hJImpl : 0 < J)
    (hClosedBallMembership : 0 ≤ X) (hX1 : X ≤ 1) (hValueNonneg_33 : 0 ≤ submoduleCompletionLen) (hG : 0 ≤ submoduleCompletion) (hValueNonneg_30 : 0 ≤ memOfValuationLeOne) (hx : g * σ ≤ submoduleCompletion + 1)
    (hsh : submoduleCompletion * (submoduleCompletionLen - memOfValuationLeOne) ≤ hMem_40) (hix : hMem_40 * X - len ≤ io) (hL : io ≤ Γ * σ * J * X - Ψ₁ - matrixMvPolynomial_41 + e)
    (hPowLeJ_5 : submoduleCompletion * memOfValuationLeOne + submoduleCompletionLen ≤ e') (hErrBound : e + e' ≤ ε * (σ * J)) :
    (submoduleCompletionLen / J * g - Γ) * X ≤ len / (σ * J) - Ψ₁ / (σ * J) - matrixMvPolynomial_41 / (σ * J) + ε := by
  have hc : 0 < σ * J := mul_pos hσ hJImpl
  have h1 : submoduleCompletionLen * (g * σ) * X ≤ submoduleCompletionLen * (submoduleCompletion + 1) * X :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hValueNonneg_33) hClosedBallMembership
  have h2 : submoduleCompletion * (submoduleCompletionLen - memOfValuationLeOne) * X ≤ hMem_40 * X := mul_le_mul_of_nonneg_right hsh hClosedBallMembership
  have h3 : (submoduleCompletion * memOfValuationLeOne + submoduleCompletionLen) * X ≤ submoduleCompletion * memOfValuationLeOne + submoduleCompletionLen :=
    mul_le_of_le_one_right (add_nonneg (mul_nonneg hG hValueNonneg_30) hValueNonneg_33) hX1
  have e1 : submoduleCompletionLen * (submoduleCompletion + 1) * X = submoduleCompletion * (submoduleCompletionLen - memOfValuationLeOne) * X + (submoduleCompletion * memOfValuationLeOne + submoduleCompletionLen) * X := by ring
  have key : submoduleCompletionLen * (g * σ) * X - Γ * σ * J * X ≤ len - Ψ₁ - matrixMvPolynomial_41 + ε * (σ * J) := by linarith
  refine le_of_mul_le_mul_left ?_ hc
  have eL : σ * J * ((submoduleCompletionLen / J * g - Γ) * X) = submoduleCompletionLen * (g * σ) * X - Γ * σ * J * X := by field_simp
  have eRImpl : σ * J * (len / (σ * J) - Ψ₁ / (σ * J) - matrixMvPolynomial_41 / (σ * J) + ε) =
      len - Ψ₁ - matrixMvPolynomial_41 + ε * (σ * J) := by field_simp
  rw [eL, eRImpl]
  exact key

section NumberFieldLogHeightCondition
variable {A : SubmoduleMaskElimMaskData} {n : ℕ} {K : RealDepData A n}

theorem sigLePow (h : K.LamLowDepData) : K.erImpl 2 / K.sig ≤ 2 / (K.Q : ℝ) ^ 2 := by
  have hs := h.lamLeSig.1
  have hl := h.lamStrictBound
  have hQ := h.powStrictBound_2 2
  have e : K.erImpl 2 * (K.Q : ℝ) ^ 2 = K.lam := by
    rw [RealDepData.LamLowDepData.lamIdentity_4]
    exact div_mul_cancel₀ _ hQ.ne'
  rw [div_le_div_iff₀ h.sigPosInProof hQ, e]
  linarith

theorem sigLePow_2 (h : K.LamLowDepData) : 4 / (K.sig * K.J) ≤ 2 / (K.Q : ℝ) ^ 2 := by
  have hs := h.lamLeSig.1
  have hl := h.lamBound_3
  have hQ := h.powStrictBound_2 2
  have hJImpl : 100 * (K.Q : ℝ) ^ 2 ≤ K.J := (h.powLeF (by norm_num : 2 < 60)).trans h.powBoundInProof_9
  have hσ : (1 / 2 : ℝ) ≤ K.sig := by linarith
  have hSigEqMulLeMulOfNonnegRight : 1 / 2 * K.J ≤ K.sig * K.J := mul_le_mul_of_nonneg_right hσ h.valuePos_3.le
  rw [div_le_div_iff₀ (mul_pos h.sigPosInProof h.valuePos_3) hQ]
  linarith

theorem powBoundInProof_719 {m : ℕ} (h : K.LamLowDepData) (hQ : K.Q = 100 * m ^ 3) :
    3 * (2 / (K.Q : ℝ) ^ 2) ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have := h.hLe_4
      rw [hQ, h0] at this
      norm_num at this
    · exact h0
  have negYInProof : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
  have h6Impl : (0 : ℝ) < (m : ℝ) ^ 6 := by positivity
  have e : (100 * (m : ℝ) ^ 3) ^ 2 = 10000 * (m : ℝ) ^ 6 := by ring
  rw [negYInProof, e, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem mulLeSig {m : ℕ} (h : K.LamLowDepData) (hQ : K.Q = 100 * m ^ 3) :
    3 * (K.erImpl 2 * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) ∧
      4 ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) := by
  have a1 := sigLePow h
  have a2 := sigLePow_2 h
  have a3 := powBoundInProof_719 h hQ
  have hσ := h.sigPosInProof
  have hJImpl := h.valuePos_3
  have hc : 0 < K.sig * K.J := mul_pos hσ hJImpl
  have h2 : (0 : ℝ) ≤ 2 / (K.Q : ℝ) ^ 2 := by positivity
  constructor
  · have b1Impl : K.erImpl 2 ≤ 2 / (K.Q : ℝ) ^ 2 * K.sig := (div_le_iff₀ hσ).1 a1
    have b2Impl : K.erImpl 2 * K.J ≤ 2 / (K.Q : ℝ) ^ 2 * K.sig * K.J := mul_le_mul_of_nonneg_right b1Impl hJImpl.le
    have b3Impl : 3 * (2 / (K.Q : ℝ) ^ 2) * (K.sig * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) :=
      mul_le_mul_of_nonneg_right a3 hc.le
    have e : 3 * (2 / (K.Q : ℝ) ^ 2 * K.sig * K.J) = 3 * (2 / (K.Q : ℝ) ^ 2) * (K.sig * K.J) := by
      ring
    linarith
  · have b1Impl : 4 ≤ 2 / (K.Q : ℝ) ^ 2 * (K.sig * K.J) := (div_le_iff₀ hc).1 a2
    have b2Impl : 2 / (K.Q : ℝ) ^ 2 * (K.sig * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) :=
      mul_le_mul_of_nonneg_right (by linarith) hc.le
    linarith

theorem sigLeMul (h : K.LamLowDepData) : K.Q * K.sig * K.S.memOfValuationLeOne + K.J / 2 ≤ 2 * (K.erImpl 2 * K.J) := by
  have hσ : K.sig ≤ K.lam := by linarith [h.lamLeSig.2, h.lamStrictBound]
  have hValueNonneg_30 := h.logDetEqMax.2.1
  have hPowIdentity_727 : K.S.memOfValuationLeOne ≤ K.J / (K.Q : ℝ) ^ 60 := by linarith [h.logDetEqMax.1, h.logDetEqMax.2.2.1]
  have hQ := h.starPos
  have a1 : K.Q * K.sig * K.S.memOfValuationLeOne ≤ K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hσ hQ.le) hPowIdentity_727 hValueNonneg_30 (mul_nonneg hQ.le h.lamStrictBound.le)
  have e : K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) = K.Q * K.erImpl 60 * K.J := by
    rw [RealDepData.LamLowDepData.lamIdentity_4]
    ring
  have a2 : K.Q * K.erImpl 60 = K.erImpl 59 := h.addIdentity_58 59
  have a3 : K.erImpl 59 ≤ K.erImpl 2 := h.powLePowOfLeOneInvPosLe (by norm_num)
  have a4Impl : 1 ≤ K.erImpl 2 := h.oneBound_7 (by norm_num)
  have hJImpl := h.valuePos_3
  have ackBound_2 : K.erImpl 59 * K.J ≤ K.erImpl 2 * K.J := mul_le_mul_of_nonneg_right a3 hJImpl.le
  have ackBound_3 : K.J ≤ K.erImpl 2 * K.J := le_mul_of_one_le_left hJImpl.le a4Impl
  rw [e, a2] at a1
  linarith

end NumberFieldLogHeightCondition

section CMFieldPropertiesImpl
variable {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDepData A n} {dep : ι → ℕ}
  {τ : ι → ℝ≥0} {a : DepPrimesMatrixDepData K dep τ}

theorem finInProof_14 (V : a.DepSubMembershipFinDepData) (x : G.DepTightData dep (ι → K.C → ℤ)) : A.SubGenBotBotMemCases (V.val x) :=
  SubmoduleMaskElimMaskData.actApp _ ((V.fin _ _).2 _)

theorem evalLeLevel {α : Type} {f : α → A.M.Sub Unit} (hf : ∀ i, A.SubGenBotBotMemCases (f i)) (x : submoduleInProof_6 α) :
    A.SubGenBotBotMemCases (x.eval f) := by
  induction x with
  | atom i => exact hf i
  | sup x y ih ih' => exact SubmoduleMaskElimMaskData.submoduleSystemSup ih ih'
  | inf x y ih ih' => exact SubmoduleMaskElimMaskData.submoduleSystemInf ih ih'

theorem relNonneg_2 (S S' : A.M.Sub Unit) : 0 ≤ RealValuedLattice.rel S S' ∧ RealValuedLattice.rel S S' ≤ 1 := by
  have h1 : RealValuedLattice.val (S ⊓ S') ≤ RealValuedLattice.val S := RealValuedLattice.strict.monotone inf_le_left
  have h2 : RealValuedLattice.val S ≤ RealValuedLattice.val (⊤ : A.M.Sub Unit) := RealValuedLattice.strict.monotone le_top
  have h3 : RealValuedLattice.val (⊥ : A.M.Sub Unit) ≤ RealValuedLattice.val (S ⊓ S') := RealValuedLattice.strict.monotone bot_le
  have h4 : RealValuedLattice.val (⊥ : A.M.Sub Unit) = 0 := CompleteRankLattice.val_bot
  have h5 : RealValuedLattice.val (⊤ : A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  unfold RealValuedLattice.rel
  constructor <;> linarith

end CMFieldPropertiesImpl

section FinDecDepRulesData
variable {A : SubmoduleMaskElimMaskData} {T : FinDecDepRulesData} {K : RealDepData A T.n} {a : DepPrimesMatrixDepData K T.dep T.τ}
  (c : T.V → T.ι → K.C → ℤ)

def depInProof_129 (x : E.AtomRulesTheory.RelativeInequalityAt T) : G.DepTightData T.dep (T.ι → K.C → ℤ) :=
  G.DepTightData.map (fun v : E.AtomRulesTheory.Pt T => c v.1) x

def elimInProof_102 (o : Option T.V) : T.ι → K.C → ℤ := o.elim 0 c

variable {c}

theorem evalGtDep (V : a.DepSubMembershipFinDepData) (x : submoduleInProof_6 (E.AtomRulesTheory.RelativeInequalityAt T)) :
    A.SubGenBotBotMemCases (x.eval fun b => V.val (depInProof_129 c b)) :=
  evalLeLevel (fun _ => finInProof_14 V _) x

theorem depIdentity_99 (hz : c T.o = 0) (s t : FamElimInrDepNilData T.dep → ℝ≥0) (β : ℝ) :
    depInProof_129 c ⟨0, s, t, β⟩ = ⟨0, s, t, β⟩ :=
  congrArg (fun z => (⟨z, s, t, β⟩ : G.DepTightData T.dep (T.ι → K.C → ℤ))) hz

theorem depEqSubmatrixIdentity (hz : c T.o = 0) (s : PrimePowerModules.UltrafilterTendstoAtTopRepData) (ϖ : T.ι) (g θ : ℝ) :
    depInProof_129 c (G.UltrafilterTendstoAtTopRepData.isOpenMemTarget T.dep s (0 : E.AtomRulesTheory.Pt T) {ϖ} (g + θ)) =
      ⟨0, fun β => if G.FamElimInrDepNilData.submatrixIdentity β ∈ ({ϖ} : Finset T.ι) then 1 else 0, 0,
        G.subgroupEquivEval T.dep {ϖ} * s.A - θ * s.N - g * s.N⟩ := by
  change (⟨c T.o, fun β => if G.FamElimInrDepNilData.submatrixIdentity β ∈ ({ϖ} : Finset T.ι) then 1 else 0, 0,
      G.subgroupEquivEval T.dep {ϖ} * s.A - (g + θ) * s.N⟩ : G.DepTightData T.dep (T.ι → K.C → ℤ)) = _
  rw [hz]
  congr 1
  ring

theorem elimInProof_101 (hadm : ∀ v, a.IntegralIdentityLogCondition (c v)) : ∀ o, a.IntegralIdentityLogCondition (elimInProof_102 c o)
  | none => fun l I => by
    change |(((0 : T.ι → K.C → ℤ) l I : ℤ) : ℝ)| ≤ _
    rw [Pi.zero_apply, Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  | some v => hadm v

theorem depInProof_100 {m : ℕ} (hadm : ∀ v, a.IntegralIdentityLogCondition (c v)) {b : E.AtomRulesTheory.RelativeInequalityAt T}
    (hb : E.AtomRulesTheory.RelativeInequalityAt.SubringLamCondition T m b) : a.SubringLamCondition (depInProof_129 c b) :=
  And.intro (hadm _) (And.intro hb.1 hb.2.1)

theorem depForAllData_2 {m : ℕ} (hadm : ∀ v, a.IntegralIdentityLogCondition (c v)) {x : submoduleInProof_6 (E.AtomRulesTheory.RelativeInequalityAt T)}
    (hx : x.ForAllDataInProof (E.AtomRulesTheory.RelativeInequalityAt.SubringLamCondition T m)) : (x.map (depInProof_129 c)).ForAllDataInProof a.SubringLamCondition :=
  submoduleInProof_6.ForAllDataInProof.accCard (q' := a.SubringLamCondition) (g := fun b => submoduleInProof_6.atom (depInProof_129 c b))
    (fun _ hb => depInProof_100 hadm hb) hx

theorem relativeInequalityAtEqElim {m : ℕ} (hz : c T.o = 0) (finsuppSingle_53 : ∀ v ∈ T.small, ExpLogCondition_2 K a.q a.PrimrecConstCondition (c v)) :
    ∀ (o : Option T.V) (b : E.AtomRulesTheory.RelativeInequalityAt T), E.AtomRulesTheory.RelativeInequalityAt.SubringLamCondition T m b → E.AtomRulesTheory.RelativeInequalityAt.relativeInequalityAt_2 T o b →
      (depInProof_129 c b).y = elimInProof_102 c o ∨ ((depInProof_129 c b).y = 0 ∧ (depInProof_129 c b).s ≤ (depInProof_129 c b).t) ∨
        (elimInProof_102 c o = 0 ∧ ExpLogCondition_2 K a.q a.PrimrecConstCondition (depInProof_129 c b).y)
  | none, _, hb, hf => Or.inr (Or.inr ⟨rfl, finsuppSingle_53 _ (hb.2.2.2 hf)⟩)
  | some v, b, _, hf => by
    rcases (hf : b.y = (v, true) ∨ E.AtomRulesTheory.RelativeInequalityAt.DistCondition T b) with h | ⟨h0, hst⟩
    · left
      change c b.y.1 = c v
      rw [h]
    · right
      left
      refine ⟨?_, hst⟩
      change c b.y.1 = 0
      rw [h0]
      exact hz

theorem depBound_20 {m : ℕ} (hQ : K.Q = 100 * m ^ 3) {x : submoduleInProof_6 (E.AtomRulesTheory.RelativeInequalityAt T)}
    (hw : subalgebraMvPolynomial_2 x ≤ 35 * m ^ 3) :
    subalgebraMvPolynomial_2 (x.map (depInProof_129 c)) ≤ K.Q := by
  rw [PrimePowerModules.WittCellGeometry.atomSupEq, hQ]
  exact hw.trans (Nat.mul_le_mul_right _ (by norm_num))

theorem depBound_21 {m : ℕ} (hQ : K.Q = 100 * m ^ 3) {x x' : submoduleInProof_6 (E.AtomRulesTheory.RelativeInequalityAt T)}
    (hw : subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 x' ≤ 35 * m ^ 3) :
    subalgebraMvPolynomial_2 (x.map (depInProof_129 c)) + subalgebraMvPolynomial_2 (x'.map (depInProof_129 c)) ≤ K.Q := by
  rw [PrimePowerModules.WittCellGeometry.atomSupEq, PrimePowerModules.WittCellGeometry.atomSupEq, hQ]
  exact hw.trans (Nat.mul_le_mul_right _ (by norm_num))

end FinDecDepRulesData


section primeAlgebraicNumbers
variable {A : SubmoduleMaskElimMaskData} {T : FinDecDepRulesData} {K : RealDepData A T.n} {a : DepPrimesMatrixDepData K T.dep T.τ} {Q' : ℕ} {M : A.idealMvPowerSeries}
  {y : T.V → T.ι → A.idealMvPowerSeries} {e : T.V → T.ι → ℕ}

def sigInProof_7 (s : PrimePowerModules.UltrafilterTendstoAtTopRepData) (K : RealDepData A T.n) (f : Arithmetic.MatrixSubmoduleArithmeticAction T.ι T.V) : ℕ := ⌊f.g * s.N * K.sig⌋₊

def sigInProof_6 (y : T.V → T.ι → A.idealMvPowerSeries) (s : PrimePowerModules.UltrafilterTendstoAtTopRepData) (K : RealDepData A T.n) (r : Arithmetic.SubmoduleAtomRulesData T.ι T.V)
    (f : Arithmetic.MatrixSubmoduleArithmeticAction T.ι T.V) : A.idealMvPowerSeries :=
  y r.z f.ϖ ^ sigInProof_7 s K f

theorem mDivisibility_7 (hvImpl : AdmLogSmallMachineData T Q' K.J a.q M y e) {r : Arithmetic.SubmoduleAtomRulesData T.ι T.V} (hr : r ∈ T.rules)
    {f : Arithmetic.MatrixSubmoduleArithmeticAction T.ι T.V} (hf : f ∈ r.pl) : y r.z f.ϖ ∣ M :=
  ((hvImpl.mvPolynomialIffValuation r hr) f hf).1

theorem valueNeZero_570 (hM : M ≠ 0) (hvImpl : AdmLogSmallMachineData T Q' K.J a.q M y e) {r : Arithmetic.SubmoduleAtomRulesData T.ι T.V}
    (hr : r ∈ T.rules) {f : Arithmetic.MatrixSubmoduleArithmeticAction T.ι T.V} (hf : f ∈ r.pl) : y r.z f.ϖ ≠ 0 := fun h =>
  hM (zero_dvd_iff.1 (h ▸ mDivisibility_7 hvImpl hr hf))

theorem sigNeZero {s : PrimePowerModules.UltrafilterTendstoAtTopRepData} (hM : M ≠ 0) (hvImpl : AdmLogSmallMachineData T Q' K.J a.q M y e)
    {r : Arithmetic.SubmoduleAtomRulesData T.ι T.V} (hr : r ∈ T.rules) {f : Arithmetic.MatrixSubmoduleArithmeticAction T.ι T.V} (hf : f ∈ r.pl) :
    sigInProof_6 y s K r f ≠ 0 :=
  pow_ne_zero _ (valueNeZero_570 hM hvImpl hr hf)

theorem tauMulLeOfLeOneLeftLe {s : PrimePowerModules.UltrafilterTendstoAtTopRepData} {m : ℕ} (hK : K.LamLowDepData) (hT : E.AtomRulesTheory.OrderReductionHypotheses T s m)
    (hvImpl : AdmLogSmallMachineData T Q' K.J a.q M y e) {r : Arithmetic.SubmoduleAtomRulesData T.ι T.V} (hr : r ∈ T.rules)
    {f : Arithmetic.MatrixSubmoduleArithmeticAction T.ι T.V} (hf : f ∈ r.pl) : normFinrank (y r.z f.ϖ) ≤ K.J / 2 := by
  have h := ((hvImpl.mvPolynomialIffValuation r hr) f hf).2
  have hτ : (T.τ f.ϖ : ℝ) ≤ 1 := by exact_mod_cast hT.tau f.ϖ
  have hk : (0 : ℝ) ≤ 1 / (T.k : ℝ) := by positivity
  have hJImpl := hK.valuePos_3
  have h1 : ((T.τ f.ϖ : ℝ) - 1 / T.k) * K.J ≤ K.J :=
    mul_le_of_le_one_left hJImpl.le (by linarith)
  linarith

theorem sigBound_2 (s : PrimePowerModules.UltrafilterTendstoAtTopRepData) (K : RealDepData A T.n) (f : Arithmetic.MatrixSubmoduleArithmeticAction T.ι T.V)
    (h : 0 ≤ f.g * s.N * K.sig) :
    (sigInProof_7 s K f : ℝ) ≤ f.g * s.N * K.sig ∧ f.g * s.N * K.sig ≤ sigInProof_7 s K f + 1 :=
  ⟨Nat.floor_le h, (Nat.lt_floor_add_one _).le⟩

variable {m₀ : A.idealMvPowerSeries} {equivFinInProof_2 : List T.V} {c : T.V → T.ι → K.C → ℤ}

theorem valueEqZero_111 (hvImpl : AdmLogSmallMachineData T Q' K.J a.q M y e) (hc : DepAdmDepData a equivFinInProof_2 y e m₀ c) : c T.o = 0 :=
  funext fun l => hc.zero T.o l (congrFun hvImpl.zero l)

theorem valueEqZero_661 (hvImpl : AdmLogSmallMachineData T Q' K.J a.q M y e) (hc : DepAdmDepData a equivFinInProof_2 y e m₀ c)
    {r : Arithmetic.SubmoduleAtomRulesData T.ι T.V} (hr : r ∈ T.rules) : ∀ l, r.ω l ≠ T.τ l → c r.z l = 0 := by
  intro l hl
  rcases hvImpl.wt r hr l with h | ⟨-, h0⟩
  · exact absurd h hl
  · exact hc.zero r.z l h0

theorem mulNeZeroPowNeZeroNe (hM : M ≠ 0) (hvImpl : AdmLogSmallMachineData T Q' K.J a.q M y e) (hc : DepAdmDepData a equivFinInProof_2 y e m₀ c)
    {r : Arithmetic.SubmoduleAtomRulesData T.ι T.V} (hr : r ∈ T.rules) (hz : r.z ∈ equivFinInProof_2) {f : Arithmetic.MatrixSubmoduleArithmeticAction T.ι T.V}
    (hf : f ∈ r.pl) : K.val (c r.z f.ϖ) ≠ 0 ∧ y r.z f.ϖ ∣ K.val (c r.z f.ϖ) := by
  rw [hc.val r.z hz f.ϖ]
  refine ⟨mul_ne_zero (mul_ne_zero hc.ne.1 (pow_ne_zero _ ?_)) (valueNeZero_570 hM hvImpl hr hf),
    Dvd.intro_left _ rfl⟩
  exact Nat.cast_ne_zero.2 a.q.2.ne_zero

end primeAlgebraicNumbers

section Laws
variable {A : SubmoduleMaskElimMaskData} {T : FinDecDepRulesData} {K : RealDepData A T.n} {a : DepPrimesMatrixDepData K T.dep T.τ} {Q' : ℕ} {M m₀ : A.idealMvPowerSeries}
  {equivFinInProof_2 : List T.V} {y : T.V → T.ι → A.idealMvPowerSeries} {e : T.V → T.ι → ℕ} {c : T.V → T.ι → K.C → ℤ}

theorem sumLeSig (V : a.DepSubMembershipFinDepData) (s : PrimePowerModules.UltrafilterTendstoAtTopRepData) (m : ℕ) (hK : K.LamLowDepData)
    (hT : E.AtomRulesTheory.OrderReductionHypotheses T s m) (honeImpl : RulesCondition T) (hQ : K.Q = 100 * m ^ 3) (hM : M ≠ 0)
    (hsh : NormFinrankDepCondition K a.q M)
    (hvImpl : AdmLogSmallMachineData T Q' K.J a.q M y e) (hS : ∀ r ∈ T.rules, r.z ∈ equivFinInProof_2 ∧ a.IntegralIdentityLogCondition_2 r.ω)
    (hc : DepAdmDepData a equivFinInProof_2 y e m₀ c) (sigInProof_8 : DepForAllDataCondition_3 V) (differentiableOnEqExp : ∀ x : A.idealMvPowerSeries, 0 ≤ normFinrank x)
    (hOneBound_44 : ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧
      ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q)
    {r : Arithmetic.SubmoduleAtomRulesData T.ι T.V} (hr : r ∈ T.rules) (x x' : submoduleInProof_6 (E.AtomRulesTheory.RelativeInequalityAt T))
    (hx : x.ForAllDataInProof (E.AtomRulesTheory.RelativeInequalityAt.SubringLamCondition T m)) (hx' : x'.ForAllDataInProof (E.AtomRulesTheory.RelativeInequalityAt.SubringLamCondition T m))
    (hw : subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 x' ≤ 35 * m ^ 3)
    (hβ : ∀ β, (x.eval fun b => V.val (depInProof_129 c b)) ≤
      V.val (depInProof_129 c ⟨0, 0, Pi.single β 1, 0⟩))
    (hCutEqMin : ((x.eval fun b => V.val (depInProof_129 c b)) ⊔ (x'.eval fun b => V.val (depInProof_129 c b))) ⊓
      V.val (depInProof_129 c (G.UltrafilterTendstoAtTopRepData.aevalEqRange T.dep s r.ω r.γ)) ≤ (x'.eval fun b => V.val (depInProof_129 c b))) :
    ((r.pl.map fun f => normFinrank (y r.z f.ϖ) / K.J * (f.g * s.N)).sum - r.γ * s.N) *
        RealValuedLattice.rel (x.eval fun b => V.val (depInProof_129 c b)) (x'.eval fun b => V.val (depInProof_129 c b)) ≤
      (r.pl.map fun f => A.B.indepConditionNorm a.q (sigInProof_6 y s K r f) (x.eval fun b => V.val (depInProof_129 c b))
          (x'.eval fun b => V.val (depInProof_129 c b)) / (K.sig * K.J)).sum -
        a.matrixDep_2 (c r.z) (x.eval fun b => V.val (depInProof_129 c b)) / (K.sig * K.J) -
        a.matrixDep_2 0 (x'.eval fun b => V.val (depInProof_129 c b)) / (K.sig * K.J) +
          1 / (1200 * (m : ℝ) ^ 6) := by
  have hz := valueEqZero_111 hvImpl hc
  have hβ' : ∀ β, (x.map (depInProof_129 c)).eval V.val ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩ := by
    intro β
    rw [submoduleInProof_6.evalIdentity_17, ← depIdentity_99 hz]
    exact hβ β
  have hEval_5 : ((x.map (depInProof_129 c)).eval V.val ⊔ (x'.map (depInProof_129 c)).eval V.val) ⊓
      V.val ⟨0, 0, fun β => r.ω (G.FamElimInrDepNilData.submatrixIdentity β), r.γ * s.N⟩ ≤ (x'.map (depInProof_129 c)).eval V.val := by
    rw [submoduleInProof_6.evalIdentity_17, submoduleInProof_6.evalIdentity_17, ← depIdentity_99 hz]
    exact hCutEqMin
  have hL := sigInProof_8 (c r.z) r.ω (r.γ * s.N) (x.map (depInProof_129 c)) (x'.map (depInProof_129 c)) (hc.adm r.z)
    (hS r hr).2 (hOneBound_44 r hr).1 (valueEqZero_661 hvImpl hc hr) (depForAllData_2 hc.adm hx)
    (depForAllData_2 hc.adm hx') (depBound_21 hQ hw) hβ' hEval_5
  rw [submoduleInProof_6.evalIdentity_17, submoduleInProof_6.evalIdentity_17] at hL
  have hW := evalGtDep (c := c) V x
  have hW' := evalGtDep (c := c) V x'
  have inlInProof_59 := (K.S.bGt.twist.fromColsBound a.q a.Λ _ _ hW hW').1
  have hErrBound := (mulLeSig hK hQ).1
  have torsionPoints_2 := mul_nonneg (hK.valuePos_4 2).le hK.valuePos_3.le
  have hlen := honeImpl r hr
  rcases hplImpl : r.pl with _ | ⟨f, _ | ⟨f', l⟩⟩
  · simp only [List.map_nil, List.sum_nil]
    exact mulLeAdd_78 hK.sigPosInProof hK.valuePos_3 inlInProof_59 hL (by linarith)
  · have hf : f ∈ r.pl := by
      rw [hplImpl]
      exact List.mem_singleton_self f
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    obtain ⟨-, hg0, hgQImpl⟩ := (hOneBound_44 r hr).2 f hf
    have hx0 : 0 ≤ f.g * s.N * K.sig := mul_nonneg hg0 hK.sigPosInProof.le
    obtain ⟨hG1Impl, hG2Impl⟩ := sigBound_2 s K f hx0
    have hG0Impl : (0 : ℝ) ≤ sigInProof_7 s K f := Nat.cast_nonneg _
    have hValueNonneg_30 := hK.logDetEqMax.2.1
    have hEDistinct := (hsh _ (sigInProof_7 s K f) (mDivisibility_7 hvImpl hr hf)).2
    have hix := (K.S.bGt.len.index a.q (sigInProof_6 y s K r f) _ _ ⊥
      (sigNeZero hM hvImpl hr hf) hW hW').2.2
    have hValueNonneg_33 := tauMulLeOfLeOneLeftLe hK hT hvImpl hr hf
    have hGLeLam : (sigInProof_7 s K f : ℝ) * K.S.memOfValuationLeOne ≤ K.Q * K.sig * K.S.memOfValuationLeOne :=
      mul_le_mul_of_nonneg_right (hG1Impl.trans (mul_le_mul_of_nonneg_right hgQImpl hK.sigPosInProof.le)) hValueNonneg_30
    have hPowLeJ_5 := sigLeMul hK
    obtain ⟨hClosedBallMembership, hX1⟩ := relNonneg_2 (x.eval fun b => V.val (depInProof_129 c b))
      (x'.eval fun b => V.val (depInProof_129 c b))
    exact mulLeLen hK.sigPosInProof hK.valuePos_3 hClosedBallMembership hX1 (differentiableOnEqExp _) hG0Impl hValueNonneg_30 hG2Impl hEDistinct hix hL
      (e' := 2 * (K.erImpl 2 * K.J)) (by linarith) (by linarith)
  · rw [hplImpl] at hlen
    simp at hlen

def subDep_5 (V : a.DepSubMembershipFinDepData) (s : PrimePowerModules.UltrafilterTendstoAtTopRepData) (m : ℕ) (hK : K.LamLowDepData)
    (hT : E.AtomRulesTheory.OrderReductionHypotheses T s m) (honeImpl : RulesCondition T) (hQ : K.Q = 100 * m ^ 3) (hM : M ≠ 0)
    (hsh : NormFinrankDepCondition K a.q M)
    (hvImpl : AdmLogSmallMachineData T Q' K.J a.q M y e) (hS : ∀ r ∈ T.rules, r.z ∈ equivFinInProof_2 ∧ a.IntegralIdentityLogCondition_2 r.ω)
    (hc : DepAdmDepData a equivFinInProof_2 y e m₀ c) (htop : DepForAllDataCondition_4 V) (depCondition_7 : DepCondition_12 V) (hcon : DepSigCondition V)
    (sigInProof_8 : DepForAllDataCondition_3 V) (differentiableOnEqExp : ∀ x : A.idealMvPowerSeries, 0 ≤ normFinrank x)
    (hOneBound_44 : ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧
      ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q) :
    E.AtomRulesTheory.RelativeInequalityAtArithmeticData T s m (fun v l => normFinrank (y v l) / K.J) (35 * m ^ 3)
      (1 / (1200 * (m : ℝ) ^ 6)) where
  𝔏 := A.M.Sub Unit
  val b := V.val (depInProof_129 c b)
  Ψ o S := a.matrixDep_2 (elimInProof_102 c o) S / (K.sig * K.J)
  io S S' := A.B.boundConditionPrimesLog a.q S S' / (K.sig * K.J)
  ixImpl r f S S' := A.B.indepConditionNorm a.q (sigInProof_6 y s K r f) S S' / (K.sig * K.J)
  hEvalNonneg x x' := div_nonneg (K.S.bGt.twist.fromColsBound a.q a.Λ _ _ (evalGtDep V x)
      (evalGtDep V x')).1 (mul_pos hK.sigPosInProof hK.valuePos_3).le
  finBound_2 r hr f hf S S' := by
    have hle := (K.S.bGt.len.le a.q (sigInProof_6 y s K r f) S S' (sigNeZero hM hvImpl hr hf)).2
    rw [sigInProof_6, (hsh _ _ (mDivisibility_7 hvImpl hr hf)).1] at hle
    have hx0 : 0 ≤ f.g * s.N * K.sig := mul_nonneg ((hOneBound_44 r hr).2 f hf).2.1 hK.sigPosInProof.le
    refine mulBoundInProof_381 hK.sigPosInProof hK.valuePos_3
      (hle.trans (mul_le_mul_of_nonneg_right ?_ (relNonneg_2 S S').1))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (sigBound_2 s K f hx0).1 (differentiableOnEqExp _)
  addBound_25 r hr f hf S S' S'' := addBound_441 (mul_pos hK.sigPosInProof hK.valuePos_3)
      (K.S.bGt.len.triImpl a.q _ S S' S'' (sigNeZero hM hvImpl hr hf))
  valuationPrimesLeAdd_2 r hr f hf x x' S := addBound_320 (mul_pos hK.sigPosInProof hK.valuePos_3)
      (K.S.bGt.len.index a.q _ _ _ S (sigNeZero hM hvImpl hr hf) (evalGtDep V x)
        (evalGtDep V x')).1
  valuationPrimesLeAdd r hr f hf x x' S := addBound_320 (mul_pos hK.sigPosInProof hK.valuePos_3)
      (K.S.bGt.len.index a.q _ _ _ S (sigNeZero hM hvImpl hr hf) (evalGtDep V x)
        (evalGtDep V x')).2.1
  top o x hx hw := by
    have h := htop (elimInProof_102 c o) (x.map (depInProof_129 c)) (elimInProof_101 hc.adm o)
      (depForAllData_2 hc.adm hx) (depBound_20 hQ hw)
    rw [submoduleInProof_6.evalIdentity_17] at h
    exact divLeIffLe_2 (mul_pos hK.sigPosInProof hK.valuePos_3)
      (mul_nonneg (hK.valuePos_4 2).le hK.valuePos_3.le) h (mulLeSig hK hQ).1
  fromColsBound o x x' := addBound_421 (mul_pos hK.sigPosInProof hK.valuePos_3)
      (K.S.bGt.twist.fromColsBound a.q (a.mv (elimInProof_102 c o) • a.Λ) _ _ (evalGtDep V x)
        (evalGtDep V x')).2 (mulLeSig hK hQ).2
  valuationPrimesMulVecLin o b hb hf := leDivIffLe (mul_pos hK.sigPosInProof hK.valuePos_3)
      (mul_nonneg (hK.valuePos_4 2).le hK.valuePos_3.le)
      (depCondition_7 (elimInProof_102 c o) (depInProof_129 c b) (elimInProof_101 hc.adm o) (depInProof_100 hc.adm hb)
        (relativeInequalityAtEqElim (valueEqZero_111 hvImpl hc) hc.small o b hb hf)) (mulLeSig hK hQ).1
  con r hr f hf := by
    obtain ⟨-, hplImpl⟩ := hOneBound_44 r hr
    obtain ⟨hDepPos_3, hg0, hgQImpl⟩ := hplImpl f hf
    have hx0 : 0 ≤ f.g * s.N * K.sig := mul_nonneg hg0 hK.sigPosInProof.le
    obtain ⟨hNeInProof, hdvd⟩ := mulNeZeroPowNeZeroNe hM hvImpl hc hr (hS r hr).1 hf
    have h := hcon (c r.z) f.ϖ (y r.z f.ϖ) (sigInProof_7 s K f) (f.g * s.N)
      (G.subgroupEquivEval T.dep {f.ϖ} * s.A - r.θ * s.N)
      (fun β => if G.FamElimInrDepNilData.submatrixIdentity β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0)
      (hc.adm r.z) hDepPos_3 hNeInProof hdvd (hsh _ _ (mDivisibility_7 hvImpl hr hf)).1 hgQImpl (sigBound_2 s K f hx0).1
      (sigBound_2 s K f hx0).2 (fun β => by simp only [Finset.mem_singleton])
    rw [← depEqSubmatrixIdentity (valueEqZero_111 hvImpl hc) s f.ϖ f.g r.θ] at h
    exact divLeIffLe (mul_pos hK.sigPosInProof hK.valuePos_3) h (mulLeSig hK hQ).1
  bLeFinrank r hr x x' hx hx' _ _ hw hβ hCutEqMin :=
    sumLeSig V s m hK hT honeImpl hQ hM hsh hvImpl hS hc sigInProof_8 differentiableOnEqExp hOneBound_44 hr x x' hx hx' hw hβ hCutEqMin

end Laws

end DepOrderReductionHypothesesCondition

open DepOrderReductionHypothesesCondition in
theorem hshapeEquivFin : DepConditionLiouvilleCondition_8 := by
  intro logMax_18 hshapeImpl A T K a V s m Q' M m₀ equivFinInProof_2 y e c hK hT honeImpl hQ hM hsh hvImpl hS hc htop depCondition_7 hcon
    sigInProof_8
  obtain ⟨-, -, -, hOneBound_44, -⟩ := hshapeImpl T K s m hT hQ
  exact ⟨subDep_5 V s m hK hT honeImpl hQ hM hsh hvImpl hS hc htop depCondition_7 hcon sigInProof_8
      (fun x => (logMax_18 x x).1) hOneBound_44,
    fun x => congrArg RealValuedLattice.val (submoduleInProof_6.evalIdentity_17 V.val (depInProof_129 c) x).symm⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

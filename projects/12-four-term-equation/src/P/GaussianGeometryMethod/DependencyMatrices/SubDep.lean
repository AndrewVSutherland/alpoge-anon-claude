import P.GaussianGeometryMethod.DependencyMatrices.BirationalData
import P.GaussianGeometryMethod.DependencyMatrices.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E.InlCondition Arithmetic.E.ValuationSubringMvPolynomial
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

theorem logIdentity_17 (x : ℤ) : Arithmetic.intLogHeight x = Real.log (x.natAbs : ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Arithmetic.intLogHeight]
  · have h1 : (1 : ℝ) ≤ |(x : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hx
    rw [Arithmetic.intLogHeight, max_eq_right h1, Nat.cast_natAbs, Int.cast_abs]

theorem sumIdentity_250 {α : Type} (F : α → ℝ) : ∀ l : List α, ∑ i : Fin l.length, F l[i] = (l.map F).sum
  | [] => by simp
  | a :: l => by
    show ∑ i : Fin (l.length + 1), F (a :: l)[(i : ℕ)] = _
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← sumIdentity_250 F l]
    simp

theorem divLeIffLe_2 {a b c ε : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (h : a ≤ b) (hε : 3 * b ≤ ε * c) :
    a / c ≤ ε :=
  (div_le_iff₀ hc).2 (by linarith)

theorem leDivIffLe {a b c ε : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (h : -b ≤ a) (hε : 3 * b ≤ ε * c) :
    -ε ≤ a / c :=
  (le_div_iff₀ hc).2 (by linarith)

theorem divLeIffLe {a b J c ε : ℝ} (hc : 0 < c) (h : a ≤ 3 * b * J) (hε : 3 * (b * J) ≤ ε * c) :
    a / c ≤ ε :=
  (div_le_iff₀ hc).2 (by linarith)

theorem addBound_441 {a b b' c : ℝ} (hc : 0 < c) (h : a ≤ b + b') : a / c ≤ b / c + b' / c := by
  rw [← add_div]
  exact div_le_div_of_nonneg_right h hc.le

theorem addBound_320 {a b b' i c : ℝ} (hc : 0 < c) (h : a ≤ b + b' + i) :
    a / c ≤ b / c + b' / c + i / c := by
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right h hc.le

theorem addBound_421 {p₁ p₂ i p₃ p₄ c ε : ℝ} (hc : 0 < c) (h : p₁ + p₂ + i ≤ p₃ + p₄ + 4) (hε : 4 ≤ ε * c) :
    p₁ / c + p₂ / c + i / c ≤ p₃ / c + p₄ / c + ε := by
  have h4 : 4 / c ≤ ε := (div_le_iff₀ hc).2 hε
  have h2 := div_le_div_of_nonneg_right h hc.le
  rw [add_div, add_div, add_div, add_div] at h2
  linarith

theorem mulBoundInProof_454 {l lm lp g r σ J : ℝ} (hσ : 0 < σ) (hJImpl : 0 < J) (h : l ≤ lm * (g * σ) * r) (e : lp = lm) :
    l / (σ * J) ≤ lp / J * g * r := by
  rw [div_le_iff₀ (mul_pos hσ hJImpl), e]
  refine h.trans (le_of_eq ?_)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hJImpl.ne']
  ring

theorem sumBound_180 {κ : Type} [Fintype κ] (lm ln g : κ → ℝ) {σ J γ R I Ψ₁ matrixMvPolynomial_41 E ε : ℝ} (hσ : 0 < σ) (hJImpl : 0 < J)
    (h6Impl : ∑ i, (lm i * (g i * σ) * R - ln i) ≤ I) (hL : I ≤ γ * σ * J * R - Ψ₁ - matrixMvPolynomial_41 + E) (hE : E ≤ ε * (σ * J)) :
    ((∑ i, lm i / J * g i) - γ) * R ≤ ∑ i, ln i / (σ * J) - Ψ₁ / (σ * J) - matrixMvPolynomial_41 / (σ * J) + ε := by
  have hc : 0 < σ * J := mul_pos hσ hJImpl
  have eA : ∑ i, lm i * (g i * σ) * R = (σ * J) * ((∑ i, lm i / J * g i) * R) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc', eq_div_iff hJImpl.ne']
    ring
  have eB : ∑ i, ln i = (σ * J) * ∑ i, ln i / (σ * J) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_div_cancel₀ (ln i) hc.ne').symm
  have h := h6Impl.trans hL
  rw [Finset.sum_sub_distrib, eA, eB] at h
  refine le_of_mul_le_mul_left ?_ hc
  have e₁ : σ * J * (Ψ₁ / (σ * J)) = Ψ₁ := mul_div_cancel₀ _ hc.ne'
  have e₀ : σ * J * (matrixMvPolynomial_41 / (σ * J)) = matrixMvPolynomial_41 := mul_div_cancel₀ _ hc.ne'
  have eRImpl : σ * J * (∑ i, ln i / (σ * J) - Ψ₁ / (σ * J) - matrixMvPolynomial_41 / (σ * J) + ε) =
      σ * J * ∑ i, ln i / (σ * J) - σ * J * (Ψ₁ / (σ * J)) - σ * J * (matrixMvPolynomial_41 / (σ * J)) + σ * J * ε := by ring
  have eL : σ * J * (((∑ i, lm i / J * g i) - γ) * R) = σ * J * ((∑ i, lm i / J * g i) * R) - γ * σ * J * R := by
    ring
  rw [eRImpl, e₁, e₀, eL]
  linarith

theorem sumBound_187 {α : Type} (l : List α) (lm ln g : α → ℝ) {σ J γ R I Ψ₁ matrixMvPolynomial_41 E ε : ℝ} (hσ : 0 < σ)
    (hJImpl : 0 < J) (h6Impl : ∑ i : Fin l.length, (lm l[i] * (g l[i] * σ) * R - ln l[i]) ≤ I)
    (hL : I ≤ γ * σ * J * R - Ψ₁ - matrixMvPolynomial_41 + E) (hE : E ≤ ε * (σ * J)) :
    ((l.map fun f => lm f / J * g f).sum - γ) * R ≤
      (l.map fun f => ln f / (σ * J)).sum - Ψ₁ / (σ * J) - matrixMvPolynomial_41 / (σ * J) + ε := by
  rw [← sumIdentity_250, ← sumIdentity_250]
  exact sumBound_180 (fun i => lm l[i]) (fun i => ln l[i]) (fun i => g l[i]) hσ hJImpl h6Impl hL hE

section NumberFieldLogHeightCondition
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {K : RealDepData d n}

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
    have e : 3 * (2 / (K.Q : ℝ) ^ 2 * K.sig * K.J) = 3 * (2 / (K.Q : ℝ) ^ 2) * (K.sig * K.J) := by ring
    linarith
  · have b1Impl : 4 ≤ 2 / (K.Q : ℝ) ^ 2 * (K.sig * K.J) := (div_le_iff₀ hc).1 a2
    have b2Impl : 2 / (K.Q : ℝ) ^ 2 * (K.sig * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) :=
      mul_le_mul_of_nonneg_right (by linarith) hc.le
    linarith

end NumberFieldLogHeightCondition

section CMFieldPropertiesImpl
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDepData d n} {dep : ι → ℕ}
  {τ : ι → ℝ≥0} {a : DepPrimesMatrixDepData K dep τ}

theorem DepPrimesMatrixDepData.DepSubMembershipFinDepData.finInProof_14 (V : a.DepSubMembershipFinDepData) (x : G.DepTightData dep (ι → ℤ)) : A.IsStepGenerated (V.val x) :=
  ArithmeticGaussianGeometry.actApp _ ((V.fin _ _).2 _)

theorem evalLeLevel {α : Type} {f : α → A.M.Sub Unit} (hf : ∀ i, A.IsStepGenerated (f i)) (x : submoduleInProof_6 α) : A.IsStepGenerated (x.eval f) := by
  induction x with
  | atom i => exact hf i
  | sup x y ih ih' => exact ArithmeticGaussianGeometry.submoduleSystemSup ih ih'
  | inf x y ih ih' => exact ArithmeticGaussianGeometry.submoduleSystemInf ih ih'

end CMFieldPropertiesImpl

section FinDecDepRulesData
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} (T : FinDecDepRulesData) {K : RealDepData d T.n} (a : DepPrimesMatrixDepData K T.dep T.τ)
  (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ)

def depInProof_103 (x : AtomRulesTheory.RelativeInequalityAt T) : G.DepTightData T.dep (T.ι → ℤ) :=
  G.DepTightData.map (fun v : AtomRulesTheory.Pt T => polynomialMvPolynomial_4 a.q a.PrimrecConstCondition y e v.1) x

def elimInProof_102 (o : Option T.V) : T.ι → ℤ := o.elim 0 (polynomialMvPolynomial_4 a.q a.PrimrecConstCondition y e)

variable {T a y e}

theorem evalGtDep_2 (V : a.DepSubMembershipFinDepData) (x : submoduleInProof_6 (AtomRulesTheory.RelativeInequalityAt T)) :
    A.IsStepGenerated (x.eval fun b => V.val (depInProof_103 T a y e b)) :=
  evalLeLevel (fun _ => V.finInProof_14 _) x

theorem depIdentity_88 (hz : polynomialMvPolynomial_4 a.q a.PrimrecConstCondition y e T.o = 0) (s t : FamElimInrDepNilData T.dep → ℝ≥0) (β : ℝ) :
    depInProof_103 T a y e ⟨0, s, t, β⟩ = ⟨0, s, t, β⟩ :=
  congrArg (fun z => (⟨z, s, t, β⟩ : G.DepTightData T.dep (T.ι → ℤ))) hz

theorem depEqSubmatrixIdentity (hz : polynomialMvPolynomial_4 a.q a.PrimrecConstCondition y e T.o = 0) (s : PrimePowerModules.UltrafilterTendstoAtTopRepData) (ϖ : T.ι) (g θ : ℝ) :
    depInProof_103 T a y e (G.UltrafilterTendstoAtTopRepData.isOpenMemTarget T.dep s (0 : AtomRulesTheory.Pt T) {ϖ} (g + θ)) =
      ⟨0, fun β => if G.FamElimInrDepNilData.submatrixIdentity β ∈ ({ϖ} : Finset T.ι) then 1 else 0, 0, G.eighthPowerGapRatio T.dep {ϖ} * s.A - θ * s.N - g * s.N⟩ := by
  show (⟨polynomialMvPolynomial_4 a.q a.PrimrecConstCondition y e T.o, fun β => if G.FamElimInrDepNilData.submatrixIdentity β ∈ ({ϖ} : Finset T.ι) then 1 else 0, 0,
      G.eighthPowerGapRatio T.dep {ϖ} * s.A - (g + θ) * s.N⟩ : G.DepTightData T.dep (T.ι → ℤ)) = _
  rw [hz]
  congr 1
  ring

theorem elimInProof_101 (hadm : ∀ v, a.IntegralIdentityLogCondition (polynomialMvPolynomial_4 a.q a.PrimrecConstCondition y e v)) : ∀ o, a.IntegralIdentityLogCondition (elimInProof_102 T a y e o)
  | none => fun l => by
    show |(((0 : T.ι → ℤ) l : ℤ) : ℝ)| ≤ _
    rw [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  | some v => hadm v

theorem depInProof_124 {m : ℕ} (hadm : ∀ v, a.IntegralIdentityLogCondition (polynomialMvPolynomial_4 a.q a.PrimrecConstCondition y e v)) {b : AtomRulesTheory.RelativeInequalityAt T}
    (hb : AtomRulesTheory.RelativeInequalityAt.SubringLamCondition T m b) : a.SubringLamCondition (depInProof_103 T a y e b) :=
  And.intro (hadm _) (And.intro hb.1 hb.2.1)

theorem depForAllData {m : ℕ} (hadm : ∀ v, a.IntegralIdentityLogCondition (polynomialMvPolynomial_4 a.q a.PrimrecConstCondition y e v)) {x : submoduleInProof_6 (AtomRulesTheory.RelativeInequalityAt T)}
    (hx : x.ForAllDataInProof (AtomRulesTheory.RelativeInequalityAt.SubringLamCondition T m)) : (x.map (depInProof_103 T a y e)).ForAllDataInProof a.SubringLamCondition :=
  submoduleInProof_6.ForAllDataInProof.accCard (q' := a.SubringLamCondition) (g := fun b => submoduleInProof_6.atom (depInProof_103 T a y e b)) (fun _ hb => depInProof_124 hadm hb) hx

theorem relativeInequalityAtEqElim {m : ℕ} (hz : polynomialMvPolynomial_4 a.q a.PrimrecConstCondition y e T.o = 0)
    (finsuppSingle_53 : ∀ v ∈ T.small, ExpLogCondition_2 K a.q a.PrimrecConstCondition (polynomialMvPolynomial_4 a.q a.PrimrecConstCondition y e v)) :
    ∀ (o : Option T.V) (b : AtomRulesTheory.RelativeInequalityAt T), AtomRulesTheory.RelativeInequalityAt.SubringLamCondition T m b → AtomRulesTheory.RelativeInequalityAt.relativeInequalityAt_2 T o b →
      (depInProof_103 T a y e b).y = elimInProof_102 T a y e o ∨
        ((depInProof_103 T a y e b).y = 0 ∧ (depInProof_103 T a y e b).s ≤ (depInProof_103 T a y e b).t) ∨
        (elimInProof_102 T a y e o = 0 ∧ ExpLogCondition_2 K a.q a.PrimrecConstCondition (depInProof_103 T a y e b).y)
  | none, _, hb, hf => Or.inr (Or.inr ⟨rfl, finsuppSingle_53 _ (hb.2.2.2 hf)⟩)
  | some v, b, _, hf => by
    rcases (hf : b.y = (v, true) ∨ AtomRulesTheory.RelativeInequalityAt.DistCondition T b) with h | ⟨h0, hst⟩
    · left
      show polynomialMvPolynomial_4 a.q a.PrimrecConstCondition y e b.y.1 = polynomialMvPolynomial_4 a.q a.PrimrecConstCondition y e v
      rw [h]
    · right
      left
      refine ⟨?_, hst⟩
      show polynomialMvPolynomial_4 a.q a.PrimrecConstCondition y e b.y.1 = 0
      rw [h0]
      exact hz

theorem depBound_20 {m : ℕ} (hQ : K.Q = 100 * m ^ 3) {x : submoduleInProof_6 (AtomRulesTheory.RelativeInequalityAt T)} (hw : subalgebraMvPolynomial_2 x ≤ 35 * m ^ 3) :
    subalgebraMvPolynomial_2 (x.map (depInProof_103 T a y e)) ≤ K.Q := by
  rw [PrimePowerModules.WittCellGeometry.atomSupEq, hQ]
  exact hw.trans (Nat.mul_le_mul_right _ (by norm_num))

theorem depBound_21 {m : ℕ} (hQ : K.Q = 100 * m ^ 3) {x x' : submoduleInProof_6 (AtomRulesTheory.RelativeInequalityAt T)}
    (hw : subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 x' ≤ 35 * m ^ 3) : subalgebraMvPolynomial_2 (x.map (depInProof_103 T a y e)) + subalgebraMvPolynomial_2 (x'.map (depInProof_103 T a y e)) ≤ K.Q := by
  rw [PrimePowerModules.WittCellGeometry.atomSupEq, PrimePowerModules.WittCellGeometry.atomSupEq, hQ]
  exact hw.trans (Nat.mul_le_mul_right _ (by norm_num))

theorem valuePos_182 {v : T.V} {l : T.ι} (h : 0 < y v l) : 0 < polynomialMvPolynomial_4 a.q a.PrimrecConstCondition y e v l :=
  mul_pos h (pow_pos (by exact_mod_cast a.q.2.pos) _)

theorem natAbsDivisibility_2 (v : T.V) (l : T.ι) : ((y v l).natAbs : ℤ) ∣ polynomialMvPolynomial_4 a.q a.PrimrecConstCondition y e v l :=
  dvd_mul_of_dvd_left (Int.natAbs_dvd.2 dvd_rfl) _

end FinDecDepRulesData

section primeAlgebraicNumbers
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {T : FinDecDepRulesData} {K : RealDepData d T.n} {a : DepPrimesMatrixDepData K T.dep T.τ}
  {y : T.V → T.ι → ℤ} {e : T.V → T.ι → ℕ} {Q' : ℕ}

theorem sigNonneg {s : PrimePowerModules.UltrafilterTendstoAtTopRepData} {m : ℕ} (hT : AtomRulesTheory.OrderReductionHypotheses T s m) (hK : K.LamLowDepData)
    {r : Arithmetic.SubmoduleAtomRulesData T.ι T.V} (hr : r ∈ T.rules) {f : Arithmetic.MatrixSubmoduleArithmeticAction T.ι T.V} (hf : f ∈ r.pl) : 0 ≤ f.g * s.N * K.sig :=
  mul_nonneg (mul_nonneg ((hT.wf.rule r hr).2.2 f hf).2 s.valuePos_7.le) hK.sigPosInProof.le

theorem natAbsDivisibility_3 (hvImpl : AdmLogSmallRulesData T Q' K.J a.q y e) {r : Arithmetic.SubmoduleAtomRulesData T.ι T.V} (hr : r ∈ T.rules)
    {f : Arithmetic.MatrixSubmoduleArithmeticAction T.ι T.V} (hf : f ∈ r.pl) : ¬ (a.q : ℕ) ∣ (y r.z f.ϖ).natAbs :=
  fun h => ((hvImpl.mvPolynomialIffValuation r hr).1 f hf).2.1 (Int.natCast_dvd.2 h)

theorem pairwiseGtCoprime_2 (hvImpl : AdmLogSmallRulesData T Q' K.J a.q y e) {r : Arithmetic.SubmoduleAtomRulesData T.ι T.V} (hr : r ∈ T.rules) :
    Pairwise fun i j : Fin r.pl.length => Nat.Coprime (y r.z r.pl[i].ϖ).natAbs (y r.z r.pl[j].ϖ).natAbs := by
  intro i j hij
  have hAevalEqPow := (hvImpl.mvPolynomialIffValuation r hr).2
  rcases lt_or_gt_of_ne hij with h | h
  · exact Int.isCoprime_iff_gcd_eq_one.1 (List.pairwise_iff_getElem.1 hAevalEqPow i j i.2 j.2 h)
  · exact Nat.Coprime.symm (Int.isCoprime_iff_gcd_eq_one.1 (List.pairwise_iff_getElem.1 hAevalEqPow j i j.2 i.2 h))

theorem valueEqZero_661 (hvImpl : AdmLogSmallRulesData T Q' K.J a.q y e) {r : Arithmetic.SubmoduleAtomRulesData T.ι T.V} (hr : r ∈ T.rules) :
    ∀ l, r.ω l ≠ T.τ l → polynomialMvPolynomial_4 a.q a.PrimrecConstCondition y e r.z l = 0 := by
  intro l hl
  rcases hvImpl.wt r hr l with h | ⟨-, h0⟩
  · exact absurd h hl
  · simp only [polynomialMvPolynomial_4, h0, zero_mul]

end primeAlgebraicNumbers

section Laws
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {T : FinDecDepRulesData} {K : RealDepData d T.n} {a : DepPrimesMatrixDepData K T.dep T.τ}
  {y : T.V → T.ι → ℤ} {e : T.V → T.ι → ℕ} {Q' : ℕ}

theorem evalLeSig (V : a.DepSubMembershipFinDepData) (s : PrimePowerModules.UltrafilterTendstoAtTopRepData) (m : ℕ) (hQ : K.Q = 100 * m ^ 3) (hvImpl : AdmLogSmallRulesData T Q' K.J a.q y e)
    (hS : ∀ r ∈ T.rules, a.IntegralIdentityLogCondition_2 r.ω) (sigInProof_8 : DepForAllDataCondition_3 V) (hadm : ∀ v, a.IntegralIdentityLogCondition (polynomialMvPolynomial_4 a.q a.PrimrecConstCondition y e v))
    (hz : polynomialMvPolynomial_4 a.q a.PrimrecConstCondition y e T.o = 0) {r : Arithmetic.SubmoduleAtomRulesData T.ι T.V} (hr : r ∈ T.rules) (hω : ∀ l, r.ω l ≤ 1)
    (x x' : submoduleInProof_6 (AtomRulesTheory.RelativeInequalityAt T)) (hx : x.ForAllDataInProof (AtomRulesTheory.RelativeInequalityAt.SubringLamCondition T m)) (hx' : x'.ForAllDataInProof (AtomRulesTheory.RelativeInequalityAt.SubringLamCondition T m))
    (hw : subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 x' ≤ 35 * m ^ 3)
    (hβ : ∀ β, (x.eval fun b => V.val (depInProof_103 T a y e b)) ≤
      V.val (depInProof_103 T a y e ⟨0, 0, Pi.single β 1, 0⟩))
    (hCutEqMin : ((x.eval fun b => V.val (depInProof_103 T a y e b)) ⊔ (x'.eval fun b => V.val (depInProof_103 T a y e b))) ⊓
      V.val (depInProof_103 T a y e (G.UltrafilterTendstoAtTopRepData.aevalEqRange T.dep s r.ω r.γ)) ≤ (x'.eval fun b => V.val (depInProof_103 T a y e b))) :
    boundConditionPrimesLog A a.q (x.eval fun b => V.val (depInProof_103 T a y e b)) (x'.eval fun b => V.val (depInProof_103 T a y e b)) ≤
      r.γ * s.N * K.sig * K.J * RealValuedLattice.rel (x.eval fun b => V.val (depInProof_103 T a y e b)) (x'.eval fun b => V.val (depInProof_103 T a y e b)) -
        a.matrixDep_2 (polynomialMvPolynomial_4 a.q a.PrimrecConstCondition y e r.z) (x.eval fun b => V.val (depInProof_103 T a y e b)) - a.matrixDep_2 0 (x'.eval fun b => V.val (depInProof_103 T a y e b)) + K.erImpl 2 * K.J := by
  have hβ' : ∀ β, (x.map (depInProof_103 T a y e)).eval V.val ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩ := by
    intro β
    rw [submoduleInProof_6.evalIdentity_17, ← depIdentity_88 hz]
    exact hβ β
  have hEval_5 : ((x.map (depInProof_103 T a y e)).eval V.val ⊔ (x'.map (depInProof_103 T a y e)).eval V.val) ⊓
      V.val ⟨0, 0, fun β => r.ω (G.FamElimInrDepNilData.submatrixIdentity β), r.γ * s.N⟩ ≤ (x'.map (depInProof_103 T a y e)).eval V.val := by
    rw [submoduleInProof_6.evalIdentity_17, submoduleInProof_6.evalIdentity_17, ← depIdentity_88 hz]
    exact hCutEqMin
  have hL := sigInProof_8 (polynomialMvPolynomial_4 a.q a.PrimrecConstCondition y e r.z) r.ω (r.γ * s.N) (x.map (depInProof_103 T a y e))
    (x'.map (depInProof_103 T a y e)) (hadm r.z) (hS r hr) hω (valueEqZero_661 hvImpl hr) (depForAllData hadm hx)
    (depForAllData hadm hx') (depBound_21 hQ hw) hβ' hEval_5
  rw [submoduleInProof_6.evalIdentity_17, submoduleInProof_6.evalIdentity_17] at hL
  exact hL

theorem arithmeticLeEval (V : a.DepSubMembershipFinDepData) (s : PrimePowerModules.UltrafilterTendstoAtTopRepData) (m : ℕ) (varArithmetic : VarRepInlConditionLiouvilleData) (hK : K.LamLowDepData) (hT : AtomRulesTheory.OrderReductionHypotheses T s m)
    (hvImpl : AdmLogSmallRulesData T Q' K.J a.q y e) {r : Arithmetic.SubmoduleAtomRulesData T.ι T.V} (hr : r ∈ T.rules) (x x' : submoduleInProof_6 (AtomRulesTheory.RelativeInequalityAt T)) :
    ∑ i : Fin r.pl.length, (Arithmetic.intLogHeight (y r.z r.pl[i].ϖ) * (r.pl[i].g * s.N * K.sig) *
        RealValuedLattice.rel (x.eval fun b => V.val (depInProof_103 T a y e b)) (x'.eval fun b => V.val (depInProof_103 T a y e b)) -
      BoundCondition.logRel A (y r.z r.pl[i].ϖ).natAbs (r.pl[i].g * s.N * K.sig) (x.eval fun b => V.val (depInProof_103 T a y e b))
        (x'.eval fun b => V.val (depInProof_103 T a y e b))) ≤
      boundConditionPrimesLog A a.q (x.eval fun b => V.val (depInProof_103 T a y e b)) (x'.eval fun b => V.val (depInProof_103 T a y e b)) := by
  have h := (varArithmetic.exact.powBoundInProof_10 A d a.q _ _ (evalGtDep_2 (y := y) (e := e) V x)
    (evalGtDep_2 (y := y) (e := e) V x')).2.2 (Fin r.pl.length)
    (fun i => (y r.z r.pl[i].ϖ).natAbs) (fun i => r.pl[i].g * s.N * K.sig)
    (fun i => sigNonneg hT hK hr (List.getElem_mem i.2)) (fun i => natAbsDivisibility_3 hvImpl hr (List.getElem_mem i.2))
    (pairwiseGtCoprime_2 hvImpl hr)
  simp only [← logIdentity_17] at h
  exact h

theorem sumLeSig (V : a.DepSubMembershipFinDepData) (s : PrimePowerModules.UltrafilterTendstoAtTopRepData) (m : ℕ) (varArithmetic : VarRepInlConditionLiouvilleData) (hK : K.LamLowDepData) (hT : AtomRulesTheory.OrderReductionHypotheses T s m)
    (hQ : K.Q = 100 * m ^ 3) (hvImpl : AdmLogSmallRulesData T Q' K.J a.q y e) (hS : ∀ r ∈ T.rules, a.IntegralIdentityLogCondition_2 r.ω) (sigInProof_8 : DepForAllDataCondition_3 V)
    (hadm : ∀ v, a.IntegralIdentityLogCondition (polynomialMvPolynomial_4 a.q a.PrimrecConstCondition y e v)) (hz : polynomialMvPolynomial_4 a.q a.PrimrecConstCondition y e T.o = 0)
    {r : Arithmetic.SubmoduleAtomRulesData T.ι T.V} (hr : r ∈ T.rules) (hω : ∀ l, r.ω l ≤ 1) (x x' : submoduleInProof_6 (AtomRulesTheory.RelativeInequalityAt T))
    (hx : x.ForAllDataInProof (AtomRulesTheory.RelativeInequalityAt.SubringLamCondition T m)) (hx' : x'.ForAllDataInProof (AtomRulesTheory.RelativeInequalityAt.SubringLamCondition T m)) (hw : subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 x' ≤ 35 * m ^ 3)
    (hβ : ∀ β, (x.eval fun b => V.val (depInProof_103 T a y e b)) ≤
      V.val (depInProof_103 T a y e ⟨0, 0, Pi.single β 1, 0⟩))
    (hCutEqMin : ((x.eval fun b => V.val (depInProof_103 T a y e b)) ⊔ (x'.eval fun b => V.val (depInProof_103 T a y e b))) ⊓
      V.val (depInProof_103 T a y e (G.UltrafilterTendstoAtTopRepData.aevalEqRange T.dep s r.ω r.γ)) ≤ (x'.eval fun b => V.val (depInProof_103 T a y e b))) :
    ((r.pl.map fun f => Arithmetic.intLogHeight (y r.z f.ϖ) / K.J * (f.g * s.N)).sum - r.γ * s.N) *
        RealValuedLattice.rel (x.eval fun b => V.val (depInProof_103 T a y e b)) (x'.eval fun b => V.val (depInProof_103 T a y e b)) ≤
      (r.pl.map fun f => BoundCondition.logRel A (y r.z f.ϖ).natAbs (f.g * s.N * K.sig) (x.eval fun b => V.val (depInProof_103 T a y e b))
        (x'.eval fun b => V.val (depInProof_103 T a y e b)) / (K.sig * K.J)).sum -
        a.matrixDep_2 (polynomialMvPolynomial_4 a.q a.PrimrecConstCondition y e r.z) (x.eval fun b => V.val (depInProof_103 T a y e b)) / (K.sig * K.J) -
        a.matrixDep_2 0 (x'.eval fun b => V.val (depInProof_103 T a y e b)) / (K.sig * K.J) + 1 / (1200 * (m : ℝ) ^ 6) := by
  have hL := evalLeSig V s m hQ hvImpl hS sigInProof_8 hadm hz hr hω x x' hx hx' hw hβ hCutEqMin
  have h6Impl := arithmeticLeEval V s m varArithmetic hK hT hvImpl hr x x'
  have hErrBound : K.erImpl 2 * K.J ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) := by
    have h3 := (mulLeSig hK hQ).1
    have h0 : 0 ≤ K.erImpl 2 * K.J := mul_nonneg (hK.valuePos_4 2).le hK.valuePos_3.le
    linarith
  exact sumBound_187 r.pl (fun f => Arithmetic.intLogHeight (y r.z f.ϖ))
    (fun f => BoundCondition.logRel A (y r.z f.ϖ).natAbs (f.g * s.N * K.sig) (x.eval fun b => V.val (depInProof_103 T a y e b))
      (x'.eval fun b => V.val (depInProof_103 T a y e b)))
    (fun f => f.g * s.N) hK.sigPosInProof hK.valuePos_3 h6Impl hL hErrBound

def subDep_5 (V : a.DepSubMembershipFinDepData) (s : PrimePowerModules.UltrafilterTendstoAtTopRepData) (m : ℕ) (varArithmetic : VarRepInlConditionLiouvilleData) (hK : K.LamLowDepData) (hT : AtomRulesTheory.OrderReductionHypotheses T s m)
    (hQ : K.Q = 100 * m ^ 3) (hvImpl : AdmLogSmallRulesData T Q' K.J a.q y e) (hS : ∀ r ∈ T.rules, a.IntegralIdentityLogCondition_2 r.ω) (htop : DepForAllDataCondition_4 V)
    (depCondition_7 : DepCondition_12 V) (hcon : DepSigCondition V) (sigInProof_8 : DepForAllDataCondition_3 V) (hadm : ∀ v, a.IntegralIdentityLogCondition (polynomialMvPolynomial_4 a.q a.PrimrecConstCondition y e v))
    (hz : polynomialMvPolynomial_4 a.q a.PrimrecConstCondition y e T.o = 0) (finsuppSingle_53 : ∀ v ∈ T.small, ExpLogCondition_2 K a.q a.PrimrecConstCondition (polynomialMvPolynomial_4 a.q a.PrimrecConstCondition y e v))
    (hshapeImpl : ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧
      ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q) :
    AtomRulesTheory.RelativeInequalityAtArithmeticData T s m (fun v l => Arithmetic.intLogHeight (y v l) / K.J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)) where
  𝔏 := A.M.Sub Unit
  val b := V.val (depInProof_103 T a y e b)
  Ψ o S := a.matrixDep_2 (elimInProof_102 T a y e o) S / (K.sig * K.J)
  io S S' := boundConditionPrimesLog A a.q S S' / (K.sig * K.J)
  ixImpl r f S S' := BoundCondition.logRel A (y r.z f.ϖ).natAbs (f.g * s.N * K.sig) S S' / (K.sig * K.J)
  hEvalNonneg x x' := div_nonneg (varArithmetic.exact.univPiFinset A d a.q a.Λ _ _ (evalGtDep_2 (y := y) (e := e) V x)
      (evalGtDep_2 (y := y) (e := e) V x')).1 (mul_pos hK.sigPosInProof hK.valuePos_3).le
  finBound_2 r hr f hf S S' := mulBoundInProof_454 hK.sigPosInProof hK.valuePos_3
      (varArithmetic.steps.1 A (y r.z f.ϖ).natAbs _ S S' (sigNonneg hT hK hr hf)).2 (logIdentity_17 _)
  addBound_25 r hr f hf S S' S'' := addBound_441 (mul_pos hK.sigPosInProof hK.valuePos_3)
      (varArithmetic.steps.2.1 A (y r.z f.ϖ).natAbs _ S S' S'' (sigNonneg hT hK hr hf))
  valuationPrimesLeAdd_2 r hr f hf x x' S := addBound_320 (mul_pos hK.sigPosInProof hK.valuePos_3)
      ((varArithmetic.exact.powBoundInProof_10 A d a.q _ _ (evalGtDep_2 (y := y) (e := e) V x) (evalGtDep_2 (y := y) (e := e) V x')).2.1
        _ _ S (sigNonneg hT hK hr hf) (natAbsDivisibility_3 hvImpl hr hf)).1
  valuationPrimesLeAdd r hr f hf x x' S := addBound_320 (mul_pos hK.sigPosInProof hK.valuePos_3)
      ((varArithmetic.exact.powBoundInProof_10 A d a.q _ _ (evalGtDep_2 (y := y) (e := e) V x) (evalGtDep_2 (y := y) (e := e) V x')).2.1
        _ _ S (sigNonneg hT hK hr hf) (natAbsDivisibility_3 hvImpl hr hf)).2
  top o x hx hw := by
    have h := htop (elimInProof_102 T a y e o) (x.map (depInProof_103 T a y e)) (elimInProof_101 hadm o) (depForAllData hadm hx)
      (depBound_20 hQ hw)
    rw [submoduleInProof_6.evalIdentity_17] at h
    exact divLeIffLe_2 (mul_pos hK.sigPosInProof hK.valuePos_3) (mul_nonneg (hK.valuePos_4 2).le hK.valuePos_3.le) h
      (mulLeSig hK hQ).1
  fromColsBound o x x' := addBound_421 (mul_pos hK.sigPosInProof hK.valuePos_3)
      (varArithmetic.exact.univPiFinset A d a.q (a.mv (elimInProof_102 T a y e o) • a.Λ) _ _ (evalGtDep_2 (y := y) (e := e) V x)
        (evalGtDep_2 (y := y) (e := e) V x')).2 (mulLeSig hK hQ).2
  valuationPrimesMulVecLin o b hb hf := leDivIffLe (mul_pos hK.sigPosInProof hK.valuePos_3)
      (mul_nonneg (hK.valuePos_4 2).le hK.valuePos_3.le)
      (depCondition_7 (elimInProof_102 T a y e o) (depInProof_103 T a y e b) (elimInProof_101 hadm o) (depInProof_124 hadm hb)
        (relativeInequalityAtEqElim hz finsuppSingle_53 o b hb hf)) (mulLeSig hK hQ).1
  con r hr f hf := by
    obtain ⟨-, hplImpl⟩ := hshapeImpl r hr
    obtain ⟨hDepPos_3, hg0, hgQImpl⟩ := hplImpl f hf
    have h := hcon (polynomialMvPolynomial_4 a.q a.PrimrecConstCondition y e r.z) f.ϖ (y r.z f.ϖ).natAbs (f.g * s.N)
      (G.eighthPowerGapRatio T.dep {f.ϖ} * s.A - r.θ * s.N) (fun β => if G.FamElimInrDepNilData.submatrixIdentity β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0)
      (hadm r.z) hDepPos_3 (valuePos_182 ((hvImpl.mvPolynomialIffValuation r hr).1 f hf).1) (natAbsDivisibility_2 r.z f.ϖ) hg0 hgQImpl
      (fun β => by simp only [Finset.mem_singleton])
    rw [← depEqSubmatrixIdentity hz s f.ϖ f.g r.θ] at h
    exact divLeIffLe (mul_pos hK.sigPosInProof hK.valuePos_3) h (mulLeSig hK hQ).1
  bLeFinrank r hr x x' hx hx' _ _ hw hβ hCutEqMin :=
    sumLeSig V s m varArithmetic hK hT hQ hvImpl hS sigInProof_8 hadm hz hr (hshapeImpl r hr).1 x x' hx hx' hw hβ hCutEqMin

end Laws

theorem hshapeEquivFin : DepConditionLiouvilleCondition_8 := by
  intro varArithmetic hshapeImpl hnum A d T K a V s m Q' y e hK hT hQ hQ' hvImpl hS htop depCondition_7 hcon sigInProof_8
  obtain ⟨-, hadm, hz, finsuppSingle_53⟩ := hnum T a Q' y e hK hQ' hvImpl
  obtain ⟨-, -, hOneBound_44⟩ := hshapeImpl T K s m hT hQ
  exact ⟨subDep_5 V s m varArithmetic hK hT hQ hvImpl hS htop depCondition_7 hcon sigInProof_8 hadm hz finsuppSingle_53 hOneBound_44,
    fun x => congrArg RealValuedLattice.val (submoduleInProof_6.evalIdentity_17 V.val (depInProof_103 T a y e) x).symm⟩

end Arithmetic.E.RuleSystemTransfer

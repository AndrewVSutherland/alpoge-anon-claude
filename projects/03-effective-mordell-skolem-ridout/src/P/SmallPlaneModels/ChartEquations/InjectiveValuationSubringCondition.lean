module
public import P.SmallPlaneModels.ChartEquations.CoeffConditionSubmoduleCondition
public import P.SmallPlaneModels.ChartEquations.LogDistinct

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

universe u

variable {Ω : Type u} {B : Type} [CommRing B] {k K : Ω → Type} [∀ o, Field (k o)] [∀ o, IsAlgClosed (k o)]
  [∀ o, Field (K o)] [∀ o, Algebra (k o) (K o)] [∀ o, submoduleInProof_4 (k o) (K o)] {σ : DepTauCardDepData}
  [∀ o, CharZero (k o)] {ev : ∀ o, B →+* k o} {ξ υ : ∀ o, K o} {G : σ.Γ → B[X][Y]} {N : σ.mvPowerSeries_2 → B[X][Y]}

namespace DPosEtaTopIrredData

structure toAffinePoint_2 (β : DPosEtaTopIrredData σ) : Prop where
  powBoundInProof_64 : β.r * β.d ≤ β.m
  le_top : ∀ i e, 4 * β.d + 2 ≤ σ.wt (β.top i e)
  hAddBound_14 : ∀ i e, 4 * β.d + 4 ≤ σ.wt (β.irredInProof_4 i e)

def InjectiveValuationSubringCondition {r : ℕ} (ev : ∀ o, B →+* k o) (ξ : ∀ o, K o) (π : B[X]) (a : Fin r → B) : Prop :=
  ∀ o, (Function.Injective fun i => ev o (a i)) ∧ ∀ P : valuationSubringInProof (k o) (K o), P.1 (ξ o) ≤ 1 →
    (∀ i, P.ev (aeval (ξ o) (π.map (ev o))) ≠ ev o (a i)) →
      P.valuationIdentity (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (P.ev (aeval (ξ o) (π.map (ev o))))) = 1

section Helpers

omit [∀ o, CharZero (k o)]

variable (h : σ.MapRingHomCondition ev ξ υ G N) (o : Ω)
include h

omit [∀ o, IsAlgClosed (k o)] [∀ o, submoduleInProof_4 (k o) (K o)] in
private theorem aevalAevalNeZero_7 :
    aevalAeval (ξ o) (υ o) (derivative ((G σ.chartSize).map (mapRingHom (ev o)))) ≠ 0 :=
  (h o).chartMonic.aevalAevalNeZero.2.2

omit [∀ o, IsAlgClosed (k o)] [∀ o, submoduleInProof_4 (k o) (K o)] in
private theorem aevalAevalEqZero_9 {p : B[X][Y]} (hp : G σ.chartSize ∣ p) :
    aevalAeval (ξ o) (υ o) (p.map (mapRingHom (ev o))) = 0 := by
  obtain ⟨q, rfl⟩ := hp
  rw [Polynomial.map_mul, map_mul, (h o).chartMonic.aevalAevalNeZero.1.aeval_eq_zero, zero_mul]

omit [∀ o, IsAlgClosed (k o)] [∀ o, submoduleInProof_4 (k o) (K o)] in
private theorem aevalAevalIdentity_46 (w : ℕ) (u : B[X][Y]) :
    aevalAeval (ξ o) (υ o) (u.map (mapRingHom (ev o))) = σ.chartSizeMapRingHom ev ξ υ G o w u *
      (aevalAeval (ξ o) (υ o) (derivative ((G σ.chartSize).map (mapRingHom (ev o)))) ^ σ.irredInProof) ^ w := by
  rw [DepTauCardDepData.chartSizeMapRingHom, DepTauCardDepData.chartSize_4, aevalAevalDerivative, ← pow_mul',
    div_mul_cancel₀ _ (pow_ne_zero _ (aevalAevalNeZero_7 h o))]

private theorem chartSizeGt {β : DPosEtaTopIrredData σ} {π : B[X]} (hπ : π.coeff β.d = 1) (hd : π.natDegree ≤ β.d)
    {a : Fin β.r → B} (ha : InjectiveValuationSubringCondition ev ξ π a) :
    GenusMvPolynomialNeZeroNatDegreeEq (ξ o) (σ.chartSizeMapRingHom ev ξ υ G o 4 (N (σ.s σ.chartSize 0))) (π.map (ev o)) β.d
      (fun i => ev o (a i)) := by
  have hA := h o
  have hc : (π.map (ev o)).coeff β.d = 1 := by rw [coeff_map, hπ, map_one]
  have heq : (π.map (ev o)).natDegree = β.d :=
    le_antisymm (natDegree_map_le.trans hd) (le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero))
  have fMembership := (hA.chartImpl σ.chartSize).zeroAddEq
  have hx : arithmeticInProof_6 (σ.chartSize_3 (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o)))
      (fun s => (N s).map (mapRingHom (ev o))) σ.chartSize) = ξ o := hA.hChartSizeIdentity
  rw [hx] at fMembership
  exact { genusBound := hA.genusIdentity ▸ σ.two_le
          mvPolynomialInProof_17 := hA.chartMonic.aevalAevalNeZero.2.1
          ne_zero := (hA.chartImpl σ.chartSize).lamNeZero.1
          zeroAddEq := fMembership
          formallyUnramifiedLocalization := hA.formallyUnramifiedLocalization
          monic := by rw [Monic, leadingCoeff, heq, hc]
          natDegree_eq := heq
          pos := β.d_pos
          injective := (ha o).1
          branch := (ha o).2 }

end Helpers

theorem adjoinRootIdentity (β : DPosEtaTopIrredData σ) (hβ : β.toAffinePoint_2) (h : σ.MapRingHomCondition ev ξ υ G N) (hB : EqZeroSolveMatrixMapRingHomData ev)
    {π : B[X]} (hπ : π.coeff β.d = 1) (hd : π.natDegree ≤ β.d) {a : Fin β.r → B} (ha : InjectiveValuationSubringCondition ev ξ π a) :
    ∃ (η : B[X][Y]) (T D E : Fin β.r → Fin (σ.irredInProof * β.d) → B[X][Y]) (A : Fin β.r → B[X][Y]),
      σ.CoeffConditionSubmoduleCondition ev ξ υ G (σ.wt β.eta) η ∧
      (∀ i e, σ.CoeffConditionSubmoduleCondition ev ξ υ G (σ.wt (β.top i e)) (T i e)) ∧
      (∀ i e, σ.CoeffConditionSubmoduleCondition ev ξ υ G (σ.wt (β.bot i e)) (D i e)) ∧
      (∀ i e, σ.CoeffConditionSubmoduleCondition ev ξ υ G (σ.wt (β.irredInProof_4 i e)) (E i e)) ∧
      (∀ i, σ.CoeffConditionSubmoduleCondition ev ξ υ G (σ.wt (β.finiteIndexInProof_3 i)) (A i)) ∧
      G σ.chartSize ∣ (∏ i, C (π - C (a i))) * N (σ.s σ.chartSize 0) ^ β.m -
        η * (C (derivative π) * derivative (G σ.chartSize) ^ σ.irredInProof) ∧
      (∀ i e, G σ.chartSize ∣ C (π - C (a i)) * D i e - T i e * η ^ (e.val + 1)) ∧
      ∀ i, G σ.chartSize ∣ N (σ.s σ.chartSize 0) ^ β.M -
        (C (π - C (a i)) * A i + ∑ e, E i e * (T i e * D i e)) := by
  classical
  have hy := fun o => aevalAevalNeZero_7 h o
  have hz : ∀ o, aevalAeval (ξ o) (υ o) (derivative ((G σ.chartSize).map (mapRingHom (ev o)))) ^ σ.irredInProof ≠ 0 :=
    fun o => pow_ne_zero _ (hy o)
  have hS := fun o => chartSizeGt h o (β := β) hπ hd ha
  have hsecImpl := fun o w u => aevalAevalIdentity_46 h o w u
  have hpowImpl : ∀ o (w : ℕ), aevalAeval (ξ o) (υ o) (derivative ((G σ.chartSize).map (mapRingHom (ev o)))) ^
      (w * σ.irredInProof) = (aevalAeval (ξ o) (υ o) (derivative ((G σ.chartSize).map (mapRingHom (ev o)))) ^
        σ.irredInProof) ^ w := fun o w => pow_mul' _ _ _
  have arithmeticSubmoduleMatrix_87 : ∀ o i, aevalAeval (ξ o) (υ o) ((C (π - C (a i))).map (mapRingHom (ev o))) =
      aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i)) := by
    intro o i
    simp [Polynomial.map_C]
  have carrierInProof_16 : ∀ o, aevalAeval (ξ o) (υ o) ((C (derivative π)).map (mapRingHom (ev o))) =
      aeval (ξ o) (derivative (π.map (ev o))) := by
    intro o
    simp [Polynomial.map_C, Polynomial.derivative_map]
  have differentiableAtInProof_33 : ∀ o, aevalAeval (ξ o) (υ o) ((derivative (G σ.chartSize) ^ σ.irredInProof).map (mapRingHom (ev o))) =
      aevalAeval (ξ o) (υ o) (derivative ((G σ.chartSize).map (mapRingHom (ev o)))) ^ σ.irredInProof := by
    intro o
    rw [Polynomial.map_pow, map_pow, Polynomial.derivative_map]
  have hP : ∀ o, aevalAeval (ξ o) (υ o) ((∏ i, C (π - C (a i))).map (mapRingHom (ev o))) =
      ∏ i, (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) := by
    intro o
    rw [Polynomial.map_prod, map_prod]
    exact Finset.prod_congr rfl fun i _ => arithmeticSubmoduleMatrix_87 o i
  obtain ⟨hEtaValuePos, hMulEqFieldSimp_10, hNormLeMul_2⟩ := h.fNeSubalgebra hB (J := Unit) (w := fun _ => σ.wt β.eta) (fun _ => σ.valuePos_27 _)
    ((∏ i, C (π - C (a i))) * N (σ.s σ.chartSize 0) ^ β.m)
    (fun _ => C (derivative π) * derivative (G σ.chartSize) ^ σ.irredInProof) (fun o => by
      have hd0Impl := (hS o).derivativeNeZero
      have he := div_mul_cancel₀ ((∏ i, (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i)))) *
        σ.chartSizeMapRingHom ev ξ υ G o 4 (N (σ.s σ.chartSize 0)) ^ β.m) hd0Impl
      refine ⟨fun _ => (∏ i, (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i)))) *
        σ.chartSizeMapRingHom ev ξ υ G o 4 (N (σ.s σ.chartSize 0)) ^ β.m / aeval (ξ o) (derivative (π.map (ev o))),
        fun _ => ((hS o).valuationSubringDistinct hβ.powBoundInProof_64 β.hEtaEqMul he).2.1, ?_⟩
      have e1 := β.hEtaEqMul
      have hz4Impl : (aevalAeval (ξ o) (υ o) (derivative ((G σ.chartSize).map (mapRingHom (ev o)))) ^ σ.irredInProof) ^
          (4 * β.m) = (aevalAeval (ξ o) (υ o) (derivative ((G σ.chartSize).map (mapRingHom (ev o)))) ^
            σ.irredInProof) ^ σ.wt β.eta * aevalAeval (ξ o) (υ o) (derivative ((G σ.chartSize).map (mapRingHom (ev o)))) ^
            σ.irredInProof := by rw [← e1, pow_succ]
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
      rw [Polynomial.map_mul, map_mul, hP, Polynomial.map_pow, map_pow, hsecImpl o 4, Polynomial.map_mul, map_mul, carrierInProof_16,
        differentiableAtInProof_33, hpowImpl, mul_pow, ← pow_mul, hz4Impl]
      linear_combination (-((aevalAeval (ξ o) (υ o) (derivative ((G σ.chartSize).map (mapRingHom (ev o)))) ^ σ.irredInProof) ^ σ.wt β.eta * (aevalAeval (ξ o) (υ o) (derivative ((G σ.chartSize).map (mapRingHom (ev o)))) ^ σ.irredInProof))) * he)
  have hEtaEqAeval : ∀ o, σ.chartSizeMapRingHom ev ξ υ G o (σ.wt β.eta) (hEtaValuePos ()) * aeval (ξ o) (derivative (π.map (ev o))) = (∏ i, (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i)))) * σ.chartSizeMapRingHom ev ξ υ G o 4 (N (σ.s σ.chartSize 0)) ^ β.m := by
    intro o
    have h0 := aevalAevalEqZero_9 h o hNormLeMul_2
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at h0
    rw [Polynomial.map_sub, map_sub, Polynomial.map_mul, map_mul, hP, Polynomial.map_pow, map_pow, hsecImpl o 4,
      Polynomial.map_mul, map_mul, Polynomial.map_mul, map_mul, carrierInProof_16, differentiableAtInProof_33, hsecImpl o (σ.wt β.eta), mul_pow, ← pow_mul,
      ← β.hEtaEqMul, pow_succ] at h0
    have hNeInProof : (aevalAeval (ξ o) (υ o) (derivative ((G σ.chartSize).map (mapRingHom (ev o)))) ^ σ.irredInProof) ^ σ.wt β.eta * (aevalAeval (ξ o) (υ o) (derivative ((G σ.chartSize).map (mapRingHom (ev o)))) ^ σ.irredInProof) ≠ 0 := mul_ne_zero (pow_ne_zero _ (hz o)) (hz o)
    refine mul_right_cancel₀ hNeInProof ?_
    linear_combination -h0
  have hE := fun o => (hS o).valuationSubringDistinct hβ.powBoundInProof_64 β.hEtaEqMul (hEtaEqAeval o)
  have hfac : ∀ i (e : Fin (σ.irredInProof * β.d)), ∃ u : Bool → B[X][Y],
      (∀ j, σ.CoeffConditionSubmoduleCondition ev ξ υ G (bif j then σ.wt (β.top i e) else σ.wt (β.bot i e)) (u j)) ∧
      G σ.chartSize ∣ ∑ j, (bif j then -hEtaValuePos () ^ (e.val + 1) else C (π - C (a i))) * u j ∧
      ∀ o, ∀ Q ∈ {Q : valuationSubringInProof (k o) (K o) | Q.valuationIdentity (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) = e.val + 1},
        WithZeroExpCondition ((σ.wt (β.top i e) : ℤ) • supportValuationSubring (k o) (ξ o)) (σ.chartSizeMapRingHom ev ξ υ G o (σ.wt (β.top i e)) (u true))
          Q := by
    intro i e
    refine h.chartSizeDvdSum hB (J := Bool)
      (w := fun j => bif j then σ.wt (β.top i e) else σ.wt (β.bot i e)) (fun j => by cases j <;> exact σ.valuePos_27 _)
      (fun j => bif j then -hEtaValuePos () ^ (e.val + 1) else C (π - C (a i))) true (σ.irredInProof * β.d)
      (fun o => {Q : valuationSubringInProof (k o) (K o) | Q.valuationIdentity (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) = e.val + 1}) (fun o => ?_) (fun o Q hQ => ?_)
    · obtain ⟨hNeInProof, -, -, hfin, hcard⟩ := (hS o).detLogIff (ev o (a i))
      rw [(h o).genusIdentity] at hcard
      let f : {Q : valuationSubringInProof (k o) (K o) | Q.valuationIdentity (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) = e.val + 1} →
          {P : valuationSubringInProof (k o) (K o) // P.1 (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) < 1} :=
        fun Q => ⟨Q.1, (valuationSubringInProof.valuationIdentityPos _ hNeInProof).1 (by rw [Q.2]; positivity)⟩
      have hf : Function.Injective f := fun Q Q' hAddBound_19 => Subtype.ext (by have := congrArg Subtype.val hAddBound_19; exact this)
      exact ⟨Finite.of_injective f hf, (Nat.card_le_card_of_injective f hf).trans hcard⟩
    · have hQ' : Q.valuationIdentity (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) = ((e.val + 1 : ℕ) : ℤ) := by push_cast; exact hQ
      obtain ⟨T, hT, D, hD, conjInProof_3, hExceptionalInl⟩ := (hS o).aevalAevalEqEvalEval (hE o).1 (hE o).2.1 i
        (fun P hP => (hE o).2.2 P i hP) (hβ.le_top i e) hQ' (Nat.succ_pos _)
      refine ⟨fun j => bif j then T else D, fun j => ?_, ?_, hExceptionalInl⟩
      · cases j
        · simp only [Bool.cond_false]
          rw [β.yEqZero_2]
          exact hD
        · exact hT
      · rw [Fintype.sum_bool]
        simp only [Bool.cond_true, Bool.cond_false]
        rw [Polynomial.map_neg, map_neg, Polynomial.map_pow, map_pow, hsecImpl o (σ.wt β.eta), arithmeticSubmoduleMatrix_87, hpowImpl, hpowImpl,
          β.yEqZero_2]
        linear_combination ((aevalAeval (ξ o) (υ o) (derivative ((G σ.chartSize).map (mapRingHom (ev o)))) ^ σ.irredInProof)        ^ σ.wt (β.top i e) * ((aevalAeval (ξ o) (υ o) (derivative ((G σ.chartSize).map (mapRingHom (ev o)))) ^ σ.irredInProof) ^ σ.wt β.eta) ^ (e.val + 1)) * conjInProof_3
  choose inlInr_6 huF hHcoordEachIdentity inlInr_150 using hfac
  have hAevalIdentity_195 : ∀ o i e, (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) * σ.chartSizeMapRingHom ev ξ υ G o (σ.wt (β.bot i e)) (inlInr_6 i e false) = σ.chartSizeMapRingHom ev ξ υ G o (σ.wt (β.top i e)) (inlInr_6 i e true) * σ.chartSizeMapRingHom ev ξ υ G o (σ.wt β.eta) (hEtaValuePos ()) ^ (e.val + 1) := by
    intro o i e
    have h0 := aevalAevalEqZero_9 h o (hHcoordEachIdentity i e)
    rw [Fintype.sum_bool] at h0
    simp only [Bool.cond_true, Bool.cond_false, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_neg,
      Polynomial.map_pow, map_add, map_mul, map_neg, map_pow] at h0
    rw [hsecImpl o (σ.wt β.eta) (hEtaValuePos ()), hsecImpl o (σ.wt (β.top i e)) (inlInr_6 i e true),
      hsecImpl o (σ.wt (β.bot i e)) (inlInr_6 i e false), arithmeticSubmoduleMatrix_87] at h0
    have hb' : (aevalAeval (ξ o) (υ o) (derivative ((G σ.chartSize).map (mapRingHom (ev o)))) ^ σ.irredInProof) ^ σ.wt (β.bot i e) = (aevalAeval (ξ o) (υ o) (derivative ((G σ.chartSize).map (mapRingHom (ev o)))) ^ σ.irredInProof) ^ σ.wt (β.top i e) * ((aevalAeval (ξ o) (υ o) (derivative ((G σ.chartSize).map (mapRingHom (ev o)))) ^ σ.irredInProof) ^ σ.wt β.eta) ^ (e.val + 1) := by
      rw [β.yEqZero_2]
      ring
    rw [hb'] at h0
    have hK : (aevalAeval (ξ o) (υ o) (derivative ((G σ.chartSize).map (mapRingHom (ev o)))) ^ σ.irredInProof) ^ σ.wt (β.top i e) * ((aevalAeval (ξ o) (υ o) (derivative ((G σ.chartSize).map (mapRingHom (ev o)))) ^ σ.irredInProof) ^ σ.wt β.eta) ^ (e.val + 1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (hz o)) (pow_ne_zero _ (pow_ne_zero _ (hz o)))
    refine mul_right_cancel₀ hK ?_
    linear_combination h0
  have hrootsInProof_8 : ∀ i, ∃ u : Option (Fin (σ.irredInProof * β.d)) → B[X][Y],
      (∀ j, σ.CoeffConditionSubmoduleCondition ev ξ υ G (Option.elim j (σ.wt (β.finiteIndexInProof_3 i)) fun e => σ.wt (β.irredInProof_4 i e)) (u j)) ∧
      G σ.chartSize ∣ N (σ.s σ.chartSize 0) ^ β.M -
        ∑ j, (Option.elim j (C (π - C (a i))) fun e => inlInr_6 i e true * inlInr_6 i e false) * u j := by
    intro i
    refine h.fNeSubalgebra hB (w := fun j => Option.elim j (σ.wt (β.finiteIndexInProof_3 i)) fun e => σ.wt (β.irredInProof_4 i e))
      (fun j => by cases j <;> exact σ.valuePos_27 _) _ _ (fun o => ?_)
    obtain ⟨α, hα, b, hb, hbz⟩ := (hS o).logDistinct (hE o).1 i (fun P hP => (hE o).2.2 P i hP)
      (c := σ.irredInProof * β.d) (M := β.M) (by rw [(h o).genusIdentity]; rfl)
      (v := fun e => σ.wt (β.top i e)) (b := fun e => σ.wt (β.irredInProof_4 i e))
      (T := fun e => σ.chartSizeMapRingHom ev ξ υ G o (σ.wt (β.top i e)) (inlInr_6 i e true)) (D := fun e => σ.chartSizeMapRingHom ev ξ υ G o (σ.wt (β.bot i e)) (inlInr_6 i e false))
      (fun e => (huF i e true).2 o) (fun e => by rw [← β.yEqZero_2]; exact (huF i e false).2 o)
      (fun e => hAevalIdentity_195 o i e) (fun e Q hQ => inlInr_150 i e o Q hQ) (fun e => hβ.hAddBound_14 i e)
      (fun e => by rw [← β.yEqZero_2]; exact β.hTopEqMul i e)
    refine ⟨fun j => Option.elim j α b, fun j => ?_, ?_⟩
    · cases j
      · simp only [Option.elim]
        rw [β.hFiniteIndexEqMul]
        exact hα
      · exact hb _
    · have hsum : ∀ e : Fin (σ.irredInProof * β.d),
          aevalAeval (ξ o) (υ o) ((inlInr_6 i e true * inlInr_6 i e false).map (mapRingHom (ev o))) *
            (b e * aevalAeval (ξ o) (υ o) (derivative ((G σ.chartSize).map (mapRingHom (ev o)))) ^
              (σ.wt (β.irredInProof_4 i e) * σ.irredInProof)) = (aevalAeval (ξ o) (υ o) (derivative ((G σ.chartSize).map (mapRingHom (ev o)))) ^ σ.irredInProof) ^ (4 * β.M) * (b e * (σ.chartSizeMapRingHom ev ξ υ G o (σ.wt (β.top i e)) (inlInr_6 i e true) * σ.chartSizeMapRingHom ev ξ υ G o (σ.wt (β.bot i e)) (inlInr_6 i e false))) := by
        intro e
        rw [Polynomial.map_mul, map_mul, hsecImpl o (σ.wt (β.top i e)), hsecImpl o (σ.wt (β.bot i e)), hpowImpl,
          ← β.hTopEqMul i e]
        ring
      rw [Fintype.sum_option]
      simp only [Option.elim]
      rw [Finset.sum_congr rfl fun e _ => hsum e, ← Finset.mul_sum, Polynomial.map_pow, map_pow,
        hsecImpl o 4, arithmeticSubmoduleMatrix_87, hpowImpl, β.hFiniteIndexEqMul]
      linear_combination (aevalAeval (ξ o) (υ o) (derivative ((G σ.chartSize).map (mapRingHom (ev o)))) ^ σ.irredInProof) ^ (4 * β.M) * hbz
  choose hComapEqHB huB hdB using hrootsInProof_8
  refine ⟨hEtaValuePos (), fun i e => inlInr_6 i e true, fun i e => inlInr_6 i e false, fun i e => hComapEqHB i (some e), fun i => hComapEqHB i none,
    hMulEqFieldSimp_10 (), fun i e => huF i e true, fun i e => huF i e false, fun i e => huB i (some e), fun i => huB i none,
    ?_, fun i e => ?_, fun i => ?_⟩
  · convert hNormLeMul_2 using 2
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    ring
  · convert hHcoordEachIdentity i e using 1
    rw [Fintype.sum_bool]
    simp only [Bool.cond_true, Bool.cond_false]
    ring
  · have h1 := hdB i
    rw [Fintype.sum_option] at h1
    simp only [Option.elim] at h1
    convert h1 using 3
    exact Finset.sum_congr rfl fun e _ => mul_comm _ _

end DPosEtaTopIrredData

end Arithmetic.CurveReduction

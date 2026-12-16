import Mathlib
import P.SpecialClosureComplexity.AuxiliaryModularForms.SubgroupEvalAlgHom
import P.SpecialClosureComplexity.AuxiliaryModularForms.AddIdentityLie
import P.SpecialClosureComplexity.AuxiliaryModularForms.BijNormNorm
import P.SpecialClosureComplexity.AuxiliaryModularForms.ZeroMemClassCondition
import P.PureShimuraVarieties.HermitianSymmetricDomains.ConnectedComponentInSubsetReplace
import P.PureShimuraVarieties.HermitianSymmetricDomains.ContinuousContinuous
import P.PureShimuraVarieties.HermitianSymmetricDomains.StatementEqProofType2

set_option autoImplicit false
noncomputable section
namespace PureShimura.AuxiliaryModularForms
open Matrix MvPolynomial Filter Topology Asymptotics

section compContinuousWithinAt_3
variable {D : Dt}

theorem continuousWithinAtInProof (ch : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) (differentiableAtGtFderiv : OptimalSubvarieties.UniformizingMaps.IsOpenDifferentiableOnCondition_2) {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hf : D.OpensDifferentiableAtToMulData f) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) :
    ContinuousWithinAt f D.X y := by
  have afImpl := (MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.differentiableAtGtTop ch differentiableAtGtFderiv f).1 hf
  refine ((afImpl _ (ch.bij.2 y hy).1).continuousAt.comp_continuousWithinAt (ch.analyticAtGtPolynomial.2 y hy)).congr (fun z hz => ?_) ?_
  · simp [Function.comp, (ch.bij.2 z hz).2.1]
  · simp [Function.comp, (ch.bij.2 y hy).2.1]

theorem compContinuousWithinAt {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hf : D.OpensDifferentiableAtToMulData f) (e : ∀ y ∈ D.X, g y = f y) : D.OpensDifferentiableAtToMulData g := by
  obtain ⟨φ, a, b⟩ := hf
  exact ⟨φ, a, fun y hy => (e y hy).trans (b y hy)⟩

theorem mulGt_110 {f c : MatrixMvPolynomialCondition D.n ℝ → ℂ} {y : MatrixMvPolynomialCondition D.n ℝ} {j : ℕ} (h : SubgroupZModCondition.ValuationLamCondition D f y j) (hc : ContinuousWithinAt c D.X y) :
    SubgroupZModCondition.ValuationLamCondition D (fun z => c z * f z) y j := by
  unfold SubgroupZModCondition.ValuationLamCondition at *
  exact ((hc.tendsto.isBigO_one ℝ).mul h).congr_right fun _ => one_mul _

theorem sumGt_56 {ι : Type} [Fintype ι] {f : ι → MatrixMvPolynomialCondition D.n ℝ → ℂ} {y : MatrixMvPolynomialCondition D.n ℝ} {j : ℕ} (h : ∀ i, SubgroupZModCondition.ValuationLamCondition D (f i) y j) :
    SubgroupZModCondition.ValuationLamCondition D (fun z => ∑ i, f i z) y j := by
  unfold SubgroupZModCondition.ValuationLamCondition at *
  exact (IsBigO.sum fun i _ => h i).congr_left fun _ => Finset.sum_apply _ _ _

theorem iffUnfoldIsBigOCongr {f f' : MatrixMvPolynomialCondition D.n ℝ → ℂ} {y : MatrixMvPolynomialCondition D.n ℝ} {j : ℕ} (e : f =ᶠ[𝓝[D.X] y] f') :
    SubgroupZModCondition.ValuationLamCondition D f y j ↔ SubgroupZModCondition.ValuationLamCondition D f' y j := by
  unfold SubgroupZModCondition.ValuationLamCondition; exact isBigO_congr e EventuallyEq.rfl

theorem iffEventuallyMemNhdsWithinMono {f f' : MatrixMvPolynomialCondition D.n ℝ → ℂ} {y : MatrixMvPolynomialCondition D.n ℝ} {j : ℕ} (e : ∀ z ∈ D.X, f z = f' z) :
    SubgroupZModCondition.ValuationLamCondition D f y j ↔ SubgroupZModCondition.ValuationLamCondition D f' y j :=
  iffUnfoldIsBigOCongr (eventually_mem_nhdsWithin.mono fun z hz => e z hz)

theorem unfoldIsBigORefl {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} {y : MatrixMvPolynomialCondition D.n ℝ} {j : ℕ} (h : SubgroupZModCondition.ValuationLamCondition D f y (j + 1)) : SubgroupZModCondition.ValuationLamCondition D f y j := by
  unfold SubgroupZModCondition.ValuationLamCondition at *
  exact h.trans (((isBigO_refl (fun z => ‖z - y‖ ^ j) _).mul
    (((by fun_prop : Continuous fun z : MatrixMvPolynomialCondition D.n ℝ => ‖z - y‖).continuousAt.tendsto.isBigO_one ℝ).mono
      nhdsWithin_le_nhds)).congr (fun _ => (pow_succ _ _).symm) fun _ => mul_one _)

theorem valueEqZero_833 {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} {y : MatrixMvPolynomialCondition D.n ℝ} {j : ℕ} (h : SubgroupZModCondition.ValuationLamCondition D f y (j + 1)) (hy : y ∈ D.X) : f y = 0 := by
  unfold SubgroupZModCondition.ValuationLamCondition at h
  exact h.eq_zero_imp.self_of_nhdsWithin hy (by simp)

theorem mulGtEventuallyNe {f c : MatrixMvPolynomialCondition D.n ℝ → ℂ} {y : MatrixMvPolynomialCondition D.n ℝ} {j : ℕ} (h : SubgroupZModCondition.ValuationLamCondition D (fun z => c z * f z) y j)
    (hc : ContinuousWithinAt c D.X y) (h0 : c y ≠ 0) : SubgroupZModCondition.ValuationLamCondition D f y j := by
  have := mulGt_110 h (hc.inv₀ h0)
  refine (iffUnfoldIsBigOCongr ?_).1 this
  exact (hc.eventually_ne h0).mono fun z hz => inv_mul_cancel_left₀ hz _

theorem updateRowEqAdjugate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) (i : Fin n) :
    (A.updateRow i v).det = ∑ l, (adjugate Aᵀ) i l * v l := by
  have : A.updateRow i v = ((Aᵀ).updateCol i v)ᵀ := by rw [← updateRow_transpose, transpose_transpose]
  rw [this, det_transpose, ← cramer_apply, cramer_eq_adjugate_mulVec]
  rfl

theorem detIdentity_73 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) (hA : A.det ≠ 0) (l : Fin n) :
    v l = (A.det)⁻¹ * ∑ i, A i l * (A.updateRow i v).det := by
  have e : Aᵀ *ᵥ (fun i => (A.updateRow i v).det) = A.det • v := by
    have : (fun i => (A.updateRow i v).det) = adjugate Aᵀ *ᵥ v := funext fun i => by rw [updateRowEqAdjugate]; rfl
    rw [this, mulVec_mulVec, mul_adjugate, det_transpose, smul_mulVec, one_mulVec]
  have := congrFun e l
  simp only [mulVec, dotProduct, transpose_apply, Pi.smul_apply, smul_eq_mul] at this
  rw [this, inv_mul_cancel_left₀ hA]

theorem compContinuousWithinAtEq {M w : ℕ} (r : subringPadicAlgCl D M w) (y : D.X) : instMulIdentityCard r y = r.1 (y, 1) := by
  simp [instMulIdentityCard, y.2]

end compContinuousWithinAt_3

theorem subMembershipSubmodule (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition) (differentiableAtGtFderiv : OptimalSubvarieties.UniformizingMaps.IsOpenDifferentiableOnCondition_2) (autInProof_2 : IsDomainSubmoduleCondition) (pts_3 : SubringCharZeroCondition_5) (compContinuousWithinAt_2 : SubMembershipCondition_3) (S : EvenAevalIdentityValuationData) : SubmoduleSubmoduleSubmoduleCondition_2 S := by
  intro n
  refine ⟨0, fun D Γ M w Ξ Y s 𝔇 β hh x δ _ pderivInProof_11 hDl _ => ?_⟩
  obtain ⟨ch⟩ := MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory.ex hc ce differentiableAtGtFderiv D
  obtain ⟨_, _, hUpdate_6, hRealIdentity_2⟩ := pderivInProof_11.subMembership.1
  have R := autInProof_2 D M w
  have castGtDet : ∀ r : subringPadicAlgCl D M w, instMulIdentityCard r ∈ D.castGtDet := R.2.1
  have matrixVandermondeEq : ∀ k r, r ∈ submoduleInProof_9 M w Γ k ↔ SpecialClosureComplexity.ArithmeticActionCastGtCondition D Γ (w * k) (instMulIdentityCard r) ∧ r.1 = hat D k (instMulIdentityCard r) := R.2.2.2.2 Γ hRealIdentity_2
  have hSubmoduleIffSubMembership : ∀ k r, r ∈ submoduleInProof_9 M w (D.subMembership M) k ↔ SpecialClosureComplexity.ArithmeticActionCastGtCondition D (D.subMembership M) (w * k) (instMulIdentityCard r) ∧ r.1 = hat D k (instMulIdentityCard r) :=
    R.2.2.2.2 (D.subMembership M) (hUpdate_6.trans hRealIdentity_2)
  have hContinuousWithinAtIdentity_3 : ∀ r : subringPadicAlgCl D M w, ∀ y ∈ D.X, ContinuousWithinAt (instMulIdentityCard r) D.X y := fun r y hy => continuousWithinAtInProof ch differentiableAtGtFderiv (castGtDet r).1 hy
  have addIdentity_109 : ∀ a b : subringPadicAlgCl D M w, instMulIdentityCard (a + b) = fun z => instMulIdentityCard a z + instMulIdentityCard b z := fun a b => funext fun z => by
    unfold instMulIdentityCard; split_ifs <;> simp
  have mulIdentity_91 : ∀ a b : subringPadicAlgCl D M w, instMulIdentityCard (a * b) = fun z => instMulIdentityCard a z * instMulIdentityCard b z := fun a b => funext fun z => by
    unfold instMulIdentityCard; split_ifs <;> simp
  have valueEqZero_438 : instMulIdentityCard (0 : subringPadicAlgCl D M w) = fun _ => 0 := funext fun z => by unfold instMulIdentityCard; split_ifs <;> simp
  have key : ∀ (y : D.X) j (r : subringPadicAlgCl D M w), r ∈ submoduleMvPowerSeries y j ↔ SubgroupZModCondition.ValuationLamCondition D (instMulIdentityCard r) y j := by
    intro y j
    let I : Ideal (subringPadicAlgCl D M w) :=
      { carrier := {r | SubgroupZModCondition.ValuationLamCondition D (instMulIdentityCard r) y j}
        zero_mem' := by
          show SubgroupZModCondition.ValuationLamCondition D (instMulIdentityCard (0 : subringPadicAlgCl D M w)) y j
          rw [valueEqZero_438]; unfold SubgroupZModCondition.ValuationLamCondition; exact isBigO_zero _ _
        add_mem' := fun {a b} ha hb => by
          show SubgroupZModCondition.ValuationLamCondition D (instMulIdentityCard (a + b)) y j
          rw [addIdentity_109]; unfold SubgroupZModCondition.ValuationLamCondition at *; exact ha.add hb
        smul_mem' := fun c r hr => by
          show SubgroupZModCondition.ValuationLamCondition D (instMulIdentityCard (c * r)) y j
          rw [mulIdentity_91]; exact mulGt_110 hr (hContinuousWithinAtIdentity_3 c y y.2) }
    have : (submoduleMvPowerSeries y j : Ideal (subringPadicAlgCl D M w)) = I := Ideal.span_eq I
    intro r; rw [this]; rfl
  obtain ⟨hβ, ⟨m, monicInProof_34, -⟩, hwr⟩ := pderivInProof_11.analyticAtLeTrans
  have t2SpaceInProof_4 : D.OpensDifferentiableAtToMulData hh := monicInProof_34.1.1
  have hs : ∀ i, D.OpensDifferentiableAtToMulData (s · i) := fun i => compContinuousWithinAt (castGtDet (x i)).1 fun z hz => by
    rw [compContinuousWithinAtEq (x i) ⟨z, hz⟩, (hDl i).1]; simp [hat]
  let addCasesSym : MatrixMvPolynomialCondition D.n ℝ → Matrix (Fin (W.existsFderivContDiff D + 1)) (Fin (W.existsFderivContDiff D + 1)) ℂ := fun z =>
    of fun j => Fin.cons (s z j) fun a => W.pderivEqTotalDegree D (β a) (s · j) z
  have hW : ∀ y ∈ D.X, ContinuousWithinAt addCasesSym D.X y := fun y hy => by
    refine continuousWithinAt_pi.2 fun j => continuousWithinAt_pi.2 fun l => ?_
    refine Fin.cases ?_ (fun a => ?_) l
    · simp only [addCasesSym, of_apply, Fin.cons_zero]; exact continuousWithinAtInProof ch differentiableAtGtFderiv (hs j) hy
    · simp only [addCasesSym, of_apply, Fin.cons_succ]; exact continuousWithinAtInProof ch differentiableAtGtFderiv ((pts_3 D β hβ).1 a _ _ 0 (hs j) (hs j)).1 hy
  refine ⟨⟨fun y t k r hr => ?_, fun y => ?_, fun y j k r hr => ?_⟩, fun r y j => key y j r⟩
  · have e := ((matrixVandermondeEq k r).1 hr).2
    show r.1 (y, t) = t ^ k * r.1 (y, 1)
    rw [e]; simp [hat]
  · refine ⟨eq_top_iff.2 fun r _ => (key y 0 r).2 ?_, fun j r hr => ⟨(key y j r).2 (unfoldIsBigORefl ((key y (j + 1) r).1 hr)), ?_⟩⟩
    · unfold SubgroupZModCondition.ValuationLamCondition; exact ((hContinuousWithinAtIdentity_3 r y y.2).tendsto.isBigO_one ℝ).congr_right fun _ => (pow_zero _).symm
    · have := valueEqZero_833 ((key y (j + 1) r).1 hr) y.2
      rw [compContinuousWithinAtEq] at this
      exact this
  · have hrM : r ∈ submoduleInProof_9 M w (D.subMembership M) k := (hSubmoduleIffSubMembership k r).2
      ⟨⟨((matrixVandermondeEq k r).1 hr).1.1, fun γ hγ => ((matrixVandermondeEq k r).1 hr).1.2 γ (hUpdate_6 hγ)⟩, ((matrixVandermondeEq k r).1 hr).2⟩
    have hD : ∀ i, ∀ z ∈ D.X, instMulIdentityCard (δ i r) z = hh z * ((addCasesSym z).updateRow i
        (Fin.cons (k * instMulIdentityCard r z) fun a => W.pderivEqTotalDegree D (β a) (instMulIdentityCard r) z)).det := fun i z hz => (hDl i).2 k r hrM z hz
    have hg := (castGtDet r).1
    have oneMemPow := ((compContinuousWithinAt_2 D).1 β (instMulIdentityCard r) hβ hg y y.2).2 j
    have hadj : ContinuousWithinAt (fun z => adjugate (addCasesSym z)ᵀ) D.X y :=
      (continuous_id.matrix_transpose.matrix_adjugate).continuousAt.comp_continuousWithinAt (hW y y.2)
    refine ⟨fun hr1 i => ?_, fun hD0 hr0 hδ => ?_⟩
    · rw [key]
      obtain ⟨-, ga⟩ := oneMemPow.1 ((key y (j + 1) r).1 hr1)
      rw [iffEventuallyMemNhdsWithinMono (hD i)]
      refine mulGt_110 ?_ (continuousWithinAtInProof ch differentiableAtGtFderiv t2SpaceInProof_4 y.2)
      rw [iffEventuallyMemNhdsWithinMono (fun z _ => updateRowEqAdjugate (addCasesSym z) _ i)]
      refine sumGt_56 fun l => mulGt_110 ?_
        (((continuous_apply l).comp (continuous_apply i) :
          Continuous fun A : Matrix (Fin (W.existsFderivContDiff D + 1)) (Fin (W.existsFderivContDiff D + 1)) ℂ => A i l).continuousAt.comp_continuousWithinAt hadj)
      refine Fin.cases ?_ (fun a => ?_) l
      · simp only [Fin.cons_zero]
        exact mulGt_110 (unfoldIsBigORefl ((key y (j + 1) r).1 hr1)) continuousWithinAt_const
      · simp only [Fin.cons_succ]; exact ga a
    · have e1 : mvPolynomialGerm y 1 (aeval x 𝔇) = eval (s y) 𝔇 := by
        rw [show mvPolynomialGerm y 1 (aeval x 𝔇) = ((mvPolynomialGerm y 1).comp (aeval x)) 𝔇 from rfl, MvPolynomial.comp_aeval]
        have hx : (fun i => mvPolynomialGerm y 1 (x i)) = s y := funext fun i => by
          show (x i).1 (y, 1) = s y i
          rw [(hDl i).1]; simp [hat]
        rw [hx, MvPolynomial.aeval_def, Algebra.algebraMap_self]; rfl
      rw [e1, hwr y y.2] at hD0
      obtain ⟨listHeightLog, hw0⟩ := mul_ne_zero_iff.1 hD0
      have g0Impl : instMulIdentityCard r y = 0 := by rw [compContinuousWithinAtEq]; exact hr0
      have hbrImpl : ∀ i, SubgroupZModCondition.ValuationLamCondition D (fun z => ((addCasesSym z).updateRow i
          (Fin.cons (k * instMulIdentityCard r z) fun a => W.pderivEqTotalDegree D (β a) (instMulIdentityCard r) z)).det) y j := fun i => by
        have := (key y j _).1 (hδ i)
        rw [iffEventuallyMemNhdsWithinMono (hD i)] at this
        exact mulGtEventuallyNe this (continuousWithinAtInProof ch differentiableAtGtFderiv t2SpaceInProof_4 y.2) listHeightLog
      have hdetImpl : ContinuousWithinAt (fun z => (addCasesSym z).det) D.X y :=
        (continuous_id.matrix_det).continuousAt.comp_continuousWithinAt (hW y y.2)
      have hHrEqHw : (addCasesSym y).det ≠ 0 := hw0
      rw [key]
      refine oneMemPow.2 ⟨g0Impl, fun a => ?_⟩
      have ev : (fun z => W.pderivEqTotalDegree D (β a) (instMulIdentityCard r) z) =ᶠ[𝓝[D.X] (y : MatrixMvPolynomialCondition D.n ℝ)] fun z => ((addCasesSym z).det)⁻¹ *
          ∑ i, addCasesSym z i a.succ * ((addCasesSym z).updateRow i (Fin.cons (k * instMulIdentityCard r z) fun a => W.pderivEqTotalDegree D (β a) (instMulIdentityCard r) z)).det :=
        (hdetImpl.eventually_ne hHrEqHw).mono fun z hz => by
          have := detIdentity_73 (addCasesSym z) (Fin.cons (k * instMulIdentityCard r z) fun a => W.pderivEqTotalDegree D (β a) (instMulIdentityCard r) z) hz a.succ
          simpa using this
      rw [iffUnfoldIsBigOCongr ev]
      refine mulGt_110 (sumGt_56 fun i => mulGt_110 (hbrImpl i) ?_) (hdetImpl.inv₀ hHrEqHw)
      exact ((continuous_apply a.succ).comp (continuous_apply i) :
        Continuous fun A : Matrix (Fin (W.existsFderivContDiff D + 1)) (Fin (W.existsFderivContDiff D + 1)) ℂ => A i a.succ).continuousAt.comp_continuousWithinAt (hW y y.2)

theorem lieInProof_28 (S : EvenAevalIdentityValuationData) : SubmoduleSubmoduleSubmoduleCondition_2 S :=
  subMembershipSubmodule PureShimura.L.lieInProof_3 PureShimura.L.lieInProof_6 OptimalSubvarieties.UniformizingMaps.Q.differentiableAtGtFderiv
    (isDomainInProof_3 (PureShimura.L.connectedComponentInSubsetReplace PureShimura.L.lieInProof_3 PureShimura.L.lieInProof_6 PureShimura.L.continuousContinuous PureShimura.L.comapIdentityConnectedComponentIn)) addIdentityLie lieInProof_18 S

end PureShimura.AuxiliaryModularForms

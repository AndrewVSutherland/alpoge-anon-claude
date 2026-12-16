import P.ShafarevichVarieties.PeriodMaps.AnalyticAtEuclideanSpace
import P.ShafarevichVarieties.PeriodMaps.ContDiffAtContDiffAtPi
import P.ShafarevichVarieties.PeriodMaps.LinesCompAdd
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.Hodge
namespace ProjectiveVarieties.Hodge
namespace SubmoduleMatrixCondition_2
variable {m n r N e : ℕ} {f h : addSubmonoidInProof N} {x : E N}

def isHomogeneousEqEval (f h : addSubmonoidInProof N) (x : E N) : ℂ := eval x f / eval x h

theorem polynomialIdentity_3 (f : addSubmonoidInProof N) (x : E N) : AnalyticAt ℂ (fun z => eval z f) x := AnalyticOnNhd.eval_mvPolynomial f _ (Set.mem_univ _)
theorem analyticAtGtPolynomial (h0 : eval x h ≠ 0) : AnalyticAt ℂ (isHomogeneousEqEval f h) x := (polynomialIdentity_3 f x).div (polynomialIdentity_3 h x) h0

theorem evalEqFderiv (h0 : eval x h ≠ 0) (w : E N) :
    ∑ i, eval x (h * pderiv i f - f * pderiv i h) / eval x h ^ 2 * w i = fderiv ℂ (isHomogeneousEqEval f h) x w := by
  have d2 := (hMap_33.polynomialNeEval (hMap_33.aevalNeIdeal x w) f).fun_div (hMap_33.polynomialNeEval (hMap_33.aevalNeIdeal x w) h) (by simpa using h0)
  rw [(hMap_33.matrixIdentity_10 (analyticAtGtPolynomial h0).differentiableAt w).unique d2]
  simp only [zero_smul, add_zero, map_sub, map_mul]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem matrixIdentity_10 (L : Fin r × Fin n → E (r * n) →L[ℂ] ℂ) (u : Fin r × Fin n → E (r * n)) :
    (Matrix.of fun a b => L b (u a)).det = (Matrix.of fun a k => u a (finProdFinEquiv k)).det *
      (Matrix.of fun k b => L b (Pi.single (finProdFinEquiv k) 1)).det := by
  rw [← det_mul]
  congr 1
  ext a b
  rw [mul_apply, of_apply]
  conv_lhs => rw [pi_eq_sum_univ' (u a), map_sum, ← finProdFinEquiv.sum_comp]
  simp only [map_smul, smul_eq_mul, of_apply]

section
variable (hf : f.IsHomogeneous e) (hh : h.IsHomogeneous e)
include hf hh
theorem aevalEqPolynomial_2 {t : ℂ} (t0 : t ≠ 0) (x : E N) : isHomogeneousEqEval f h (t • x) = isHomogeneousEqEval f h x := by
  rw [isHomogeneousEqEval, isHomogeneousEqEval, hMap_33.aevalEqPolynomial_2 hf, hMap_33.aevalEqPolynomial_2 hh, mul_div_mul_left _ _ (pow_ne_zero _ t0)]
theorem valuationBound_5 (h0 : eval x h ≠ 0) {t : ℂ} (t0 : t ≠ 0) (a : ℂ) (w : E N) :
    fderiv ℂ (isHomogeneousEqEval f h) (t • x) (t • (a • x + w)) = fderiv ℂ (isHomogeneousEqEval f h) x w := by
  have h1 : eval (t • x) h ≠ 0 := by
    rw [hMap_33.aevalEqPolynomial_2 hh]
    exact mul_ne_zero (pow_ne_zero _ t0) h0
  have e1 : fderiv ℂ (isHomogeneousEqEval f h) x x = 0 := (hMap_33.matrixIdentity_10 (analyticAtGtPolynomial h0).differentiableAt x).unique
    ((hasDerivAt_const (0 : ℂ) (isHomogeneousEqEval f h x)).congr_of_eventuallyEq (by
      filter_upwards [(by fun_prop : ContinuousAt (fun s : ℂ => 1 + s) 0).eventually_ne (y := 0) (by simp)] with s s0
      rw [← aevalEqPolynomial_2 hf hh s0 x, add_smul, one_smul]))
  have e2 := (hMap_33.matrixIdentity_10 (analyticAtGtPolynomial (f := f) h1).differentiableAt (t • (a • x + w))).unique
    ((hMap_33.matrixIdentity_10 (analyticAtGtPolynomial (f := f) h0).differentiableAt (a • x + w)).congr_of_eventuallyEq (.of_forall fun s => by
      dsimp only
      rw [smul_comm s t, ← smul_add, aevalEqPolynomial_2 hf hh t0]))
  rw [e2, map_add, map_smul, e1, smul_zero, zero_add]
end

variable {σ : DepTauCardDepData} {J J' : Type} {G : J → addSubmonoidInProof σ.N} {G' : J' → addSubmonoidInProof σ.N'} {P : GenData σ ℂ} {β : Fin σ.q}

theorem ringHomEqMatrix {x : E σ.N'} (h0 : eval x (P.h β) ≠ 0) (w : Fin σ.r × Fin σ.n → E σ.N') : P.natDegreeIdentity (RingHom.id ℂ) β x w =
    isHomogeneousEqEval (P.u β) (P.h β) x * (Matrix.of fun a b : Fin σ.r × Fin σ.n =>
      fderiv ℂ (isHomogeneousEqEval (P.ψ β b.1 (σ.S β b.1 b.2)) (P.h β)) x (w a)).det :=
  congrArg₂ (fun a b : ℂ => a * b) rfl (congrArg det (Matrix.ext fun a _ => evalEqFderiv h0 (w a)))

theorem natDegreeNeEval {p : E (σ.r * σ.n) → E σ.N'} {y : E (σ.r * σ.n)} (h0 : eval (p y) (P.h β) ≠ 0)
    (u : Fin σ.r × Fin σ.n → E (σ.r * σ.n)) : P.natDegreeIdentity (RingHom.id ℂ) β (p y) (fun a => fderiv ℂ p y (u a)) =
      (Matrix.of fun a k => u a (finProdFinEquiv k)).det * P.natDegreeIdentity (RingHom.id ℂ) β (p y) (vEqZero p y) := by
  rw [ringHomEqMatrix h0 (vEqZero p y), mul_left_comm, ringHomEqMatrix h0]
  exact congrArg₂ (fun a b : ℂ => a * b) rfl (matrixIdentity_10 (fun b => fderiv ℂ (isHomogeneousEqEval (P.ψ β b.1 (σ.S β b.1 b.2)) (P.h β)) (p y) ∘L fderiv ℂ p y) u)

theorem hom (hP : IsHomogeneousPtsSubringGenData G G' P) {x : E σ.N'} (h0 : eval x (P.h β) ≠ 0) {t : ℂ} (t0 : t ≠ 0) : eval (t • x) (P.h β) ≠ 0 ∧
    ∀ (a : Fin σ.r × Fin σ.n → ℂ) (w : Fin σ.r × Fin σ.n → E σ.N'),
      P.natDegreeIdentity (RingHom.id ℂ) β (t • x) (fun i => t • (a i • x + w i)) = P.natDegreeIdentity (RingHom.id ℂ) β x w := by
  obtain ⟨a1, a2, a3⟩ := hP.hom β
  have h1 : eval (t • x) (P.h β) ≠ 0 := by
    rw [hMap_33.aevalEqPolynomial_2 a1]
    exact mul_ne_zero (pow_ne_zero _ t0) h0
  refine ⟨h1, fun a w => ?_⟩
  rw [ringHomEqMatrix h0, ringHomEqMatrix h1, aevalEqPolynomial_2 a2 a1 t0]
  exact congrArg₂ (fun a b : ℂ => a * b) rfl (congrArg det (Matrix.ext fun i b => valuationBound_5 ((a3 _).2 _) a1 h0 t0 _ _))

theorem analyticAtEqEval {p : E (σ.r * σ.n) → E σ.N'} {y : E (σ.r * σ.n)} (a : AnalyticAt ℂ p y) (h0 : eval (p y) (P.h β) ≠ 0) :
    (∀ i, AnalyticAt ℂ (fun z => P.mvPolynomialEqAeval (RingHom.id ℂ) β (p z) i) y) ∧ P.natDegreeIdentity (RingHom.id ℂ) β (p y) (vEqZero p y) =
      eval (p y) (P.u β) / eval (p y) (P.h β) * (Matrix.of fun a b : Fin σ.r × Fin σ.n =>
        natAbsEqFactorial (fun z => P.mvPolynomialEqAeval (RingHom.id ℂ) β (p z) b.1) y (finProdFinEquiv a) (σ.S β b.1 b.2)).det := by
  have k : ∀ i, AnalyticAt ℂ (fun z => P.mvPolynomialEqAeval (RingHom.id ℂ) β (p z) i) y := fun i =>
    analyticAt_pi_iff.2 fun j => AnalyticAt.comp (g := isHomogeneousEqEval (P.ψ β i j) (P.h β)) (analyticAtGtPolynomial h0) a
  refine ⟨k, (ringHomEqMatrix h0 _).trans (congrArg₂ (fun a b : ℂ => a * b) rfl (congrArg det (Matrix.ext fun i b => ?_)))⟩
  exact congrArg (· (Pi.single (finProdFinEquiv i) 1))
    (((analyticAtGtPolynomial (f := P.ψ β b.1 (σ.S β b.1 b.2)) h0).differentiableAt.hasFDerivAt.comp y a.differentiableAt.hasFDerivAt).unique
      (hasFDerivAt_pi'.1 (k b.1).differentiableAt.hasFDerivAt (σ.S β b.1 b.2)))

theorem differentiableAtEqToP (hP : IsHomogeneousPtsSubringGenData G G' P) {p p' : E (σ.r * σ.n) → E σ.N'} {τ : E (σ.r * σ.n) → E (σ.r * σ.n)}
    {s : E (σ.r * σ.n) → ℂ} {y : E (σ.r * σ.n)} (a : AnalyticAt ℂ p y) (a' : AnalyticAt ℂ p' (τ y)) (analyticAtInProof_75 : AnalyticAt ℂ τ y)
    (as : AnalyticAt ℂ s y) (q : ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ p' (τ z) = s z • p z) (h0 : eval (p y) (P.h β) ≠ 0) :
    eval (p' (τ y)) (P.h β) ≠ 0 ∧ (arithmeticEqMvPolynomial (fderiv ℝ τ y)).det * P.natDegreeIdentity (RingHom.id ℂ) β (p' (τ y)) (vEqZero p' (τ y)) =
      P.natDegreeIdentity (RingHom.id ℂ) β (p y) (vEqZero p y) := by
  obtain ⟨s0, e0⟩ := q.self_of_nhds
  obtain ⟨h1, h2⟩ := hom hP h0 s0
  have d : ∀ w, fderiv ℂ p' (τ y) (fderiv ℂ τ y w) = s y • fderiv ℂ p y w + fderiv ℂ s y w • p y := fun w =>
    congrArg (· w) ((a'.differentiableAt.hasFDerivAt.comp y analyticAtInProof_75.differentiableAt.hasFDerivAt).unique
      ((as.differentiableAt.hasFDerivAt.fun_smul a.differentiableAt.hasFDerivAt).congr_of_eventuallyEq
        (q.mono fun _ h => h.2)))
  rw [← e0] at h1
  refine ⟨h1, ?_⟩
  rw [← h2 fun i => (s y)⁻¹ * fderiv ℂ s y (Pi.single (finProdFinEquiv i) 1), ← e0, ← det_transpose,
    ← det_submatrix_equiv_self finProdFinEquiv, (analyticAtInProof_75.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  refine (natDegreeNeEval h1 fun i => fderiv ℂ τ y (Pi.single (finProdFinEquiv i) 1)).symm.trans (congrArg _ (funext fun i => ?_))
  rw [d, smul_add, smul_smul, mul_inv_cancel_left₀ s0, add_comm]
  rfl

end SubmoduleMatrixCondition_2

open SubmoduleMatrixCondition_2 in
theorem memChartSourcePtsMap : DepConditionSourceData → ConeTangentCondition := by
  intro o σ J J' G G' P Z ε hP pj
  have pt := o.injectiveNeSubmatrix (σ.r * σ.n) σ.N' 0 J' Z.M G' ε
  have cl := o.sourceInProof_3 σ.N' J' G'
  choose Q hQ using fun x : Z.M => (pj.differentiableAtGtTop _).1 (Z.differentiableAtGtTop x) x (mem_chart_source _ x)
  refine ⟨?_, fun t x m β w hw => ?_, fun p y β => analyticAtEqEval⟩
  · have k := fun x => hP.pts ℂ (RingHom.id ℂ) _ ((cl _).1.2 (hQ x).2.self_of_nhds.2.1)
    choose B hB using fun x => (k x).1
    have key : ∀ (c : EtaleCoordinates (σ.r * σ.n) Z.M) p x β, IdealIndRenameBindData G' ε c p x → eval (p (c x)) (P.h β) ≠ 0 →
        toPDet_2 (fun x => P.natDegreeIdentity (RingHom.id ℂ) (B x) (Q x (chartAt (E (σ.r * σ.n)) x x))
          (vEqZero (Q x) (chartAt (E (σ.r * σ.n)) x x))) c (c x) = P.natDegreeIdentity (RingHom.id ℂ) β (p (c x)) (vEqZero p (c x)) := by
      intro c p x β hp h0
      obtain ⟨-, t, s, morSubalgebraEndGt, w⟩ := (pt c _ p (Q x) x).2 ((pt c c p p x).1 hp).1 ((pt _ c _ p x).1 (hQ x)).1
      have u := (hQ x).2.self_of_nhds
      have e : (chartAt (E (σ.r * σ.n)) x ∘ c.symm) (c x) = chartAt (E (σ.r * σ.n)) x x := congrArg _ (c.left_inv hp.1)
      obtain ⟨h1, h2⟩ := differentiableAtEqToP (p' := Q x) hP hp.2.self_of_nhds.1.1 (by rw [e]; exact u.1.1) t morSubalgebraEndGt w h0
      rw [e] at h1 h2
      rw [toPDet_2, toP, c.left_inv hp.1, ← h2]
      exact congrArg₂ (fun a b : ℂ => a * b) rfl ((((k x).2 β h1).2 _ (hB x)).2 _ fun a =>
        ((cl _).2.1 u.2.1 _).2 ((u.2.2.2 _).2 ⟨0, Pi.single (finProdFinEquiv a) 1, by rw [zero_smul, zero_add]; rfl⟩))
    refine ⟨_, fun x => ⟨_, Z.differentiableAtGtTop x, mem_chart_source _ x, ?_⟩, fun c p x β _ => key c p x β⟩
    have q := hQ x
    have n0 : eval (Q x (chartAt (E (σ.r * σ.n)) x x)) (P.h (B x)) ≠ 0 := hB x
    generalize chartAt (E (σ.r * σ.n)) x = c at q n0 ⊢
    generalize Q x = p at q n0
    generalize B x = β at n0
    have a := q.2.self_of_nhds.1.1
    have f : AnalyticAt ℂ (fun y => isHomogeneousEqEval (P.u β) (P.h β) (p y) * (Matrix.of fun a b : Fin σ.r × Fin σ.n =>
        natAbsEqFactorial (fun z => P.mvPolynomialEqAeval (RingHom.id ℂ) β (p z) b.1) y (finProdFinEquiv a) (σ.S β b.1 b.2)).det) (c x) := by
      refine (AnalyticAt.comp (g := isHomogeneousEqEval (P.u β) (P.h β)) (analyticAtGtPolynomial n0) a).mul ?_
      simp only [det_apply', of_apply]
      exact Finset.analyticAt_fun_sum _ fun π _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ =>
        analyticAt_pi_iff.1 (xNeZeroIsHomogeneousXNotMem.analyticAtInProof_15 ((analyticAtEqEval a n0).1 _) _) _)
    refine (f.congr ?_).eventually_analyticAt.mono fun _ => AnalyticAt.differentiableAt
    filter_upwards [((pt c c p p x).1 q).2, (AnalyticAt.comp (g := fun z => eval z (P.h β)) (polynomialIdentity_3 _ _) a).continuousAt.eventually_ne n0,
      c.eventually_right_inverse' q.1, q.2] with y r n1 m u
    have t := key c p _ β r (by rw [m]; exact n1)
    rw [m] at t
    exact (t.trans (analyticAtEqEval u.1.1 n1).2).symm
  · by_cases h0 : eval x (P.h β) = 0
    · exact mul_eq_zero_of_left (div_eq_zero_iff.2 (.inr h0)) _
    obtain ⟨z, e⟩ := pj.lines.2.ge ⟨x, m, rfl⟩
    have q := hQ z
    have hc := Z.differentiableAtGtTop z
    generalize chartAt (E (σ.r * σ.n)) z = c at q hc
    generalize Q z = p at q
    have u := q.2.self_of_nhds
    rw [c.left_inv q.1, e] at u
    obtain ⟨a, a0, rfl⟩ := (((cl _).2.2.2.1 u.2.1.1).2.2 x m.1).1 u.2.2.1
    have h1 := (hom hP h0 (inv_ne_zero a0)).1
    rw [inv_smul_smul₀ a0] at h1
    choose b v hvImpl using fun i => (u.2.2.2 (w i)).1
      (((((cl _).2.2.2.2 _ pj.form u.2.1).2 a a0).2 _).1 (((cl _).2.1 m _).1 (hw i)))
    have e1 : w = fun i => a • ((a⁻¹ * b i) • p (c z) + fderiv ℂ p (c z) (a⁻¹ • v i)) := funext fun i => by
      rw [hvImpl, map_smul, mul_smul, ← smul_add, smul_inv_smul₀ a0]
    rw [e1, (hom hP h1 a0).2, natDegreeNeEval h1, ← t.2 c p z β hc q h1, toPDet_2, Pi.zero_apply, mul_zero, mul_zero]

end ProjectiveVarieties.Hodge

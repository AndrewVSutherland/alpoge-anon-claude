import P.SiegelModularVarieties.AnalyticZeroLoci.InvMem
import P.SiegelModularVarieties.AnalyticZeroLoci.Congr

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z.IsPrimeMvPolynomialCondition
open Matrix MvPolynomial Function Filter Topology
variable {K : Type} [Field K] [CharZero K] {s : ℕ} {δ : Fin s → Derivation ℚ K K} {L L₀ : Set K} [Fintype L]
  {w x x' : Fin s → K} {β : CsImpl s → L → ℂ} {p : CsImpl s} {q : K} {n : ℕ}

lemma kaehlerDifferentialEqAeval {σ : Type} [Fintype σ] {u : CsImpl s → σ → ℂ} {u' : σ → CsImpl s →L[ℂ] ℂ} (h : ∀ o, HasFDerivAt (u · o) (u' o) p)
    (Q : MvPolynomial σ ℚ) : HasFDerivAt (fun z => aeval (u z) Q) (∑ o, aeval (u p) (pderiv o Q) • u' o) p := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using hasFDerivAt_const (a : ℂ) p
  | add P Q a b => simpa [add_smul, Finset.sum_add_distrib] using a.fun_add b
  | mul_X P i a =>
    simp only [map_mul, aeval_X]
    convert a.fun_mul (h i) using 1
    simp [add_smul, Finset.sum_add_distrib, Pi.single_apply, Finset.smul_sum, mul_smul, apply_ite (aeval (u p))]
lemma analyticAtGtEval (a : AnalyticAt ℂ β p) (q : K) : AnalyticAt ℂ (fun z => ev (β z) q) p :=
  AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.1 a) _
lemma aevalMembership_13 {σ : Type} {u : σ → K} (m : ∀ i, u i ∈ subringPadicAlgCl L) (G : MvPolynomial σ ℚ) : aeval u G ∈ subringPadicAlgCl L := by
  have := OptimalSubvarieties.ThetaGaloisOrbits.polynomialIdentity_3 (subringPadicAlgCl L).val (fun i => ⟨u i, m i⟩) G
  exact (show aeval u G = _ from this) ▸ Subtype.prop _
abbrev morGt (y : L → ℂ) (a : K) : ℝ := NormedField.toAbsoluteValue ℂ (ev y a)
variable (δ L₀ n β p) in
def TwoFamGenSymData : Prop := ∀ᶠ z in 𝓝 p, AnalyticAt ℂ β z ∧ Pt (β z) ∧ ∀ q ∈ Ls δ L₀ n, ∀ a,
  fderiv ℂ (fun z => ev (β z) q) z (Pi.single a 1) = ev (β z) (δ a q)

variable (S : mvPolynomialInProof_2 δ L₀ w) (hL : Ls δ L₀ (n + 1) ⊆ L)
include S hL
lemma mvPolynomialInProof_2.aevalEqPolynomial (analyticAtGtPolynomial : AnalyticAt ℂ β p) (h : ∀ᶠ z in 𝓝 p, Pt (β z) ∧ ∀ a, ev (β z) (w a) = z a) (m : q ∈ Ls δ L₀ n)
    {Q : MvPolynomial (Option (Fin s)) ℚ} (e : aeval (fun o : Option _ => o.elim q w) Q = 0)
    (ne : ev (β p) (aeval (fun o : Option _ => o.elim q w) (pderiv none Q)) ≠ 0) (a : Fin s) :
    fderiv ℂ (fun z => ev (β z) q) p (Pi.single a 1) = ev (β p) (δ a q) := by
  have valuationBound : ∀ o : Option (Fin s), o.elim q w ∈ Ls δ L₀ n := Option.rec m (S.mem' n)
  have matrixInProof_6 := fun o => rangeIffCoeff (hL (.inl (valuationBound o)))
  have t := h.self_of_nhds.1
  have z0 : ∀ y : L → ℂ, Pt y → ev y 0 = 0 := fun y t => by simpa using t.mNePolynomial 0
  have d := (kaehlerDifferentialEqAeval (fun o : Option _ => (analyticAtGtEval analyticAtGtPolynomial (o.elim q w)).differentiableAt.hasFDerivAt) Q).unique
    ((hasFDerivAt_const (0 : ℂ) p).congr_of_eventuallyEq (h.mono fun z c => (c.1.comp matrixInProof_6 Q).symm.trans (by rw [e, z0 _ c.1])))
  have d1 := congrArg (fun T : CsImpl s →L[ℂ] ℂ => T (Pi.single a 1)) d
  have d2 := congrArg (ev (β p)) (OptimalSubvarieties.K.aevalIdentity_155 (δ a) (fun o : Option _ => o.elim q w) Q)
  rw [e, map_zero, z0 _ t, t.inlIdentity_2 (fun _ => aevalMembership_13 matrixInProof_6 _) fun o => rangeIffCoeff (hL (S.kaehlerDifferentialMembership (valuationBound o) a))] at d2
  have d3 : ∀ b, fderiv ℂ (fun z => ev (β z) (w b)) p (Pi.single a 1) = ev (β p) (δ a (w b)) := fun b => by
    rw [EventuallyEq.fderiv_eq (h.mono fun z c => c.2 b), (hasFDerivAt_apply b p).fderiv,
      show δ a (w b) = (1 : Matrix _ _ K) a b from congrFun (congrFun S.dual a) b, one_apply]
    split_ifs with c
    · simpa [c] using (t.mNePolynomial 1).symm
    · simp [c, z0 _ t]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Fintype.sum_option, Option.elim_none,
    Option.elim_some, ContinuousLinearMap.zero_apply, ContinuousLinearMap.add_apply, d3, ← t.comp matrixInProof_6] at d1 d2
  exact mul_left_cancel₀ ne (add_right_cancel (d1.trans d2))
lemma mvPolynomialInProof_2.mulIdentityIdentity_9 (G : TwoFamGenSymData δ L₀ β p n) {j : ℕ} (hx : ∀ a, x a ∈ Ls δ L₀ j) (x0 : rangeNatDegree_2 δ x ≠ 0) (hq : q ∈ Ls δ L₀ j) :
    ∀ l : List (Fin s), j + l.length ≤ n → mulIdentity_9 (fun z b a => ev (β z) (pderivEqTotalDegree δ x b (w a))) l (fun z => ev (β z) q) =ᶠ[𝓝 p]
      fun z => ev (β z) (finrankEqSubmodule δ x l q)
  | [], _ => .rfl
  | b :: l, hl => by
    have hl' : j + l.length ≤ n := (Nat.le_succ _).trans hl
    have m := mono hl' (powMemSubmodule hx hq l)
    filter_upwards [(mvPolynomialInProof_2.mulIdentityIdentity_9 G hx x0 hq l hl').fderiv (𝕜 := ℂ), G] with z c d
    refine (congrArg (fun T : CsImpl s →L[ℂ] ℂ => T fun a => ev (β z) (pderivEqTotalDegree δ x b (w a))) c).trans ?_
    rw [finrankEqSubmodule, S.posDefInProof_2 x0, d.2.1.inlIdentity_2 (fun a => rangeIffCoeff (hL (pderivMemSupported (fun a => mono ((Nat.le_add_right _ _).trans hl) (hx a))
      (S.mem' n a) b))) fun a => rangeIffCoeff (hL (S.kaehlerDifferentialMembership m a)), pi_eq_sum_univ' fun a => ev (β z) (pderivEqTotalDegree δ x b (w a))]
    simp only [map_sum, map_smul, smul_eq_mul, d.2.2 _ m]
lemma mvPolynomialInProof_2.bound (G : TwoFamGenSymData δ L₀ β p n) {T C : ℝ} {m i e : ℕ} (powerSeries : 0 ≤ T) (C0 : 0 ≤ C)
    (H : ∀ A (x : ℝ), AnalyticAt ℂ A p → 1 ≤ x → (∀ q ∈ L₀, morGt (β p) q ≤ 1 → FrameValuationCondition A i (fun z => ev (β z) q) p x) →
      ‖(of (A p)).det‖ ^ m * T ≤ C * x ^ e) {x₀ : Fin s → K} (t₀ : Top δ L₀ (morGt (β p)) 0 x₀) (t' : Top δ L₀ (morGt (β p)) n x') :
    ∀ k, k * i ≤ n → ∀ x, Top δ L₀ (morGt (β p)) (k * i) x → T ^ k * morGt (β p) (rangeNatDegree_2 δ x₀) ^ (3 ^ i * e) ≤
      (C * morGt (β p) (rangeNatDegree_2 δ x') ^ m) ^ k * morGt (β p) (rangeNatDegree_2 δ x) ^ (3 ^ i * e) := by
  obtain ⟨analyticAtGtPolynomial, pt, -⟩ := G.self_of_nhds
  have V := pt.polynomialMvPolynomial_3 (NormedField.toAbsoluteValue ℂ)
  have r : ∀ j ≤ n, ∀ a ∈ Ls δ L₀ (j + 1), a ∈ subringPadicAlgCl L := fun j h a c => rangeIffCoeff (hL (mono (Nat.succ_le_succ h) c))
  intro k
  induction k with
  | zero => exact fun _ x t => by simpa using pow_le_pow_left₀ (V.nn _) (t.le fun a => ⟨mono (by simp) (t₀.1 a).1, (t₀.1 a).2⟩) _
  | succ k ih =>
    intro hk x₂ t₂
    rw [Nat.succ_mul] at hk t₂
    have hk' : k * i ≤ n := (Nat.le_add_right _ _).trans hk
    obtain ⟨x, t⟩ := S.top V (r _ hk')
    have p0 := S.aIdentity V t
    have x0 : rangeNatDegree_2 δ x ≠ 0 := fun c => by rw [c, V.zero] at p0; exact p0.false
    have valuationBound := fun a => (t.1 a).1
    have o : 1 ≤ morGt (β p) (rangeNatDegree_2 δ x₂) / morGt (β p) (rangeNatDegree_2 δ x) :=
      (one_le_div p0).2 (t₂.le fun a => ⟨mono (Nat.le_add_right _ _) (valuationBound a), (t.1 a).2⟩)
    have b := H (fun z b a => ev (β z) (pderivEqTotalDegree δ x b (w a))) _ (analyticAt_pi_iff.2 fun _ => analyticAt_pi_iff.2 fun _ => analyticAtGtEval analyticAtGtPolynomial _)
      (one_le_pow₀ (n := 3 ^ i) o) fun q hq q1Impl l hl => by
        rw [(S.mulIdentityIdentity_9 hL G valuationBound x0 (mono (Nat.zero_le _) hq) l (by omega)).self_of_nhds]
        exact (S.supportMemIdeal V (r _ hk) t t₂ (mono (Nat.zero_le _) hq) q1Impl l (by omega)).trans
          (pow_le_pow_right₀ o (Nat.pow_le_pow_right three_pos hl))
    have d : _ = (of fun b a => ev (β p) (pderivEqTotalDegree δ x b (w a))).det := pt.det (M := of fun b a => pderivEqTotalDegree δ x b (w a)) fun b a => r _ hk' _ (pderivMemSupported valuationBound (S.mem' _ a) b)
    rw [S.mulOneDualGt x0, det_nonsing_inv, Ring.inverse_eq_inv] at d
    have d' : ‖(of fun b a => ev (β p) (pderivEqTotalDegree δ x b (w a))).det‖ = (morGt (β p) (rangeNatDegree_2 δ x))⁻¹ :=
      (congrArg norm d.symm).trans (V.fderivIdentity (r _ hk' _ (S.supportedMembership_3 valuationBound)) (r _ hk' _ (S.inv' _ _ (S.supportedMembership_3 valuationBound))))
    rw [d', ← pow_mul, div_pow, inv_pow, inv_mul_le_iff₀ (pow_pos p0 m), ← mul_assoc, ← mul_div_assoc,
      le_div_iff₀ (pow_pos p0 _)] at b
    have c := pow_le_pow_left₀ (V.nn _) (t'.le fun a => ⟨mono hk' (valuationBound a), (t.1 a).2⟩) m
    have n1 := V.nn (rangeNatDegree_2 δ x')
    have n2Impl := V.nn (rangeNatDegree_2 δ x₂)
    calc _ = T * (T ^ k * morGt (β p) (rangeNatDegree_2 δ x₀) ^ (3 ^ i * e)) := by ring
      _ ≤ T * _ := mul_le_mul_of_nonneg_left (ih hk' x t) powerSeries
      _ = (C * morGt (β p) (rangeNatDegree_2 δ x') ^ m) ^ k * (T * morGt (β p) (rangeNatDegree_2 δ x) ^ (3 ^ i * e)) := by ring
      _ ≤ _ * (morGt (β p) (rangeNatDegree_2 δ x') ^ m * C * morGt (β p) (rangeNatDegree_2 δ x₂) ^ (3 ^ i * e)) :=
        mul_le_mul_of_nonneg_left (b.trans (by gcongr)) (by positivity)
      _ = _ := by ring

end PureShimura.Z.IsPrimeMvPolynomialCondition

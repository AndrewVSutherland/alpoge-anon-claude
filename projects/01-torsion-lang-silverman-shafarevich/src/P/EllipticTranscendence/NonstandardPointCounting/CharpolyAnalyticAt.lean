import P.EllipticTranscendence.NonstandardPointCounting.AnalyticAtBase

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.F.UnivCoeffEvalAnalyticOrderAtEqTopTheory

noncomputable section

open Filter Topology

abbrev VsImpl (r p N : ℕ) : Type := (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)

lemma analyticAtInProof_13 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E →ₗ[ℂ] F) (x : E) :
    AnalyticAt ℂ f x := by
  have := (LinearMap.toContinuousLinearMap f).analyticAt x
  simpa using this

lemma analyticAtGt_42 {N : ℕ} (B : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (x : Fin N → ℂ) :
    AnalyticAt ℂ (fun t => B t) x := by
  simpa using analyticAtInProof_13 B.toLinearMap x

lemma analyticAtInProof_58 {ι : Type} [Fintype ι] (o : ι) (x : ι → ℂ) :
    AnalyticAt ℂ (fun v : ι → ℂ => v o) x :=
  (analyticAt_pi_iff (f := fun (i : ι) (v : ι → ℂ) => v i) (e := x)).mp analyticAt_id o

lemma analyticAtGt_50 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (i : Fin N) (x : VsImpl r p N) :
    AnalyticAt ℂ (fun w : VsImpl r p N => A w.2.2 i) x := by
  have h1 : AnalyticAt ℂ (fun w : VsImpl r p N => w.2.2) x := analyticAt_snd.comp analyticAt_snd
  exact (analyticAtInProof_58 i _).comp ((analyticAtGt_42 A _).comp h1)

lemma tIdentity_27 {N : ℕ} (t : Fin N → ℂ) : matrixEqEval 0 t = t := by
  funext i
  simp [matrixEqEval]

abbrev CharpolyCarrier (r p N k : ℕ) : Type := Fin r ⊕ Fin p ⊕ {i : Fin N // k < (i : ℕ)}

def elimInProof_140 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N) (w : VsImpl r p N) :
    Option (CharpolyCarrier r p N k) → ℂ :=
  fun o => o.elim (A w.2.2 ⟨k, hk⟩) (Sum.elim w.1 (Sum.elim w.2.1 (fun i => A w.2.2 i.1)))

def inlInr_127 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (v : Option (CharpolyCarrier r p N k) → ℂ) :
    VsImpl r p N :=
  (fun a => v (some (Sum.inl a)), fun b => v (some (Sum.inr (Sum.inl b))),
    A.symm (fun i => if (i : ℕ) = k then v none else
      if h : k < (i : ℕ) then v (some (Sum.inr (Sum.inr ⟨i, h⟩))) else 0))

lemma elimIdentity_91 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N)
    (w : VsImpl r p N) : elimInProof_140 A k hk w none = A w.2.2 ⟨k, hk⟩ := rfl

lemma inlInrIdentity_14 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N)
    (w : VsImpl r p N) : inlInr_127 A k (elimInProof_140 A k hk w) = (w.1, w.2.1, A.symm (matrixEqEval k (A w.2.2))) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show A.symm _ = A.symm _
  congr 1
  funext i
  simp only [elimInProof_140, matrixEqEval, Option.elim]
  by_cases h1 : (i : ℕ) = k
  · have hi : i = ⟨k, hk⟩ := Fin.ext h1
    subst hi
    simp
  · by_cases h3 : k < (i : ℕ)
    · simp [h1, h3, show ¬ (i : ℕ) < k by omega]
    · simp [h1, h3, show (i : ℕ) < k by omega]

lemma inlInr_143 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (u : ℂ) :
    inlInr_127 (r := r) (p := p) A k (fun o => o.elim u fun _ => 0) =
      ((0 : Fin r → ℂ), (0 : Fin p → ℂ), u • A.symm (argInProof N k)) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show A.symm _ = u • A.symm (argInProof N k)
  rw [← map_smul]
  congr 1
  funext i
  by_cases h1 : (i : ℕ) = k
  · simp [h1, argInProof]
  · by_cases h3 : k < (i : ℕ) <;> simp [h1, h3, argInProof]

lemma elimEqZero_7 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N) :
    elimInProof_140 A k hk (0 : VsImpl r p N) = 0 := by
  funext o
  rcases o with _ | (a | b | i) <;> simp [elimInProof_140]

lemma inlInr_138 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) :
    inlInr_127 (r := r) (p := p) A k 0 = 0 := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show A.symm _ = 0
  convert map_zero A.symm using 2
  funext i
  simp

lemma analyticAtElim {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N)
    (x : VsImpl r p N) : AnalyticAt ℂ (elimInProof_140 A k hk) x := by
  show AnalyticAt ℂ (fun w => fun o => elimInProof_140 A k hk w o) x
  refine AnalyticAt.pi (f := fun o w => elimInProof_140 A k hk w o) fun o => ?_
  rcases o with _ | (a | b | i)
  · show AnalyticAt ℂ (fun w : VsImpl r p N => A w.2.2 ⟨k, hk⟩) x
    exact analyticAtGt_50 A _ x
  · show AnalyticAt ℂ (fun w : VsImpl r p N => w.1 a) x
    exact (analyticAtInProof_58 a _).comp analyticAt_fst
  · show AnalyticAt ℂ (fun w : VsImpl r p N => w.2.1 b) x
    exact (analyticAtInProof_58 b _).comp (analyticAt_fst.comp analyticAt_snd)
  · show AnalyticAt ℂ (fun w : VsImpl r p N => A w.2.2 i.1) x
    exact analyticAtGt_50 A _ x

lemma analyticAtGtInlInr {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ)
    (v0 : Option (CharpolyCarrier r p N k) → ℂ) :
    AnalyticAt ℂ (fun v => inlInr_127 (r := r) (p := p) A k v) v0 := by
  simp only [inlInr_127]
  refine AnalyticAt.prod ?_ (AnalyticAt.prod ?_ ?_)
  · exact AnalyticAt.pi fun a => analyticAtInProof_58 _ _
  · exact AnalyticAt.pi fun b => analyticAtInProof_58 _ _
  · refine (analyticAtGt_42 A.symm _).comp (AnalyticAt.pi fun i => ?_)
    by_cases h1 : (i : ℕ) = k
    · simp only [if_pos h1]
      exact analyticAtInProof_58 _ _
    · simp only [if_neg h1]
      by_cases h3 : k < (i : ℕ)
      · simp only [dif_pos h3]
        exact analyticAtInProof_58 _ _
      · simp only [dif_neg h3]
        exact analyticAt_const

lemma analyticAtEqSum_3 (hW : AnalyticAtAnalyticOrderAtCondition) {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N)
    (P : VsImpl r p N → ℂ) (hP : AnalyticAt ℂ P 0) (hNatDegreeLeN : MvPolynomialInlCarrier A k P)
    (hLogBound_36 : ¬ ((fun u : ℂ => P (0, 0, u • A.symm (argInProof N k))) =ᶠ[𝓝 0] fun _ => 0)) :
    ∃ μ : ℕ, ∀ g : VsImpl r p N → ℂ, AnalyticAt ℂ g 0 → MvPolynomialInlCarrier A k g →
      ∃ (h : VsImpl r p N → ℂ) (R : Fin μ → VsImpl r p N → ℂ), AnalyticAt ℂ h 0 ∧
        (∀ i, AnalyticAt ℂ (R i) 0 ∧ MvPolynomialInlCarrier A (k + 1) (R i)) ∧
        g =ᶠ[𝓝 0] fun w => h w * P w + ∑ i, R i w * (A w.2.2 ⟨k, hk⟩) ^ (i : ℕ) := by
  have hordImpl : analyticOrderAt
      (fun u : ℂ => (P ∘ inlInr_127 A k) (fun o : Option (CharpolyCarrier r p N k) => o.elim u fun _ => 0)) 0 ≠ ⊤ := by
    rw [Ne, analyticOrderAt_eq_top]
    intro h
    apply hLogBound_36
    filter_upwards [h] with u hu
    simpa [inlInr_143] using hu
  obtain ⟨μ, hμ⟩ := ENat.ne_top_iff_exists.mp hordImpl
  refine ⟨μ, fun g hg hgd => ?_⟩
  have hAnalyticAtEqCompOfEq_2 : AnalyticAt ℂ (P ∘ inlInr_127 A k) 0 := hP.comp_of_eq (analyticAtGtInlInr A k 0) (inlInr_138 A k)
  have hAddBound_25 : AnalyticAt ℂ (g ∘ inlInr_127 A k) 0 := hg.comp_of_eq (analyticAtGtInlInr A k 0) (inlInr_138 A k)
  obtain ⟨h, R, hh, hR, heq⟩ := hW (CharpolyCarrier r p N k) (P ∘ inlInr_127 A k) μ hAnalyticAtEqCompOfEq_2 hμ.symm (g ∘ inlInr_127 A k) hAddBound_25
  have coefficientNormInProof : Tendsto (elimInProof_140 A k hk) (𝓝 (0 : VsImpl r p N)) (𝓝 0) := by
    have := (analyticAtElim A k hk (0 : VsImpl r p N)).continuousAt.tendsto
    rwa [elimEqZero_7] at this
  have heq1 := heq.comp_tendsto coefficientNormInProof
  have hs : AnalyticAt ℂ (fun w : VsImpl r p N => fun y => elimInProof_140 A k hk w (some y)) 0 :=
    AnalyticAt.pi fun y => (analyticAtInProof_58 (some y) _).comp (analyticAtElim A k hk 0)
  refine ⟨h ∘ elimInProof_140 A k hk, fun i w => R i (fun y => elimInProof_140 A k hk w (some y)),
    hh.comp_of_eq (analyticAtElim A k hk 0) (elimEqZero_7 A k hk), fun i => ⟨?_, ?_⟩, ?_⟩
  · exact (hR i).comp_of_eq hs (by funext y; simp [elimEqZero_7])
  · refine Filter.Eventually.of_forall fun w => ?_
    show R i (fun y => elimInProof_140 A k hk w (some y)) =
      R i (fun y => elimInProof_140 A k hk (w.1, w.2.1, A.symm (matrixEqEval (k + 1) (A w.2.2))) (some y))
    congr 1
    funext y
    rcases y with a | b | ⟨j, hj⟩
    · rfl
    · rfl
    · show A w.2.2 j = A (A.symm (matrixEqEval (k + 1) (A w.2.2))) j
      rw [LinearEquiv.apply_symm_apply]
      simp only [matrixEqEval]
      rw [if_neg (by omega)]
  · filter_upwards [heq1, hgd, hNatDegreeLeN] with w h1 h2 h3
    simp only [Function.comp_apply, inlInrIdentity_14, elimIdentity_91] at h1
    rw [h2, h1, ← h3]
    rfl

def AnalyticAtCondition {r p N s : ℕ} (P : Fin s → VsImpl r p N → ℂ) (g : VsImpl r p N → ℂ) : Prop :=
  ∃ H : Fin s → VsImpl r p N → ℂ, (∀ j, AnalyticAt ℂ (H j) 0) ∧
    g =ᶠ[𝓝 0] fun w => ∑ j, H j w * P j w

lemma AnalyticAtCondition.congr {r p N s : ℕ} {P : Fin s → VsImpl r p N → ℂ} {g g' : VsImpl r p N → ℂ}
    (h : AnalyticAtCondition P g) (e : g =ᶠ[𝓝 0] g') : AnalyticAtCondition P g' := by
  obtain ⟨H, hH, hg⟩ := h
  exact ⟨H, hH, e.symm.trans hg⟩

lemma AnalyticAtCondition.aevalIff {r p N s : ℕ} {P : Fin s → VsImpl r p N → ℂ} : AnalyticAtCondition P (fun _ => 0) :=
  ⟨fun _ _ => 0, fun _ => analyticAt_const, Filter.Eventually.of_forall fun w => by simp⟩

lemma AnalyticAtCondition.add {r p N s : ℕ} {P : Fin s → VsImpl r p N → ℂ} {g1 g2 : VsImpl r p N → ℂ}
    (h1 : AnalyticAtCondition P g1) (h2 : AnalyticAtCondition P g2) : AnalyticAtCondition P (fun w => g1 w + g2 w) := by
  obtain ⟨H1, expInProof_149, e1⟩ := h1
  obtain ⟨H2, hH2, e2⟩ := h2
  refine ⟨fun j w => H1 j w + H2 j w, fun j => (expInProof_149 j).fun_add (hH2 j), ?_⟩
  filter_upwards [e1, e2] with w a b
  rw [a, b, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma AnalyticAtCondition.pivotInProof {r p N s : ℕ} {P : Fin s → VsImpl r p N → ℂ} {a g : VsImpl r p N → ℂ}
    (ha : AnalyticAt ℂ a 0) (h : AnalyticAtCondition P g) : AnalyticAtCondition P (fun w => a w * g w) := by
  obtain ⟨H, hH, e⟩ := h
  refine ⟨fun j w => a w * H j w, fun j => ha.fun_mul (hH j), ?_⟩
  filter_upwards [e] with w hw
  rw [hw, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma AnalyticAtCondition.gen {r p N s : ℕ} (P : Fin s → VsImpl r p N → ℂ) (j0Impl : Fin s) : AnalyticAtCondition P (P j0Impl) :=
  ⟨fun j _ => if j = j0Impl then 1 else 0, fun _ => analyticAt_const,
    Filter.Eventually.of_forall fun w => by simp⟩

lemma AnalyticAtCondition.mprInProof {r p N s : ℕ} {P : Fin s → VsImpl r p N → ℂ} {ι : Type} [Fintype ι]
    (g : ι → VsImpl r p N → ℂ) (h : ∀ i, AnalyticAtCondition P (g i)) : AnalyticAtCondition P (fun w => ∑ i, g i w) := by
  classical
  have key : ∀ t : Finset ι, AnalyticAtCondition P (fun w => ∑ i ∈ t, g i w) := by
    intro t
    refine Finset.induction_on t ?_ ?_
    · simpa using (AnalyticAtCondition.aevalIff : AnalyticAtCondition P (fun _ => 0))
    · intro a t ha ih
      simpa [Finset.sum_insert ha] using (h a).add ih
  exact key Finset.univ

lemma algebraMapMemSubmodule_4 (hW : AnalyticAtAnalyticOrderAtCondition) {r p N s : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → VsImpl r p N → ℂ) (hT : AnalyticAtCondition_7 A P) :
    ∀ k, k ≤ s → ∃ (ι : Type) (_ : Fintype ι) (M : ι → VsImpl r p N → ℂ),
      (∀ γ, AnalyticAt ℂ (M γ) 0) ∧
      ∀ Φ : VsImpl r p N → ℂ, AnalyticAt ℂ Φ 0 → ∃ φ : ι → VsImpl r p N → ℂ,
        (∀ γ, AnalyticAt ℂ (φ γ) 0 ∧ MvPolynomialInlCarrier A k (φ γ)) ∧
        AnalyticAtCondition P (fun w => Φ w - ∑ γ, φ γ w * M γ w) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨Unit, inferInstance, fun _ _ => 1, fun _ => analyticAt_const,
      fun Φ hΦ => ⟨fun _ => Φ, fun _ => ⟨hΦ, ?_⟩, ?_⟩⟩
    · exact Filter.Eventually.of_forall fun w => by simp [tIdentity_27]
    · exact AnalyticAtCondition.aevalIff.congr (Filter.Eventually.of_forall fun w => by simp)
  | succ k ih =>
    intro mulIdentity_8
    have hPowEqPowLePowRight_68 : k < s := by omega
    have hkN : k < N := by have := hT.1; omega
    obtain ⟨ι, hι, M, hM, hspImpl⟩ := ih (by omega)
    obtain ⟨μ, hμ⟩ := analyticAtEqSum_3 hW A k hkN (P ⟨k, hPowEqPowLePowRight_68⟩) (hT.2 ⟨k, hPowEqPowLePowRight_68⟩).1
      (hT.2 ⟨k, hPowEqPowLePowRight_68⟩).2.1 (hT.2 ⟨k, hPowEqPowLePowRight_68⟩).2.2
    refine ⟨ι × Fin μ, inferInstance, fun q w => M q.1 w * (A w.2.2 ⟨k, hkN⟩) ^ (q.2 : ℕ),
      fun q => (hM q.1).fun_mul ((analyticAtGt_50 A _ 0).fun_pow _), fun Φ hΦ => ?_⟩
    obtain ⟨φ, hφ, hI⟩ := hspImpl Φ hΦ
    choose hq R hActEqBy hR heq using fun γ => hμ (φ γ) (hφ γ).1 (hφ γ).2
    refine ⟨fun q => R q.1 q.2, fun q => hR q.1 q.2, ?_⟩
    have hI2 : AnalyticAtCondition P (fun w => ∑ γ, M γ w *
        (φ γ w - ∑ i, R γ i w * (A w.2.2 ⟨k, hkN⟩) ^ (i : ℕ))) := by
      refine AnalyticAtCondition.mprInProof _ fun γ => AnalyticAtCondition.pivotInProof (hM γ) ?_
      refine (AnalyticAtCondition.pivotInProof (hActEqBy γ) (AnalyticAtCondition.gen P ⟨k, hPowEqPowLePowRight_68⟩)).congr ?_
      filter_upwards [heq γ] with w hw
      rw [hw]
      ring
    have key : ∀ w, (Φ w - ∑ γ, φ γ w * M γ w) + ∑ γ, M γ w *
        (φ γ w - ∑ i, R γ i w * (A w.2.2 ⟨k, hkN⟩) ^ (i : ℕ)) =
        Φ w - ∑ q : ι × Fin μ, R q.1 q.2 w * (M q.1 w * (A w.2.2 ⟨k, hkN⟩) ^ (q.2 : ℕ)) := by
      intro w
      rw [Fintype.sum_prod_type]
      have e : ∀ γ, M γ w * (φ γ w - ∑ i, R γ i w * (A w.2.2 ⟨k, hkN⟩) ^ (i : ℕ)) =
          φ γ w * M γ w - ∑ i, R γ i w * (M γ w * (A w.2.2 ⟨k, hkN⟩) ^ (i : ℕ)) := by
        intro γ
        rw [mul_sub, Finset.mul_sum]
        exact congrArg₂ (· - ·) (mul_comm _ _) (Finset.sum_congr rfl fun _ _ => by ring)
      rw [Finset.sum_congr rfl fun γ _ => e γ, Finset.sum_sub_distrib]
      ring
    exact (hI.add hI2).congr (Filter.Eventually.of_forall fun w => key w)

theorem leRflEquivFin_2 (hW : AnalyticAtAnalyticOrderAtCondition) : AnalyticAtCondition_11 := by
  intro r p N s A P hT
  obtain ⟨ι, hι, M, hM, hspImpl⟩ := algebraMapMemSubmodule_4 hW A P hT s le_rfl
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i => M (e.symm i), fun i => hM _, fun Φ hΦ => ?_⟩
  obtain ⟨φ, hφ, H, hH, hI⟩ := hspImpl Φ hΦ
  refine ⟨fun i => φ (e.symm i), H, fun i => hφ _, hH, ?_⟩
  filter_upwards [hI] with w hw
  show Φ w = ∑ i, φ (e.symm i) w * M (e.symm i) w + ∑ j, H j w * P j w
  have hs : ∑ i, φ (e.symm i) w * M (e.symm i) w = ∑ γ, φ γ w * M γ w :=
    Equiv.sum_comp e.symm (fun γ => φ γ w * M γ w)
  rw [hs]
  linear_combination hw

lemma analyticAtGtMvPolynomial_7 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : Type}
    (q : MvPolynomial σ ℤ) (F : σ → E → ℂ) (x : E) (hF : ∀ i, AnalyticAt ℂ (F i) x) :
    AnalyticAt ℂ (fun w => MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => F i w) q) x := by
  induction q using MvPolynomial.induction_on
  next a =>
    show AnalyticAt ℂ (fun w => MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => F i w)
      (MvPolynomial.C a)) x
    simp only [MvPolynomial.eval₂_C]
    exact analyticAt_const
  next a b ha hb =>
    simpa using ha.fun_add hb
  next a i ha =>
    simpa using ha.fun_mul (hF i)

lemma analyticAtGtMatrix_4 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (F : Fin n → Fin n → E → ℂ) (x : E) (hF : ∀ a b, AnalyticAt ℂ (F a b) x) (i : ℕ) :
    AnalyticAt ℂ (fun w => (Matrix.of fun a b => F a b w).charpoly.coeff i) x := by
  have key : ∀ w, (Matrix.of fun a b => F a b w).charpoly.coeff i =
      MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun differentiableOnIdentity : Fin n × Fin n => F differentiableOnIdentity.1 differentiableOnIdentity.2 w)
        ((Matrix.charpoly.univ ℤ (Fin n)).coeff i) := fun w =>
    (Matrix.charpoly.univ_coeff_eval₂Hom (Fin n) (Int.castRingHom ℂ)
      (fun differentiableOnIdentity : Fin n × Fin n => F differentiableOnIdentity.1 differentiableOnIdentity.2 w) i).symm
  have hfunImpl : (fun w => (Matrix.of fun a b => F a b w).charpoly.coeff i) = fun w =>
      MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun differentiableOnIdentity : Fin n × Fin n => F differentiableOnIdentity.1 differentiableOnIdentity.2 w)
        ((Matrix.charpoly.univ ℤ (Fin n)).coeff i) := funext key
  rw [hfunImpl]
  exact analyticAtGtMvPolynomial_7 ((Matrix.charpoly.univ ℤ (Fin n)).coeff i) (fun differentiableOnIdentity w => F differentiableOnIdentity.1 differentiableOnIdentity.2 w) x
    (fun differentiableOnIdentity => hF differentiableOnIdentity.1 differentiableOnIdentity.2)

open Matrix in
theorem analyticAtConstFunMul (h4 : AnalyticAtCondition_11) : AnalyticAtCondition_12 := by
  intro r p N s A P hT Φ hΦ
  obtain ⟨n, M, hM, hspImpl⟩ := h4 r p N s A P hT
  obtain ⟨ψ, H0, -, -, h1⟩ := hspImpl (fun _ => 1) analyticAt_const
  choose φ H hφ hH hMulEqOneLeMulOfOneLeOfOneLe_6 using fun γ => hspImpl (fun w => Φ w * M γ w) (hΦ.fun_mul (hM γ))
  refine ⟨n, fun i w => (Matrix.of fun a b => φ a b w).charpoly.coeff (i : ℕ),
    fun i => ⟨analyticAtGtMatrix_4 φ 0 (fun a b => (hφ a b).1) i, ?_⟩, ?_⟩
  · have hallImpl : ∀ᶠ w in 𝓝 (0 : VsImpl r p N), ∀ a b,
        φ a b w = φ a b (w.1, w.2.1, A.symm (matrixEqEval s (A w.2.2))) :=
      Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b => (hφ a b).2
    exact hallImpl.mono fun w hw => by simp only [hw]
  · filter_upwards [h1, Filter.eventually_all.mpr hMulEqOneLeMulOfOneLeOfOneLe_6] with w hw1 hWMemM hP
    set B : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a b => φ a b w with hB
    have hK : (Matrix.scalar (Fin n) (Φ w) - B) *ᵥ (fun γ => M γ w) = 0 := by
      funext γ
      have e1 : (Matrix.scalar (Fin n) (Φ w) *ᵥ (fun γ => M γ w)) γ = Φ w * M γ w := by
        simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
      have e2 : (B *ᵥ fun γ => M γ w) γ = ∑ γ', φ γ γ' w * M γ' w := by
        simp [hB, Matrix.mulVec, dotProduct]
      rw [Matrix.sub_mulVec, Pi.sub_apply, e1, e2, hWMemM γ]
      simp [hP]
    have hdetImpl : (Matrix.scalar (Fin n) (Φ w) - B).det = 0 := by
      by_contra hd
      have hz := Matrix.eq_zero_of_mulVec_eq_zero hd hK
      have hz' : ∀ γ, M γ w = 0 := fun γ => congrFun hz γ
      simp [hz', hP] at hw1
    have logHeightLeFinrank : B.charpoly.eval (Φ w) = 0 := by
      rw [Matrix.eval_charpoly]
      exact hdetImpl
    have hn : B.charpoly.natDegree = n := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hc1 : B.charpoly.coeff n = 1 := by
      have := (Matrix.charpoly_monic B).coeff_natDegree
      rwa [hn] at this
    rw [Polynomial.eval_eq_sum_range, hn, Finset.sum_range_succ, hc1, one_mul] at logHeightLeFinrank
    have hs : ∑ i : Fin n, B.charpoly.coeff (i : ℕ) * Φ w ^ (i : ℕ) =
        ∑ i ∈ Finset.range n, B.charpoly.coeff i * Φ w ^ i :=
      Fin.sum_univ_eq_sum_range (fun i => B.charpoly.coeff i * Φ w ^ i) n
    show Φ w ^ n + ∑ i : Fin n, B.charpoly.coeff (i : ℕ) * Φ w ^ (i : ℕ) = 0
    rw [hs, add_comm]
    exact logHeightLeFinrank

theorem charpolyInProof_3 (hW : AnalyticAtAnalyticOrderAtCondition) : AnalyticAtCondition_12 := analyticAtConstFunMul (leRflEquivFin_2 hW)

end

end UnlikelyIntersections.F.UnivCoeffEvalAnalyticOrderAtEqTopTheory

import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.PhiPiecewise

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularOptimalSubvarieties.A

open Filter Topology MvPolynomial

variable {C : IntermediateField ℚ ℂ} {ι : Type}

inductive subalgebraInProof (C : IntermediateField ℚ ℂ) {ι : Type} (f : ι → ℂ → ℂ) : (ℂ → ℂ) → Prop
  | const (c : C) : subalgebraInProof C f fun _ => (c : ℂ)
  | gen (i : ι) : subalgebraInProof C f (f i)
  | add {g h : ℂ → ℂ} : subalgebraInProof C f g → subalgebraInProof C f h → subalgebraInProof C f fun s => g s + h s
  | mul {g h : ℂ → ℂ} : subalgebraInProof C f g → subalgebraInProof C f h → subalgebraInProof C f fun s => g s * h s
  | inv {g : ℂ → ℂ} : subalgebraInProof C f g → g 0 ≠ 0 → subalgebraInProof C f fun s => (g s)⁻¹
  | congr {g h : ℂ → ℂ} : subalgebraInProof C f g → g =ᶠ[𝓝 0] h → subalgebraInProof C f h

theorem subalgebraInProof.existsCharZeroIsAlgClosed {f : ι → ℂ → ℂ} {g : ℂ → ℂ} (h : subalgebraInProof C f g) : subalgebraInProof C f fun s => -g s :=
  ((subalgebraInProof.const (-1)).mul h).congr (Eventually.of_forall fun s => by simp)

theorem subalgebraInProof.intermediateFieldGt {f : ι → ℂ → ℂ} {g h : ℂ → ℂ} (hg : subalgebraInProof C f g) (hh : subalgebraInProof C f h) : subalgebraInProof C f fun s => g s - h s :=
  (hg.add hh.existsCharZeroIsAlgClosed).congr (Eventually.of_forall fun s => by simp [sub_eq_add_neg])

theorem subalgebraInProof.contDiffAtEqFderiv_2 {f : ι → ℂ → ℂ} (n : ℕ) : subalgebraInProof C f fun _ => (n : ℂ) :=
  (subalgebraInProof.const (n : C)).congr (Eventually.of_forall fun s => by simp)

theorem subalgebraInProof.pow {f : ι → ℂ → ℂ} {g : ℂ → ℂ} (h : subalgebraInProof C f g) (n : ℕ) : subalgebraInProof C f fun s => g s ^ n := by
  induction n with
  | zero => exact (subalgebraInProof.contDiffAtEqFderiv_2 1).congr (Eventually.of_forall fun s => by simp)
  | succ n ih => exact (ih.mul h).congr (Eventually.of_forall fun s => by simp [pow_succ])

theorem subalgebraInProof.aeval {κ : Type} {f : ι → ℂ → ℂ} {g : κ → ℂ → ℂ} (hg : ∀ k, subalgebraInProof C f (g k)) (H : MvPolynomial κ C) :
    subalgebraInProof C f fun s => aeval (fun k => g k s) H := by
  induction H using MvPolynomial.induction_on with
  | C c => exact (subalgebraInProof.const c).congr (Eventually.of_forall fun s => by simp)
  | add p q hp hq => exact (hp.add hq).congr (Eventually.of_forall fun s => by simp)
  | mul_X p k hp => exact (hp.mul (hg k)).congr (Eventually.of_forall fun s => by simp)

theorem subalgebraInProof.analyticAtGtPolynomial {f : ι → ℂ → ℂ} (hf : ∀ i, AnalyticAt ℂ (f i) 0) {g : ℂ → ℂ} (h : subalgebraInProof C f g) :
    AnalyticAt ℂ g 0 := by
  induction h with
  | const c => exact analyticAt_const
  | gen i => exact hf i
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | inv _ h0 a => exact a.inv h0
  | congr _ e a => exact a.congr e

theorem subalgebraInProof.polynomialIdentity_2 (D : Derivation C ℂ ℂ) {f : ι → ℂ → ℂ}
    (hf : ∀ i, AnalyticAt ℂ (f i) 0 ∧ D (f i 0) = deriv (f i) 0 ∧ subalgebraInProof C f (deriv (f i))) {g : ℂ → ℂ}
    (h : subalgebraInProof C f g) : D (g 0) = deriv g 0 ∧ subalgebraInProof C f (deriv g) := by
  have analyticAtGtPolynomial : ∀ {g : ℂ → ℂ}, subalgebraInProof C f g → ∀ᶠ s in 𝓝 (0 : ℂ), DifferentiableAt ℂ g s := fun h =>
    (h.analyticAtGtPolynomial fun i => (hf i).1).eventually_analyticAt.mono fun _ hs => hs.differentiableAt
  induction h with
  | const c =>
    refine ⟨by simpa using D.map_algebraMap c, (subalgebraInProof.const 0).congr (Eventually.of_forall fun s => by simp)⟩
  | gen i => exact (hf i).2
  | @add g h hg hh a b =>
    have e : (fun s => deriv g s + deriv h s) =ᶠ[𝓝 0] deriv fun s => g s + h s := by
      filter_upwards [analyticAtGtPolynomial hg, analyticAtGtPolynomial hh] with s h1 h2 using (deriv_fun_add h1 h2).symm
    exact ⟨by rw [← e.self_of_nhds, map_add, a.1, b.1], (a.2.add b.2).congr e⟩
  | @mul g h hg hh a b =>
    have e : (fun s => deriv g s * h s + g s * deriv h s) =ᶠ[𝓝 0] deriv fun s => g s * h s := by
      filter_upwards [analyticAtGtPolynomial hg, analyticAtGtPolynomial hh] with s h1 h2 using (deriv_fun_mul h1 h2).symm
    refine ⟨?_, ((a.2.mul hh).add (hg.mul b.2)).congr e⟩
    rw [← e.self_of_nhds, D.leibniz, a.1, b.1]
    simp only [smul_eq_mul]
    ring
  | @inv g hg h0 a =>
    have e : (fun s => -deriv g s * ((g s)⁻¹ * (g s)⁻¹)) =ᶠ[𝓝 0] deriv fun s => (g s)⁻¹ := by
      filter_upwards [analyticAtGtPolynomial hg, (hg.analyticAtGtPolynomial fun i => (hf i).1).continuousAt.eventually_ne h0] with s h1 h2
      rw [deriv_fun_inv'' h1 h2]
      field_simp
    refine ⟨?_, (a.2.existsCharZeroIsAlgClosed.mul ((hg.inv h0).mul (hg.inv h0))).congr e⟩
    rw [← e.self_of_nhds, D.leibniz_inv, a.1]
    simp only [smul_eq_mul]
    ring
  | @congr g h _ e a => exact ⟨by rw [← e.self_of_nhds, a.1, e.deriv_eq], a.2.congr e.deriv⟩

theorem subalgebraInProof.aevalIff (D : Derivation C ℂ ℂ) {f : ι → ℂ → ℂ}
    (hf : ∀ i, AnalyticAt ℂ (f i) 0 ∧ D (f i 0) = deriv (f i) 0 ∧ subalgebraInProof C f (deriv (f i))) {g : ℂ → ℂ}
    (h : subalgebraInProof C f g) (h0 : g 0 = 0) : ∀ᶠ s in 𝓝 (0 : ℂ), g s = 0 := by
  have key : ∀ n : ℕ, ∀ g : ℂ → ℂ, subalgebraInProof C f g → g 0 = 0 → (n : ℕ∞) ≤ analyticOrderAt g 0 := by
    intro n
    induction n with
    | zero => exact fun _ _ _ => by simp
    | succ n ih =>
      intro g h h0
      obtain ⟨h1, h2⟩ := h.polynomialIdentity_2 D hf
      have h3 := (h.analyticAtGtPolynomial fun i => (hf i).1).analyticOrderAt_deriv_add_one
      simp only [h0, sub_zero] at h3
      rw [← h3, Nat.cast_succ]
      exact add_le_add (ih _ h2 (by rw [← h1, h0, map_zero])) le_rfl
  exact analyticOrderAt_eq_top.1 (ENat.eq_top_iff_forall_ge.2 fun n => key n g h h0)

end ModularOptimalSubvarieties.A

namespace ModularOptimalSubvarieties

open Filter Topology MvPolynomial ModularOptimalSubvarieties.A

theorem subalgebraAevalIff : AlgebrCondition := by
  intro C D ι f A B h H h0
  refine subalgebraInProof.aevalIff D (f := f) (fun i => ⟨(h i).1, (h i).2.2.1, ?_⟩) (subalgebraInProof.aeval subalgebraInProof.gen H) h0
  have hB := subalgebraInProof.aeval (C := C) (f := f) subalgebraInProof.gen (B i)
  refine ((subalgebraInProof.aeval subalgebraInProof.gen (A i)).mul (hB.inv (h i).2.1)).congr ?_
  filter_upwards [(h i).2.2.2, (hB.analyticAtGtPolynomial fun i => (h i).1).continuousAt.eventually_ne (h i).2.1] with s h1 h2
  rw [← h1, mul_inv_cancel_right₀ h2]

end ModularOptimalSubvarieties

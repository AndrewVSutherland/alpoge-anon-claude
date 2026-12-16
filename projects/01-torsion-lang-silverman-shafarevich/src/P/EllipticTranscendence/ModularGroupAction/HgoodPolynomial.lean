import Mathlib
import P.EllipticTranscendence.ModularGroupAction.OverLinearEquiv
import P.EllipticTranscendence.ModularGroupAction.AddIdentityDerivation
import P.EllipticTranscendence.ModularGroupAction.ArithmeticActionIdentity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.I.DerivationCMkDerivationXTheory

open MvPolynomial Filter Topology
open scoped MatrixGroups

noncomputable section

theorem detIdentity_20 (g : SL(2, ℤ)) :
    (g 0 0 : ℂ) * (g 1 1 : ℂ) - (g 0 1 : ℂ) * (g 1 0 : ℂ) = 1 := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  exact_mod_cast h

theorem addNeZero_6 (g : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) :
    (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := by
  intro h
  have himImpl : ((g 1 0 : ℤ) : ℝ) * z.im = 0 := by
    have h2 := congrArg Complex.im h
    simpa using h2
  have hc : (g 1 0 : ℂ) = 0 := by
    rcases mul_eq_zero.1 himImpl with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 hz.ne'
  have hd : (g 1 1 : ℂ) = 0 := by
    rw [hc, zero_mul, zero_add] at h
    exact h
  have h3 := detIdentity_20 g
  rw [hc, hd] at h3
  simp at h3

theorem differentiableOnGtMvPolynomial {n : ℕ} {S0 : Finset (Fin n)} (Q : MvPolynomial S0 ℂ) :
    Differentiable ℂ (fun z : Fin n → ℂ => eval (fun k : S0 => z k) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have hfunImpl : (fun z : Fin n → ℂ => eval (fun k : S0 => z k) (p + q)) =
        fun z => eval (fun k : S0 => z k) p + eval (fun k : S0 => z k) q := by
      funext z; simp
    rw [hfunImpl]
    exact hp.add hq
  | mul_X p k hp =>
    have hfunImpl : (fun z : Fin n → ℂ => eval (fun k : S0 => z k) (p * X k)) =
        fun z => eval (fun k : S0 => z k) p * z k := by
      funext z; simp
    rw [hfunImpl]
    exact hp.mul (differentiable_apply (k : Fin n))

theorem valuationConditionPolynomial {n : ℕ} {α0 : JInvariantUnlikelyIntersections.cardCharZero n} {α : ℂ → Fin n → ℂ} (hg : JInvariantUnlikelyIntersections.I.ValuationCondition α0 α)
    {S0 : Finset (Fin n)} (Q : MvPolynomial S0 ℂ) :
    (∀ u ∈ JInvariantUnlikelyIntersections.HsInProof, eval (fun k : S0 => α u k) Q = 0) ↔ Q ∈ JInvariantUnlikelyIntersections.I.mvPolynomialInProof_205 α0 S0 :=
  hg _ (differentiableOnGtMvPolynomial Q).differentiableOn

theorem logDetNeEval {σ : Type} (Nf logDet : σ → Polynomial ℂ) (Q : MvPolynomial σ ℂ) :
    ∃ P E : Polynomial ℂ, ∀ s : ℂ, (∀ k, (logDet k).eval s ≠ 0) →
      E.eval s ≠ 0 ∧ eval (fun k => (Nf k).eval s / (logDet k).eval s) Q * E.eval s = P.eval s := by
  induction Q using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a, 1, fun s _ => ⟨by simp, by simp⟩⟩
  | add p q hp hq =>
    obtain ⟨colIdentityMemValuationSubring, E1Impl, h1⟩ := hp
    obtain ⟨BinaryPolynomialImpl, E2, h2⟩ := hq
    refine ⟨colIdentityMemValuationSubring * E2 + BinaryPolynomialImpl * E1Impl, E1Impl * E2, fun s hs => ?_⟩
    obtain ⟨e1, f1⟩ := h1 s hs
    obtain ⟨e2, f2⟩ := h2 s hs
    refine ⟨by simp [e1, e2], ?_⟩
    simp only [map_add, Polynomial.eval_add, Polynomial.eval_mul, ← f1, ← f2]
    ring
  | mul_X p k hp =>
    obtain ⟨P, E, h⟩ := hp
    refine ⟨P * Nf k, E * logDet k, fun s hs => ?_⟩
    obtain ⟨e, f⟩ := h s hs
    refine ⟨by simp [e, hs k], ?_⟩
    simp only [map_mul, eval_X, Polynomial.eval_mul, ← f]
    field_simp
    rw [mul_div_assoc, div_self (hs k), mul_one]

theorem hasDerivAtGtEval_4 {σ : Type} (w : σ → MvPolynomial σ ℂ) (x : ℂ → σ → ℂ) (v : σ → ℂ)
    (s0 : ℂ) (hx : ∀ k, HasDerivAt (fun s => x s k) (v k) s0)
    (hw : ∀ k, eval (x s0) (w k) = v k) (Q : MvPolynomial σ ℂ) :
    HasDerivAt (fun s => eval (x s) Q) (eval (x s0) (MvPolynomial.mkDerivation ℂ w Q)) s0 := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa [MvPolynomial.derivation_C] using hasDerivAt_const s0 a
  | add p q hp hq =>
    have hfunImpl : (fun s => eval (x s) (p + q)) = fun s => eval (x s) p + eval (x s) q := by
      funext s; simp
    rw [hfunImpl]
    exact (hp.add hq).congr_deriv (by simp [map_add])
  | mul_X p k hp =>
    have hfunImpl : (fun s => eval (x s) (p * X k)) = fun s => eval (x s) p * x s k := by
      funext s; simp
    rw [hfunImpl]
    refine (hp.mul (hx k)).congr_deriv ?_
    rw [Derivation.leibniz, MvPolynomial.mkDerivation_X]
    simp only [map_mul, eval_X, smul_eq_mul, map_add, hw k]
    ring

theorem addIdentity_823 {n : ℕ} (P : JInvariantUnlikelyIntersections.cardCharZero n) (u : ℂ) (k : Fin n) (m : ℕ) :
    P.β (u + m) k = P.β u k + (m : ℂ) * (P.e k : ℂ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := JInvariantUnlikelyIntersections.cardCharZero.addIdentity_289 P (u + m) k
    push_cast
    rw [← add_assoc, h, ih]
    ring

end

end JInvariantUnlikelyIntersections.I.DerivationCMkDerivationXTheory

namespace JInvariantUnlikelyIntersections.I

open MvPolynomial Filter Topology
open scoped MatrixGroups

theorem hgoodPolynomial : JInvariantUnlikelyIntersections.I.IndepConditionOverCondition_2 := by
  intro n X γ P hgood_7 hgood Q hQ
  have hQa := (DerivationCMkDerivationXTheory.valuationConditionPolynomial hgood Q).2 hQ
  apply (DerivationCMkDerivationXTheory.valuationConditionPolynomial hgood _).1
  intro u hu
  have hCongrDeriv : ∀ k : Fin n, 0 < (P.β u k).im := fun k => JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.ltOfLtOfLeMem P hu k
  let Nf : X.S0 → Polynomial ℂ := fun k => Polynomial.C ((γ k 0 0 : ℤ) : ℂ) *
    (Polynomial.C (P.β u k) + Polynomial.X * Polynomial.C (P.e k : ℂ)) + Polynomial.C ((γ k 0 1 : ℤ) : ℂ)
  let logDet : X.S0 → Polynomial ℂ := fun k => Polynomial.C ((γ k 1 0 : ℤ) : ℂ) *
    (Polynomial.C (P.β u k) + Polynomial.X * Polynomial.C (P.e k : ℂ)) + Polynomial.C ((γ k 1 1 : ℤ) : ℂ)
  have hN : ∀ k s, (Nf k).eval s = (γ k 0 0 : ℂ) * (P.β u k + s * (P.e k : ℂ)) + (γ k 0 1 : ℂ) := by
    intro k s; simp [Nf]
  have hD : ∀ k s, (logDet k).eval s = (γ k 1 0 : ℂ) * (P.β u k + s * (P.e k : ℂ)) + (γ k 1 1 : ℂ) := by
    intro k s; simp [logDet]
  have hDne : ∀ (m : ℕ) k, (logDet k).eval (m : ℂ) ≠ 0 := by
    intro m k
    rw [hD]
    apply DerivationCMkDerivationXTheory.addNeZero_6
    simpa using hCongrDeriv k
  obtain ⟨PpImpl, E, hpreimageSub⟩ := DerivationCMkDerivationXTheory.logDetNeEval Nf logDet Q
  have hSubringGtMvPolynomial : ∀ m : ℕ, PpImpl.eval (m : ℂ) = 0 := by
    intro m
    have hum : u + m ∈ JInvariantUnlikelyIntersections.HsInProof := by
      have hu' : 0 < u.im := hu
      show 0 < (u + m).im
      simpa using hu'
    have h0 := hQa (u + m) hum
    obtain ⟨_, h1⟩ := hpreimageSub m (hDne m)
    rw [← h1]
    have hfunImpl : (fun k : X.S0 => (Nf k).eval (m : ℂ) / (logDet k).eval (m : ℂ)) =
        fun k : X.S0 => JInvariantUnlikelyIntersections.I.arithmeticActionInProof_3 γ P (u + m) k := by
      funext k
      simp only [JInvariantUnlikelyIntersections.I.arithmeticActionInProof_3, JInvariantUnlikelyIntersections.arithmeticActionImpl, JInvariantUnlikelyIntersections.algebraMapInProof_7, DerivationCMkDerivationXTheory.addIdentity_823, hN, hD]
    rw [hfunImpl, h0, zero_mul]
  have hP0 : PpImpl = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (m : ℂ)) Nat.cast_injective
    intro m
    exact hSubringGtMvPolynomial m
  have logHeightLeFinrank : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ k, (logDet k).eval s ≠ 0 := by
    rw [Filter.eventually_all]
    intro k
    exact (Polynomial.continuous (logDet k)).continuousAt.eventually_ne (by simpa using hDne 0 k)
  let x : ℂ → X.S0 → ℂ := fun s k => (Nf k).eval s / (logDet k).eval s
  have rEqZero : (fun s => eval (x s) Q) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
    filter_upwards [logHeightLeFinrank] with s hs
    obtain ⟨hE, h1⟩ := hpreimageSub s hs
    rw [hP0, Polynomial.eval_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_right hE
  let v : X.S0 → ℂ := fun k => (P.e k : ℂ) / ((γ k 1 0 : ℂ) * P.β u k + (γ k 1 1 : ℂ)) ^ 2
  have hx : ∀ k, HasDerivAt (fun s => x s k) (v k) 0 := by
    intro k
    have hD0 := hDne 0 k
    have h := (Polynomial.hasDerivAt (Nf k) 0).div (Polynomial.hasDerivAt (logDet k) 0) (by simpa using hD0)
    refine h.congr_deriv ?_
    have hdetImpl := DerivationCMkDerivationXTheory.detIdentity_20 (γ k)
    rw [hD] at hD0
    simp only [Nat.cast_zero, zero_mul, add_zero] at hD0
    simp only [v, Nf, logDet, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      Polynomial.derivative_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_zero, zero_mul, add_zero, zero_add, one_mul]
    field_simp
    linear_combination (P.e k : ℂ) * hdetImpl
  have hw : ∀ k, eval (x 0) (JInvariantUnlikelyIntersections.I.mvPolynomialInProof_282 (JInvariantUnlikelyIntersections.I.overInProof_3 γ P X.S0 k) k) = v k := by
    intro k
    have hD0 := hDne 0 k
    have hdetImpl := DerivationCMkDerivationXTheory.detIdentity_20 (γ k)
    rw [hD] at hD0
    simp only [Nat.cast_zero, zero_mul, add_zero] at hD0
    simp only [x, v, hN, hD, JInvariantUnlikelyIntersections.I.mvPolynomialInProof_282, JInvariantUnlikelyIntersections.I.overInProof_3, JInvariantUnlikelyIntersections.I.sNeMass, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, eval_add, eval_mul, eval_C, eval_X, eval_pow, zero_mul, add_zero]
    push_cast
    field_simp
    linear_combination (P.e k : ℂ) * ((γ k 0 0 : ℂ) * (γ k 1 1 : ℂ) - (γ k 0 1 : ℂ) * (γ k 1 0 : ℂ) + 1) * hdetImpl
  have hderImpl := DerivationCMkDerivationXTheory.hasDerivAtGtEval_4 _ x v 0 hx hw Q
  have h00Impl : HasDerivAt (fun s => eval (x s) Q) 0 0 :=
    (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq rEqZero
  have hvalImpl := hderImpl.unique h00Impl
  have hx0 : x 0 = fun k : X.S0 => JInvariantUnlikelyIntersections.I.arithmeticActionInProof_3 γ P u k := by
    funext k
    simp [x, hN, hD, JInvariantUnlikelyIntersections.I.arithmeticActionInProof_3, JInvariantUnlikelyIntersections.arithmeticActionImpl, JInvariantUnlikelyIntersections.algebraMapInProof_7]
  rw [hx0] at hvalImpl
  exact hvalImpl

end JInvariantUnlikelyIntersections.I

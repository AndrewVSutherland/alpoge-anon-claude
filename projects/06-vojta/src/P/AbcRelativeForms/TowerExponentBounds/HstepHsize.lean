import P.AbcRelativeForms.TowerExponentBounds.TowerFactorialCondition
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

noncomputable section
namespace Arithmetic.RelativeForm
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)
open AbcStatement (ht)

namespace LangCondition_7
variable {k γ ι : Type} [Field k]

theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : Bounded g P) : Bounded g' P :=
  (boundedDegree_2 σ σ g g' P P).1 hg hP

theorem boundedDegreeMvPolynomial {σ : Type} (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ 0 0 0 0).2.2.1 i

theorem boundedDegreeRename {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (f : σ → τ) :
    Bounded g (rename f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := boundedDegree_2 σ τ g 0 P 0
  exact h hP f

theorem optionEquivLeftInProof {σ : Type} {g : ℕ} {R : MvPolynomial (Option σ) ℤ} (hR : Bounded g R) :
    NatDegreeBoundedDegreeCondition g (optionEquivLeft ℤ σ R) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := boundedDegree_2 σ σ g 0 0 0
  exact h R hR

theorem aevalIdentity_15 (c : γ → k) (y : ι → k) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval y (subst c f) = aeval (Sum.elim c y) f := by
  induction f using MvPolynomial.induction_on with
  | C n => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases i with j | j <;> simp

theorem optionEquivLeftEqAeval_4 (c : γ → k) (y : k) (Q : MvPolynomial (Option γ) ℤ) :
    (optionEquivLeft ℤ γ Q).eval₂ (aeval c).toRingHom y = aeval (fun o => o.elim y c) Q := by
  induction Q using MvPolynomial.induction_on with
  | C n => rw [optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, aeval_C]
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    rcases o with _ | j <;> simp

theorem valueNonneg_2 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem oneLeHeight [NumberField k] [Fintype γ] (c : γ → k) : 1 ≤ heightImpl c := by
  unfold heightImpl
  have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => valueNonneg_2 (c j)
  linarith

theorem nLeAdd {b : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition b G) (n : ℕ) : n ≤ G n ∧ b * (n + 1) < G n := by
  have hpowImpl : (b + n + 2) ^ 2 ≤ arithmeticInProof b n :=
    Nat.pow_le_pow_right (by omega) ((by norm_num : 2 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
  have hsq : n ≤ (b + n + 2) ^ 2 := (by omega : n ≤ b + n + 2).trans (Nat.le_self_pow two_ne_zero _)
  have hlt : b * (n + 1) < (b + n + 2) ^ 2 := by nlinarith
  exact ⟨hsq.trans (hpowImpl.trans (hG.2 n)), hlt.trans_le (hpowImpl.trans (hG.2 n))⟩

theorem bLePow {b : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition b G) (n m : ℕ) : m ≤ G^[n] m := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (nLeAdd hG _).1

theorem heightLogHeight [NumberField k] {b : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition b G) (oneLeExpExp : LangImpl.NumberFieldPolynomialCondition G)
    (hparImpl : CharZeroMvPolynomialCondition_4 b G) {d g : ℕ} {𝓛 : IsAlgClosedCharZeroCondition_2 (Fin d) 0} {c : 𝓛.γ → k} {a : Fin d → k} (hd : d ≤ b)
    (hsize : 𝓛.CardNatAbsCondition g) (hst : LamAevalCondition 𝓛 c a) (hs : 𝓛.s = 0) (l : Fin d) :
    ht (a l) ≤ G (G (G g)) * heightImpl c := by
  have hg : 1 ≤ G g := by
    have hpos : 0 < arithmeticInProof b g := by unfold arithmeticInProof; positivity
    exact hpos.trans_le (hG.2 g)
  set T := Finset.univ.map 𝓛.e
  have hT : ∀ t : T, False := fun t => by
    obtain ⟨j, -, -⟩ := Finset.mem_map.1 t.2
    exact absurd j.2 (by omega)
  obtain ⟨P, hPb, hP0, hPx⟩ := hparImpl (G g) k k 𝓛.γ (Fin d) c T 𝓛.R (X (.inr l)) a
    (by simp; omega)
    (fun i => boundedDegree (nLeAdd hG g).1 (hsize.2.1 i))
    (boundedDegree hg (boundedDegreeMvPolynomial _)) hst
  set e : 𝓛.γ ⊕ Option T → Option 𝓛.γ := Sum.elim some fun _ => none
  have hunique : ∀ f : Option T → k, f = fun _ => f none := by
    intro f; funext o; rcases o with _ | t
    · rfl
    · exact (hT t).elim
  have heval : ∀ y, (optionEquivLeft ℤ 𝓛.γ (rename e P)).eval₂ (aeval c).toRingHom y =
      aeval (Sum.elim c fun _ => y) P := by
    intro y
    have hcomp : (fun o => o.elim y c) ∘ e = Sum.elim c fun _ => y := by
      funext o; rcases o with j | o <;> rfl
    rw [optionEquivLeftEqAeval_4, aeval_rename, hcomp]
  have hsub : ∀ f : Option T → k, aeval f (subst c P) = aeval (Sum.elim c fun _ => f none) P := by
    intro f; rw [aevalIdentity_15]; conv_lhs => rw [hunique f]
  have hbound := oneLeExpExp (G (G g)) k 𝓛.γ c (a l) _ (optionEquivLeftInProof (boundedDegreeRename hPb e))
    (by
      by_contra hallImpl
      push Not at hallImpl
      apply hP0
      refine MvPolynomial.funext fun f => ?_
      show aeval f (subst c P) = aeval f 0
      rw [map_zero, hsub, ← heval, Polynomial.eval₂_eq_sum_range]
      simp [hallImpl])
    (by rw [heval]; rw [hsub] at hPx; simpa [subst] using hPx)
  simpa [heightImpl] using hbound

end LangCondition_7

open LangCondition_7 in
theorem hstepHsize_2 : LangCondition_7 := by
  intro b G G' hstepImpl oneLeExpExp hparImpl k _ _ d g 𝓛 c a hd hsize hst hs
  have hG := hstepImpl.1
  set N := G (G (G g))
  have hH := oneLeHeight c
  have hcoord : ∑ l, ht (a l) ≤ d * (N * heightImpl c) := by
    calc ∑ l, ht (a l) ≤ ∑ _l : Fin d, N * heightImpl c :=
          Finset.sum_le_sum fun l _ => heightLogHeight hG oneLeExpExp hparImpl hd hsize hst hs l
      _ = d * (N * heightImpl c) := by simp [Finset.sum_const]
  have hconst : d * (N + 1) < G' g := by
    have h1 : d * (N + 1) < G N := ((Nat.mul_le_mul_right _ hd).trans_lt (nLeAdd hG N).2)
    have h4 : G N = G^[4] g := by simp only [N, Function.iterate_succ_apply', Function.iterate_zero_apply]
    have h9Impl : G^[4] g ≤ G^[9] g := by
      rw [show 9 = 5 + 4 from rfl, Function.iterate_add_apply]
      exact bLePow hG 5 _
    exact h1.trans_le ((h4 ▸ h9Impl).trans (hstepImpl.2 g))
  have hAddEqHconst : ((d * (N + 1) : ℕ) : ℝ) < G' g := by exact_mod_cast hconst
  have hpos : (0 : ℝ) < heightImpl c := by linarith
  calc ∑ l, ht (a l) + d ≤ d * (N * heightImpl c) + d * heightImpl c := by
        gcongr
        nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    _ = ((d * (N + 1) : ℕ) : ℝ) * heightImpl c := by push_cast; ring
    _ < G' g * heightImpl c := mul_lt_mul_of_pos_right hAddEqHconst hpos

end Arithmetic.RelativeForm

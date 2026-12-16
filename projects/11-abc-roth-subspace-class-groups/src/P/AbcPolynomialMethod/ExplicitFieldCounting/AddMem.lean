import P.AbcPolynomialMethod.ExplicitFieldCounting.BirationalData2
import P.AbcPolynomialMethod.ExplicitFieldCounting.ComputableIterate

section

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds
open Arithmetic Arithmetic.V Arithmetic.V.PadicNormVectorTheory
namespace AbsoluteValueDualNumberTheory
open Arithmetic.V.PadicNormVectorTheory.AbsoluteValueDualNumberTheory
namespace LiftExplicitBoundsCondition
open MvPolynomial TrivSqZeroExt Arithmetic.V.EffectiveForm
open Fintype (card)

variable {F : Type} [Field F] {w : AbsoluteValue F ℝ} {B : ℕ} {θ : ℝ}

theorem aevalEqOptionEquivLeft_3 {A ι : Type} [CommRing A] {_ : Algebra ℤ A} (y : ι → A)
    (f : MvPolynomial ι ℤ) :
    aeval y f = eval₂ (Int.castRingHom A) y f := by
  rw [aeval_def, Subsingleton.elim (algebraMap ℤ A) (Int.castRingHom A)]

theorem xLePow_59 (h : AbsoluteValueDualNumberTheory.lamInProof w B θ) {k : ℕ} {x y : ℝ} (hxy : θ ^ k * x ≤ y) :
    x ≤ θ⁻¹ ^ k * y := by
  rw [inv_pow, le_inv_mul_iff₀ (pow_pos h.pos k)]
  exact hxy

theorem infinitePlaceLeLogHeight (h : AbsoluteValueDualNumberTheory.lamInProof w B θ) {ι : Type} {s : Finset ι} {a : ι → F} {x : ℝ}
    (hs : s.card ≤ B) (hx : 0 ≤ x)
    (ha : ∀ i ∈ s, w (a i) ≤ x) : w (∑ i ∈ s, a i) ≤ θ⁻¹ * x := by
  rw [le_inv_mul_iff₀ h.pos]
  exact h.sum ι s a x hs hx ha

theorem valuationLeOne_22 (h : AbsoluteValueDualNumberTheory.lamInProof w B θ) {n : ℕ} (hn : n ≤ B) : w n ≤ θ⁻¹ := by
  have := infinitePlaceLeLogHeight h (s := Finset.range n) (a := fun _ => (1 : F)) (x := 1)
      (by simpa using hn) zero_le_one
    fun _ _ => by simp
  simpa using this

theorem add_memInProof (h : AbsoluteValueDualNumberTheory.lamInProof w B θ) (hB : 2 ≤ B) {a b : F} {x : ℝ} (ha : w a ≤ x) (hb : w b ≤ x) :
    w (a + b) ≤ θ⁻¹ * x := by
  have := infinitePlaceLeLogHeight h (s := Finset.univ) (a := fun i : Bool => if i then a else b) (x := x)
      (by simpa using hB)
    ((w.nonneg a).trans ha) fun i _ => by cases i <;> simpa
  simpa using this

theorem equivEqZero (vector : AbsoluteValueDualNumberTheory.AbsoluteValueLamCondition) {S P : Type} [Fintype S] [DecidableEq S] [Fintype P]
    (h : AbsoluteValueDualNumberTheory.lamInProof w B θ) {j : ℕ}
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (u : S → P → F) (u' : P → F) (s₀ : S) (hS : card S + 2 ≤ B)
        (hS' : card S ^ 2 ≤ B)
    (hP : card P ≤ B) (hu : ∀ p, w (u s₀ p) ≤ 1)
        (hsep : ∀ s, s ≠ s₀ → ∃ p, θ ^ j ≤ w (u s p - u s₀ p))
    (hQ : ∀ (t : P → ℕ) (M : S → ℝ),
        (∀ s, w (∑ p, t p * u s₀ p) ≤ M s ∧ ∀ p, w (t p * u s p) ≤ M s) →
      θ ^ 2 * (w (∑ p, t p * u' p) * ∏ s ∈ Finset.univ.erase s₀, w (∑ p, t p * (u s p - u s₀ p)))
          ≤ Λ * ∏ s, M s)
    (p : P) : θ ^ (4 + 3 * card S + (2 + j + 3 * card S) * card S) * w (u' p) ≤ Λ := by
  obtain ⟨t, ht, good⟩ := vector F S P w B θ
      (fun s p => if s = s₀ then u' p else u s p - u s₀ p) h hS
  generalize 3 * card S = k at good ⊢
  have hθ := h.pos
  have hκ : 1 ≤ θ⁻¹ := (one_le_inv₀ hθ).2 h.le_one
  have hInfinitePlaceNonneg : 0 ≤ θ⁻¹ := zero_le_one.trans hκ
  set L : S → ℝ := fun s => w (∑ p, t p * (u s p - u s₀ p)) with hL
  have hgood : ∀ s, s ≠ s₀ → ∀ p, θ ^ k * w (u s p - u s₀ p) ≤ L s := fun s hs p => by
    simpa only [if_neg hs] using good s p
  have honeImpl : ∀ s, s ≠ s₀ → 1 ≤ θ⁻¹ ^ (j + k) * L s := fun s hs => by
    obtain ⟨p, hp⟩ := hsep s hs
    refine xLePow_59 h (le_trans ?_ (hgood s hs p))
    rw [mul_one, pow_add, mul_comm]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  have hpos : ∀ s, s ≠ s₀ → 0 < L s := fun s hs =>
    pos_of_mul_pos_left (a := L s) (b := θ⁻¹ ^ (j + k)) (by linarith [honeImpl s hs]) (by positivity)
  have htwImpl : ∀ p, w (t p) ≤ θ⁻¹ := fun p => valuationLeOne_22 h ((ht p).trans hS')
  have htermImpl : ∀ p, w (t p * u s₀ p) ≤ θ⁻¹ := fun p => by
    rw [map_mul]
    exact (mul_le_mul (htwImpl p) (hu p) (w.nonneg _) hInfinitePlaceNonneg).trans (mul_one _).le
  have hsum : w (∑ p, t p * u s₀ p) ≤ θ⁻¹ ^ 2 :=
    (infinitePlaceLeLogHeight h (by simpa using hP) hInfinitePlaceNonneg fun p _ => htermImpl p).trans (sq _).ge
  have key := hQ t (fun s => if s = s₀ then θ⁻¹ ^ 2 else θ⁻¹ ^ (2 + j + k) * L s) fun s => by
    by_cases hs : s = s₀
    · subst hs
      simp only [if_true]
      exact ⟨hsum, fun p => (htermImpl p).trans (by nlinarith)⟩
    · simp only [if_neg hs]
      have e : θ⁻¹ ^ (2 + j + k) * L s = θ⁻¹ * (θ⁻¹ * (θ⁻¹ ^ (j + k) * L s)) := by ring
      refine ⟨hsum.trans ?_, fun p => ?_⟩
      · rw [e, ← mul_assoc, ← sq]
        exact le_mul_of_one_le_right (by positivity) (honeImpl s hs)
      · have h₁ : w (u s p - u s₀ p) ≤ θ⁻¹ ^ (j + k) * L s :=
          (xLePow_59 h (hgood s hs p)).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hκ (Nat.le_add_left k j)) (hpos s hs).le)
        have h₂ := add_memInProof h (by omega) h₁ ((hu p).trans (honeImpl s hs))
        rw [sub_add_cancel] at h₂
        rw [e, map_mul]
        exact mul_le_mul (htwImpl p) h₂ (w.nonneg _) hInfinitePlaceNonneg
  have hprodImpl : 0 < ∏ s ∈ Finset.univ.erase s₀, L s :=
      Finset.prod_pos fun s hs => hpos s (Finset.ne_of_mem_erase hs)
  have hM : (∏ s, if s = s₀ then θ⁻¹ ^ 2 else θ⁻¹ ^ (2 + j + k) * L s) ≤
      θ⁻¹ ^ (2 + (2 + j + k) * card S) * ∏ s ∈ Finset.univ.erase s₀, L s := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s₀), if_pos rfl,
      Finset.prod_congr rfl fun s hs => if_neg (Finset.ne_of_mem_erase hs), Finset.prod_mul_distrib,
      Finset.prod_const, ← pow_mul, ← mul_assoc, ← pow_add]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hκ ?_) hprodImpl.le
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Finset.card_le_univ _)) 2
  have h₃ : θ ^ 2 * w (∑ p, t p * u' p) ≤ θ⁻¹ ^ (2 + (2 + j + k) * card S) * Λ := by
    refine le_of_mul_le_mul_right ?_ hprodImpl
    refine le_trans (le_of_eq (mul_assoc _ _ _)) (key.trans ?_)
    exact (mul_le_mul_of_nonneg_left hM hΛ).trans (le_of_eq (by ring))
  have h₄ : θ ^ k * w (u' p) ≤ w (∑ p, t p * u' p) := by simpa only [if_true] using good s₀ p
  rw [inv_pow, le_inv_mul_iff₀ (pow_pos hθ _)] at h₃
  refine le_trans ?_ h₃
  calc _ = θ ^ (2 + (2 + j + k) * card S) * (θ ^ 2 * (θ ^ k * w (u' p))) := by ring
    _ ≤ _ := by gcongr

theorem sqrtBound {G G' : ℕ → ℕ} (h : Lift G G') {g d : ℕ} (hd : d ≤ g) : G ((g + 2) ^ 2) ≤ G' g ∧
    (d * d + 1 + 1) ^ d ^ d ≤ G' g ∧ d.factorial + 2 ≤ G' g ∧ d ^ d + 2 ≤ G' g ∧
        (d ^ d) ^ 2 ≤ G' g ∧
    d * d + 1 ≤ G' g ∧ 4 + 3 * d ^ d + (2 + (d.factorial + 3) + 3 * d ^ d) * d ^ d ≤ G' g := by
  have hG := h.1
  have h₀ : d ≤ G^[0] g := hd
  have hc : ∀ {c : ℕ}, c ≤ 1000 → c ≤ G^[2] g := fun hc => hc.trans (hG.powBoundInProof_7 g)
  have hg : (g + 2) ^ 2 ≤ G^[1] g := hG.powBoundInProof_33 (i := 0) le_rfl (by omega)
  have hs : d * d + 1 + 1 ≤ G^[2] g :=
      hG.up (le_trans (by nlinarith [Nat.mul_le_mul hd hd]) hg) (by norm_num)
  have hn : d ^ d ≤ G^[2] g := hG.up (hG.derivIdealSheafIterate_pow_le h₀ h₀) (by norm_num)
  have hf : d.factorial ≤ G^[2] g := hG.up (hG.factorialLeExp h₀) (by norm_num)
  have h₃ : 3 * d ^ d ≤ G^[3] g := hG.mulLeMax (hc (by norm_num)) hn
  have h₄ : d.factorial + 5 ≤ G^[3] g := hG.add_memInProof hf (hc (by norm_num))
  have h₅ : (d.factorial + 5 + 3 * d ^ d) * d ^ d ≤ G^[5] g :=
      hG.mulLeMax (hG.add_memInProof h₄ h₃) (hG.up hn (by norm_num))
  have h₆ : 4 + 3 * d ^ d ≤ G^[5] g :=
      hG.up (hG.add_memInProof (hG.up (hc (by norm_num)) (by norm_num)) h₃) (by norm_num)
  refine ⟨h.le (hG.powBoundInProof_4 hg) (by norm_num), h.le (hG.derivIdealSheafIterate_pow_le hs hn) (by norm_num),
    h.le (le_trans (by omega) h₄) (by norm_num), h.le (hG.add_memInProof hn (hc (by norm_num)))
        (by norm_num),
    h.le (hG.derivIdealSheafIterate_pow_le hn (hc (by norm_num))) (by norm_num), h.le (le_trans (by omega) hs)
        (by norm_num), ?_⟩
  rw [show 2 + (d.factorial + 3) = d.factorial + 5 by omega]
  exact h.le (hG.add_memInProof h₆ h₅) (by norm_num)

end ExplicitBounds.CountingFieldsBounds.AbsoluteValueDualNumberTheory.LiftExplicitBoundsCondition

namespace ExplicitBounds.CountingFieldsBounds
open Arithmetic Arithmetic.V Arithmetic.V.PadicNormVectorTheory
namespace AbsoluteValueDualNumberTheory
open Arithmetic.V.PadicNormVectorTheory.AbsoluteValueDualNumberTheory
open MvPolynomial TrivSqZeroExt Arithmetic.V.EffectiveForm LiftExplicitBoundsCondition
open Fintype (card)

theorem bGtProduct : AbsoluteValueDualNumberTheory.LiftExplicitBoundsCondition := by
  intro bGt subalgebraOpensDualNumber product separation vector G G' h ringHomIff g d F _ w θ Λ z β x r hd hx
      powDvdIdeal hz hΛ hf hr
  obtain ⟨b₁, b₂, b₃, b₄, hLe_60, b₆, hPowEqPowLeOne⟩ := sqrtBound h hd
  have mono : ∀ {a b : ℕ} {P : MvPolynomial (Fin d) ℤ}, a ≤ b → Bounded a P → Bounded b P :=
      fun {a b P} =>
    (bGt (Fin d) (Fin d) a b P P).1
  let y : Option (Fin d × Fin d) → MvPolynomial (Fin d) ℤ :=
      fun o => o.elim x fun differentiableOnIdentity => X differentiableOnIdentity.1 - X differentiableOnIdentity.2
  let ρ : Option (Fin d × Fin d) → F := fun o => o.elim r fun differentiableOnIdentity => (z differentiableOnIdentity.1 - z differentiableOnIdentity.2)⁻¹
  let x' : Option (Option (Fin d × Fin d)) → MvPolynomial (Fin d) ℤ := fun o => o.elim 1 y
  have hX : ∀ a : Fin d, Bounded 1 (X a : MvPolynomial (Fin d) ℤ) :=
      (bGt (Fin d) (Fin d) 0 0 0 0).2.2.1
  have hx' : ∀ o, Bounded ((g + 2) ^ 2) (x' o) := by
    rintro (_ | _ | ⟨a, b⟩)
    · exact (bGt (Fin d) (Fin d) _ 0 0 0).2.2.2.1 1 Nat.one_le_two_pow
    · exact mono (by nlinarith) hx
    · have := (bGt (Fin d) (Fin d) 1 0 (X a) (-X b)).2.2.2.2.2.1 (hX a)
        ((bGt (Fin d) (Fin d) 1 0 (X b) 0).2.2.2.2.1 (hX b))
      rw [← sub_eq_add_neg] at this
      exact mono (by nlinarith) this
  have hcard : card (Fin d → Fin d) = d ^ d := by simp
  obtain ⟨f, hfb, hfv⟩ := ringHomIff ((g + 2) ^ 2) d _ x' (by simp; nlinarith [Nat.mul_le_mul hd hd]) hx'
  have key := equivEqZero vector powDvdIdeal (j := d.factorial + 3) hΛ
      (fun (s : Fin d → Fin d) p => ρ p * aeval (z ∘ s) (y p))
    (fun p => ρ p * filterInProof_3 z β (y p)) id (hcard ▸ b₄) (hcard ▸ hLe_60) (by simpa using b₆) ?_ ?_ ?_ none
  · rw [hcard] at key
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one powDvdIdeal.pos.le powDvdIdeal.le_one hPowEqPowLeOne)
        (w.nonneg _)).trans key
  · rintro (_ | ⟨a, b⟩)
    · exact hr
    · by_cases hab : z a - z b = 0
      · simp [ρ, hab]
      · simp [ρ, y, hab]
  · intro s hs
    obtain ⟨a, b, hab⟩ := separation F w _ d θ z s powDvdIdeal b₃ hz hs
    refine ⟨some (a, b), hab.trans (le_of_eq ?_)⟩
    simp only [ρ, y, Option.elim_some, map_sub, aeval_X, Function.comp_apply, id_eq, mul_sub]
  · intro t M hM
    have hb := product F (Fin d → Fin d) _ w _ θ Λ (fun s o => aeval (z ∘ s) (x' o))
      (fun s o => filterInProof_3 (z ∘ s) (β ∘ s) (x' o))
      (fun o => o.elim (-∑ p, t p * (ρ p * aeval (z ∘ id) (y p))) fun p => t p * ρ p) M id powDvdIdeal
      (by simpa using b₂) hΛ (fun s => (w.nonneg _).trans (hM s).1) ?_ ?_ ?_
    · refine le_trans (le_of_eq ?_) hb
      congr 2
      · congr 1
        rw [Fintype.sum_option (α := Option (Fin d × Fin d))]
        simp only [x', Option.elim_none, Option.elim_some, Function.comp_id]
        rw [show filterInProof_3 z β (1 : MvPolynomial (Fin d) ℤ) = 0 by simp [filterInProof_3], zero_mul, zero_add]
        exact Finset.sum_congr rfl fun p _ => by ring
      · refine Finset.prod_congr rfl fun s _ => congrArg w ?_
        rw [Fintype.sum_option (α := Option (Fin d × Fin d))]
        simp only [x', Option.elim_none, Option.elim_some, map_one, one_mul]
        rw [neg_add_eq_sub, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun p _ => by ring
    · intro α
      have e : (∏ s : Fin d → Fin d, ∑ o, C (AbsoluteValueDualNumberTheory.evalIdentity_3 (fun o => aeval (z ∘ s) (x' o))
          (fun o => filterInProof_3 (z ∘ s) (β ∘ s) (x' o)) o) * X o).coeff α =
          inl (aeval (AbsoluteValueDualNumberTheory.matrixInProof_74 z) (f α)) + inr
              (filterInProof_3 (AbsoluteValueDualNumberTheory.matrixInProof_74 z) (AbsoluteValueDualNumberTheory.polynomialUniv z β) (f α)) := by
        have natDegreeBound : ∀ (y v : Fin d → F) (P : MvPolynomial (Fin d) ℤ),
            eval₂ (Int.castRingHom _) (AbsoluteValueDualNumberTheory.evalIdentity_3 y v) P = inl (aeval y P) + inr
                (filterInProof_3 y v P) := fun y v P =>
          (aevalEqOptionEquivLeft_3 _ _).symm.trans ((subalgebraOpensDualNumber F).1 _ y v P)
        have h₁ := hfv (DualNumber F) (AbsoluteValueDualNumberTheory.evalIdentity_3 z β) α
        simp only [aevalEqOptionEquivLeft_3] at h₁
        rw [← natDegreeBound, ← (subalgebraOpensDualNumber F).2, h₁]
        refine congrArg (fun Q : MvPolynomial (Option (Option (Fin d × Fin d)))
            (DualNumber F) => Q.coeff α) ?_
        refine Finset.prod_congr rfl fun s _ => Finset.sum_congr rfl fun o _ => ?_
        exact congrArg (fun c => C c * X o) (natDegreeBound (z ∘ s) (β ∘ s) (x' o)).symm
      rw [e]
      simpa using hf _ (mono b₁ (hfb α))
    · rintro s (_ | p)
      · simp only [x', Option.elim_none, map_one, one_mul, AbsoluteValue.map_neg]
        exact (hM s).1
      · refine le_trans (le_of_eq (congrArg w ?_)) ((hM s).2 p)
        simp only [x', Option.elim_some]
        ring
    · rw [Fintype.sum_option (α := Option (Fin d × Fin d))]
      simp only [x', Option.elim_none, Option.elim_some, map_one, one_mul]
      rw [neg_add_eq_zero]
      exact Finset.sum_congr rfl fun p _ => by ring

end ExplicitBounds.CountingFieldsBounds.AbsoluteValueDualNumberTheory

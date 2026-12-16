import P.AbcPolynomialMethod.ExplicitFieldCounting.BirationalData2

section

namespace ExplicitBounds.CountingFieldsBounds
open Arithmetic Arithmetic.V Arithmetic.V.PadicNormVectorTheory
namespace AbsoluteValueDualNumberTheory
open Arithmetic.V.PadicNormVectorTheory.AbsoluteValueDualNumberTheory
namespace AbsoluteValueLamCondition

theorem multisetCardLeCardEq {F : Type} [Field F] {w : AbsoluteValue F ℝ} {B : ℕ} {θ : ℝ}
    (hw : AbsoluteValueDualNumberTheory.lamInProof w B θ) {n : ℕ}
    (hn : n + 1 ≤ B) (a b : F) {l l' : ℕ} (hl : l ≤ n) (hl' : l' ≤ n)
    (h : w (a + l * b) < θ ^ 3 * max (w a) (w b))
        (h' : w (a + l' * b) < θ ^ 3 * max (w a) (w b)) : l = l' := by
  wlog hlt : l' < l generalizing l l'
  · rcases lt_trichotomy l l' with h₁ | h₁ | h₁
    · exact (this hl' hl h' h h₁).symm
    · exact h₁
    · exact absurd h₁ hlt
  exfalso
  set M := max (w a) (w b) with hM
  have hθ := hw.pos
  have hθ₁ := hw.le_one
  set x := max (w (a + l * b)) (w (a + l' * b)) with hx
  have hAevalEqRange : x < θ ^ 3 * M := max_lt h h'
  have hdiff : θ * w (((l - l' : ℕ) : F) * b) ≤ x := by
    have key := hw.sum (Fin 2) Finset.univ ![a + l * b, -(a + l' * b)] x (by simp; omega)
      (le_trans (AbsoluteValue.nonneg _ _) (le_max_left _ _))
      (by
        intro i _
        fin_cases i
        · simp [hx]
        · show w (-(a + l' * b)) ≤ x
          rw [AbsoluteValue.map_neg]
          exact le_max_right _ _)
    have hs : ∑ i ∈ (Finset.univ : Finset (Fin 2)), ![a + l * b, -(a + l' * b)] i =
        ((l - l' : ℕ) : F) * b := by
      rw [Fin.sum_univ_two, Nat.cast_sub hlt.le]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rwa [hs] at key
  have hnatImpl : θ ≤ w ((l - l' : ℕ) : F) := hw.nat _ (by omega) (by omega)
  have hb : w b < θ * M := by
    have h1 : θ * (θ * w b) ≤ θ * w (((l - l' : ℕ) : F) * b) := by
      rw [AbsoluteValue.map_mul]
      exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hnatImpl (AbsoluteValue.nonneg _ _)) hθ.le
    have h2 : θ * (θ * w b) < θ * (θ * (θ * M)) := by
      calc θ * (θ * w b) ≤ x := h1.trans hdiff
        _ < θ ^ 3 * M := hAevalEqRange
        _ = θ * (θ * (θ * M)) := by ring
    exact lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left h2 hθ.le) hθ.le
  have hM0Impl : 0 ≤ M := le_trans (AbsoluteValue.nonneg _ _) (le_max_left _ _)
  have hPowEqPowMul_2 : θ ^ 3 * M ≤ θ * M := by
    apply mul_le_mul_of_nonneg_right _ hM0Impl
    calc θ ^ 3 = θ * θ ^ 2 := by ring
      _ ≤ θ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hθ.le hθ₁) hθ.le
      _ = θ := mul_one θ
  set y := max x (w b) with hy
  have toExtInProof_19 : y < θ * M := max_lt (lt_of_lt_of_le hAevalEqRange hPowEqPowMul_2) hb
  have ha : θ * w a ≤ y := by
    have key := hw.sum (Option (Fin l)) Finset.univ (fun o => o.elim (a + l * b) fun _ => -b) y
      (by simp; omega) (le_trans (AbsoluteValue.nonneg _ _) (le_max_right _ _))
      (by
        intro o _
        cases o with
        | none => exact (le_max_left _ _).trans (le_max_left _ _)
        | some _ => simp [hy])
    have hs : ∑ o ∈ (Finset.univ : Finset (Option (Fin l))),
        (o.elim (a + l * b) fun _ => -b) = a := by
      rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin,
        nsmul_eq_mul]
      ring
    rwa [hs] at key
  have ha' : w a < M := lt_of_mul_lt_mul_left (ha.trans_lt toExtInProof_19) hθ.le
  have hb' : w b < M := lt_of_lt_of_le hb (by nlinarith)
  exact lt_irrefl M (lt_of_le_of_lt (le_of_eq hM) (max_lt ha' hb'))

theorem isAlgebraicMembership {F S P : Type} [Field F] [Fintype S] [Fintype P] [Nonempty P]
    {w : AbsoluteValue F ℝ}
    {B : ℕ} {θ : ℝ} (c : S → P → F) (hw : AbsoluteValueDualNumberTheory.lamInProof w B θ) (hB : Fintype.card S + 1 ≤ B)
        (T : Finset S) :
    ∃ t : P → ℕ, (∀ p, t p ≤ T.card * Fintype.card S) ∧
      ∀ s ∈ T, ∀ p, θ ^ (3 * T.card) * w (c s p) ≤ w (∑ r, (t r : F) * c s r) := by
  classical
  set n := Fintype.card S
  have hθ := hw.pos
  have hθ₁ := hw.le_one
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert s' T hs' ih =>
    obtain ⟨t, ht, hT⟩ := ih
    obtain ⟨p', hp'⟩ := Finite.exists_max fun p => w (c s' p)
    have hcard : (insert s' T).card ≤ n := Finset.card_le_univ _
    rw [Finset.card_insert_of_notMem hs'] at hcard ⊢
    let supportLeLog : S → Finset ℕ := fun s => (Finset.range (n + 1)).filter fun l =>
      w (∑ r, (t r : F) * c s r + l * c s p') <
        θ ^ 3 * max (w (∑ r, (t r : F) * c s r)) (w (c s p'))
    have hUnivGtGood : ∀ s, (supportLeLog s).card ≤ 1 := by
      intro s
      rw [Finset.card_le_one]
      intro l hl l' hl'
      simp only [supportLeLog, Finset.mem_filter, Finset.mem_range] at hl hl'
      exact multisetCardLeCardEq hw hB _ _ (by omega) (by omega) hl.2 hl'.2
    have hlt : ((insert s' T).biUnion supportLeLog).card < (Finset.range (n + 1)).card := by
      calc ((insert s' T).biUnion supportLeLog).card ≤ ∑ s ∈ insert s' T, (supportLeLog s).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _s ∈ insert s' T, 1 := Finset.sum_le_sum fun s _ => hUnivGtGood s
        _ = T.card + 1 := by rw
                               [Finset.sum_const, smul_eq_mul, mul_one,
                               Finset.card_insert_of_notMem hs']
        _ < n + 1 := by omega
        _ = (Finset.range (n + 1)).card := (Finset.card_range _).symm
    obtain ⟨l, hl, hExistsMemNotMemOfCardLtCard_8⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hl' : l ≤ n := by rw [Finset.mem_range] at hl; omega
    have good : ∀ s ∈ insert s' T, θ ^ 3 * max (w (∑ r, (t r : F) * c s r)) (w (c s p')) ≤
        w (∑ r, (t r : F) * c s r + l * c s p') := by
      intro s hs
      by_contra hcon
      exact hExistsMemNotMemOfCardLtCard_8 (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨hl, lt_of_not_ge hcon⟩⟩)
    refine ⟨fun r => t r + if r = p' then l else 0, ?_, ?_⟩
    · intro p
      have := ht p
      show t p + (if p = p' then l else 0) ≤ (T.card + 1) * n
      split_ifs <;> nlinarith
    · intro s hs p
      have hsum : ∑ r, (((t r + if r = p' then l else 0 : ℕ) : F)) * c s r =
          ∑ r, (t r : F) * c s r + l * c s p' := by
        simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_zero, add_mul, ite_mul, zero_mul,
          Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hsum]
      have hpowImpl : θ ^ (3 * (T.card + 1)) = θ ^ 3 * θ ^ (3 * T.card) := by rw [← pow_add]; ring_nf
      have hPowEqPowMul_2 : 0 ≤ θ ^ 3 := pow_nonneg hθ.le 3
      refine le_trans ?_ (good s hs)
      rw [hpowImpl, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hPowEqPowMul_2
      rcases Finset.mem_insert.mp hs with rfl | hsTImpl
      · calc θ ^ (3 * T.card) * w (c s p) ≤ 1 * w (c s p) :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ hθ.le hθ₁) (AbsoluteValue.nonneg _ _)
          _ = w (c s p) := one_mul _
          _ ≤ w (c s p') := hp' p
          _ ≤ _ := le_max_right _ _
      · exact (hT s hsTImpl p).trans (le_max_left _ _)

end ExplicitBounds.CountingFieldsBounds.AbsoluteValueDualNumberTheory.AbsoluteValueLamCondition

namespace ExplicitBounds.CountingFieldsBounds
open Arithmetic Arithmetic.V Arithmetic.V.PadicNormVectorTheory
namespace AbsoluteValueDualNumberTheory
open Arithmetic.V.PadicNormVectorTheory.AbsoluteValueDualNumberTheory

theorem isEmptyOrNonemptyIsEmptyElim_3 : AbsoluteValueDualNumberTheory.AbsoluteValueLamCondition := by
  intro F S P _ _ _ w B θ c hw hB
  rcases isEmpty_or_nonempty P with hP | hP
  · exact ⟨0, fun p => isEmptyElim p, fun _ p => isEmptyElim p⟩
  obtain ⟨t, ht, hT⟩ := AbsoluteValueLamCondition.isAlgebraicMembership c hw (by omega) Finset.univ
  refine ⟨t, fun p => ?_, fun s p => ?_⟩
  · have := ht p
    rw [Finset.card_univ] at this
    simpa [sq] using this
  · have := hT s (Finset.mem_univ s) p
    rwa [Finset.card_univ] at this

end ExplicitBounds.CountingFieldsBounds.AbsoluteValueDualNumberTheory

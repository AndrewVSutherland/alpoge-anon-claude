module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Coord
import P.EffectiveFaltingsCosets.EffectiveSpecialisation.OptionElimBounded
import P.EffectiveFaltingsCosets.EffectiveSpecialisation.AevalPderiv

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

namespace EffectiveFormImpl
open Arithmetic.V.EffectiveForm CoeTsubVarsCTheory

variable {r : ℕ} {B : Finset (Fin (r + 1))}

section EtaleCoordinates

private lemma aevalIdentityNotMemUnivErase (o : Fin (r + 1)) :
    (EffectiveFormCarrier.aevalIdentity_4 : EffectiveFormCarrier r B) ∉ univErase_3 o := by
  simp [univErase_3, EffectiveFormCarrier.aevalIdentity_4, EffectiveFormCarrier.coordImpl]

private lemma coordIff_7 (o l : Fin (r + 1)) :
    (EffectiveFormCarrier.coordImpl l : EffectiveFormCarrier r B) ∈ univErase_3 o ↔ l ≠ o := by
  simp [univErase_3, EffectiveFormCarrier.coordImpl]

private lemma univEraseNotMem_2 (o l : Fin (r + 1)) (b : B) :
    EffectiveFormCarrier.adjoinRootMaximalIdeal l b ∉ univErase_3 o := by
  simp [univErase_3, EffectiveFormCarrier.adjoinRootMaximalIdeal, EffectiveFormCarrier.coordImpl]

private lemma shiftNotMemUnivErase (o l : Fin (r + 1)) (b : B) :
    EffectiveFormCarrier.shift l b ∉ univErase_3 o := by
  simp [univErase_3, EffectiveFormCarrier.shift, EffectiveFormCarrier.coordImpl]

private lemma univEraseNotMem (o : Fin (r + 1)) (b : B) :
    EffectiveFormCarrier.isClosedImmersionEqRange b ∉ univErase_3 o := by
  simp [univErase_3, EffectiveFormCarrier.isClosedImmersionEqRange, EffectiveFormCarrier.coordImpl]

end EtaleCoordinates

theorem boundedDegreeEqUnivErase {G : ℕ → ℕ} (hG : ValuationCondition G) {k : Type} [Field k] [NumberField k]
    {θ : k} {g : ℕ} (hμ : ∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ Bounded g μ ∧ aeval (fun _ => θ) μ = 0)
    (qs : MvPolynomial (Option (Fin (r + 1))) ℤ) (hq : Bounded g qs) {e : ℕ} (he : e ≤ g)
    (hr : r + 1 ≤ g) {F : Type} [Field F] [NumberField F] [Algebra k F] (ζ : Fin (r + 1) → F)
    (o : Fin (r + 1)) (ho : ζ o = 1) (hB : ∀ b ∈ B, ζ b ≠ 0) :
    ∃ μ' : MvPolynomial Unit ℤ, Bounded (G g) μ' ∧ aeval (fun _ => θ) μ' = 0 ∧
      AevalPderivCondition (univErase_3 o) (mvPolynomialEmpty (B := B) μ' qs e o)
        (idealEqZero (algebraMap k F θ) ζ e (aeval ζ (specialise θ qs))) ∧
      (∀ i ∉ univErase_3 o, Bounded (G g) (mvPolynomialEmpty (B := B) μ' qs e o i)) ∧
      Fintype.card (EffectiveFormCarrier r B) ≤ G g := by
  obtain ⟨μ, hμ0, arithmeticEffectiveForm_60, hHbasis_15⟩ := hμ
  obtain ⟨μ', ⟨⟩, hBoundedDegreeEqArithmetic, h0, h1⟩ := arithmeticEffectiveForm_60.totalDegreeEqAeval_5 hμ0 hHbasis_15 (g' := G g)
    ((by nlinarith : g * (g + 1) ≤ (g + 2) ^ 2).trans
      ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)))
  have hg : 1 ≤ g := by omega
  have hFInProof : g + 2 ≤ G g := (Nat.le_self_pow (by omega) (g + 2)).trans (hG.2 g)
  set x : EffectiveFormCarrier r B → F := idealEqZero (algebraMap k F θ) ζ e (aeval ζ (specialise θ qs))
    with hx
  have hAevalIdentity_30 : aeval x (rename (fun _ : Unit => (EffectiveFormCarrier.aevalIdentity_4 : EffectiveFormCarrier r B)) μ') = 0 := by
    rw [aeval_rename]
    change aeval (algebraMap k F ∘ fun _ : Unit => θ) μ' = 0
    rw [aeval_algebraMap_apply, h0, map_zero]
  have hDifferentiableAtEqDifferentiable : aeval x (rename (fun _ : Unit => (EffectiveFormCarrier.aevalIdentity_4 : EffectiveFormCarrier r B))
      (pderiv () μ')) ≠ 0 := by
    rw [aeval_rename]
    change aeval (algebraMap k F ∘ fun _ : Unit => θ) (pderiv () μ') ≠ 0
    rw [aeval_algebraMap_apply]
    exact (map_ne_zero _).mpr h1
  have hb : ∀ b : B, ζ b ≠ 0 := fun b => hB b b.2
  refine ⟨μ', hBoundedDegreeEqArithmetic, h0, ⟨fun i _ => ?_, fun v hvImpl hkerImpl => ?_⟩, fun i _ => ?_, ?_⟩
  · rcases i with ⟨⟩ | l | ⟨l, b⟩ | ⟨l, b⟩ | b
    · exact hAevalIdentity_30
    · change aeval x (if l = o then X (EffectiveFormCarrier.coordImpl l) - 1 else 0) = 0
      split_ifs with hl
      · rw [map_sub, aeval_X, map_one]
        change ζ l - 1 = 0
        rw [hl, ho, sub_self]
      · exact map_zero _
    · change aeval x (X (EffectiveFormCarrier.adjoinRootMaximalIdeal l b) * X (EffectiveFormCarrier.coordImpl b.1) - X (EffectiveFormCarrier.coordImpl l)) = 0
      simp only [map_sub, map_mul, aeval_X]
      change ζ l / ζ b * ζ b - ζ l = 0
      rw [div_mul_cancel₀ _ (hb b), sub_self]
    · change aeval x (X (EffectiveFormCarrier.shift l b) - 1 - X (EffectiveFormCarrier.adjoinRootMaximalIdeal l b)) = 0
      simp only [map_sub, map_one, aeval_X]
      change 1 + ζ l / ζ b - 1 - ζ l / ζ b = 0
      ring
    · change aeval x (X (EffectiveFormCarrier.isClosedImmersionEqRange b) * X (EffectiveFormCarrier.coordImpl b.1) ^ e - mvPolynomialInProof_35 qs) = 0
      have hs : aeval x (mvPolynomialInProof_35 (B := B) qs) = aeval ζ (specialise θ qs) := by
        rw [aevalIdentity_147, aevalIdentity_37]
        rfl
      rw [map_sub, map_mul, map_pow, aeval_X, aeval_X, hs]
      change aeval ζ (specialise θ qs) / ζ b ^ e * ζ b ^ e - aeval ζ (specialise θ qs) = 0
      rw [div_mul_cancel₀ _ (pow_ne_zero e (hb b)), sub_self]
  · have key : ∀ i ∉ univErase_3 o, aevalPderiv x v (mvPolynomialEmpty (B := B) μ' qs e o i) = 0 := hkerImpl
    have hc : ∀ l, v (EffectiveFormCarrier.coordImpl l) = 0 := by
      intro l
      by_cases hl : l = o
      · have h := key (EffectiveFormCarrier.coordImpl o) fun h => (coordIff_7 o o).mp h rfl
        have hrel : mvPolynomialEmpty (B := B) μ' qs e o (EffectiveFormCarrier.coordImpl o) = X (EffectiveFormCarrier.coordImpl o) - 1 := by
          simp [mvPolynomialEmpty, EffectiveFormCarrier.coordImpl]
        rw [hrel, aevalPderivIdentity_2, aevalPderivIdentity, aevalPderivEqZero, sub_zero] at h
        rw [hl]
        exact h
      · exact hvImpl _ ((coordIff_7 o l).mpr hl)
    have hθ : v EffectiveFormCarrier.aevalIdentity_4 = 0 := by
      have h := key _ (aevalIdentityNotMemUnivErase o)
      have hrel : mvPolynomialEmpty (B := B) μ' qs e o EffectiveFormCarrier.aevalIdentity_4 =
          rename (fun _ : Unit => (EffectiveFormCarrier.aevalIdentity_4 : EffectiveFormCarrier r B)) μ' := rfl
      rw [hrel, aevalPderivEqAeval] at h
      exact (mul_eq_zero.mp h).resolve_right hDifferentiableAtEqDifferentiable
    have hinImpl : aevalPderiv x v (mvPolynomialInProof_35 qs) = 0 := aevalPderivEqZero_2 x v fun l hl => by
      obtain ⟨i, -, rfl⟩ :=
        mem_vars_rename (fun o : Option (Fin (r + 1)) => o.elim EffectiveFormCarrier.aevalIdentity_4 EffectiveFormCarrier.coordImpl) qs hl
      cases i with
      | none => exact hθ
      | some l => exact hc l
    have hq : ∀ l (b : B), v (EffectiveFormCarrier.adjoinRootMaximalIdeal l b) = 0 := by
      intro l b
      have h := key _ (univEraseNotMem_2 o l b)
      have hrel : mvPolynomialEmpty (B := B) μ' qs e o (EffectiveFormCarrier.adjoinRootMaximalIdeal l b) =
          X (EffectiveFormCarrier.adjoinRootMaximalIdeal l b) * X (EffectiveFormCarrier.coordImpl b.1) - X (EffectiveFormCarrier.coordImpl l) := rfl
      simp only [hrel, aevalPderivIdentity_2, aevalPderivIdentity_3, aevalPderivIdentity, hc, mul_zero, add_zero,
        sub_zero, aeval_X] at h
      exact (mul_eq_zero.mp h).resolve_right (hb b)
    have hs : ∀ l (b : B), v (EffectiveFormCarrier.shift l b) = 0 := by
      intro l b
      have h := key _ (shiftNotMemUnivErase o l b)
      have hrel : mvPolynomialEmpty (B := B) μ' qs e o (EffectiveFormCarrier.shift l b) =
          X (EffectiveFormCarrier.shift l b) - 1 - X (EffectiveFormCarrier.adjoinRootMaximalIdeal l b) := rfl
      simpa only [hrel, aevalPderivIdentity_2, aevalPderivIdentity, aevalPderivEqZero, hq, sub_zero] using h
    have hd : ∀ b : B, v (EffectiveFormCarrier.isClosedImmersionEqRange b) = 0 := by
      intro b
      have h := key _ (univEraseNotMem o b)
      have hrel : mvPolynomialEmpty (B := B) μ' qs e o (EffectiveFormCarrier.isClosedImmersionEqRange b) =
          X (EffectiveFormCarrier.isClosedImmersionEqRange b) * X (EffectiveFormCarrier.coordImpl b.1) ^ e - mvPolynomialInProof_35 qs := rfl
      have hpowImpl : aevalPderiv x v (X (EffectiveFormCarrier.coordImpl (B := B) b.1) ^ e) = 0 :=
        aevalPderivEqZero_2 x v fun l hl => by
          have h' := vars_pow (X (EffectiveFormCarrier.coordImpl (B := B) b.1) : MvPolynomial (EffectiveFormCarrier r B) ℤ) e hl
          rw [vars_X, Finset.mem_singleton] at h'
          rw [h']
          exact hc _
      simp only [hrel, aevalPderivIdentity_2, aevalPderivIdentity_3, aevalPderivIdentity, hpowImpl, hinImpl, mul_zero,
        add_zero, sub_zero, map_pow, aeval_X] at h
      exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero e (hb b))
    funext w
    rcases w with ⟨⟩ | l | ⟨l, b⟩ | ⟨l, b⟩ | b
    · exact hθ
    · exact hc l
    · exact hq l b
    · exact hs l b
    · exact hd b
  · rcases i with ⟨⟩ | l | ⟨l, b⟩ | ⟨l, b⟩ | b
    · exact Bounded.rename _ hBoundedDegreeEqArithmetic
    · change Bounded (G g) (if l = o then X (EffectiveFormCarrier.coordImpl l) - 1 else 0)
      split_ifs
      · exact Bounded.mono (by omega) (Bounded.intermediateFieldGt (boundedDegreeMvPolynomial _) (boundedDegreeMvPolynomial_2 1))
      · exact boundedDegreeMvPolynomial_3 _
    · change Bounded (G g) (X (EffectiveFormCarrier.adjoinRootMaximalIdeal l b) * X (EffectiveFormCarrier.coordImpl b.1) - X (EffectiveFormCarrier.coordImpl l))
      exact Bounded.mono (by omega) (Bounded.intermediateFieldGt (Bounded.mul (boundedDegreeMvPolynomial _) (boundedDegreeMvPolynomial _))
        (Bounded.mono (by norm_num) (boundedDegreeMvPolynomial _)))
    · change Bounded (G g) (X (EffectiveFormCarrier.shift l b) - 1 - X (EffectiveFormCarrier.adjoinRootMaximalIdeal l b))
      exact Bounded.mono (by omega) (Bounded.intermediateFieldGt (Bounded.intermediateFieldGt (boundedDegreeMvPolynomial _)
        (boundedDegreeMvPolynomial_2 1)) (Bounded.mono (by norm_num) (boundedDegreeMvPolynomial _)))
    · change Bounded (G g) (X (EffectiveFormCarrier.isClosedImmersionEqRange b) * X (EffectiveFormCarrier.coordImpl b.1) ^ e - mvPolynomialInProof_35 qs)
      have h1 := Bounded.mul (boundedDegreeMvPolynomial (EffectiveFormCarrier.isClosedImmersionEqRange b))
        (boundedDegreeMvPolynomial_8 (EffectiveFormCarrier.coordImpl (B := B) b.1) e)
      have h2 : Bounded g (mvPolynomialInProof_35 (B := B) qs) := Bounded.rename _ hq
      exact Bounded.mono (by omega)
        (Bounded.intermediateFieldGt (Bounded.mono (by omega) h1) (Bounded.mono (Nat.le_succ g) h2))
  · exact cardBound_100 hG hr

end EffectiveFormImpl

end Corollaries.GeneratedCotangent

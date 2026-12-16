module
public import P.ArithmeticVariants.EffectiveNumberFieldBounds.ArithmeticCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.Toolkit.ParameterDependence.AlgebraicClosureTotalDegreePowTheory
open MvPolynomial AbcStatement Arithmetic.V.EffectiveForm
open Fintype (card)

namespace ArithmeticVariantsCondition_56

theorem boundedDegreeRename {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ} {P : MvPolynomial σ ℤ}
    (h : Bounded g P) : Bounded g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using h.2

theorem renameEqAeval_7 {σ τ F : Type} [CommRing F] (P : Polynomial (MvPolynomial σ ℤ)) (ρ : σ → τ)
    (v : τ → F) :
    (P.map (rename ρ).toRingHom).map (aeval v).toRingHom = P.map (aeval (v ∘ ρ)).toRingHom := by
  rw [Polynomial.map_map]
  congr 1
  exact RingHom.ext fun q => by
    change aeval v (rename ρ q) = aeval (v ∘ ρ) q
    rw [aeval_rename]

theorem injectiveInlInr_5 {γ ι : Type} : Function.Injective (inlInr_66 : γ ⊕ Option ι → (γ ⊕ Unit) ⊕ ι) := by
  rintro (a | _ | a) (b | _ | b) h <;> simp_all [inlInr_66]

def elimInl_22 {γ ι : Type} (l : ι) : (γ ⊕ Unit) ⊕ {i // i ≠ l} → γ ⊕ ι :=
  Sum.elim (Sum.elim Sum.inl fun _ => Sum.inr l) fun i => Sum.inr i.1

theorem injectiveElimInl_3 {γ ι : Type} (l : ι) : Function.Injective (elimInl_22 (γ := γ) l) := by
  rintro ((a | _) | ⟨a, ha⟩) ((b | _) | ⟨b, hb⟩) h <;> simp only [elimInl_22, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq] at h ⊢
  · exact h
  · exact hb h.symm
  · exact ha h
  · exact Subtype.ext h

def NatDegreeBoundedDegreeCondition_2 {γ ι F : Type} [Field F] (E : ℕ) (c : γ → F) (y : ι → AlgebraicClosure F) (n : ι → ℕ)
    (P : ι → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (l : ι) : Prop :=
  y l = n l ∨ ((P l).natDegree ≤ E ∧ (∀ k, Bounded E ((P l).coeff k)) ∧
    (P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom ≠ 0 ∧
    Polynomial.aeval (y l) ((P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom) = 0)

theorem sMemEval (hstepImpl : CharZeroMvPolynomialCondition_14) (m : ℕ) : ∀ (γ ι κ F : Type) [Fintype γ] [Fintype ι] [Fintype κ] [Field F]
    [CharZero F] (M g : ℕ) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ → F) (S : Finset ι), S.card = m →
    card ι ≤ M → (∀ i, Bounded g (Y i)) → Arithmetic.PolynomialElimination.AevalElimCondition Y (algebraMap F (AlgebraicClosure F) ∘ c) →
    ∃ (y : ι → AlgebraicClosure F) (n : ι → ℕ) (P : ι → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)),
      (∀ i, aeval (Sum.elim (algebraMap F _ ∘ c) y) (Y i) = 0) ∧
      ∀ l, n l ≤ Arithmetic.PolynomialElimination.arithmeticInProof_13 M g ∧ (l ∈ S → NatDegreeBoundedDegreeCondition_2 (Arithmetic.PolynomialElimination.arithmeticInProof_13 M g) c y n P l) := by
  induction m with
  | zero =>
    intro γ ι κ F _ _ _ _ _ M g Y c S hS _ _ aevalElim_16
    obtain ⟨y, hy⟩ := aevalElim_16
    refine ⟨y, 0, 0, hy, fun l => ⟨Nat.zero_le _, fun hl => ?_⟩⟩
    simp [Finset.card_eq_zero.mp hS] at hl
  | succ m ih =>
    intro γ ι κ F _ _ _ _ _ M g Y c S hS hM hY aevalElim_16
    classical
    obtain ⟨l, hl⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
    have hS' : (S.erase l).card = m := by rw [Finset.card_erase_of_mem hl, hS]; rfl
    set φ := Equiv.optionSubtypeNe l
    set Y' : κ → MvPolynomial (γ ⊕ Option {i // i ≠ l}) ℤ := fun k => rename (Sum.map id φ.symm) (Y k) with hY'
    have hinj : Function.Injective (Sum.map id φ.symm : γ ⊕ ι → _) :=
      Sum.map_injective.mpr ⟨Function.injective_id, φ.symm.injective⟩
    have hM' : card (Option {i // i ≠ l}) ≤ M := by rw [Fintype.card_congr φ]; exact hM
    have hBoundedDegreeIdentity_24 : ∀ k, Bounded g (Y' k) := fun k => boundedDegreeRename hinj (hY k)
    have hcomp : ∀ w : ι → AlgebraicClosure F,
        Sum.elim (algebraMap F _ ∘ c) (w ∘ φ) ∘ Sum.map id φ.symm = Sum.elim (algebraMap F _ ∘ c) w := by
      intro w; funext x; rcases x with j | i <;> simp
    rcases hstepImpl γ {i // i ≠ l} κ F M g Y' c hM' hBoundedDegreeIdentity_24 with ⟨t, ht, hHstepHM⟩ | ⟨Q, hNatDegreeLeN_2, hQb, hAevalGtElim, hIsRootEqBy⟩
    ·
      set S'' : Finset {i // i ≠ l} := (S.erase l).subtype (· ≠ l)
      have hS'' : S''.card = m := by
        rw [Finset.card_subtype, Finset.filter_true_of_mem fun i hi => Finset.ne_of_mem_erase hi, hS']
      obtain ⟨y', n', P', hy', h'⟩ := ih (γ ⊕ Unit) {i // i ≠ l} κ F M g (fun k => rename inlInr_66 (Y' k))
        (Sum.elim c fun _ => (t : F)) S'' hS'' ((Fintype.card_subtype_le _).trans hM)
        (fun k => boundedDegreeRename injectiveInlInr_5 (hBoundedDegreeIdentity_24 k)) hHstepHM
      set ρ : (γ ⊕ Unit) ⊕ {i // i ≠ l} → γ ⊕ ι := elimInl_22 l
      have hρ : Function.Injective ρ := injectiveElimInl_3 l
      let y : ι → AlgebraicClosure F := fun i => if h : i = l then (t : AlgebraicClosure F) else y' ⟨i, h⟩
      let n : ι → ℕ := fun i => if h : i = l then t else n' ⟨i, h⟩
      let P : ι → Polynomial (MvPolynomial (γ ⊕ ι) ℤ) :=
        fun i => if h : i = l then 0 else (P' ⟨i, h⟩).map (rename ρ).toRingHom
      have hfunImpl : (Sum.elim (algebraMap F _ ∘ Sum.elim c fun _ => (t : F)) y' ∘ inlInr_66) ∘ Sum.map id φ.symm =
          Sum.elim (algebraMap F _ ∘ c) y := by
        funext x
        rcases x with j | i
        · simp [inlInr_66]
        · by_cases hi : i = l
          · subst hi; simp [φ, inlInr_66, y]
          · simp [φ, inlInr_66, y, hi, Equiv.optionSubtypeNe_symm_of_ne hi]
      have hvImpl : (Sum.elim c fun i => (n i : F)) ∘ ρ = Sum.elim (Sum.elim c fun _ => (t : F)) fun i => (n' i : F) := by
        funext x
        rcases x with (j | _) | ⟨j, hj⟩
        · simp [ρ, elimInl_22]
        · simp [ρ, elimInl_22, n]
        · simp [ρ, elimInl_22, n, hj]
      refine ⟨y, n, P, fun k => ?_, fun i => ⟨?_, fun hiS => ?_⟩⟩
      · have := hy' k
        rwa [hY', aeval_rename, aeval_rename, hfunImpl] at this
      · by_cases hi : i = l
        · simpa [n, hi] using ht
        · simpa [n, hi] using (h' ⟨i, hi⟩).1
      · by_cases hi : i = l
        · left; simp [y, n, hi]
        · have hmem : (⟨i, hi⟩ : {i // i ≠ l}) ∈ S'' := Finset.mem_subtype.mpr (Finset.mem_erase.mpr ⟨hi, hiS⟩)
          rcases (h' ⟨i, hi⟩).2 hmem with h1 | ⟨hd, hb, h0, hr⟩
          · left; simpa [y, n, hi] using h1
          · right
            simp only [y, P, hi, ↓reduceDIte]
            rw [renameEqAeval_7, hvImpl]
            refine ⟨Polynomial.natDegree_map_le.trans hd, fun k => ?_, h0, hr⟩
            rw [Polynomial.coeff_map]
            exact boundedDegreeRename hρ (hb k)
    · obtain ⟨y, n, P, hy, h⟩ := ih γ ι κ F M g Y c (S.erase l) hS' hM hY aevalElim_16
      refine ⟨y, n, fun i => if i = l then Q.map (rename Sum.inl).toRingHom else P i, hy, fun i => ⟨(h i).1, ?_⟩⟩
      intro hi
      by_cases hilImpl : i = l
      · subst hilImpl
        have hvalImpl : (Q.map (rename Sum.inl).toRingHom).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom =
            Q.map (aeval c).toRingHom := by
          rw [renameEqAeval_7]; rfl
        right
        simp only [↓reduceIte, hvalImpl]
        refine ⟨Polynomial.natDegree_map_le.trans hNatDegreeLeN_2, fun k => ?_, hAevalGtElim, ?_⟩
        · rw [Polynomial.coeff_map]; exact boundedDegreeRename Sum.inl_injective (hQb k)
        · have := hIsRootEqBy (y ∘ φ) fun k => by
            rw [hY', aeval_rename, hcomp]; exact hy k
          simpa [φ] using this
      · have := (h i).2 (Finset.mem_erase.mpr ⟨hilImpl, hi⟩)
        simpa only [NatDegreeBoundedDegreeCondition_2, hilImpl, ↓reduceIte] using this

end ArithmeticVariantsCondition_56

theorem hstepUniv : ArithmeticVariantsCondition_56 := by
  intro hstepImpl γ ι κ F _ _ _ _ _ M g Y c hM hY aevalElim_16
  obtain ⟨y, n, P, hy, h⟩ := ArithmeticVariantsCondition_56.sMemEval hstepImpl _ γ ι κ F M g Y c Finset.univ rfl hM hY aevalElim_16
  exact ⟨y, n, P, hy, fun l => ⟨(h l).1, (h l).2 (Finset.mem_univ l)⟩⟩

end Arithmetic.Variants.Toolkit.ParameterDependence.AlgebraicClosureTotalDegreePowTheory

module
public import P.EffectiveFunctionFields.BirationalPresentations.HeightTransfer

@[expose] public section

noncomputable section
namespace Arithmetic.CurveReduction.EffectiveFormImpl
open MvPolynomial Arithmetic.V.EffectiveForm
open Fintype (card)

private theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded g P) : Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem boundedDegreeRename {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} {f : σ → τ}
    (hf : Function.Injective f) (hP : Bounded g P) : Bounded g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

private theorem boundedDegreeMvPolynomial_15 {σ : Type} {g : ℕ} {a b : σ} (hab : a ≠ b) (hg : 1 ≤ g) :
    Bounded g (X a - X b : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_sub _ _).trans (by simp [totalDegree_X, hg]), ?_⟩
  have hsub : (X a - X b : MvPolynomial σ ℤ).support ⊆
      {Finsupp.single a 1, Finsupp.single b 1} := fun m hm => by
    have := support_sub σ (X a : MvPolynomial σ ℤ) (X b) hm
    simp only [support_X, Finset.mem_union, Finset.mem_singleton] at this
    simpa using this
  have hNeInProof : Finsupp.single a 1 ≠ Finsupp.single b 1 := fun h =>
    hab ((Finsupp.single_left_inj one_ne_zero).1 h)
  calc ∑ m ∈ (X a - X b : MvPolynomial σ ℤ).support, ((X a - X b : MvPolynomial σ ℤ).coeff m).natAbs
      ≤ ∑ m ∈ {Finsupp.single a 1, Finsupp.single b 1},
          ((X a - X b : MvPolynomial σ ℤ).coeff m).natAbs := Finset.sum_le_sum_of_subset hsub
    _ = 2 := by simp [Finset.sum_pair hNeInProof, coeff_X, hNeInProof, hNeInProof.symm]
    _ ≤ 2 ^ g := by simpa using Nat.pow_le_pow_right two_pos hg

private theorem mulStrictBound_39 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : 2 * b < G b := by
  have h₁ := hG.2 b
  have h₂ : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

private def CharZeroMvPolynomialCondition_74 (c : ℕ) (B : ℕ → ℕ) {μ ι : Type} (e : μ → ι) : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (g : ℕ) (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ)
    (t : ι → F), c ≤ g → BoundedDegreeCondition_7 g S → Bounded g D → AevalCondition_7 S t → aeval t D ≠ 0 →
    ∃ (S' : Set (MvPolynomial μ ℤ)) (D' : MvPolynomial μ ℤ), BoundedDegreeCondition_7 (B g) S' ∧
      Bounded (B g) D' ∧ AevalCondition_7 S' (t ∘ e) ∧ aeval (t ∘ e) D' ≠ 0 ∧
      ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
        (y : μ → WittVector p K), AevalConditionAevalCondition S' D' y → ∃ x, AevalConditionAevalCondition S D x ∧ x ∘ e = y

private theorem hSHD_4 {c c' : ℕ} {B B' : ℕ → ℕ} {μ ι : Type} {e : μ → ι}
    (h : CharZeroMvPolynomialCondition_74 c B e) (hc : c ≤ c') (hB : ∀ g, c' ≤ g → B g ≤ B' g) :
    CharZeroMvPolynomialCondition_74 c' B' e := by
  intro F _ _ g S D t hg hS hD h0 h1
  obtain ⟨S', D', hS', hD', h0Impl, h1Impl, hl⟩ := h F g S D t (hc.trans hg) hS hD h0 h1
  exact ⟨S', D', fun q hq => boundedDegree (hB g hg) (hS' q hq), boundedDegree (hB g hg) hD',
    h0Impl, h1Impl, hl⟩

private theorem hSHD_3 {c₁ c₂ : ℕ} {B₁ B₂ : ℕ → ℕ} {μ κ ι : Type} {e₁ : μ → κ}
    {e₂ : κ → ι} (h₁ : CharZeroMvPolynomialCondition_74 c₁ B₁ e₁) (h₂ : CharZeroMvPolynomialCondition_74 c₂ B₂ e₂)
    (hc : ∀ g, c₂ ≤ g → c₁ ≤ B₂ g) : CharZeroMvPolynomialCondition_74 c₂ (B₁ ∘ B₂) (e₂ ∘ e₁) := by
  intro F _ _ g S D t hg hS hD h0 h1
  obtain ⟨S₁, D₁, hS₁, hPowBound_73, hMulEqMulNonneg_16, hHDInProof_4, hl₁⟩ := h₂ F g S D t hg hS hD h0 h1
  obtain ⟨S', D', hS', hD', h0Impl, h1Impl, hl⟩ := h₁ F (B₂ g) S₁ D₁ (t ∘ e₂) (hc g hg) hS₁ hPowBound_73 hMulEqMulNonneg_16 hHDInProof_4
  refine ⟨S', D', hS', hD', h0Impl, h1Impl, fun p _ K _ _ _ y hy => ?_⟩
  obtain ⟨x₁, hx₁, rfl⟩ := hl p K y hy
  obtain ⟨x, hx, rfl⟩ := hl₁ p K x₁ hx₁
  exact ⟨x, hx, rfl⟩

private theorem renameInjective (c : ℕ) {μ ι : Type} (φ : μ ≃ ι) : CharZeroMvPolynomialCondition_74 c id φ := by
  intro F _ _ g S D t _ hS hD h0 h1
  refine ⟨rename φ.symm '' S, rename φ.symm D, ?_, boundedDegreeRename φ.symm.injective hD, ?_, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact boundedDegreeRename φ.symm.injective (hS q hq)
  · rintro _ ⟨q, hq, rfl⟩
    simpa [aeval_rename, Function.comp_def] using h0 q hq
  · simpa [aeval_rename, Function.comp_def] using h1
  · rintro p _ K _ _ _ y ⟨hy0, hy1⟩
    refine ⟨y ∘ φ.symm, ⟨fun q hq => ?_, ?_⟩, funext fun m => by simp⟩
    · simpa [aeval_rename] using hy0 _ ⟨q, hq, rfl⟩
    · simpa [aeval_rename] using hy1

private theorem maxInProof_105 {c : ℕ} {B : ℕ → ℕ} {μ ι : Type} (e : μ → ι)
    (h : CharZeroMvPolynomialCondition_74 c B (Sum.inl : μ → μ ⊕ ι)) : CharZeroMvPolynomialCondition_74 (max c 1) B e := by
  intro F _ _ g S D t hg hS hD h0 h1
  let S₂ : Set (MvPolynomial (μ ⊕ ι) ℤ) :=
    rename Sum.inr '' S ∪ Set.range fun m => X (Sum.inl m) - X (Sum.inr (e m))
  have hS₂ : BoundedDegreeCondition_7 g S₂ := by
    rintro _ (⟨q, hq, rfl⟩ | ⟨m, rfl⟩)
    · exact boundedDegreeRename Sum.inr_injective (hS q hq)
    · exact boundedDegreeMvPolynomial_15 Sum.inl_ne_inr (le_of_max_le_right hg)
  have hMulEqMulNonneg_24 : AevalCondition_7 S₂ (Sum.elim (t ∘ e) t) := by
    rintro _ (⟨q, hq, rfl⟩ | ⟨m, rfl⟩)
    · simpa [aeval_rename] using h0 q hq
    · simp
  obtain ⟨S', D', hS', hD', h0Impl, h1Impl, hl⟩ := h F g S₂ (rename Sum.inr D) _
    (le_of_max_le_left hg) hS₂ (boundedDegreeRename Sum.inr_injective hD) hMulEqMulNonneg_24
    (by simpa [aeval_rename] using h1)
  refine ⟨S', D', hS', hD', h0Impl, h1Impl, fun p _ K _ _ _ y hy => ?_⟩
  obtain ⟨x, ⟨hx0, hx1⟩, rfl⟩ := hl p K y hy
  refine ⟨x ∘ Sum.inr, ⟨fun q hq => ?_, ?_⟩, funext fun m => ?_⟩
  · simpa [aeval_rename] using hx0 _ (Or.inl ⟨q, hq, rfl⟩)
  · simpa [aeval_rename] using hx1
  · exact (sub_eq_zero.1 (by simpa using hx0 _ (Or.inr ⟨m, rfl⟩))).symm

private theorem cardInl_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (hE : LiftCondition_109 G) (n : ℕ)
    (μ : Type) [Fintype μ] :
    CharZeroMvPolynomialCondition_74 (2 * (card μ + n)) G^[n] (Sum.inl : μ → μ ⊕ Fin n) := by
  induction n with
  | zero => exact renameInjective _ (Equiv.sumEmpty μ (Fin 0)).symm
  | succ n ih =>
    let φ : Option (μ ⊕ Fin n) ≃ μ ⊕ Fin (n + 1) :=
      (Equiv.optionEquivSumPUnit.{0} (μ ⊕ Fin n)).trans <|
      (Equiv.sumAssoc _ _ _).trans <| Equiv.sumCongr (Equiv.refl μ) <|
        (Equiv.optionEquivSumPUnit.{0} (Fin n)).symm.trans (finSuccEquiv n).symm
    have hstepImpl : CharZeroMvPolynomialCondition_74 (card (μ ⊕ Fin n) + card (Option (μ ⊕ Fin n))) G some :=
      hE (μ ⊕ Fin n)
    have h := hSHD_3 ih (hSHD_3 hstepImpl (renameInjective _ φ)
      fun _ hg => hg) fun g hg => by
        have := mulStrictBound_39 hG g
        simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin] at hg
        simp only [Function.comp_apply, id_eq]
        omega
    have hfunImpl : (φ ∘ some) ∘ (Sum.inl : μ → μ ⊕ Fin n) = Sum.inl := funext fun _ => by simp [φ]
    rw [hfunImpl] at h
    refine hSHD_4 h ?_ fun g _ => (Function.iterate_succ_apply G n g).ge
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    omega

theorem cardEquiv_2 : LiftConditionCondition_2 := by
  intro G G' hJImpl hE μ ι _ _ e
  have hG := hJImpl.1
  let φ : μ ⊕ Fin (card ι) ≃ μ ⊕ ι := Equiv.sumCongr (Equiv.refl μ) (Fintype.equivFin ι).symm
  have h₁ := hSHD_3 (cardInl_3 hG hE (card ι) μ) (renameInjective _ φ)
    fun _ hg => hg
  have hfunImpl : φ ∘ (Sum.inl : μ → μ ⊕ Fin (card ι)) = Sum.inl := funext fun _ => rfl
  rw [hfunImpl] at h₁
  have hLogIdentity_63 : CharZeroMvPolynomialCondition_74 (card μ + card ι) G (Equiv.refl ι) :=
    hSHD_4 (renameInjective _ (Equiv.refl ι)) le_rfl fun g _ =>
      (by have := mulStrictBound_39 hG g; simp only [id_eq]; omega)
  have h₂ := hSHD_3 (maxInProof_105 e h₁) hLogIdentity_63 fun g hg => by
    have := mulStrictBound_39 hG g
    exact max_le (by omega) (by omega)
  refine hSHD_4 h₂ le_rfl fun g hg => ?_
  have hg' : g ≤ G g := by have := mulStrictBound_39 hG g; omega
  have hmono := hG.1.monotone_iterate_of_le_map hg'
  have hPowEqLeTrans_5 : G g ≤ G^[99] g := by simpa using hmono (show 1 ≤ 99 by norm_num)
  calc ((G^[card ι] ∘ id) ∘ G) g = G^[card ι + 1] g := (Function.iterate_succ_apply G _ g).symm
    _ ≤ G^[G^[99] g] g := hmono (by have := mulStrictBound_39 hG g; omega)
    _ ≤ G' g := by simpa [jump] using hJImpl.2 g

end Arithmetic.CurveReduction.EffectiveFormImpl

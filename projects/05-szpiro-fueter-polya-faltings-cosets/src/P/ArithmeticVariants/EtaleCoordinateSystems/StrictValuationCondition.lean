module
public import P.ArithmeticVariants.EtaleCoordinateSystems.LiftCondition
public import P.EffectiveVojtaInequality.UltrafilterFrames.Trans
public import P.EffectiveVojtaInequality.SizeArithmetic.EraseFinsupp

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl
open AbcStatement MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.SpaceAnalyticAtCondition
open Fintype (card)

private def elimInProof_143 {E : FieldCharZeroCharZeroQuotData} {γ : Type} (c : γ → E.K) (s : Finset E.τ) : γ ⊕ s → E.K :=
  Sum.elim c fun i => E.y i

private theorem bStrictBound_2 {G : ℕ → ℕ} (hG : ValuationCondition G) (x : ℕ) : x < G x :=
  calc x < x + 2 := by omega
    _ ≤ (x + 2) ^ (x + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G x := hG.2 x

private theorem addBound_129 {G : ℕ → ℕ} (hG : ValuationCondition G) (x : ℕ) : 2 * x + 2 ≤ G x :=
  calc 2 * x + 2 ≤ (x + 2) ^ 2 := by nlinarith
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G x := hG.2 x

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨h1, h2⟩, h3⟩ := hx
  exact ⟨H, hH, ⟨h1.trans h, h2.trans (Nat.pow_le_pow_right two_pos h)⟩, h3⟩

private theorem strictInProof_2 {E : FieldCharZeroCharZeroQuotData} {O : ValuationSubring E.K} {strict : Prop} {D : Derivation ℚ E.K E.K}
    {L L' : Set E.K} {g g' : ℕ} (h : AlgOfSizeStrictCondition E O strict D L g) (hL : L' ⊆ L) (hg : g' ≤ g) :
    AlgOfSizeStrictCondition E O strict D L' g' :=
  fun f hf hs => h f (hL hf) (algOfSize hg hs)

private theorem algOfSizeElim_3 {E : FieldCharZeroCharZeroQuotData} {g m : ℕ} {γ : Type} [Fintype γ] {c : γ → E.K} (hF : E.FamImpl g c)
    (hm : 2 * g + 1 ≤ m) (s : Finset E.τ) (l : γ ⊕ s) : AlgOfSize m E.y (elimInProof_143 c s l) := by
  rcases l with i | ⟨j, -⟩
  · exact algOfSize (by omega) (hF.2.2 i)
  · exact algOfSize (by omega) (SizeCalculus.AlgOfSizeNatAbsCondition_2.algOfSize_10 E.y j)

private theorem famElim {E : FieldCharZeroCharZeroQuotData} {g m : ℕ} {γ : Type} [Fintype γ] {c : γ → E.K} (hF : E.FamImpl g c)
    (hm : 2 * g + 1 ≤ m) (s : Finset E.τ) : E.FamImpl m (elimInProof_143 c s) := by
  refine ⟨hF.1.trans (by omega), ?_, algOfSizeElim_3 hF hm s⟩
  rw [Fintype.card_sum, Fintype.card_coe]
  have := hF.2.1
  have := hF.1
  have := Finset.card_le_univ s
  omega

private theorem famGtElim {E : FieldCharZeroCharZeroQuotData} {g m : ℕ} {γ : Type} [Fintype γ] {c : γ → E.K} (hF : E.FamImpl g c)
    (hm : 2 * g + 1 ≤ m) [DecidableEq E.τ] {a : E.τ} {s : Finset E.τ} (ha : a ∉ s) :
    E.FamImpl m (fun o : Option (γ ⊕ s) => o.elim (E.y a) (elimInProof_143 c s)) := by
  refine ⟨hF.1.trans (by omega), ?_, ?_⟩
  · rw [Fintype.card_option, Fintype.card_sum, Fintype.card_coe]
    have := hF.2.1
    have := hF.1
    have h := Finset.card_le_univ (insert a s)
    rw [Finset.card_insert_of_notMem ha] at h
    omega
  · rintro (_ | l)
    · exact algOfSize (by omega) (SizeCalculus.AlgOfSizeNatAbsCondition_2.algOfSize_10 E.y a)
    · exact algOfSizeElim_3 hF hm s l

private theorem genBound_11 {E : FieldCharZeroCharZeroQuotData} {γ : Type} (c : γ → E.K) (s : Finset E.τ) :
    gen c ≤ gen (elimInProof_143 c s) :=
  IntermediateField.adjoin_le_iff.2 fun _ ⟨i, hi⟩ =>
    IntermediateField.subset_adjoin _ _ ⟨Sum.inl i, hi⟩

private theorem genBound_12 {E : FieldCharZeroCharZeroQuotData} {γ : Type} (c : γ → E.K) :
    gen (elimInProof_143 c ∅) ≤ gen c := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro _ ⟨i | ⟨j, hj⟩, rfl⟩
  · exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  · exact absurd hj (Finset.notMem_empty j)

private theorem genBound_10 {E : FieldCharZeroCharZeroQuotData} {γ : Type} (c : γ → E.K) [DecidableEq E.τ] (a : E.τ)
    (s : Finset E.τ) : gen (elimInProof_143 c (insert a s)) ≤ gen (fun o : Option (γ ⊕ s) => o.elim (E.y a) (elimInProof_143 c s)) := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro _ ⟨i | ⟨j, hj⟩, rfl⟩
  · exact IntermediateField.subset_adjoin _ _ ⟨some (Sum.inl i), rfl⟩
  · rcases Finset.mem_insert.1 hj with rfl | hj
    · exact IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩
    · exact IntermediateField.subset_adjoin _ _ ⟨some (Sum.inr ⟨j, hj⟩), rfl⟩

private theorem genBound_9 {E : FieldCharZeroCharZeroQuotData} {γ : Type} (c : γ → E.K) [DecidableEq E.τ] {a : E.τ}
    {s : Finset E.τ} (ha : IsAlgebraic (gen (elimInProof_143 c s)) (E.y a)) :
    gen (elimInProof_143 c (insert a s)) ≤ intermediateFieldInProof_56 (gen (elimInProof_143 c s)) := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro _ ⟨i | ⟨j, hj⟩, rfl⟩
  · exact kLeIntermediateField _ (IntermediateField.subset_adjoin _ _ ⟨Sum.inl i, rfl⟩)
  · rcases Finset.mem_insert.1 hj with rfl | hj
    · exact intermediateFieldIffIsAlgebraic_3.2 ha
    · exact kLeIntermediateField _ (IntermediateField.subset_adjoin _ _ ⟨Sum.inr ⟨j, hj⟩, rfl⟩)

private theorem isAlgebraicIntermediateField {E : FieldCharZeroCharZeroQuotData} {ι : Type} {w : ι → E.K} (hy : ∀ i, E.y i ∈ gen w) {g : ℕ}
    {f : E.K} (hf : AlgOfSize g E.y f) : IsAlgebraic (gen w) f := by
  have h0 : IsAlgebraic (Algebra.adjoin ℚ (Set.range E.y)) f := by
    obtain ⟨H, hH0, -, hH⟩ := hf
    by_contra hna
    have hind : AlgebraicIndependent ℚ fun o : Option E.τ => o.elim f E.y :=
      AlgebraicIndependent.option_iff.2 ⟨E.indep, hna⟩
    have hmapImpl : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
      (algebraicIndependent_iff.1 hind) _ (by rw [MvPolynomial.aeval_map_algebraMap]; exact hH)
    exact hH0 (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using hmapImpl))
  have hle : Algebra.adjoin ℚ (Set.range E.y) ≤ (gen w).toSubalgebra :=
    Algebra.adjoin_le fun _ ⟨i, hi⟩ => hi ▸ hy i
  exact IsAlgebraic.tower_top_of_subalgebra_le hle h0

theorem strictValuationCondition : LiftProCondition_2 := by
  intro G G' hJImpl hA hS E _ O g γ _ c hq hF strict D hB
  classical
  have hG : ValuationCondition G := hJImpl.1
  have hlt : ∀ x, x < G x := bStrictBound_2 hG
  have key : ∀ s : Finset E.τ, ∀ ℓ, 2 * g + 1 ≤ ℓ → G^[2 * s.card] ℓ ≤ G' g →
      ∃ D₁ : Derivation ℚ E.K E.K, (∀ x ∈ gen c, D₁ x = D x) ∧
        AlgOfSizeStrictCondition E O strict D₁ (gen (elimInProof_143 c s)) ℓ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro ℓ _ hℓ
      exact ⟨D, fun _ _ => rfl, strictInProof_2 hB (genBound_12 c) (by simpa using hℓ)⟩
    | insert a s ha ih =>
      intro ℓ strictInProof_9 hℓ
      have h1 : ℓ ≤ G ℓ := (hlt ℓ).le
      have h2 : G ℓ ≤ G (G ℓ) := (hlt _).le
      have hDecIdentity : G^[2 * s.card] (G (G ℓ)) ≤ G' g := by
        rw [Finset.card_insert_of_notMem ha, show 2 * (s.card + 1) = 2 * s.card + 1 + 1 by ring,
          Function.iterate_succ_apply, Function.iterate_succ_apply] at hℓ
        exact hℓ
      obtain ⟨D₁, hPowBound_73, hB₁⟩ := ih (G (G ℓ)) (strictInProof_9.trans (h1.trans h2)) hDecIdentity
      by_cases halg : IsAlgebraic (gen (elimInProof_143 c s)) (E.y a)
      · refine ⟨D₁, hPowBound_73, ?_⟩
        have hC := hA E O ℓ _ (elimInProof_143 c s) hq (famElim hF strictInProof_9 s) strict D₁ (strictInProof_2 hB₁ le_rfl h2)
        exact strictInProof_2 hC (fun x hx => intermediateFieldIffIsAlgebraic_3.1 (genBound_9 c halg hx)) le_rfl
      · have hC := hA E O (G ℓ) _ (elimInProof_143 c s) hq (famElim hF (strictInProof_9.trans h1) s) strict D₁ hB₁
        obtain ⟨D₂, hPowBound_75, hB₂⟩ := hS E O ℓ (γ ⊕ s) (fun o => o.elim (E.y a) (elimInProof_143 c s))
          (famGtElim hF strictInProof_9 ha) halg strict D₁ hC
        exact ⟨D₂, fun x hx => (hPowBound_75 x (genBound_11 c s hx)).trans (hPowBound_73 x hx),
          strictInProof_2 hB₂ (genBound_10 c a s) le_rfl⟩
  have hmono : Monotone fun n => G^[n] g := hG.1.monotone_iterate_of_le_map (hlt g).le
  have hn : card E.τ ≤ g := hF.1
  have hfin : G^[2 * (Finset.univ : Finset E.τ).card] (G (2 * g + 1)) ≤ G' g := by
    rw [Finset.card_univ, ← Function.iterate_succ_apply]
    calc G^[(2 * card E.τ).succ] (2 * g + 1) ≤ G^[(2 * card E.τ).succ] (G g) :=
          (hG.1.iterate _) (by have := addBound_129 hG g; omega)
      _ = G^[2 * card E.τ + 2] g := (Function.iterate_succ_apply _ _ _).symm
      _ ≤ G^[G^[99] g] g := hmono (by
          have hPowEqLeTrans_5 : G^[1] g ≤ G^[99] g := hmono (by norm_num)
          have := addBound_129 hG g
          simp only [Function.iterate_one] at hPowEqLeTrans_5
          omega)
      _ = jump G g := rfl
      _ ≤ G' g := by simpa using hJImpl.2 g
  obtain ⟨D₁, hPowBound_73, hB₁⟩ := key Finset.univ (G (2 * g + 1)) (hlt _).le hfin
  have hC := hA E O (2 * g + 1) _ (elimInProof_143 c Finset.univ) hq (famElim hF le_rfl _) strict D₁ hB₁
  refine ⟨D₁, hPowBound_73, fun f _ hf => hC f ?_ (algOfSize (by omega) hf)⟩
  exact isAlgebraicIntermediateField
    (fun i => IntermediateField.subset_adjoin _ _ ⟨Sum.inr ⟨i, Finset.mem_univ i⟩, rfl⟩) hf

end Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl

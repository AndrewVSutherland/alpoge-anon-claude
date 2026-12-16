module
public import P.EffectiveVojtaInequality.IteratedDerivatives.LiftCondition2
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.IteratedDerivatives
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.EffectiveLogDerivatives
open Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData (matrixNeNatAbs)
open Fintype (card)

private theorem boundedDegree {σ : Type} {g h : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P)
    (hgh : g ≤ h) : Bounded h P :=
  ⟨hP.1.trans hgh, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hgh)⟩

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g h : ℕ}
    (hx : AlgOfSize g y x) (hgh : g ≤ h) : AlgOfSize h y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, boundedDegree hb hgh, he⟩

private theorem algOfSize_2 {τ K : Type} [CommRing K] (y : τ → K) {h : ℕ} (hh : 1 ≤ h) :
    AlgOfSize h y 0 := by
  refine ⟨X none, X_ne_zero _, boundedDegree ⟨?_, ?_⟩ hh, by simp⟩
  · simp [totalDegree_X]
  · rw [support_X]
    simp

private abbrev indepInProof_4 (X : EtaleCoordinates) (hX : AlgebraicIndependent ℚ X.y) : FieldCharZeroCharZeroQuotData where
  K := X.K
  τ := Fin X.m ⊕ Fin X.s
  y := X.y
  indep := hX

private theorem algOfSize_13 {G : ℕ → ℕ} (hD : SizeCalculus.DerivationFamCondition G) (X : EtaleCoordinates) {g h : ℕ}
    (hX : X.CardNatAbsCondition g) (hgh : g ≤ h) (D : Derivation ℚ X.K X.K) (hκ : ∀ y ∈ X.κ, D y = 0)
    (hT : ∀ i, AlgOfSize g X.y (D (X.T i))) {x : X.K} (hx : AlgOfSize h X.y x) :
    AlgOfSize (G h) X.y (D x) := by
  have hS : SizedImpl g X.toFieldCharZeroCharZeroContractionData X.y X.c X.w := hX
  have hcard : card (Fin X.m ⊕ Fin X.s) ≤ g := by
    have := hS.card_le
    omega
  refine hD (indepInProof_4 X hS.indep) h D x ⟨hcard.trans hgh, hcard.trans hgh, fun i => ?_⟩ hx
  cases i with
  | inl k =>
    have hmem : X.c (X.j k) ∈ X.κ := by
      rw [hS.base]
      exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
    have hpos : 1 ≤ card (Fin X.m ⊕ Fin X.s) := Fintype.card_pos_iff.2 ⟨.inl k⟩
    show AlgOfSize h X.y (D (X.y (.inl k)))
    simp only [EtaleCoordinates.y, Sum.elim_inl, Function.comp_apply, hκ _ hmem]
    exact algOfSize_2 _ (hpos.trans (hcard.trans hgh))
  | inr i => exact algOfSize (hT i) hgh

private theorem succIdentity_30 {K : Type} [Field K] [CharZero K] {m : ℕ}
    (u : Fin (m + 1) → Derivation ℚ K K) (x : K) :
    matrixNeNatAbs u x = u 0 (matrixNeNatAbs (fun j => u j.succ) x) := by
  simp only [matrixNeNatAbs, List.ofFn_succ, List.prod_cons]
  rfl

private theorem xIdentity_226 {K : Type} [Field K] [CharZero K] (u : Fin 0 → Derivation ℚ K K)
    (x : K) : matrixNeNatAbs u x = x := by
  simp [matrixNeNatAbs]

private theorem derivationAlgOfSize {G : ℕ → ℕ} (hG : ValuationCondition G) (hD : SizeCalculus.DerivationFamCondition G) (X : EtaleCoordinates) {g : ℕ}
    (hX : X.CardNatAbsCondition g) : ∀ (n : ℕ) (u : Fin n → Derivation ℚ X.K X.K) (x : X.K),
      (∀ a, (∀ y ∈ X.κ, u a y = 0) ∧ ∀ i, AlgOfSize g X.y (u a (X.T i))) →
        AlgOfSize g X.y x → AlgOfSize (G^[n] g) X.y (matrixNeNatAbs u x)
  | 0, u, x, _, hx => by
    rw [xIdentity_226]
    exact hx
  | n + 1, u, x, hu, hx => by
    rw [succIdentity_30, Function.iterate_succ_apply']
    exact algOfSize_13 hD X hX (hG.bLePow n g) (u 0) (hu 0).1 (hu 0).2
      (derivationAlgOfSize hG hD X hX n (fun j => u j.succ) x (fun a => hu a.succ) hx)

theorem liftCondition_157 : LiftCondition_112 := by
  intro G G' hJImpl hL X g m u x hX hm hu hx
  have hD : SizeCalculus.DerivationFamCondition G := hL.2.2.2.2.2.2.2.1
  refine algOfSize (derivationAlgOfSize hJImpl.1 hD X hX m u x hu hx) ?_
  calc G^[m] g ≤ jump G g := hJImpl.1.powLeJump_2 (hm.trans (hJImpl.1.bLePow 99 g))
    _ ≤ G' g := hJImpl.2 g

end Arithmetic.V.EffectiveLogDerivatives.IteratedDerivatives

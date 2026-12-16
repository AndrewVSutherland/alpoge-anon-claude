import P.SiegelModularVarieties.AnalyticZeroLoci.YUConditionMatrixConditionCondition
import P.SiegelModularVarieties.AnalyticZeroLoci.TotalDegreeHomBind

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.Z.TransLeTransEqTheory
open MvPolynomial PureShimuraBounds.AckLeAckLtAckRightTheory
open PureShimura.Z (Yv)
open scoped Classical

theorem pIdentityContainsSpecialLinear (eisensteinSeriesUpperHalfPlane : AlgebraicNumbersIdealCondition) (ilImpl : K.ContainsSpecialLinearCardCondition) (he : K.MatrixMvPolynomialCondition_9) (coeffEqSign : K.SubringAddSubmonoidCondition) : TotalDegreeSubringCondition := fun s κ _ η I R b n pr a₁ a₂ S Q d₁ d₂ ⟨m, h⟩ => by
  obtain ⟨c₁, rfl⟩ := pIdentity_30 d₁
  obtain ⟨c₂, rfl⟩ := pIdentity_30 d₂
  have y := eisensteinSeriesUpperHalfPlane s κ η I R b n pr
  have factorialBoundIdentity : ∀ k, ContainsSpecialLinearImpl (A k R) := fun k => le_trans b (rBound_3 k R)
  have l : 2 ≤ A 11 R := le_trans (by omega) (show 65536 ≤ _ from factorialBoundIdentity 11)
  have l1 := one_le_two.trans l
  have r := rBound_3 11 R
  let α := ((κ → Fin (R + 1)) → ℂ) × ((κ → Fin (R + 1)) → ℂ)
  have boxSubmoduleZMod : Fintype.card S ≤ R := (Fintype.card_subtype_le _).trans n
  have e0 : contDiffAtEqFderiv ℂ α = (R + 1) ^ Fintype.card κ + (R + 1) ^ Fintype.card κ := (Fintype.card_congr
    (.refl ((κ → Fin (R + 1)) × Unit ⊕ (κ → Fin (R + 1)) × Unit))).trans (by simp)
  have e1 : contDiffAtEqFderiv ℂ (Option S → ℂ) = Fintype.card S + 1 := (Fintype.card_congr (.refl (Option S × Unit))).trans (by simp)
  have e2 : contDiffAtEqFderiv ℂ (κ → ℂ) = Fintype.card κ := Fintype.card_congr (Equiv.prodPUnit κ)
  have e3Impl : contDiffAtEqFderiv ℂ (α × (Option S → ℂ)) = contDiffAtEqFderiv ℂ α + contDiffAtEqFderiv ℂ (Option S → ℂ) := Fintype.card_sum
  have e4 : contDiffAtEqFderiv ℂ ((α × (Option S → ℂ)) × (κ → ℂ)) = contDiffAtEqFderiv ℂ (α × (Option S → ℂ)) + contDiffAtEqFderiv ℂ (κ → ℂ) := Fintype.card_sum
  have n0 : contDiffAtEqFderiv ℂ ((α × (Option S → ℂ)) × (κ → ℂ)) ≤ A 11 R := by
    have := derivIdealSheafIterate_pow_le (a := R + 1) (b := Fintype.card κ) (x := R) (by omega) (by omega)
    have := bLePow_2 R
    have := idealLeValuationBound (finrankEqSubmodule R)
    rw [e4, e3Impl, e2, e1, e0]
    exact le_trans (show _ ≤ finrankEqSubmodule (finrankEqSubmodule R) by nlinarith) ((powBoundUnfold (k := 2) b).trans (monotoneInProof_5 (by omega) R))
  have co := submoduleSubmodule_2.co (α := (α × (Option S → ℂ)) × (κ → ℂ)) l1
  have v : ∀ j, submoduleSubmodule_2 (A 11 R) fun p : (α × (Option S → ℂ)) × (κ → ℂ) => p.2 j := fun j => (co (Sum.inr (j, ())) :)
  have x : ∀ j, submoduleSubmodule_2 (A 11 R) fun p : (α × (Option S → ℂ)) × (κ → ℂ) => p.1.2 j := fun j => (co (Sum.inl (Sum.inr (j, ()))) :)
  have p1 := submoduleSubmodule_2.mNePolynomial n0 l (n.trans r) v r (c := fun p => p.1.1.1) fun j => (co (Sum.inl (Sum.inl (Sum.inl (j, ())))) :)
  have p2 := submoduleSubmodule_2.mNePolynomial n0 l (n.trans r) v r (c := fun p => p.1.1.2) fun j => (co (Sum.inl (Sum.inl (Sum.inr (j, ())))) :)
  have p3Impl := submoduleSubmodule_2.mul (n0.trans (xLePow_2 28 _)) (l.trans (xLePow_2 28 _)) ((x none).mono (xLePow_2 28 _)) p1
  have u : ∀ k ≤ 99, finrankEqSubmodule^[k] (A 11 R) ≤ A 12 R := fun k h => (powBoundUnfold (factorialBoundIdentity 11)).trans_eq (addIdentity_4 1 11 R)
  have r1 : A 11 R ≤ A 12 R := monotoneInProof_5 (by omega) R
  have z := submoduleSubmodule_2.aevalIff (α := (α × (Option S → ℂ)) × (κ → ℂ)) (l1.trans r1)
  have toNNRealSubmodule := (Nat.le_add_right _ _).trans (e4.ge.trans n0)
  have yz := Set.ext_iff.1 ((congrArg (zeroLocus ℂ) y).trans (zeroLocus_span _))
  have D := impContainsSpecialLinearGt coeffEqSign (factorialBoundIdentity 12) (toNNRealSubmodule.trans r1) (e2.trans_le (n.trans (r.trans r1)))
    (S := fun p : (α × (Option S → ℂ)) × (κ → ℂ) => p.2 ∈ Yv η ∧ eval p.2 (mNePolynomial R p.1.1.2) ≠ 0 ∧
      p.1.2 none * eval p.2 (mNePolynomial R p.1.1.1) = eval p.2 (mNePolynomial R p.1.1.2) ∧ ∀ j : S, p.1.2 (some j) = p.2 j) fun _ p _ p' q k =>
    ⟨(yz _).2 fun f t => (((submoduleSubmodule_2.ev n0 l (n.trans r) v t.2).mono (u 28 (by omega))).eq z q).1 ((yz _).1 k.1 f t),
    ((p2.mono (u 28 (by omega))).eq z q).not.1 k.2.1,
    ((p3Impl.mono ((Function.iterate_add_apply finrankEqSubmodule 8 28 _).ge.trans (u _ (by omega)))).eq (p2.mono (u 28 (by omega))) q).1 k.2.2.1,
    fun j => (((x (some j)).mono r1).eq ((v j).mono r1) q).1 (k.2.2.2 j)⟩
  rw [addIdentity_4] at D
  have r2 : A 11 R ≤ A (1 + 12) R := monotoneInProof_5 (by omega) R
  have n2Impl : Fintype.card (Option S) ≤ A (1 + 12) R := Fintype.card_option.trans_le (e1.ge.trans ((Nat.le_add_left _ _).trans (e3Impl.ge.trans (toNNRealSubmodule.trans r2))))
  have G := ((ilImpl α (Option S) _ _ (c₁, c₂) (factorialBoundIdentity _) ((Nat.le_add_right _ _).trans (e3Impl.ge.trans (toNNRealSubmodule.trans r2))) n2Impl D).2 _ (Set.mem_insert _ _)).1
  rw [addIdentity_4] at G
  obtain ⟨B, hB⟩ := mulMemVanishingIdeal m (T := {x | ∃ y, y ∈ Yv η ∧ eval y (mNePolynomial R c₂) ≠ 0 ∧ x none * eval y (mNePolynomial R c₁) = eval y (mNePolynomial R c₂) ∧
    ∀ j : S, x (some j) = y j}) fun x ⟨y, k1Impl, k2Impl, k3, k4⟩ =>
      ⟨eval y (mNePolynomial R c₁) / eval y (mNePolynomial R c₂), by rw [← mul_div_assoc, k3, div_self k2Impl], by rw [funext k4]; exact h y k1Impl k2Impl⟩
  obtain ⟨B, B1Impl, B2Impl⟩ := mvPolynomialIdentity (n2Impl.trans (monotoneInProof_5 (by omega) R)) he (factorialBoundIdentity _) G none hB
  rw [addIdentity_4] at B1Impl
  obtain ⟨Q', q1Impl, q2Impl, q3Impl, q4Impl⟩ := evalEqZero_99 B1Impl B2Impl
  refine ⟨Q', ⟨q1Impl, fun y k1Impl k2Impl => q4Impl _ _ fun k3 => ⟨y, k1Impl, k2Impl, ?_, fun _ => rfl⟩⟩, q2Impl.trans ?_,
    fun i => (q3Impl i).trans (monotoneInProof_5 (by omega) R)⟩
  · exact (congrArg (· * _) (inv_div _ _)).trans (div_mul_cancel₀ _ (div_ne_zero_iff.1 k3).1)
  · exact ((Nat.le_mul_self _).trans ((idealLeValuationBound _).trans (powBoundUnfold (k := 1) (factorialBoundIdentity _)))).trans ((addIdentity_4 1 _ R).trans_le (monotoneInProof_5 (by omega) R))

end PureShimuraBounds.Z.TransLeTransEqTheory

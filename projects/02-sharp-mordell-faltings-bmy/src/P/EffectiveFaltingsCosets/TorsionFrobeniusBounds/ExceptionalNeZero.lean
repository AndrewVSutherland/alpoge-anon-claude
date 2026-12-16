module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.MvPolynomialIsHomogeneousCondition6Mono
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.NNeAddSubgroup
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.Empty
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.ExistsPointAevalCondition
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.AevalConditionStrictBound

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PointConditionCondition
open MvPolynomial Arithmetic.V.EffectiveForm

private theorem exceptionalGtAlgebraMap {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {e : ℕ} {v : σ → A}
    (h : Exceptional e v) : Exceptional e fun i => f (v i) := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, hb, (CharZeroMvPolynomialCondition.aevalIdentity_21 f.toIntAlgHom v H).trans (by rw [hz, map_zero])⟩

private theorem algOfSizeEmptyElim {τ F : Type} [CommRing F] {m : ℕ} {y : τ → F} {x : F}
    (h : Exceptional m fun _ : Unit => x) : AlgOfSize m y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  have hinj : Function.Injective (fun _ : Unit => (none : Option τ)) := fun _ _ _ => rfl
  refine ⟨rename (fun _ : Unit => (none : Option τ)) H,
    fun h0 => hH (rename_injective _ hinj (by rw [h0, map_zero])), hb.rename _, ?_⟩
  rw [aeval_rename]
  exact hz

private theorem aevalEqAlgebraMap_57 {σ A B : Type} [CommRing A] [CommRing B] [Algebra A B] (v : σ → A)
    (p : MvPolynomial σ ℤ) : aeval (fun i => algebraMap A B (v i)) p = algebraMap A B (aeval v p) :=
  CharZeroMvPolynomialCondition.aevalIdentity_21 (algebraMap A B).toIntAlgHom v p

private theorem mvPolynomialEqAeval_5 {n κ E A : Type} [CommRing E] [CommRing A] [Algebra E A] (c : κ → E)
    (y : n ⊕ Unit → A) (F : MvPolynomial (n ⊕ κ) ℤ) :
    aeval y (aeval (Sum.elim (fun l => X (Sum.inl l)) fun i => C (c i) : n ⊕ κ → MvPolynomial (n ⊕ Unit) E) F) =
      aeval (Sum.elim (fun l => y (Sum.inl l)) fun i => algebraMap E A (c i)) F := by
  refine (CharZeroMvPolynomialCondition.aevalIdentity_21 (aeval y : MvPolynomial (n ⊕ Unit) E →ₐ[E] A).toRingHom.toIntAlgHom
    _ F).symm.trans ?_
  refine congrArg (fun f => (aeval f : MvPolynomial (n ⊕ κ) ℤ →ₐ[ℤ] A) F) ?_
  funext j
  rcases j with l | i <;> simp

theorem exceptionalNeZero {G : ℕ → ℕ} (hG : ValuationCondition G) (hT : BallEtaleSizedIteratesData G) (errInProof_16 : MvPolynomialTotalDegreeCondition_14 G) (S : UltrafilterTendstoTendstoCharZero) {g m : ℕ}
    (hgm : g ≤ m) (hr : S.r + 1 ≤ m) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] {Z : S.G.Point K₀} {finiteIndexInProof_14 : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K₀}
    {T₀ : Finset (Fin (S.r + 1))} (hZImpl : S.AlgebraicIndependentAlgOfSize_2 g Z finiteIndexInProof_14 ζ T₀) {κ : Type} (c : κ → S.E)
    (hc : ∀ i, Exceptional m fun _ : Unit => c i)
    (F : MvPolynomial (Fin (S.r + 1) ⊕ κ) ℤ) (hF : Bounded m F)
    (hF0 : aeval (Sum.elim ζ fun i => algebraMap S.E K₀ (c i)) F ≠ 0) :
    ∃ (q : S.G.Point S.E) (x : Fin (S.r + 1) → S.E), S.ω.AevalCondition finiteIndexInProof_14 x ∧ q.SrcCompatAevalIffTgtData x ∧
      (∀ l, Exceptional (G^[6] m) fun _ : Unit => x l) ∧ aeval (Sum.elim x c) F ≠ 0 := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap S.E K₀).injective
  have monicInProof_33 : ∀ b, b ≤ G b := GCondition.bBound_2 hG
  set v₀ : Fin (S.r + 1) ⊕ κ → K₀ := Sum.elim ζ fun i => algebraMap S.E K₀ (c i) with hv₀
  set inv₀ : K₀ := (aeval v₀ F)⁻¹ with aevalInProof_104
  let v : Fin (S.r + 1) ⊕ Unit → K₀ := Sum.elim ζ fun _ => inv₀
  let t : T₀ → AlgebraicClosure K₀ := fun s => algebraMap K₀ (AlgebraicClosure K₀) (ζ s)
  let w : Fin (S.r + 1) ⊕ Unit → AlgebraicClosure K₀ := fun j => algebraMap K₀ (AlgebraicClosure K₀) (v j)
  obtain ⟨hind, hclos, hsize⟩ :=
    GConditionCondition_2.algebraicIndependentEmpty S (Ω := AlgebraicClosure K₀) hZImpl.2.2.1 hZImpl.2.2.2
  let E : FieldCharZeroCharZeroQuotData := FieldCharZeroCharZeroQuotData.mk (AlgebraicClosure K₀) (Empty ⊕ T₀)
    (GConditionCondition_2.emptyInProof_4 S (Ω := AlgebraicClosure K₀) ζ T₀) hind
  have hinv : AlgOfSize (G m) (GConditionCondition_2.emptyInProof_4 S (Ω := AlgebraicClosure K₀) ζ T₀)
      (algebraMap K₀ (AlgebraicClosure K₀) inv₀) := by
    refine (hT.1.2.1 E m (Fin (S.r + 1) ⊕ κ)).1 (fun j => algebraMap K₀ (AlgebraicClosure K₀) (v₀ j)) _
      (fun j => ?_) ⟨1, F, boundedDegreeMvPolynomial_2 m, hF, ?_, ?_⟩
    · rcases j with l | i
      · exact (hsize l).mono hgm
      · change AlgOfSize m _ (algebraMap K₀ (AlgebraicClosure K₀) (algebraMap S.E K₀ (c i)))
        rw [← IsScalarTower.algebraMap_apply]
        exact algOfSizeEmptyElim (exceptionalGtAlgebraMap (algebraMap S.E (AlgebraicClosure K₀)) (hc i))
    · rw [aevalEqAlgebraMap_57]
      exact (map_ne_zero _).2 hF0
    · rw [aevalEqAlgebraMap_57, map_one, ← map_mul, aevalInProof_104, mul_inv_cancel₀ hF0, map_one]
  have hw : ∀ j, AlgOfSize (G m) (GConditionCondition_2.emptyInProof_4 S (Ω := AlgebraicClosure K₀) ζ T₀) (w j) := by
    rintro (l | ⟨⟩)
    · exact (hsize l).mono (hgm.trans (monicInProof_33 m))
    · exact hinv
  have hcard : Fintype.card Empty + Fintype.card T₀ + Fintype.card (Fin (S.r + 1) ⊕ Unit) ≤ G m := by
    have h1 : T₀.card ≤ S.r + 1 := by simpa using Finset.card_le_univ T₀
    have h2 : 2 * m + 2 ≤ G m := le_trans (by nlinarith)
      ((Nat.pow_le_pow_right (by omega : 0 < m + 2) (by omega : 2 ≤ m + 2)).trans (hG.2 m))
    simp only [Fintype.card_empty, Fintype.card_coe, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    omega
  obtain ⟨a, ha0, hSubmoduleIdentity_13, ha⟩ := errInProof_16 (G m) (AlgebraicClosure K₀) S.E Empty T₀ (Fin (S.r + 1) ⊕ Unit)
    (fun i => i.elim) t w hcard hind hclos hw
  obtain ⟨cg, hcg, hAlgebraicClosure_16⟩ := UltrafilterTendstoTendstoCharZero.evalNeZero_38 ha0 hSubmoduleIdentity_13
  obtain ⟨w', hAlgebraicClosure_13, hspImpl⟩ := ha (G (G m)) cg (hG.1 (monicInProof_33 m)) hcg hAlgebraicClosure_16
  have hspec : ∀ q : MvPolynomial (Fin (S.r + 1) ⊕ Unit) S.E, aeval v q = 0 → aeval w' q = 0 := fun q hq => by
    have h := hspImpl (rename Sum.inr q) (by
      rw [aeval_rename]
      exact (CharZeroMvPolynomialCondition.aevalIdentity_21 (IsScalarTower.toAlgHom S.E K₀ (AlgebraicClosure K₀)) v q).trans
        (by rw [hq, map_zero]))
    rw [aeval_rename] at h
    exact h
  obtain ⟨hΛ, hIdealIdentity_8, hρ⟩ := hZImpl.1
  have hxo : w' (Sum.inl finiteIndexInProof_14) = 1 := by
    have h := hspec (X (Sum.inl finiteIndexInProof_14) - 1) (by simp [v, hIdealIdentity_8])
    rw [map_sub, aeval_X, map_one] at h
    exact sub_eq_zero.1 h
  have aevalInProof_91 : ∀ i, aeval (fun l => w' (Sum.inl l)) (S.ρ i) = 0 := fun i => by
    have h := hspec (rename Sum.inl (map (algebraMap S.k S.E) (S.ρ i))) (by
      rw [aeval_rename, aeval_map_algebraMap]
      exact hρ i)
    rw [aeval_rename, aeval_map_algebraMap] at h
    exact h
  obtain ⟨q, hq⟩ := LogForms.Point.existsPoint (ω := S.ω) S.homogeneous aevalInProof_91
    ⟨finiteIndexInProof_14, hΛ, show w' (Sum.inl finiteIndexInProof_14) ≠ 0 by rw [hxo]; exact one_ne_zero⟩
  refine ⟨q, fun l => w' (Sum.inl l), ⟨hΛ, hxo, aevalInProof_91⟩, hq, fun l => ?_, ?_⟩
  · have h3 : G^[3] m ≤ G^[6] m := Function.monotone_iterate_of_id_le monicInProof_33 (by norm_num) m
    exact (GConditionCondition_2.exceptionalGtX (hAlgebraicClosure_13 (Sum.inl l))).mono h3
  ·
    let P : MvPolynomial (Fin (S.r + 1) ⊕ Unit) S.E :=
      aeval (Sum.elim (fun l => X (Sum.inl l)) fun i => C (c i)) F
    have h := hspec (P * X (Sum.inr ()) - 1) (by
      rw [map_sub, map_mul, aeval_X, map_one, mvPolynomialEqAeval_5]
      exact sub_eq_zero.2 (mul_inv_cancel₀ hF0))
    rw [map_sub, map_mul, aeval_X, map_one, mvPolynomialEqAeval_5, sub_eq_zero] at h
    intro h0
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
    rw [show (Sum.elim (fun l => w' (Sum.inl l)) fun i => c i) = Sum.elim (fun l => w' (Sum.inl l)) c from rfl,
      h0, zero_mul] at h
    exact zero_ne_one h

end Corollaries.LogCotangent.PointConditionCondition

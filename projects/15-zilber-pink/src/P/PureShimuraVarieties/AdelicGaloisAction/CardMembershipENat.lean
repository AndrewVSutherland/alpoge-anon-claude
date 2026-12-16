import P.PureShimuraBounds.ComplexityPropagation.OfNatLeMono
import P.PureShimuraVarieties.RootsAndWeights.SubmoduleCenCondition
import P.PureShimuraVarieties.AdelicGaloisAction.TopK

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimuraBounds.ComplexityBounds.OfNotNotOfModuleFiniteTheory
open PureShimura Matrix PureShimura.LT PureShimura.LT.A PureShimura.L Complex Submodule PureShimura.matrixInProof_3.TopAdjoinIUnionTheory PureShimura.HeckeFrobenius.ProdInductionNonemptyIsAlgebraicTheory
variable {F G : Sc} {R : ℕ} {D : Dt} {c : MatrixMvPolynomialCondition D.n ℝ} {𝔱 U : CoeffConstantZeroCondition D.n}

theorem cenIdentity_2 (a : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0) : D.cenImpl 𝔱 = 𝔱 := Submodule.ext fun x => by
  rw [a x, Dt.cenImpl]
  simp only [mem_iInf, LinearMap.mem_ker, mulVecLin_apply]
  exact forall₂_congr fun b _ => by rw [mulVecDotProductEq, neg_eq_zero]

theorem matrixEqZero_15 : idealEqFinrank (0 : MatrixMvPolynomialCondition D.n ℚ) = 0 := funext fun _ => Rat.cast_zero
theorem matrixInProof_10 (x y : MatrixMvPolynomialCondition D.n ℚ) : idealEqFinrank (x + y) = idealEqFinrank x + idealEqFinrank y := funext fun _ => Rat.cast_add _ _
theorem coeSmulMapSmulEq (t : ℚ) (x : MatrixMvPolynomialCondition D.n ℚ) : idealEqFinrank (t • x) = (t : ℂ) • idealEqFinrank x := funext fun _ => Rat.cast_mul _ _
theorem integralBoundLeSpan_2 (h : SubringCoeffCondition R U) : integralBound U ≤ span ℂ {x ∈ integralBound U | submoduleInProof_32 R x} := integralBoundLeLinearMap.2 fun u m => by
  replace m := h m
  induction m using span_induction with
  | mem x p => exact subset_span ⟨integralBoundIff.2 p.1, fun i => algebraMapIff_2 (Rat.castHom ℂ) (p.2 i)⟩
  | zero => rw [matrixEqZero_15]; exact zero_mem _
  | add x y _ _ p q => rw [matrixInProof_10]; exact add_mem p q
  | smul t x _ p => rw [coeSmulMapSmulEq]; exact smul_mem _ _ p

theorem integralBoundBound_3 {V : CoeffConstantZeroCondition D.n} (h : U ≤ V) : integralBound U ≤ integralBound V := integralBoundLeLinearMap.2 fun _ m => integralBoundIff.2 (h m)

theorem aevalNeIdeal (r : SubmoduleCenCondition_2 F) (sl : submoduleInProof_25 R D.L) (b : matrixInProof_3.ContainsSpecialLinearImpl D c 𝔱) (ssImpl : SubringCoeffCondition R 𝔱) {x : MatrixMvPolynomialCondition D.n ℂ} (n : x ∉ integralBound 𝔱)
    (e : ∀ h ∈ integralBound 𝔱, ∃ l : ℂ, ad D.L ℂ h *ᵥ x = l • x) : ∃ s : ℂ, s ≠ 0 ∧ submoduleInProof_32 (F R) (s • x) := by
  choose! l hl using e
  exact (r D R 𝔱 c (fun t => l (idealEqFinrank t)) x ⊤ sl b.1 (cenIdentity_2 b.2.1) ssImpl n fun t m =>
    ⟨hl _ (integralBoundIff.2 m), IntermediateField.mem_top⟩).2.imp fun s p => ⟨p.1, p.2.1⟩

theorem cardMembership (g : WithTopCondition F G) (r : SubmoduleCenCondition_2 F) (ssImpl : SSImpl F) (b : MatrixContainsSpecialLinearCondition_2 R D c 𝔱) :
    (∀ U, matrixInProof_3.ValuationPrimesFinrankCondition c 𝔱 U → SubringCoeffCondition (G R) U) ∧ {U | matrixInProof_3.ValuationPrimesFinrankCondition c 𝔱 U}.encard ≤ G R := by
  classical
  obtain ⟨sd, b, st, -⟩ := b
  have sl : submoduleInProof_25 R D.L := ⟨sd.1, sd.2.1⟩
  have h := b.1
  have a := b.2.1
  obtain ⟨I, _, β, χ, e, s⟩ := wbImpl h a
  have y := comapIdentityIffSubmodule.2 h.2.2
  have mulIdentity_5 : ∀ U, matrixInProof_3.ValuationPrimesFinrankCondition c 𝔱 U → ∀ y ∈ integralBound U, ∀ j, β.repr y j ≠ 0 → β j ∉ integralBound 𝔱 → β j ∈ integralBound U := fun U u y m j d n =>
    comapEqValuation β (fun k f => ((s j).resolve_left n k f).elim fun t g => ⟨_, _, e t, g, fun _ => valueEqZero_49
      (fun r r' w w' => mulVecDotProductEq_4 (L := D.L) r w ▸ integralBoundIff.2 (u.2.1 r r' w w')) t.2⟩) m d
  refine ⟨fun U u => ?_, ?_⟩
  · obtain ⟨V, v0, v1⟩ : ∃ V : CoeffConstantZeroCondition D.n, (∀ t ∈ 𝔱, ∀ x ∈ U, ad D.L ℚ t *ᵥ x ∈ V) ∧
        ∀ W : CoeffConstantZeroCondition D.n, (∀ t ∈ 𝔱, ∀ x ∈ U, ad D.L ℚ t *ᵥ x ∈ W) → V ≤ W :=
      ⟨sInf {W | ∀ t ∈ 𝔱, ∀ x ∈ U, ad D.L ℚ t *ᵥ x ∈ W}, fun t p x q => mem_sInf.2 fun W w => w t p x q, fun W w => sInf_le w⟩
    have injectiveIdentity := u.1.1.2.1
    have valuationIff_5 := v1 U u.2.1
    have v2 : ∀ {t x}, t ∈ integralBound 𝔱 → x ∈ integralBound U → B D.L t x ∈ integralBound V :=
      valueEqZero_49 fun r r' w w' => mulVecDotProductEq_4 (L := D.L) r w ▸ integralBoundIff.2 (v0 r r' w w')
    have rtImpl : ∀ y ∈ integralBound U, ∀ j, β.repr y j ≠ 0 → β j ∉ integralBound 𝔱 → β j ∈ integralBound V := fun y m j d n => by
      by_contra z
      refine n (xMemIntegralBound_2 a fun t p => ?_)
      have k := v2 (integralBoundIff.2 p) (mulIdentity_5 U u y m j d n)
      have k' := e ⟨_, integralBoundIff.2 p⟩ j
      rw [k'] at k ⊢
      rw [of_not_not fun o => z ((smul_mem_iff _ o).1 k), zero_smul]
    have s1 : SubringCoeffCondition (F (F R)) V := (ssImpl D _ V V (sl.mono (le1Impl g.1 R))).1 (integralBoundLeLinearMap.2 (v1
      { carrier := {x | idealEqFinrank x ∈ span ℂ {x ∈ integralBound V | submoduleInProof_32 (F R) x}}
        zero_mem' := by rw [Set.mem_setOf_eq, matrixEqZero_15]; exact zero_mem _
        add_mem' := fun p q => by rw [Set.mem_setOf_eq, matrixInProof_10]; exact add_mem p q
        smul_mem' := fun t _ p => by rw [Set.mem_setOf_eq, coeSmulMapSmulEq]; exact smul_mem _ _ p }
      fun t p x q => show idealEqFinrank (ad D.L ℚ t *ᵥ x) ∈ span ℂ {x ∈ integralBound V | submoduleInProof_32 (F R) x} from coeffMemE β fun j d => by
        have n : β j ∉ integralBound 𝔱 := fun z => d (by
          rw [mulVecDotProductEq_4, co β (e ⟨_, integralBoundIff.2 p⟩), (smul_eq_zero.1 ((e ⟨_, integralBoundIff.2 p⟩ j).symm.trans
            (integralBoundEqZero_2 a (integralBoundIff.2 p) z))).resolve_right (β.ne_zero j), zero_mul])
        obtain ⟨k, mvPolynomialInProof, k1Impl⟩ := aevalNeIdeal r sl b st n fun t m => ⟨_, e ⟨t, m⟩ j⟩
        exact (smul_mem_iff _ mvPolynomialInProof).1 (subset_span ⟨smul_mem _ _ (rtImpl _ (integralBoundIff.2 (u.2.1 t p x q)) j d n), k1Impl⟩)))
    have s2 := ((ssImpl D _ V V (sl.mono (up g.1 R 0 2))).2.2.2 s1).2.2.1
    have du : D.aevalEqPolynomial V ≤ U := span_le.2 (by rintro _ ⟨x, p, x', q, rfl⟩; exact injectiveIdentity x (valuationIff_5 p) x' (valuationIff_5 q))
    have i1Impl : ∀ x ∈ U, ∀ v ∈ V, ad D.L ℚ x *ᵥ v ∈ V ⊔ D.aevalEqPolynomial V := fun x p v q => by
      obtain ⟨w, w', t, t', rfl⟩ := mem_sup.1 ((integralBoundIff (U := V ⊔ 𝔱)).1 (coeffMemE β fun j d => (em (β j ∈ integralBound 𝔱)).elim
        (integralBoundBound_3 le_sup_right ·) fun n => integralBoundBound_3 le_sup_left (rtImpl _ (integralBoundIff.2 p) j d n)))
      rw [addIdentity_2, add_mulVec]
      exact add_mem (mem_sup_right (subset_span ⟨w, w', v, q, rfl⟩)) (mem_sup_left (v0 t t' v (valuationIff_5 q)))
    have i2Impl : U ≤ V ⊔ D.aevalEqPolynomial V := u.1.2 _ (fun x p => sup_le (c := (V ⊔ D.aevalEqPolynomial V).comap (ad D.L ℚ x).mulVecLin)
      (i1Impl x (sup_le valuationIff_5 du p)) (span_le.2 (by
        rintro _ ⟨v, q, w, q', rfl⟩
        show ad D.L ℚ x *ᵥ ad D.L ℚ v *ᵥ w ∈ V ⊔ D.aevalEqPolynomial V
        rw [arithmeticEqMvPolynomial, mulVecDotProductEq v]
        exact add_mem (i1Impl _ (injectiveIdentity x (sup_le valuationIff_5 du p) v (valuationIff_5 q)) w q') (neg_mem (i1Impl _ (injectiveIdentity x (sup_le valuationIff_5 du p) w (valuationIff_5 q')) v q)))))
      fun w p => by
        rw [← neg_mem_iff, ← mulVecLinApplyMulVecMulVecEq h.1 p.2, ← comapIdentityIffSubmodule, comapIdentityIdentity_3]
        exact integralBoundBound_3 le_sup_left (v2 y (comapIdentityIffSubmodule.2 (wMembership u.1.1.2.2 w p.1)))
    exact i2Impl.trans (sup_le (le_trans s1 (span_mono fun x p => ⟨valuationIff_5 p.1, p.2.mono (g.valuationBound_10 R 2)⟩))
      (le_trans s2 (span_mono fun x p => ⟨du p.1, p.2.mono (g.valuationBound_10 R 3)⟩)))
  · have k : ∀ U U', matrixInProof_3.ValuationPrimesFinrankCondition c 𝔱 U → matrixInProof_3.ValuationPrimesFinrankCondition c 𝔱 U' → {j | β j ∈ integralBound U} = {j | β j ∈ integralBound U'} → U ≤ U' :=
      fun U U' u u' q => u.1.2 U' u'.1.1.2.1 fun w b => by
        rw [← neg_mem_iff, ← mulVecLinApplyMulVecMulVecEq h.1 b.2, ← comapIdentityIffSubmodule, comapIdentityIdentity_3]
        refine mem_comap.1 (coeffMemE β fun j d => mem_comap.2 ((em (β j ∈ integralBound 𝔱)).elim (fun z => integralBoundEqZero_2 a y z ▸ zero_mem _) fun z => ?_))
        exact e ⟨_, y⟩ j ▸ smul_mem _ _ (q.le (mulIdentity_5 U u _ (comapIdentityIffSubmodule.2 (wMembership u.1.1.2.2 w b.1)) j d z))
    refine (Set.encard_le_encard_of_injOn (f := fun U => {j | β j ∈ integralBound U}) (Set.mapsTo_univ _ _) fun U u U' u' q =>
      (k U U' u u' q).antisymm (k U' U u' u q.symm)).trans ?_
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_set, ← Module.finrank_eq_card_basis β, Module.finrank_fin_fun]
    exact Nat.cast_le.2 ((AckLeAckLtAckRightTheory.derivIdealSheafIterate_pow_le (Nat.le_add_left _ _) (sl.2.1.trans (Nat.le_add_right _ _))).trans
      ((submoduleCompletionMonotoneIterate (k := 1) g.1 sl.1).trans (g.valuationBound_10 R 1)))

theorem cardMembershipENat (g : WithTopCondition F G) (r : SubmoduleCenCondition_2 F) (ssImpl : SSImpl F) : MatrixEncardCondition_2 G := by
  refine ⟨fun D c 𝔱 R b => ⟨(cardMembership g r ssImpl b).1, ENat.toNat_le_of_le_coe (cardMembership g r ssImpl b).2, ?_⟩,
    fun D c 𝔱 R b => (cardMembership g r ssImpl b).2⟩
  obtain ⟨sd, b, st, -⟩ := b
  obtain ⟨-, -, β, -, e⟩ := pderivGt D c 𝔱 b
  obtain ⟨f, f1, f2, f3Impl⟩ := exists_fun_fin_finrank_span_eq ℂ {z : MatrixMvPolynomialCondition D.n ℂ | submoduleInProof_32 (G R) z ∧
    (∀ h ∈ integralBound 𝔱, ∃ l : ℂ, ad D.L ℂ h *ᵥ z = l • z) ∧ ∀ g : FlipCondition D.n ℂ, MvPolynomialIsHomogeneousCondition D.L g → (∀ h ∈ integralBound 𝔱, g *ᵥ h = h) → ∃ l : ℂ, g *ᵥ z = l • z}
  generalize hG : {z : MatrixMvPolynomialCondition D.n ℂ | _} = H at f f1 f2 f3Impl
  have t : ⊤ ≤ span ℂ H := fun y _ => coeffMemE β fun j _ => (em (β j ∈ integralBound 𝔱)).elim (fun z => span_mono (fun x p => hG.le
    ⟨p.2.mono (g.valuationBound_10 R 0), fun t m => ⟨0, (integralBoundEqZero_2 b.2.1 m p.1).trans (zero_smul _ _).symm⟩,
      fun g _ m => ⟨1, (m _ p.1).trans (one_smul _ _).symm⟩⟩) (integralBoundLeSpan_2 st z)) fun z => by
    obtain ⟨k, mvPolynomialInProof, k1Impl⟩ := aevalNeIdeal r ⟨sd.1, sd.2.1⟩ b st z (e j).1
    exact (smul_mem_iff _ mvPolynomialInProof).1 (subset_span (hG.le ⟨k1Impl.mono (g.valuationBound_10 R 1), fun t m => ((e j).1 t m).imp fun l o => by
      rw [mulVec_smul, o, smul_comm], fun g g1 g2 => ((e j).2 g g1 g2).imp fun l o => by rw [mulVec_smul, o, smul_comm]⟩))
  subst hG
  refine ⟨(Module.Basis.mk f3Impl (t.trans f2.ge)).reindex (finCongr (by rw [eq_top_iff.2 t, finrank_top, Module.finrank_fin_fun])),
    fun i => ?_, fun i => ?_⟩ <;> rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]
  exacts [(f1 _).1, (f1 _).2]
end PureShimuraBounds.ComplexityBounds.OfNotNotOfModuleFiniteTheory

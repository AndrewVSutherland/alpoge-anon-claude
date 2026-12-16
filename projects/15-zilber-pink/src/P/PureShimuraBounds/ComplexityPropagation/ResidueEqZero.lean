import P.PureShimuraBounds.ComplexityPropagation.OfNatLeMono
import P.PureShimuraVarieties.RootsAndWeights.MatrixIdentity
import P.PureShimuraBounds.ZariskiClosureBounds.PriorityExample
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.ComplexityBounds.TotalDegreeOneMemRangeSuccIffTheory
open PureShimura Matrix PureShimuraBounds.AckLeAckLtAckRightTheory
open PureShimuraBounds.K (monoMvPolynomial mulIdentity CsImpl aMembership_2 subgroupEquivEval)
open PureShimura.LT.M (InlCondition matrixInProof_97 mulIff_32 matrixZModEqCastRingHom singleIdentity_20)
variable {F G : Sc} {R n r : ℕ} {L : LieLattice n} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem elimBound (g : submoduleCompletion F) {β : Type} [LstSubgroupCondition ℂ β] {S : Unit × β → Prop} (b : ContainsSpecialLinearImpl R) (c : contDiffAtEqFderiv ℂ β ≤ R ∧ ElimCardValuationSubringCondition R S) {x} (hx : S ((), x)) :
    ∃ y, S ((), y) ∧ MvPolynomialMatrixCondition ℂ (F R) y :=
  have z : ∀ R, contDiffAtEqFderiv ℂ Unit ≤ R := fun _ => Fintype.card_empty.trans_le (Nat.zero_le _)
  let ⟨y, p, q⟩ := (K.ForAllDataInProof.intermediateFieldInProof_10 Unit β R b (z _) c.1 _ c.2 () () x hx).1
  ⟨y, p, fun j => subringMono (K.ForAllDataInProof.algebraicIndependentAlgebraic_2.1 Unit β _ (ValInvImpTheory.factorialBound b) (z _) (ValInvImpTheory.powIdentity_2 c.1) () y (fun j => j.elim) q j) (ValInvImpTheory.addIdentity_4.le.trans (monotoneSubmoduleCompletion (F := F) g R))⟩
section
set_option synthInstance.maxSize 99999
set_option synthInstance.maxHeartbeats 400000
theorem sumEqZero_43 (g : submoduleCompletion F) (s : submoduleInProof_25 R L) (c : Fintype.card ι ≤ R) {e f : Fin r → MatrixMvPolynomialCondition n ℂ} {X Y : Fin r → Matrix ι ι ℂ}
    (h : ∀ i, submoduleInProof_32 R (e i) ∧ submoduleInProof_32 R (f i)) (h' : ∀ i, subringInProof_5 R (X i) ∧ subringInProof_5 R (Y i)) :
    contDiffAtEqFderiv ℂ (Fin n → Matrix ι ι ℂ) ≤ F^[30] R ∧ ElimCardValuationSubringCondition (F^[30] R) fun p : Unit × (Fin n → Matrix ι ι ℂ) =>
      (∀ i, ∑ k, e i k • p.2 k = X i ∧ ∑ k, f i k • p.2 k = Y i) ∧ (∀ x y : MatrixMvPolynomialCondition n ℂ, ∑ k, (ad L ℂ x *ᵥ y) k • p.2 k =
        (∑ k, x k • p.2 k) * (∑ k, y k • p.2 k) - (∑ k, y k • p.2 k) * ∑ k, x k • p.2 k) ∧
      ∀ x : MatrixMvPolynomialCondition n ℂ, (∀ i, ad L ℂ x *ᵥ e i = 0 ∧ ad L ℂ x *ᵥ f i = 0) → ∑ k, x k • p.2 k = 0 := by
  have b := s.1
  have := K.ForAllDataInProof.intermediateFieldInProof_11.monoMvPolynomial g b
  have : mulIdentity (monoMvPolynomial g b) n 0 := ⟨s.2.1⟩
  have : mulIdentity (monoMvPolynomial g b) (Fintype.card ι) 0 := ⟨c⟩
  have : ∀ k, CsImpl ℂ (monoMvPolynomial g b) ((L.c k).map (Int.cast : ℤ → ℂ)) 0 := fun k => ⟨fun y => subringInProof_14 (s.2.2 k y.1 y.2.1) (b2Impl b)⟩
  have : ∀ i, CsImpl ℂ (monoMvPolynomial g b) (e i) 0 := fun i => ⟨fun y => (h i).1 y.1⟩
  have : ∀ i, CsImpl ℂ (monoMvPolynomial g b) (f i) 0 := fun i => ⟨fun y => (h i).2 y.1⟩
  have : ∀ i, CsImpl ℂ (monoMvPolynomial g b) (X i) 0 := fun i => ⟨fun y => (h' i).1 y.1 y.2.1⟩
  have : ∀ i, CsImpl ℂ (monoMvPolynomial g b) (Y i) 0 := fun i => ⟨fun y => (h' i).2 y.1 y.2.1⟩
  unfold ad
  exact ⟨subgroupEquivEval (monoMvPolynomial g b) _ 30, aMembership_2 (monoMvPolynomial g b) 30⟩
omit [DecidableEq ι] in
theorem mulIdentity_1504 (g : submoduleCompletion F) (b : ContainsSpecialLinearImpl R) (c : Fintype.card ι ≤ R) {a : Fin r → ℂ} (h : submoduleInProof_32 R a) (o : ι) (T : ι → ι → Fin r → Prop) :
    contDiffAtEqFderiv ℂ (ι → ℂ) ≤ F^[30] R ∧ ElimCardValuationSubringCondition (F^[30] R) fun p : Unit × (ι → ℂ) => p.2 o = 1 ∧ ∀ m m' i, T m m' i → p.2 m' * a i = p.2 m := by
  have := K.ForAllDataInProof.intermediateFieldInProof_11.monoMvPolynomial g b
  have : mulIdentity (monoMvPolynomial g b) (Fintype.card ι) 0 := ⟨c⟩
  have : ∀ i, CsImpl ℂ (monoMvPolynomial g b) (a i) 0 := fun i => ⟨fun _ => h i⟩
  exact ⟨subgroupEquivEval (monoMvPolynomial g b) _ 30, aMembership_2 (monoMvPolynomial g b) 30⟩
end
theorem residueEqZero (h : WithTopCondition F G) (pj : MvPolynomialMulIdentityCondition F) : LieRangeCondition G := fun D E r A P R s cm sp differentiableOnIdentity => by
  have g := h.1
  have sl := (submoduleIff_6.1 s).1
  obtain ⟨r1, c1, -⟩ := pj D R _ E r A ⊤ P sl (mem_connectedComponentIn D.mem) cm sp
  obtain ⟨t, o, addBound_2, Q, val, z, hh⟩ := mulIff_32 P D.mem cm differentiableOnIdentity
  have c : Fintype.card t ≤ F R := (Fintype.card_coe t).trans_le (addBound_2.trans ((ValInvImpTheory.finrankEqSubmodule (j := 0) s.1 (b2Impl s.1) (r1.trans sl.2.1)).trans (monotoneSubmoduleCompletion (F := F) g R)))
  have em : ∀ i, subringInProof_5 (F R) (matrixInProof_97 t i) := fun i p q => by
    rw [matrixInProof_97, of_apply]; split_ifs; exacts [filterIff_2 (factorialBoundIdentity (F := F) g s.1), subringCard (b2Impl (factorialBoundIdentity (F := F) g s.1))]
  obtain ⟨X, ⟨x1, x2Impl, powBoundInProof_2⟩, powBoundInProof_8⟩ := elimBound g (containsSpecialLinear_2 g s.1 31) (sumEqZero_43 g (sl.mono (le1Impl (F := F) g R)) c (Y := fun i => (matrixInProof_97 t i)ᵀ) (sp.mono (le1Impl (F := F) g R)).2
    fun i => ⟨em i, fun p q => em i q p⟩) (x := fun k => Q.ρ (Pi.single k 1)) (by
      simp only [← singleIdentity_20 Q.ρ]; exact ⟨val, Q.lie, z⟩)
  obtain ⟨y, y1Impl, y2⟩ := elimBound g (containsSpecialLinear_2 g s.1 32) (mulIdentity_1504 g (containsSpecialLinear_2 g s.1 2) (c.trans (le1Impl (F := F) g _)) (a := fun i => -P.c i)
    (fun i => zeroSubSubringCard (F := F) g (factorialBoundIdentity (F := F) g s.1) (c1 i)) ⟨0, o⟩ fun m m' i => m'.1 = m.1 + Pi.single i 1) ((hh _).2 rfl)
  have u : ∀ k, F (F^[k] R) = F^[k + 1] R := fun k => (Function.iterate_succ_apply' F k R).symm
  refine ⟨t, ⟨0, o⟩, Q, c.trans (h.valuationBound_10 R 1), fun m => (hh y).1 y1Impl ▸ subringMono (y2 (m, ())) ((u 32).trans_le (h.valuationBound_10 R 33)), fun k p q => ?_⟩
  rw [← matrixZModEqCastRingHom P D.mem cm (ρ := Fintype.linearCombination ℂ X) x2Impl Q.lie (fun i => ⟨(x1 i).1.trans (val i).1.symm,
    (x1 i).2.trans (val i).2.symm⟩) (fun x a => (powBoundInProof_2 x a).trans (z x a).symm), Fintype.linearCombination_apply_single, one_smul]
  exact subringMono (powBoundInProof_8 (k, p, q, ())) ((u 31).trans_le (h.valuationBound_10 R 32))

end PureShimuraBounds.ComplexityBounds.TotalDegreeOneMemRangeSuccIffTheory

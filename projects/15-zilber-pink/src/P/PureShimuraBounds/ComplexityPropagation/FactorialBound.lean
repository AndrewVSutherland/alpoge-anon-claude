import P.PureShimuraBounds.ComplexityPropagation.OfNatLeMono
import P.PureShimuraBounds.ComplexityPropagation.ComapCast
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree
import P.PureShimuraVarieties.AdelicGaloisAction.AddBoundFactorialBound

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.ComplexityBounds.TopHidingTheory
open PureShimura PureShimura.L Matrix AckLeAckLtAckRightTheory IntermediateField Module
open PureShimura.Top.U hiding subringInProof_5
open PureShimura.W (aevalIff_2 IsStarProjectionCondition)
variable {F G : Sc} {R n m : ℕ} {D H : Dt}

theorem addBoundFactorialBound : TopPrimeCondition := fun _ _ U ⟨_, f, _, ⟨_, _, p, _⟩, r, l, hr, addBound, oneLtLog⟩ =>
  have := Fact.mk hr
  ⟨r, l, this, by omega, fun _ hy m => ⟨U, ⟨hy, f.1, m⟩, NumberFieldLamCondition.factorialBound (NumberFieldLamCondition.mapMatrixPiEqSumUniv hy) f p r oneLtLog⟩⟩
open MvPolynomial in
theorem submoduleInProof_50 (g : submoduleCompletion F) (un : GenNeBotCondition F) (b : ContainsSpecialLinearImpl R) {T : ℕ} (l : m + 1 ≤ R) (t : T ≤ R) {z : ℂ} (h : z ∈ Top.TopAdjoinIUnionTheory.matrixInProof_121 m T) : IsAlgebraicSubringCondition (F (F R)) z := by
  obtain ⟨c, h⟩ := Set.mem_iUnion.1 h
  have u : ∀ k, Fintype.card Unit ≤ finrankEqSubmodule^[k] R := fun k => (b2Impl (k := 1) b).trans (xLePow_2 k R)
  have v : ∀ k, 2 ≤ finrankEqSubmodule^[k] R := fun k => (b2Impl b).trans (xLePow_2 k R)
  have i : ∀ {a : ℤ}, a.natAbs ≤ R → matrixInProof_9 R (C (a : ℂ) : MvPolynomial Unit ℂ) := fun p =>
    matrixMvPolynomial_4 (subringInProof_14 (by rw [Int.abs_eq_natAbs]; exact_mod_cast p) (b2Impl b))
  have p := matrixMonomial (s := Finset.univ) (((Finset.card_fin _).trans_le l).trans (xLePow_2 20 R)) fun (x : Fin (m + 1)) _ =>
    matrixInProof_99 (u 12) (matrixInProof_46 (i (a := (c x : ℕ)) ((c x).2.le.trans t)) (xLePow_2 12 R)) (submoduleMemCard (s := Finset.univ.erase x) (u 4)
      (Finset.card_erase_le.trans (((Finset.card_fin _).trans_le l).trans (xLePow_2 4 R))) fun j _ =>
        matrixMonomial (s := Finset.univ) (f := ![X (), C ((-(j : ℕ) : ℤ) : ℂ)]) (v 0) fun a _ => by
          fin_cases a
          exacts [matrixMvPolynomial_2 (b2Impl b) (), i (by have := j.2; omega)]) (v 12)
  generalize e : (∑ x : Fin (m + 1), _ : MvPolynomial Unit ℂ) = P at p
  replace e : ∀ y, eval y P = Polynomial.aeval (y ()) (Top.TopAdjoinIUnionTheory.G fun i => c i) := fun y => by simp [← e, Top.TopAdjoinIUnionTheory.aevalEqUniv, sub_eq_add_neg]
  exact (un _ Unit (factorialBoundIdentity g b) (b2Impl (k := 1) (factorialBoundIdentity g b))).1 {P} (fun _ => z) (fun _ q => q ▸ matrixInProof_46 p (submoduleCompletionMonotoneIterate g b (k := 24)))
    ((((Top.TopAdjoinIUnionTheory.G fun i => c i).rootSet_finite ℂ).countable.preimage_of_injOn (f := fun y : Unit → ℂ => y ())
      fun _ _ _ _ t => _root_.funext fun _ => t).mono
      fun y q => show y () ∈ _ from (Polynomial.mem_rootSet_of_ne (Polynomial.mem_rootSet.1 h).1).2 ((e y).symm.trans (q P rfl))) (fun _ q => q ▸ (e _).trans (Polynomial.mem_rootSet.1 h).2) ()
theorem factorialBound (h : WithTopCondition F G) (un : GenNeBotCondition F) : NumberFieldFinrankCondition_2 G := fun R s n b l c => by
  have k : s.sup (fun E => finrank ℚ E) ≤ A 1 R := Finset.sup_le fun E m => by
    have e : adjoin ℚ {z ∈ E | IsAlgebraicSubringCondition R z} = E := le_antisymm (adjoin_le_iff.2 fun _ a => a.1) (c E m).2
    obtain ⟨-, -, _, -, -, -, -, q⟩ := K.ForAllDataInProof.detIdentity_2 R {z ∈ E | IsAlgebraicSubringCondition R z} b fun _ a => a.2
    rw [e] at q
    have := (c E m).1.1
    exact (@q {}).1
  obtain ⟨r, p, r1, r2⟩ := Nat.exists_prime_lt_and_le_two_mul (n * n + n * s.sup (fun E => finrank ℚ E) + 4) (by omega)
  have n2Impl : n * n ≤ A 2 R := ValInvImpTheory.evalGtIdentity b (ValInvImpTheory.powIdentity_2 l) (ValInvImpTheory.powIdentity_2 l)
  replace r2 : r ≤ A 5 R := r2.trans (ValInvImpTheory.evalGtIdentity b (ValInvImpTheory.coeffEqSupport b (by decide)) (ValInvImpTheory.ad b (ValInvImpTheory.ad b n2Impl (ValInvImpTheory.evalGtIdentity b (ValInvImpTheory.powIdentity_2 l) k)) (ValInvImpTheory.coeffEqSupport b (by decide))))
  replace n2Impl := ValInvImpTheory.ad b n2Impl (ValInvImpTheory.coeffEqSupport b (by decide : 1 ≤ _))
  obtain ⟨E, e, a1, a2, a3, a4Impl⟩ := Top.TopAdjoinIUnionTheory.eEqAdjoin s n (fun E m => (c E m).1) r1.le p
  refine ⟨r, (ValInvImpTheory.up r2).trans (h.valuationBoundContainsSpecialLe R), E, p, a1, a2, e.le.trans (adjoin_le_iff.2 fun z q => ?_), a3, a4Impl⟩
  have z1Impl : z ∈ E := e.ge (subset_adjoin _ _ q)
  rcases q with (q | q) | q
  · exact subset_adjoin _ _ ⟨z1Impl, subringMono (submoduleInProof_50 h.1 un (factorialBoundIdentity h.1 b) (n2Impl.trans (monotoneSubmoduleCompletion h.1 R)) ((ValInvImpTheory.finrankEqSubmodule b r2 (ValInvImpTheory.up n2Impl)).trans (monotoneSubmoduleCompletion h.1 R)) q) (h.valuationBound_10 R 3)⟩
  · refine subset_adjoin _ _ ⟨z1Impl, subringMono (R := 4 * r) ⟨Polynomial.X ^ (4 * r) - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero (by omega) 1,
      Polynomial.natDegree_X_pow_sub_C.le, fun i => ?_, by simpa using (Polynomial.mem_rootSet.1 q).2⟩
      ((ValInvImpTheory.up (ValInvImpTheory.evalGtIdentity b (ValInvImpTheory.coeffEqSupport b (by decide)) r2)).trans (h.valuationBoundContainsSpecialLe R))⟩
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C, abs_le]
    split_ifs <;> omega
  · obtain ⟨E', q⟩ := Set.mem_iUnion.1 q
    exact adjoin.mono ℚ {z ∈ E'.1 | IsAlgebraicSubringCondition R z} {z ∈ E | IsAlgebraicSubringCondition (G R) z} (fun _ a => ⟨(a4Impl _ E'.2).1 a.1, subringMono a.2 (h.valuationBound_10 R 0)⟩) ((c _ E'.2).2 q)

end PureShimuraBounds.ComplexityBounds.TopHidingTheory

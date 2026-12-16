import P.ShafarevichVarieties.EffectiveDefinability.MorArr

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace EffectiveDefinability.SumExtProdExtTheory
open EffectiveDefinability.subalgebraInProof_5 EffectiveDefinability.subalgebraInProof_5.subalgebraEnd_2
variable {Γ : EncArrTopEncData} {ι κ : Γ.α → Type} [∀ a, subalgebraEnd_2 (ι a)] [∀ a, subalgebraEnd_2 (κ a)] {P : Γ.α → Prop} {F G H : Γ.α → ℂ} {n : Γ.α → ℕ}
theorem hasDerivAtGtAeval (Γ : EncArrTopEncData) (z : (U Γ).α) : (U Γ).arr z 1 = z.2 () := (addIdentity_38 (Γ.arr z.1) (Function.extend cd z.2 0) 0).trans (valueNeZero_15 z.2)
theorem mulLeAck (Γ : EncArrTopEncData) (z : (U Γ).α) : (U Γ).arr z 3 = 0 := (addIdentity_38 (Γ.arr z.1) (Function.extend cd z.2 0) 1).trans (expBound_6 z.2)
theorem arrIdentity (Γ : EncArrTopEncData) (z : (U Γ).α) (n : ℕ) : (U Γ).arr z (2 * n) = Γ.arr z.1 n := mulIdentity_58 (Γ.arr z.1) (Function.extend cd z.2 0) n
theorem triImpl (t : ℕ → ℂ) (c : ℕ) : (t ∘ fun m => if m = 1 then c else m + 1) 0 =
    (t ∘ fun m => if m = 1 then c else m + 1) 1 + (t ∘ fun m => if m = 1 then c else m + 1) 2 ↔ t 1 = t c + t 3 := by simp
namespace K
variable (k : K)
include k
theorem arrArrIdentityGt (R : ℂ → ℂ → ℂ → Prop) (hR : Γ.L.G fun _ t => R (t 0) (t 1) (t 2)) (hF : matrixInProof_24 Γ F) (hG : matrixInProof_24 Γ G) (hH : matrixInProof_24 Γ H) :
    MatrixPderivGtNotAndCases Γ fun a => R (F a) (G a) (H a) := by
  have h : MatrixPderivGtNotAndCases (U (U (U Γ))) fun z => R (z.2 ()) (z.1.2 ()) (z.1.1.2 ()) := by
    refine ⟨_, Γ.L.supportEqAlgebraMap _ id _ hR .id p3Impl, fun z => ?_⟩
    have e0 : (U (U (U Γ))).arr z 1 = z.2 () := hasDerivAtGtAeval (U (U Γ)) z
    have e1 : (U (U (U Γ))).arr z 2 = z.1.2 () := (arrIdentity (U (U Γ)) z 1).trans (hasDerivAtGtAeval (U Γ) z.1)
    have e2 : (U (U (U Γ))).arr z 4 = z.1.1.2 () := (arrIdentity (U (U Γ)) z 2).trans ((arrIdentity (U Γ) z.1 1).trans (hasDerivAtGtAeval Γ z.1.1))
    exact (Iff.of_eq (congr (congr (congrArg R e0.symm) e1.symm) e2.symm) :)
  exact (k.valuationLeFinrank (k.valuationLeFinrank (k.valuationLeFinrank h (k.valuationSubringInProof_3 (k.valuationSubringInProof_3 hF))) (k.valuationSubringInProof_3 hG)) hH :)
theorem aevalMemSubmodule (hF : matrixInProof_24 Γ F) (hG : matrixInProof_24 Γ G) (hH : matrixInProof_24 Γ H) : MatrixPderivGtNotAndCases Γ fun a => F a = G a + H a := (k.arrArrIdentityGt (fun x y z => x = y + z) Γ.L.add hF hG hH :)
theorem zMod_10 (hF : matrixInProof_24 Γ F) (hG : matrixInProof_24 Γ G) (hH : matrixInProof_24 Γ H) : MatrixPderivGtNotAndCases Γ fun a => F a = G a * H a := (k.arrArrIdentityGt (fun x y z => x = y * z) Γ.L.mul hF hG hH :)
theorem add (hF : matrixInProof_24 Γ F) (hG : matrixInProof_24 Γ G) : matrixInProof_24 Γ fun a => F a + G a := (k.aevalMemSubmodule (k.existsArithmeticAbelianHeights Γ) (k.valuationSubringInProof_3 hF) (k.valuationSubringInProof_3 hG) :)
theorem mul (hF : matrixInProof_24 Γ F) (hG : matrixInProof_24 Γ G) : matrixInProof_24 Γ fun a => F a * G a := (k.zMod_10 (k.existsArithmeticAbelianHeights Γ) (k.valuationSubringInProof_3 hF) (k.valuationSubringInProof_3 hG) :)
theorem aevalDistinct (hF : matrixInProof_24 Γ F) (hG : matrixInProof_24 Γ G) : matrixInProof_24 Γ fun a => F a - G a :=
  continuousAtGt (k.aevalMemSubmodule (k.valuationSubringInProof_3 hF) (k.existsArithmeticAbelianHeights Γ) (k.valuationSubringInProof_3 hG)) fun _ => eq_sub_iff_add_eq.trans eq_comm
theorem aevalIff (Γ : EncArrTopEncData) : matrixInProof_24 Γ fun _ => 0 := continuousAtGt (k.aevalMemSubmodule (k.existsArithmeticAbelianHeights Γ) (k.existsArithmeticAbelianHeights Γ) (k.existsArithmeticAbelianHeights Γ)) fun _ => left_eq_add.symm
theorem ackMembership (Γ : EncArrTopEncData) : matrixInProof_24 Γ fun _ => 1 :=
  continuousAtGt (k.depGt (k.zMod_10 (k.existsArithmeticAbelianHeights Γ) (k.existsArithmeticAbelianHeights Γ) (k.existsArithmeticAbelianHeights Γ)) (k.negDotProduct (k.aevalMemSubmodule (k.existsArithmeticAbelianHeights Γ) (k.existsArithmeticAbelianHeights Γ) (k.existsArithmeticAbelianHeights Γ)))) fun _ => iffPlaceAlgebraMap _
theorem idealPos [DecidablePred P] (h : MatrixPderivGtNotAndCases Γ P) (hF : matrixInProof_24 Γ F) (hG : matrixInProof_24 Γ G) : matrixInProof_24 Γ fun a => if P a then F a else G a :=
  continuousAtGt (k.isNilpotentMemSubmodule (k.arrGt (k.evalGtIdentity Γ) h) (k.eq (k.existsArithmeticAbelianHeights Γ) (k.valuationSubringInProof_3 hF)) (k.eq (k.existsArithmeticAbelianHeights Γ) (k.valuationSubringInProof_3 hG))) fun _ => hqEq _ _ _
theorem finiteDimensionalNeIsIntegral (hn : PrimrecPredEncCondition Γ n) : matrixInProof_24 Γ fun a => Γ.arr a (n a) := by
  obtain ⟨g, hg, e⟩ := hn
  refine ⟨_, Γ.L.supportEqAlgebraMap _ id _ Γ.L.add .id (primrecEqAdd hg), fun z => ?_⟩
  have e1 : (U Γ).arr z (2 * g (Γ.enc z.1)) = Γ.arr z.1 (n z.1) := (arrIdentity Γ z _).trans (congrArg (Γ.arr z.1) (e z.1).symm)
  refine Iff.trans ?_ (triImpl ((U Γ).arr z) (2 * g (Γ.enc z.1))).symm
  show z.2 () = Γ.arr z.1 (n z.1) ↔ _
  rw [hasDerivAtGtAeval, e1, mulLeAck, add_zero]

theorem matrixGt_73 [∀ a, Fintype (ι a)] (t : PrimrecPrimrecRelCondition Γ ι) (hn : PrimrecPredEncCondition Γ n) (s : ∀ a, ℕ → ι a → ℂ) (ψ : ∀ a, ℕ → (ι a → ℂ) → ι a → ℂ)
    (h0 : matrixInProof_24 (Γ.ixImpl ι) fun z => s z.1 0 z.2)
    (hψ : matrixInProof_24 (((N Γ).comapIffValuation_3 fun z => ι z.1).ixImpl fun z => ι z.1.1) fun w => ψ w.1.1.1 w.1.1.2 w.1.2 w.2)
    (hs : ∀ a m, s a (m + 1) = ψ a m (s a m)) : matrixInProof_24 (Γ.ixImpl ι) fun z => s z.1 (n z.1) z.2 := by
  have n1 : PrimrecPredEncCondition Γ fun a => n a + 1 := constPrimrec hn _ .succ fun _ => rfl
  have hSubfieldIdentity_21 := k.evalEqSuccAbove (k.aevalMemSubmodule_2 n1) t
  have iterateAttributeLe := k.valuationStrictBound Γ fun a => Fin (n a + 1) × ι a
  have vA := k.sumLeIsNonarchimedean Γ fun a => Fin (n a + 1) × ι a
  have init : MatrixPderivGtNotAndCases (Γ.comapIffValuation_3 fun a => Fin (n a + 1) × ι a) fun z => ∀ l, z.2 (0, l) = s z.1 0 l := by
    have d := k.morSubalgebraEndGt (Γ.comapIffValuation_3 fun a => Fin (n a + 1) × ι a) fun z => ι z.1
    have e : Dt ((Γ.comapIffValuation_3 fun a => Fin (n a + 1) × ι a).ixImpl fun z => ι z.1) fun w => (0 : Fin (n w.1.1 + 1)) := finrankStrictBound _ fun _ => rfl
    exact (k.natNonnegativeGt (k.idealSpan_4 iterateAttributeLe t) (k.eq (k.polynomialInProof vA (k.valuationBound (Γ.comapIffValuation_3 fun a => Fin (n a + 1) × ι a) fun z => ι z.1) (k.evalEqZero e d)) (k.zModMatrix h0 iterateAttributeLe)) :)
  have step : MatrixPderivGtNotAndCases (Γ.comapIffValuation_3 fun a => Fin (n a + 1) × ι a) fun z => ∀ w : Fin (n z.1) × ι z.1,
      z.2 (w.1.succ, w.2) = ψ z.1 w.1 (fun l => z.2 (w.1.castSucc, l)) w.2 := by
    have mBImpl := k.valuationBound (Γ.comapIffValuation_3 fun a => Fin (n a + 1) × ι a) fun z => Fin (n z.1) × ι z.1
    obtain ⟨d1, d2⟩ := k.isHomogeneousIffValuation (k.morSubalgebraEndGt (Γ.comapIffValuation_3 fun a => Fin (n a + 1) × ι a) fun z => Fin (n z.1) × ι z.1)
    have e1 := constPrimrec d1 (fun w => w.2.1.succ) .succ fun w => Fin.val_succ w.2.1
    have e2 := constPrimrec d1 (fun w => w.2.1.castSucc) .id fun _ => rfl
    have e3Impl := constPrimrec d1 (fun w => (w.2.1 : ℕ)) .id fun _ => rfl
    have maxInProof_6 := k.valuationBound ((Γ.comapIffValuation_3 fun a => Fin (n a + 1) × ι a).ixImpl fun z => Fin (n z.1) × ι z.1) fun w => ι w.1.1
    have Y := k.polynomialInProof vA (k.matrixInProof_8 mBImpl maxInProof_6)
      (k.evalEqZero (k.vandermondeGtDet maxInProof_6 e2) (k.morSubalgebraEndGt ((Γ.comapIffValuation_3 fun a => Fin (n a + 1) × ι a).ixImpl fun z => Fin (n z.1) × ι z.1) fun w => ι w.1.1))
    have Z := k.matrixGt_13 (Γ := N Γ) (fun z => ι z.1) (k.idealSpan_4 (k.valuationBound Γ fun _ => ℕ) t) hψ (k.aevalEquivEqMinpoly (fun _ => ℕ) (k.matrixInProof_8 iterateAttributeLe mBImpl) e3Impl) Y d2
    exact (k.natNonnegativeGt (k.idealSpan_4 iterateAttributeLe (k.evalEqSuccAbove (k.aevalMemSubmodule_2 hn) t)) (k.eq (k.polynomialInProof vA mBImpl (k.evalEqZero e1 d2)) Z) :)
  have m0 := k.sigmaInProof (k.valuationBound Γ ι) fun _ => Unit
  have m1 := k.matrixIdentity_5 (fun a => Fin (n a + 1) × ι a) m0
  have prodEqMul := k.valuationStrictBound (U (Γ.ixImpl ι)) fun z => Fin (n z.1.1 + 1) × ι z.1.1
  have e1 := constPrimrec (k.vandermondeGtDet (k.matrixInProof_8 m0 prodEqMul) hn) (fun z => Fin.last (n z.1.1.1)) .id fun _ => rfl
  have e2 := k.vandermondeGtDet (k.matrixInProof_8 (k.evalGtIdentity (Γ.ixImpl ι)) prodEqMul) (k.morSubalgebraEndGt Γ ι)
  have A := k.coeffGtMorGtGt (k.idealSpan_4 m0 hSubfieldIdentity_21) (k.instMaxInProof (k.arrGt m1 (k.depGt init step)) (k.eq (k.matrixGtEval prodEqMul (k.existsArithmeticAbelianHeights (Γ.ixImpl ι))) (k.polynomialInProof vA m1 (k.evalEqZero e1 e2))))
  exact continuousAtGt A fun z => uEqLast (n z.1.1) (s z.1.1) (ψ z.1.1) (hs z.1.1) (z.2 ()) z.1.2
theorem tendstoGtAtTop_76 (hn : PrimrecPredEncCondition Γ n) (s : Γ.α → ℕ → ℂ) (ψ : Γ.α → ℕ → ℂ → ℂ) (h0 : matrixInProof_24 Γ fun a => s a 0)
    (hψ : matrixInProof_24 (U (N Γ)) fun z => ψ z.1.1 z.1.2 (z.2 ())) (hs : ∀ a m, s a (m + 1) = ψ a m (s a m)) : matrixInProof_24 Γ fun a => s a (n a) :=
  (k.polynomialInProof (k.matrixGt_73 (k.submoduleInProof_36 Γ) hn (fun a m _ => s a m) (fun a m y _ => ψ a m (y ())) (k.matrixGtEval (k.valuationBound Γ fun _ => Unit) h0 :)
    (k.matrixGtEval (k.valuationBound (U (N Γ)) fun _ => Unit) hψ :) fun a m => funext fun _ => hs a m) (k.mid Γ)
    (finrankStrictBound (Γ := Γ) (ι := fun _ => Unit) (fun _ => ()) fun _ => rfl) :)
theorem pow (hF : matrixInProof_24 Γ F) (hn : PrimrecPredEncCondition Γ n) : matrixInProof_24 Γ fun a => F a ^ n a :=
  k.tendstoGtAtTop_76 hn (fun a m => F a ^ m) (fun a _ u => u * F a) (addBound_2 (k.ackMembership Γ) fun _ => pow_zero _)
    (k.mul (k.existsArithmeticAbelianHeights (N Γ)) (k.valuationSubringInProof_3 (k.matrixGtEval (k.valuationBound Γ fun _ => ℕ) hF)) :) fun _ _ => pow_succ _ _
theorem contDiffAtEqFderiv_2 (hn : PrimrecPredEncCondition Γ n) : matrixInProof_24 Γ fun a => (n a : ℂ) :=
  k.tendstoGtAtTop_76 hn (fun _ m => (m : ℂ)) (fun _ _ u => u + 1) (addBound_2 (k.aevalIff Γ) fun _ => Nat.cast_zero)
    (k.add (k.existsArithmeticAbelianHeights (N Γ)) (k.ackMembership (U (N Γ))) :) fun _ m => Nat.cast_succ m
theorem int {z : Γ.α → ℤ} (h : Dt Γ z) : matrixInProof_24 Γ fun a => (z a : ℂ) := by
  have a := k.num.2.1 Γ z h
  have b := k.idealPos (k.totalDegreeIdentity h (k.num.1 Γ _ _ a a).2.2.1) (k.contDiffAtEqFderiv_2 a) (k.aevalDistinct (k.aevalIff Γ) (k.contDiffAtEqFderiv_2 a))
  exact addBound_2 b fun a => natAbsIdentity_21 (z a)
section
variable [∀ a, Fintype (ι a)] (t : PrimrecPrimrecRelCondition Γ ι) {x : ∀ a, ι a → ℂ} (hx : MatrixMvPolynomialCondition Γ x)
include t hx
theorem ext (c : ℂ) (hc : matrixInProof_24 (U (N Γ)) fun _ => c) : matrixInProof_24 (N Γ) fun z => Function.extend cd (x z.1) (fun _ => c) z.2 := by
  have m0 := k.sigmaInProof (k.valuationBound Γ fun _ => ℕ) fun _ => Unit
  have m1 := k.valuationBound (U (N Γ)) fun z => ι z.1.1
  have e1 := constPrimrec (k.morSubalgebraEndGt (U (N Γ)) fun z => ι z.1.1) (fun w => cd w.2) .id fun _ => rfl
  have e := k.totalDegreeIdentity e1 (k.vandermondeGtDet (k.matrixInProof_8 (k.evalGtIdentity (N Γ)) m1) (k.morSubalgebraEndGt Γ fun _ => ℕ))
  have A := k.depGt (k.natNonnegativeGt (k.idealSpan_4 m0 t) (k.instMaxInProof e (k.eq (k.matrixGtEval m1 (k.existsArithmeticAbelianHeights (N Γ))) (k.zModMatrix hx m0))))
    (k.instMaxInProof (k.natNonnegativeGt (k.idealSpan_4 m0 t) (k.negDotProduct e)) (k.eq (k.existsArithmeticAbelianHeights (N Γ)) hc))
  exact continuousAtGt A fun z => uIdentity_19 inj (x z.1.1) c (z.2 ()) z.1.2
theorem mprInProof : matrixInProof_24 Γ fun a => ∑ i, x a i := by
  obtain ⟨b, m, hb, -, h⟩ := id t
  have A := k.tendstoGtAtTop_76 (n := fun a => b (Γ.enc a)) ⟨b, hb, fun _ => rfl⟩ (fun a m => ∑ l ∈ Finset.range m, Function.extend cd (x a) (fun _ => 0) l)
    (fun a m u => u + Function.extend cd (x a) (fun _ => 0) m) (addBound_2 (k.aevalIff Γ) fun _ => Finset.sum_range_zero _)
    (k.add (k.existsArithmeticAbelianHeights (N Γ)) (k.valuationSubringInProof_3 (k.ext t hx 0 (k.aevalIff _))) :) fun _ _ => Finset.sum_range_succ _ _
  exact addBound_2 A fun a => sum_ext inj (x a) (h a).1
theorem inlMemInr : matrixInProof_24 Γ fun a => ∏ i, x a i := by
  obtain ⟨b, m, hb, -, h⟩ := id t
  have A := k.tendstoGtAtTop_76 (n := fun a => b (Γ.enc a)) ⟨b, hb, fun _ => rfl⟩ (fun a m => ∏ l ∈ Finset.range m, Function.extend cd (x a) (fun _ => 1) l)
    (fun a m u => u * Function.extend cd (x a) (fun _ => 1) m) (addBound_2 (k.ackMembership Γ) fun _ => Finset.prod_range_zero _)
    (k.mul (k.existsArithmeticAbelianHeights (N Γ)) (k.valuationSubringInProof_3 (k.ext t hx 1 (k.ackMembership _))) :) fun _ _ => Finset.prod_range_succ _ _
  exact addBound_2 A fun a => prod_ext inj (x a) (h a).1
theorem isHomogeneousEqMatrix {φ : ∀ a, (ι a → ℂ) → ι a → ℂ} (hφ : MatrixMvPolynomialCondition (Γ.comapIffValuation_3 ι) fun z => φ z.1 z.2) (hn : PrimrecPredEncCondition Γ n) : MatrixMvPolynomialCondition Γ fun a => (φ a)^[n a] (x a) :=
  (k.matrixGt_73 t hn (fun a m => (φ a)^[m] (x a)) (fun a _ y => φ a y) hx (k.zModMatrix hφ (k.matrixIdentity_5 ι (k.valuationBound Γ fun _ => ℕ)) :)
    fun a m => Function.iterate_succ_apply' (φ a) m (x a) :)
end
theorem opt {x : ∀ a, ι a → ℂ} (hx : MatrixMvPolynomialCondition Γ x) : MatrixMvPolynomialCondition Γ fun a (o : Option (ι a)) => o.elim 1 (x a) := by
  obtain ⟨R, r1, r2⟩ := existsEncArr (Γ := U (Γ.ixImpl ι)) (Δ := U (Γ.ixImpl fun a => Option (ι a))) rfl hx pp
  have p : MatrixPderivGtNotAndCases (U (Γ.ixImpl fun a => Option (ι a))) fun b => ((U (Γ.ixImpl fun a => Option (ι a))).enc b).unpair.2 = 0 :=
    k.degreeOfEqMinpoly ⟨fun k => k.unpair.2 = 0, primrecGtEncode, fun _ => Iff.rfl⟩
  have A := k.isNilpotentMemSubmodule p (k.eq (k.existsArithmeticAbelianHeights (Γ.ixImpl fun a => Option (ι a))) (k.ackMembership _)) r1
  refine continuousAtGt A ?_
  rintro ⟨⟨a, _ | i⟩, u⟩
  · exact linearIndependentIff_3 (unpairEqZero (c := Γ.enc a) rfl) Iff.rfl
  · have e := unpairIdentity (c := Γ.enc a) (n := cd i) rfl
    exact iffTautoMulLeftCancel e.1 (r2 ⟨⟨a, i⟩, u⟩ ⟨⟨a, some i⟩, u⟩ e.2 rfl)
theorem elimGt_44 {x : ∀ a, ι a → ℂ} (hx : MatrixMvPolynomialCondition Γ x) {y : ∀ a, κ a → ℂ} (hy : MatrixMvPolynomialCondition Γ y) : MatrixMvPolynomialCondition Γ fun a => Sum.elim (x a) (y a) := by
  obtain ⟨R, r1, r2⟩ := existsEncArr (Γ := U (Γ.ixImpl ι)) (Δ := U (Γ.ixImpl fun a => ι a ⊕ κ a)) rfl hx primrecGtUnpair_2
  obtain ⟨S, s1, s2⟩ := existsEncArr (Γ := U (Γ.ixImpl κ)) (Δ := U (Γ.ixImpl fun a => ι a ⊕ κ a)) rfl hy primrecGtUnpair_2
  have p : MatrixPderivGtNotAndCases (U (Γ.ixImpl fun a => ι a ⊕ κ a)) fun b => ((U (Γ.ixImpl fun a => ι a ⊕ κ a)).enc b).unpair.2 % 2 = 0 :=
    k.degreeOfEqMinpoly ⟨fun k => k.unpair.2 % 2 = 0, valuationLtOne_3, fun _ => Iff.rfl⟩
  have A := k.isNilpotentMemSubmodule p r1 s1
  refine continuousAtGt A ?_
  rintro ⟨⟨a, i | i⟩, u⟩
  · have e := unpairIdentity_2 (c := Γ.enc a) (n := cd i) rfl
    exact linearIndependentIff_3 e.1 (r2 ⟨⟨a, i⟩, u⟩ ⟨⟨a, .inl i⟩, u⟩ e.2 rfl)
  · have e := unpairIdentity_3 (c := Γ.enc a) (n := cd i) rfl
    exact iffTautoMulLeftCancel e.1 (s2 ⟨⟨a, i⟩, u⟩ ⟨⟨a, .inr i⟩, u⟩ e.2 rfl)
end K

theorem matrixGtCoeff (mor : EffectiveDefinability.subalgebraInProof_5.SigmaCondition) (natInProof : EffectiveDefinability.subalgebraInProof_5.SubalgebraCondition_3) (mulEqPow_2 : EffectiveDefinability.subalgebraInProof_5.SubalgebraEndCondition_2) (num : EffectiveDefinability.subalgebraInProof_5.PrimrecPrimrecRelCondition_2) : EffectiveDefinability.subalgebraInProof_5.MatrixCondition_43 := by
  have k : K := ⟨mor, natInProof, mulEqPow_2, num⟩
  refine ⟨fun Γ F G hF hG => ⟨k.eq hF hG, k.add hF hG, k.mul hF hG, k.aevalDistinct hF hG, fun n hn => k.pow hF hn, fun p _ hp => k.idealPos hp hF hG⟩,
    fun Γ z h => k.int h, fun Γ n h => k.finiteDimensionalNeIsIntegral h, ?_⟩
  intro Γ ι _ _ t x hx
  exact ⟨k.mprInProof t hx, k.inlMemInr t hx, k.opt hx, fun κ _ y hy => k.elimGt_44 hx hy, fun F hF => (k.matrixGt_60 t hF hx :), fun φ n hφ hn => k.isHomogeneousEqMatrix t hx hφ hn⟩
end EffectiveDefinability.SumExtProdExtTheory

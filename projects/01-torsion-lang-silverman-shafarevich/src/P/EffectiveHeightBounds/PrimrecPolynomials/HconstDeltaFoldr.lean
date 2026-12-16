module
public import P.EffectiveHeightBounds.PrimrecPolynomials.OthersZip
public import P.EffectiveHeightBounds.PrimrecPolynomials.ComputableGt

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open othersInProof_2 ListHeadOfDenumerableTheory

private theorem primrecInProof_75 : Primrec OthersDegreeLeadingOthersData.toFunOthers :=
  Primrec.of_equiv (e := OthersDegreeLeadingOthersData.toFunOthers)

private theorem primrecGt_30 : Primrec fun s : OthersDegreeLeadingOthersData => (OthersDegreeLeadingOthersData.toFunOthers s).2.2 :=
  Primrec.snd.comp (Primrec.snd.comp primrecInProof_75)

private theorem primrecMvPolynomial_2 : Primrec OthersDegreeLeadingOthersData.mvPolynomialInProof_60 :=
  (Primrec.fst.comp primrecInProof_75).of_eq fun _ => rfl

private theorem primrecOthers : Primrec OthersDegreeLeadingOthersData.others :=
  (Primrec.fst.comp (Primrec.snd.comp primrecInProof_75)).of_eq fun _ => rfl

private theorem primrecDegree : Primrec OthersDegreeLeadingOthersData.degree :=
  ((primrecInProof_8 _ _ fun _ => rfl).comp (primrecPrimcodable.comp
    (primrecGt_30))).of_eq fun _ => rfl

private theorem primrecLeading : Primrec OthersDegreeLeadingOthersData.leading :=
  ((primrecInProof_8 _ _ fun _ => rfl).comp (primrecPrimcodable.comp
    (primrecPrimcodable_2.comp (primrecGt_30)))).of_eq fun _ => rfl

private theorem primrecRemainder : Primrec OthersDegreeLeadingOthersData.remainder :=
  ((primrecInProof_8 _ _ fun _ => rfl).comp (primrecPrimcodable.comp
    (primrecPrimcodable_2.comp (primrecPrimcodable_2.comp
    (primrecGt_30))))).of_eq fun _ => rfl

private theorem primrecDenominator : Primrec OthersDegreeLeadingOthersData.denominator :=
  ((primrecInProof_8 _ _ fun _ => rfl).comp (primrecPrimcodable.comp
    (primrecPrimcodable_2.comp (primrecPrimcodable_2.comp (primrecPrimcodable_2.comp
    (primrecGt_30)))))).of_eq fun _ => rfl

private theorem primrecInProof_27 : Primrec OthersDegreeLeadingOthersData.othersInProof :=
  ((primrecInProof_8 _ _ fun _ => rfl).comp (primrecPrimcodable.comp
    (primrecPrimcodable_2.comp (primrecPrimcodable_2.comp (primrecPrimcodable_2.comp
    (primrecPrimcodable_2.comp (primrecGt_30))))))).of_eq fun _ => rfl

private theorem primrecDelta : Primrec OthersDegreeLeadingOthersData.delta :=
  ((primrecInProof_8 _ _ fun _ => rfl).comp (primrecPrimcodable.comp
    (primrecPrimcodable_2.comp (primrecPrimcodable_2.comp (primrecPrimcodable_2.comp
    (primrecPrimcodable_2.comp (primrecPrimcodable_2.comp
    (primrecGt_30)))))))).of_eq fun _ => rfl

private theorem primrecDiscriminant : Primrec OthersDegreeLeadingOthersData.discriminant :=
  ((primrecInProof_8 _ _ fun _ => rfl).comp (primrecPrimcodable.comp
    (primrecPrimcodable_2.comp (primrecPrimcodable_2.comp (primrecPrimcodable_2.comp
    (primrecPrimcodable_2.comp (primrecPrimcodable_2.comp (primrecPrimcodable_2.comp
    (primrecGt_30))))))))).of_eq fun _ => rfl

private theorem primrecNormIdentity : Primrec OthersDegreeLeadingOthersData.normIdentity_2 :=
  ((primrecInProof_8 _ _ fun _ => rfl).comp (primrecPrimcodable.comp
    (primrecPrimcodable_2.comp (primrecPrimcodable_2.comp (primrecPrimcodable_2.comp
    (primrecPrimcodable_2.comp (primrecPrimcodable_2.comp (primrecPrimcodable_2.comp
    (primrecPrimcodable_2.comp (primrecGt_30)))))))))).of_eq fun _ => rfl

private theorem primrecIntermediateField : Primrec OthersDegreeLeadingOthersData.intermediateFieldInProof_23 :=
  ((primrecInProof_8 _ _ fun _ => rfl).comp (primrecPrimcodable.comp
    (primrecPrimcodable_2.comp (primrecPrimcodable_2.comp (primrecPrimcodable_2.comp
    (primrecPrimcodable_2.comp (primrecPrimcodable_2.comp (primrecPrimcodable_2.comp
    (primrecPrimcodable_2.comp (primrecPrimcodable_2.comp
    (primrecGt_30))))))))))).of_eq fun _ => rfl

private theorem primrecMembership : Primrec OthersDegreeLeadingOthersData.membership :=
  ((primrecInProof_8 _ _ fun _ => rfl).comp (primrecPrimcodable.comp
    (primrecPrimcodable_2.comp (primrecPrimcodable_2.comp (primrecPrimcodable_2.comp
    (primrecPrimcodable_2.comp (primrecPrimcodable_2.comp (primrecPrimcodable_2.comp
    (primrecPrimcodable_2.comp (primrecPrimcodable_2.comp (primrecPrimcodable_2.comp
    (primrecGt_30)))))))))))).of_eq fun _ => rfl

private theorem primrecInProof_64 : Primrec OthersDegreeLeadingOthersData.naturalInProof_21 :=
  ((primrecInProof_8 _ _ fun _ => rfl).comp (primrecPrimcodable.comp
    (primrecPrimcodable_2.comp (primrecPrimcodable_2.comp (primrecPrimcodable_2.comp
    (primrecPrimcodable_2.comp (primrecPrimcodable_2.comp (primrecPrimcodable_2.comp
    (primrecPrimcodable_2.comp (primrecPrimcodable_2.comp (primrecPrimcodable_2.comp
    (primrecPrimcodable_2.comp (primrecGt_30))))))))))))).of_eq fun _ => rfl

private theorem primrecCover : Primrec OthersDegreeLeadingOthersData.cover :=
  ((primrecInProof_8 _ _ fun _ => rfl).comp (primrecPrimcodable_2.comp
    (primrecPrimcodable_2.comp (primrecPrimcodable_2.comp (primrecPrimcodable_2.comp
    (primrecPrimcodable_2.comp (primrecPrimcodable_2.comp (primrecPrimcodable_2.comp
    (primrecPrimcodable_2.comp (primrecPrimcodable_2.comp (primrecPrimcodable_2.comp
    (primrecPrimcodable_2.comp (primrecGt_30))))))))))))).of_eq fun _ => rfl

private theorem logGtEqOthers_2 (n : ℕ) (s : OthersDegreeLeadingOthersData) :
    s.logGt n = fun i => !((n :: s.others).contains i) := by
  funext i
  by_cases hi : i = n <;> simp [OthersDegreeLeadingOthersData.logGt, hi]

private theorem logGtEqOthers (n : ℕ) (s : OthersDegreeLeadingOthersData) :
    (fun i => s.logGt n i || i == n) =
      fun i => !((s.others.filter fun a => decide (¬ a = n)).contains i) := by
  funext i
  rw [Bool.eq_iff_iff]
  by_cases hi : i = n
  · subst hi
    simp [OthersDegreeLeadingOthersData.logGt]
  · simp [OthersDegreeLeadingOthersData.logGt, hi]

private theorem computableGtAllRange (h : ComputableConstCondition) {α : Type*} [Primcodable α]
    {N : α → ℕ} {S : α → OthersDegreeLeadingOthersData} {F : α → othersInProof_2} (hN : Computable N)
    (hS : Computable S) (hF : Computable F) :
    Computable fun a => allRange (N a + 1) ((S a).logGt (N a)) (F a) := by
  have hu := h.2.2.2.2.2.2.2.2.2.2.2.1
  refine (hu.comp ((Primrec.nat_add.to_comp.comp hN (Computable.const 1)).pair
    ((Primrec.list_cons.to_comp.comp hN
    (primrecOthers.to_comp.comp hS)).pair hF))).of_eq fun a => ?_
  simp only [logGtEqOthers_2]

private theorem computableGtAllRange_2 (h : ComputableConstCondition) {α : Type*} [Primcodable α]
    {N : α → ℕ} {S : α → OthersDegreeLeadingOthersData} {F : α → othersInProof_2} (hN : Computable N)
    (hS : Computable S) (hF : Computable F) :
    Computable fun a => allRange (N a + 1) (fun i => (S a).logGt (N a) i || i == N a) (F a) := by
  have hu := h.2.2.2.2.2.2.2.2.2.2.2.1
  have hfil : Computable fun a => (S a).others.filter fun b => decide (¬ b = N a) :=
    (PrimrecRel.listFilter Primrec.eq.not).to_comp.comp (primrecOthers.to_comp.comp hS) hN
  refine (hu.comp ((Primrec.nat_add.to_comp.comp hN (Computable.const 1)).pair
    (hfil.pair hF))).of_eq fun a => ?_
  simp only [logGtEqOthers]

private theorem computableGtMvPolynomial (h : ComputableConstCondition) :
    Computable fun p : ℕ × OthersDegreeLeadingOthersData => p.2.mvPolynomialInProof_165 p.1 := by
  obtain ⟨haddImpl, -, hmul, hpowImpl, -, hvar, -⟩ := h
  exact haddImpl.comp (hmul.comp (primrecLeading.to_comp.comp Computable.snd)
    (hpowImpl.comp (hvar.comp Computable.fst) (primrecDegree.to_comp.comp Computable.snd)))
    (primrecRemainder.to_comp.comp Computable.snd)

private theorem computableGtEquations (h : ComputableConstCondition) :
    Computable fun p : ℕ × OthersDegreeLeadingOthersData => p.2.equations p.1 := by
  have hG := computableGtMvPolynomial h
  obtain ⟨haddImpl, hneg, hmul, -, -, hvar, -⟩ := h
  have hg : Computable₂ fun (p : ℕ × OthersDegreeLeadingOthersData) (x : ℕ × othersInProof_2) =>
      intermediateFieldGt (mul p.2.denominator (existsArithmeticAbelianHeights x.1)) x.2 :=
    haddImpl.comp (hmul.comp (primrecDenominator.to_comp.comp (Computable.snd.comp Computable.fst))
      (hvar.comp (Computable.fst.comp Computable.snd)))
      (hneg.comp (Computable.snd.comp Computable.snd))
  exact Primrec.list_cons.to_comp.comp hG (computableGt_67
    (primrecZip.to_comp.comp (primrecOthers.to_comp.comp Computable.snd)
      (primrecInProof_27.to_comp.comp Computable.snd)) hg)

private theorem computableGtMvPolynomial_2 (h : ComputableConstCondition) :
    Computable fun x : ℕ × OthersDegreeLeadingOthersData × List othersInProof_2 × List othersInProof_2 =>
      (x.2.1.mvPolynomialInProof_60.length == x.1 && decide x.2.1.others.Nodup &&
        x.2.1.others.all (· < x.1) && decide (0 < x.2.1.degree) &&
        x.2.1.othersInProof.length == x.2.1.others.length &&
        allRange (x.1 + 1) (x.2.1.logGt x.1) x.2.1.leading &&
        allRange (x.1 + 1) (fun i => x.2.1.logGt x.1 i || i == x.1) x.2.1.remainder &&
        x.2.1.remainder.all (fun t => t.1.getD x.1 0 < x.2.1.degree) &&
        allRange (x.1 + 1) (x.2.1.logGt x.1) x.2.1.denominator &&
        x.2.1.othersInProof.all (allRange (x.1 + 1) fun i => x.2.1.logGt x.1 i || i == x.1) &&
        allRange (x.1 + 1) (x.2.1.logGt x.1) x.2.1.discriminant) := by
  have hn : Computable fun x : ℕ × OthersDegreeLeadingOthersData × List othersInProof_2 × List othersInProof_2 => x.1 :=
    Computable.fst
  have hs : Computable fun x : ℕ × OthersDegreeLeadingOthersData × List othersInProof_2 × List othersInProof_2 => x.2.1 :=
    Computable.fst.comp Computable.snd
  refine computableGt_37 (computableGt_37 (computableGt_37 (computableGt_37 (computableGt_37
    (computableGt_37 (computableGt_37 (computableGt_37 (computableGt_37 (computableGt_37 ?_ ?_) ?_) ?_)
      ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact Primrec.beq.to_comp.comp
      (Primrec.list_length.to_comp.comp (primrecMvPolynomial_2.to_comp.comp hs)) hn
  · exact computableGtNodup.comp (primrecOthers.to_comp.comp hs)
  · exact computableGtAll
      (p := fun (x : ℕ × OthersDegreeLeadingOthersData × List othersInProof_2 × List othersInProof_2) (i : ℕ) => decide (i < x.1))
      (primrecOthers.to_comp.comp hs)
      (Primrec.nat_lt.decide.to_comp.comp Computable.snd (hn.comp Computable.fst))
  · exact Primrec.nat_lt.decide.to_comp.comp (Computable.const 0)
      (primrecDegree.to_comp.comp hs)
  · exact Primrec.beq.to_comp.comp
      (Primrec.list_length.to_comp.comp (primrecInProof_27.to_comp.comp hs))
      (Primrec.list_length.to_comp.comp (primrecOthers.to_comp.comp hs))
  · exact computableGtAllRange h hn hs (primrecLeading.to_comp.comp hs)
  · exact computableGtAllRange_2 h hn hs (primrecRemainder.to_comp.comp hs)
  · exact computableGtAll (p := fun (x : ℕ × OthersDegreeLeadingOthersData × List othersInProof_2 × List othersInProof_2)
        (t : List ℕ × ℤ) => decide (t.1.getD x.1 0 < x.2.1.degree))
      (primrecRemainder.to_comp.comp hs)
      (Primrec.nat_lt.decide.to_comp.comp ((Primrec.list_getD 0).to_comp.comp
        (Computable.fst.comp Computable.snd) (hn.comp Computable.fst))
        (primrecDegree.to_comp.comp (hs.comp Computable.fst)))
  · exact computableGtAllRange h hn hs (primrecDenominator.to_comp.comp hs)
  · exact computableGtAll (primrecInProof_27.to_comp.comp hs)
      (computableGtAllRange_2 h (hn.comp Computable.fst) (hs.comp Computable.fst)
        Computable.snd)
  · exact computableGtAllRange h hn hs (primrecDiscriminant.to_comp.comp hs)

private theorem computableGtNormIdentity (h : ComputableConstCondition) :
    Computable fun x : ℕ × OthersDegreeLeadingOthersData × List othersInProof_2 × List othersInProof_2 =>
      (allFilterRange (x.1 + 1) (add (mul x.2.1.normIdentity_2.1 (x.2.1.mvPolynomialInProof_165 x.1))
          (mul x.2.1.normIdentity_2.2 (evalGt_2 x.1 (x.2.1.mvPolynomialInProof_165 x.1)))) x.2.1.discriminant &&
        allFilterRange (x.1 + 1) (mul x.2.1.leading x.2.1.intermediateFieldInProof_23.1) x.2.1.delta &&
        allFilterRange (x.1 + 1) (mul x.2.1.denominator x.2.1.intermediateFieldInProof_23.2.1) x.2.1.delta &&
        allFilterRange (x.1 + 1) (mul x.2.1.discriminant x.2.1.intermediateFieldInProof_23.2.2.1) x.2.1.delta &&
        allFilterRange (x.1 + 1) (mul (mul (evalGt_2 x.1 (x.2.1.mvPolynomialInProof_165 x.1))
          (pow x.2.1.denominator x.2.1.others.length)) x.2.1.intermediateFieldInProof_23.2.2.2) x.2.1.delta) := by
  have hn : Computable fun x : ℕ × OthersDegreeLeadingOthersData × List othersInProof_2 × List othersInProof_2 => x.1 :=
    Computable.fst
  have hs : Computable fun x : ℕ × OthersDegreeLeadingOthersData × List othersInProof_2 × List othersInProof_2 => x.2.1 :=
    Computable.fst.comp Computable.snd
  have hG := (computableGtMvPolynomial h).comp (hn.pair hs)
  obtain ⟨haddImpl, -, hmul, hpowImpl, -, -, hpd, -, -, -, heq, -⟩ := h
  have hm := Primrec.nat_add.to_comp.comp hn (Computable.const 1)
  have argumentInProof_46 := primrecDelta.to_comp.comp hs
  have hq := primrecIntermediateField.to_comp.comp hs
  have hDLeCard := hpd.comp hn hG
  refine computableGt_37 (computableGt_37 (computableGt_37 (computableGt_37 ?_ ?_) ?_) ?_) ?_
  · exact (heq.comp (hm.pair ((haddImpl.comp
      (hmul.comp (Computable.fst.comp (primrecNormIdentity.to_comp.comp hs)) hG)
      (hmul.comp (Computable.snd.comp (primrecNormIdentity.to_comp.comp hs)) hDLeCard)).pair
      (primrecDiscriminant.to_comp.comp hs)))).of_eq fun _ => rfl
  · exact (heq.comp (hm.pair ((hmul.comp (primrecLeading.to_comp.comp hs)
      (Computable.fst.comp hq)).pair argumentInProof_46))).of_eq fun _ => rfl
  · exact (heq.comp (hm.pair ((hmul.comp (primrecDenominator.to_comp.comp hs)
      (Computable.fst.comp (Computable.snd.comp hq))).pair argumentInProof_46))).of_eq fun _ => rfl
  · exact (heq.comp (hm.pair ((hmul.comp (primrecDiscriminant.to_comp.comp hs)
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hq)))).pair argumentInProof_46))).of_eq
      fun _ => rfl
  · exact (heq.comp (hm.pair ((hmul.comp (hmul.comp hDLeCard
      (hpowImpl.comp (primrecDenominator.to_comp.comp hs)
        (Primrec.list_length.to_comp.comp (primrecOthers.to_comp.comp hs))))
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp hq)))).pair argumentInProof_46))).of_eq
      fun _ => rfl

private theorem computableGtMembership (h : ComputableConstCondition) :
    Computable fun x : ℕ × OthersDegreeLeadingOthersData × List othersInProof_2 × List othersInProof_2 =>
      (x.2.1.membership.length == x.2.2.1.length &&
        ((x.2.2.1.map (trunc x.1)).zip x.2.1.membership).all (fun y =>
          y.2.length == (x.2.1.equations x.1).length &&
            allFilterRange (x.1 + 1) (mul x.2.1.delta y.1) (foldrInProof (y.2.zip (x.2.1.equations x.1))))) := by
  have hn : Computable fun x : ℕ × OthersDegreeLeadingOthersData × List othersInProof_2 × List othersInProof_2 => x.1 :=
    Computable.fst
  have hs : Computable fun x : ℕ × OthersDegreeLeadingOthersData × List othersInProof_2 × List othersInProof_2 => x.2.1 :=
    Computable.fst.comp Computable.snd
  have hρ : Computable fun x : ℕ × OthersDegreeLeadingOthersData × List othersInProof_2 × List othersInProof_2 => x.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have heqs := (computableGtEquations h).comp (hn.pair hs)
  obtain ⟨-, -, hmul, -, -, -, -, htrImpl, hspImpl, -, heq, -⟩ := h
  have ringKrullDimInProof : Computable₂ fun (x : ℕ × OthersDegreeLeadingOthersData × List othersInProof_2 × List othersInProof_2)
      (p : othersInProof_2) => trunc x.1 p := by
    have hT := htrImpl.comp (hn.comp Computable.fst) Computable.snd
    exact hT
  have hmapImpl := computableGt_67 hρ ringKrullDimInProof
  have hReduceOrderEqRange : Computable₂ fun (x : ℕ × OthersDegreeLeadingOthersData × List othersInProof_2 × List othersInProof_2)
      (y : othersInProof_2 × List othersInProof_2) =>
      (y.2.length == (x.2.1.equations x.1).length &&
        allFilterRange (x.1 + 1) (mul x.2.1.delta y.1) (foldrInProof (y.2.zip (x.2.1.equations x.1)))) := by
    have hT := computableGt_37 (Primrec.beq.to_comp.comp
        (Primrec.list_length.to_comp.comp (Computable.snd.comp Computable.snd))
        (Primrec.list_length.to_comp.comp (heqs.comp Computable.fst)))
      (heq.comp ((Primrec.nat_add.to_comp.comp (hn.comp Computable.fst) (Computable.const 1)).pair
        ((hmul.comp (primrecDelta.to_comp.comp (hs.comp Computable.fst))
          (Computable.fst.comp Computable.snd)).pair
        (hspImpl.comp (primrecZip.to_comp.comp (Computable.snd.comp Computable.snd)
          (heqs.comp Computable.fst))))))
    exact hT
  refine computableGt_37 ?_ ?_
  · exact (Primrec.beq.to_comp.comp
      (Primrec.list_length.to_comp.comp (primrecMembership.to_comp.comp hs))
      (Primrec.list_length.to_comp.comp hρ)).of_eq fun _ => rfl
  · exact (computableGtAll
      (primrecZip.to_comp.comp hmapImpl (primrecMembership.to_comp.comp hs)) hReduceOrderEqRange).of_eq
      fun _ => rfl

private theorem computableGtCover (h : ComputableConstCondition) :
    Computable fun x : ℕ × OthersDegreeLeadingOthersData × List othersInProof_2 × List othersInProof_2 =>
      (x.2.1.cover.length == (x.2.1.equations x.1).length &&
        ((x.2.1.equations x.1).zip x.2.1.cover).all (fun y =>
          y.2.1.length == x.2.2.1.length && y.2.2.length == x.2.2.2.length &&
            allFilterRange x.1 (mul (pow (flatMapTake x.1 x.2.1.mvPolynomialInProof_60 x.2.1.delta) x.2.1.naturalInProof_21)
                    (pow (flatMapTake x.1 x.2.1.mvPolynomialInProof_60 y.1) x.2.1.naturalInProof_21))
              (add (foldrInProof (y.2.1.zip x.2.2.1)) (foldrInProof (y.2.2.zip x.2.2.2))))) := by
  have hn : Computable fun x : ℕ × OthersDegreeLeadingOthersData × List othersInProof_2 × List othersInProof_2 => x.1 :=
    Computable.fst
  have hs : Computable fun x : ℕ × OthersDegreeLeadingOthersData × List othersInProof_2 × List othersInProof_2 => x.2.1 :=
    Computable.fst.comp Computable.snd
  have hρ : Computable fun x : ℕ × OthersDegreeLeadingOthersData × List othersInProof_2 × List othersInProof_2 => x.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have he : Computable fun x : ℕ × OthersDegreeLeadingOthersData × List othersInProof_2 × List othersInProof_2 => x.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have heqs := (computableGtEquations h).comp (hn.pair hs)
  obtain ⟨haddImpl, -, hmul, hpowImpl, -, -, -, -, hspImpl, hsub, heq, -⟩ := h
  have hx : Computable fun q : (ℕ × OthersDegreeLeadingOthersData × List othersInProof_2 × List othersInProof_2) ×
      (othersInProof_2 × (List othersInProof_2 × List othersInProof_2)) => q.1 := Computable.fst
  have hy : Computable fun q : (ℕ × OthersDegreeLeadingOthersData × List othersInProof_2 × List othersInProof_2) ×
      (othersInProof_2 × (List othersInProof_2 × List othersInProof_2)) => q.2 := Computable.snd
  have hGt_18 : ∀ {F : (ℕ × OthersDegreeLeadingOthersData × List othersInProof_2 × List othersInProof_2) ×
      (othersInProof_2 × (List othersInProof_2 × List othersInProof_2)) → othersInProof_2}, Computable F →
      Computable fun q => flatMapTake q.1.1 q.1.2.1.mvPolynomialInProof_60 (F q) := fun hF =>
    (hsub.comp ((hn.comp hx).pair ((primrecMvPolynomial_2.to_comp.comp (hs.comp hx)).pair hF))).of_eq
      fun _ => rfl
  have hce := primrecInProof_64.to_comp.comp (hs.comp hx)
  have hReduceOrderEqRange : Computable₂ fun (x : ℕ × OthersDegreeLeadingOthersData × List othersInProof_2 × List othersInProof_2)
      (y : othersInProof_2 × (List othersInProof_2 × List othersInProof_2)) =>
      (y.2.1.length == x.2.2.1.length && y.2.2.length == x.2.2.2.length &&
        allFilterRange x.1 (mul (pow (flatMapTake x.1 x.2.1.mvPolynomialInProof_60 x.2.1.delta) x.2.1.naturalInProof_21)
                (pow (flatMapTake x.1 x.2.1.mvPolynomialInProof_60 y.1) x.2.1.naturalInProof_21))
          (add (foldrInProof (y.2.1.zip x.2.2.1)) (foldrInProof (y.2.2.zip x.2.2.2)))) := by
    have hT := computableGt_37 (computableGt_37
      (Primrec.beq.to_comp.comp
        (Primrec.list_length.to_comp.comp (Computable.fst.comp (Computable.snd.comp hy)))
        (Primrec.list_length.to_comp.comp (hρ.comp hx)))
      (Primrec.beq.to_comp.comp
        (Primrec.list_length.to_comp.comp (Computable.snd.comp (Computable.snd.comp hy)))
        (Primrec.list_length.to_comp.comp (he.comp hx))))
      (heq.comp ((hn.comp hx).pair ((hmul.comp
          (hpowImpl.comp (hGt_18 (primrecDelta.to_comp.comp (hs.comp hx))) hce)
          (hpowImpl.comp (hGt_18 (Computable.fst.comp hy)) hce)).pair
        (haddImpl.comp
          (hspImpl.comp (primrecZip.to_comp.comp (Computable.fst.comp (Computable.snd.comp hy))
            (hρ.comp hx)))
          (hspImpl.comp (primrecZip.to_comp.comp (Computable.snd.comp (Computable.snd.comp hy))
            (he.comp hx)))))))
    exact hT
  refine computableGt_37 ?_ ?_
  · exact (Primrec.beq.to_comp.comp
      (Primrec.list_length.to_comp.comp (primrecCover.to_comp.comp hs))
      (Primrec.list_length.to_comp.comp heqs)).of_eq fun _ => rfl
  · exact (computableGtAll
      (primrecZip.to_comp.comp heqs (primrecCover.to_comp.comp hs)) hReduceOrderEqRange).of_eq
      fun _ => rfl

private theorem computableGtCheck (h : ComputableConstCondition) :
    Computable fun x : ℕ × OthersDegreeLeadingOthersData × List othersInProof_2 × List othersInProof_2 =>
      x.2.1.check x.1 x.2.2.1 x.2.2.2 := by
  have hA := computableGtMvPolynomial_2 h
  have hB := computableGtNormIdentity h
  have hC := computableGtMembership h
  have hD := computableGtCover h
  refine (computableGt_37 (computableGt_37 (computableGt_37 hA hB) hC) hD).of_eq fun x => ?_
  simp only [OthersDegreeLeadingOthersData.check, Bool.and_assoc]

private theorem computableGtSize_3 (h : ComputableConstCondition) :
    Computable fun p : ℕ × OthersDegreeLeadingOthersData => p.2.size p.1 := by
  have heqs := computableGtEquations h
  have hsize := h.2.2.2.2.2.2.2.2.2.2.2.2
  have hl := computableGtSum_4 (computableGt_67 (g := fun (_ : ℕ × OthersDegreeLeadingOthersData) (z : ℤ) =>
    z.natAbs) (primrecMvPolynomial_2.to_comp.comp Computable.snd)
    (primrecNatAbs.to_comp.comp Computable.snd))
  have hp := computableGtSum_4 (computableGt_67
    (g := fun (p : ℕ × OthersDegreeLeadingOthersData) (q : othersInProof_2) => othersInProof_2.size (p.1 + 1) q)
    (Primrec.list_cons.to_comp.comp (primrecDelta.to_comp.comp Computable.snd) heqs)
    (hsize.comp (Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.fst)
      (Computable.const 1)) Computable.snd))
  exact Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp Computable.fst (Computable.const 1)) hl) hp

theorem hconstDeltaFoldr : OthersCondition := by
  intro h
  have hAevalDistinct_9 := computableGtCheck h
  have hsdImpl := computableGtSize_3 h
  obtain ⟨haddImpl, -, -, -, hconst, -, -, -, hspImpl, hsub, heq, -⟩ := h
  refine ⟨?_, ?_⟩
  · simp only [deltaFoldr]
    have hn : Computable fun y : ℕ × List othersInProof_2 × othersInProof_3 => y.1 := Computable.fst
    have hρ : Computable fun y : ℕ × List othersInProof_2 × othersInProof_3 => y.2.1 :=
      Computable.fst.comp Computable.snd
    have hS : Computable fun y : ℕ × List othersInProof_2 × othersInProof_3 => y.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have hA : Computable fun y : ℕ × List othersInProof_2 × othersInProof_3 => y.2.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
    have hB : Computable fun y : ℕ × List othersInProof_2 × othersInProof_3 => y.2.2.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
        Computable.snd)))
    have hz : Computable fun y : ℕ × List othersInProof_2 × othersInProof_3 => y.2.2.2.2.2 :=
      Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
        Computable.snd)))
    have hg : Computable₂ fun (y : ℕ × List othersInProof_2 × othersInProof_3) (s : OthersDegreeLeadingOthersData) =>
        s.deltaInProof y.1 := by
      have hT := hsub.comp ((hn.comp Computable.fst).pair
        ((primrecMvPolynomial_2.to_comp.comp Computable.snd).pair
          (primrecDelta.to_comp.comp Computable.snd)))
      exact hT
    have hdel := computableGt_67 hS hg
    have hReduceOrderEqRange : Computable₂ fun (y : ℕ × List othersInProof_2 × othersInProof_3) (t : ℕ) =>
        (y.2.2.1.getD t default).check y.1 y.2.1
          ((y.2.2.1.map (OthersDegreeLeadingOthersData.deltaInProof y.1)).take t) := by
      have hT := hAevalDistinct_9.comp ((hn.comp Computable.fst).pair
        (((Primrec.list_getD default).to_comp.comp (hS.comp Computable.fst) Computable.snd).pair
          ((hρ.comp Computable.fst).pair
            (Primrec.list_take.to_comp.comp Computable.snd (hdel.comp Computable.fst)))))
      exact hT
    refine computableGt_37 (computableGt_37 (computableGt_37 (computableGt_37 ?_ ?_) ?_) ?_) ?_
    · exact (Primrec.not.to_comp.comp (Primrec.beq.to_comp.comp hz (Computable.const 0))).of_eq
        fun _ => rfl
    · exact (Primrec.beq.to_comp.comp (Primrec.list_length.to_comp.comp hA)
        (Primrec.list_length.to_comp.comp hρ)).of_eq fun _ => rfl
    · exact (Primrec.beq.to_comp.comp (Primrec.list_length.to_comp.comp hB)
        (Primrec.list_length.to_comp.comp hS)).of_eq fun _ => rfl
    · exact (heq.comp (hn.pair ((haddImpl.comp (hspImpl.comp (primrecZip.to_comp.comp hA hρ))
        (hspImpl.comp (primrecZip.to_comp.comp hB hdel))).pair (hconst.comp hz)))).of_eq
        fun _ => rfl
    · exact (computableGtAll (Primrec.list_range.to_comp.comp
        (Primrec.list_length.to_comp.comp hS)) hReduceOrderEqRange).of_eq fun _ => rfl
  · have hS : Computable fun y : ℕ × othersInProof_3 => y.2.1 := Computable.fst.comp Computable.snd
    have hg : Computable₂ fun (y : ℕ × othersInProof_3) (s : OthersDegreeLeadingOthersData) => s.size y.1 := by
      have hp : Computable fun p : (ℕ × othersInProof_3) × OthersDegreeLeadingOthersData => (p.1.1, p.2) :=
        (Computable.fst.comp Computable.fst).pair Computable.snd
      have hT := hsdImpl.comp hp
      exact hT
    have hsum := computableGtSum_4 (computableGt_67 hS hg)
    exact (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp hsum Computable.fst)
      (Computable.const 1)).of_eq fun y => rfl

end Arithmetic.AbelianHeights

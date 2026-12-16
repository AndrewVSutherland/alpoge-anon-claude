import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.GetDEqDefaultMapInjLeft

namespace ComputableAlgebraicNumbers.AndIffRightOfImpDecideEqTrueEqTheory

open affineHeightIdeal Polynomial
open OptionToListOptionSomeIffTheory

variable [Primcodable AlgebraicNumbers]

theorem algebraicNumbersIff [PrimcodableAlgebraicNumbersClass] :
    ∃ R : ℕ → List AlgebraicNumbers, Computable R ∧ ∀ b z, z ∈ R b ↔ z ∈ ElimExpCondition b := by
  classical
  obtain ⟨R, h1, h2⟩ := existsAlgebraicNumbersComputable
  have hq : Computable fun f : List ℤ => decide (∃ a ∈ f, a ≠ 0) :=
    (computablePredGt_4 (r := fun _ (a : ℤ) => a ≠ 0) (computablePredIdentity (by fun_prop) (by fun_prop)).not (by fun_prop)).decide
  refine ⟨fun b => ((flatMapInProof (PrImpl.computableGt_9 b) (b + 1)).filter fun f => decide (∃ a ∈ f, a ≠ 0)).flatMap
    fun f => R (f.map fun a : ℤ => (a : AlgebraicNumbers)),
    computableGtFlatMap (computableGtFilter (by fun_prop) (hq.comp Computable.snd)) (by fun_prop), fun b z => ?_⟩
  rw [algebraicNumbersIff_4]
  simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq, and_assoc]
  refine exists_congr fun f => and_congr_right fun _ => and_congr_right fun ⟨a, ha, h0⟩ => ?_
  exact h2 _ ⟨a, List.mem_map.2 ⟨a, ha, rfl⟩, by simpa using h0⟩ z

theorem algebraicNumbersIff_2 [PrimcodableAlgebraicNumbersClass] : ∃ S : List AlgebraicNumbers → List AlgebraicNumbers × ℕ, Computable S ∧ ∀ xs,
    (∀ z ∈ xs, z ∈ (S xs).1) ∧ ∀ z, z ∈ (S xs).1 ↔ z ∈ ElimExpCondition (S xs).2 := by
  obtain ⟨R, h1, h2⟩ := algebraicNumbersIff
  obtain ⟨b, k1Impl, k2Impl⟩ := matrixIdentity_54 (r := fun (xs : List AlgebraicNumbers) (b : ℕ) => ∀ z ∈ xs, z ∈ R b)
    (by pairInProof_28) fun xs => by simpa [h2] using existsNilCons_2 xs
  exact ⟨fun xs => (R (b xs), b xs), by fun_prop, fun xs => ⟨k2Impl xs, h2 _⟩⟩

theorem computablePredIdentity_3 (hc : ComputablePredAlgebraicNumbers) {A : Type} [Primcodable A] {l l' : A → List AlgebraicNumbers} (hl : Computable l)
    (hl' : Computable l') : ComputablePred fun a => ∃ g : RingAut AlgebraicNumbers, (l a).map g = l' a :=
  computablePredGt hc (hl.pair hl')

theorem algebraicNumbersIffRingAut [PrimcodableAlgebraicNumbersClass] (hc : ComputablePredAlgebraicNumbers) :
    ∃ I : List AlgebraicNumbers × List AlgebraicNumbers → List (List AlgebraicNumbers), Computable I ∧ ∀ fixed xs spanUniv_3,
      spanUniv_3 ∈ I (fixed, xs) ↔ ∃ g : RingAut AlgebraicNumbers, (∀ z ∈ fixed, g z = z) ∧ xs.map g = spanUniv_3 := by
  classical
  obtain ⟨R, h1, h2⟩ := algebraicNumbersIff
  obtain ⟨b, k1Impl, k2Impl⟩ := matrixIdentity_54 (r := fun (xs : List AlgebraicNumbers) (b : ℕ) => ∀ z ∈ xs, z ∈ R b)
    (computablePredGt_3 (r := fun (y : List AlgebraicNumbers × ℕ) z => z ∈ R y.2) (evalMembership (by fun_prop) (by fun_prop))
      (by fun_prop)) fun xs => by simpa [h2] using existsNilCons_2 xs
  refine ⟨fun x => (flatMapInProof (R (b x.2)) x.2.length).filter fun spanUniv_3 =>
      decide (∃ g : RingAut AlgebraicNumbers, (x.1 ++ x.2).map g = x.1 ++ spanUniv_3),
    computableGtFilter (by fun_prop) (computablePredGt hc
      (g := fun y : (List AlgebraicNumbers × List AlgebraicNumbers) × List AlgebraicNumbers => (y.1.1 ++ y.1.2, y.1.1 ++ y.2))
      (by fun_prop)).decide, fun fixed xs spanUniv_3 => ?_⟩
  simp only [List.mem_filter, decide_eq_true_eq, fixedIff, flatMapIff]
  refine and_iff_right_of_imp ?_
  rintro ⟨g, -, rfl⟩
  refine ⟨by simp, fun a ha => ?_⟩
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
  exact (h2 _ _).2 (polynomialHomEvalMem g ((h2 _ _).1 (k2Impl xs z hz)))

theorem computablePredGtGen [PrimcodableAlgebraicNumbersClass] (hc : ComputablePredAlgebraicNumbers) :
    ComputablePred fun x : AlgebraicNumbers × AlgebraicNumbers => x.2 ∈ gen x.1 := by
  obtain ⟨I, h1, h2⟩ := algebraicNumbersIffRingAut hc
  refine (computablePredGt_3 (r := fun (x : AlgebraicNumbers × AlgebraicNumbers) spanUniv_3 => spanUniv_3 = [x.2]) (computablePredIdentity (by fun_prop) (by fun_prop))
    (l := fun x => I ([x.1], [x.2])) (by fun_prop)).of_eq fun x => ?_
  simp only [zIdentity_34, h2]
  constructor
  · intro h g hg
    simpa using h _ ⟨g, by simpa using hg, rfl⟩
  · rintro h _ ⟨g, hg, rfl⟩
    simpa using h g (by simpa using hg)

theorem algebraicNumbersIffGen [PrimcodableAlgebraicNumbersClass] (hc : ComputablePredAlgebraicNumbers) :
    ∃ I : AlgebraicNumbers × List AlgebraicNumbers → List (List AlgebraicNumbers), Computable I ∧ ∀ α xs spanUniv_3,
      spanUniv_3 ∈ I (α, xs) ↔ ∃ g : DualCondition (gen α), xs.map g.1 = spanUniv_3 := by
  obtain ⟨I, h1, h2⟩ := algebraicNumbersIffRingAut hc
  refine ⟨fun x => I ([x.1], x.2), by fun_prop, fun α xs spanUniv_3 => (h2 _ _ _).trans ?_⟩
  exact ⟨fun ⟨g, a, b⟩ => ⟨⟨g, genIff_2.2 (a α (by simp))⟩, b⟩,
    fun ⟨g, b⟩ => ⟨g.1, by simpa using genIff_2.1 g.2, b⟩⟩

end ComputableAlgebraicNumbers.AndIffRightOfImpDecideEqTrueEqTheory

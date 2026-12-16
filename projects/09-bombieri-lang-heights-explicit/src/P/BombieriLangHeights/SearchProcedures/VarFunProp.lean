import P.BombieriLangHeights.SearchProcedures.FlatMapSize

noncomputable section

namespace Arithmetic.SearchHeights

open MvPolynomial V.SchemeSetting ArithmeticSearchHeightsCondition_3

theorem varFunProp : ArithmeticSearchHeightsCondition_3 := by
  intro hC hE
  exact {
    comp := fun {_ _ _ _ _ f} ⟨c, hc, hvImpl⟩ hf => ⟨fun a => c (f a), hc.comp hf, fun a => hvImpl (f a)⟩
    var := fun {_ _ f} hf => ⟨fun a => [(false, [f a])], by fun_prop, fun a => by simp [SearchProcedure.val]⟩
    int := fun {_ _ f} hf => ⟨fun a => List.replicate (f a).toNat (false, []) ++ List.replicate (-f a).toNat (true, []),
      by fun_prop, fun a => by
        rw [searchProcedureIdentity_2]
        obtain ⟨n, h | h⟩ := Int.eq_nat_or_neg (f a) <;> simp [SearchProcedure.val, List.sum_replicate, h]⟩
    add := fun ⟨c, hc, hcvImpl⟩ ⟨d, hd, hRangeNotMem⟩ => ⟨fun a => c a ++ d a, by fun_prop, fun a => by
      rw [searchProcedureMvPolynomial_2 hC, hcvImpl, hRangeNotMem]⟩
    sub := fun ⟨c, hc, hcvImpl⟩ ⟨d, hd, hRangeNotMem⟩ => ⟨fun a => SearchProcedure.intermediateFieldGt (c a) (d a), by fun_prop, fun a => by
      rw [evalIdentity_16 hC, hcvImpl, hRangeNotMem]⟩
    mul := fun ⟨c, hc, hcvImpl⟩ ⟨d, hd, hRangeNotMem⟩ => ⟨fun a => SearchProcedure.mul (c a) (d a), by fun_prop, fun a => by
      rw [searchProcedureMvPolynomial hC, hcvImpl, hRangeNotMem]⟩
    ite := fun {_ _ _ _ b _} hb ⟨c, hc, hcvImpl⟩ ⟨d, hd, hRangeNotMem⟩ => ⟨fun a => if b a then c a else d a,
      ComputableAlgebraicNumbers.affineHeightIdeal.computableGt_2 hb hc hd, fun a => by dsimp only; split_ifs <;> simp [hcvImpl, hRangeNotMem]⟩
    sum := fun {_ _ n _} hn ⟨c, hc, hcvImpl⟩ => ⟨fun a => (List.range (n a)).flatMap fun i => c (a, i), by fun_prop,
      fun a => by rw [mvPolynomialEqSum_6, rangeIdentity_111]; simp only [hcvImpl]⟩
    prod := fun {_ _ n _} hn ⟨c, hc, hcvImpl⟩ => ⟨fun a => searchProcedure (List.range (n a)) fun i => c (a, i), by fun_prop,
      fun a => by rw [searchProcedureMvPolynomial_3 hC, rangeIdentity_127]; simp only [hcvImpl]⟩
    subst := fun ⟨c, hc, hcvImpl⟩ ⟨d, hd, hRangeNotMem⟩ => ⟨fun a => searchProcedure_7 (c a) fun i => d (a, i), by fun_prop,
      fun a => by rw [searchProcedureMvPolynomial_5 hC]; simp only [hRangeNotMem]; rw [aevalMvPolynomial hC, hcvImpl]; rfl⟩
    det := fun {_ _ n _} hn ⟨c, hc, hcvImpl⟩ => ⟨fun a => searchProcedure_7 (searchProcedure_9 (n a))
      (fun k => c (a, (Nat.unpair k).1, (Nat.unpair k).2)), by fun_prop, fun a => by
        rw [searchProcedureMvPolynomial_5 hC]
        simp only [hcvImpl]
        rw [aevalMvPolynomial hC, mvPolynomialEqSpecIdentity hC, specIdentity, AlgHom.map_det]
        congr 1
        ext i j
        simp [Nat.unpair_pair]⟩
    isZero := fun ⟨c, hc, hcvImpl⟩ => ComputablePred.computable_iff.2 ⟨fun a => SearchProcedure.allCountP (c a),
      computableSearchProcedure_3.comp hc, funext fun a => propext (by rw [mvPolynomialEqZero_7 hC, hcvImpl])⟩
    deriv := computableSearchProcedure_2
    size := by
      show Computable fun c : SearchProcedure => (c.map fun m => m.2.length + 1).sum
      fun_prop
    bounded := fun c v hvImpl => boundedDegreeSearchHeights c v hvImpl
    enumerate := renameIdentity_14 hC hE }

end Arithmetic.SearchHeights

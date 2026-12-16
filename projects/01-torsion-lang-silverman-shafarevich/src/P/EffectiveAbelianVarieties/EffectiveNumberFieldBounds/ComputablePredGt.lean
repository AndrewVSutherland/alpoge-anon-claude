import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.PrimcodableAlgebraicNumbersCondition
import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.ComputablePredGt

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory ComputableAlgebraicNumbers ComputableAlgebraicNumbers.affineHeightIdeal

theorem rangeIff_27 {b : ℕ} {δ u : GaloisIsCommMonObjOfIsProperOfTheory.AlgebraicNumbers} {l : List GaloisIsCommMonObjOfIsProperOfTheory.AlgebraicNumbers} (h : ∀ z ∈ l, z / u ∈ ElimExpCondition b) :
    PrimeAlgebraicNumbersCondition_3 δ u {z | z ∈ l} ↔ δ = 0 ∨ (∃ z ∈ l, ¬ z = 0) ∧ (u = 0 ∨ ∀ p ∈ List.range (b + 1),
      ¬ ∃ (_ : Fact p.Prime) (ι : GaloisIsCommMonObjOfIsProperOfTheory.AlgebraicNumbers →+* PadicAlgCl p), ‖ι δ‖ = 1 ∧ ∀ z ∈ l, ‖ι (z / u)‖ < 1) := by
  have key {p} [Fact p.Prime] (ι : GaloisIsCommMonObjOfIsProperOfTheory.AlgebraicNumbers →+* PadicAlgCl p) (u₀ : u ≠ 0) (z) :
      1 ≤ ‖ι (z / u)‖ ↔ ‖ι u‖ ≤ ‖ι z‖ := by
    rw [map_div₀, norm_div, one_le_div (norm_pos_iff.2 ((map_ne_zero ι).2 u₀))]
  obtain rfl | δ₀ := eq_or_ne δ 0
  · exact iff_of_true (fun p _ ι e => by simp at e) (.inl rfl)
  rw [or_iff_right δ₀]
  refine ⟨fun d => ⟨?_, or_iff_not_imp_left.2 fun u₀ p _ ⟨_, ι, e, k⟩ => ?_⟩, fun ⟨⟨z, hz, z₀⟩, d⟩ p _ ι e => ?_⟩
  · obtain ⟨c, hc⟩ := OptionToListOptionSomeIffTheory.existsNilCons_2 [δ, δ⁻¹]
    obtain ⟨p, hp, pr⟩ := Nat.exists_infinite_primes (c + 1)
    have := Fact.mk pr
    have := AlgebraicClosure.isAlgebraic ℚ
    let ι : GaloisIsCommMonObjOfIsProperOfTheory.AlgebraicNumbers →+* PadicAlgCl p := (IsAlgClosed.lift : GaloisIsCommMonObjOfIsProperOfTheory.AlgebraicNumbers →ₐ[ℚ] PadicAlgCl p)
    have h₁ := oneLeNorm_7 ι (hc δ (by simp)) δ₀ hp
    have h₂ := oneLeNorm_7 ι (hc δ⁻¹ (by simp)) (inv_ne_zero δ₀) hp
    rw [map_inv₀, norm_inv, one_le_inv₀ (zero_lt_one.trans_le h₁)] at h₂
    exact (d p ι (h₂.antisymm h₁)).imp fun z k => ⟨k.1, k.2.1⟩
  · obtain ⟨z, hz, -, le⟩ := d p ι e
    exact (k z hz).not_ge ((key ι u₀ z).2 le)
  obtain rfl | u₀ := eq_or_ne u 0
  · exact ⟨z, hz, z₀, by simp⟩
  obtain lt | le := lt_or_ge b p
  · exact ⟨z, hz, z₀, (key ι u₀ z).1 (oneLeNorm_7 ι (h z hz) (div_ne_zero z₀ u₀) lt)⟩
  by_contra! o
  refine d.resolve_left u₀ p (List.mem_range.2 (by omega)) ⟨_, ι, e, fun w hw => ?_⟩
  obtain rfl | w₀ := eq_or_ne w 0
  · simp
  · exact not_le.1 (mt (key ι u₀ w).1 (o w hw w₀).not_ge)

theorem computablePredEqNorm [Primcodable GaloisIsCommMonObjOfIsProperOfTheory.AlgebraicNumbers] [PrimcodableAlgebraicNumbersClass] :
    ComputablePred fun x : ℕ × GaloisIsCommMonObjOfIsProperOfTheory.AlgebraicNumbers × List GaloisIsCommMonObjOfIsProperOfTheory.AlgebraicNumbers =>
      ∃ (_ : Fact x.1.Prime) (ι : GaloisIsCommMonObjOfIsProperOfTheory.AlgebraicNumbers →+* PadicAlgCl x.1), ‖ι x.2.1‖ = 1 ∧ ∀ z ∈ x.2.2, ‖ι z‖ < 1 := by
  obtain ⟨S, s₁, s₂⟩ := AndIffRightOfImpDecideEqTrueEqTheory.algebraicNumbersIff_2
  have r : Computable fun a : GaloisIsCommMonObjOfIsProperOfTheory.AlgebraicNumbers × List GaloisIsCommMonObjOfIsProperOfTheory.AlgebraicNumbers => a.1 :: a.1⁻¹ :: a.2 := by fun_prop
  have D := minpolyGt.comp
    (g := fun y : (GaloisIsCommMonObjOfIsProperOfTheory.AlgebraicNumbers × List GaloisIsCommMonObjOfIsProperOfTheory.AlgebraicNumbers) × ℕ => ((S (y.1.1 :: y.1.1⁻¹ :: y.1.2)).2, 0))
    ((Computable.snd.comp (s₁.comp (r.comp .fst))).pair (.const 0)) (l := fun y => [y.2]) (by fun_prop)
  refine (IdComputablePredTheory.computablePredGtPrime_5 keyPrime matrixIdentityAlgebraicNumbers
    ((D.index (g := fun a => (a, 0)) (by fun_prop)).negDotProduct.depGt ((D.index (g := fun a => (a, 1)) (by fun_prop)).negDotProduct.depGt
      (ComputableEncodeBoundCondition.memRangeRangeLt (n := fun a => a.2.length)
        (D.index (g := fun y : (GaloisIsCommMonObjOfIsProperOfTheory.AlgebraicNumbers × List GaloisIsCommMonObjOfIsProperOfTheory.AlgebraicNumbers) × ℕ => (y.1, y.2 + 2)) (by fun_prop)) (by fun_prop))))
    r).of_eq fun x => exists₂_congr fun _ ι => ?_
  have deg : ∀ z ∈ x.2.1 :: x.2.1⁻¹ :: x.2.2,
      (minpoly ℚ_[x.1] (ι z)).natDegree ≤ (S (x.2.1 :: x.2.1⁻¹ :: x.2.2)).2 :=
    fun z hz => minpolyLeB ι (((s₂ _).2 _).1 ((s₂ _).1 _ hz))
  simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, List.forall_mem_iff_getElem]
  rw [and_iff_right (deg _ (by simp)), and_iff_right (deg _ (by simp)), ← and_assoc]
  refine and_congr ?_ (forall₂_congr fun i hi => ?_)
  · rw [not_lt, not_lt, map_inv₀, norm_inv]
    refine ⟨fun k => le_antisymm ((one_le_inv₀ (zero_lt_one.trans_le k.1)).1 k.2) k.1, fun k => ?_⟩
    simp [k]
  · rw [List.getD_eq_getElem _ _ hi]
    exact and_iff_right (deg _ (by simp))

theorem computablePredGt_9 [Primcodable GaloisIsCommMonObjOfIsProperOfTheory.AlgebraicNumbers] [PrimcodableAlgebraicNumbersClass] :
    ComputablePred fun x : GaloisIsCommMonObjOfIsProperOfTheory.AlgebraicNumbers × GaloisIsCommMonObjOfIsProperOfTheory.AlgebraicNumbers × List GaloisIsCommMonObjOfIsProperOfTheory.AlgebraicNumbers => PrimeAlgebraicNumbersCondition_3 x.1 x.2.1 {z | z ∈ x.2.2} := by
  obtain ⟨S, s₁, s₂⟩ := AndIffRightOfImpDecideEqTrueEqTheory.algebraicNumbersIff_2
  have r : Computable fun x : GaloisIsCommMonObjOfIsProperOfTheory.AlgebraicNumbers × GaloisIsCommMonObjOfIsProperOfTheory.AlgebraicNumbers × List GaloisIsCommMonObjOfIsProperOfTheory.AlgebraicNumbers => x.2.2.map (· / x.2.1) := by fun_prop
  refine ComputablePred.of_eq ?_ fun x => (rangeIff_27 (b := (S (x.2.2.map (· / x.2.1))).2) fun z hz =>
    ((s₂ _).2 _).1 ((s₂ _).1 _ (List.mem_map_of_mem hz))).symm
  refine computablePredGt_5 (computablePredIdentity .fst (.const 0)) (computablePredGt_2 (computablePredGt_4 (computablePredIdentity .snd (.const 0)).not (by fun_prop))
    (computablePredGt_5 (computablePredIdentity (by fun_prop) (.const 0))
      (computablePredGt_3 (ComputablePred.not ?_) (computableGtRange (add (Computable.snd.comp (s₁.comp r)) (.const 1))))))
  exact (computablePredGt computablePredEqNorm
    (Computable.snd.pair ((Computable.fst.comp .fst).pair (r.comp .fst)))).of_eq fun x => by
      simp only [List.forall_mem_map]

end ExplicitAbelianVarieties

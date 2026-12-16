import P.EffectiveAbelianVarieties.ThetaCharacteristics.FoundationsLemmas
import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsPrimitiveRootCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.FinFunctionFinEquivPiFinset
import P.EffectiveAbelianVarieties.ThetaCharacteristics.Submodule
import P.EffectiveAbelianVarieties.ThetaCharacteristics.PadicAlgClCondition2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.ExistsPrime
import P.EffectiveAbelianVarieties.ThetaCharacteristics.XMemRange
import P.EffectiveAbelianVarieties.ThetaCharacteristics.SurjectiveIffValuation2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.RingAut
import P.EffectiveAbelianVarieties.ThetaCharacteristics.InlIdentity
import P.EffectiveAbelianVarieties.ThetaCharacteristics.AlgebraicNumbersIdentity
import P.EffectiveAbelianVarieties.ThetaCharacteristics.SubringMembership
import P.EffectiveAbelianVarieties.ThetaCharacteristics.ComputableFinFunctionFinEquiv
import P.EffectiveAbelianVarieties.ThetaCharacteristics.OfFnEqRange
import P.EffectiveAbelianVarieties.ThetaCharacteristics.RangeCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.UnpairComputable

set_option linter.unusedSectionVars false
open Module Matrix ThetaCharacteristics.K ChartsAndUniformization AlgebraicNumberSetting ThetaConstants ThetaConstants.K
noncomputable section
namespace subfieldInProof_13

theorem powIff_74 {g r : ℕ} (P : ℕ → Prop) : polynomialInProof_3 (fun b => P (ixImpl g r b)) ↔
    ∀ a < r ^ g * r ^ g, ∃ b < r ^ g * r ^ g, RangeCondition_17 g r a b ∧ P b := by
  refine ⟨fun h a u => ?_, fun h a => ?_⟩
  · obtain ⟨b, v, w⟩ := h ((ixImpl g r).symm ⟨a, u⟩)
    exact ⟨_, (ixImpl g r b).2, (subIffRangeCondition ⟨a, u⟩ _).1 (by rwa [Equiv.symm_apply_apply]), w⟩
  · obtain ⟨b, u, v, w⟩ := h _ (ixImpl g r a).2
    refine ⟨(ixImpl g r).symm ⟨b, u⟩, ?_, by simpa using w⟩
    have := (subIffRangeCondition (ixImpl g r a) ⟨b, u⟩).2 v
    rwa [Equiv.symm_apply_apply] at this

theorem encodableIff {Ω : Type} [Field Ω] (e : AlgebraicNumbers →+* Ω)
    {A : (AlgebraicNumbers × ℕ × ℕ) × ℕ × ℕ → List (List (List ℕ × AlgebraicNumbers))} (ζ : AlgebraicNumbers) (g r D N : ℕ)
    (hA : ∀ (l : ℕ) (x : List ℕ → Ω),
      (∀ w ∈ A ((ζ, g, r), l, N), (w.map fun t => x t.1 * e t.2).sum = 0) ↔
        ∀ M : Fin g → Fin g → ℤ, (∑ i, M i i).toNat ≤ N →
          ∑ m : Fin l → toLexInProof (Fin g) r, x (List.ofFn fun j => ixImpl g r (m j)) * row m (e ζ) M = 0)
    (Y : ℕ → Ω) (n : ℕ) (hn : n = r ^ g * r ^ g) :
    (∀ l < D + 1, ∀ x : ℕ → Ω,
      (∀ w ∈ A ((ζ, g, r), l, N), (w.map fun t => x (Encodable.encode t.1) * e t.2).sum = 0) →
      ((List.range (n ^ l)).map fun j =>
        x (Encodable.encode ((List.range l).map fun i => j / n ^ i % n)) *
        (((List.range l).map fun i => j / n ^ i % n).map Y).prod).sum = 0) ↔
      MvPolynomialTotalDegreeCondition_2 (e ζ) D N fun b => Y (ixImpl g r b) := by
  subst hn
  refine forall_congr' fun l => imp_congr Nat.lt_succ_iff ?_
  have j : Function.Injective fun m : Fin l → toLexInProof (Fin g) r =>
      Encodable.encode (List.ofFn fun j => (ixImpl g r (m j) : ℕ)) := fun m m' h =>
    _root_.funext fun j => (ixImpl g r).injective
      (Fin.ext (congrFun (List.ofFn_injective (Encodable.encode_injective h)) j))
  rw [j.surjective_comp_right.forall]
  refine forall_congr' fun x => imp_congr ?_ ?_
  · simpa only [Nat.cast_le, Function.comp_apply] using hA l fun s => x (Encodable.encode s)
  · rw [← ofFnEqRange g r l fun s => x (Encodable.encode s) * (s.map Y).prod]
    simp only [List.map_ofFn, List.prod_ofFn, Function.comp_apply]

attribute [local irreducible] Computable

open rangeFilter.U in
theorem algebraicNumbersGt_2 [Primcodable AlgebraicNumbers] {e : primeAlgebraicNumbers} (he : ComputableAlgebraicNumbersSatData e) :
    rangeFilter.U.logDet e fun (a : (AlgebraicNumbers × ℕ × ℕ) × ℕ × ℕ) l _ V =>
      polynomialInProof_3 (fun b => V 0 (ixImpl a.1.2.1 a.1.2.2 b) ≠ 0) ∧
        MvPolynomialTotalDegreeCondition_2 (e l a.1.1) a.2.1 a.2.2 fun b => V 0 (ixImpl a.1.2.1 a.1.2.2 b) := by
  have := he.rootSubalgebraMatrix
  obtain ⟨A, hA, h⟩ := ofFnEqZero
  obtain ⟨n, en⟩ : ∃ n : (AlgebraicNumbers × ℕ × ℕ) × ℕ × ℕ → ℕ,
    n = fun a => a.1.2.2 ^ a.1.2.1 * a.1.2.2 ^ a.1.2.1 := ⟨_, rfl⟩
  have hn : Computable n := by rw [en]; fun_prop
  have r : ComputablePred fun z : (((AlgebraicNumbers × ℕ × ℕ) × ℕ × ℕ) × ℕ) × ℕ =>
      RangeCondition_17 z.1.1.1.2.1 z.1.1.1.2.2 z.1.2 z.2 :=
    affineHeightIdeal.computablePredGt computablePredGtRangeCondition (g := fun z : (((AlgebraicNumbers × ℕ × ℕ) × ℕ × ℕ) × ℕ) × ℕ => (z.1.1.1.2, z.1.2, z.2))
      (by fun_prop)
  have a₁ : logDet e fun (a : (AlgebraicNumbers × ℕ × ℕ) × ℕ × ℕ) l _ V => ∀ i < n a, ∃ j < n a,
      RangeCondition_17 a.1.2.1 a.1.2.2 i j ∧ ¬ V 0 j = 0 :=
    .memRangeRangeLt hn (.computableLt (hn.comp .fst) (.depGt (.const r) ((matrixInProof_24.existsArithmeticAbelianHeights 0 Computable.snd).eq .aevalIff).negDotProduct))
  have h₁ : Computable fun x : ((AlgebraicNumbers × ℕ × ℕ) × ℕ × ℕ) × ℕ => A (x.1.1, x.2, x.1.2.2) :=
    hA.comp (by fun_prop)
  have a₃ : logDet e fun (x : ((AlgebraicNumbers × ℕ × ℕ) × ℕ × ℕ) × ℕ) l _ V => ∀ w ∈ A (x.1.1, x.2, x.1.2.2),
      (w.map fun t => V 0 (Encodable.encode t.1) * e l t.2).sum = 0 :=
    .foldrAndMem h₁ ((matrixInProof_24.instRangeSum ((matrixInProof_24.existsArithmeticAbelianHeights 0 (affineHeightIdeal.computableGtEncodable (Computable.fst.comp .snd))).mul
      (.const (Computable.snd.comp .snd))) .snd).eq .aevalIff)
  have h₂ : Computable fun z : (((AlgebraicNumbers × ℕ × ℕ) × ℕ × ℕ) × ℕ) × ℕ =>
      (List.range z.1.2).map fun i => z.2 / n z.1.1 ^ i % n z.1.1 := by fun_prop
  have h₃ : Computable fun x : ((AlgebraicNumbers × ℕ × ℕ) × ℕ × ℕ) × ℕ => List.range (n x.1 ^ x.2) := by
    fun_prop
  have a₄ : logDet e fun (x : ((AlgebraicNumbers × ℕ × ℕ) × ℕ × ℕ) × ℕ) l _ V =>
      ((List.range (n x.1 ^ x.2)).map fun j =>
        V 0 (Encodable.encode ((List.range x.2).map fun i => j / n x.1 ^ i % n x.1)) *
        (((List.range x.2).map fun i => j / n x.1 ^ i % n x.1).map (V 1)).prod).sum = 0 :=
    (matrixInProof_24.instRangeSum ((matrixInProof_24.existsArithmeticAbelianHeights 0 (affineHeightIdeal.computableGtEncodable h₂)).mul (matrixInProof_24.prodGt_6 (matrixInProof_24.existsArithmeticAbelianHeights 1 Computable.snd) h₂)) h₃).eq
      .aevalIff
  have a₅ : logDet e fun (a : (AlgebraicNumbers × ℕ × ℕ) × ℕ × ℕ) l _ V => ∀ k < a.2.1 + 1, ∀ x : ℕ → PadicAlgCl l,
      (∀ w ∈ A (a.1, k, a.2.2), (w.map fun t => x (Encodable.encode t.1) * e l t.2).sum = 0) →
      ((List.range (n a ^ k)).map fun j =>
        x (Encodable.encode ((List.range k).map fun i => j / n a ^ i % n a)) *
        (((List.range k).map fun i => j / n a ^ i % n a).map (V 0)).prod).sum = 0 :=
    .memRangeRangeLt (by fun_prop) (.all (a₃.instMaxInProof a₄))
  refine (a₁.depGt a₅).computableInProof_5 ?_
  rintro ⟨⟨ζ, g, r⟩, D, N⟩ l _ V
  subst en
  exact and_congr (powIff_74 fun j => V 0 j ≠ 0).symm
    (encodableIff _ ζ g r D N (fun k x => h ζ g r k N _ _ x) (V 0) _ rfl)

open rangeFilter.U in
theorem computablePredGtGetD [Primcodable AlgebraicNumbers] {e : primeAlgebraicNumbers} (he : ComputableAlgebraicNumbersSatData e) :
    ComputablePred fun a : ((AlgebraicNumbers × ℕ × ℕ) × ℕ × ℕ) × List AlgebraicNumbers =>
      polynomialInProof_3 (fun b => a.2.getD (ixImpl a.1.1.2.1 a.1.1.2.2 b) 0 ≠ 0) ∧
        MvPolynomialTotalDegreeCondition_2 a.1.1.1 a.1.2.1 a.1.2.2 fun b => a.2.getD (ixImpl a.1.1.2.1 a.1.1.2.2 b) 0 := by
  have := he.rootSubalgebraMatrix
  have hn : Computable fun a : ((AlgebraicNumbers × ℕ × ℕ) × ℕ × ℕ) × List AlgebraicNumbers =>
      a.1.1.2.2 ^ a.1.1.2.1 * a.1.1.2.2 ^ a.1.1.2.1 := by fun_prop
  have hc : Computable fun x : (((AlgebraicNumbers × ℕ × ℕ) × ℕ × ℕ) × List AlgebraicNumbers) × ℕ => x.1.2.getD x.2 0 := by
    fun_prop
  have d : logDet e fun (a : ((AlgebraicNumbers × ℕ × ℕ) × ℕ × ℕ) × List AlgebraicNumbers) l _ _ => ∀ w : ℕ → PadicAlgCl l,
      (∀ i < a.1.1.2.2 ^ a.1.1.2.1 * a.1.1.2.2 ^ a.1.1.2.1, w i = e l (a.2.getD i 0)) →
      polynomialInProof_3 (fun b => w (ixImpl a.1.1.2.1 a.1.1.2.2 b) ≠ 0) ∧
        MvPolynomialTotalDegreeCondition_2 (e l a.1.1.1) a.1.2.1 a.1.2.2 fun b => w (ixImpl a.1.1.2.1 a.1.1.2.2 b) :=
    .all ((logDet.memRangeRangeLt hn ((matrixInProof_24.existsArithmeticAbelianHeights 0 Computable.snd).eq (.const hc))).instMaxInProof ((algebraicNumbersGt_2 he).comp .fst))
  refine (affineHeightIdeal.computablePredGt (d.computablePredGtPrime he) (g := fun a => (a, 2)) (by fun_prop)).of_eq ?_
  rintro ⟨⟨⟨ζ, g, r⟩, D, N⟩, L⟩
  have k : (polynomialInProof_3 (fun b => e 2 (L.getD (ixImpl g r b) 0) ≠ 0) ∧
      MvPolynomialTotalDegreeCondition_2 (e 2 ζ) D N fun b => e 2 (L.getD (ixImpl g r b) 0)) ↔
      polynomialInProof_3 (fun b => L.getD (ixImpl g r b) 0 ≠ 0) ∧ MvPolynomialTotalDegreeCondition_2 ζ D N fun b => L.getD (ixImpl g r b) 0 := by
    rw [rowEqSum]
    simp only [_root_.map_ne_zero, ← map_prod, ← map_mul, ← map_sum, _root_.map_eq_zero, K.MvPolynomialTotalDegreeCondition_2]
  refine ⟨fun ⟨_, h⟩ => k.1 (h _ fun _ _ => rfl), fun h => ⟨inferInstance, fun w hw => ?_⟩⟩
  simp only [fun b : toLexInProof (Fin g) r => hw _ (ixImpl g r b).2]
  exact k.2 h

end subfieldInProof_13

end

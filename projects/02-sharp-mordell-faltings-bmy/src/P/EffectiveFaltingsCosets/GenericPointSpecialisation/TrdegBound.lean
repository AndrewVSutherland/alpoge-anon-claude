module
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.ExistsEtaleChart

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace CharZeroMvPolynomialCondition_12
open MvPolynomial LogForms
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ}

theorem trdegLeCardinal (E : Type) {L : Type} [Field E] [Field L] [Algebra E L] (y : Fin (r + 1) → L) :
    Algebra.trdeg E (IntermediateField.adjoin E (Set.range y)) ≤ ((r + 1 : ℕ) : Cardinal) := by
  let F := IntermediateField.adjoin E (Set.range y)
  let y' : Fin (r + 1) → F := fun l => ⟨y l, IntermediateField.subset_adjoin E _ ⟨l, rfl⟩⟩
  have htop : IntermediateField.adjoin E (Set.range y') = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  haveI : Algebra.IsAlgebraic (Algebra.adjoin E (Set.range y')) F := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    refine ⟨fun a => ?_⟩
    exact isAlgebraic_algebraMap (⟨a, htop ▸ IntermediateField.mem_top⟩ : IntermediateField.adjoin E (Set.range y'))
  calc Algebra.trdeg E F ≤ Cardinal.mk (Set.range y') := Algebra.IsAlgebraic.trdeg_le_cardinalMk E (Set.range y')
    _ ≤ Cardinal.mk (Fin (r + 1)) := Cardinal.mk_range_le
    _ = ((r + 1 : ℕ) : Cardinal) := Cardinal.mk_fin _

theorem ncardEqAlgebraMap (G : ω.GroupLaw) (hρ : Homogeneous ρ) (E : Type) [Field E] [Algebra k E] :
    ∃ (d : ℕ) (L : Type) (_ : Field L) (_ : Algebra k L) (_ : Algebra E L) (_ : IsScalarTower k E L)
      (W : G.Point L) (b : Fin (r + 1)) (y : Fin (r + 1) → L), ω.AevalCondition b y ∧ W.SrcCompatAevalIffTgtData y ∧
      (d : Cardinal) ≤ Algebra.trdeg E (IntermediateField.adjoin E (Set.range y)) ∧
      ∀ (L' : Type) [Field L'] [Algebra k L'] [Algebra E L'] [IsScalarTower k E L'] (W' : G.Point L')
        (b' : Fin (r + 1)) (y' : Fin (r + 1) → L'), W'.SrcCompatAevalIffTgtData y' → ω.AevalCondition b' y' →
        Algebra.trdeg E (IntermediateField.adjoin E (Set.range y')) ≤ d := by
  classical
  let S : ℕ → Prop := fun n => ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : Algebra E L)
    (_ : IsScalarTower k E L) (W : G.Point L) (b : Fin (r + 1)) (y : Fin (r + 1) → L), ω.AevalCondition b y ∧ W.SrcCompatAevalIffTgtData y ∧
      (n : Cardinal) ≤ Algebra.trdeg E (IntermediateField.adjoin E (Set.range y))
  have hS0 : S 0 := by
    obtain ⟨b, y, hy, hW⟩ := Point.existsPointSmul hρ (0 : G.Point E)
    exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, 0, b, y, hy, hW, by simp⟩
  have hSLeMul : ∀ n, S n → n ≤ r + 1 := by
    rintro n ⟨L, _, _, _, _, W, b, y, -, -, hn⟩
    exact_mod_cast hn.trans (trdegLeCardinal E y)
  have hSd : S (Nat.findGreatest S (r + 1)) := Nat.findGreatest_spec (P := S) (Nat.zero_le _) hS0
  obtain ⟨L, _, _, _, _, W, b, y, hy, hW, hd⟩ := hSd
  refine ⟨Nat.findGreatest S (r + 1), L, inferInstance, inferInstance, inferInstance, inferInstance, W, b, y, hy, hW,
    hd, ?_⟩
  intro L' _ _ _ _ W' b' y' hW' hc'
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 ((trdegLeCardinal E y').trans_lt Cardinal.natCast_lt_aleph0)
  rw [hm] at hlt
  have hdm : Nat.findGreatest S (r + 1) < m := by exact_mod_cast hlt
  have hS1 : S (Nat.findGreatest S (r + 1) + 1) :=
    ⟨L', inferInstance, inferInstance, inferInstance, inferInstance, W', b', y', hc', hW', by
      rw [hm]; exact_mod_cast hdm⟩
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (hSLeMul _ hS1) hS1

theorem intermediateFieldMembership_10 (G : ω.GroupLaw) (hρ : Homogeneous ρ) {E L : Type} [Field E] [Field L] [Algebra k E]
    [Algebra k L] [Algebra E L] [IsScalarTower k E L] {W : G.Point L} {x : Fin (r + 1) → L} (hW : W.SrcCompatAevalIffTgtData x)
    (c : G.Point E) {y : Fin (r + 1) → L} {b : Fin (r + 1)}
    (hy : (G.map hρ (IsScalarTower.toAlgHom k E L) c - W).SrcCompatAevalIffTgtData y) (hb : y b = 1) (l : Fin (r + 1)) :
    y l ∈ IntermediateField.adjoin E (Set.range x) := by
  let F := IntermediateField.adjoin E (Set.range x)
  let algebraMapIdentity_13 : Fin (r + 1) → F := fun l => ⟨x l, IntermediateField.subset_adjoin E _ ⟨l, rfl⟩⟩
  let cF : Fin (r + 1) → F := fun l => algebraMap E F (c.1.rep l)
  have hAlgebraMapLeT : (G.map hρ (IsScalarTower.toAlgHom k E L) c).SrcCompatAevalIffTgtData fun l => (F.val.restrictScalars k) (cF l) :=
    G.pointGtHIdentityGt hρ (IsScalarTower.toAlgHom k E L) (Point.repInProof c)
  have hWx : W.SrcCompatAevalIffTgtData fun l => (F.val.restrictScalars k) (algebraMapIdentity_13 l) := hW
  obtain ⟨z, hz, -⟩ := G.subGt_3 (F.val.restrictScalars k) Subtype.val_injective
    (F.val.restrictScalars k) cF algebraMapIdentity_13 hAlgebraMapLeT hWx hAlgebraMapLeT hWx
  obtain ⟨u, -, hyz⟩ := hz.existsAlgebraMapRange hy
  have hb' : u * ((z b : F) : L) = 1 := by
    have := congrFun hyz b
    rw [hb] at this
    simpa using this.symm
  have huF : u ∈ F := by
    rw [eq_inv_of_mul_eq_one_left hb']
    exact inv_mem (z b).2
  rw [congrFun hyz l]
  exact mul_mem huF (z l).2

theorem trdegBound_5 (G : ω.GroupLaw) (hρ : Homogeneous ρ) {E L : Type} [Field E] [Field L] [Algebra k E]
    [Algebra k L] [Algebra E L] [IsScalarTower k E L] {W : G.Point L} {x : Fin (r + 1) → L} (hW : W.SrcCompatAevalIffTgtData x)
    (c : G.Point E) {y : Fin (r + 1) → L} {b : Fin (r + 1)}
    (hy : (G.map hρ (IsScalarTower.toAlgHom k E L) c - W).SrcCompatAevalIffTgtData y) (hb : y b = 1) :
    Algebra.trdeg E (IntermediateField.adjoin E (Set.range y)) ≤
      Algebra.trdeg E (IntermediateField.adjoin E (Set.range x)) :=
  trdeg_le_of_injective (IntermediateField.inclusion (IntermediateField.adjoin_le_iff.2
    (Set.range_subset_iff.2 fun l => intermediateFieldMembership_10 G hρ hW c hy hb l)))
    (IntermediateField.inclusion_injective _)

end CharZeroMvPolynomialCondition_12
end Corollaries.LogCotangent

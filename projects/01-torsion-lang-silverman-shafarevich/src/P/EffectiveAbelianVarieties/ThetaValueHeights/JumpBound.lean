import P.EffectiveAbelianVarieties.ThetaValueHeights.InstGenElimConditionFactorialInProof35HAddNatMaxOfNat

namespace ExplicitAbelianVarieties.ThetaHeights.PairFilterLogUpdateCommData

open ExplicitAbelianVarieties.ClosedImpl

variable {H : ℕ → ℕ} {E C : ℕ → ℕ → ℕ} {s x y z u v i j k l m : ℕ} [GenElimCondition H s x i] [GenElimCondition H s y j]
  [GenElimCondition H s z k] [GenElimCondition H s u l] [GenElimCondition H s v m] [BoundCondition H E] [IterateClass H C]

theorem maxInProof_77 : GenElimCondition H s (hcoeffHnorm_2 E C x y (z, u, v)).1 (max i (max j (max k (max l m))) + 1000) ∧
    GenElimCondition H s (hcoeffHnorm_2 E C x y (z, u, v)).2.1 (max i (max j (max k (max l m))) + 1000) ∧
    GenElimCondition H s (hcoeffHnorm_2 E C x y (z, u, v)).2.2 (max i (max j (max k (max l m))) + 1000) := by
  unfold hcoeffHnorm_2
  exact ⟨.maxInProof_43 x y z u v fun _ => .lamInProof_2 inferInstance (by decide),
    .maxInProof_43 x y z u v fun _ => .lamInProof_2 inferInstance (by decide),
    .maxInProof_43 x y z u v fun _ => .lamInProof_2 inferInstance (by decide)⟩

omit [GenElimCondition H s x i] [GenElimCondition H s y j] [GenElimCondition H s z k] [GenElimCondition H s u l] [GenElimCondition H s v m] in
theorem jumpBound (hH : ValuationCondition H) (a d : ℕ) : hcoeffHnorm_3 E C a d ≤ jump H (a + d) := by
  have ⟨_, _⟩ : GenElimCondition H (a + d) a 0 ∧ GenElimCondition H (a + d) d 0 := ⟨.algebraMapIdentity le_self_add, .algebraMapIdentity le_add_self⟩
  unfold hcoeffHnorm_3 hcoeffHnorm
  have o : GenElimCondition H (a + d) (8 * a) 10 := .lamInProof_2 inferInstance (by decide)
  have one : GenElimCondition H (a + d) 1 10 := .lamInProof_2 inferInstance (by decide)
  have it := (GenElimCondition.iterate (F := hcoeffHnorm_2 E C d (8 * a)) (a := (1, 1, 1)) (i := 10)
    (P := fun j (p : ℕ × ℕ × ℕ) => GenElimCondition H (a + d) p.1 j ∧ GenElimCondition H (a + d) p.2.1 j ∧ GenElimCondition H (a + d) p.2.2 j)
    1000 ⟨one, one, one⟩ (fun j p l ⟨_, _, _⟩ => ?_) (8 * a + 1)).2.2
  · have : GenElimCondition H (a + d) (128 * (d + 1) * ((hcoeffHnorm_2 E C d (8 * a))^[8 * a + 1] (1, 1, 1)).2.2)
        (10 + (8 * a + 1) * 1000 + 10) := .lamInProof_2 inferInstance (by omega)
    exact this.xLeJump hH inferInstance (by decide)
  · have := o.lamInProof_2 l
    obtain ⟨p₁, p₂, p₃⟩ := maxInProof_77 (H := H) (E := E) (C := C) (s := a + d) (x := d) (y := 8 * a)
      (z := p.1) (u := p.2.1) (v := p.2.2)
    exact ⟨p₁.lamInProof_2 (by omega), p₂.lamInProof_2 (by omega), p₃.lamInProof_2 (by omega)⟩

end ExplicitAbelianVarieties.ThetaHeights.PairFilterLogUpdateCommData

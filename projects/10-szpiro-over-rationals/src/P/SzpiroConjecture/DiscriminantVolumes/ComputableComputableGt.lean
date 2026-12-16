module
public import P.SzpiroConjecture.DiscriminantVolumes.ComputableMaxCondition

@[expose] public section

namespace Corollaries.ConductorCountBounds

private theorem primrecInProof : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  (Primrec.nat_iterate Primrec.snd (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).of_eq fun p => by
    simp [mul_left_iterate]

private theorem computableGt_6 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n + g n :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computableGt_5 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n * g n :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computableGtMax {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => max (f n) (g n) :=
  Primrec.nat_max.to_comp.comp hf hg

private theorem computableGt_7 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n ^ g n :=
  primrecInProof.to_comp.comp hf hg

private theorem computableInProof_113 : Computable arithmeticExplicitInequalities_3 :=
  computableGt_7 (Computable.const 2)
    (computableGt_7 (Computable.const 2) (computableGt_6 Computable.id (Computable.const 1)))

private theorem computableInProof_82 {K C : ℕ → ℕ} (hK : Computable K)
    (hC : Computable C) : Computable (maxInProof_39 K C) := by
  have hs : Computable fun n : ℕ => 80 * n + 79 :=
    computableGt_6 (computableGt_5 (Computable.const 80) Computable.id) (Computable.const 79)
  exact computableGt_5 (computableGt_5 (computableGt_5 (computableGt_5
    (Computable.const (36 * corollariesInProof_10)) (computableInProof_113.comp hs)) (hC.comp hs))
    (computableGtMax (Computable.const 1) (hK.comp hs))) (Computable.const (maxInProof_48 K))

private theorem computableInProof_61 {K C : ℕ → ℕ} (hK : Computable K) (hC : Computable C) :
    Computable (maxInProof_21 K C) :=
  computableGt_5 (computableInProof_82 hK hC)
    (computableGt_6 (Computable.const (1 + corollariesInProof_10 * maxInProof_48 K))
      (computableGt_5 (Computable.const 36) (computableGt_6 Computable.id (Computable.const 1))))

private theorem computableGt_39 {C : ℕ → ℕ} (hC : Computable C) :
    Computable (allDegreesFormRange C) :=
  computableGt_6 (computableGt_6 (computableGt_5 (Computable.const 104)
    (computableGt_7 (computableInProof_113.comp (computableGt_6
      (computableGt_5 (Computable.const 3) Computable.id) (Computable.const 2)))
      (Computable.const 3))) (Computable.const 9)) hC

theorem computableComputableGt_3 : ComputableMaxCondition := by
  intro K C hK hC
  have hS := computableInProof_61 hK hC
  have hN := computableGt_39 hS
  exact ⟨hS, hN, computableGt_5 (Computable.const 5) (computableGt_6 hS hN),
    computableGt_6 (Computable.const 1044) hS⟩

end Corollaries.ConductorCountBounds

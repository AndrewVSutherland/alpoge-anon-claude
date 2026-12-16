module
public import P.SzpiroConjecture.ConductorCounting.CorollariesConductorCountCondition2

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConductorCountBounds

private theorem primrecInProof : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  (Primrec.nat_iterate Primrec.snd (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).of_eq fun p => by
    simp [mul_left_iterate]

private theorem primrecGtAdd_3 : Primrec fun n : ℕ => 3 * n + 2 :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id) (Primrec.const 2)

private theorem primrecGt_9 : Primrec arithmeticExplicitInequalities_3 :=
  primrecInProof.comp (Primrec.const 2) (primrecInProof.comp (Primrec.const 2) Primrec.succ)

private theorem primrecInProof_32 : Primrec corollariesInProof_21 :=
  Primrec.nat_mul.comp (Primrec.const 104)
    (primrecInProof.comp (primrecGt_9.comp primrecGtAdd_3) (Primrec.const 3))

private theorem computableInProof_77 {C₁ C₂ : ℕ → ℕ} (h₁ : Computable C₁)
    (h₂ : Computable C₂) : Computable (corollariesInProof_52 C₁ C₂) := by
  have hs := primrecGtAdd_3.to_comp
  have hω : Computable fun n => arithmeticExplicitInequalities_3 (3 * n + 2) ^ 2 :=
    (primrecInProof.comp (primrecGt_9.comp primrecGtAdd_3)
      (Primrec.const 2)).to_comp
  have ht : Computable fun n => corollariesInProof_73 C₁ C₂ (3 * n + 2) :=
    Primrec.nat_add.to_comp.comp
      ((Primrec.nat_mul.comp (Primrec.const 2)
        (primrecInProof_32.comp primrecGtAdd_3)).to_comp)
      (Primrec.nat_mul.to_comp.comp (Computable.const 8)
        (Primrec.nat_add.to_comp.comp (h₁.comp hs) (h₂.comp hs)))
  exact Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp (Computable.const (48 + 2 * corollariesConductorCount_5))
      (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 9) hω) ht))
    primrecInProof_32.to_comp) h₁

theorem computableInProof_54 : CorollariesConductorCountCondition_12 := by
  intro hc K C hK hC
  obtain ⟨hS, hN, -⟩ := hc K C hK hC
  exact computableInProof_77 hS hN

end Corollaries.ConductorCount

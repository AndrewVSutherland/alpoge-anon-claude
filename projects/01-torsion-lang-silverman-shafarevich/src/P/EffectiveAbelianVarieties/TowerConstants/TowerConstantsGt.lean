import P.EffectiveAbelianVarieties.TowerConstants.Factorial
import P.EffectiveAbelianVarieties.TowerConstants.TowerConstants

namespace ExplicitAbelianVarieties

open QExpansionSystems

variable {α : Type} [Primcodable α] {s x y : α → ℕ} {i : ℕ}

private theorem TowerConstantsImpl.sqrtBound (hx : TowerConstantsImpl s i x) : (TowerConstantsImpl s (i + 4) fun a => factorialInProof_46 (x a)) ∧
    (TowerConstantsImpl s (i + 8) fun a => systemInProof (x a)) ∧ TowerConstantsImpl s (i + 14) fun a => systemInProof_3 (x a) := by
  unfold factorialInProof_46 factorialInProof systemInProof_3 systemInProof_5 systemInProof
  refine ⟨?_, ?_, ?_⟩ <;>
  repeat' first
    | exact .const (by decide)
    | exact hx.mono (by omega)
    | with_reducible first | apply TowerConstantsImpl.add | apply TowerConstantsImpl.mul | apply TowerConstantsImpl.pow | apply TowerConstantsImpl.instFactorialMax

private theorem TowerConstantsImpl.towerConstantsGt (hx : TowerConstantsImpl s i x) (hy : TowerConstantsImpl s i y) :
    TowerConstantsImpl s (i + 20) fun a => towerConstantsGt (x a) (y a) := by
  unfold ExplicitAbelianVarieties.towerConstantsGt factorialInProof_24
  repeat' first
    | exact .const (by decide)
    | exact hx.mono (by omega)
    | exact hy.mono (by omega)
    | with_reducible first | apply TowerConstantsImpl.add | apply TowerConstantsImpl.mul | apply TowerConstantsImpl.pow | apply TowerConstantsImpl.instFactorialMax

private theorem TowerConstantsImpl.towerConstantsGt_2 (hx : TowerConstantsImpl s i x) (hy : TowerConstantsImpl s i y) :
    TowerConstantsImpl s (i + 25) fun a => towerConstantsGt_2 (x a) (y a) := by
  unfold ExplicitAbelianVarieties.towerConstantsGt_2 domainInProof
  repeat' first
    | exact .const (by decide)
    | exact hx.mono (by omega)
    | exact (hx.towerConstantsGt hy).mono (by omega)
    | with_reducible first | apply TowerConstantsImpl.add | apply TowerConstantsImpl.mul | apply TowerConstantsImpl.pow

theorem towerConstants_7 : TowerConstantsImpl id 4 factorialInProof_46 := (TowerConstantsImpl.algebraMapIdentity .id fun _ => le_rfl).sqrtBound.1

theorem towerConstantsGt_3 : TowerConstantsImpl (fun p : ℕ × ℕ => p.1 + p.2) 42 fun p => factorialInProof_61 p.1 p.2 := by
  have hx : TowerConstantsImpl (fun p : ℕ × ℕ => p.1 + p.2) 0 fun p => p.1 := .algebraMapIdentity .fst fun _ => le_self_add
  have hy : TowerConstantsImpl (fun p : ℕ × ℕ => p.1 + p.2) 0 fun p => p.2 := .algebraMapIdentity .snd fun _ => le_add_self
  obtain ⟨-, degree, size⟩ := (hx.towerConstantsGt_2 hy).sqrtBound
  unfold factorialInProof_61 systemInProof_6
  generalize towerConstantsGt_2 = B, systemInProof = u, systemInProof_3 = v at degree size ⊢
  repeat' first
    | exact .const (by decide)
    | exact hx.mono (by omega)
    | exact hy.mono (by omega)
    | exact degree.mono (by omega)
    | exact size.mono (by omega)
    | with_reducible first | apply TowerConstantsImpl.add | apply TowerConstantsImpl.mul | apply TowerConstantsImpl.pow | apply TowerConstantsImpl.instFactorialMax

end ExplicitAbelianVarieties

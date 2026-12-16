module
public import P.ThetaNullHeights.PDerivationLifts.PrimeCharPCondition

@[expose] public section

namespace Arithmetic.AbelianHeights.PDerivationLifts

@[ext]
private structure OfMinimalAxiomsData (p : ℕ) {K : Type} [CommRing K] (ε : K) where
  fst : K
  snd : K

namespace OfMinimalAxiomsData

variable {p : ℕ} {K : Type} [CommRing K] {ε : K}

private instance : Zero (OfMinimalAxiomsData p ε) := ⟨⟨0, 0⟩⟩

private instance : One (OfMinimalAxiomsData p ε) := ⟨⟨1, 0⟩⟩

private instance : Add (OfMinimalAxiomsData p ε) :=
  ⟨fun v w => ⟨v.fst + w.fst, v.snd + w.snd - ε * depInProof_6 p v.fst w.fst⟩⟩

private instance : Neg (OfMinimalAxiomsData p ε) :=
  ⟨fun v => ⟨-v.fst, -v.snd + ε * depInProof_6 p v.fst (-v.fst)⟩⟩

private instance : Mul (OfMinimalAxiomsData p ε) :=
  ⟨fun v w => ⟨v.fst * w.fst, v.fst ^ p * w.snd + w.fst ^ p * v.snd⟩⟩

private theorem constIdentity_2 : (0 : OfMinimalAxiomsData p ε) = ⟨0, 0⟩ := rfl

private theorem ofMinimalAxiomsEq : (1 : OfMinimalAxiomsData p ε) = ⟨1, 0⟩ := rfl

private theorem addEqDep_2 (v w : OfMinimalAxiomsData p ε) :
    v + w = ⟨v.fst + w.fst, v.snd + w.snd - ε * depInProof_6 p v.fst w.fst⟩ := rfl

private theorem depIdentity_83 (v : OfMinimalAxiomsData p ε) :
    -v = ⟨-v.fst, -v.snd + ε * depInProof_6 p v.fst (-v.fst)⟩ := rfl

private theorem mulEqPow_42 (v w : OfMinimalAxiomsData p ε) :
    v * w = ⟨v.fst * w.fst, v.fst ^ p * w.snd + w.fst ^ p * v.snd⟩ := rfl

private abbrev instSubmoduleSubfield [hp : Fact p.Prime] [CharP K p] (h : PrimeDepCondition_2) :
    CommRing (OfMinimalAxiomsData p ε) :=
  CommRing.ofMinimalAxioms
    (fun u v w => by
      ext
      · simp only [addEqDep_2]; ring
      · simp only [addEqDep_2]
        linear_combination (-ε) * (h p hp.out K u.fst v.fst w.fst).2.1)
    (fun v => by ext <;> simp [constIdentity_2, addEqDep_2, depEqZero_9])
    (fun v => by
      ext
      · simp [depIdentity_83, addEqDep_2, constIdentity_2]
      · simp only [depIdentity_83, addEqDep_2, constIdentity_2]
        rw [(h p hp.out K (-v.fst) v.fst 0).1]; ring)
    (fun u v w => by ext <;> simp only [mulEqPow_42] <;> ring)
    (fun v w => by ext <;> simp only [mulEqPow_42] <;> ring)
    (fun v => by ext <;> simp [ofMinimalAxiomsEq, mulEqPow_42])
    (fun u v w => by
      ext
      · simp only [addEqDep_2, mulEqPow_42]; ring
      · simp only [addEqDep_2, mulEqPow_42]
        rw [add_pow_char, (h p hp.out K v.fst w.fst u.fst).2.2]; ring)

end OfMinimalAxiomsData

theorem toFunMapOne_2 : ArithmeticAbelianHeightsCondition_227 := by
  intro h p _ K _ _ ε
  let := OfMinimalAxiomsData.instSubmoduleSubfield (ε := ε) h
  refine ⟨OfMinimalAxiomsData p ε, inferInstance,
    { toFun := OfMinimalAxiomsData.fst, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }, OfMinimalAxiomsData.snd, ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
    fun v w hvw => OfMinimalAxiomsData.ext (congrArg Prod.fst hvw) (congrArg Prod.snd hvw),
    fun x => ⟨⟨x.1, x.2⟩, rfl⟩⟩

end Arithmetic.AbelianHeights.PDerivationLifts

module

public import P.WittLinearExtension.ModuleRealization.ArithmeticAllDegreesFormCondition
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm

@[expose] public section

noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules ArtinLSeries.WittLinearExtension ArtinLSeries.WittLinearExtension.ModuleRealization
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow basisVec)

namespace ArithmeticAllDegreesFormCondition_16

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem addIdentity_118 (u v : List (VectorModPow p m × PrimeFieldClosure p)) : wittVectorTeichmuller (u ++ v) = wittVectorTeichmuller u + wittVectorTeichmuller v := by
  simp [wittVectorTeichmuller, List.map_append, List.sum_append]

theorem flatMapEqSum {ι : Type} (L : List ι) (f : ι → List (VectorModPow p m × PrimeFieldClosure p)) :
    wittVectorTeichmuller (L.flatMap f) = (L.map fun i => wittVectorTeichmuller (f i)).sum := by
  induction L with
  | nil => simp [wittVectorTeichmuller]
  | cons a L ih => simp [List.flatMap_cons, addIdentity_118, ih]

theorem mvPolynomialEqFinsupp (l c : ℕ) (hc : c < m + 1) :
    mvPolynomialInProof_30 (Finsupp.single l ((p : ZMod (p ^ (m + 1))) ^ c) : VectorModPow p m) = Finsupp.single l ((p : WittVectorSubfieldCarrier p) ^ c) := by
  have hlt : p ^ c < p ^ (m + 1) := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hc
  unfold mvPolynomialInProof_30
  rw [Finsupp.mapRange_single, ← Nat.cast_pow, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.cast_pow]

def submoduleSubfieldSubfield_3 (l : ℕ) (t : ℕ → PrimeFieldClosure p) (n : ℕ) : List (VectorModPow p m × PrimeFieldClosure p) :=
  (List.range n).map fun c => (Finsupp.single l ((p : ZMod (p ^ (m + 1))) ^ c), t c)

theorem finsuppSingle_11 (l : ℕ) (t : ℕ → PrimeFieldClosure p) (n : ℕ) (hn : n ≤ m + 1) :
    wittVectorTeichmuller (submoduleSubfieldSubfield_3 (m := m) l t n) =
      Finsupp.single l (∑ c ∈ Finset.range n, (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p (t c)) := by
  induction n with
  | zero => simp [submoduleSubfieldSubfield_3, wittVectorTeichmuller]
  | succ n ih =>
    have hlast := mvPolynomialEqFinsupp (p := p) (m := m) l n (by omega)
    rw [submoduleSubfieldSubfield_3, List.range_succ, List.map_append, addIdentity_118, ← submoduleSubfieldSubfield_3, ih (by omega),
      Finset.sum_range_succ, Finsupp.single_add]
    simp only [wittVectorTeichmuller, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hlast, Finsupp.smul_single, smul_eq_mul, mul_comm]

end ArithmeticAllDegreesFormCondition_16

open ArithmeticAllDegreesFormCondition_16 in
theorem supportToList_2 : ArithmeticAllDegreesFormCondition_16 := by
  intro hD p _ m w hw0
  choose t ht using fun l => hD p (m + 1) (w l)
  refine ⟨w.support.toList.flatMap fun l => submoduleSubfieldSubfield_3 l (t l) (m + 1), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, Finset.mem_toList, Finsupp.mem_support_iff, submoduleSubfieldSubfield_3, List.mem_map,
      List.mem_range] at hx
    obtain ⟨l, hl, c, -, rfl⟩ := hx
    have hAlgebraMapNeZero : l ≠ 0 := fun h => hl (h ▸ hw0)
    simp [hAlgebraMapNeZero]
  · intro l
    rw [flatMapEqSum, Finset.sum_map_toList w.support fun i => wittVectorTeichmuller (submoduleSubfieldSubfield_3 (m := m) i (t i) (m + 1))]
    simp only [finsuppSingle_11 _ _ _ le_rfl, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with h
    · rw [← neg_sub]; exact (dvd_neg).2 (ht l)
    · simp [Finsupp.notMem_support_iff.1 h]

end ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition

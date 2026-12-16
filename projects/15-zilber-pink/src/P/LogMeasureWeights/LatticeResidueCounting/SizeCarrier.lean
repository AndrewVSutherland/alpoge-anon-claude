module
public import P.GaloisPrimeEstimates.DigitExpansions.Submodule
public import P.GaloisPrimeEstimates.DigitExpansions.ValLt

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

abbrev ltOfLtOfEq_3 (H N' : ℕ) : Finset MixedAlphabetIndex := {coordIndex H 0, coordIndex N' 1, coordIndex N' 2}

abbrev SizeCarrier_3 (H N' : ℕ) : Type := (m : ltOfLtOfEq_3 H N') → Fin (CoordinateAlphabet.size (m : MixedAlphabetIndex))

theorem sizeEqQ {q : ℕ} (hq : 2 ≤ q) (l : ℕ) : CoordinateAlphabet.size (coordIndex q l) = q := by
  show (coordIndex q l).1 + 2 = q
  simp only [coordIndex]
  omega

theorem sizePos_2 (m : MixedAlphabetIndex) : 0 < CoordinateAlphabet.size m := by
  show 0 < m.1 + 2
  omega

variable {H N' : ℕ}

theorem memInsertSelfMem : coordIndex H 0 ∈ ltOfLtOfEq_3 H N' := Finset.mem_insert_self _ _

theorem memInsertOfMemMemInsertSelfMem : coordIndex N' 1 ∈ ltOfLtOfEq_3 H N' :=
  Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

theorem memInsertOfMemMemSingletonSelfMem : coordIndex N' 2 ∈ ltOfLtOfEq_3 H N' :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

def ltOfLtOfEq_5 (x : SizeCarrier_3 H N') : ℤ := ((x ⟨coordIndex H 0, memInsertSelfMem⟩ : ℕ) : ℤ)

def ltOfLtOfEq_6 (x : SizeCarrier_3 H N') : ℤ := ((x ⟨coordIndex N' 1, memInsertOfMemMemInsertSelfMem⟩ : ℕ) : ℤ)

def ltOfLtOfEq_7 (x : SizeCarrier_3 H N') : ℤ := ((x ⟨coordIndex N' 2, memInsertOfMemMemSingletonSelfMem⟩ : ℕ) : ℤ)

def ltOfLtOfEq_4 (x : SizeCarrier_3 H N') : ℤ := ltOfLtOfEq_5 x + (H : ℤ) * ltOfLtOfEq_6 x

def ltOfLtOfEq_2 (x : SizeCarrier_3 H N') : ℤ := ltOfLtOfEq_7 x - ltOfLtOfEq_6 x

def ltOfLtOfEq (v : ℤ) (x : SizeCarrier_3 H N') : ℤ := ltOfLtOfEq_4 x + v * ltOfLtOfEq_2 x

theorem valueNonneg_264 (hH : 2 ≤ H) (x : SizeCarrier_3 H N') : 0 ≤ ltOfLtOfEq_5 x ∧ ltOfLtOfEq_5 x < H := by
  have h : ((x ⟨coordIndex H 0, memInsertSelfMem⟩ : ℕ)) < H := lt_of_lt_of_eq (x ⟨coordIndex H 0, memInsertSelfMem⟩).isLt (sizeEqQ hH 0)
  unfold ltOfLtOfEq_5
  omega

theorem valueNonneg_118 (hN : 2 ≤ N') (x : SizeCarrier_3 H N') : 0 ≤ ltOfLtOfEq_6 x ∧ ltOfLtOfEq_6 x < N' := by
  have h : ((x ⟨coordIndex N' 1, memInsertOfMemMemInsertSelfMem⟩ : ℕ)) < N' := lt_of_lt_of_eq (x ⟨coordIndex N' 1, memInsertOfMemMemInsertSelfMem⟩).isLt (sizeEqQ hN 1)
  unfold ltOfLtOfEq_6
  omega

theorem valueNonneg_124 (hN : 2 ≤ N') (x : SizeCarrier_3 H N') : 0 ≤ ltOfLtOfEq_7 x ∧ ltOfLtOfEq_7 x < N' := by
  have h : ((x ⟨coordIndex N' 2, memInsertOfMemMemSingletonSelfMem⟩ : ℕ)) < N' := lt_of_lt_of_eq (x ⟨coordIndex N' 2, memInsertOfMemMemSingletonSelfMem⟩).isLt (sizeEqQ hN 2)
  unfold ltOfLtOfEq_7
  omega

theorem coordIdentity_16 {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (o : MixedSampleSpace) : lieLeNorm (coordVar q l) o = ((o (coordIndex q l) : ℕ) : ℤ) := by
  unfold lieLeNorm coordVar
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_eq (o (coordIndex q l)).isLt (sizeEqQ hq l))]

theorem submoduleSizeIdentity_5 (hH : 2 ≤ H) (hN : 2 ≤ N') (o : MixedSampleSpace) : submoduleInProof_92 H N' o = ltOfLtOfEq_4 (submoduleSize (ltOfLtOfEq_3 H N') o) := by
  unfold submoduleInProof_92 ltOfLtOfEq_4 ltOfLtOfEq_5 ltOfLtOfEq_6
  rw [coordIdentity_16 hH, coordIdentity_16 hN]
  rfl

theorem submoduleSizeIdentity_3 (hN : 2 ≤ N') (o : MixedSampleSpace) : submoduleInProof_95 N' o = ltOfLtOfEq_2 (submoduleSize (ltOfLtOfEq_3 H N') o) := by
  unfold submoduleInProof_95 ltOfLtOfEq_2 ltOfLtOfEq_6 ltOfLtOfEq_7
  rw [coordIdentity_16 hN, coordIdentity_16 hN]
  rfl

def sizeCarrier_2 (H N' : ℕ) (r a a' : ℤ) : SizeCarrier_3 H N' := fun m =>
  ⟨((if (m : MixedAlphabetIndex) = coordIndex H 0 then r else if (m : MixedAlphabetIndex) = coordIndex N' 1 then a else a') %
      (CoordinateAlphabet.size (m : MixedAlphabetIndex) : ℤ)).toNat, by
    have h1 := sizePos_2 (m : MixedAlphabetIndex)
    have h2 := Int.emod_nonneg (if (m : MixedAlphabetIndex) = coordIndex H 0 then r else if (m : MixedAlphabetIndex) = coordIndex N' 1 then a else a')
      (show (CoordinateAlphabet.size (m : MixedAlphabetIndex) : ℤ) ≠ 0 by omega)
    have h3 := Int.emod_lt_of_pos (if (m : MixedAlphabetIndex) = coordIndex H 0 then r else if (m : MixedAlphabetIndex) = coordIndex N' 1 then a else a')
      (show (0 : ℤ) < CoordinateAlphabet.size (m : MixedAlphabetIndex) by omega)
    omega⟩

theorem toNatEqK {k s : ℕ} (h : k < s) : (((k : ℤ) % (s : ℤ)).toNat) = k := by
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  exact Int.toNat_natCast k

theorem sizeCarrierEqX_3 (x : SizeCarrier_3 H N') : sizeCarrier_2 H N' (ltOfLtOfEq_5 x) (ltOfLtOfEq_6 x) (ltOfLtOfEq_7 x) = x := by
  have h10Impl : coordIndex N' 1 ≠ coordIndex H 0 := by
    intro h
    have h' := congrArg (fun n : MixedAlphabetIndex => n.2) h
    simp only [coordIndex] at h'
    omega
  have memComplSingletonIff : coordIndex N' 2 ≠ coordIndex H 0 := by
    intro h
    have h' := congrArg (fun n : MixedAlphabetIndex => n.2) h
    simp only [coordIndex] at h'
    omega
  have h21 : coordIndex N' 2 ≠ coordIndex N' 1 := by
    intro h
    have h' := congrArg (fun n : MixedAlphabetIndex => n.2) h
    simp only [coordIndex] at h'
    omega
  funext m
  obtain ⟨m, hm⟩ := m
  apply Fin.ext
  have hm' := hm
  simp only [ltOfLtOfEq_3, Finset.mem_insert, Finset.mem_singleton] at hm'
  have hlt := (x ⟨m, hm⟩).isLt
  rcases hm' with rfl | rfl | rfl
  · dsimp only [sizeCarrier_2]
    rw [if_pos rfl]
    exact toNatEqK hlt
  · dsimp only [sizeCarrier_2]
    rw [if_neg h10Impl, if_pos rfl]
    exact toNatEqK hlt
  · dsimp only [sizeCarrier_2]
    rw [if_neg memComplSingletonIff, if_neg h21]
    exact toNatEqK hlt

theorem sizeCarrierEqX_2 (hH : 2 ≤ H) (x : SizeCarrier_3 H N') :
    sizeCarrier_2 H N' (ltOfLtOfEq_4 x % H) (ltOfLtOfEq_4 x / H) (ltOfLtOfEq_4 x / H + ltOfLtOfEq_2 x) = x := by
  obtain ⟨h0, h1⟩ := valueNonneg_264 hH x
  have hH0 : (H : ℤ) ≠ 0 := by omega
  have hr : ltOfLtOfEq_4 x % H = ltOfLtOfEq_5 x := by
    unfold ltOfLtOfEq_4
    rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 h1]
  have ha : ltOfLtOfEq_4 x / H = ltOfLtOfEq_6 x := by
    unfold ltOfLtOfEq_4
    rw [Int.add_mul_ediv_left _ _ hH0, Int.ediv_eq_zero_of_lt h0 h1, zero_add]
  rw [hr, ha, show ltOfLtOfEq_6 x + ltOfLtOfEq_2 x = ltOfLtOfEq_7 x by unfold ltOfLtOfEq_2; ring]
  exact sizeCarrierEqX_3 x

end ZeroFreeHalfPlane

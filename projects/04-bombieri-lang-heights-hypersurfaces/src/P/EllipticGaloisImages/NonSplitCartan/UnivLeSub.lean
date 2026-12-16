module
public import P.EllipticGaloisImages.NonSplitCartan.NatDegreeEqZMod

@[expose] public section

namespace Corollaries.LargeModPImage

open Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

theorem TraceZModCondition.univLeSub (hJImpl : TraceZModCondition J) (hp : p ≠ 2) {k : ℕ} (hk : 0 < k) (hkp : k < p) :
    (Finset.univ.filter fun t : ZMod p => ZModCondition_3 ((t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ k)).card ≤ k - 1 := by
  obtain ⟨P, Q, hdegImpl, hcoeff, hpowImpl⟩ := TraceZModCondition.natDegreeEqZMod hJImpl k
  have hk0Impl : (k : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact absurd (Nat.le_of_dvd hk h) (by omega)
  have hQ : Q ≠ 0 := by
    rintro rfl
    exact hk0Impl (by simpa using hcoeff.symm)
  have hsub : (Finset.univ.filter fun t : ZMod p =>
      ZModCondition_3 ((t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ k)) ⊆ Q.roots.toFinset := by
    intro t ht
    obtain ⟨c, hc⟩ := (Finset.mem_filter.mp ht).2
    rw [hpowImpl] at hc
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ, Polynomial.IsRoot.def]
    by_contra hNeInProof
    have realInProof_73 := eq_sub_of_add_eq' hc
    refine TraceZModCondition.notZModCondition hJImpl hp ⟨(Q.eval t)⁻¹ * (c - P.eval t), ?_⟩
    rw [mul_smul, sub_smul, ← realInProof_73, smul_smul, inv_mul_cancel₀ hNeInProof, one_smul]
  calc _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card Q.roots := Multiset.toFinset_card_le _
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
    _ ≤ k - 1 := hdegImpl

end Corollaries.LargeModPImage

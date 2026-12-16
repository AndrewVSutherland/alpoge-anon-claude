module
public import P.LogMeasureWeights.LatticeResidueCounting.SizeCarrier

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

variable {p n H N' : ℕ} {v : ℤ}

def toNatInProof_8 (p n : ℕ) (e : ZMod (p ^ (n + 1))) (R : ℕ) : ℤ :=
  ((e.val : ℕ) : ℤ) + ((p ^ (n + 1) : ℕ) : ℤ) * (R : ℤ)

def zMod_146 (p n : ℕ) (e : ZMod (p ^ (n + 1))) (y : ZMod (p ^ n)) (R R' : ℕ) : ℤ :=
  (toNatInProof_8 p n (e + (p : ZMod (p ^ (n + 1))) * ((y.val : ℕ) : ZMod (p ^ (n + 1)))) R' - toNatInProof_8 p n e R) / p

def zMod_196 (p n : ℕ) (v : ℤ) (e : ZMod (p ^ (n + 1))) (y : ZMod (p ^ n)) (R R' : ℕ) : ℤ :=
  toNatInProof_8 p n e R - v * zMod_146 p n e y R R'

def sizeCarrier_3 (p n H N' : ℕ) (v : ℤ)
    (t : ZMod (p ^ (n + 1)) × ZMod (p ^ n) × Fin (H * N' / p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1))) :
    SizeCarrier_3 H N' :=
  sizeCarrier_2 H N' (zMod_196 p n v t.1 t.2.1 t.2.2.1 t.2.2.2 % H) (zMod_196 p n v t.1 t.2.1 t.2.2.1 t.2.2.2 / H)
    (zMod_196 p n v t.1 t.2.1 t.2.2.1 t.2.2.2 / H + zMod_146 p n t.1 t.2.1 t.2.2.1 t.2.2.2)

def zMod_113 (p n H N' : ℕ) (v : ℤ) [NeZero (H * N' / p ^ (n + 1))] (x : SizeCarrier_3 H N') :
    ZMod (p ^ (n + 1)) × ZMod (p ^ n) × Fin (H * N' / p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1)) :=
  ((ltOfLtOfEq v x : ZMod (p ^ (n + 1))), (ltOfLtOfEq_2 x : ZMod (p ^ n)),
    valLt _ ((ltOfLtOfEq v x).toNat / p ^ (n + 1)), valLt _ ((ltOfLtOfEq (v + p) x).toNat / p ^ (n + 1)))

def ToNatCondition (p n H N' : ℕ) (v : ℤ) (x : SizeCarrier_3 H N') : Prop :=
  0 ≤ ltOfLtOfEq v x ∧ ltOfLtOfEq v x < ((H * N' / p ^ (n + 1) * p ^ (n + 1) : ℕ) : ℤ) ∧
    0 ≤ ltOfLtOfEq (v + p) x ∧ ltOfLtOfEq (v + p) x < ((H * N' / p ^ (n + 1) * p ^ (n + 1) : ℕ) : ℤ)

theorem addIdentity_213 (x : SizeCarrier_3 H N') : ltOfLtOfEq (v + p) x = ltOfLtOfEq v x + p * ltOfLtOfEq_2 x := by
  unfold ltOfLtOfEq
  ring

theorem zModIdentity_159 [NeZero p] (x : SizeCarrier_3 H N') :
    ((ltOfLtOfEq v x : ZMod (p ^ (n + 1))) + (p : ZMod (p ^ (n + 1))) *
      ((((ltOfLtOfEq_2 x : ZMod (p ^ n))).val : ℕ) : ZMod (p ^ (n + 1)))) = (ltOfLtOfEq (v + p) x : ZMod (p ^ (n + 1))) := by
  rw [zModIdentity_114 rfl, addIdentity_213]
  push_cast
  ring

theorem sizeCarrierEqX [NeZero p] [NeZero (H * N' / p ^ (n + 1))] (hH : 2 ≤ H) {x : SizeCarrier_3 H N'}
    (hx : ToNatCondition p n H N' v x) : sizeCarrier_3 p n H N' v (zMod_113 p n H N' v x) = x := by
  obtain ⟨h0, h1, h2, h3⟩ := hx
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have e1 : toNatInProof_8 p n (ltOfLtOfEq v x : ZMod (p ^ (n + 1)))
      (valLt (H * N' / p ^ (n + 1)) ((ltOfLtOfEq v x).toNat / p ^ (n + 1))).val = ltOfLtOfEq v x :=
    zModEqL h0 h1
  have e2 : toNatInProof_8 p n ((ltOfLtOfEq v x : ZMod (p ^ (n + 1))) + (p : ZMod (p ^ (n + 1))) *
      ((((ltOfLtOfEq_2 x : ZMod (p ^ n))).val : ℕ) : ZMod (p ^ (n + 1))))
      (valLt (H * N' / p ^ (n + 1)) ((ltOfLtOfEq (v + p) x).toNat / p ^ (n + 1))).val = ltOfLtOfEq (v + p) x := by
    rw [zModIdentity_159]
    exact zModEqL h2 h3
  have hY : zMod_146 p n (ltOfLtOfEq v x : ZMod (p ^ (n + 1))) (ltOfLtOfEq_2 x : ZMod (p ^ n))
      (valLt (H * N' / p ^ (n + 1)) ((ltOfLtOfEq v x).toNat / p ^ (n + 1))).val
      (valLt (H * N' / p ^ (n + 1)) ((ltOfLtOfEq (v + p) x).toNat / p ^ (n + 1))).val = ltOfLtOfEq_2 x := by
    unfold zMod_146
    rw [e1, e2, addIdentity_213, add_sub_cancel_left, Int.mul_ediv_cancel_left _ hp0]
  have hU : zMod_196 p n v (ltOfLtOfEq v x : ZMod (p ^ (n + 1))) (ltOfLtOfEq_2 x : ZMod (p ^ n))
      (valLt (H * N' / p ^ (n + 1)) ((ltOfLtOfEq v x).toNat / p ^ (n + 1))).val
      (valLt (H * N' / p ^ (n + 1)) ((ltOfLtOfEq (v + p) x).toNat / p ^ (n + 1))).val = ltOfLtOfEq_4 x := by
    unfold zMod_196
    rw [hY, e1]
    unfold ltOfLtOfEq
    ring
  unfold sizeCarrier_3 zMod_113
  dsimp only
  rw [hU, hY]
  exact sizeCarrierEqX_2 hH x

theorem zModIdentity_196 [NeZero p] {L : ℤ} (h0 : 0 ≤ L) :
    zMod_45 p n (L : ZMod (p ^ n)) ((L.toNat / p ^ n : ℕ) : ZMod p) = (L : ZMod (p ^ (n + 1))) := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  simpa using zModIdentity_99 (p := p) (n := n) m

def zMod_110 (p n H N' : ℕ) (v : ℤ) [NeZero (H * N' / p ^ (n + 1))] (x : SizeCarrier_3 H N') :
    (ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × Fin (H * N' / p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1))) :=
  (((ltOfLtOfEq v x : ZMod (p ^ n)), (ltOfLtOfEq_2 x : ZMod (p ^ n))), (((ltOfLtOfEq v x).toNat / p ^ n : ℕ) : ZMod p),
    valLt _ ((ltOfLtOfEq v x).toNat / p ^ (n + 1)), valLt _ ((ltOfLtOfEq (v + p) x).toNat / p ^ (n + 1)))

theorem zModIdentity_77 [NeZero p] [NeZero (H * N' / p ^ (n + 1))] {x : SizeCarrier_3 H N'} (h0 : 0 ≤ ltOfLtOfEq v x) :
    zMod_45 p n (zMod_110 p n H N' v x).1.1 (zMod_110 p n H N' v x).2.1 = (ltOfLtOfEq v x : ZMod (p ^ (n + 1))) :=
  zModIdentity_196 h0

theorem injOnZMod [NeZero p] [NeZero (H * N' / p ^ (n + 1))] (hH : 2 ≤ H) :
    Set.InjOn (zMod_110 p n H N' v) {x | ToNatCondition p n H N' v x} := by
  have key : ∀ x, ToNatCondition p n H N' v x → sizeCarrier_3 p n H N' v
      (zMod_45 p n (zMod_110 p n H N' v x).1.1 (zMod_110 p n H N' v x).2.1, (zMod_110 p n H N' v x).1.2,
        (zMod_110 p n H N' v x).2.2.1, (zMod_110 p n H N' v x).2.2.2) = x := by
    intro x hx
    rw [zModIdentity_77 hx.1]
    exact sizeCarrierEqX hH hx
  intro x hx y hy h
  rw [← key x hx, ← key y hy, h]

theorem toNatNe {q q' l l' : ℕ} (h : l ≠ l') : coordIndex q l ≠ coordIndex q' l' := by
  intro e
  have e' := congrArg (fun m : MixedAlphabetIndex => m.2) e
  simp only [coordIndex] at e'
  exact h e'

theorem cardEqMul_3 (hH : 2 ≤ H) (hN : 2 ≤ N') : Fintype.card (SizeCarrier_3 H N') = H * (N' * N') := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Finset.prod_coe_sort (ltOfLtOfEq_3 H N') (fun m => CoordinateAlphabet.size m)]
  rw [Finset.prod_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨toNatNe (by omega), toNatNe (by omega)⟩),
    Finset.prod_insert (by
      simp only [Finset.mem_singleton]
      exact toNatNe (by omega)),
    Finset.prod_singleton, sizeEqQ hH, sizeEqQ hN, sizeEqQ hN]

theorem cardBound_80 [NeZero p] (hH : 2 ≤ H) (hN : 2 ≤ N') (hHp : H ≤ p) :
    Fintype.card ((ZMod (p ^ n) × ZMod (p ^ n)) ×
      (ZMod p × Fin (H * N' / p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1)))) ≤ Fintype.card (SizeCarrier_3 H N') := by
  rw [cardEqMul_3 hH hN]
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin]
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hBoundedDegreeIdentity_3 : H * N' / p ^ (n + 1) * p ^ (n + 1) ≤ H * N' := Nat.div_mul_le_self _ _
  have h1 : (H * N' / p ^ (n + 1) * p ^ (n + 1)) ^ 2 ≤ (H * N') ^ 2 := Nat.pow_le_pow_left hBoundedDegreeIdentity_3 2
  have h2 : H * (H * (N' * N')) ≤ p * (H * (N' * N')) := Nat.mul_le_mul_right _ hHp
  apply Nat.le_of_mul_le_mul_left _ hp
  calc p * (p ^ n * p ^ n * (p * (H * N' / p ^ (n + 1) * (H * N' / p ^ (n + 1)))))
      = (H * N' / p ^ (n + 1) * p ^ (n + 1)) ^ 2 := by ring
    _ ≤ (H * N') ^ 2 := h1
    _ = H * (H * (N' * N')) := by ring
    _ ≤ p * (H * (N' * N')) := h2

end ZeroFreeHalfPlane

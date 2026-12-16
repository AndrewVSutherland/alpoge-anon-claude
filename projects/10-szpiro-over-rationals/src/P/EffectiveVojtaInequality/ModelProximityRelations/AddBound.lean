module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Bounded

@[expose] public section

namespace Arithmetic.V.EffectiveForm.ModelProximityRelations

private theorem powBoundInProof_1728 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem cardBound_9 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : 2 * b ≤ G b := by
  nlinarith [powBoundInProof_1728 hG b]

private theorem powBoundInProof_6 {G : ℕ → ℕ} (hG : ValuationCondition G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  have hself : ∀ l c, c ≤ G^[l] c := by
    intro l
    induction l with
    | zero => exact fun c => le_rfl
    | succ l ih =>
      intro c
      rw [Function.iterate_succ_apply']
      exact (ih c).trans (by linarith [cardBound_9 hG (G^[l] c)])
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (hself l b)

private theorem powBoundInProof_585 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : (b + 2) ^ 8 ≤ G^[2] b := by
  have h1 := powBoundInProof_1728 hG b
  have h4 : 4 ≤ G b + 2 := by
    have : 2 ^ 2 ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  calc (b + 2) ^ 8 = ((b + 2) ^ 2) ^ 4 := by ring
    _ ≤ (G b + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ ≤ (G b + 2) ^ (G b + 2) := Nat.pow_le_pow_right (by omega) h4
    _ ≤ G^[2] b := hG.2 (G b)

private theorem powBoundInProof_1492 (b : ℕ) : 16 * (b + 2) ^ 4 ≤ (b + 2) ^ 8 := by
  have h : 2 ^ 4 ≤ (b + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  calc 16 * (b + 2) ^ 4 ≤ (b + 2) ^ 4 * (b + 2) ^ 4 := Nat.mul_le_mul_right _ h
    _ = (b + 2) ^ 8 := by ring

private theorem powBoundInProof_203 {B : ℕ} (hB : 2 ≤ B) (c : ℕ)
    (hc : c ≤ 12 * B ^ 3 + 4 * B ^ 2 + 8 * B + 1) : c ≤ 16 * B ^ 4 := by
  have h3 : 2 * B ^ 3 ≤ B ^ 4 := by
    rw [pow_succ B 3]
    exact (Nat.mul_comm _ _).le.trans (Nat.mul_le_mul_left _ hB)
  have h2 : 2 * B ^ 2 ≤ B ^ 3 := by
    rw [pow_succ B 2]
    exact (Nat.mul_comm _ _).le.trans (Nat.mul_le_mul_left _ hB)
  have h1 : 2 * B ≤ B ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ hB
  omega

private theorem oneLePow_9 {G : ℕ → ℕ} (hG : ValuationCondition G) (b c : ℕ)
    (hc : c ≤ 12 * (b + 2) ^ 3 + 4 * (b + 2) ^ 2 + 8 * (b + 2) + 1) : c ≤ G^[2] b :=
  (powBoundInProof_203 (by omega) c hc).trans ((powBoundInProof_1492 b).trans (powBoundInProof_585 hG b))

theorem addBound_337 {G G' : ℕ → ℕ} (hGG' : Lift G G') (d N n k a a' κ E : ℕ) :
    d * (E + E * N + κ * a') ≤ G' (d + N + n + k + a + a' + κ + E) := by
  set S := d + N + n + k + a + a' + κ + E
  refine (oneLePow_9 hGG'.1 S _ ?_).trans
    ((powBoundInProof_6 hGG'.1 (by norm_num : 2 ≤ 99) S).trans (hGG'.2 S))
  have hd : d ≤ S + 2 := by omega
  have hN : N ≤ S + 2 := by omega
  have hκ : κ ≤ S + 2 := by omega
  have ha' : a' ≤ S + 2 := by omega
  have hE : E ≤ S + 2 := by omega
  calc d * (E + E * N + κ * a')
      ≤ (S + 2) * ((S + 2) + (S + 2) * (S + 2) + (S + 2) * (S + 2)) := by gcongr
    _ ≤ 12 * (S + 2) ^ 3 + 4 * (S + 2) ^ 2 + 8 * (S + 2) + 1 := by ring_nf; omega

theorem addBound_312 {G G' : ℕ → ℕ} (hGG' : Lift G G') (d N n k a a' κ E s primeWittVector : ℕ)
    (hAddBound_22 : primeWittVector ≤ G (d + a' + (d * (E + E * N) + κ + 1) + s)) :
    1 + d * (E + k) + (2 * E * (N + 1) + a + k + E + d * (E + k + 1)) +
      d * (k + (E * N + κ * a' + k) + E) + primeWittVector ≤ G' (d + N + n + k + a + a' + κ + E + s) := by
  obtain ⟨hG, hlift⟩ := hGG'
  set S := d + N + n + k + a + a' + κ + E
  set T := S + s
  have hd : d ≤ S + 2 := by omega
  have hN : N ≤ S + 2 := by omega
  have hk : k ≤ S + 2 := by omega
  have ha : a ≤ S + 2 := by omega
  have ha' : a' ≤ S + 2 := by omega
  have hκ : κ ≤ S + 2 := by omega
  have hE : E ≤ S + 2 := by omega
  have hx : d + a' + (d * (E + E * N) + κ + 1) + s ≤ G^[2] T := by
    refine oneLePow_9 hG T _ ?_
    have hd' : d ≤ T + 2 := by omega
    have hN' : N ≤ T + 2 := by omega
    have hEImpl : E ≤ T + 2 := by omega
    calc d + a' + (d * (E + E * N) + κ + 1) + s
        ≤ (T + 2) + (T + 2) + ((T + 2) * ((T + 2) + (T + 2) * (T + 2)) + (T + 2) + 1) +
          (T + 2) := by gcongr <;> omega
      _ ≤ 12 * (T + 2) ^ 3 + 4 * (T + 2) ^ 2 + 8 * (T + 2) + 1 := by ring_nf; omega
  have hPowEqPowLePowLeft_5 : primeWittVector ≤ G^[3] T := by
    rw [Function.iterate_succ_apply']
    exact hAddBound_22.trans (hG.1 hx)
  have hrestImpl : 1 + d * (E + k) + (2 * E * (N + 1) + a + k + E + d * (E + k + 1)) +
      d * (k + (E * N + κ * a' + k) + E) ≤ G^[3] T := by
    refine (oneLePow_9 hG S _ ?_).trans (((hG.1.iterate 2) (by omega : S ≤ T)).trans
      (powBoundInProof_6 hG (by norm_num) T))
    calc 1 + d * (E + k) + (2 * E * (N + 1) + a + k + E + d * (E + k + 1)) +
          d * (k + (E * N + κ * a' + k) + E)
        ≤ 1 + (S + 2) * ((S + 2) + (S + 2)) + (2 * (S + 2) * ((S + 2) + 1) + (S + 2) + (S + 2) +
          (S + 2) + (S + 2) * ((S + 2) + (S + 2) + 1)) + (S + 2) * ((S + 2) +
          ((S + 2) * (S + 2) + (S + 2) * (S + 2) + (S + 2)) + (S + 2)) := by gcongr
      _ ≤ 12 * (S + 2) ^ 3 + 4 * (S + 2) ^ 2 + 8 * (S + 2) + 1 := by ring_nf; omega
  have h4 : G^[3] T + G^[3] T ≤ G^[4] T := by
    rw [Function.iterate_succ_apply' G 3]
    linarith [cardBound_9 hG (G^[3] T)]
  exact (by omega : _ ≤ G^[4] T).trans ((powBoundInProof_6 hG (by norm_num : 4 ≤ 99) T).trans
    (hlift T))

end Arithmetic.V.EffectiveForm.ModelProximityRelations

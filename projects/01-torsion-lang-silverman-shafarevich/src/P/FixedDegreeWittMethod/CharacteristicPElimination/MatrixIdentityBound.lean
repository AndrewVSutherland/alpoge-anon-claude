import P.EffectiveVojtaInequality.DegreeOneCharPStep.LenDen

noncomputable section
namespace Arithmetic.FixedDegree.RelativeFormEffectiveFormCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.AllDegreesForm
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17)
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

namespace PosMatrixSubData

theorem matrixBound_87 (N n k t H len : ℕ) :
    (t + 1) * (4 * (n + 1) * (n * N + 1) * (2 * ((N + 2) * (k + 1)) * (H + 2) ^ (2 * len)) + n * N + N + 1) ≤
      ((N + n + k + t + 2) * (H + 2) ^ len) ^ 10 := by
  have hh : 1 ≤ (H + 2) ^ len := Nat.one_le_pow _ _ (by omega)
  rw [mul_comm 2 len, pow_mul]
  generalize (H + 2) ^ len = h at hh ⊢
  obtain ⟨s, hs⟩ : ∃ s, s = N + n + k + t + 2 := ⟨_, rfl⟩
  rw [← hs]
  have h2 : 2 ≤ s := by omega
  have ht : t + 1 ≤ s := by omega
  have hn : n + 1 ≤ s := by omega
  have hnN : n * N + 1 ≤ s ^ 2 := by nlinarith
  have hw : (N + 2) * (k + 1) ≤ s ^ 2 := by nlinarith
  have hB : n * N + N + 1 ≤ s ^ 2 := by nlinarith
  have hh2Impl : h ^ 2 ≤ h ^ 10 := Nat.pow_le_pow_right hh (by norm_num)
  have hh1Impl : 1 ≤ h ^ 2 := Nat.one_le_pow _ _ hh
  have hSBound_4 : 9 ≤ s ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h2 4)
  have absDiv : s ^ 2 ≤ s ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc (t + 1) * (4 * (n + 1) * (n * N + 1) * (2 * ((N + 2) * (k + 1)) * h ^ 2) + n * N + N + 1)
      = (t + 1) * (8 * ((n + 1) * (n * N + 1) * ((N + 2) * (k + 1))) * h ^ 2 + (n * N + N + 1)) := by ring
    _ ≤ s * (8 * (s * s ^ 2 * s ^ 2) * h ^ 2 + s ^ 2) := by gcongr
    _ ≤ s * (8 * (s * s ^ 2 * s ^ 2) * h ^ 2 + s ^ 5 * h ^ 2) := by
        gcongr
        exact le_trans absDiv (Nat.le_mul_of_pos_right _ hh1Impl)
    _ = 9 * s ^ 6 * h ^ 2 := by ring
    _ ≤ s ^ 4 * s ^ 6 * h ^ 10 := Nat.mul_le_mul (Nat.mul_le_mul_right _ hSBound_4) hh2Impl
    _ = (s * h) ^ 10 := by ring

end PosMatrixSubData

namespace DataImpl
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : DataImpl p α β κ)

theorem lenOneLePowLe : 4 ≤ D.c := by
  have hh : 1 ≤ (D.H + 2) ^ D.len := Nat.one_le_pow _ _ (by omega)
  have h1 : 2 ≤ (D.N + D.n + D.k + D.t + 2) * (D.H + 2) ^ D.len :=
    le_trans (by omega) (Nat.mul_le_mul (le_refl _) hh)
  rw [D.rangeIdentity_9]
  exact le_trans (by norm_num) (Nat.pow_le_pow_left h1 10)

theorem powBoundInProof_287 : 4 * D.c ^ 2 ≤ D.k' :=
  calc 4 * D.c ^ 2 ≤ D.c * D.c ^ 2 := Nat.mul_le_mul_right _ D.lenOneLePowLe
    _ = D.c ^ 3 := by ring
    _ ≤ D.k' := D.hPowBound_30

theorem addBound_59 :
    (D.t + 1) * (4 * (D.n + 1) * (D.n * D.N + 1) * D.matrixIdentityLen + D.n * D.N + D.N + 1) ≤ D.c := by
  rw [D.rangeIdentity_9]
  exact PosMatrixSubData.matrixBound_87 D.N D.n D.k D.t D.H D.len

theorem matrixIdentityBound {a : ℕ} (ha : a < D.len) :
    D.polynomialMvPolynomial_7 (a + 1) + D.matrixIdentity_59 * ((D.H + 1) * (D.H + 2) ^ (a + 1)) ≤ D.polynomialMvPolynomial_7 a := by
  have hle : (D.H + 2) ^ (a + 1 + 1) ≤ (D.H + 2) ^ (D.len + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hsplit : (D.H + 2) ^ (a + 1 + 1) = (D.H + 2) ^ (a + 1) + (D.H + 1) * (D.H + 2) ^ (a + 1) := by ring
  unfold polynomialMvPolynomial_7
  rw [hsplit] at hle ⊢
  generalize (D.H + 1) * (D.H + 2) ^ (a + 1) = R at hle ⊢
  generalize (D.H + 2) ^ (a + 1) = Q at hle ⊢
  generalize (D.H + 2) ^ (D.len + 1) = P at hle ⊢
  generalize D.matrixIdentity_59 * (D.H + 2) ^ D.len = L
  have hPQ : P - (Q + R) + R = P - Q := by omega
  rw [← hPQ, Nat.mul_add]
  omega

theorem powBoundInProof_149 {a : ℕ} (ha : a ≤ D.len) :
    D.polynomialMvPolynomial_7 a + (D.H + 2) ^ a * ((D.N + 1) * D.k) ≤ D.matrixIdentityLen := by
  have hk : (D.N + 1) * D.k ≤ D.matrixIdentity_59 := by unfold matrixIdentity_59; nlinarith
  unfold polynomialMvPolynomial_7 matrixIdentityLen
  rcases Nat.eq_zero_or_pos D.len with h0 | hpos
  · obtain rfl : a = 0 := by omega
    simp only [h0, Nat.sub_self, Nat.mul_zero, Nat.zero_add, pow_zero, Nat.mul_one, Nat.one_mul]
    omega
  · have hX : 0 < D.H + 2 := by omega
    have hQ : (D.H + 2) ^ (a + 1) ≤ (D.H + 2) ^ (D.len + 1) := Nat.pow_le_pow_right hX (by omega)
    have hP : (D.H + 2) ^ (D.len + 1) ≤ (D.H + 2) ^ (2 * D.len) := Nat.pow_le_pow_right hX (by omega)
    have hL : (D.H + 2) ^ D.len ≤ (D.H + 2) ^ (2 * D.len) := Nat.pow_le_pow_right hX (by omega)
    have hA : (D.H + 2) ^ a ≤ (D.H + 2) ^ (a + 1) := Nat.pow_le_pow_right hX (by omega)
    calc D.matrixIdentity_59 * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.matrixIdentity_59 * (D.H + 2) ^ D.len +
          (D.H + 2) ^ a * ((D.N + 1) * D.k)
        ≤ D.matrixIdentity_59 * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.matrixIdentity_59 * (D.H + 2) ^ D.len +
          D.matrixIdentity_59 * (D.H + 2) ^ (a + 1) := by
          rw [Nat.mul_comm D.matrixIdentity_59 ((D.H + 2) ^ (a + 1))]
          exact Nat.add_le_add_left (Nat.mul_le_mul hA hk) _
      _ = D.matrixIdentity_59 * (D.H + 2) ^ (D.len + 1) + D.matrixIdentity_59 * (D.H + 2) ^ D.len := by
          rw [Nat.add_right_comm, ← Nat.mul_add, Nat.sub_add_cancel hQ]
      _ ≤ D.matrixIdentity_59 * (D.H + 2) ^ (2 * D.len) + D.matrixIdentity_59 * (D.H + 2) ^ (2 * D.len) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hP) (Nat.mul_le_mul_left _ hL)
      _ = 2 * D.matrixIdentity_59 * (D.H + 2) ^ (2 * D.len) := by ring

theorem lenBound : (D.H + 2) ^ D.len * D.k ≤ D.polynomialMvPolynomial_7 D.len := by
  have hk : D.k ≤ D.matrixIdentity_59 := by unfold matrixIdentity_59; nlinarith
  unfold polynomialMvPolynomial_7
  rw [Nat.sub_self, Nat.mul_zero, Nat.zero_add, Nat.mul_comm D.matrixIdentity_59]
  exact Nat.mul_le_mul_left _ hk

theorem matrixIdentityBound_9 {a : ℕ} (ha : a < D.len) : (D.H + 2) ^ (a + 1) * D.matrixIdentity_59 ≤ D.matrixIdentityLen := by
  have hle : (D.H + 2) ^ (a + 1) ≤ (D.H + 2) ^ (2 * D.len) := Nat.pow_le_pow_right (by omega) (by omega)
  unfold matrixIdentityLen
  calc (D.H + 2) ^ (a + 1) * D.matrixIdentity_59 ≤ (D.H + 2) ^ (2 * D.len) * D.matrixIdentity_59 := Nat.mul_le_mul_right _ hle
    _ ≤ 2 * ((D.H + 2) ^ (2 * D.len) * D.matrixIdentity_59) := Nat.le_mul_of_pos_left _ (by norm_num)
    _ = 2 * D.matrixIdentity_59 * (D.H + 2) ^ (2 * D.len) := by ring

end DataImpl
end Arithmetic.FixedDegree.RelativeFormEffectiveFormCondition

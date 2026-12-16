import P.EffectiveAbelianVarieties.UniformTorsionBounds.ToGrpOfAdd2

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.OfAddToAddOfAddNegTheory
open AbelianSetting CategoryTheory MonObj Matrix Multiplicative

variable {K : Ground} {A : AbelianVariety K} {g : ℕ}

def pre (Φ : frameInProof A g) (n : ℕ+) (H : Subgroup (GeometricPoint A)) : AddSubgroup (SiegelModularVarieties.idealMvPowerSeries_2 g → ZMod n) where
  carrier := {p | Φ.t n (ofAdd p) ∈ H}
  zero_mem' := by
    show Φ.t n (ofAdd 0) ∈ H
    rw [ofAdd_zero, map_one]; exact H.one_mem
  add_mem' {a b} ha hb := by
    show Φ.t n (ofAdd (a + b)) ∈ H
    rw [ofAdd_add, map_mul]; exact H.mul_mem ha hb
  neg_mem' {a} ha := by
    show Φ.t n (ofAdd (-a)) ∈ H
    rw [ofAdd_neg, map_inv]; exact H.inv_mem ha

theorem adjoinLeSubmodule (Φ : frameInProof A g) (n : ℕ+) (H : Subgroup (GeometricPoint A)) (h : ∀ P ∈ H, ∀ s, arithmeticAction s P ∈ H) :
    Stab Φ.L n (pre Φ n H) := fun s p hp => by
  show Φ.t n (ofAdd (fractionRingAlgebraMap n (Φ.L.ρ s) *ᵥ p)) ∈ H
  rw [← Φ.law]; exact h _ hp s

theorem mvPolynomialEqAeval (Φ : frameInProof A g) (n : ℕ+) (P : GeometricPoint A) (hP : P ^ (n : ℕ) = 1) : ∃ p, Φ.t n (ofAdd p) = P := by
  obtain ⟨x, hx⟩ := MonoidHom.mem_range.1 (((Φ.mulEqIsOfFinOrder n).2 P).2 hP)
  exact ⟨toAdd x, by rw [ofAdd_toAdd]; exact hx⟩

theorem tor (Φ : frameInProof A g) (n : ℕ+) (p : SiegelModularVarieties.idealMvPowerSeries_2 g → ZMod n) : Φ.t n (ofAdd p) ^ (n : ℕ) = 1 :=
  ((Φ.mulEqIsOfFinOrder n).2 _).1 (MonoidHom.mem_range.2 ⟨_, rfl⟩)

theorem _root_.TorsionPoints.P.logbPrime : TorsionPoints.ElimInrFrameCondition_7 := by
  intro K _ A _ g Φ X hD hS hP n hn H hH
  obtain ⟨m, rfl⟩ : ∃ m : ℕ+, (m : ℕ) = n := ⟨⟨n, Nat.pos_of_ne_zero hn⟩, rfl⟩
  have hst := adjoinLeSubmodule Φ m H (fun P h s => (hH P h).2 s)
  obtain ⟨inlInr_2, -, -, inlInr, hInlInr_5, -⟩ := hS 1 ⊥ (fun s p hp => by
    rw [AddSubgroup.mem_bot] at hp ⊢; rw [hp, Matrix.mulVec_zero])
  have hX : 1 ≤ X := le_trans inlInr hInlInr_5
  by_cases hpr : (m : ℕ).Prime ∧ X < m
  · obtain ⟨u, hu, h1, h2⟩ := hP m (pre Φ m H) hst hpr.1 hpr.2
    obtain ⟨f, hf⟩ := hD.mor u hu
    refine ⟨1, f, one_pos, hX, ?_, ?_, fun _ _ P coeffInProof_61 => ?_⟩
    · intro P hSumMemRange
      obtain ⟨p, rfl⟩ := mvPolynomialEqAeval Φ m P hSumMemRange
      exact (congrArg (· ∈ H) (hf m p)).mpr (h1 p)
    · intro P coeffInProof_61
      obtain ⟨p, rfl⟩ := mvPolynomialEqAeval Φ m P (hH P coeffInProof_61).1
      refine ⟨Φ.t m (ofAdd p), tor Φ m p, ?_⟩
      rw [pow_one]
      exact (hf m p).trans (congrArg (fun x => Φ.t m (ofAdd x)) (h2 p coeffInProof_61))
    · obtain ⟨p, rfl⟩ := mvPolynomialEqAeval Φ m P (hH P coeffInProof_61).1
      exact (hf m p).trans (congrArg (fun x => Φ.t m (ofAdd x)) (h2 p coeffInProof_61))
  · obtain ⟨N, u, hu, hN, hNX, h1, h2⟩ := hS m (pre Φ m H) hst
    obtain ⟨f, hf⟩ := hD.mor u hu
    refine ⟨N, f, hN, hNX, ?_, ?_, fun h1Impl h2' => absurd ⟨h1Impl, h2'⟩ hpr⟩
    · intro P hSumMemRange
      obtain ⟨p, rfl⟩ := mvPolynomialEqAeval Φ m P hSumMemRange
      exact (congrArg (· ∈ H) (hf m p)).mpr (h1 p)
    · intro P coeffInProof_61
      obtain ⟨p, rfl⟩ := mvPolynomialEqAeval Φ m P (hH P coeffInProof_61).1
      obtain ⟨q, hq⟩ := h2 p coeffInProof_61
      refine ⟨Φ.t m (ofAdd q), tor Φ m q, ?_⟩
      rw [← map_pow (Φ.t m), ← ofAdd_nsmul, ← hq]
      exact hf m q

end TorsionPoints.P.OfAddToAddOfAddNegTheory

import P.NumberFieldHouses.FixedDegreeWittVectors.Chart

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier mvPolynomialWittVector)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)

namespace PrimeConditionCondition_8

lemma aDivisibility {p : ℕ} {a : ℤ} (ha : a ≠ 0) (hlt : a.natAbs < p) : ¬ (p : ℤ) ∣ a := by
  intro h
  have h' : p ∣ a.natAbs := Int.natCast_dvd.mp h
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) h'
  omega

lemma addEqKind (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] (κ : DepTauCardDepData ι) (D W : ℕ) (P₀ : Prop)
    (hL : κ.ShiftCondition W) (hp : W < p) (h₀ : κ.kind ≠ 1 → P₀) :
    ∃ N δ : ℕ, N + δ = κ.valuationEqOne_2 D W ∧ IntMetricSpaceMulActionDepClass p D W κ.e (if κ.kind = 2 then 1 else 0) N ∧
      (δ = 1 ∧ (if κ.kind = 2 then 1 else 0) = 0 ∨ δ = 0 ∧ P₀) ∧
      N ≤ D + W + 2 * ∑ l, (κ.e l).natAbs := by
  obtain ⟨hW, he, hi⟩ := hL
  have hk : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  rcases hk κ.kind with h | h | h
  · refine ⟨0, 0, ?_, Or.inl ⟨he h, by simp [h], rfl⟩, Or.inr ⟨rfl, h₀ (by rw [h]; decide)⟩, by omega⟩
    simp [DepTauCardDepData.valuationEqOne_2, h]
  · refine ⟨D + 2 * ∑ l, (κ.e l).natAbs, 1, ?_, Or.inr (Or.inl ⟨⟨κ.i₀, ?_⟩, by simp [h], rfl⟩),
      Or.inl ⟨rfl, by simp [h]⟩, by omega⟩
    · simp [DepTauCardDepData.valuationEqOne_2, h]
    · exact aDivisibility (hi h) (lt_of_le_of_lt (hW κ.i₀) hp)
  · refine ⟨W + ∑ l, (κ.e l).natAbs, 0, ?_, Or.inr (Or.inr ⟨by simp [h], rfl⟩),
      Or.inr ⟨rfl, h₀ (by rw [h]; decide)⟩, by omega⟩
    simp [DepTauCardDepData.valuationEqOne_2, h]

end PrimeConditionCondition_8

open PrimeConditionCondition_8 in
theorem castGtHsize : PrimeConditionCondition_8 := by
  intro hL hW hM hD p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 j f I hC hΓ hk finrankLog_3 hI
  obtain ⟨hxu, -, castGt_2⟩ := hC.completionIdentityGt.2 f
  obtain ⟨hy0, -, -, -⟩ := castGt_2 j
  have hsize := hC.size
  have hbalanced := hC.degree_lt
  have hShape := hC.addLtCard.2.2.2.1 f
  obtain ⟨N, δ, hNatDegreeBound_2, hSubalgebraMemArithmetic, hδ, hN⟩ := addEqKind p (P.shape f) D W _ hShape (by have := hC.hGLtP; omega) hy0
  have hsum : ∑ l, ((P.shape f).e l).natAbs ≤ (s + r) * W := by
    calc ∑ l, ((P.shape f).e l).natAbs ≤ ∑ _l : Fin s ⊕ Fin r, W := Finset.sum_le_sum fun l _ => hShape.1 l
      _ = (s + r) * W := by simp
  have hnW : (s + r) * W ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have hnDImpl : (s + r) * (D + 1) ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have toIntegerInProof : (g + 1) ^ 3 = g * (g * g) + 3 * (g * g) + 3 * g + 1 := by ring
  have hgg : 2 * g ≤ g * (g * g) + 3 := by
    rcases Nat.lt_or_ge g 2 with h | h
    · interval_cases g <;> simp
    · nlinarith [Nat.mul_le_mul h h]
  rw [toIntegerInProof] at hk
  have hQ : Q ∈ submoduleDep p _ K 1 k := by
    refine hD p m K _ Q k fun b hb => ?_
    calc ∑ l, mapDomainEqDegree p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
          Finset.sum_le_sum fun l _ => hC.primeCharP_3.2.1 b hb l
      _ = (s + r) * (D + 1) * p ^ m := by simp [mul_assoc]
      _ ≤ k * p ^ m := Nat.mul_le_mul_right _ (by omega)
  have eReal_10 := hM p m K _ Q D _ k (P.shape f).e _ N (by omega) (hC.primeCharP_3.2.2.2 _ _ N hSubalgebraMemArithmetic)
  have hu := (hC.units.2.1 (P.shape f).real).1
  have hinv : z.u (P.shape f).real * Ring.inverse (z.u (P.shape f).real) = 1 := by
    obtain ⟨a', ha', -⟩ := hu.2
    exact Ring.mul_inverse_cancel _ (IsUnit.of_mul_eq_one _ ha')
  have hchart : ∀ l a, z.u (P.shape f).real * P.chartImpl z j f l a = z.x l *
      (z.u (P.shape f).real * z.y j f (some l, a) + ((P.shape f).e l : WittVector p S) * z.y j f (none, a)) := by
    intro l a
    simp only [ShapeKindData.chartImpl]
    linear_combination (z.x l * ((P.shape f).e l : WittVector p S) * z.y j f (none, a)) * hinv
  have hIcoInclusion := hW p m Γ θ' D k g _ N δ K S (Fin s ⊕ Fin r) (Fin (s + r)) η Q (P.shape f).e z.x (z.u' f) (z.t f)
    (z.u (P.shape f).real) (z.y j f) (P.chartImpl z j f) w 𝔅 I hΓ (by simp only [Fintype.card_sum, Fintype.card_fin]; split_ifs <;> omega) hQ eReal_10 hδ
    (fun l => (hxu l).2) (fun l => (hxu l).1) hchart hu (fun l => hC.units.1 l)
    (fun i => hC.elements.2.2 (some j) f (Sum.inl (Sum.inr i))) finrankLog_3 hI
  rw [hNatDegreeBound_2] at hIcoInclusion
  refine SetLike.le_def.mp (sup_le_sup_right (mul_le_mul_right ?_ _) _) hIcoInclusion
  have hsub := (hL p K (m + 1) _ S (P.evalIdentity_2 z (some j) f)).2.2.2.2.2.2.2 _
    (Sum.elim (Sum.elim (fun o : Option (Fin s ⊕ Fin r) => o.elim (z.u (P.shape f).real) (z.u' f)) (z.t f))
      (z.y j f)) 1 ((k + 2) ^ 10 : ℕ) fun l => by
        rw [Nat.cast_one]; exact (hL p K (m + 1) _ S (P.evalIdentity_2 z (some j) f)).2.2.2.1 (Sum.inl l)
  simpa using hsub

end Arithmetic.FixedDegree

import P.NumberFieldHouses.FixedDegreeWittVectors.Chart

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier mvPolynomialWittVector)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)

namespace PrimeConditionCondition_3

theorem gcongrInProof (bGt : UniformlyEncardCondition.PrimeCharPCondition_2) {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {c c' : ℝ} (h : c ≤ c')
    {a : WittVector p S} (ha : OfEquivEquivCondition p K n w c a) : OfEquivEquivCondition p K n w c' a := fun j hj =>
  (bGt p K n η S w).1 (by gcongr) (ha j hj)

theorem fieldIdentity_14 (bGt : UniformlyEncardCondition.PrimeCharPCondition_2) {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {s r : ℕ} {φ : Type} (P : ShapeKindData s r φ)
    (z : IterateClass s r φ (WittVector p S)) (g j : ℕ) (hν : ∀ l a, OfEquivEquivCondition p K n w g (z.ν l a)) (l : Fin s ⊕ Fin r)
    (a : Fin (s + r)) : OfEquivEquivCondition p K n w g (P.fieldIdentity z j l a) := by
  have hint := (bGt p K n η S w).2.2.2.2.1
  have h0 : OfEquivEquivCondition p K n w g (0 : WittVector p S) :=
    gcongrInProof bGt (Nat.cast_nonneg g) (by simpa using hint 0)
  have h1 : OfEquivEquivCondition p K n w g (1 : WittVector p S) :=
    gcongrInProof bGt (Nat.cast_nonneg g) (by simpa using hint 1)
  unfold ShapeKindData.fieldIdentity
  split_ifs
  · exact hν _ _
  · exact h1
  · exact h0

end PrimeConditionCondition_3

theorem bGtNormal : PrimeConditionCondition_3 := by
  intro bGt normal strictMonotoneLe_3 weight primeCondition_28 p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 I hC hΓ hk
    finrankLog_3 hI hN
  have hsize := hC.size
  have hT := hC.degree_lt
  have hg3 : g * g ≤ (g + 1) ^ 3 := by nlinarith [Nat.zero_le g]
  have hg1 : g + 1 ≤ (g + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hgk : g ≤ k := by omega
  have hle : ((g : ℕ) : ℝ) ≤ ((2 * g : ℕ) : ℝ) := by exact_mod_cast (by omega : g ≤ 2 * g)
  set A : Finset (Fin (s + r)) := Finset.univ.filter (fun a => (a : ℕ) < s) with hA
  have key := normal p m Γ θ' θ k (2 * g) K S (Fin s) (Fin r) (Fin (s + r)) η ρ Q z.x (P.matrixInProof_75 z s) A w 𝔅 I hΓ
    ?_ ?_ ?_ ?_ ?_ ?_ finrankLog_3 hI ?_
  · have hrel : submoduleInProof_57 p K (m + 1) k (fun i : Fin r × Option A => i.2.elim (mvPolynomialWittVector p K z.x (ρ i.1))
          fun a => ∑ l, mvPolynomialWittVector p K z.x (pderiv l (ρ i.1)) * P.matrixInProof_75 z s l a) ≤ submoduleInProof_161 p m k ρ z := by
      have h := primeCondition_28 p K S (Fin r × Option (Fin s)) (Fin r × Option A) (m + 1) k k
        (evalEqZero_4 (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z)
        (fun i => (i.1, i.2.map fun a : A => ⟨a.1, (Finset.mem_filter.1 a.2).2⟩)) le_rfl
      unfold submoduleInProof_161
      convert h using 2
      funext ⟨i, a⟩
      rcases a with _ | ⟨a, ha⟩
      · simp [evalEqZero_4, mvPolynomialWittVector, eval_map]
      · have ha' : (a : ℕ) < s := (Finset.mem_filter.1 ha).2
        simp only [Option.elim, Function.comp_apply, evalEqZero_4, ShapeKindData.matrixInProof_75, ShapeKindData.fieldIdentity,
          ha', and_self, ↓reduceDIte, pderiv_map, eval_map]
        rfl
    exact (mul_le_mul' (sup_le_sup_left hrel _) le_rfl) key
  · simp; omega
  · intro i; exact (hC.equations i).trans hgk
  · refine weight p m K (Fin s ⊕ Fin r) Q k fun b hb => ?_
    have hsr : (s + r) * (D + 1) ≤ k :=
      (Nat.mul_le_mul (by omega : s + r ≤ g) (by omega : D + 1 ≤ g)).trans (by omega)
    calc ∑ l, mapDomainEqDegree p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
          Finset.sum_le_sum fun l _ => hC.primeCharP_3.2.1 b hb l
      _ = (s + r) * (D + 1) * p ^ m := by simp [mul_assoc]
      _ ≤ k * p ^ m := Nat.mul_le_mul_right _ hsr
  · exact strictMonotoneLe_3 p m K (Fin s) (Fin r) ρ θ θ g k Q le_rfl hgk hC.valuationIff_16
  · intro l
    have hx : OfEquivEquivCondition p K (m + 1) w g (z.x l) := (hC.elements.1 l).1
    refine ⟨PrimeConditionCondition_3.gcongrInProof bGt hle hx, fun a => ?_⟩
    have h := (bGt p K (m + 1) η S w).2.2.2.2.2.2.1 g g _ _ hx
      (PrimeConditionCondition_3.fieldIdentity_14 bGt P z g s (fun l a => (hC.elements.1 l).2 a) l a)
    show OfEquivEquivCondition p K (m + 1) w ((2 * g : ℕ) : ℝ) (z.x l * P.fieldIdentity z s l a)
    rw [two_mul]
    exact h
  · obtain ⟨h1, a', ha', h2⟩ := hC.matrixDependent_2
    exact ⟨PrimeConditionCondition_3.gcongrInProof bGt hle h1, a', ha', PrimeConditionCondition_3.gcongrInProof bGt hle h2⟩
  · have hc : Aᶜ = Finset.univ.filter (fun i : Fin (s + r) => s ≤ (i : ℕ)) := by
      ext i
      simp [hA]
    rw [hc]
    have h1 := Nat.mul_le_mul_right (p ^ m) hC.addLtCard.2.2.1
    rw [add_mul, add_mul] at h1
    omega

end Arithmetic.FixedDegree

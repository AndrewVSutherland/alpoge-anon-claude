module
public import P.DiophantineApplications.PolynomialValueRadicals.Corollaries14
public import P.DiophantineApplications.PolynomialValueRadicals.DescFactorialPrimrec
public import P.DiophantineApplications.PolynomialValueRadicals.Corollaries15
public import P.DiophantineApplications.PolynomialValueRadicals.CorollariesCondition2
public import P.DiophantineApplications.PolynomialValueRadicals.FactorialEqDescFactorial
public import P.DiophantineApplications.PolynomialValueRadicals.ExistsCastRingHomSeparable

@[expose] public section

namespace Corollaries

open AbcStatement

def maxInProof_51 (k2Impl maxInProof_138 : ℕ) : ℕ :=
  max (corollariesInProof_202 k2Impl) (max (maxInProof_58 maxInProof_138) (max corollariesInProof_286 2))

theorem maxBound_126 {k2Impl matrixIdentity_41 maxInProof_138 maxBoundMatrixIdentity : ℕ} (h2 : k2Impl ≤ matrixIdentity_41) (hmarkedImpl : maxInProof_138 ≤ maxBoundMatrixIdentity) :
    maxInProof_51 k2Impl maxInProof_138 ≤ maxInProof_51 matrixIdentity_41 maxBoundMatrixIdentity :=
  max_le_max (monotoneInProof_39 h2) (max_le_max (monotoneMax_3 hmarkedImpl) le_rfl)

theorem primrecMax_4 : Primrec₂ maxInProof_51 :=
  Primrec.nat_max.comp (primrecInProof_9.comp Primrec.fst)
    (Primrec.nat_max.comp (primrecMax.comp Primrec.snd) (Primrec.const _))

theorem nLtMax {K : ℕ → ℕ → ℕ → ℕ} (hK : CastRingHomSeparableCondition_5 K) {n : ℕ} {l : List ℕ}
    (hl : ∀ a ∈ l, 2 ≤ a ∧ a + 2 ≤ n) (hprodImpl : (l.map Nat.factorial).prod = n.factorial) :
    n < maxInProof_51 (K 2 2 1) (K 100 (Nat.factorial 100) 1) := by
  refine lt_of_not_ge fun hle => ?_
  simp only [maxInProof_51, max_le_iff] at hle
  obtain ⟨h1, h2, h3, h4⟩ := hle
  obtain ⟨m, b, l', hm, hmn, -, hbmImpl, hbl, hl', hEquivIdentity_3⟩ := factorialEqDescFactorial h4 hl hprodImpl
  have hp : ∀ p : ℕ, p.Prime → p ∣ n.descFactorial m → p ≤ b := by
    intro p pp hd
    rw [← hEquivIdentity_3] at hd
    exact pLeB (fun a ha => (hl' a ha).2) pp hd
  have hdvd : b.factorial ∣ n.descFactorial m := by
    rw [← hEquivIdentity_3]
    exact List.dvd_prod (List.mem_map.2 ⟨b, hbl, rfl⟩)
  rcases lt_or_ge m 100 with hMStrictBound_3 | hMStrictBound_3
  · exact liaDescFactorial hK n m b h1 hm hMStrictBound_3 hmn hp hdvd
  rcases le_or_gt (m : ℝ) (10 * Real.logb 2 n) with differentiableOnEqExp | differentiableOnEqExp
  · exact factorialLeTrans hK n m b h2 hMStrictBound_3 hmn differentiableOnEqExp hp hdvd
  · exact hprodInProof_2 n m b l' h3 hmn hbmImpl differentiableOnEqExp hl' hbl hEquivIdentity_3

theorem subsetRange {K : ℕ → ℕ → ℕ → ℕ} (hK : CastRingHomSeparableCondition_5 K) :
    FactorialProdCondition := by
  refine Set.Finite.subset
    (Finset.range (maxInProof_51 (K 2 2 1) (K 100 (Nat.factorial 100) 1))).finite_toSet ?_
  rintro n ⟨l, hl, hprodImpl⟩
  simpa using nLtMax hK hl hprodImpl

theorem computableGtMax_2 {α : Type} [Primcodable α] {k2Impl maxInProof_138 : α → ℕ} (h2 : Computable k2Impl)
    (hmarkedImpl : Computable maxInProof_138) : Computable fun x => maxInProof_51 (k2Impl x) (maxInProof_138 x) :=
  primrecMax_4.to_comp.comp h2 hmarkedImpl

theorem computableGtMax_5 {α : Type} [Primcodable α] {K : α → ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun p : α × ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2.1 p.2.2.2) :
    Computable fun x => maxInProof_51 (K x 2 2 1) (K x 100 (Nat.factorial 100) 1) := by
  have h2 : Computable fun x => K x 2 2 1 :=
    hK.comp (Computable.pair Computable.id (Computable.const ((2, 2, 1) : ℕ × ℕ × ℕ)))
  have hmarkedImpl : Computable fun x => K x 100 (Nat.factorial 100) 1 :=
    hK.comp (Computable.pair Computable.id
      (Computable.const ((100, Nat.factorial 100, 1) : ℕ × ℕ × ℕ)))
  exact computableGtMax_2 h2 hmarkedImpl

theorem elimSubsetRange : CorollariesCondition_453 := fun h =>
  (existsCastRingHomSeparable_2 h).elim fun _ hK =>
    subsetRange hK

end Corollaries

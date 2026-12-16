import P.MixedShimuraVarieties.MixedSiegelBounds.SubringConditionCondition

set_option autoImplicit false

namespace MixedSiegelBounds.subringInProof
open SiegelOptimalBounds

variable {k k' g g' M M' : ℕ}

theorem factorialBound (g : ℕ) : ContainsSpecialLinearImpl (g + 65536) := Nat.le_add_left _ _

theorem lamInProof_2 (h : subringInProof k g M) (l : E k' (g' + 65536) ≤ E k (g + 65536)) : subringInProof k' g' M :=
  ⟨h.1, (Nat.factorial_dvd_factorial l).trans h.2⟩

theorem mono (h : subringInProof k g M) (hk : k' ≤ k) (hg : g' ≤ g) : subringInProof k' g' M :=
  h.lamInProof_2 ((stepIffWIdentityLe k' (Nat.add_le_add_right hg _)).trans (monotoneNatOfLeSuccXBoundLe hk _))

theorem mulIdentity_10 (h : subringInProof k g M) (h0 : 0 < M') (d : M ∣ M') : subringInProof k g M' := ⟨h0, h.2.trans d⟩

theorem aDvdM (h : subringInProof k g M) {a : ℕ} (h0 : 0 < a) (l : a ≤ E k (g + 65536)) : a ∣ M :=
  (Nat.dvd_factorial h0 l).trans h.2

theorem le (h : subringInProof k g M) : E k (g + 65536) ≤ M := (Nat.self_le_factorial _).trans (Nat.le_of_dvd h.1 h.2)

theorem arithmeticAllDegreesForm_3 (h : subringInProof k g M) : ContainsSpecialLinearImpl M := ((factorialBound g).E k).mono h.le

theorem subalgebraBound_2 (h : subringInProof k g M) : g ≤ M := (cardLeMinpoly k (Nat.le_add_right _ _)).trans h.le

theorem polynomialIdentity_2 (h : subringInProof (k + 1) g M) (l : Le 98 (g + 65536) g') : subringInProof k g' M :=
  h.lamInProof_2 (addIdentity_3 k 1 _ ▸ stepIffWIdentityLe k (integralBoundEqMin (factorialBound g) (Le.add l Le.ackBound)))

theorem adjoinIdentity_2 (h : subringInProof (k + 1) g M) : subringInProof k (g + g) M :=
  h.polynomialIdentity_2 (Le.add (Le.subInProof_2 (Nat.le_add_right _ _)) (Le.subInProof_2 (Nat.le_add_right _ _)))

theorem succImpl (h : subringInProof (k + 1) g M) : subringInProof k (g + 1) M := h.polynomialIdentity_2 (Le.add (Le.subInProof_2 (Nat.le_add_right _ _)) Le.ackBound)

theorem subMembership {P : ℕ → Prop} (h : ∀ M, subringInProof k g M → P M) : SiegelModularVarieties.PrimesPminLogPminData P :=
  ⟨_, Nat.factorial_pos _, fun M h0 d => h M ⟨h0, d⟩⟩

end MixedSiegelBounds.subringInProof

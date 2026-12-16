module
public import P.GaloisPrimeEstimates.TruncatedTowers.Trunc
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
import P.GaloisPrimeEstimates.TruncatedTowers.DistLeMul

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

namespace PrimesSubmoduleZModTopData

theorem towerConstantsLeMul_2 (hR : PrimesCardCondition) : ∃ c : ℕ, ∀ (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (Lp : ℕ) (t : TowerConstantsImpl g Lp)
    (L : PrimesSubmoduleZModTopData) (G₀ e₀ ε₀ : ℝ), L.SignIdentityWittVectorCondition c sc g t G₀ e₀ ε₀ →
    ∀ (submoduleSubmoduleZMod : ∀ r k, w.NeZeroSubmoduleZModDigitsData sc.ω (L.submoduleInProof_18 k) sc.n (t.trunc r).of_applyInProof G₀ G₀ e₀ sc.τ ε₀)
      (Jm : ∀ r k, w.NeZeroSubmoduleZModDigitsData sc.ω (L.M k) sc.n (t.trunc r).of_applyInProof G₀ G₀ e₀ sc.τ ε₀),
      dist ((w.A.pl L.q₀).isUnitIffEval (g.β.toNNReal • L.spanRange_11 w (fun r => (t.trunc r).of_applyInProof) Jm))
          ((w.A.pl L.q₀).isUnitIffEval (g.β.toNNReal • L.toAffinePoint_7 w (fun r => (t.trunc r).of_applyInProof) submoduleSubmoduleZMod)) ≤
        L.n * g.β / sc.T := by
  obtain ⟨c, hc⟩ := submoduleIdentity_26 hR
  exact ⟨c, fun w sc g Lp t L G₀ e₀ ε₀ hF submoduleSubmoduleZMod Jm => L.distLeMul_13 w t hF L.factorialBound L.M submoduleSubmoduleZMod Jm
    (fun j hj => L.factorialBoundGt hj.le) (fun j hj => L.factorialBoundIdentity_2 hj.le)
    (fun k hk => (hc w sc g Lp t L G₀ e₀ ε₀ hF k hk).1)⟩

theorem towerConstantsLeMul (hR : PrimesCardCondition) : ∃ c : ℕ, ∀ (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (Lp : ℕ) (t : TowerConstantsImpl g Lp)
    (L : PrimesSubmoduleZModTopData) (G₀ e₀ ε₀ : ℝ), L.SignIdentityWittVectorCondition c sc g t G₀ e₀ ε₀ →
    ∀ (submoduleSubmoduleZMod : ∀ r k, w.NeZeroSubmoduleZModDigitsData sc.ω (L.submoduleInProof_18 k) sc.n (t.trunc r).of_applyInProof G₀ G₀ e₀ sc.τ ε₀) (γ : mixedRenamingGroup),
      (∀ k < L.n, moveVar γ (L.X k) = mvPolynomialPolynomial_2 (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * lieLeNorm L.R ω) →
      dist ((w.A.pl L.q₀).isUnitIffEval (g.β.toNNReal • (γ • L.toAffinePoint_7 w (fun r => (t.trunc r).of_applyInProof) submoduleSubmoduleZMod)))
          ((w.A.pl L.q₀).isUnitIffEval (g.β.toNNReal • L.toAffinePoint_7 w (fun r => (t.trunc r).of_applyInProof) submoduleSubmoduleZMod)) ≤
        2 * L.n * g.β / sc.T + 20 * L.n * sc.e * g.β := by
  obtain ⟨c, hc⟩ := submoduleIdentity_26 hR
  refine ⟨c, fun w sc g Lp t L G₀ e₀ ε₀ hF submoduleSubmoduleZMod γ hγ => ?_⟩
  classical
  rcases Nat.eq_zero_or_pos L.n with hn0Impl | hnpos
  · have h0 : L.toAffinePoint_7 w (fun r => (t.trunc r).of_applyInProof) submoduleSubmoduleZMod = 0 := by simp [toAffinePoint_7, hn0Impl, boxSum]
    rw [h0, valueEqZero_4]
    simp [hn0Impl]
  obtain ⟨γ₀, hLocIdentity_76, -, -, -, hLocIdentity_77⟩ := L.locIdentity_10
  let ν : w.A.M.F → w.A.X L.q₀ := fun y => (w.A.pl L.q₀).isUnitIffEval (g.β.toNNReal • y)
  have hHnpos : ∀ (h : mixedRenamingGroup) (y : w.A.M.F), ν (h • y) = h • ν y := by
    intro h y
    show (w.A.pl L.q₀).isUnitIffEval (g.β.toNNReal • h • y) = h • (w.A.pl L.q₀).isUnitIffEval (g.β.toNNReal • y)
    rw [(smul_comm h g.β.toNNReal y).symm]
    exact (w.A.placeEq L.q₀ h (g.β.toNNReal • y) 0 L2Point.o).1
  let x₀ := L.toAffinePoint_7 w (fun r => (t.trunc r).of_applyInProof) submoduleSubmoduleZMod
  let S₀ := boxSum (Finset.range L.n) fun k => (submoduleSubmoduleZMod (L.n - k) k).Y (submoduleInProof_2 (L.submoduleInProof_18 k) (L.small (L.submoduleInProof_73 0) k))
  let S₁ := boxSum (Finset.range L.n) fun k => (submoduleSubmoduleZMod (L.n - k) k).Y (submoduleInProof_2 (L.submoduleInProof_18 k) (L.small (L.submoduleInProof_73 1) k))
  let P₁ := boxSum (Finset.range L.n) fun k => (submoduleSubmoduleZMod (L.n - k) k).Y (moveVar γ₀ (moveVar γ (L.X k)))
  have hTopEqPosOfNeZero : L.small (L.submoduleInProof_73 0) = L.small (fun _ => 0) := by
    congr 1
    funext ω
    simp [submoduleInProof_73]
  have hCardIdentity_4 : γ₀ • x₀ = S₀ := by
    show γ₀ • boxSum _ _ = _
    rw [spanIdentity_2]
    refine spanIdentity _ fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    rw [(submoduleSubmoduleZMod (L.n - k) k).eqv γ₀ (L.X k) (L.unpairPairValuationIdentity hk'), hLocIdentity_76 k hk', hTopEqPosOfNeZero]
  have hP₁ : γ₀ • γ • x₀ = P₁ := by
    show γ₀ • γ • boxSum _ _ = _
    rw [spanIdentity_2, spanIdentity_2]
    refine spanIdentity _ fun k hk => ?_
    have hu := L.unpairPairValuationIdentity (Finset.mem_range.1 hk)
    rw [(submoduleSubmoduleZMod (L.n - k) k).eqv γ (L.X k) hu, (submoduleSubmoduleZMod (L.n - k) k).eqv γ₀ _ (hu.locInProof γ)]
  have iso : dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν S₀) := by
    rw [← hP₁, ← hCardIdentity_4, hHnpos γ₀ (γ • x₀), hHnpos γ₀ x₀, _root_.dist_smul]
  have finsuppSingle_53 : ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
      dist (ν (boxSum (Finset.range L.n) fun k => (submoduleSubmoduleZMod (L.n - k) k).Y (submoduleInProof_2 (L.submoduleInProof_18 k) (L.small (L.submoduleInProof_73 c') k))))
        (ν x₀) ≤ L.n * g.β / sc.T := by
    intro c' hc'
    let v : ℕ → MixedSampleSpace → ℤ := fun j => if j = L.n then lieLeNorm L.R else L.small (L.submoduleInProof_73 c') j
    have hvImpl : ∀ j < L.n, v j = L.small (L.submoduleInProof_73 c') j := fun j hj => if_neg (by omega)
    have key := L.distLeMul_13 w t hF v L.submoduleInProof_18 submoduleSubmoduleZMod submoduleSubmoduleZMod
      (fun j hj => by rw [hvImpl j hj]; exact L.submoduleGt_9 hc' hj)
      (fun j hj => by rw [hvImpl j hj]; exact L.submoduleEqSmall hc' hj)
      (fun k hk x x' h1 h2 => (hc w sc g Lp t L G₀ e₀ ε₀ hF k hk).2 c' hc' x x' h1 (by rw [hvImpl k hk] at h2; exact h2))
    rwa [spanIdentity (Finset.range L.n) fun k hk => by rw [hvImpl k (Finset.mem_range.1 hk)]] at key
  have spanUniv_33 : ∀ y : w.A.M.F, y = P₁ ∨ y = S₁ → (g.β.toNNReal • y).firstMoment = 0 := by
    rintro y (rfl | rfl) <;> rw [L2Filtration.mulIdentity_2, spanEqZero_7 _ _ fun k hk => ?_, mul_zero]
    · exact (submoduleSubmoduleZMod (L.n - k) k).mean _ ((L.unpairPairValuationIdentity (Finset.mem_range.1 hk)).locInProof γ |>.locInProof γ₀)
    · exact (submoduleSubmoduleZMod (L.n - k) k).mean _ (L.submoduleGt_9 (Or.inr rfl) (Finset.mem_range.1 hk))
  have hβ : (g.β.toNNReal : ℝ) = g.β := Real.coe_toNNReal _ g.hValuePos.le
  have hnuImpl : dist (ν P₁) (ν S₁) ≤ g.β * (20 * sc.e) := by
    have h1 := ((w.A.pl L.q₀).integralIdentityIdentity (g.β.toNNReal • P₁) (g.β.toNNReal • S₁)).1
    rw [xIdentity_3 (spanUniv_33 _ (Or.inl rfl)), xIdentity_3 (spanUniv_33 _ (Or.inr rfl)), RadialMetricAction.distIdentity, hβ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (L.distLeMul_15 w t hF hnpos submoduleSubmoduleZMod γ γ₀ hγ hLocIdentity_77) g.hValuePos.le)
  have h1 := finsuppSingle_53 1 (Or.inr rfl)
  have h0 := finsuppSingle_53 0 (Or.inl rfl)
  have hn1 : (1 : ℝ) ≤ L.n := by exact_mod_cast hnpos
  have he : 0 ≤ sc.e := sc.valuePos.le
  have hBEqMul : 0 ≤ g.β := g.hValuePos.le
  calc dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν S₀) := iso
    _ ≤ dist (ν P₁) (ν S₁) + dist (ν S₁) (ν x₀) + dist (ν x₀) (ν S₀) := dist_triangle4 _ _ _ _
    _ ≤ g.β * (20 * sc.e) + L.n * g.β / sc.T + L.n * g.β / sc.T := by
        rw [dist_comm (ν x₀) (ν S₀)]
        gcongr
    _ ≤ 2 * L.n * g.β / sc.T + 20 * L.n * sc.e * g.β := by
        have : g.β * (20 * sc.e) ≤ 20 * L.n * sc.e * g.β := by nlinarith [mul_nonneg he hBEqMul]
        have e2 : 2 * L.n * g.β / sc.T = L.n * g.β / sc.T + L.n * g.β / sc.T := by ring
        linarith

end PrimesSubmoduleZModTopData
end ZeroFreeHalfPlane

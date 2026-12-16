import P.CurvesOverFunctionFields.AutomorphismAge.SchemeSetting
import P.CurvesOverFunctionFields.AutomorphismAge.EtaleCoordinatesRing

noncomputable section

namespace Arithmetic.FunctionFieldCurves.AutomorphismAge

open Module Finset
open scoped NNReal Classical

theorem lamMemFilter : SchemeSettingCondition_2 := by
  intro hS hA hB hK L _ S G e ζ lam D β hβ
  obtain ⟨-, -, -, hfarImpl, hPar_8, -, -⟩ := hS L S
  obtain ⟨-, -, k1Impl, k2Impl, k3, k4, k5, -⟩ := hK L S G e ζ lam D
  have hn := (mem_filter.1 hβ).1
  obtain ⟨hvImpl, hfe⟩ := (hPar_8 D.primInProof β hn).2 hβ
  obtain ⟨hfnImpl, hNeInProof, hff, hγ⟩ := hfarImpl β hn hvImpl
  have hw := (hγ _ (S.topMemRangeBound.2 hfnImpl)).2 (.inr rfl)
  have hd : S.d (S.topInProof β).1 = 0 := (D.primInProof.2 _ (S.topMemRangeBound.2 hn)).2 (by
    rw [S.hTopIdentity]; exact (mem_filter.1 hβ).2)
  have hPQ : S.topInProof β ≠ S.topInProof (S.signIdentity β) := fun h => hNeInProof (S.injectiveTop h).symm
  have e1 := D.edge β hn
  have e2 := D.edge _ hfnImpl
  have oneMemPow := fun k => k1Impl k β
  have powBoundInProof := fun k => k1Impl k (S.signIdentity β)
  have oneBound := fun k => (k1Impl k (S.topInProof β)).1
  have kf : ∀ (k : ℕ), ∀ β ∈ S.topIdentity, (G.π ^ k) β ∈ S.topIdentity ∧ S.signIdentity ((G.π ^ k) β) = (G.π ^ k) (S.signIdentity β) := by
    intro k
    induction k with
    | zero => exact fun β h => ⟨h, rfl⟩
    | succ k ih =>
      intro β h
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← (ih β h).2]
      exact ⟨(k2Impl _).2.2 (ih β h).1, k3 _ (ih β h).1⟩
  rcases hP : S.topInProof β with ⟨w, P⟩
  rcases hQ : S.topInProof (S.signIdentity β) with ⟨w', Q⟩
  rw [hP] at e1 hd
  rw [hQ] at e2
  rw [hP, hQ] at hw hPQ
  obtain rfl : w' = w := hw
  have hg := (D.primInProof.1 w').2 hd
  have hB' := (hB L (S.K w') (S.X w') P Q hg fun h => hPQ (h ▸ rfl)).1
  have inj : ∀ {A B : PlaceImpl L (S.K w')}, (⟨w', A⟩ : S.endInProof) = ⟨w', B⟩ → A = B := fun h => by simpa using h
  refine ⟨fun k φ φ' h h1 h2 => ?_, fun φ h h1 => ?_⟩
  · have h' : (G.π ^ k) (S.signIdentity β) = S.signIdentity β := by rw [← (kf k β hβ).2, h]
    have p1 := (oneMemPow k).2
    have p2 := (powBoundInProof k).2
    have p3Impl := oneBound k
    rw [h] at p1
    rw [h'] at p2
    rw [p1, hP] at p3Impl
    obtain ⟨ψ, hψ⟩ := k4 k w' p3Impl.symm
    rw [hP, hψ.2.2] at p1
    rw [hQ, hψ.2.2] at p2
    have b1Impl := (hB' ψ).1 (inj p1) (inj p2)
    have a1 := e1 k φ ψ h h1 hψ
    have a2 := e2 k φ' ψ h' h2 hψ
    rw [mul_add, pow_add, ← a1, ← a2]
    linear_combination (-(aevalIdentity_12 φ β.2 * aevalIdentity_12 φ' (S.signIdentity β).2)) * b1Impl
  · have h' : G.π (S.signIdentity β) = β := by rw [← k3 β hβ, h, hff]
    have p1 := (oneMemPow 1).2
    have p2 := (powBoundInProof 1).2
    have p3Impl := oneBound 1
    rw [show (G.π ^ 1) β = S.signIdentity β from h] at p1
    rw [show (G.π ^ 1) (S.signIdentity β) = β from h'] at p2
    rw [p1, hP, hQ] at p3Impl
    obtain ⟨ψ, hψ⟩ := k4 1 w' p3Impl.symm
    rw [hP, hQ, hψ.2.2] at p1 p2
    have h2 := (k5 1 w' ψ hψ).2.1 2
    rw [(hB' ψ).2 (inj p1) (inj p2)] at    h2
    have a1 := e1 2 φ 1 (by rw [pow_two,   Equiv.Perm.mul_apply, h, h']) h1 h2
    rw [((hA L _ (S.X w')).1 P).2, mul_one] at a1
    rw [a1, ← h, (D.len β hn).2, two_mul]

end Arithmetic.FunctionFieldCurves.AutomorphismAge

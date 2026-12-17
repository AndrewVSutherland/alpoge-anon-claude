import P.CurvesOverFunctionFields.AutomorphismAge.SchemeSetting
import P.CurvesOverFunctionFields.AutomorphismAge.EtaleCoordinatesRing

noncomputable section

namespace Arithmetic.FunctionFieldCurves.AutomorphismAge

open Module Finset
open scoped NNReal Classical

theorem rangeBoundRelativeInequalityAt : LamConditionCondition_8 := by
  intro hC hM hA L Ω F _ _ _ _ _ _ t hb hg X b S M hm j G k hr β hβ φ φ' c η h1 h2 h3 h4 hc hη
  have hV := hm.toValuationAlgebraMapInjRedData
  have one : ∀ β ∈ S.rangeBound, ∀ φ, (G.π ^ k) β = β → G.PowFixesComponentVia k β.1 φ → (G.σ ^ k) (S.topInProof β).1 = (S.topInProof β).1 →
      ∀ x, M.Over x β → x.oneLeFinrank 0 (j.σ (M.par β) / M.par β) ∧
        b.1 (x.val (j.σ (M.par β) / M.par β) - algebraMap L Ω (aevalIdentity_12 φ β.2)) < 1 := by
    intro β hβ φ h1 h3 h5
    obtain ⟨p1, p2, p3Impl⟩ := hm.par β
    obtain ⟨c, c0, -, hc⟩ := p3Impl hβ
    have hNeInProof : M.par β * M.par (S.topInProof β) ≠ 0 := hc ▸ (_root_.map_ne_zero _).2 c0
    have x0 := left_ne_zero_of_mul hNeInProof
    have y0Impl := right_ne_zero_of_mul hNeInProof
    have j0Impl : j.σ (M.par β) ≠ 0 := (_root_.map_ne_zero _).2 x0
    have oneMemPow : ∀ x, M.Over x β → x.valuationIdentity (M.par β) = 0 := fun x hx => by
      have a1 := (x.valuationIdentityIff x0).1 (p1.1 x hx)
      have a2 := (x.valuationIdentityIff y0Impl).1 ((hm.par (S.topInProof β)).1.1 x (M.overIff.2 hx))
      have a3 := hC.unfoldVAdd Ω F x _ _ x0 y0Impl
      rw [hc, hC.ratFunc Ω F x c c0] at a3
      omega
    have powBoundInProof : ∀ x, M.Over x β → x.oneLeFinrank 0 (j.σ (M.par β) / M.par β) := fun x hx => by
      right
      rw [x.valuationIdentityIdentity_2 hC.unfoldVAdd j0Impl x0, oneMemPow x hx]
      obtain ⟨x, rfl⟩ := (PlaceImpl.bijectivePlace j).2 x
      rw [(hC.ratFunc_12 Ω F F j x _).1, oneMemPow x ((hr.cls β x).1 (by rwa [h1]))]
      rfl
    have v1 := (hM.coord L Ω F t hb X b S M hm.pre β).2.2.1
    have v2 := hr.v β.1 (M.par β)
    have v3 := hr.v (S.topInProof β).1 (M.par β)
    rw [h3.1] at v2
    rw [h5] at v3
    have hO : j.σ (M.par β) / M.par β ∈ M.idealMvPowerSeries β :=
      ⟨powBoundInProof, by rw [map_div₀, v2]; exact div_self_le_one _, by rw [map_div₀, v3]; exact div_self_le_one _⟩
    have r1 := hr.red β.1 β.1 (M.par β) (fun i => M.red i (M.par β)) h3.1 v1.le rfl
    rw [h3.2.1] at r1
    have ha : arithmeticActionImpl φ β.2 = β.2 := by
      have := (h3.2.2 β.2).symm.trans h1
      obtain ⟨i, P⟩ := β
      simpa using this
    have r2 := ((((hA L _ (S.X β.1)).2.2 φ φ).2.2.2.2.2.2 β.2 ha).1 _ ((hV.redIff v1.le).1 v1)).2
    rw [p2, zpow_one, r1, ← hV.redIdentity_3 (v2.trans v1).le v1] at r2
    exact fun x hx => ⟨powBoundInProof x hx, r2 ▸ (hm.value β _ hO).2 x hx⟩
  obtain ⟨x, hx⟩ := hm.hitImpl β
  obtain ⟨a1, a2⟩ := one β hβ φ h1 h3 h4.1 x hx
  obtain ⟨a3, a4Impl⟩ := one _ (S.topMemRangeBound.2 hβ) φ' h2 h4 (by rw [S.hTopIdentity]; exact h3.1) x (M.overIff.2 hx)
  have ackBound_2 := x.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 a1 a3
  rw [div_mul_div_comm, ← map_mul, hc, j.comm, ← map_div₀,
    x.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2] at ackBound_2
  rw [ackBound_2] at hη
  generalize x.val (j.σ (M.par β) / M.par β) = A at *
  generalize x.val (j.σ (M.par (S.topInProof β)) / M.par (S.topInProof β)) = A' at *
  generalize aevalIdentity_12 φ β.2 = r at *
  generalize aevalIdentity_12 φ' (S.topInProof β).2 = r' at *
  by_contra h
  have e1 : algebraMap L Ω (r * r' - η) = (A * A' - algebraMap L Ω η) -
      ((A - algebraMap L Ω r) * (A' - algebraMap L Ω r') + algebraMap L Ω r * (A' - algebraMap L Ω r') +
        algebraMap L Ω r' * (A - algebraMap L Ω r)) := by
    rw [map_sub, map_mul]
    ring
  refine (b.algebraMapEqOne (sub_ne_zero.2 h)).not_lt ?_
  rw [e1]
  refine b.1.map_sub_lt hη (b.1.map_add_lt (b.1.map_add_lt ?_ ?_) ?_) <;> rw [map_mul]
  · exact mul_lt_one_of_nonneg_of_lt_one_right a2.le zero_le a4Impl
  · exact mul_lt_one_of_nonneg_of_lt_one_right (b.algebraMapLeOne_2 _) zero_le a4Impl
  · exact mul_lt_one_of_nonneg_of_lt_one_right (b.algebraMapLeOne_2 _) zero_le a2

end Arithmetic.FunctionFieldCurves.AutomorphismAge

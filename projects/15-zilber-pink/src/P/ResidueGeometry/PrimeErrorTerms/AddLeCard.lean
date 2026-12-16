module

public import P.GaussianGeometryEstimates.Ultralimits.DistLePow
public import P.GaussianGeometryEstimates.Ultralimits.OnePointComm
import P.AbcPolynomialMethod.AllDegreesAbcConstants.NumberFieldNonneg

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits
open RadialMetricAction

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
theorem sumMembership_5 (𝒥 : ResidueGeometry.ExpSymSubmoduleValuationSubringData W n η Λ) (l : ℝ≥0) (hη : 0 < η ∧ η < 1 / 4)
    (hl : ∀ x ∈ Λ, 0 < x ∧ ResidueGeometry.hiEnd η x ≤ l) :
    SubmoduleZModSmulOnePointData (tendstoGtElimDistinct 𝒥) (∑ x ∈ Λ, ResidueGeometry.lo η x ^ 2 * ResidueGeometry.windowMass η)
      (∑ x ∈ Λ, ResidueGeometry.lo η x * ResidueGeometry.windowMass η) l :=
  CombToNNRealTheory.lamInProof_3 𝒥 l hη hl
omit [Fact p.Prime] [NeZero p] in
theorem addLeCard_6 {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} (hNeInProof : α ≠ γ)
    (a : σ × Fin n → ℝ≥0)
    (ha : SubMembershipCondition (fun j => a (α, j)) fun j => a (γ, j)) (k : ℕ) : ∃ c : ℝ,
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) (η : ℝ) (Λ : Finset ℝ)
      (𝒥 : ResidueGeometry.ExpSymSubmoduleValuationSubringData W n η Λ) (l : ℝ),
      𝒥.SubmoduleZModCondition_2 → 0 < η → η < 1 / 4 → (∀ x ∈ Λ, 0 < x ∧ ResidueGeometry.hiEnd η x ≤ l) →
      2 * k + 8 ≤ p →
      ArithmeticCondition_5 (tendstoGtElimDistinct 𝒥) (∑ x ∈ Λ, ResidueGeometry.lo η x ^ 2 * ResidueGeometry.windowMass η) α γ a k
        (η * (n * ∑ x ∈ Λ, ResidueGeometry.lo η x ^ 2 * ResidueGeometry.windowMass η) +
          c * (Λ.card + 1) ^ 2 * l ^ 2 / p) := open CombToNNRealTheory in by
  obtain ⟨b, c, hc, hb, hm, hs⟩ := cardBoundIdentity_3 hNeInProof ha
  refine ⟨2 * n * k * (2 + 2 * n + n * (∑ q, a q : ℝ)), ?_⟩
  intro p _ _ W η Λ 𝒥 l hK hη existsCongr hl hk E N β χ s hE hN hβ hSDistinct
  have hlev : ∀ x m, subMembership (fun j => cardBound η Λ a (α, x, j)) (m + 1) ≤
      subMembership (fun j => cardBound η Λ a (γ, x, j)) m := fun x m => by
    simp only [subMembershipIdentity_5]
    exact mul_le_mul_of_nonneg_right (ha m).2.2 (by positivity)
  have key v : 𝒥.comb (Function.update E α fun ω => E α ω + N v * E γ ω) (cardBound η Λ a) =
      𝒥.comb (aevalNeIdeal E α γ (zMod_32 (N v))) (cardBound η Λ a) := by
    obtain ⟨χ', h'⟩ := zModIdentity_34 (N v)
    simpa using combIdentity_3 hE hNeInProof 𝒥 isUnit_one h' hlev
  obtain ⟨χ', h'⟩ := exists_liftImpl hSDistinct
  set T := Finset.univ.map ⟨fun v => zMod_32 (N v), hN⟩
  have hT : T.card = k := by simp [T]
  have MatrixEncardCondition := sumEqCard 𝒥 hE hNeInProof hK hη existsCongr hl
    (fun x m => by simp only [completionIdentity, subMembershipIdentity_5, hb, sub_self]) hc (hs η Λ) (T := T) (hT ▸ hk) s
  simp only [hT] at MatrixEncardCondition
  have := numberFieldNonneg (n := n) (k := k) (p := p) (by positivity : (0 : ℝ) ≤ ∑ q, (a q : ℝ))
    (cardNonneg hη existsCongr hl) ((sumBound_29 T _ s).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun t _ =>
      combLeCard 𝒥 (zModInfty hE hNeInProof t) hη existsCongr hl a).trans_eq (by rw [nsmul_eq_mul, hT])))
  have hcnImpl : ∑ j, (c j : ℝ) ≤ n :=
    (Finset.sum_le_card_nsmul _ _ 1 fun j _ => by exact_mod_cast hc j).trans_eq (by simp)
  have := mul_le_mul_of_nonneg_right hcnImpl (mul_nonneg hη.le
    (Finset.sum_nonneg (s := Λ) fun x _ =>
      mul_nonneg (sq_nonneg (ResidueGeometry.lo η x)) (valueNonneg_31 hη existsCongr)))
  simp only [expEqPolynomialIdentity, key]
  refine le_of_le_of_eq ?_ (congrArg₂ RadialMetricAction.conePairing (evalIdentityEqUniv hN
    (fun t => 𝒥.comb (aevalNeIdeal E α γ t) (cardBound η Λ a)) s) (combIdentity_3 hE hNeInProof 𝒥 hβ h' hlev)).symm
  rw [combIdentity_4 𝒥 hE, hm]
  linarith
end ArithmeticProofFramework.Ultralimits

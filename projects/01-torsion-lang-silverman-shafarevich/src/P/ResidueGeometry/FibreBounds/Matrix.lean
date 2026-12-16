import P.ResidueGeometry.FibreBounds.ArithmeticAllDegreesFormCondition5

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm

namespace PrimeNeZeroCondition_22

variable {p : ℕ} [Fact p.Prime]

theorem matrixTop {A σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (s : WittVectorSubfieldCarrier p) {M : Matrix σ A (WittVectorSubfieldCarrier p)} (hM : OrthonormalCondition M) :
    OrthonormalCondition (matrixInProof_83 top bot s M) := by
  have hsep : ∀ β β', bot β' ≠ top β := fun β β' h => Sum.inl_ne_inr (hinj h.symm)
  unfold OrthonormalCondition at hM ⊢
  rw [Fintype.linearIndependent_iff] at hM ⊢
  intro g hg
  set s₀ := s.coeff 0
  set g' : σ → ResidueGeometry.PrimeFieldClosure p := fun γ => g γ + ∑ β, if bot β = γ then g (top β) * s₀ else 0 with hg'
  have key : ∑ γ, g' γ • (fun l => (M γ l).coeff 0) = 0 := by
    rw [← hg]
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matrixInProof_83, hg']
    simp only [← WittVector.constantCoeff_apply, map_add, map_sum, apply_ite WittVector.constantCoeff, map_mul,
      map_zero]
    simp only [WittVector.constantCoeff_apply, add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
      mul_ite, ite_mul, mul_zero, zero_mul]
    congr 1
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [s₀]
    ring
  have h0 := hM g' key
  have htop : ∀ β, g (top β) = 0 := fun β => by
    have := h0 (top β)
    simpa [hg', hsep β] using this
  intro γ
  have := h0 γ
  simpa [hg', htop] using this

def matrixInProof_539 {A σ B : Type} [DecidableEq σ] (top bot : B → σ) (t : WittVectorSubfieldCarrier p) (w : Matrix σ A (WittVectorSubfieldCarrier p))
    (S : Finset B) : Matrix σ A (WittVectorSubfieldCarrier p) :=
  fun α l => w α l + ∑ β ∈ S, if top β = α then t * w (bot β) l else 0

theorem matrixIdentity_530 {A σ B : Type} [DecidableEq σ] (top bot : B → σ) (t : WittVectorSubfieldCarrier p) (w : Matrix σ A (WittVectorSubfieldCarrier p))
    (S : Finset B) : matrixInProof_539 top bot t w S = matrixInProof_83 (fun β : S => top β) (fun β : S => bot β) t w := by
  ext α l
  simp only [matrixInProof_539, matrixInProof_83]
  rw [Finset.sum_coe_sort S (fun β => if top β = α then t * w (bot β) l else 0)]

theorem matrixTop_2 {A σ B : Type} [Fintype σ] [DecidableEq σ] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (t : WittVectorSubfieldCarrier p) {w : Matrix σ A (WittVectorSubfieldCarrier p)} (hw : OrthonormalCondition w)
    (S : Finset B) : OrthonormalCondition (matrixInProof_539 top bot t w S) := by
  rw [matrixIdentity_530]
  refine matrixTop ?_ t hw
  have h : (Sum.elim (fun β : S => top β) fun β : S => bot β) = Sum.elim top bot ∘ Sum.map Subtype.val Subtype.val := by
    funext x
    rcases x with x | x <;> rfl
  rw [h]
  exact hinj.comp (Function.Injective.sumMap Subtype.val_injective Subtype.val_injective)

theorem matrixIdentity_618 {A σ B : Type} [DecidableEq σ] [DecidableEq B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (t : WittVectorSubfieldCarrier p) (w : Matrix σ A (WittVectorSubfieldCarrier p)) {S : Finset B} {β : B}
    (hβ : β ∉ S) : matrixInProof_539 top bot t w (insert β S) =
      (matrixInProof_539 top bot t w S).updateRow (top β)
        (matrixInProof_539 top bot t w S (top β) + ((p : WittVectorSubfieldCarrier p) ^ 0 * t) • matrixInProof_539 top bot t w S (bot β)) := by
  have hsep : ∀ β', top β' ≠ bot β := fun β' h => Sum.inl_ne_inr (hinj h)
  funext α l
  simp only [matrixInProof_539, Matrix.updateRow_apply, Finset.sum_insert hβ, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    pow_zero, one_mul]
  by_cases hα : α = top β
  · subst hα
    simp only [↓reduceIte, hsep, Finset.sum_const_zero, add_zero]
    ring
  · simp only [hα, (Ne.symm hα : top β ≠ α), ↓reduceIte, zero_add]

theorem matrixIdentity_535 [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ξ : SubmoduleZModCarrier W n}
    {κ : ℝ} {ζ : BotStepLinesCases W n} (hR : BaseSubmoduleZModBotData ζ ξ κ) {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    [DecidableEq σ] [Fintype B] (Z : A → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (top bot : B → σ) (t : WittVectorSubfieldCarrier p)
    (b : σ × Fin n → ℝ≥0) (hZImpl : IsUniformLocal (fun ω α => Z α ω)) (hw : OrthonormalCondition w)
    (hinj : Function.Injective (Sum.elim top bot)) (hb : ∀ β j, b (top β, j) = b (bot β, j)) :
    ξ Z (matrixInProof_83 top bot t w) b = ξ Z w b := by
  classical
  have key : ∀ S : Finset B, ξ Z (matrixInProof_539 top bot t w S) b = ξ Z w b := by
    intro S
    induction S using Finset.induction_on with
    | empty => congr 1; ext α l; simp [matrixInProof_539]
    | insert β S hβ ih =>
      have hNeInProof : top β ≠ bot β := fun h => Sum.inl_ne_inr (hinj h)
      rw [matrixIdentity_618 hinj t w hβ, hR.mvPolynomialDvdAeval Z _ b (top β) (bot β) 0 t hNeInProof hZImpl (matrixTop_2 hinj t hw S)
        (fun m => by simp only [add_zero, hb]; exact le_rfl), ih]
  have hu : matrixInProof_83 top bot t w = matrixInProof_539 top bot t w Finset.univ := by
    ext α l
    simp only [matrixInProof_83, matrixInProof_539]
  rw [hu]
  exact key _

end PrimeNeZeroCondition_22

theorem topBot_13 : PrimeNeZeroCondition_22 := by
  intro p _ _ W n ξ κ ζ hR A σ B _ _ _ _ _ Z w top bot k N s a b hZImpl hw hinj hb
  have hsh : ∀ t, ξ Z (matrixInProof_83 top bot t w) b = ξ Z w b := fun t =>
    PrimeNeZeroCondition_22.matrixIdentity_535 hR Z w top bot t b hZImpl hw hinj hb
  have hm : topBot_3 κ top bot b = 0 := by
    unfold topBot_3
    refine Finset.sum_eq_zero fun β _ => ?_
    simp only [hb, sub_self]
  refine ⟨ResidueGeometry.CosSinDistCondition.submonoidEndValuationBound _, ?_, ?_, ?_⟩
  · rw [BinaryForms.submonoidEnd.zIdentity_3, hsh]
  · exact Eventually.of_forall fun t => by rw [BinaryForms.submonoidEnd.zIdentity_3, hsh]
  · simp only [hsh, hm, BinaryForms.submonoidEnd.matrixIdentity_50, BinaryForms.submonoidEnd.ringHomEqSupport, BinaryForms.submonoidEnd.matrixEqZero_9, ENNReal.toReal_zero, sub_zero, le_refl]

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds

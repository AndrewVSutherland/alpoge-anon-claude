import P.ResidueGeometry.FibreBounds.ArithmeticAllDegreesFormCondition3

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm

namespace PrimeNeZeroCondition_65

variable {p : ℕ} [Fact p.Prime]

def matrixInProof_559 {A : Type} (a b c d : WittVectorSubfieldCarrier p) (w : Matrix Bool A (WittVectorSubfieldCarrier p)) : Matrix Bool A (WittVectorSubfieldCarrier p) :=
  fun α l => if α then c * w false l + d * w true l else a * w false l + b * w true l

theorem matrixIdentity_767 {A : Type} (t : WittVectorSubfieldCarrier p) (w : Matrix Bool A (WittVectorSubfieldCarrier p)) :
    matrixInProof_190 t w = matrixInProof_559 1 t 0 1 w := by
  funext α l
  cases α <;> simp [matrixInProof_190, matrixInProof_83, matrixInProof_559]

theorem matrixInProof_550 {A : Type} {w : Matrix Bool A (WittVectorSubfieldCarrier p)} (hw : OrthonormalCondition w) {a b c d : WittVectorSubfieldCarrier p}
    (h : IsUnit (a * d - b * c)) : OrthonormalCondition (matrixInProof_559 a b c d w) := by
  have h0 : a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0 ≠ 0 := by
    have := (h.map (WittVector.constantCoeff (p := p) (R := ResidueGeometry.PrimeFieldClosure p))).ne_zero
    simpa [map_sub, map_mul] using this
  unfold OrthonormalCondition at hw ⊢
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have key := hw (fun α => if α then g true * d.coeff 0 + g false * b.coeff 0
      else g true * c.coeff 0 + g false * a.coeff 0) (by
    funext l
    have := congr_fun hg l
    simp only [Fintype.sum_bool, matrixInProof_559, WittVector.add_coeff_zero, WittVector.mul_coeff_zero, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ite_true, Bool.false_eq_true, ite_false] at this ⊢
    linear_combination this)
  have k1Impl := key true
  have k2Impl := key false
  simp only [ite_true, Bool.false_eq_true, ite_false] at k1Impl k2Impl
  intro α
  cases α
  · have e : g false * (a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0) = 0 := by
      linear_combination d.coeff 0 * k2Impl - c.coeff 0 * k1Impl
    exact (mul_eq_zero.mp e).resolve_right h0
  · have e : g true * (a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0) = 0 := by
      linear_combination a.coeff 0 * k1Impl - b.coeff 0 * k2Impl
    exact (mul_eq_zero.mp e).resolve_right h0

variable {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ζ : BotStepLinesCases W n} {ξ : SubmoduleZModCarrier W n} {κ : ℝ}
  {A : Type} [Fintype A] [DecidableEq A] {Z : A → MixedSampleSpace → ZMod (p ^ n)}

theorem hMPowZeroEq (hξ : BaseSubmoduleZModBotData ζ ξ κ) (hZImpl : IsUniformLocal (fun ω α => Z α ω)) {M M' : Matrix Bool A (WittVectorSubfieldCarrier p)}
    (hM : OrthonormalCondition M) (a : Bool × Fin n → ℝ≥0) (α γ : Bool) (χ : WittVectorSubfieldCarrier p) (hαγ : α ≠ γ)
    (hlev : ∀ m, subMembership (fun i => a (α, i)) m ≤ subMembership (fun i => a (γ, i)) m)
    (hM' : M' = M.updateRow α (M α + χ • M γ)) : ξ Z M a = ξ Z M' a := by
  subst hM'
  have := hξ.mvPolynomialDvdAeval Z M a α γ 0 χ hαγ hZImpl hM (fun m => by simpa using hlev m)
  simpa only [pow_zero, one_mul] using this.symm

theorem hMUnitEq (hξ : BaseSubmoduleZModBotData ζ ξ κ) (hZImpl : IsUniformLocal (fun ω α => Z α ω)) {M M' : Matrix Bool A (WittVectorSubfieldCarrier p)}
    (hM : OrthonormalCondition M) (a : Bool × Fin n → ℝ≥0) (u : Bool → WittVectorSubfieldCarrier p) (hu : ∀ α, IsUnit (u α))
    (hM' : M' = Matrix.of fun α l => u α * M α l) : ξ Z M' a = ξ Z M a := by
  subst hM'
  exact hξ.unit Z M a u hZImpl hM hu

theorem subMembershipBound_6 (j : Fin n) (m : ℕ) :
    subMembership (fun i => arithmeticAllDegreesForm_4 j (true, i)) m ≤ subMembership (fun i => arithmeticAllDegreesForm_4 j (false, i)) m := by
  have hr : subMembership (fun i => arithmeticAllDegreesForm_4 j (false, i)) m = if m ≤ (j : ℕ) then 1 else 0 := by
    unfold subMembership arithmeticAllDegreesForm_4
    rw [Fintype.sum_eq_single j (fun i hi => by simp [hi])]
    simp
  rw [hr]
  unfold subMembership arithmeticAllDegreesForm_4
  by_cases hj : (j : ℕ) = 0
  · rw [Finset.sum_eq_zero (fun i _ => by simp; omega)]
    exact zero_le
  · rw [Fintype.sum_eq_single (⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ : Fin n) (fun i hi => ?_)]
    · simp only
      split_ifs <;> first | rfl | exact zero_le | omega
    · have : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp; omega))
      simp [this]

theorem matrixIdentity_803 (hξ : BaseSubmoduleZModBotData ζ ξ κ) (hZImpl : IsUniformLocal (fun ω α => Z α ω)) {w : Matrix Bool A (WittVectorSubfieldCarrier p)}
    (hw : OrthonormalCondition w) (j : Fin n) {N N' : WittVectorSubfieldCarrier p} (h : IsUnit (N' - N)) :
    ξ Z (matrixInProof_190 N w) (arithmeticAllDegreesForm_4 j) = ξ Z (matrixInProof_559 1 N 1 N' w) (arithmeticAllDegreesForm_4 j) := by
  set χ : WittVectorSubfieldCarrier p := ↑h.unit⁻¹
  have hχ : χ * (N' - N) = 1 := h.val_inv_mul
  have hIsUnitEqUnit : IsUnit χ := h.unit⁻¹.isUnit
  rw [matrixIdentity_767]
  calc ξ Z (matrixInProof_559 1 N 0 1 w) (arithmeticAllDegreesForm_4 j) = ξ Z (matrixInProof_559 1 N χ (χ * N') w) (arithmeticAllDegreesForm_4 j) :=
        hMPowZeroEq (M := matrixInProof_559 1 N 0 1 w) hξ hZImpl (matrixInProof_550 hw (by simp)) _ true false χ (by decide)
          (subMembershipBound_6 j) (by
            funext α l
            cases α
            · simp [matrixInProof_559, Matrix.updateRow_apply]
            · simp [matrixInProof_559, Matrix.updateRow_apply]
              linear_combination (w true l) * hχ)
    _ = ξ Z (matrixInProof_559 1 N 1 N' w) (arithmeticAllDegreesForm_4 j) :=
        hMUnitEq (M := matrixInProof_559 1 N 1 N' w) hξ hZImpl (matrixInProof_550 hw (by convert h using 1; ring)) _ (fun α => if α then χ else 1)
          (fun α => by cases α <;> simp [hIsUnitEqUnit])
          (by
            funext α l
            cases α
            · simp [matrixInProof_559]
            · simp [matrixInProof_559]
              ring)

theorem matrixIdentity_536 (hξ : BaseSubmoduleZModBotData ζ ξ κ) (hZImpl : IsUniformLocal (fun ω α => Z α ω)) {w : Matrix Bool A (WittVectorSubfieldCarrier p)}
    {N N' : WittVectorSubfieldCarrier p} (hM : OrthonormalCondition (matrixInProof_559 1 N 1 N' w)) (a : Bool × Fin n → ℝ≥0) :
    ξ Z (matrixInProof_559 1 N' 1 N w) a = ξ Z (matrixInProof_559 1 N 1 N' w) fun q => a (!q.1, q.2) := by
  have e := hξ.sub Z (matrixInProof_559 1 N 1 N' w) ⟨(! ·), Bool.not_injective⟩ (fun q => a (!q.1, q.2)) hZImpl hM
    (fun q hq => absurd ⟨!q.1, by simp⟩ hq)
  rw [e]
  have hsub : (matrixInProof_559 1 N 1 N' w).submatrix (⟨(! ·), Bool.not_injective⟩ : Bool ↪ Bool) id = matrixInProof_559 1 N' 1 N w := by
    funext α l
    cases α <;> simp [matrixInProof_559]
  rw [hsub]
  congr 1
  funext q
  simp

theorem addIdentity_396 (j : Fin n) :
    (arithmeticAllDegreesForm_4 j + fun q => arithmeticAllDegreesForm_4 j (!q.1, q.2)) = arithmeticAllDegreesForm_10 j := by
  funext q
  rcases q with ⟨α, i⟩
  cases α <;> simp [arithmeticAllDegreesForm_4, arithmeticAllDegreesForm_10, add_comm]

theorem matrixIdentity_679 (hξ : BaseSubmoduleZModBotData ζ ξ κ) (hZImpl : IsUniformLocal (fun ω α => Z α ω)) {w : Matrix Bool A (WittVectorSubfieldCarrier p)}
    (hw : OrthonormalCondition w) (j : Fin n) {N N' : WittVectorSubfieldCarrier p} (h : IsUnit (N' - N)) (s : WittVectorSubfieldCarrier p) :
    ξ Z (matrixInProof_559 1 N 1 N' w) (arithmeticAllDegreesForm_10 j) = ξ Z (matrixInProof_190 s w) (arithmeticAllDegreesForm_10 j) := by
  rw [matrixIdentity_767]
  calc ξ Z (matrixInProof_559 1 N 1 N' w) (arithmeticAllDegreesForm_10 j) = ξ Z (matrixInProof_559 1 N 0 (N' - N) w) (arithmeticAllDegreesForm_10 j) :=
        hMPowZeroEq (M := matrixInProof_559 1 N 1 N' w) hξ hZImpl (matrixInProof_550 hw (by convert h using 1; ring)) _ true
          false (-1) (by decide) (fun _ => le_rfl) (by
            funext α l
            cases α
            · simp [matrixInProof_559, Matrix.updateRow_apply]
            · simp [matrixInProof_559, Matrix.updateRow_apply]
              ring)
    _ = ξ Z (matrixInProof_559 1 N 0 1 w) (arithmeticAllDegreesForm_10 j) :=
        hMUnitEq (M := matrixInProof_559 1 N 0 1 w) hξ hZImpl (matrixInProof_550 hw (by simp)) _
          (fun α => if α then N' - N else 1) (fun α => by cases α <;> simp [h]) (by
            funext α l
            cases α
            · simp [matrixInProof_559]
            · simp [matrixInProof_559])
    _ = ξ Z (matrixInProof_559 1 s 0 1 w) (arithmeticAllDegreesForm_10 j) :=
        hMPowZeroEq (M := matrixInProof_559 1 N 0 1 w) hξ hZImpl (matrixInProof_550 hw (by simp)) _ false true (s - N)
          (by decide) (fun _ => le_rfl) (by
            funext α l
            cases α
            · simp [matrixInProof_559, Matrix.updateRow_apply]
              ring
            · simp [matrixInProof_559, Matrix.updateRow_apply])

end PrimeNeZeroCondition_65

open PrimeNeZeroCondition_65 in
theorem isUnitNeg : PrimeNeZeroCondition_65 := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z w j N N' s hZImpl hw h
  have h' : IsUnit (N' - N) := by simpa using h.neg
  have hM : OrthonormalCondition (matrixInProof_559 1 N 1 N' w) := matrixInProof_550 hw (by convert h' using 1; ring)
  rw [matrixIdentity_803 hξ hZImpl hw j h', matrixIdentity_803 hξ hZImpl hw j h, matrixIdentity_536 hξ hZImpl hM, ← hξ.add Z _ _ _ hZImpl hM,
    addIdentity_396, matrixIdentity_679 hξ hZImpl hw j h' s]

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds

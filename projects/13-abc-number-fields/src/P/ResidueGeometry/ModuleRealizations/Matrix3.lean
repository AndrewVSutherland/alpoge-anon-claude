import P.ResidueGeometry.ModuleRealizations.ExtIff

section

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
    simp only [Fintype.sum_bool, matrixInProof_559, WittVector.add_coeff_zero, WittVector.mul_coeff_zero,
        Finset.sum_apply,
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

theorem hMPowZeroEq (hξ : BaseSubmoduleZModBotData ζ ξ κ) (hZImpl : IsUniformLocal (fun ω α => Z α ω))
    {M M' : Matrix Bool A (WittVectorSubfieldCarrier p)}
    (hM : OrthonormalCondition M) (a : Bool × Fin n → ℝ≥0) (α γ : Bool) (χ : WittVectorSubfieldCarrier p) (hαγ : α ≠ γ)
    (hlev : ∀ m, subMembership (fun i => a (α, i)) m ≤ subMembership (fun i => a (γ, i)) m)
    (hM' : M' = M.updateRow α (M α + χ • M γ)) : ξ Z M a = ξ Z M' a := by
  subst hM'
  have := hξ.mvPolynomialDvdAeval Z M a α γ 0 χ hαγ hZImpl hM (fun m => by simpa using hlev m)
  simpa only [pow_zero, one_mul] using this.symm

theorem hMUnitEq (hξ : BaseSubmoduleZModBotData ζ ξ κ) (hZImpl : IsUniformLocal (fun ω α => Z α ω))
    {M M' : Matrix Bool A (WittVectorSubfieldCarrier p)}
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

theorem matrixIdentity_803 (hξ : BaseSubmoduleZModBotData ζ ξ κ) (hZImpl : IsUniformLocal (fun ω α => Z α ω))
    {w : Matrix Bool A (WittVectorSubfieldCarrier p)}
    (hw : OrthonormalCondition w) (j : Fin n) {N N' : WittVectorSubfieldCarrier p} (h : IsUnit (N' - N)) :
    ξ Z (matrixInProof_190 N w) (arithmeticAllDegreesForm_4 j) = ξ Z (matrixInProof_559 1 N 1 N' w) (arithmeticAllDegreesForm_4 j) := by
  set χ : WittVectorSubfieldCarrier p := ↑h.unit⁻¹
  have hχ : χ * (N' - N) = 1 := h.val_inv_mul
  have hIsUnitEqUnit : IsUnit χ := h.unit⁻¹.isUnit
  rw [matrixIdentity_767]
  calc ξ Z (matrixInProof_559 1 N 0 1 w) (arithmeticAllDegreesForm_4 j) = ξ Z (matrixInProof_559 1 N χ (χ * N') w) (arithmeticAllDegreesForm_4 j) :=
        hMPowZeroEq (M := matrixInProof_559 1 N 0 1 w) hξ hZImpl (matrixInProof_550 hw (by simp)) _ true false χ
            (by decide)
          (subMembershipBound_6 j) (by
            funext α l
            cases α
            · simp [matrixInProof_559, Matrix.updateRow_apply]
            · simp [matrixInProof_559, Matrix.updateRow_apply]
              linear_combination (w true l) * hχ)
    _ = ξ Z (matrixInProof_559 1 N 1 N' w) (arithmeticAllDegreesForm_4 j) :=
        hMUnitEq (M := matrixInProof_559 1 N 1 N' w) hξ hZImpl
            (matrixInProof_550 hw (by convert h using 1; ring)) _ (fun α => if α then χ else 1)
          (fun α => by cases α <;> simp [hIsUnitEqUnit])
          (by
            funext α l
            cases α
            · simp [matrixInProof_559]
            · simp [matrixInProof_559]
              ring)

theorem matrixIdentity_536 (hξ : BaseSubmoduleZModBotData ζ ξ κ) (hZImpl : IsUniformLocal (fun ω α => Z α ω))
    {w : Matrix Bool A (WittVectorSubfieldCarrier p)}
    {N N' : WittVectorSubfieldCarrier p} (hM : OrthonormalCondition (matrixInProof_559 1 N 1 N' w)) (a : Bool × Fin n → ℝ≥0) :
    ξ Z (matrixInProof_559 1 N' 1 N w) a = ξ Z (matrixInProof_559 1 N 1 N' w) fun q => a (!q.1, q.2) := by
  have e := hξ.sub Z (matrixInProof_559 1 N 1 N' w) ⟨(! ·), Bool.not_injective⟩
      (fun q => a (!q.1, q.2)) hZImpl hM
    (fun q hq => absurd ⟨!q.1, by simp⟩ hq)
  rw [e]
  have hsub : (matrixInProof_559 1 N 1 N' w).submatrix (⟨(! ·), Bool.not_injective⟩ : Bool ↪ Bool) id =
      matrixInProof_559 1 N' 1 N w := by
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

theorem matrixIdentity_679 (hξ : BaseSubmoduleZModBotData ζ ξ κ) (hZImpl : IsUniformLocal (fun ω α => Z α ω))
    {w : Matrix Bool A (WittVectorSubfieldCarrier p)}
    (hw : OrthonormalCondition w) (j : Fin n) {N N' : WittVectorSubfieldCarrier p} (h : IsUnit (N' - N)) (s : WittVectorSubfieldCarrier p) :
    ξ Z (matrixInProof_559 1 N 1 N' w) (arithmeticAllDegreesForm_10 j) = ξ Z (matrixInProof_190 s w) (arithmeticAllDegreesForm_10 j) := by
  rw [matrixIdentity_767]
  calc ξ Z (matrixInProof_559 1 N 1 N' w) (arithmeticAllDegreesForm_10 j) = ξ Z (matrixInProof_559 1 N 0 (N' - N) w) (arithmeticAllDegreesForm_10 j) :=
        hMPowZeroEq (M := matrixInProof_559 1 N 1 N' w) hξ hZImpl
            (matrixInProof_550 hw (by convert h using 1; ring)) _ true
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
        hMPowZeroEq (M := matrixInProof_559 1 N 0 1 w) hξ hZImpl
            (matrixInProof_550 hw (by simp)) _ false true (s - N)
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
  rw [matrixIdentity_803 hξ hZImpl hw j h', matrixIdentity_803 hξ hZImpl hw j h, matrixIdentity_536 hξ hZImpl hM,
      ← hξ.add Z _ _ _ hZImpl hM,
    addIdentity_396, matrixIdentity_679 hξ hZImpl hw j h' s]

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm

private theorem evalIdentityCons {p : ℕ} [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) {k : ℕ}
    {N : Fin (k + 2) → OnePoint (AlgebraicClosure (ZMod p))} (hN : Function.Injective N)
    (a b : W.M.F)
    (s : OnePoint (AlgebraicClosure (ZMod p))) :
    evalIdentity_7 p N (Fin.cons a (Fin.cons b 0) : Fin (k + 2) → W.M.F) s = a ⊞₂ b := by
  classical
  have h01Impl : N 0 ≠ N 1 := hN.ne (by simp)
  unfold evalIdentity_7
  refine (ResidueGeometry.offRangeConditionEq p _ s (N := {N 0, N 1}) ?_ ?_).trans ?_
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro w hw hw'
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw'
    rw [hN.extend_apply]
    refine Fin.cases (fun h => absurd rfl h.1) (fun i h => ?_) v hw'
    exact Fin.cases (fun h' => absurd rfl h'.2) (fun j _ => rfl) i h
  · refine (ResidueGeometry.injInjectiveEq p _ s h01Impl).trans ?_
    rw [hN.extend_apply, hN.extend_apply]
    rfl

private theorem distBound_164 {p : ℕ} [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) {k : ℕ}
    {N : Fin k → OnePoint (AlgebraicClosure (ZMod p))} (hN : Function.Injective N)
    (z z' : Fin k → W.M.F)
    (s : OnePoint (AlgebraicClosure (ZMod p))) :
    dist (evalIdentity_7 p N z s) (evalIdentity_7 p N z' s) ≤ ∑ v, dist (z v) (z' v) := by
  classical
  unfold evalIdentity_7
  refine (ResidueGeometry.distBound_8 p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hN.injOn]
  simp only [hN.extend_apply]

theorem injectiveZMod_4 : PrimeNeZeroCondition_70 := by
  intro p _ _ W k N u s hN
  have hK : Function.Injective (fun v => onePointAlgebraicClosure (N v : ZMod p)) := fun v w h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  set u' : Fin (k + 2) → W.M.F := Fin.cons (u 0) (Fin.cons (u 1) 0)
  have pairInProof_27 := evalIdentityCons W hK (u 0) (u 1) (onePointSubfield_2 s)
  calc dist (evalIdentity_7 p (fun v => onePointAlgebraicClosure (N v : ZMod p)) u (onePointSubfield_2 s)) (u 0 ⊞₂ u 1)
      = dist (evalIdentity_7 p (fun v => onePointAlgebraicClosure (N v : ZMod p)) u (onePointSubfield_2 s))
          (evalIdentity_7 p (fun v => onePointAlgebraicClosure (N v : ZMod p)) u' (onePointSubfield_2 s)) := by rw [pairInProof_27]
    _ ≤ ∑ v, dist (u v) (u' v) := distBound_164 W hK u u' _
    _ = ∑ v : Fin k, RadialMetricAction.radius (u v.succ.succ) := by
      simp [Fin.sum_univ_succ, u', RadialMetricAction.radius]

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm

namespace ArithmeticAllDegreesFormCondition_69

variable {p : ℕ} [Fact p.Prime] {A : Type}

theorem matrixEqCoeff_8 (t : WittVectorSubfieldCarrier p) (w : Matrix Bool A (WittVectorSubfieldCarrier p)) (α : Bool) (l : A) :
    (matrixInProof_190 t w α l).coeff 0 =
      (w α l).coeff 0 + if α = false then t.coeff 0 * (w true l).coeff 0 else 0 := by
  cases α <;> simp [matrixInProof_190, matrixInProof_83, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]

theorem matrixInProof_297 (t : WittVectorSubfieldCarrier p) {w : Matrix Bool A (WittVectorSubfieldCarrier p)} (hw : OrthonormalCondition w) :
    OrthonormalCondition (matrixInProof_190 t w) := by
  unfold OrthonormalCondition at *
  rw [Fintype.linearIndependent_iff] at *
  intro g hg
  have key := hw (fun α => if α then g true + g false * t.coeff 0 else g false) (by
    rw [Fintype.sum_bool] at hg ⊢
    funext l
    have e := congrFun hg l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        matrixEqCoeff_8] at e ⊢
    simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero] at e ⊢
    linear_combination e)
  have h0 : g false = 0 := by simpa using key false
  have h1 : g true = 0 := by simpa [h0] using key true
  intro i
  cases i <;> assumption

theorem isUnitInProof_20 {a b : ℤ} (h : (a : ZMod p) ≠ (b : ZMod p)) :
    IsUnit ((a : WittVectorSubfieldCarrier p) - (b : WittVectorSubfieldCarrier p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_sub, map_intCast, map_intCast]
  intro e
  apply h
  have e' : algebraMap (ZMod p) (ResidueGeometry.PrimeFieldClosure p) (a : ZMod p) =
      algebraMap (ZMod p) (ResidueGeometry.PrimeFieldClosure p) (b : ZMod p) := by
    simpa [sub_eq_zero] using e
  exact (algebraMap (ZMod p) (ResidueGeometry.PrimeFieldClosure p)).injective e'

end ArithmeticAllDegreesFormCondition_69

open ArithmeticAllDegreesFormCondition_69

theorem hunitDist : ArithmeticAllDegreesFormCondition_69 := by
  intro sigmaInProof_5 fderivInProof_19 hclosedInProof_3 argumentInProof_14 hunitInProof_11 p _ _ W n ζ ξ κ _ _ _ _ hSubMemIdeal extInProof_5 A _ _ Z w j k N c s hZImpl hw
      hinj hunit
    hc0 hc1 hcle
  show dist (evalIdentity_7 p (fun v => onePointAlgebraicClosure (N v : ZMod p))
      (fun v => c v • ξ Z (matrixInProof_190 (N v : WittVectorSubfieldCarrier p) w) (arithmeticAllDegreesForm_4 j))
      (onePointSubfield_2 s)) ((∑ v, c v) • ξ Z (matrixInProof_190 s w) (arithmeticAllDegreesForm_4 j)) ≤ √(2 * κ)
  have hframe : ∀ t : WittVectorSubfieldCarrier p, OrthonormalCondition (matrixInProof_190 t w) := fun t => matrixInProof_297 t hw
  have sqrtLog_7 : ∀ v, radius (ξ Z (matrixInProof_190 (N v : WittVectorSubfieldCarrier p) w) (arithmeticAllDegreesForm_4 j)) =
      radius (ξ Z (matrixInProof_190 s w) (arithmeticAllDegreesForm_4 j)) := by
    intro v
    have h1 := (fderivInProof_19 p W n ζ ξ κ hSubMemIdeal Z (matrixInProof_190 (N v : WittVectorSubfieldCarrier p) w) j hZImpl (hframe _)).1
    have h2 := (fderivInProof_19 p W n ζ ξ κ hSubMemIdeal Z (matrixInProof_190 s w) j hZImpl (hframe s)).1
    exact (pow_left_inj₀ (RadialMetricAction.valueNonneg _) (RadialMetricAction.valueNonneg _) two_ne_zero).1 (h1.trans h2.symm)
  obtain ⟨-, g2, continuousLinearMapInProof⟩ := fderivInProof_19 p W n ζ ξ κ hSubMemIdeal Z (matrixInProof_190 s w) j hZImpl (hframe s)
  have hNeInProof : (N 0 : ZMod p) ≠ (N 1 : ZMod p) := fun e => by
    have := congrArg Fin.val (hinj e)
    simp at this
  have pairInProof_27 := sigmaInProof_5 p W n ζ ξ κ hSubMemIdeal Z w j (N 0) (N 1) s hZImpl hw (isUnitInProof_20 hNeInProof)
  have hspecHineq := hunitInProof_11 p W k N (fun v =>
      c v • ξ Z (matrixInProof_190 (N v : WittVectorSubfieldCarrier p) w) (arithmeticAllDegreesForm_4 j)) s hinj
  simp only [hc0, hc1, one_smul, pairInProof_27, RadialMetricAction.valuationIdentity_3, sqrtLog_7] at hspecHineq
  rw [← Finset.sum_mul] at hspecHineq
  have hPolynomialMembership := argumentInProof_14 p W n ζ ξ κ hSubMemIdeal extInProof_5 Z w j (k + 2) N c s hZImpl hw hinj hunit hcle
  have hsum : ∑ v, c v = (∑ v : Fin k, c v.succ.succ) + 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one, hc0, hc1]
    ring
  have hMinEqCard : ∑ v, (c v : ℝ) = ((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) + 2 := by
    rw [← NNReal.coe_sum, hsum]
    push_cast
    ring
  rw [hMinEqCard] at hPolynomialMembership
  rw [hsum]
  exact hclosedInProof_3 p W _ _ _ _ κ hPolynomialMembership (by exact_mod_cast hspecHineq) g2 continuousLinearMapInProof

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds

end

end

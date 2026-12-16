import P.ResidueGeometry.ModuleRealizations.PrimeNeZeroCondition2
import P.ResidueGeometry.ModuleRealizations.PrimeNeZeroCondition3
import P.ResidueGeometry.ModuleRealizations.ArithmeticAllDegreesFormCondition5

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm

namespace PrimeNeZeroCondition_22

variable {p : ℕ} [Fact p.Prime]

theorem matrixTop {A σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (s : WittVectorSubfieldCarrier p) {M : Matrix σ A (WittVectorSubfieldCarrier p)}
    (hM : OrthonormalCondition M) :
    OrthonormalCondition (matrixInProof_83 top bot s M) := by
  have hsep : ∀ β β', bot β' ≠ top β := fun β β' h => Sum.inl_ne_inr (hinj h.symm)
  unfold OrthonormalCondition at hM ⊢
  rw [Fintype.linearIndependent_iff] at hM ⊢
  intro g hg
  set s₀ := s.coeff 0
  set g' : σ → ResidueGeometry.PrimeFieldClosure p := fun γ => g γ + ∑ β, if bot β =
      γ then g (top β) * s₀ else 0 with hg'
  have key : ∑ γ, g' γ • (fun l => (M γ l).coeff 0) = 0 := by
    rw [← hg]
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matrixInProof_83, hg']
    simp only [← WittVector.constantCoeff_apply, map_add, map_sum,
        apply_ite WittVector.constantCoeff, map_mul,
      map_zero]
    simp only [WittVector.constantCoeff_apply, add_mul, mul_add, Finset.sum_add_distrib,
        Finset.sum_mul, Finset.mul_sum,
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

def matrixInProof_539 {A σ B : Type} [DecidableEq σ] (top bot : B → σ) (t : WittVectorSubfieldCarrier p)
    (w : Matrix σ A (WittVectorSubfieldCarrier p))
    (S : Finset B) : Matrix σ A (WittVectorSubfieldCarrier p) :=
  fun α l => w α l + ∑ β ∈ S, if top β = α then t * w (bot β) l else 0

theorem matrixIdentity_530 {A σ B : Type} [DecidableEq σ] (top bot : B → σ) (t : WittVectorSubfieldCarrier p)
    (w : Matrix σ A (WittVectorSubfieldCarrier p))
    (S : Finset B) : matrixInProof_539 top bot t w S =
        matrixInProof_83 (fun β : S => top β) (fun β : S => bot β) t w := by
  ext α l
  simp only [matrixInProof_539, matrixInProof_83]
  rw [Finset.sum_coe_sort S (fun β => if top β = α then t * w (bot β) l else 0)]

theorem matrixTop_2 {A σ B : Type} [Fintype σ] [DecidableEq σ] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (t : WittVectorSubfieldCarrier p) {w : Matrix σ A (WittVectorSubfieldCarrier p)}
    (hw : OrthonormalCondition w)
    (S : Finset B) : OrthonormalCondition (matrixInProof_539 top bot t w S) := by
  rw [matrixIdentity_530]
  refine matrixTop ?_ t hw
  have h : (Sum.elim (fun β : S => top β) fun β : S => bot β) =
      Sum.elim top bot ∘ Sum.map Subtype.val Subtype.val := by
    funext x
    rcases x with x | x <;> rfl
  rw [h]
  exact hinj.comp (Function.Injective.sumMap Subtype.val_injective Subtype.val_injective)

theorem matrixIdentity_618 {A σ B : Type} [DecidableEq σ] [DecidableEq B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (t : WittVectorSubfieldCarrier p) (w : Matrix σ A (WittVectorSubfieldCarrier p))
    {S : Finset B} {β : B}
    (hβ : β ∉ S) : matrixInProof_539 top bot t w (insert β S) =
      (matrixInProof_539 top bot t w S).updateRow (top β)
        (matrixInProof_539 top bot t w S (top β) + ((p : WittVectorSubfieldCarrier p) ^ 0 * t) • matrixInProof_539 top bot t w S
            (bot β)) := by
  have hsep : ∀ β', top β' ≠ bot β := fun β' h => Sum.inl_ne_inr (hinj h)
  funext α l
  simp only [matrixInProof_539, Matrix.updateRow_apply, Finset.sum_insert hβ, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul,
    pow_zero, one_mul]
  by_cases hα : α = top β
  · subst hα
    simp only [↓reduceIte, hsep, Finset.sum_const_zero, add_zero]
    ring
  · simp only [hα, (Ne.symm hα : top β ≠ α), ↓reduceIte, zero_add]

theorem matrixIdentity_535 [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ξ : SubmoduleZModCarrier W n}
    {κ : ℝ} {ζ : BotStepLinesCases W n} (hR : BaseSubmoduleZModBotData ζ ξ κ) {A σ B : Type} [Fintype A] [DecidableEq A]
        [Fintype σ]
    [DecidableEq σ] [Fintype B] (Z : A → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p))
        (top bot : B → σ) (t : WittVectorSubfieldCarrier p)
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
      rw [matrixIdentity_618 hinj t w hβ, hR.mvPolynomialDvdAeval Z _ b (top β) (bot β) 0 t hNeInProof hZImpl
          (matrixTop_2 hinj t hw S)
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
  · simp only [hsh, hm, BinaryForms.submonoidEnd.matrixIdentity_50, BinaryForms.submonoidEnd.ringHomEqSupport, BinaryForms.submonoidEnd.matrixEqZero_9, ENNReal.toReal_zero, sub_zero,
        le_refl]

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm

namespace PrimeNeZeroCondition_54

variable {p : ℕ} [Fact p.Prime] [NeZero p]

theorem topIdentity_47 {n : ℕ} (κ : ℝ) {σ B : Type} [Fintype B] (top bot : B → σ)
    (a b : σ × Fin n → ℝ≥0) :
    topBot_3 κ top bot (a + b) = topBot_3 κ top bot a + topBot_3 κ top bot b := by
  unfold topBot_3
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [Ultralimits.eNNRealLeMetric, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]
  ring

theorem matrixIdentity_173 {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ξ : SubmoduleZModCarrier W n} {κ : ℝ} {ζ : BotStepLinesCases W n}
    (hR : BaseSubmoduleZModBotData ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    {Z : A → MixedSampleSpace → ZMod (p ^ n)} {w : Matrix σ A (WittVectorSubfieldCarrier p)} (hZImpl : IsUniformLocal (fun ω α => Z α ω))
    (hw : OrthonormalCondition w)
    (a b₁ b₂ : σ × Fin n → ℝ≥0) :
    conePairing (ξ Z w a) (ξ Z w (b₁ + b₂)) = conePairing (ξ Z w a) (ξ Z w b₁) + conePairing (ξ Z w a) (ξ Z w b₂) := by
  rw [hR.gram Z w a _ hZImpl hw, hR.gram Z w a _ hZImpl hw, hR.gram Z w a _ hZImpl hw, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

theorem lowIdentity {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ξ : SubmoduleZModCarrier W n} {κ : ℝ} {ζ : BotStepLinesCases W n}
    (hR : BaseSubmoduleZModBotData ζ ξ κ) {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
        [Fintype B]
    {Z : A → MixedSampleSpace → ZMod (p ^ n)} {w : Matrix σ A (WittVectorSubfieldCarrier p)} {top bot : B → σ} {k : ℕ} {N : Fin k → ℤ}
    {s : WittVectorSubfieldCarrier p}
    {a b₁ b₂ : σ × Fin n → ℝ≥0} {c₁ c₂ : BinaryForms.submonoidEnd (BinaryForms.Frobenius.ofPerfectRing (ResidueGeometry.PrimeFieldClosure p) p) W.M}
    (hZImpl : IsUniformLocal (fun ω α => Z α ω)) (hw : OrthonormalCondition w) (hinj : Function.Injective (Sum.elim top bot))
    (h₁ : SubmoduleZModMatrixBotData ξ κ Z w top bot N s a b₁ c₁) (h₂ : SubmoduleZModMatrixBotData ξ κ Z w top bot N s a b₂ c₂) :
    conePairing c₁ c₂ = ∑ x, ∑ y, (b₁ x : ℝ) * Ultralimits.cardEqT σ n κ x y * b₂ y := by
  have hlim := (BinaryForms.submonoidEnd.tendstoGtMatrix c₁ c₂).comp
    (OnePoint.coe_injective (X := ResidueGeometry.PrimeFieldClosure p)).tendsto_cofinite
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [h₁.specIdentity, h₂.specIdentity] with t e₁ e₂
  simp only [Function.comp_apply, e₁, e₂]
  exact (hR.gram _ _ _ _ hZImpl (PrimeNeZeroCondition_22.matrixTop hinj _ hw)).symm

end PrimeNeZeroCondition_54

theorem topBot_14 : PrimeNeZeroCondition_54 := by
  intro p _ _ W n ξ κ ζ hR A σ B _ _ _ _ _ Z w top bot k N s a b₁ b₂ c₁ c₂ hZImpl hw hinj hN h₁ h₂
  have hfr : ∀ x, OrthonormalCondition (matrixInProof_83 top bot x w) :=
      fun x => PrimeNeZeroCondition_22.matrixTop hinj x hw
  have hip := PrimeNeZeroCondition_54.lowIdentity hR hZImpl hw hinj h₁ h₂
  have prodMulDistribHprod : ∀ t x, c₁.ringHomBound t = ξ Z (matrixInProof_83 top bot x w) b₁ → c₂.ringHomBound t =
      ξ Z (matrixInProof_83 top bot x w) b₂ →
      (c₁ ⊞₂ c₂).ringHomBound t = ξ Z (matrixInProof_83 top bot x w) (b₁ + b₂) := by
    intro t x e₁ e₂
    rw [BinaryForms.submonoidEnd.antisymmMatrixBoundEq_2 c₁ c₂ t (le_of_eq (by rw [e₁, e₂, hip, hR.gram _ _ _ _ hZImpl (hfr x)])), e₁, e₂,
      hR.add _ _ _ _ hZImpl (hfr x)]
  refine ⟨h₁.fin.box h₂.fin, prodMulDistribHprod _ _ h₁.fib h₂.fib, ?_, ?_⟩
  · filter_upwards [h₁.specIdentity, h₂.specIdentity] with t e₁ e₂ using prodMulDistribHprod _ _ e₁ e₂
  · have hptImpl : Function.Injective fun v => onePointAlgebraicClosure (N v : ZMod p) := fun u v h =>
      hN (RingHom.injective _ (OnePoint.coe_injective h))
    have hD : ∀ c : BinaryForms.submonoidEnd (BinaryForms.Frobenius.ofPerfectRing (ResidueGeometry.PrimeFieldClosure p) p) W.M,
        BinaryForms.submonoidEnd.TotalDegreeTopCondition (Finset.univ.map ⟨_, hptImpl⟩)
          (Function.extend (fun v => onePointAlgebraicClosure (N v : ZMod p))
            (fun v => ξ Z (matrixInProof_83 top bot (N v : WittVectorSubfieldCarrier p) w) a) fun _ => 0) c =
        ∑ v, c.isIntegralToSubring (onePointAlgebraicClosure (N v : ZMod p)) (ξ Z (matrixInProof_83 top bot (N v : WittVectorSubfieldCarrier p) w) a) - c.ringHomEqSupport := by
      intro c
      rw [BinaryForms.submonoidEnd.TotalDegreeTopCondition, Finset.sum_map]
      refine congrArg (· - c.ringHomEqSupport) (Finset.sum_congr rfl fun v _ => ?_)
      exact congrArg (fun y => BinaryForms.submonoidEnd.isIntegralToSubring _ y c) (hptImpl.extend_apply _ (fun _ => 0) v)
    have hsup := BinaryForms.submonoidEnd.addBound_18 (Finset.univ.map ⟨_, hptImpl⟩)
      (Function.extend (fun v => onePointAlgebraicClosure (N v : ZMod p))
        (fun v => ξ Z (matrixInProof_83 top bot (N v : WittVectorSubfieldCarrier p) w) a) fun _ => 0) h₁.fin h₂.fin
    rw [hD, hD, hD] at hsup
    have e₁ := h₁.deg
    have e₂ := h₂.deg
    rw [PrimeNeZeroCondition_54.topIdentity_47, Finset.sum_congr rfl fun v _ =>
        PrimeNeZeroCondition_54.matrixIdentity_173 hR hZImpl (hfr _) a b₁ b₂,
      Finset.sum_add_distrib]
    linarith

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm

variable {p : ℕ} [Fact p.Prime] [NeZero p]

def arithmeticAllDegreesForm_10 {n : ℕ} (j : Fin n) : Bool × Fin n → ℝ≥0 := fun x =>
  (if x.2 = j then 1 else 0) + if (x.2 : ℕ) + 1 = j then 1 else 0

def matrixInProof_190 {A : Type} (t : WittVectorSubfieldCarrier p) (w : Matrix Bool A (WittVectorSubfieldCarrier p)) : Matrix Bool A (WittVectorSubfieldCarrier p) :=
  matrixInProof_83 (fun _ : Unit => false) (fun _ => true) t w

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm

def PrimeNeZeroCondition_65 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) (n : ℕ) (ζ : BotStepLinesCases W n)
      (ξ : SubmoduleZModCarrier W n) (κ : ℝ),
    BaseSubmoduleZModBotData ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MixedSampleSpace → ZMod (p ^ n))
      (w : Matrix Bool A (WittVectorSubfieldCarrier p)) (j : Fin n) (N N' s : WittVectorSubfieldCarrier p), IsUniformLocal (fun ω α => Z α ω) →
          OrthonormalCondition w →
      IsUnit (N - N') →
      ξ Z (matrixInProof_190 N w) (arithmeticAllDegreesForm_4 j) ⊞₂ ξ Z (matrixInProof_190 N' w) (arithmeticAllDegreesForm_4 j) =
          ξ Z (matrixInProof_190 s w) (arithmeticAllDegreesForm_10 j)

def PrimeNeZeroCondition_76 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) (n : ℕ) (ζ : BotStepLinesCases W n)
      (ξ : SubmoduleZModCarrier W n) (κ : ℝ),
    BaseSubmoduleZModBotData ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MixedSampleSpace → ZMod (p ^ n))
      (w : Matrix Bool A (WittVectorSubfieldCarrier p)) (j : Fin n), IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w →
      radius (ξ Z w (arithmeticAllDegreesForm_4 j)) ^ 2 = (2 * (j : ℕ) + 1) * κ ∧
      conePairing (ξ Z w (arithmeticAllDegreesForm_4 j)) (ξ Z w (arithmeticAllDegreesForm_10 j)) = 2 * radius (ξ Z w (arithmeticAllDegreesForm_4 j)) ^ 2 - κ ∧
      conePairing (ξ Z w (arithmeticAllDegreesForm_10 j)) (ξ Z w (arithmeticAllDegreesForm_10 j)) + 4 * radius (ξ Z w (arithmeticAllDegreesForm_4 j)) ^ 2 -
        4 * conePairing (ξ Z w (arithmeticAllDegreesForm_4 j)) (ξ Z w (arithmeticAllDegreesForm_10 j)) = 2 * κ

def PrimeNeZeroCondition_74 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) (h z V : W.M.F) (c : ℝ≥0) (κ : ℝ),
    (c + 2) * radius z ^ 2 - κ ≤ conePairing h z → dist h V ≤ c * radius z → conePairing z V = 2 * radius z ^ 2 - κ →
    conePairing V V + 4 * radius z ^ 2 - 4 * conePairing z V = 2 * κ → dist h ((c + 2) • z) ≤ √(2 * κ)

def PrimeNeZeroCondition_62 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) (n : ℕ) (ζ : BotStepLinesCases W n)
      (ξ : SubmoduleZModCarrier W n) (κ : ℝ),
    BaseSubmoduleZModBotData ζ ξ κ → SubmoduleZModCondition_15 ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A]
        (Z : A → MixedSampleSpace → ZMod (p ^ n))
      (w : Matrix Bool A (WittVectorSubfieldCarrier p)) (j : Fin n) (k : ℕ) (N : Fin k → ℤ) (c : Fin k → ℝ≥0)
      (s : WittVectorSubfieldCarrier p),
      IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w → Function.Injective (fun v => (N v : ZMod p)) →
      (∀ v, IsUnit (s - (N v : WittVectorSubfieldCarrier p))) → (∀ v, c v ≤ 1) →
      (∑ v, (c v : ℝ)) * radius (ξ Z (matrixInProof_190 s w) (arithmeticAllDegreesForm_4 j)) ^ 2 - κ ≤
        conePairing (evalIdentity_7 p (fun v => onePointAlgebraicClosure (N v : ZMod p))
                 (fun v => c v • ξ Z (matrixInProof_190 (N v : WittVectorSubfieldCarrier p) w) (arithmeticAllDegreesForm_4 j))
          (onePointSubfield_2 s)) (ξ Z (matrixInProof_190 s w) (arithmeticAllDegreesForm_4 j))

def PrimeNeZeroCondition_70 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) (k : ℕ) (N : Fin (k + 2) → ℤ)
      (u : Fin (k + 2) → W.M.F)
    (s : WittVectorSubfieldCarrier p), Function.Injective (fun v => (N v : ZMod p)) →
    dist (evalIdentity_7 p (fun v => onePointAlgebraicClosure (N v : ZMod p)) u (onePointSubfield_2 s)) (u 0 ⊞₂ u 1) ≤ ∑ v : Fin k,
        radius (u v.succ.succ)

def ArithmeticAllDegreesFormCondition_69 : Prop := PrimeNeZeroCondition_65 → PrimeNeZeroCondition_76 → PrimeNeZeroCondition_74 → PrimeNeZeroCondition_62 → PrimeNeZeroCondition_70 →
    PrimeNeZeroCondition_50

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm

namespace PrimeNeZeroCondition_76

variable {n : ℕ}

def extIffInProof_2 (κ : ℝ) (a b : Bool × Fin n → ℝ≥0) : ℝ :=
  ∑ x, ∑ y, (a x : ℝ) * cardEqT Bool n κ x y * b y

def extIffInProof_3 (q : Bool × Fin n) : Bool × Fin n → ℝ≥0 := fun x => if x = q then 1 else 0

theorem addIdentity_592 (κ : ℝ) (a a' b : Bool × Fin n → ℝ≥0) :
    extIffInProof_2 κ (a + a') b = extIffInProof_2 κ a b + extIffInProof_2 κ a' b := by
  simp only [extIffInProof_2, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]

theorem addIdentity_223 (κ : ℝ) (a b b' : Bool × Fin n → ℝ≥0) :
    extIffInProof_2 κ a (b + b') = extIffInProof_2 κ a b + extIffInProof_2 κ a b' := by
  simp only [extIffInProof_2, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem applyIteNNRealEq (κ : ℝ) (q r : Bool × Fin n) :
    extIffInProof_2 κ (extIffInProof_3 q) (extIffInProof_3 r) = cardEqT Bool n κ q r := by
  simp only [extIffInProof_2, extIffInProof_3, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero,
      ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem extIffEq (h : 0 < n) : arithmeticAllDegreesForm_4 (⟨0, h⟩ : Fin n) =
    extIffInProof_3 (false, ⟨0, h⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [arithmeticAllDegreesForm_4, extIffInProof_3, Fin.ext_iff]

theorem addIdentity_575 {k : ℕ} (h : k + 1 < n) :
    arithmeticAllDegreesForm_4 (⟨k + 1, h⟩ : Fin n) = extIffInProof_3 (false, ⟨k + 1, h⟩) + extIffInProof_3
        (true, ⟨k, by omega⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [arithmeticAllDegreesForm_4, extIffInProof_3, Fin.ext_iff]

theorem addIdentity_395 (h : 0 < n) :
    arithmeticAllDegreesForm_10 (⟨0, h⟩ : Fin n) = extIffInProof_3 (false, ⟨0, h⟩) + extIffInProof_3 (true, ⟨0, h⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [arithmeticAllDegreesForm_10, extIffInProof_3, Fin.ext_iff]

theorem addIdentity_569 {k : ℕ} (h : k + 1 < n) :
    arithmeticAllDegreesForm_10 (⟨k + 1, h⟩ : Fin n) = (extIffInProof_3 (false, ⟨k + 1, h⟩) + extIffInProof_3
        (true, ⟨k + 1, h⟩)) +
      (extIffInProof_3 (false, ⟨k, by omega⟩) + extIffInProof_3 (true, ⟨k, by omega⟩)) := by
  funext ⟨b, i⟩
  cases b <;> simp [arithmeticAllDegreesForm_10, extIffInProof_3, Fin.ext_iff]

end PrimeNeZeroCondition_76

open PrimeNeZeroCondition_76 in
theorem keyMatrix : PrimeNeZeroCondition_76 := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z w j hZImpl hw
  have key : ∀ a b, conePairing (ξ Z w a) (ξ Z w b) = extIffInProof_2 κ a b := fun a b => hξ.gram Z w a b hZImpl hw
  rw [← matrixEqPow, key, key, key]
  obtain ⟨j, hj⟩ := j
  cases j with
  | zero =>
    rw [extIffEq hj, addIdentity_395 hj]
    simp only [addIdentity_592, addIdentity_223, applyIteNNRealEq]
    simp [cardEqT]
    exact ⟨by ring, by ring⟩
  | succ k =>
    rw [addIdentity_575 hj, addIdentity_569 hj]
    simp only [addIdentity_592, addIdentity_223, applyIteNNRealEq]
    simp [cardEqT]
    exact ⟨by ring, by ring, by ring⟩

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds

end

end

section

open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
open ArithmeticProofFramework RadialMetricAction

namespace PrimeNeZeroCondition_74

variable {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]

theorem distNonpos_2 {h z V : X} {c : ℝ≥0} {κ : ℝ} (botInProof_2 : (c + 2) * radius z ^ 2 - κ ≤ conePairing h z)
    (hDistLeMul : dist h V ≤ c * radius z) (hzV : conePairing z V = 2 * radius z ^ 2 - κ) : dist h (c • z ⊞₂ V) ≤ 0 := by
  have hy := matrixBound h (c • z) V
  rw [matrixIdentity_2] at hy
  have hn := powEqMatrix (c • z) V
  rw [valuationIdentity_3, matrixIdentity_4] at hn
  have hsq : dist h V ^ 2 ≤ (c * radius z) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hDistLeMul 2
  rw [integrableOnEqIoi] at hsq
  have hd := integrableOnEqIoi h (c • z ⊞₂ V)
  have hc : (0 : ℝ) ≤ c := c.2
  have hle : dist h (c • z ⊞₂ V) ^ 2 ≤ 0 := by
    rw [hd, hn]; nlinarith
  nlinarith [dist_nonneg (x := h) (y := c • z ⊞₂ V)]

theorem distEqMul_6 {z V : X} {κ : ℝ} (hVV : conePairing V V + 4 * radius z ^ 2 - 4 * conePairing z V = 2 * κ) :
    dist V ((2 : ℝ≥0) • z) = √(2 * κ) := by
  have hd := integrableOnEqIoi V ((2 : ℝ≥0) • z)
  rw [valuationIdentity_3, matrixIdentity_2, ← matrixEqPow, matrixIdentity V z] at hd
  push_cast at hd
  rw [← Real.sqrt_sq dist_nonneg, hd, ← hVV]
  ring_nf

theorem distBound_163 (z V : X) (c : ℝ≥0) : dist (c • z ⊞₂ V) ((c + 2) • z) ≤
    dist V ((2 : ℝ≥0) • z) := by
  rw [← addIdentity_5 c 2 z]
  simpa using distBound (c • z) V (c • z) ((2 : ℝ≥0) • z)

end PrimeNeZeroCondition_74

theorem distDistTriangle : PrimeNeZeroCondition_74 := by
  intro p _ _ W h z V c κ botInProof_2 hDistLeMul hzV hVV
  calc dist h ((c + 2) • z) ≤ dist h (c • z ⊞₂ V) + dist (c • z ⊞₂ V) ((c + 2) • z) :=
        dist_triangle _ _ _
    _ ≤ 0 + dist V ((2 : ℝ≥0) • z) :=
        add_le_add (PrimeNeZeroCondition_74.distNonpos_2 botInProof_2 hDistLeMul hzV) (PrimeNeZeroCondition_74.distBound_163 z V c)
    _ = √(2 * κ) := by rw [zero_add, PrimeNeZeroCondition_74.distEqMul_6 hVV]

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds

end

end

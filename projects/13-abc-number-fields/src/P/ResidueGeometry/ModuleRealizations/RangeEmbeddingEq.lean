import P.ResidueGeometry.ModuleRealizations.PrimeNeZeroCondition2
import P.ResidueGeometry.ModuleRealizations.ContMatrix

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm

namespace PrimeNeZeroCondition_36

variable {p : ℕ} [Fact p.Prime]

theorem injectiveGtZMod {k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective fun v => (N v : ZMod p)) :
    Function.Injective fun v => onePointAlgebraicClosure (N v : ZMod p) := by
  intro v v' h
  refine hN ?_
  have h' : algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (N v) =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (N v') := Option.some_injective _ h
  exact (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective h'

theorem distBound_196 {W : ResidueGeometry.ResidueGaussianGeometry p} {k : ℕ} {N : Fin k → ℤ}
    (hN : Function.Injective fun v => (N v : ZMod p)) (u z : Fin k → W.M.F)
    (s : OnePoint (ResidueGeometry.PrimeFieldClosure p)) :
    dist (evalIdentity_7 p (fun v => onePointAlgebraicClosure (N v : ZMod p)) u s) (evalIdentity_7 p (fun v => onePointAlgebraicClosure (N v : ZMod p)) z s) ≤
      ∑ v, dist (u v) (z v) := by
  classical
  have hi := injectiveGtZMod hN
  refine (ResidueGeometry.distBound_8 p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hi.injOn]
  simp only [hi.extend_apply]

theorem addMonoidAlgebraEqSupport [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ζ : BotStepLinesCases W n}
    {ξ : SubmoduleZModCarrier W n} {κ : ℝ}
    (hR : BaseSubmoduleZModBotData ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    (Z : A → MixedSampleSpace → ZMod (p ^ n)) {w w' : Matrix σ A (WittVectorSubfieldCarrier p)} (a : σ × Fin n → ℝ≥0)
    (hZImpl : IsUniformLocal (fun ω α => Z α ω))
    (hw : OrthonormalCondition w) (hw' : OrthonormalCondition w') : radius (ξ Z w a) = radius (ξ Z w' a) := by
  have h := hR.gram Z w a a hZImpl hw
  have h' := hR.gram Z w' a a hZImpl hw'
  rw [ZeroSmulMetricSpaceTheory.matrixEqPow] at h h'
  rw [← h'] at h
  exact (pow_left_inj₀ (ZeroSmulMetricSpaceTheory.valueNonneg _) (ZeroSmulMetricSpaceTheory.valueNonneg _) two_ne_zero).1 h

end PrimeNeZeroCondition_36

open PrimeNeZeroCondition_36 in
theorem topBot_12 : PrimeNeZeroCondition_36 := by
  intro p _ _ W n ξ κ ζ hR hE A σ B _ _ _ _ _ Z w a top bot k N u s hZImpl hw hinj hI hN hs
  set z : WittVectorSubfieldCarrier p → W.M.F := fun t => ξ Z (matrixInProof_83 top bot t w) a
  set X := radius (ξ Z w a)
  have hX : 0 ≤ X := ZeroSmulMetricSpaceTheory.valueNonneg _
  have hzs : radius (z s) = X :=
    addMonoidAlgebraEqSupport hR Z a hZImpl (GaussianGeometryMethod.SubmoduleTopCondition.matrixTop hinj s hw) hw
  have hex := hE Z w a top bot k N s hZImpl hw hinj hI hN hs
  have hd := distBound_196 hN u (fun v => z (N v : WittVectorSubfieldCarrier p)) (onePointSubfield_2 s)
  have hip := matrixLeDist (z s) (evalIdentity_7 p (fun v => onePointAlgebraicClosure (N v : ZMod p)) (fun v => z (N v : WittVectorSubfieldCarrier p))
      (onePointSubfield_2 s))
    (evalIdentity_7 p (fun v => onePointAlgebraicClosure (N v : ZMod p)) u (onePointSubfield_2 s))
  rw [matrixIdentity (z s), matrixIdentity (z s), hzs, dist_comm] at hip
  have hsum : ∑ v, X * (X - dist (u v) (z (N v : WittVectorSubfieldCarrier p))) = k * X ^ 2 - X * ∑ v,
      dist (u v) (z (N v : WittVectorSubfieldCarrier p)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul,
      Finset.mul_sum]
    ring
  change ∑ v, X * (X - dist (u v) (z (N v : WittVectorSubfieldCarrier p))) - topBot_3 κ top bot a ≤ _
  rw [hsum]
  have := mul_le_mul_of_nonneg_left hd hX
  unfold topBot_3 at hex ⊢
  linarith

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm

namespace PrimeNeZeroCondition_44

theorem matrixEqPow_23 {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ}
    {ζ : BotStepLinesCases W n}
    {ξ : SubmoduleZModCarrier W n} {κ : ℝ} (hR : BaseSubmoduleZModBotData ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A]
        [Fintype σ]
    [DecidableEq σ] {Z : A → MixedSampleSpace → ZMod (p ^ n)} (hZImpl : IsUniformLocal (fun ω α => Z α ω))
    {w w' : Matrix σ A (WittVectorSubfieldCarrier p)}
    (hw : OrthonormalCondition w) (hw' : OrthonormalCondition w') (a : σ × Fin n → ℝ≥0) :
    conePairing (ξ Z w' a) (ξ Z w' a) = radius (ξ Z w a) ^ 2 := by
  rw [← matrixEqPow, hR.gram Z w' a a hZImpl hw', hR.gram Z w a a hZImpl hw]

theorem sumLeMatrix_3 {p : ℕ} [Fact p.Prime] (W : ResidueGeometry.ResidueGaussianGeometry p) {k : ℕ}
    {N : Fin k → OnePoint (ResidueGeometry.PrimeFieldClosure p)} (hN : Function.Injective N) (u : Fin k → W.M.F)
    (c : BinaryForms.submonoidEnd (BinaryForms.Frobenius.ofPerfectRing (ResidueGeometry.PrimeFieldClosure p) p) W.M) (hc : c.MatrixSubmonoidEndCondition)
    (s : OnePoint (ResidueGeometry.PrimeFieldClosure p)) :
    ∑ v, c.isIntegralToSubring (N v) (u v) - c.ringHomEqSupport ≤ conePairing (evalIdentity_7 p N u s) (c.ringHomBound s) := by
  classical
  have hle := (ResidueGeometry.submoduleInProof_52 p (Finset.univ.image N) (Function.extend N u 0)).le c hc
  rw [BinaryForms.submonoidEnd.TotalDegreeTopCondition, Finset.sum_image hN.injOn] at hle
  simp only [hN.extend_apply] at hle
  have hSLeUniv := BinaryForms.submonoidEnd.matrixBound_5 c (ResidueGeometry.submoduleInProof_34 p (Finset.univ.image N) (Function.extend N u 0)) s
  rw [ResidueGeometry.submoduleIdentity_2] at hSLeUniv
  unfold evalIdentity_7
  rw [matrixIdentity]
  linarith

end PrimeNeZeroCondition_44

open PrimeNeZeroCondition_44 in
theorem topBot_16 : PrimeNeZeroCondition_44 := by
  intro p _ _ W n ξ κ ζ hR hW A σ B _ _ _ _ _ Z w a top bot k N s hZImpl hw hinj hI hN hs
  obtain ⟨c, hc⟩ := hW Z w a top bot k N s hZImpl hw hinj hI hN hs
  have hK : Function.Injective (fun v => onePointAlgebraicClosure (N v : ZMod p)) := fun v v' h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  have key := sumLeMatrix_3 W hK (fun v => ξ Z (matrixInProof_83 top bot (N v : WittVectorSubfieldCarrier p) w) a) c hc.fin
      (onePointSubfield_2 s)
  rw [hc.fib] at key
  have hdegImpl := hc.deg
  simp only [matrixEqPow_23 hR hZImpl hw (GaussianGeometryMethod.SubmoduleTopCondition.matrixTop hinj _ hw), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hdegImpl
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

namespace PrimeNeZeroCondition_51

theorem injectiveGt_8 {σ : Type} {α γ : σ} (h : α ≠ γ) :
    Function.Injective (Sum.elim (fun _ : Unit => α) fun _ : Unit => γ) := by
  rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) hxy
  · rfl
  · exact absurd hxy h
  · exact absurd hxy.symm h
  · rfl

section ValuationFilterCondition

variable {p : ℕ} [Fact p.Prime] {A σ B : Type} [DecidableEq σ] [Fintype B] {top bot : B → σ}

theorem topIdentity_62 {R : Type} [AddCommMonoid R] (hinj : Function.Injective (Sum.elim top bot))
    (β : B) (f : B → R) :
    (∑ β', if top β' = top β then f β' else 0) = f β := by
  rw [Finset.sum_eq_single β]
  · simp
  · intro β' _ hNeInProof
    have h : top β' ≠ top β := fun h => hNeInProof (Sum.inl_injective (@hinj (.inl β') (.inl β) h))
    simp [h]
  · simp

theorem matrixEqTop_2 (hinj : Function.Injective (Sum.elim top bot)) (β : B) (t : WittVectorSubfieldCarrier p)
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) (α : σ) (hα : α = top β ∨ α = bot β) :
    matrixInProof_83 top bot t w α = matrixInProof_163 (top β) (bot β) t w α := by
  have hsep : ∀ β', top β' ≠ bot β := fun β' h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h)
  funext l
  rcases hα with rfl | rfl
  · simp only [matrixInProof_83, matrixInProof_163, topIdentity_62 hinj β]
    simp
  · simp [matrixInProof_83, matrixInProof_163, hsep]

theorem topIdentity_22 (hinj : Function.Injective (Sum.elim top bot)) (β : B) (t' u : WittVectorSubfieldCarrier p)
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) (α : σ) (hα : α = top β ∨ α = bot β) :
    matrixInProof_163 (top β) (bot β) (t' - u) (matrixInProof_83 top bot u w) α =
        matrixInProof_163 (top β) (bot β) t' w α := by
  have hsep : ∀ β β', top β' ≠ bot β := fun β β' h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h)
  funext l
  rcases hα with rfl | rfl
  · simp only [matrixInProof_83, matrixInProof_163, topIdentity_62 hinj β]
    simp [hsep]
    ring
  · simp [matrixInProof_83, matrixInProof_163, hsep]

end ValuationFilterCondition

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ζ : BotStepLinesCases W n}
  {ξ : SubmoduleZModCarrier W n}
  {κ : ℝ} {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] {Z : A → MixedSampleSpace → ZMod (p ^ n)}

theorem rangeEmbeddingEq (hr : BaseSubmoduleZModBotData ζ ξ κ) (hZImpl : IsUniformLocal (fun ω α => Z α ω)) (S : σ → Prop)
    [DecidablePred S]
    {M M' : Matrix σ A (WittVectorSubfieldCarrier p)} (hM : OrthonormalCondition M) (hM' : OrthonormalCondition M') (hMM' : ∀ α, S α → M α = M' α)
    {a : σ × Fin n → ℝ≥0} (ha : ∀ x, ¬ S x.1 → a x = 0) : ξ Z M a = ξ Z M' a := by
  have hs : ∀ q : σ × Fin n, q.1 ∉ Set.range (Function.Embedding.subtype S) → a q = 0 := fun q hq =>
    ha q fun h => hq ⟨⟨q.1, h⟩, rfl⟩
  rw [hr.sub Z M (Function.Embedding.subtype S) a hZImpl hM hs,
      hr.sub Z M' (Function.Embedding.subtype S) a hZImpl hM' hs]
  congr 1
  funext i l
  exact congrFun (hMM' i.1 i.2) l

end PrimeNeZeroCondition_51

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds

end

end

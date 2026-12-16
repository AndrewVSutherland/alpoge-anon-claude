module

public import P.ResidueBoxFamilies.FamilyOperations.Restrict
import P.RationalPointApproximation.FamilyOperations.CastFin
import P.GaloisPrimeEstimates.ScaleParameters.SpanIdentity
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
import P.Framework.SubmoduleSystems.L2Filtrations.CompStep
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
import P.Framework.PrimePowerFiltrations.EquivariantRules.ZilberPinkHeightsIdentity
import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

namespace FamilyOperations

section One

variable {Γ Γ' Φ Θ : Type} [Fintype Γ] [Fintype Γ'] [Fintype Φ] [Fintype Θ]

theorem CondSuccCondition.comapSubmodule {f : Γ' → Γ} (hf : SubmoduleCondition_3 f) {y y' : FamImpl w Γ} {e : ℝ} (h : CondSuccCondition y y' e) :
    CondSuccCondition (comapSubmodule f hf y) (comapSubmodule f hf y') e := by
  intro X hX
  exact h _ (comapGt hf X hX)

theorem CondSuccCondition.add {y y' z z' : FamImpl w Γ} {e e' : ℝ} (h : CondSuccCondition y y' e) (h' : CondSuccCondition z z' e') :
    CondSuccCondition (add y z) (add y' z') (e + e') := by
  intro X hX
  show dist (y.Y X ⊞₂ z.Y X) (y'.Y X ⊞₂ z'.Y X) ≤ e + e'
  exact (ArithmeticProofFramework.RadialMetricAction.distBound _ _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem CondSuccCondition.smul (c : ℝ≥0) {y y' : FamImpl w Γ} {e : ℝ} (h : CondSuccCondition y y' e) :
    CondSuccCondition (y.smul c) (y'.smul c) (c * e) := by
  intro X hX
  show dist (c • y.Y X) (c • y'.Y X) ≤ c * e
  rw [ArithmeticProofFramework.RadialMetricAction.distIdentity]
  exact mul_le_mul_of_nonneg_left (h X hX) c.2

theorem CondSuccCondition.distDistBound (ρ : ℝ≥0) (φ : Γ → Θ) {y y' : FamImpl w Γ} {e : ℝ} (h : CondSuccCondition y y' e) :
    CondSuccCondition (distDistBound ρ φ y) (distDistBound ρ φ y') e := by
  intro X hX
  show dist (y.Y X ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry fun o => φ (X o))
    (y'.Y X ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry fun o => φ (X o)) ≤ e
  refine (ArithmeticProofFramework.RadialMetricAction.distBound _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  exact h X hX

theorem CondSuccCondition.push [Nonempty Φ] {y y' : FamImpl w (Γ × Φ)} {e : ℝ} (h : CondSuccCondition y y' e) : CondSuccCondition (push y) (push y') e := by
  intro X hX
  obtain ⟨U, hU, hind⟩ := ArithmeticProofFramework.ResidueGeometry.isRatLeSqrt Φ hX.1
  have hex : ∃ U : MixedSampleSpace → Φ, IsUniformLocal (pairVariables X U) := ⟨U, indepIff.2 ⟨hX, hU, hind.symm⟩⟩
  show dist (submoduleInProof_145 y X) (submoduleInProof_145 y' X) ≤ e
  simp only [submoduleInProof_145, dif_pos hex]
  exact (ENNRealIsDenseTheory.distBound_12 X _ _).trans (h _ hex.choose_spec)

theorem CondSuccCondition.univCard (θ : ℝ≥0) {y y' : FamImpl w Γ} {e : ℝ} (h : CondSuccCondition y y' e) :
    CondSuccCondition (univCard θ y) (univCard θ y') e := by
  intro X hX
  exact (ArithmeticProofFramework.ResidueGeometry.distBound_25 ((y.fix X hX).impMono hX.1) ((y'.fix X hX).impMono hX.1) θ).trans (h X hX)

theorem CondSuccCondition.toExtLeMatrix (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Γ → Φ) {y y' : FamImpl w Γ} {e : ℝ} (h : CondSuccCondition y y' e) :
    CondSuccCondition (toExtLeMatrix ρ φ ψ y) (toExtLeMatrix ρ φ ψ y') e :=
  CondSuccCondition.univCard ρ (CondSuccCondition.distDistBound ρ ψ (CondSuccCondition.distDistBound ρ φ h))

end One

section ZModCarrier

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

private theorem zModGt_78 {q' : σ → ℕ} [∀ α, NeZero (q' α)] :
    SubmoduleCondition_3 fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => zMod_2 a.1 a.2 := by
  intro c
  have e : {a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) // zMod_2 a.1 a.2 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.2
      invFun := fun d => ⟨(fun α => c α - ((d α).val : ZMod (q α)), d), by
        funext α; simp only [zMod_2]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨x, d⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        funext α
        have h' := congrFun h α
        simp only [zMod_2] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

private theorem zModGt_73 {q' : σ → ℕ} [∀ α, NeZero (q' α)] :
    SubmoduleCondition_3 fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => zMod_2 a.2 a.1 := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // zMod_2 a.2 a.1 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun d => ⟨(d, fun α => c α - ((d α).val : ZMod (q α))), by
        funext α; simp only [zMod_2]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨d, x⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, true_and]
        funext α
        have h' := congrFun h α
        simp only [zMod_2] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

private theorem famZMod_28 (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] {y y' : FamImpl w (∀ α, ZMod (q α))}
    {e : ℝ} (h : CondSuccCondition y y' e) : CondSuccCondition (famZMod_7 θ q' y) (famZMod_7 θ q' y') e := by
  intro V hV
  have hu : IsUniformLocal fun o => zMod_2 (V o).1 (V o).2 := hV.comp zModGt_78
  show dist (y.Y (fun o => zMod_2 (V o).1 (V o).2) ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry fun o => (V o).2)
    (y'.Y (fun o => zMod_2 (V o).1 (V o).2) ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry fun o => (V o).2) ≤ e
  refine (ArithmeticProofFramework.RadialMetricAction.distBound _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  exact h _ hu

private theorem famZMod_29 (ρ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] {y y' : FamImpl w (∀ α, ZMod (q α))}
    {e : ℝ} (h : CondSuccCondition y y' e) : CondSuccCondition (famZMod_5 ρ q' y) (famZMod_5 ρ q' y') e := by
  intro V hV
  have hu : IsUniformLocal fun o => zMod_2 (V o).2 (V o).1 := hV.comp zModGt_73
  show dist (y.Y (fun o => zMod_2 (V o).2 (V o).1) ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry fun o => (V o).2)
    (y'.Y (fun o => zMod_2 (V o).2 (V o).1) ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry fun o => (V o).2) ≤ e
  refine (ArithmeticProofFramework.RadialMetricAction.distBound _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  exact h _ hu

theorem CondSuccCondition.famZMod_2 (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] {y y' : FamImpl w (∀ α, ZMod (q α))} {e : ℝ}
    (h : CondSuccCondition y y' e) : CondSuccCondition (famZMod_2 θ q' y) (famZMod_2 θ q' y') e :=
  CondSuccCondition.push (CondSuccCondition.toExtLeMatrix 2 Prod.fst Prod.snd (famZMod_28 θ q' h))

theorem CondSuccCondition.restrictImpl (ρ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] {y y' : FamImpl w (∀ α, ZMod (q α))}
    {e : ℝ} (h : CondSuccCondition y y' e) : CondSuccCondition (restrictImpl ρ q' y) (restrictImpl ρ q' y') e :=
  CondSuccCondition.push (famZMod_29 ρ q' h)

end ZModCarrier

section MvPolynomialPolynomialConstBallData

variable {Γ : Type} [Fintype Γ] {k : ℕ}

private theorem distBound_259 (y y' : w.A.M.F) (t : ℝ≥0) (R : ℕ) :
    dist (BinaryForms.roundedTruncation R (t • y)) (BinaryForms.roundedTruncation R (t • y')) ≤ t * dist y y' + 2 := by
  have hm : totalRank (w.A.M.Sub Unit) = 1 := subEqOne w.A
  have eRImpl : ∀ u : w.A.M.F, dist (u.truncate (R : ℝ≥0)) (BinaryForms.roundedTruncation R u) ≤ 1 := by
    intro u
    have h1 := L2Filtration.distLeMul (δ := 1) (θ := 0) one_pos (u.truncate (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c : dist ((t • y).truncate (R : ℝ≥0)) ((t • y').truncate (R : ℝ≥0)) ≤ t * dist y y' := by
    have h := (L2Filtration.lipschitzWithGtLam (R : ℝ≥0)).dist_le_mul (t • y) (t • y')
    simp only [NNReal.coe_one, one_mul] at h
    rw [ArithmeticProofFramework.RadialMetricAction.distIdentity] at h
    exact h
  have h4 := dist_triangle4 (BinaryForms.roundedTruncation R (t • y)) ((t • y).truncate (R : ℝ≥0)) ((t • y').truncate (R : ℝ≥0))
    (BinaryForms.roundedTruncation R (t • y'))
  linarith [dist_comm (BinaryForms.roundedTruncation R (t • y)) ((t • y).truncate (R : ℝ≥0)), eRImpl (t • y), eRImpl (t • y')]

theorem CondSuccCondition.aevalEqAlgebraMap {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (hptImpl : GcdCondition ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) (R : ℕ) {z z' : Fin k → FamImpl w Γ} {e : ℝ} (h : ∀ v, CondSuccCondition (z v) (z' v) e) :
    CondSuccCondition (aevalEqAlgebraMap hν pt t R z) (aevalEqAlgebraMap hν pt t R z') (e + 2 / t) := by
  classical
  intro X hX
  have hm : totalRank (w.A.M.Sub Unit) = 1 := subEqOne w.A
  have ht0Impl : (0 : ℝ) < t := by exact_mod_cast ht
  have hk0Impl : (0 : ℝ) < k := by exact_mod_cast hk
  have zeroLeCardDistinct : (0 : ℝ) < k * t := mul_pos hk0Impl ht0Impl
  have hlab : ∀ v, dist (BinaryForms.roundedTruncation R (t • (z v).Y X)) (BinaryForms.roundedTruncation R (t • (z' v).Y X)) ≤ t * e + 2 :=
    fun v => (distBound_259 _ _ t R).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (h v X hX) t.2) 2)
  obtain ⟨hg, -⟩ := hptImpl
  have hq0Impl : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h0
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h0
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h0
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    rw [e1, e2] at hg
    norm_num at hg
  obtain ⟨D, hD⟩ : ∃ D, D = supportMonomialData_2 hν t R z X := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D', D' = supportMonomialData_2 hν t R z' X := ⟨_, rfl⟩
  have hgg : D.g = D'.g := by rw [hD, hD']; rfl
  have hzDImpl : ∀ v, D.z v = BinaryForms.roundedTruncation R (t • (z v).Y X) := fun v => by rw [hD]; rfl
  have hSupportMonomialIdentity_4 : ∀ v, D'.z v = BinaryForms.roundedTruncation R (t • (z' v).Y X) := fun v => by rw [hD']; rfl
  have hd1Impl := BinaryForms.distBound_11 D D' hgg _ hq0Impl
  have hd2Impl : ∑ v, dist (D.z v) (D'.z v) ≤ k * (t * e + 2) := by
    calc _ ≤ ∑ _v : Fin k, ((t : ℝ) * e + 2) :=
          Finset.sum_le_sum fun v _ => by rw [hzDImpl, hSupportMonomialIdentity_4]; exact hlab v
      _ = k * (t * e + 2) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hD3EqAdd := L2Filtration.distBound_2 hm (D.saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))) (D'.saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ)))
  have hY : ∀ (inlEqPow : Fin k → FamImpl w Γ) (rangeNatDegree_2 : BinaryForms.Data w.A.M k), rangeNatDegree_2 = supportMonomialData_2 hν t R inlEqPow X →
      (FamilyOperations.aevalEqAlgebraMap hν pt t R inlEqPow).Y X = ((k : ℝ≥0) * t)⁻¹ • (rangeNatDegree_2.saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))).shiftByNegFirstMoment := by
    intro inlEqPow rangeNatDegree_2 hx
    rw [hx]
    rfl
  rw [hY z D hD, hY z' D' hD', ArithmeticProofFramework.RadialMetricAction.distIdentity]
  have hNNRealIdentity_5 : ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) = ((k : ℝ) * t)⁻¹ := by
    push_cast
    ring
  have h5 : ((k : ℝ) * t)⁻¹ * (k * (t * e + 2)) = e + 2 / t := by
    field_simp
  rw [hNNRealIdentity_5]
  calc ((k : ℝ) * t)⁻¹ * dist _ _ ≤ ((k : ℝ) * t)⁻¹ * (k * (t * e + 2)) :=
        mul_le_mul_of_nonneg_left (hD3EqAdd.trans (hd1Impl.trans hd2Impl)) (inv_nonneg.mpr zeroLeCardDistinct.le)
    _ = e + 2 / t := h5

end MvPolynomialPolynomialConstBallData

section Pi

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]

theorem CondSuccCondition.productSubmodules {F F' : ∀ α, FamImpl w (Γ α)} {e : σ → ℝ} (h : ∀ α, CondSuccCondition (F α) (F' α) (e α)) :
    CondSuccCondition (FamImpl.productSubmodules F) (FamImpl.productSubmodules F') (Real.sqrt (∑ α, e α ^ 2)) := by
  intro X hX
  have hXc : (∀ α, IsUniformLocal fun o => X o α) ∧ MutuallyIndependent fun α o => X o α :=
    (iffCardSubmoduleIndep (E := fun α o => X o α)).mp hX
  have hsq := ZeroFreeHalfPlane.distIdentity_25 w.A hXc.2 (fun α => (F α).Y fun o => X o α) (fun α => (F' α).Y fun o => X o α)
    (fun α => ⟨(F α).fix _ (hXc.1 α), (F α).mean _ (hXc.1 α)⟩)
    (fun α => ⟨(F' α).fix _ (hXc.1 α), (F' α).mean _ (hXc.1 α)⟩)
  show dist (boxSum Finset.univ fun α => (F α).Y fun o => X o α)
    (boxSum Finset.univ fun α => (F' α).Y fun o => X o α) ≤ Real.sqrt (∑ α, e α ^ 2)
  calc dist (boxSum Finset.univ fun α => (F α).Y fun o => X o α)
        (boxSum Finset.univ fun α => (F' α).Y fun o => X o α)
      = Real.sqrt (dist (boxSum Finset.univ fun α => (F α).Y fun o => X o α)
          (boxSum Finset.univ fun α => (F' α).Y fun o => X o α) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ = Real.sqrt (∑ α, dist ((F α).Y fun o => X o α) ((F' α).Y fun o => X o α) ^ 2) := by rw [hsq]
    _ ≤ Real.sqrt (∑ α, e α ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun α _ => pow_le_pow_left₀ dist_nonneg (h α _ (hXc.1 α)) 2)

end Pi

end FamilyOperations

end ArtinLSeries

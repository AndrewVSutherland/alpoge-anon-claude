module

public import P.WittLinearExtension.ModuleRealization.SubmoduleZModCondition
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm
public import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
public import P.Framework.GaussianModelRealization.PartitionPaths.Coord

@[expose] public section

open scoped BigOperators
open Filter
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization
open ArithmeticProofFramework.ResidueGeometry (stableGL IsUniformLocal MixedSampleSpace stableGLModPow basisVec VectorModPow)

namespace PrimeSubmoduleCondition_3

variable {R : Type} [CommRing R] {A : Type} [Fintype A]

def isoLin (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) :=
  LinearMap.id + ∑ k, (f k).smulRight (a k)

theorem isoLinEqSum (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (x : ℕ →₀ R) :
    isoLin a f x = x + ∑ k, f k x • a k := by
  simp [isoLin]

theorem isoLinIdentity {a b : A → (ℕ →₀ R)} {f : A → Module.Dual R (ℕ →₀ R)} (h : ∀ j k, f j (b k) = 0)
    (x : ℕ →₀ R) : isoLin a f (isoLin b f x) = isoLin (a + b) f x := by
  simp only [isoLinEqSum, map_add, map_sum, map_smul, h, zero_smul, Finset.sum_const_zero, add_zero, Pi.add_apply,
    smul_add, Finset.sum_add_distrib]
  abel

theorem isoLinEqX (f : A → Module.Dual R (ℕ →₀ R)) (x : ℕ →₀ R) : isoLin 0 f x = x := by
  simp [isoLinEqSum]

def mvPolynomialDvdAeval (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0) :
    (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R) :=
  LinearEquiv.ofLinearMap (isoLin a f) (isoLin (-a) f)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, isoLinIdentity (fun j k => by simp [h]), add_neg_cancel, isoLinEqX]; rfl)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, isoLinIdentity h, neg_add_cancel, isoLinEqX]; rfl)

def subgroupInProof_66 (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) : stableGL R :=
  ⟨mvPolynomialDvdAeval a f h, hf.mono fun n hn => by simp [mvPolynomialDvdAeval, isoLinEqSum, hn]⟩

theorem subgroupEqSum (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) (x : ℕ →₀ R) :
    (subgroupInProof_66 a f h hf).1 x = x + ∑ k, f k x • a k :=
  isoLinEqSum a f x

theorem subgroupIdentity_4 (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) (ha : ∀ k, a k 0 = 0) (x : ℕ →₀ R) :
    (subgroupInProof_66 a f h hf).1 x 0 = x 0 := by
  rw [subgroupEqSum]
  simp [ha]

theorem finsuppIdentity [DecidableEq A] (v : A → (ℕ →₀ R)) (ψ : A → Module.Dual R (ℕ →₀ R)) (c : A → ℕ)
    (hc : Function.Injective c) (hc0 : ∀ k, c k ≠ 0) (hv0Impl : ∀ k, v k 0 = 0)
    (finsuppSingle_54 : ∀ j, ψ j (Finsupp.single 0 1) = 0) (hvc : ∀ j k, v j (c k) = 0)
    (finsuppSingle_55 : ∀ j k, ψ j (Finsupp.single (c k) 1) = 0) (hd : ∀ j k, ψ j (v k) = if j = k then 1 else 0)
    (hfin : ∀ᶠ n in atTop, ∀ k, ψ k (Finsupp.single n 1) = 0) :
    ∃ g : stableGL R, (∀ x, g.1 x 0 = x 0) ∧ g.1 (Finsupp.single 0 1) = Finsupp.single 0 1 ∧
      ∀ k, g.1 (Finsupp.single (c k) 1) = v k := by
  let f : A → Module.Dual R (ℕ →₀ R) := fun k => Finsupp.lapply (c k)
  have h1 : ∀ j k, f j (v k) = 0 := fun j k => by simp [f, hvc]
  have hf1 : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0 :=
    eventually_all.2 fun k => (eventually_ne_atTop (c k)).mono fun n hn => by
      simp [f, Ne.symm hn]
  have h2 : ∀ j k, ψ j ((fun k => -Finsupp.single (c k) (1 : R)) k) = 0 := fun j k => by simp [finsuppSingle_55]
  let E₁ := subgroupInProof_66 v f h1 hf1
  let E₂ := subgroupInProof_66 (fun k => -Finsupp.single (c k) (1 : R)) ψ h2 hfin
  have hmul : ∀ x, (E₂ * E₁).1 x = E₂.1 (E₁.1 x) := fun x => rfl
  refine ⟨E₂ * E₁, fun x => ?_, ?_, fun k => ?_⟩
  · rw [hmul, subgroupIdentity_4 _ _ _ _ (fun k => by simp [hc0 k]),
      subgroupIdentity_4 _ _ _ _ hv0Impl]
  · rw [hmul, subgroupEqSum, subgroupEqSum]
    simp [f, finsuppSingle_54, hc0]
  · rw [hmul, subgroupEqSum, subgroupEqSum]
    simp [f, Finsupp.single_apply, hc.eq_iff, finsuppSingle_55, hd]

theorem cIdentity_10 {Γ : Type} [Fintype Γ] {E : MixedSampleSpace → Γ} (h : IsUniformLocal E) (c : Γ) : ∃ ω, E ω = c := by
  by_contra hNeInProof
  push Not at hNeInProof
  have hs : {ω | E ω = c} = ∅ := Set.eq_empty_of_forall_notMem fun ω => hNeInProof ω
  have hpos : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨c⟩)
  have h2 := h.2 c
  simp only [ArithmeticProofFramework.ResidueGeometry.eventProbability, hs, MeasureTheory.measureReal_empty] at h2
  exact one_div_ne_zero hpos.ne' h2.symm

theorem matrixPos_7 (A : Type) [Fintype A] (k : A) : 0 < matrixInProof_57 A k ∧ matrixInProof_57 A k ≤ Fintype.card A := by
  have := (Fintype.equivFin A k).isLt
  change 0 < (Fintype.equivFin A k : ℕ) + 1 ∧ (Fintype.equivFin A k : ℕ) + 1 ≤ Fintype.card A
  omega

theorem subgroupZModIff_3 {p m : ℕ} (x : VectorModPow p m) : x ∈ ArithmeticProofFramework.PrimePowerModules.hyp (1 : stableGLModPow p m) 0 ↔ x 0 = 0 := by
  have : ArithmeticProofFramework.PrimePowerModules.hyp (1 : stableGLModPow p m) 0 = Finsupp.supported _ _ ({0}ᶜ : Set ℕ) := by
    rw [Finsupp.supported_eq_span_single]
    rfl
  rw [this, Finsupp.mem_supported]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
  exact ⟨fun h => by_contra fun h0 => h 0 h0 rfl, fun h0 l hl hAlgebraMapNeZero => hl (hAlgebraMapNeZero ▸ h0)⟩

end PrimeSubmoduleCondition_3

theorem zModCIdentity : PrimeSubmoduleCondition_3 := by
  intro p _ m A A' _ _ _ _ Z L _ hLogDerivIdealSheafIterateLePow
  classical
  have hy : ∀ j : A, ∃ y : A' → ZMod (p ^ (m + 1)),
      ∀ k, ∑ β, (L k β : ZMod (p ^ (m + 1))) * y β = if k = j then 1 else 0 := fun j => by
    obtain ⟨ω, hω⟩ := PrimeSubmoduleCondition_3.cIdentity_10 hLogDerivIdealSheafIterateLePow (fun k => if k = j then 1 else 0)
    exact ⟨fun β => Z β ω, fun k => congrFun hω k⟩
  choose y hy using hy
  let c : A → ℕ := fun k => matrixInProof_57 A k + (Fintype.card A + Fintype.card A')
  have hc : Function.Injective c := fun a b h => (matrixInProof_57 A).injective (by simpa [c] using h)
  have hA := PrimeSubmoduleCondition_3.matrixPos_7 A
  have hA' := PrimeSubmoduleCondition_3.matrixPos_7 A'
  have hCNotMemAdjoin : ∀ j k, matrixInProof_57 A j ≠ c k := fun j k => by obtain ⟨-, h⟩ := hA j; obtain ⟨h', -⟩ := hA k; simp only [c]; omega
  have hMatrixNeHA : ∀ β k, matrixInProof_57 A' β ≠ c k := fun β k => by obtain ⟨-, h⟩ := hA' β; obtain ⟨h', -⟩ := hA k; simp only [c]; omega
  obtain ⟨S, hS0, hSe, hS⟩ := PrimeSubmoduleCondition_3.finsuppIdentity (R := ZMod (p ^ (m + 1)))
    (fun k => Finsupp.single (matrixInProof_57 A k) 1) (fun j => Finsupp.lapply (matrixInProof_57 A j)) c hc
    (fun k => by obtain ⟨h, -⟩ := hA k; simp only [c]; omega) (fun k => by simp [(hA k).1.ne'])
    (fun j => by simp [(hA j).1.ne]) (fun j k => by simp [hCNotMemAdjoin j k]) (fun j k => by simp [Ne.symm (hCNotMemAdjoin j k)])
    (fun j k => by simp [Finsupp.single_apply, (matrixInProof_57 A).injective.eq_iff, eq_comm])
    ((eventually_gt_atTop (Fintype.card A)).mono fun n hn k => by
      obtain ⟨-, h⟩ := hA k; simp [Finsupp.single_apply]; omega)
  let v : A → (ℕ →₀ ZMod (p ^ (m + 1))) :=
    fun k => ∑ β, (L k β : ZMod (p ^ (m + 1))) • Finsupp.single (matrixInProof_57 A' β) 1
  let ψ : A → Module.Dual (ZMod (p ^ (m + 1))) (ℕ →₀ ZMod (p ^ (m + 1))) :=
    fun j => ∑ β, y j β • Finsupp.lapply (matrixInProof_57 A' β)
  have hvImpl : ∀ k l, (∀ β, matrixInProof_57 A' β ≠ l) → v k l = 0 := fun k l hl => by
    simp [v, hl]
  have hψ : ∀ j x, ψ j x = ∑ β, y j β * x (matrixInProof_57 A' β) := fun j x => by simp [ψ]
  have submoduleZMod_125 : ∀ k β, v k (matrixInProof_57 A' β) = L k β := fun k β => by
    simp [v, Finsupp.single_apply, (matrixInProof_57 A').injective.eq_iff]
  have hMatrixNeHA_2 : ∀ β, matrixInProof_57 A' β ≠ 0 := fun β => (hA' β).1.ne'
  obtain ⟨T, hT0Impl, hTe, hT⟩ := PrimeSubmoduleCondition_3.finsuppIdentity v ψ c hc
    (fun k => by obtain ⟨h, -⟩ := hA k; simp only [c]; omega) (fun k => hvImpl k 0 hMatrixNeHA_2)
    (fun j => by simp [hψ, hMatrixNeHA_2])
    (fun j k => hvImpl j _ fun β => hMatrixNeHA β k)
    (fun j k => by simp [hψ, fun β => Ne.symm (hMatrixNeHA β k)])
    (fun j k => by
      rw [hψ]
      simp only [submoduleZMod_125, mul_comm (y j _)]
      rw [hy j k]
      by_cases h : j = k
      · subst h; simp
      · simp [h, Ne.symm h])
    ((eventually_gt_atTop (Fintype.card A')).mono fun n hn k => by
      have : ∀ β, n ≠ matrixInProof_57 A' β := fun β => by obtain ⟨-, h⟩ := hA' β; omega
      simp [hψ, this])
  have isIntegralInProof_185 : ∀ k, S.1.symm (Finsupp.single (matrixInProof_57 A k) 1) = Finsupp.single (c k) 1 := fun k =>
    (LinearEquiv.symm_apply_eq _).2 (hS k).symm
  have hInvNonnegIdentity : ∀ x, S.1.symm x 0 = x 0 := fun x => by
    conv_rhs => rw [← LinearEquiv.apply_symm_apply S.1 x]
    exact (hS0 _).symm
  have hg : ∀ x, (T * S⁻¹).1 x = T.1 (S.1.symm x) := fun x => rfl
  have hg0 : ∀ x, (T * S⁻¹).1 x 0 = x 0 := fun x => by rw [hg, hT0Impl, hInvNonnegIdentity]
  refine ⟨T * S⁻¹, ?_, ?_, fun k => ?_⟩
  · refine (hg _).trans ?_
    rw [(LinearEquiv.symm_apply_eq _).2 hSe.symm, hTe]
  · ext x
    simp only [ArithmeticProofFramework.PrimePowerModules.valuationStrictBound, Submodule.mem_map, PrimeSubmoduleCondition_3.subgroupZModIff_3]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hg0 z).trans hz
    · intro hx
      refine ⟨(T * S⁻¹).1.symm x, ?_, LinearEquiv.apply_symm_apply (T * S⁻¹).1 x⟩
      rw [← hg0, LinearEquiv.apply_symm_apply]
      exact hx
  · refine (hg _).trans ?_
    rw [isIntegralInProof_185, hT]

end ArtinLSeries.WittLinearExtension.ModuleRealization

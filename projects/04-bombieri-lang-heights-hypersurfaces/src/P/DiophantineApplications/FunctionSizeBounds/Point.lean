module
public import P.DiophantineApplications.CurveDerivativeSizes.ArithmeticConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields
open Polynomial Arithmetic.V Corollaries.Curves

namespace ArithmeticCondition_373

variable {k F K' : Type} [Field k] [Field F] [Field K'] [Algebra F K']

def pointInProof_9 (z : PointImpl k F) : PointImpl k K' := ⟨z.A, (algebraMap F K').comp z.φ⟩

theorem pointInProof_11 (z : PointImpl k F) (c : k) :
    (pointInProof_9 (K' := K') z).val c = algebraMap F K' (z.val c) := by
  unfold pointInProof_9 PointImpl.val
  split_ifs <;> simp_all

theorem valuationEqOne {K L : Type} [Field K] [Field L] (z : PointImpl K L) : z.val 1 = 1 := by
  simp only [PointImpl.val, z.A.one_mem, ↓reduceDIte]
  exact z.φ.map_one

theorem algebraMapInProof_2 {K L : Type} [Field K] [Field L] (z : PointImpl K L) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  simp only [PointImpl.val, z.A.mul_mem ha hb, ha, hb, ↓reduceDIte, ← map_mul]
  rfl

theorem pointInProof_12 (z : PointImpl k F) (B : k[X]) :
    supportMonomial_8 (pointInProof_9 (K' := K') z) B = (supportMonomial_8 z B).map (algebraMap F K') := by
  simp [supportMonomial_8, Polynomial.map_sum, pointInProof_11]

theorem specPoint (z : PointImpl k F) (G : k[X][X]) (t' y' : K') :
    (spec (pointInProof_9 (K' := K') z) G).evalEval t' y' =
      (spec z G).eval₂ (aeval t' : F[X] →ₐ[F] K').toRingHom y' := by
  simp [spec, evalEval_finsetSum, eval₂_finsetSum, pointInProof_12, evalEval, eval_map_algebraMap]

theorem valueNeZero_147 (z : PointImpl k F) {B : k[X]} (hB : B.Monic) : supportMonomial_8 z B ≠ 0 := by
  intro h
  have hc := congrArg (fun p => p.coeff B.natDegree) h
  have hmem : B.natDegree ∈ B.support := by
    rw [mem_support_iff, hB.coeff_natDegree]
    exact one_ne_zero
  simp [supportMonomial_8, coeff_monomial, hmem, hB.coeff_natDegree, valuationEqOne] at hc

theorem kaehlerDifferentialIdentity_5 (t' x c : K')
    (h : ∀ D' : Derivation ℤ K' K', (∀ a : F, D' (algebraMap F K' a) = 0) → D' x = c * D' t') :
    KaehlerDifferential.D F K' x = c • KaehlerDifferential.D F K' t' := by
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff K' _).mp fun φ => ?_
  have hD := h ((φ.compDer (KaehlerDifferential.D F K')).restrictScalars ℤ) fun a => by simp
  simpa [sub_eq_zero] using hD

end ArithmeticCondition_373

open ArithmeticCondition_373 in
theorem hcoverHstep : ArithmeticCondition_373 := by
  intro hcover hstepImpl k K _ _ _ _ G t y 𝓑 hK hG hcoverHstep_2 hsmImpl Γ''
  subst hcoverHstep_2
  classical
  obtain ⟨Ξ, finiteSet_4, S, N, powerSeriesCoeff_13, hcov⟩ := hcover k K 𝓑.D 𝓑.t hK 𝓑.hOneIdentity 𝓑.CardCarrier 𝓑.s hsmImpl
  let imageUniv_3 : Finset K := Γ'' ∪ finiteSet_4 ∪ Ξ ∪ Ξ.image 𝓑.D ∪ (Finset.univ ×ˢ Ξ).image fun p => 𝓑.s p.1 / 𝓑.D p.2
  obtain ⟨Γ₀, B, hB, -, hst⟩ := hstepImpl k K G 𝓑.t y 𝓑.D hG imageUniv_3
  refine ⟨Γ₀ ∪ S, fun F _ _ z hz K' _ _ t' y' hmodImpl => ?_⟩
  have hz₀ : TendstoHeightPushCondition (pointInProof_9 (K' := K') z) Γ₀ := ⟨fun g hg => hz.1 g (Finset.mem_union_left _ hg), hz.2⟩
  have oneLeExpExp : (spec (pointInProof_9 (K' := K') z) G).evalEval t' y' = 0 := by
    rw [specPoint]
    exact hmodImpl.root
  have hB' : (supportMonomial_8 (pointInProof_9 (K' := K') z) B).eval t' ≠ 0 := by
    rw [pointInProof_12, eval_map_algebraMap]
    exact fun h => hmodImpl.transcendental ⟨_, valueNeZero_147 z hB, h⟩
  obtain ⟨w, hw, hoverImpl, hwt, hwy, hchain⟩ := hst K' (pointInProof_9 z) hz₀ t' y' oneLeExpExp hB'
  have hmem : ∀ g ∈ imageUniv_3, g ∈ w.A := hw.1
  have hd : ∀ g ∈ imageUniv_3, KaehlerDifferential.D F K' (w.val g) = w.val (𝓑.D g) • KaehlerDifferential.D F K' t' :=
    fun g hg => kaehlerDifferentialIdentity_5 t' _ _ fun D' hD' =>
      hchain D' 𝓑.hOneIdentity (fun c => by rw [pointInProof_11]; exact hD' _) g hg
  refine ⟨w, ⟨fun g hg => hmem g (by simp [imageUniv_3, hg]), hw.2⟩, fun c hc => ?_, hwt, hwy, fun a => ?_⟩
  · obtain ⟨h₁, h₂⟩ := hoverImpl c hc
    exact ⟨h₁, h₂.trans (pointInProof_11 z c)⟩
  · refine Submodule.mem_iInf _ |>.mpr fun O => Submodule.mem_iInf _ |>.mpr fun hO => ?_
    have hS : ∀ c ∈ S, w.val (algebraMap k K c) ∈ O := fun c hc => by
      rw [(hoverImpl c (hz.1 c (Finset.mem_union_right _ hc))).2, pointInProof_11]
      exact hO _
    obtain ⟨u, hu, hvalImpl, hsuImpl, -⟩ := (hcov K' w fun g hg => hmem g (by simp [imageUniv_3, hg])).2 O hS
    refine Submodule.subset_span ⟨w.val (𝓑.s a / 𝓑.D u), hsuImpl a, w.val u, (O.valuation_le_one_iff _).mp hvalImpl.le, ?_⟩
    have h₁ : 𝓑.s a / 𝓑.D u ∈ w.A := hmem _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(a, u), Finset.mem_product.mpr ⟨Finset.mem_univ a, hu⟩, rfl⟩))
    have h₂ : 𝓑.D u ∈ w.A := hmem _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)))
    have h₃ : w.val (𝓑.s a / 𝓑.D u) * w.val (𝓑.D u) = w.val (𝓑.s a) := by
      rw [← algebraMapInProof_2 w h₁ h₂, div_mul_cancel₀ _ (powerSeriesCoeff_13 u hu)]
    have h₄ := hd u (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hu)))
    rw [h₄, smul_smul, h₃]

end Arithmetic.CurveFunctionFields

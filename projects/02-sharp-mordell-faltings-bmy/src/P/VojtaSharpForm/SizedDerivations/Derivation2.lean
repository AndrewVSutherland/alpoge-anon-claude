module
public import P.VojtaSharpForm.SizedDerivations.MatrixConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm.ArithmeticCondition_122
open Arithmetic.V.UltrafilterLogDerivatives Submodule

section SubgroupCoreConditionCondition
variable {K κ : Type} [Field K] [CharZero K] [Fintype κ] (f g : κ → K)

def derivationInProof_26 : Derivation ℚ K K →ₗ[K] K where
  toFun := aevalInProof_2 f g
  map_add' v w := by
    simp only [aevalInProof_2, Derivation.add_apply, add_div, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [aevalInProof_2, Derivation.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

@[simp] theorem derivationEqAeval_4 (v : Derivation ℚ K K) : derivationInProof_26 f g v = aevalInProof_2 f g v := rfl

def derivationInProof_28 : Derivation ℚ K K →ₗ[K] Derivation ℚ K K →ₗ[K] K :=
  LinearMap.mk₂ K (submoduleDerivation f g)
    (fun v v' h => by
      simp only [submoduleDerivation, Derivation.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun c v h => by
      simp only [submoduleDerivation, Derivation.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun v h h' => by
      simp only [submoduleDerivation, Derivation.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun c v h => by
      simp only [submoduleDerivation, Derivation.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)

@[simp] theorem derivationEqSubmoduleDerivation (v h : Derivation ℚ K K) : derivationInProof_28 f g v h = submoduleDerivation f g v h := rfl

theorem derivationIdentity_42 (v h : Derivation ℚ K K) : derivationInProof_28 f g h v = -derivationInProof_28 f g v h := by
  simp only [derivationEqSubmoduleDerivation, submoduleDerivation, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
end SubgroupCoreConditionCondition

section Abstract
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]

theorem spanIdentity_106 {ι : Type} [Fintype ι] (φ : M →ₗ[K] K) (b : ι ⊕ Unit → M)
    (h0 : ∀ x, φ (b (.inl x)) = 0) (h1 : φ (b (.inr ())) ≠ 0) :
    span K (Set.range (b ∘ Sum.inl)) = span K (Set.range b) ⊓ LinearMap.ker φ := by
  apply le_antisymm
  · rw [span_le]
    rintro _ ⟨x, rfl⟩
    exact ⟨subset_span ⟨_, rfl⟩, h0 x⟩
  · rintro d ⟨hd, hk⟩
    obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun K).1 hd
    replace hk : φ (∑ i, c i • b i) = 0 := hk
    rw [map_sum, Fintype.sum_sum_type] at hk
    simp only [Finset.univ_unique, Finset.sum_singleton, map_smul, h0, smul_eq_mul, mul_zero,
      Finset.sum_const_zero, zero_add] at hk
    have hc : c (.inr ()) = 0 := (mul_eq_zero.1 hk).resolve_right h1
    rw [Fintype.sum_sum_type]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    change _ + c (.inr ()) • _ ∈ _
    rw [hc, zero_smul, add_zero]
    exact sum_mem fun x _ => smul_mem _ _ (subset_span ⟨x, rfl⟩)

theorem spanEqW {ι : Type} (φ : M →ₗ[K] K) (W : Submodule K M) (b : ι ⊕ Unit → M)
    (hH : span K (Set.range (b ∘ Sum.inl)) = W ⊓ LinearMap.ker φ) (hW : b (.inr ()) ∈ W)
    (h1 : φ (b (.inr ())) ≠ 0) : span K (Set.range b) = W := by
  apply le_antisymm
  · rw [span_le]
    rintro _ ⟨x | u, rfl⟩
    · exact (hH ▸ subset_span ⟨x, rfl⟩ : b (.inl x) ∈ W ⊓ LinearMap.ker φ).1
    · exact hW
  · intro d hd
    have hk : d - (φ d / φ (b (.inr ()))) • b (.inr ()) ∈ W ⊓ LinearMap.ker φ :=
      ⟨W.sub_mem hd (W.smul_mem _ hW), by
        show φ _ = 0
        rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ h1, sub_self]⟩
    rw [← hH] at hk
    have := add_mem (span_mono (Set.range_comp_subset_range Sum.inl b) hk)
      (smul_mem _ (φ d / φ (b (.inr ()))) (subset_span ⟨.inr (), rfl⟩ : b (.inr ()) ∈ span K (Set.range b)))
    simpa using this

theorem linearIndependentInProof_18 {ι : Type} [Fintype ι] (φ : M →ₗ[K] K) (b : ι ⊕ Unit → M)
    (hl : LinearIndependent K (b ∘ Sum.inl)) (h0 : ∀ x, φ (b (.inl x)) = 0) (h1 : φ (b (.inr ())) ≠ 0) :
    LinearIndependent K b := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hk := congrArg φ hc
  rw [map_sum, Fintype.sum_sum_type, map_zero] at hk
  simp only [Finset.univ_unique, Finset.sum_singleton, map_smul, h0, smul_eq_mul, mul_zero,
    Finset.sum_const_zero, zero_add] at hk
  have hu : c (.inr ()) = 0 := (mul_eq_zero.1 hk).resolve_right h1
  rw [Fintype.sum_sum_type] at hc
  simp only [Finset.univ_unique, Finset.sum_singleton] at hc
  change _ + c (.inr ()) • _ = _ at hc
  rw [hu, zero_smul, add_zero] at hc
  have hx := Fintype.linearIndependent_iff.1 hl (fun x => c (.inl x)) hc
  rintro (x | u)
  · exact hx x
  · exact hu

variable (B : M →ₗ[K] M →ₗ[K] K)

theorem spanIff_4 {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂] (b : ι₁ ⊕ ι₂ → M)
    (hradImpl : ∀ a y, B (b (.inl a)) (b y) = 0) (hdetImpl : (Matrix.of fun c c' => B (b (.inr c)) (b (.inr c'))).det ≠ 0)
    (d : M) : d ∈ span K (Set.range (b ∘ Sum.inl)) ↔
      d ∈ span K (Set.range b) ∧ ∀ x ∈ span K (Set.range b), B d x = 0 := by
  constructor
  · intro hd
    refine ⟨span_mono (Set.range_comp_subset_range _ _) hd, fun x hx => ?_⟩
    obtain ⟨α, rfl⟩ := (mem_span_range_iff_exists_fun K).1 hd
    obtain ⟨γ, rfl⟩ := (mem_span_range_iff_exists_fun K).1 hx
    simp [map_sum, map_smul, hradImpl]
  · rintro ⟨hd, h⟩
    obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun K).1 hd
    have hβ : Matrix.vecMul (fun k => c (.inr k)) (Matrix.of fun c c' => B (b (.inr c)) (b (.inr c'))) = 0 := by
      funext c'
      have := h (b (.inr c')) (subset_span ⟨_, rfl⟩)
      rw [map_sum, LinearMap.sum_apply, Fintype.sum_sum_type] at this
      simpa [Matrix.vecMul, dotProduct, hradImpl] using this
    have h0 := Matrix.eq_zero_of_vecMul_eq_zero hdetImpl hβ
    rw [Fintype.sum_sum_type]
    have : ∑ k, c (.inr k) • b (.inr k) = 0 := by
      simp [show ∀ k, c (.inr k) = 0 from fun k => congrFun h0 k]
    rw [this, add_zero]
    exact sum_mem fun a _ => smul_mem _ _ (subset_span ⟨a, rfl⟩)

theorem matrixNeZero_4 {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂] (b : ι₁ ⊕ ι₂ → M)
    (hb : LinearIndependent K b)
    (hR : ∀ d, d ∈ span K (Set.range (b ∘ Sum.inl)) ↔
      d ∈ span K (Set.range b) ∧ ∀ x ∈ span K (Set.range b), B d x = 0)
    (hanti : ∀ x ∈ span K (Set.range b), ∀ y ∈ span K (Set.range b), B y x = -B x y) :
    (Matrix.of fun c c' => B (b (.inr c)) (b (.inr c'))).det ≠ 0 := by
  intro hdetImpl
  obtain ⟨β, filterInProof_54, hβ⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdetImpl
  have hdSImpl : ∑ k, β k • b (.inr k) ∈ span K (Set.range b) :=
    sum_mem fun k _ => smul_mem _ _ (subset_span ⟨_, rfl⟩)
  have hdR : ∑ k, β k • b (.inr k) ∈ span K (Set.range (b ∘ Sum.inl)) := by
    refine (hR _).2 ⟨hdSImpl, fun x hx => ?_⟩
    obtain ⟨γ, rfl⟩ := (mem_span_range_iff_exists_fun K).1 hx
    have h1 : ∀ a, B (∑ k, β k • b (.inr k)) (b (.inl a)) = 0 := fun a => by
      rw [hanti _ (subset_span ⟨_, rfl⟩) _ hdSImpl, neg_eq_zero]
      exact ((hR _).1 (subset_span ⟨a, rfl⟩ : (b ∘ Sum.inl) a ∈ span K (Set.range (b ∘ Sum.inl)))).2 _ hdSImpl
    have h2 : ∀ k', B (∑ k, β k • b (.inr k)) (b (.inr k')) = 0 := fun k' => by
      have := congrFun hβ k'
      simpa [Matrix.vecMul, dotProduct, map_sum, map_smul] using this
    rw [map_sum, Fintype.sum_sum_type]
    simp only [map_smul, h1, h2, smul_zero, Finset.sum_const_zero, add_zero]
  have hdisj := (linearIndependent_sum.1 hb).2.2
  have hd0Impl := Submodule.disjoint_def.1 hdisj _ hdR (sum_mem fun k _ => smul_mem _ _ (subset_span ⟨k, rfl⟩))
  exact filterInProof_54 (funext fun k => Fintype.linearIndependent_iff.1 (linearIndependent_sum.1 hb).2.1 β hd0Impl k)

theorem spanIffMul {μ : Type} [Fintype μ] (φ : M →ₗ[K] K) (v : μ → M) {a₀ : μ} (ha₀ : φ (v a₀) ≠ 0)
    (d : M) : (∀ x ∈ span K (Set.range v) ⊓ LinearMap.ker φ, B d x = 0) ↔
      ∀ a b, B d (v a) * φ (v b) - B d (v b) * φ (v a) = 0 := by
  constructor
  · intro h a b
    have hx : φ (v b) • v a - φ (v a) • v b ∈ span K (Set.range v) ⊓ LinearMap.ker φ :=
      ⟨sub_mem (smul_mem _ _ (subset_span ⟨a, rfl⟩)) (smul_mem _ _ (subset_span ⟨b, rfl⟩)), by
        show φ _ = 0
        rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        ring⟩
    have := h _ hx
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
    linear_combination this
  · rintro h x ⟨hxW, hx0⟩
    obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun K).1 hxW
    replace hx0 : φ (∑ a, c a • v a) = 0 := hx0
    rw [map_sum] at hx0
    simp only [map_smul, smul_eq_mul] at hx0
    have key : φ (v a₀) * B d (∑ a, c a • v a) = 0 := by
      rw [map_sum, Finset.mul_sum]
      calc ∑ a, φ (v a₀) * B d (c a • v a)
          = ∑ a, B d (v a₀) * (c a * φ (v a)) :=
            Finset.sum_congr rfl fun a _ => by
              rw [map_smul, smul_eq_mul]
              linear_combination c a * h a a₀
        _ = 0 := by rw [← Finset.mul_sum, hx0, mul_zero]
    exact (mul_eq_zero.1 key).resolve_left ha₀
end Abstract

end Arithmetic.V.SharpForm.ArithmeticCondition_122

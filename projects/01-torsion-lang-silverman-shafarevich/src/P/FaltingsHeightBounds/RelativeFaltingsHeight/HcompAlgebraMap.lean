module
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.IntermediateFieldAlgebraicClosure

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open scoped TensorProduct

variable {K L E E' : Type} [Field K] [Field L] [Algebra K L] [Field E] [Algebra K E] [Field E']
  [Algebra L E'] [Algebra K E'] [IsScalarTower K L E']

private def commutesInProof (φ : E →+* E') (hφ : ∀ r : K, φ (algebraMap K E r) = algebraMap K E' r) :
    E →ₐ[K] E' :=
  { φ with commutes' := hφ }

private def tensorProductProductMap_3 (φ : E →+* E')
    (hφ : ∀ r : K, φ (algebraMap K E r) = algebraMap K E' r) : E ⊗[K] L →ₐ[K] E' :=
  Algebra.TensorProduct.productMap (commutesInProof φ hφ) (IsScalarTower.toAlgHom K L E')

private theorem algebraMapInProof_128 (φ : E →+* E')
    (hφ : ∀ r : K, φ (algebraMap K E r) = algebraMap K E' r) (x : E) (l : L) :
    tensorProductProductMap_3 (L := L) φ hφ (x ⊗ₜ l) = φ x * algebraMap L E' l :=
  rfl

private theorem injectiveInProof_203 (φ : E →+* E')
    (hφ : ∀ r : K, φ (algebraMap K E r) = algebraMap K E' r)
    (hli : ∀ (n : ℕ) (x : Fin n → E), LinearIndependent K x → LinearIndependent L (φ ∘ x)) :
    Function.Injective (tensorProductProductMap_3 (L := L) φ hφ) := by
  classical
  set cardFactorial_2 := Module.Basis.ofVectorSpace K E
  have hind : LinearIndependent L (φ ∘ cardFactorial_2) := by
    rw [linearIndependent_iff_finset_linearIndependent]
    intro s
    have := hli s.card (cardFactorial_2 ∘ Subtype.val ∘ s.equivFin.symm)
      ((cardFactorial_2.linearIndependent.comp _ Subtype.val_injective).comp _ s.equivFin.symm.injective)
    exact (linearIndependent_equiv s.equivFin.symm).mp this
  set eq := TensorProduct.equivFinsuppOfBasisLeft (N := L) cardFactorial_2
  have hsingle : ∀ i (n : L), eq.symm (Finsupp.single i n) = cardFactorial_2 i ⊗ₜ n := by
    intro i n
    rw [LinearEquiv.symm_apply_eq]
    simp [eq]
  have key : ∀ f, tensorProductProductMap_3 φ hφ (eq.symm f) = Finsupp.linearCombination L (φ ∘ cardFactorial_2) f := by
    intro f
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
    | single i n =>
      rw [hsingle, algebraMapInProof_128, Finsupp.linearCombination_single, Algebra.smul_def,
        mul_comm]
      rfl
  intro x y h
  apply eq.injective
  apply hind
  rw [← key, ← key, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, h]

private theorem surjectiveInProof_53 [FiniteDimensional K L] (φ : E →+* E')
    (hφ : ∀ r : K, φ (algebraMap K E r) = algebraMap K E' r)
    (hgen : Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φ) = ⊤) :
    Function.Surjective (tensorProductProductMap_3 (L := L) φ hφ) := by
  let : Algebra E E' := φ.toAlgebra
  have : IsScalarTower K E E' := IsScalarTower.of_algebraMap_eq fun r => (hφ r).symm
  have hint : ∀ y ∈ Set.range (algebraMap L E'), IsAlgebraic E y := by
    rintro _ ⟨l, rfl⟩
    have : IsIntegral K (algebraMap L E' l) :=
      (Algebra.IsIntegral.isIntegral l).map (IsScalarTower.toAlgHom K L E')
    exact this.tower_top.isAlgebraic
  have htop : IntermediateField.adjoin E (Set.range (algebraMap L E')) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    rw [← IntermediateField.mem_toSubfield, IntermediateField.adjoin_toSubfield, Set.union_comm]
    exact hgen ▸ Subfield.mem_top y
  intro y
  have hy : y ∈ Algebra.adjoin E (Set.range (algebraMap L E')) := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic hint, htop]
    trivial
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact ⟨1 ⊗ₜ l, by rw [algebraMapInProof_128, map_one, one_mul]⟩
  | algebraMap x => exact ⟨x ⊗ₜ 1, by rw [algebraMapInProof_128, map_one, mul_one]; rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a * b, map_mul _ _ _⟩

omit [Algebra K E'] [IsScalarTower K L E'] in
theorem hcompAlgebraMap : FiniteDimensionalIsGaloisCondition_3 := by
  intro K L E E' _ _ _ _ _ _ _ _ _ φ hcomp e he
  obtain ⟨h1, h2, h3⟩ := hcomp
  let : Algebra K E' := ((algebraMap L E').comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L E' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hφ : ∀ r : K, φ (algebraMap K E r) = algebraMap K E' r := fun r => RingHom.congr_fun h1 r
  have isAlgebraicInProof_149 : (algebraMap K E).toAlgebra = ‹Algebra K E› := Algebra.algebra_ext _ _ fun _ => rfl
  have hLE : (algebraMap L E').toAlgebra = ‹Algebra L E'› := Algebra.algebra_ext _ _ fun _ => rfl
  rw [isAlgebraicInProof_149, hLE] at h2
  set ψ := tensorProductProductMap_3 (L := L) φ hφ
  have hbij : Function.Bijective ψ :=
    ⟨injectiveInProof_203 φ hφ h2, surjectiveInProof_53 φ hφ h3⟩
  set Ψ := AlgEquiv.ofBijective ψ hbij
  let Γ : Gal(L/K) → E' ≃ₐ[K] E' := fun γ =>
    Ψ.symm.trans ((Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[K] E) γ).trans Ψ)
  have hΓ : ∀ γ t, Γ γ (ψ t) = ψ (Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[K] E) γ t) := by
    intro γ t
    have : Ψ.symm (ψ t) = t := Ψ.symm_apply_apply t
    simp only [Γ, AlgEquiv.trans_apply, this]
    rfl
  have hCongrApply : ∀ γ x, Γ γ (φ x) = φ x := by
    intro γ x
    have : φ x = ψ (x ⊗ₜ 1) := by rw [algebraMapInProof_128, map_one, mul_one]
    rw [this, hΓ, Algebra.TensorProduct.congr_apply]
    simp
  have hQuotientEqCircleMap : ∀ γ l, Γ γ (algebraMap L E' l) = algebraMap L E' (γ l) := by
    intro γ l
    have : algebraMap L E' l = ψ (1 ⊗ₜ l) := by rw [algebraMapInProof_128, map_one, one_mul]
    rw [this, hΓ, Algebra.TensorProduct.congr_apply]
    simp [ψ, algebraMapInProof_128]
  have hfix : ∀ γ, Γ γ e = e := by
    intro γ
    have hc : AlgebraMapRangeCondition_2 (L := L) φ (Γ γ).toRingEquiv := by
      unfold AlgebraMapRangeCondition_2
      exact ⟨hCongrApply γ, fun a => ⟨γ a, (hQuotientEqCircleMap γ a).symm⟩⟩
    exact he _ hc
  have hsum : ∀ t, ∑ γ : Gal(L/K), ψ (Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[K] E) γ t) ∈
      Set.range φ := by
    intro t
    induction t with
    | tmul x l =>
      refine ⟨x * algebraMap K E (Algebra.trace K L l), ?_⟩
      have htermImpl : ∀ γ : Gal(L/K),
          ψ (Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[K] E) γ (x ⊗ₜ l)) =
            φ x * algebraMap L E' (γ l) := by
        intro γ
        rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
        rfl
      rw [Finset.sum_congr rfl fun γ _ => htermImpl γ, ← Finset.mul_sum, ← map_sum,
        ← trace_eq_sum_automorphisms, map_mul, hφ, ← IsScalarTower.algebraMap_apply]
    | add a b ha hb =>
      obtain ⟨x, hx⟩ := ha
      obtain ⟨y, hy⟩ := hb
      exact ⟨x + y, by simp only [map_add, Finset.sum_add_distrib, hx, hy]⟩
  obtain ⟨l₀, hl₀⟩ := Algebra.trace_surjective K L 1
  obtain ⟨t, ht⟩ := hbij.2 (algebraMap L E' l₀ * e)
  have heImpl : e = ∑ γ : Gal(L/K), Γ γ (algebraMap L E' l₀ * e) := by
    simp only [map_mul, hQuotientEqCircleMap, hfix, ← Finset.sum_mul, ← map_sum]
    rw [← trace_eq_sum_automorphisms, hl₀, map_one, map_one, one_mul]
  rw [heImpl, ← ht]
  simp only [hΓ]
  exact hsum t

end Arithmetic.AbelianHeights

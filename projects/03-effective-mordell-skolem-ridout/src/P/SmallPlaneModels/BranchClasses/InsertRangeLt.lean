module
public import P.SmallPlaneModels.BranchClasses.QuotientIdeal
public import P.SmallPlaneModels.BranchClasses.BranchHUinv
public import P.SmallPlaneModels.SectionLatticeNorms.SizeSizeZero
import P.SmallPlaneModels.AdmissibleFamilies.ComputableArithmetic

@[expose] public section

noncomputable section

open ArithmeticProofFramework NumberField Module AbcStatement Arithmetic.V.EffectiveForm
open Arithmetic.modularFormCard (logDiscr)

namespace Arithmetic.CurveReduction

variable {Γ : ℕ → ℕ} {F φ : Type} [Field F] [NumberField F] [Finite φ] {J : ℝ}

theorem mvPolynomialLtPow (hΓ : MvPolynomialCardCondition_11 Γ) {ι : Type} [Finite ι] {x : ι → F} {i b : ℕ}
    (hd : finrank ℚ F ≤ Γ^[i] b) (hJImpl : 1 ≤ J) (hι : Nat.card ι ≤ Γ^[i] b) (hφ : Nat.card φ ≤ Γ^[i] b)
    (h₀ : 0 ∈ Set.range x) {Z : φ → Set (MvPolynomial ι ℤ)} {β : φ → MvPolynomial ι ℤ}
    (hZImpl : ∀ f, ∀ r ∈ Z f, (mvPolynomialInProof_386 ι).size r ≤ Γ^[i] b ∧ MvPolynomial.aeval x r ∈ Set.range x ∧
      (sizeMax F J).size (MvPolynomial.aeval x r) ≤ Γ^[i] b)
    (hβ : ∀ f, (mvPolynomialInProof_386 ι).size (β f) ≤ Γ^[i] b ∧ MvPolynomial.aeval x (β f) ∈ Set.range x ∧
      (sizeMax F J).size (MvPolynomial.aeval x (β f)) ≤ Γ^[i] b ∧ MvPolynomial.aeval x (β f) ≠ 0)
    (idealSpan_48 : PrimeSubmoduleCondition_6 (Γ^[i] b)
      (fun f => Ideal.Quotient.mk (Ideal.span (mvPolynomialInProof_659 x (Γ^[i + 2] b))) '' Z f)
      fun f => Ideal.Quotient.mk (Ideal.span (mvPolynomialInProof_659 x (Γ^[i + 2] b))) (β f))
    (u : InfinitePlace F → φ) (w : FinitePlace F → φ) (hD : logDiscr F ≤ J / (Γ^[i + 3] b : ℕ))
    (hw : ∀ l, ∀ r ∈ Z (w l), l (MvPolynomial.aeval x r) ≤ 1)
    (hu : ∀ v, ∀ r ∈ Z (u v), v (MvPolynomial.aeval x r) ≤ Real.exp (J / (Γ^[i + 3] b : ℕ))) :
    infinitePlaceMult_2 (fun f => MvPolynomial.aeval x (β f)) u w < J / (Γ^[i + 2] b : ℕ) := by
  classical
  have hG := hΓ.1
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype φ := Fintype.ofFinite φ
  set I := Ideal.span (mvPolynomialInProof_659 x (Γ^[i + 2] b))
  have hX : ∀ l r, (mvPolynomialInProof_386 ι).size r ≤ Γ^[i] b → MvPolynomial.aeval x r = x l →
      Ideal.Quotient.mk I (MvPolynomial.X l) = Ideal.Quotient.mk I r :=
    fun l r hr hrlImpl => (idealQuotient_7 x (Γ^[i + 2] b)).eq hG (i := i + 1) ((mvPolynomialLeOne_19 l).trans hG.logBound_2)
      (hG.up hr (by omega)) (by simp [hrlImpl])
  have hback : ∀ l r, Ideal.Quotient.mk I (MvPolynomial.X l) = Ideal.Quotient.mk I r →
      x l = MvPolynomial.aeval x r := fun l r h => by
    have h' := mvPolynomialEqZero_43 x (Γ^[i + 2] b) _ (Ideal.Quotient.eq.1 h)
    rwa [map_sub, MvPolynomial.aeval_X, sub_eq_zero] at h'
  choose β' hβ' using fun f => (hβ f).2.1
  obtain ⟨o, ho⟩ := h₀
  let z : φ → ι → ι := fun f l =>
    if ∃ r ∈ Z f, Ideal.Quotient.mk I (MvPolynomial.X l) = Ideal.Quotient.mk I r then l else o
  have hzlImpl : ∀ f l, (∃ r ∈ Z f, Ideal.Quotient.mk I (MvPolynomial.X l) = Ideal.Quotient.mk I r) → z f l = l :=
    fun f l h => by simp only [z, h, ↓reduceIte]
  have hz : ∀ f l, x (z f l) = 0 ∨ ∃ r ∈ Z f, x (z f l) = MvPolynomial.aeval x r := fun f l => by
    by_cases h : ∃ r ∈ Z f, Ideal.Quotient.mk I (MvPolynomial.X l) = Ideal.Quotient.mk I r
    · obtain ⟨r, hr, hlr⟩ := h
      exact Or.inr ⟨r, hr, by rw [hzlImpl f l ⟨r, hr, hlr⟩]; exact hback l r hlr⟩
    · exact Or.inl (by simp only [z, h, ↓reduceIte, ho])
  have hJ0Impl : (0 : ℝ) ≤ J := by linarith
  have hFinrankIdentity : ∀ y : F, (sizeMax F J).size y ≤ Γ^[i] b → ht y ≤ ((Γ^[i + 2] b : ℕ) : ℝ) * J := fun y hy => by
    rw [sizeMaxIffMax, max_eq_right hJImpl] at hy
    exact hy.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hG.powLeSize (by omega) le_rfl)) hJ0Impl)
  have hs : Γ (Γ^[i + 2] b) = Γ^[i + 3] b := (Function.iterate_succ_apply' Γ (i + 2) b).symm
  have hpf : PrimeSubfieldCondition_8 I z β' (Γ^[i + 2] b) := by
    refine PrimeSubmoduleCondition_6.mvPolynomialIdeal_7 (Z := fun f => Ideal.Quotient.mk I '' Z f) ?_ ?_
    · intro p _ hp x₀
      obtain ⟨Φ, mvPowerSeriesConstantCoeff_4, hΦ⟩ := idealSpan_48.mono (hG.powLeSize (by omega) le_rfl) p hp x₀
      exact ⟨Φ, mvPowerSeriesConstantCoeff_4, fun f => by dsimp only; rw [hX (β' f) (β f) (hβ f).1 (hβ' f).symm]; exact hΦ f⟩
    · rintro f _ ⟨r, hr, rfl⟩
      obtain ⟨l, hl⟩ := (hZImpl f r hr).2.1
      have hlr := hX l r (hZImpl f r hr).1 hl.symm
      exact ⟨l, by dsimp only; rw [hzlImpl f l ⟨r, hr, hlr⟩]; exact hlr⟩
  have key := hΓ.2 ι ι φ (mvPolynomialInProof_659 x (Γ^[i + 2] b)) z β' (Γ^[i + 2] b)
    (lt_of_lt_of_le Nat.one_pos hG.logBound_2) (by rw [← Nat.card_eq_fintype_card]; exact hG.up hι (by omega))
    (by rw [← Nat.card_eq_fintype_card]; exact hG.up hι (by omega))
    (by rw [← Nat.card_eq_fintype_card]; exact hG.up hφ (by omega)) (fun q hq => hq.1) hpf F
    (hG.up hd (by omega)) J x u w (by rw [hs]; exact hD) (mvPolynomialEqZero_43 x _)
    (fun f l => (hz f l).elim (fun h => hFinrankIdentity _ (by rw [h]; simp))
      fun ⟨r, hr, h⟩ => hFinrankIdentity _ (by rw [h]; exact (hZImpl f r hr).2.2))
    (fun f => hFinrankIdentity _ (by rw [hβ' f]; exact (hβ f).2.2.1)) (fun f => by rw [hβ' f]; exact (hβ f).2.2.2)
    (fun l k => (hz (w l) k).elim (fun h => by rw [h]; simp) fun ⟨r, hr, h⟩ => by rw [h]; exact hw l r hr)
    (fun v k => (hz (u v) k).elim (fun h => by rw [h]; simpa using (Real.exp_pos _).le)
      fun ⟨r, hr, h⟩ => by rw [h, hs]; exact hu v r hr)
  have e : (fun f => MvPolynomial.aeval x (β f)) = fun f => x (β' f) := funext fun f => (hβ' f).symm
  rw [e]
  exact key

theorem insertRangeLt (hΓ : MvPolynomialCardCondition_11 Γ) {i b : ℕ} (hb : 0 < b) (hd : finrank ℚ F ≤ Γ^[i] b)
    (hJImpl : 1 ≤ J) (hφ : Nat.card φ ≤ Γ^[i] b) {Z : φ → Set F} {β : φ → F} {W : Set F}
    (hW : W.encard ≤ (Γ^[i] b : ℕ)) (hcard : ∀ f, (Z f).encard ≤ (Γ^[i] b : ℕ))
    (hZImpl : ∀ f, ∀ z ∈ Z f, (sizeMax F J).size z ≤ Γ^[i] b) (hβ : ∀ f, (sizeMax F J).size (β f) ≤ Γ^[i] b)
    (hβ₀ : ∀ f, β f ≠ 0)
    (hlift : ∀ (R : Type) [CommRing R] (ν : ProjectiveVarietiesCondition_2 R) (ρ : R →+* F), ν.SymplecticGroupElimCondition ρ W →
      ∃ (Z₀ : φ → Set R) (β₀ : φ → R), (∀ f, ρ '' Z₀ f = Z f) ∧ (∀ f, ρ (β₀ f) = β f) ∧
        (∀ f, ∀ r ∈ Z₀ f, ν.size r ≤ Γ^[i] b) ∧ (∀ f, ν.size (β₀ f) ≤ Γ^[i] b) ∧
        ∀ (A : Type) [CommRing A] (π : R →+* A), UnivSupCondition_2 ν (Γ^[i] b) π ρ →
          PrimeSubmoduleCondition_6 (Γ^[i] b) (fun f => π '' Z₀ f) fun f => π (β₀ f))
    (u : InfinitePlace F → φ) (w : FinitePlace F → φ) (hD : logDiscr F ≤ J / jump Γ b) (hi : i ≤ 1000)
    (hw : ∀ l, ∀ z ∈ Z (w l), l z ≤ 1) (hu : ∀ v, ∀ z ∈ Z (u v), v z ≤ Real.exp (J / jump Γ b)) :
    infinitePlaceMult_2 β u w < J / b := by
  classical
  have hG := hΓ.1
  let L : Set F := insert 0 (W ∪ (⋃ f, Z f) ∪ Set.range β)
  have hL : L.encard ≤ (Γ^[i + 4] b : ℕ) :=
    hG.insertLePow 0 (hG.encardLePow (hG.encardLePow (hG.encardLePow_2 hW (by omega))
      (hG.encardLeCard hφ hcard)) (hG.encardLePow_2 (hG.rangeLeG hφ β) (by omega)))
  have : Finite L := (Set.finite_of_encard_le_coe hL).to_subtype
  have hZModEqBy_3 : Nat.card L ≤ Γ^[i + 4] b := by
    rw [Nat.card_coe_set_eq]
    exact (Set.encard_le_coe_iff_finite_ncard_le.1 hL).2
  have withTopInProof_6 : ∀ z ∈ W, z ∈ L := fun z hz => by simp [L, hz]
  have hLocIdentity_6 : ∀ f, ∀ z ∈ Z f, z ∈ L := fun f z hz => by
    simp only [L, Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion]
    exact Or.inr (Or.inl (Or.inr ⟨f, hz⟩))
  have hMulMemLattice_3 : ∀ f, β f ∈ L := fun f => by simp [L]
  have hreach : (mvPolynomialInProof_386 L).SymplecticGroupElimCondition
      (MvPolynomial.aeval (Subtype.val : L → F) : MvPolynomial L ℤ →ₐ[ℤ] F).toRingHom W :=
    fun z hz => ⟨MvPolynomial.X ⟨z, withTopInProof_6 z hz⟩, mvPolynomialLeOne_19 _, by simp⟩
  obtain ⟨Z₀, β₀, hCoeffConditionIdentity_3, hHliftMvPolynomial, hZs, hSStrictBound, idealSpan_48⟩ := hlift (MvPolynomial L ℤ) (mvPolynomialInProof_386 L) _ hreach
  have hmem : ∀ f, ∀ r ∈ Z₀ f, MvPolynomial.aeval (Subtype.val : L → F) r ∈ Z f := fun f r hr => by
    rw [← hCoeffConditionIdentity_3 f]
    exact Set.mem_image_of_mem _ hr
  have hJ0Impl : (0 : ℝ) ≤ J := by linarith
  have lamTop : Γ^[i + 7] b ≤ jump Γ b := hG.xLeEffectiveForm (le_trans (by omega : i + 7 ≤ 1007) (by norm_num)) le_rfl
  have hpos : (0 : ℝ) < (Γ^[i + 7] b : ℕ) := Nat.cast_pos.2 (lt_of_lt_of_le Nat.one_pos hG.logBound_2)
  have hdivImpl : J / (jump Γ b : ℕ) ≤ J / (Γ^[i + 7] b : ℕ) :=
    div_le_div_of_nonneg_left hJ0Impl hpos (Nat.cast_le.2 lamTop)
  have key := mvPolynomialLtPow (i := i + 4) hΓ (x := (Subtype.val : L → F)) (Z := Z₀) (β := β₀)
    (hG.up hd (by omega)) hJImpl hZModEqBy_3 (hG.up hφ (by omega)) ⟨⟨0, Set.mem_insert _ _⟩, rfl⟩
    (fun f r hr => ⟨hG.up (hZs f r hr) (by omega), ⟨⟨_, hLocIdentity_6 f _ (hmem f r hr)⟩, rfl⟩,
      hG.up (hZImpl f _ (hmem f r hr)) (by omega)⟩)
    (fun f => by
      have e : MvPolynomial.aeval (Subtype.val : L → F) (β₀ f) = β f := hHliftMvPolynomial f
      rw [e]
      exact ⟨hG.up (hSStrictBound f) (by omega), ⟨⟨β f, hMulMemLattice_3 f⟩, rfl⟩, hG.up (hβ f) (by omega), hβ₀ f⟩)
    ((idealSpan_48 _ (Ideal.Quotient.mk _) ((idealQuotient_7 _ _).mono (hG.powLeSize (by omega) le_rfl))).mono
      (hG.powLeSize (by omega) le_rfl))
    u w (hD.trans hdivImpl) (fun l r hr => hw l _ (hmem _ r hr))
    fun v r hr => (hu v _ (hmem _ r hr)).trans (Real.exp_le_exp.2 hdivImpl)
  have e : (fun f => MvPolynomial.aeval (Subtype.val : L → F) (β₀ f)) = β := funext hHliftMvPolynomial
  rw [e] at key
  exact key.trans_le (div_le_div_of_nonneg_left hJ0Impl (Nat.cast_pos.2 hb) (Nat.cast_le.2 (hG.bLePow _ b)))

end Arithmetic.CurveReduction

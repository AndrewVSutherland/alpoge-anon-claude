import P.ShafarevichVarieties.AlternantForms.DeriveConstantRatioFlowData
import P.ShafarevichVarieties.AlternantForms.MvPolynomialEqCoeff

set_option autoImplicit false

noncomputable section

open MvPolynomial SmoothHypersurfaces

namespace ProjectiveVarieties

theorem matrixHprimMap : InrGtFlowData → EtaleCoordinatesSourceCondition_2 → CharZeroValuationSubringCondition_14 := by
  intro k matrixInProof s N n d a b L _ _ O F hExpIdentity_4 hprim f
  classical
  obtain ⟨G, hFG, hG⟩ := matrixInProof s N n d a b L _ hExpIdentity_4
  obtain ⟨⟨e, -, he⟩, hImageEqBy_2⟩ := k.valueEqZero_11 s N d
  have hinj : Function.Injective O.subtype := Subtype.val_injective
  have hmul : SupportElimInrCondition d F := by
    have h := hExpIdentity_4.valueEqZero_17
    unfold SupportElimInrCondition at h ⊢
    rwa [support_map_of_injective _ hinj] at h
  have hmapImpl : ∀ β, map O.subtype (valueEqZero_11 d F β) = valueEqZero_11 d (map O.subtype F) β := fun β => by
    refine MvPolynomial.ext _ _ fun α => ?_
    rw [coeff_map, he, he, coeff_map]
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨β, rfl⟩ := hx
      refine ⟨?_, (hImageEqBy_2 O F hmul).1 β⟩
      rw [hmapImpl]
      exact (k.sat N L _).1 (Ideal.subset_span ⟨β, rfl⟩)
    | zero => exact ⟨by rw [map_zero]; exact Ideal.zero_mem _, isHomogeneous_zero _ _ _⟩
    | add x y _ _ hx hy => exact ⟨by rw [map_add]; exact Ideal.add_mem _ hx.1 hy.1, hx.2.add hy.2⟩
    | smul c x _ hx =>
      rw [smul_eq_C_mul]
      exact ⟨by rw [map_mul]; exact Ideal.mul_mem_left _ _ hx.1, hx.2.C_mul c⟩
  · rintro ⟨hf, hfd⟩
    have differentiableAtInProof_33 : ∀ j, (G j).IsHomogeneous d := fun j => ((hG _).1 (Submodule.subset_span ⟨j, rfl⟩)).2
    obtain ⟨-, -, -, -, h5, h6Impl, -⟩ := k.inrGt_2 s N d L G differentiableAtInProof_33
    have hNeInProof : inrGt_2 G ≠ 0 := hFG ▸ hExpIdentity_4.ne
    have hli : ∀ u : Fin (s + 1) → L, ∑ j, u j • G j = 0 → u = 0 := fun u hu => by
      funext j
      have h1 := h6Impl (Matrix.updateRow 1 j u)
      have h2 := h6Impl (Matrix.updateRow 1 j 0)
      have h3 : (fun j' => ∑ i, Matrix.updateRow (1 : Matrix (Fin (s + 1)) (Fin (s + 1)) L) j u j' i • G i) =
          fun j' => ∑ i, Matrix.updateRow (1 : Matrix (Fin (s + 1)) (Fin (s + 1)) L) j 0 j' i • G i := by
        funext j'
        by_cases hj : j' = j
        · subst hj
          simp [hu]
        · simp only [Matrix.updateRow_ne hj]
      rw [h3, h2, SubgroupEqDivIffTheory.matrixIdentity_726, SubgroupEqDivIffTheory.matrixIdentity_726] at h1
      exact (C_injective _ _ (mul_right_cancel₀ hNeInProof h1)).symm
    have hfin : (Set.range fun α : Fin (s + 1) → Fin N →₀ ℕ =>
        (Matrix.of fun j l => (G j).coeff (α l)).det).Finite := by
      refine (SubgroupEqDivIffTheory.subringGtCoeff (inrGt_2 G)).subset ?_
      rintro _ ⟨α, rfl⟩
      exact h5 α
    obtain ⟨α, G₀, hinImpl, hexpImpl⟩ := SubgroupEqDivIffTheory.mvPolynomialEqCoeff O G hli hfin
    have hd' : ∀ l, (toAffinePoint O.subtype G₀ l).IsHomogeneous d := fun l => ((hG _).1 (hinImpl l)).2
    have hd₀ : ∀ l, (G₀ l).IsHomogeneous d := fun l => IsHomogeneous.of_map hinj (hd' l)
    obtain ⟨-, -, -, subgroupInProof_2, -, -, impLieMem, -⟩ := k.inrGt_2 s N d O G₀ hd₀
    obtain ⟨-, -, -, -, -, liftExistsNatGe, -⟩ := k.inrGt_2 s N d L _ hd'
    obtain ⟨γ₀, linkInProof_2⟩ := h5 α
    obtain ⟨u, hF⟩ : ∃ u : O, F = C u * inrGt_2 G₀ := by
      refine ⟨F.coeff γ₀, map_injective _ hinj ?_⟩
      rw [map_mul, map_C, impLieMem, ← coeff_map O.subtype F γ₀, hFG, linkInProof_2, ← liftExistsNatGe]
      congr 1
      funext j
      exact hexpImpl _ (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨γ, hγ⟩ := hprim.2
    rw [coeff_map] at hγ
    obtain ⟨v, hvImpl⟩ := ((O.valuation_eq_one_iff (F.coeff γ)).2 hγ).exists_left_inv
    have hscImpl : ∀ x ∈ Submodule.span O (Set.range (valueEqZero_11 d (inrGt_2 G₀))),
        u • x ∈ Submodule.span O (Set.range (valueEqZero_11 d F)) := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨β, rfl⟩ := hx
        refine Submodule.subset_span ⟨β, MvPolynomial.ext _ _ fun δ => ?_⟩
        rw [coeff_smul, he, he, smul_eq_mul, ← coeff_C_mul, ← hF]
      | zero =>
        rw [smul_zero]
        exact zero_mem _
      | add x y _ _ hx hy =>
        rw [smul_add]
        exact add_mem hx hy
      | smul c x _ hx =>
        rw [smul_comm]
        exact Submodule.smul_mem _ _ hx
    have hG₀ : ∀ l, G₀ l ∈ Submodule.span O (Set.range (valueEqZero_11 d F)) := fun l => by
      have h := hscImpl _ (subgroupInProof_2 γ l)
      rw [smul_smul, ← coeff_C_mul, ← hF] at h
      have h' := Submodule.smul_mem _ v h
      rwa [smul_smul, hvImpl, one_smul] at h'
    have hf₀ : f = ∑ l, f.coeff (α l) • G₀ l := by
      refine map_injective _ hinj (Eq.trans (hexpImpl _ ((hG _).2 ⟨hf, hfd.map _⟩)) ?_)
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C, coeff_map]
    rw [hf₀]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hG₀ l)

end ProjectiveVarieties

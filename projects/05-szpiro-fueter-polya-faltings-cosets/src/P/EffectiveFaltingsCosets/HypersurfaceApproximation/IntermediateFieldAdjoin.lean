module
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.DerivationIdentity
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.BaseChange
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.IntermediateFieldEqTop

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.baseChangeEqAlgebraMap
open MvPolynomial Module

variable (S : UltrafilterTendstoTendstoCharZero) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
  (k' : IntermediateField ℚ Ω) (ξ : Fin (S.r + 1) → Ω)

def intermediateFieldAdjoin_26 : Fin (S.r + 1) → IntermediateField.adjoin k' (Set.range ξ) :=
  fun l => ⟨ξ l, IntermediateField.subset_adjoin k' _ ⟨l, rfl⟩⟩

theorem aevalIdentity_879 (f : S.k →+* k') (hf : ∀ a, (f a : Ω) = algebraMap S.k Ω a)
    (p : MvPolynomial (Fin (S.r + 1)) S.k) :
    ((aeval (intermediateFieldAdjoin_26 S k' ξ) (map f p) : IntermediateField.adjoin k' (Set.range ξ)) : Ω) = aeval ξ p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [hf]
  | add p q hp hq => simp only [map_add, IntermediateField.coe_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, map_X, aeval_X, IntermediateField.coe_mul, hp]; rfl

theorem intermediateFieldMembership_9 (D : Derivation S.E Ω Ω) (hk : ∀ x ∈ k', D x = 0)
    (hξ : ∀ l, D (ξ l) ∈ IntermediateField.adjoin k' (Set.range ξ)) {x : Ω}
    (hx : x ∈ IntermediateField.adjoin k' (Set.range ξ)) : D x ∈ IntermediateField.adjoin k' (Set.range ξ) := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact hξ l
  | algebraMap c =>
    rw [show D (algebraMap k' Ω c) = 0 from hk _ c.2]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | inv x hx' hx =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx') 2)) hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

set_option maxHeartbeats 800000 in
theorem existsBaseChange_2 (hFPImpl : NumberFieldMvPolynomialCondition_54) (hΛ : ∀ b, S.ω.Λ b = ∅) (K : Type) [Field K]
    [Algebra S.k K] (o₁ : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K) (hgen : S.ω.IntermediateFieldAdjoinCondition_4 o₁ ζ)
    {P : S.G.Point Ω} {o : Fin (S.r + 1)} (hinImpl : S.ω.AevalCondition o ξ) (hP : P.SrcCompatAevalIffTgtData ξ) (f : S.k →+* k')
    (hf : ∀ a, (f a : Ω) = algebraMap S.k Ω a) {n : ℕ} (D : Fin n → Derivation S.E Ω Ω)
    (e : Fin n → Fin S.ω.g → S.E) (σ : Fin n → Fin S.ω.g) (hδ : ∀ i j, e i (σ j) = if i = j then 1 else 0)
    (he : ∀ i a, algebraMap S.E Ω (e i a) ∈ k')
    (hElimGtIdentity : ∀ i, S.homogeneousRestrictScalars (D i) P = fun a => algebraMap S.E Ω (e i a)) (hValueEqZero_19 : ∀ i, ∀ x ∈ k', D i x = 0)
    (hspanImpl : ∀ D' : Derivation S.E Ω Ω, (∀ x ∈ k', D' x = 0) → D' = ∑ s, S.homogeneousRestrictScalars D' P (σ s) • D s) :
    ∃ (Φ : (S.ω.baseChangeImpl f).DerivDerivationVolumeMinorData o (intermediateFieldAdjoin_26 S k' ξ)) (a : Fin Φ.n → Fin S.ω.g),
      (∀ i j, Φ.e i (a j) = if i = j then 1 else 0) ∧
        ∀ i l, ∃ j, (Φ.D i (intermediateFieldAdjoin_26 S k' ξ l) : Ω) = D j (ξ l) := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  let K' := IntermediateField.adjoin k' (Set.range ξ)
  let finiteIndexInProof := intermediateFieldAdjoin_26 S k' ξ
  have logHeightLeFinrank := aevalIdentity_879 S k' ξ f hf
  have hin' : (S.ω.baseChangeImpl f).AevalCondition o finiteIndexInProof :=
    ⟨hinImpl.1, Subtype.ext hinImpl.2.1, fun i => Subtype.ext ((logHeightLeFinrank (S.ρ i)).trans (hinImpl.2.2 i))⟩
  obtain ⟨d, hd⟩ := hFPImpl S.k S.r S.ι S.ρ S.homogeneous S.ω S.G S.spanning S.closed K o₁ ζ hgen o (hΛ o)
  have aevalInProof_89 : ∀ i l, D i (ξ l) ∈ K' := by
    intro i l
    have h := hd Ω ξ hinImpl ((D i).restrictScalars S.k) l
    simp only [Derivation.coe_restrictScalars] at h
    rw [h]
    refine K'.sum_mem fun a _ => K'.mul_mem ?_ ?_
    · have hvImpl : S.ω.value a o ξ (D i) = algebraMap S.E Ω (e i a) := by
        rw [← congrFun (hElimGtIdentity i) a, aevalIdentity_170 S hinImpl hP]
        rfl
      rw [hvImpl]
      exact K'.algebraMap_mem (⟨_, he i a⟩ : k')
    · rw [← logHeightLeFinrank]
      exact (aeval finiteIndexInProof (map f (d a l))).2
  have algebraMapInProof_152 : ∀ i, ∀ x ∈ K', D i x ∈ K' := fun i x hx =>
    intermediateFieldMembership_9 S k' ξ (D i) (hValueEqZero_19 i) (aevalInProof_89 i) hx
  let R : Fin n → Derivation k' K' K' := fun i =>
    { toFun := fun x => ⟨D i x, algebraMapInProof_152 i x x.2⟩
      map_add' := fun x y => Subtype.ext (map_add (D i) (x : Ω) y)
      map_smul' := fun c x => Subtype.ext (by
        change D i ((c : Ω) * x) = (c : Ω) * D i x
        rw [Derivation.leibniz, hValueEqZero_19 i _ c.2, smul_zero, add_zero, smul_eq_mul])
      map_one_eq_zero' := Subtype.ext (D i).map_one_eq_zero
      leibniz' := fun x y => Subtype.ext (by
        change D i ((x : Ω) * y) = (x : Ω) * D i y + (y : Ω) * D i x
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]) }
  have arithmeticCondition_167 : ∀ (E : Derivation k' K' K') a,
      (((S.ω.baseChangeImpl f).value a o finiteIndexInProof E : K') : Ω) = ∑ l, aeval ξ (S.ω.c a o l) * (E (finiteIndexInProof l) : Ω) := by
    intro E a
    have hc : ∀ l, (S.ω.baseChangeImpl f).c a o l = map f (S.ω.c a o l) := fun l => rfl
    have hMvPolynomialIdentity_3 : ∀ p, ((aeval finiteIndexInProof (map f p) : K') : Ω) = aeval ξ p := logHeightLeFinrank
    unfold LogForms.value
    rw [IntermediateField.coe_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [IntermediateField.coe_mul, hc, hMvPolynomialIdentity_3]
  let e' : Fin n → Fin S.ω.g → k' := fun i a => ⟨_, he i a⟩
  have hCoeSumLinearMap_2 : ∀ i j, e' i (σ j) = if i = j then 1 else 0 := fun i j => by
    apply Subtype.ext
    change algebraMap S.E Ω (e i (σ j)) = _
    rw [hδ i j]
    split_ifs <;> simp
  have hCoeToNNRealIdentity_3 : ∀ i a, (S.ω.baseChangeImpl f).value a o finiteIndexInProof (R i) = algebraMap k' K' (e' i a) := by
    intro i a
    apply Subtype.ext
    rw [arithmeticCondition_167, IntermediateField.coe_algebraMap_apply]
    have h1 : ∑ l, aeval ξ (S.ω.c a o l) * ((R i (finiteIndexInProof l) : K') : Ω) = ∑ l, aeval ξ (S.ω.c a o l) * D i (ξ l) := rfl
    rw [h1, ← aevalIdentity_170 S hinImpl hP (D i) a, hElimGtIdentity i]
    rfl
  let val : Derivation k' K' K' →ₗ[K'] (Fin S.ω.g → K') :=
    { toFun := fun E a => (S.ω.baseChangeImpl f).value a o finiteIndexInProof E
      map_add' := fun E E' => by
        funext a
        simp [LogForms.value, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c E => by
        funext a
        simp [LogForms.value, Finset.mul_sum, mul_left_comm] }
  have hli : LinearIndependent K' R := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h := congrFun (congrArg val hc) (σ j)
    have hR : ∀ i, val (R i) (σ j) = if i = j then 1 else 0 := fun i => by
      refine (hCoeToNNRealIdentity_3 i (σ j)).trans ?_
      rw [hCoeSumLinearMap_2]
      split_ifs <;> simp
    simpa [map_sum, hR] using h
  have hSLeMul_2 : ∀ (c : Fin n → Ω) (t : Ω), (∑ s, c s • D s) t = ∑ s, c s * D s t := fun c t => by
    change ((∑ s, c s • D s : Derivation S.E Ω Ω) : Ω →ₗ[S.E] Ω) t = _
    rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    rfl
  have hMinEqCard : ∀ (c : Fin n → K') (x : K'), ((∑ s, c s • R s) x : Ω) = ∑ s, (c s : Ω) * D s x := by
    intro c x
    change (((∑ s, c s • R s : Derivation k' K' K') : K' →ₗ[k'] K') x : Ω) = _
    rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply, IntermediateField.coe_sum]
    rfl
  have hspImpl : ⊤ ≤ Submodule.span K' (Set.range R) := by
    intro E _
    obtain ⟨D₁, hPowBound_73⟩ := FiniteOfAlgebraicIndependentOreTheory.algebraMapIdentity_16 (E := k') (C := K') (K := Ω) E
    have hAlgebraMapIdentity_144 : ∀ s : S.E, D₁.restrictScalars ℚ (algebraMap S.E Ω s) = 0 := fun s => by
      have hs : IsAlgebraic S.k (algebraMap S.E Ω s) := (Algebra.IsAlgebraic.isAlgebraic s).algebraMap
      exact FiniteOfAlgebraicIndependentOreTheory.valueEqZero_50 (D₁.restrictScalars ℚ) (hs.restrictScalars_of_isIntegral ℚ)
    obtain ⟨D', hD'⟩ := FiniteOfAlgebraicIndependentOreTheory.existsHeightOneSpectrumAsIdeal (E := ℚ) (C := S.E) (K := Ω) (D₁.restrictScalars ℚ) hAlgebraMapIdentity_144
    have hCoeSumLinearMap : ∀ x ∈ k', D' x = 0 := fun x hx => by
      rw [hD']
      exact D₁.map_algebraMap (⟨x, hx⟩ : k')
    have hElimGtIdentity_2 : ∀ s, S.homogeneousRestrictScalars D' P (σ s) = (val E (σ s) : Ω) := by
      intro s
      rw [aevalIdentity_170 S hinImpl hP]
      refine Eq.trans ?_ (arithmeticCondition_167 E (σ s)).symm
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hD']
      exact congrArg _ (hPowBound_73 (finiteIndexInProof l))
    have hE : E = ∑ s, val E (σ s) • R s := by
      ext x
      rw [hMinEqCard]
      have h := congrArg (fun D'' : Derivation S.E Ω Ω => D'' x) (hspanImpl D' hCoeSumLinearMap)
      rw [hD', hSLeMul_2] at h
      have h2 : D₁ (x : Ω) = (E x : Ω) := hPowBound_73 x
      have h3 : (D₁.restrictScalars ℚ) (x : Ω) = D₁ x := rfl
      rw [← h2, ← h3, h]
      exact Finset.sum_congr rfl fun s _ => by rw [hElimGtIdentity_2]
    rw [hE]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  have hadj : IntermediateField.adjoin k' (Set.range finiteIndexInProof) = ⊤ :=
    intermediateFieldEqTop_6 K'.val finiteIndexInProof fun z => z.2
  have hEqImpl := LogForms.baseChangeInProof_2 hFPImpl S.homogeneous S.ω S.G S.spanning S.closed K o₁ ζ hgen hΛ f o finiteIndexInProof
    hin'
  have polynomialAeval_26 : ∀ i a, (S.ω.baseChangeImpl f).value a o finiteIndexInProof (Basis.mk hli hspImpl i) = algebraMap k' K' (e' i a) := by
    intro i a
    rw [Basis.mk_apply]
    exact hCoeToNNRealIdentity_3 i a
  have hreg : ∀ b, (S.ω.baseChangeImpl f).Λ b = ∅ → ∀ i l,
      Basis.mk hli hspImpl i (finiteIndexInProof l / finiteIndexInProof b) ∈ Algebra.adjoin k' (Set.range fun j => finiteIndexInProof j / finiteIndexInProof b) := by
    intro b _ i l
    rw [Basis.mk_apply]
    exact hEqImpl (R i) (fun a => ⟨e' i a, (hCoeToNNRealIdentity_3 i a).symm⟩) b l
  have hind : LinearIndependent k' e' := by
    rw [Fintype.linearIndependent_iff]
    intro c hc s
    have := congrFun hc (σ s)
    simpa [Finset.sum_apply, hCoeSumLinearMap_2] using this
  exact ⟨⟨hin', hadj, n, Basis.mk hli hspImpl, e', hind, polynomialAeval_26, hreg⟩, σ, hCoeSumLinearMap_2, fun i l =>
    ⟨i, by rw [Basis.mk_apply]; rfl⟩⟩

end Corollaries.LogCotangent.baseChangeEqAlgebraMap

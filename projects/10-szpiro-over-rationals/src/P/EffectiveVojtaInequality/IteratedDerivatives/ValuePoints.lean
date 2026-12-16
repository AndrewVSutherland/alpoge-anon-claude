module
public import P.EffectiveVojtaInequality.IteratedDerivatives.ArithmeticCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition
open NumberField Module AbcStatement Filter MvPolynomial

private theorem valueNeZero_36 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    {d : ι → Derivation ℚ K K} {u : ι → K} (h : matrixDet_2 d u ≠ 0) (k : ι) : u k ≠ 0 := by
  intro hk
  apply h
  exact Matrix.det_eq_zero_of_column_eq_zero k fun a => by simp [hk]

private theorem matrixDetIdentity_17 {K₀ K ι : Type} [Field K₀] [CharZero K₀] [Field K] [CharZero K] [Fintype ι]
    [DecidableEq ι] (j : K₀ →+* K) (d₀ : ι → Derivation ℚ K₀ K₀) (d : ι → Derivation ℚ K K)
    (h : ∀ a x, j (d₀ a x) = d a (j x)) (u : ι → K₀) : j (matrixDet_2 d₀ u) = matrixDet_2 d (j ∘ u) := by
  unfold matrixDet_2
  rw [RingHom.map_det]
  congr 1
  ext a k
  simp [RingHom.mapMatrix_apply, map_div₀, h]

theorem valuePoints : ArithmeticCondition_580 := by
  intro value points relation constants expansionInProof_4 frames dualCondition gate 𝒮 X B _ ξ hξ ε hε
  have hJ0Impl : ∀ᶠ i in 𝒮.U, 0 ≤ 𝒮.J i := 𝒮.tendsto.eventually_ge_atTop 0
  rcases Nat.eq_zero_or_pos X.s with hs | hs
  · have : IsEmpty (Fin X.s) := by rw [hs]; infer_instance
    filter_upwards [𝒮.𝔸.val_one, hJ0Impl] with i h1 hJImpl b
    have hjacImpl : ∀ β, matrixDet_2 X.D (ξ β) = 1 := fun β => Matrix.det_isEmpty
    calc _ = ∑ᶠ _ : Option Nat.Primes, (0 : ℝ) := finsum_congr fun w => by
            cases w <;> simp [hjacImpl, h1, elimPadicNorm]
      _ = 0 := finsum_zero
      _ ≤ ε * 𝒮.J i := mul_nonneg hε.le hJImpl
  classical
  have hNeInProof : ∀ β k, ξ β k ≠ 0 := fun β k => valueNeZero_36 (hξ β) k
  obtain ⟨K₀, hInfinitePlaceHbasis, hInfinitePlaceHbasis_2, j, infinitePlaceInProof, T₀, y₀, hSubalgebraEqBy_16, hfg, hbasis, hT, hy, hκ⟩ :=
    constants X.K X.κ X.s X.T (B × Fin X.s) (fun p => ξ p.1 p.2) X.basis
  obtain ⟨mvPolynomialInProof_1018, hjy⟩ : ∃ mvPolynomialInProof_1018 : B → Fin X.s → K₀, ∀ β k, j (mvPolynomialInProof_1018 β k) = ξ β k :=
    ⟨fun β k => y₀ (β, k), fun β k => congrFun hy (β, k)⟩
  obtain ⟨D₀, hExtra_5, hDualConditionInfinitePlace⟩ := dualCondition K₀ infinitePlaceInProof X.s T₀ hbasis
  have hres : ∀ a x, j (D₀ a x) = X.D a (j x) :=
    expansionInProof_4 K₀ X.K j infinitePlaceInProof X.κ X.s T₀ D₀ X.D hbasis hκ ⟨hExtra_5, hDualConditionInfinitePlace⟩ (by rw [hT]; exact ⟨X.vertical, X.dual⟩)
  have hjacImpl : ∀ β, j (matrixDet_2 D₀ (mvPolynomialInProof_1018 β)) = matrixDet_2 X.D (ξ β) := fun β => by
    rw [matrixDetIdentity_17 j D₀ X.D hres]
    congr 1
    funext k
    exact hjy β k
  have stepCondition_30 : ∀ β k, mvPolynomialInProof_1018 β k ≠ 0 := fun β k h => hNeInProof β k (by rw [← hjy β k, h, map_zero])
  have hMatrixDetNeMapZero_2 : ∀ β, matrixDet_2 D₀ (mvPolynomialInProof_1018 β) ≠ 0 := fun β h => hξ β (by rw [← hjacImpl β, h, map_zero])
  let X₀ : FieldCharZeroCharZeroContractionData :=
    { K := K₀, κ := infinitePlaceInProof, contractionInProof := hSubalgebraEqBy_16, fg := hfg, s := X.s, T := T₀, basis := hbasis, D := D₀,
      vertical := hExtra_5, dual := hDualConditionInfinitePlace }
  obtain ⟨S, G, hAbsoluteValue_5, hSLeSubmoduleCompletion, hIndepGt, hgate⟩ := gate X₀ hs B mvPolynomialInProof_1018 stepCondition_30 hMatrixDetNeMapZero_2
  choose expSym hExpSymNonneg using fun g : K₀ => 𝒮.𝔸.bounded (X.ι (j g))
  obtain ⟨e, he⟩ := hgate ε hε (∑ g ∈ G, |expSym g|)
  obtain ⟨c, hc, hrel⟩ := relation 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸 X.K X.ι X.κ X.s X.T 𝒮.tendsto
    (fun y hy => by obtain ⟨x, rfl⟩ := X.gEqInl y hy; exact ⟨x, (X.mem_iff x).2 hy, rfl⟩) X.basis.1 e
  obtain ⟨ρ, hρ, hgate'⟩ := he 1 (Set.mem_singleton 1) c hc
  let G' : Finset K₀ := G ∪ Finset.univ.image (fun p : B × Fin X.s => mvPolynomialInProof_1018 p.1 p.2) ∪
    Finset.univ.image (fun β => matrixDet_2 D₀ (mvPolynomialInProof_1018 β))
  have hMem_9 : ∀ g ∈ G, g ∈ G' := fun g hg => Finset.mem_union_left _ (Finset.mem_union_left _ hg)
  have hHgate : ∀ β k, mvPolynomialInProof_1018 β k ∈ G' := fun β k =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (β, k))))
  have coeffEqZero_24 : ∀ β, matrixDet_2 D₀ (mvPolynomialInProof_1018 β) ∈ G' := fun β =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β))
  have hAckBoundEqMulLeOfLeOneLeft : ∀ᶠ i in 𝒮.U, 1 ≤ ρ * 𝒮.J i := by
    filter_upwards [𝒮.tendsto.eventually_ge_atTop ρ⁻¹] with i hi
    calc (1 : ℝ) = ρ * ρ⁻¹ := (mul_inv_cancel₀ hρ.ne').symm
      _ ≤ ρ * 𝒮.J i := mul_le_mul_of_nonneg_left hi hρ.le
  have hMulIdentity_426 : ∀ᶠ i in 𝒮.U, ∀ y ∈ S, ht (𝒮.𝔸.val i (X.ι (j y))) ≤ ρ * 𝒮.J i :=
    (eventually_all_finset S).2 fun y hy => (X.mem_iff _).1 (hκ y (hAbsoluteValue_5 y hy)) ρ hρ
  have hTaylorIdentity : ∀ᶠ i in 𝒮.U, ∀ g ∈ G, ht (𝒮.𝔸.val i (X.ι (j g))) ≤ expSym g * 𝒮.J i :=
    (eventually_all_finset G).2 fun g _ => hExpSymNonneg g
  have hHgate_2 : ∀ᶠ i in 𝒮.U, ∀ β k, 𝒮.𝔸.val i (X.ι (ξ β k)) ≠ 0 :=
    eventually_all.2 fun β => eventually_all.2 fun k =>
      (value 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸).2.2.2.1 _ ((map_ne_zero X.ι).2 (hNeInProof β k))
  filter_upwards [points 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸 K₀ (X.ι.comp j) G', hJ0Impl, hAckBoundEqMulLeOfLeOneLeft, hMulIdentity_426, hTaylorIdentity, hHgate_2, hrel]
    with i hz0Impl hJImpl hgateInProof_2 isIntegralInProof_185 hLe_48 hui hPiEqInlInr b
  obtain ⟨z, hz⟩ := hz0Impl
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨a, b', hfsImpl⟩ := frames B (Fin X.s) (fun β => 𝒮.𝔸.val i (X.ι (matrixDet_2 X.D (ξ β))))
    (fun β k => 𝒮.𝔸.val i (X.ι (ξ β k))) hui b
  have hfz : ε * ((1 : ℕ) : ℝ) * 𝒮.J i ≤
      infinitePlaceMult (fun β => z.val (matrixDet_2 D₀ (mvPolynomialInProof_1018 β))) (fun β k => z.val (mvPolynomialInProof_1018 β k)) a b' := by
    have e1 : (fun β => z.val (matrixDet_2 D₀ (mvPolynomialInProof_1018 β))) = fun β => 𝒮.𝔸.val i (X.ι (matrixDet_2 X.D (ξ β))) :=
      funext fun β => by rw [(hz _ (coeffEqZero_24 β)).2, RingHom.comp_apply, hjacImpl]
    have e2 : (fun β k => z.val (mvPolynomialInProof_1018 β k)) = fun β k => 𝒮.𝔸.val i (X.ι (ξ β k)) :=
      funext fun β => funext fun k => by rw [(hz _ (hHgate β k)).2, RingHom.comp_apply, hjy]
    rw [e1, e2, hfsImpl, Nat.cast_one, mul_one]
    convert hlt.le
  have hdisc : 1 + Real.log |((discr ℚ : ℤ) : ℝ)| ≤ ρ * 𝒮.J i := by
    rw [NumberField.discr_rat]
    simpa using hgateInProof_2
  have hLogLeZ : ∀ y ∈ S, ht (z.val y) ≤ ρ * 𝒮.J i := fun y hy => by
    rw [(hz y (hMem_9 y (hSLeSubmoduleCompletion hy))).2]
    exact isIntegralInProof_185 y hy
  have mvPolynomialEval_42 : ∀ g ∈ G, ht (z.val g) ≤ (∑ g ∈ G, |expSym g|) * 𝒮.J i := fun g hg => by
    rw [(hz g (hMem_9 g hg)).2]
    refine (hLe_48 g hg).trans (mul_le_mul_of_nonneg_right ?_ hJImpl)
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun g => |expSym g|) (fun g _ => abs_nonneg _) hg)
  obtain ⟨H, hH0, coeffInProof_60, hHc, hSumElim⟩ := hgate' ℚ (Module.finrank_self ℚ) z (𝒮.J i)
    (fun g hg => (hz g (hMem_9 g hg)).1) hdisc hLogLeZ mvPolynomialEval_42 a b' hfz
  have hzT : (fun k => z.val (T₀ k)) = fun k => 𝒮.𝔸.val i (X.ι (X.T k)) := funext fun k => by
    rw [(hz _ (hMem_9 _ (hIndepGt k))).2, RingHom.comp_apply, ← hT]
    rfl
  have logHeightLeFinrank : eval (fun k => 𝒮.𝔸.val i (X.ι (X.T k))) H = 0 := by
    rw [← hzT]
    exact hSumElim
  exact hH0 (hPiEqInlInr H coeffInProof_60 hHc logHeightLeFinrank)

end Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition

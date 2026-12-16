module
public import P.EffectiveFunctionFields.PlaceDeterminants.Bound

@[expose] public section

noncomputable section
namespace Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants.MatrixTranslateIsSymmPhaseCases
open Module AbcStatement Filter Matrix Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition

def matrixInProof_224 {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K) (f : Fin r → K) :
    Matrix (Fin r) (Fin r) K :=
  Matrix.of fun a k => v a (f k) / f k

theorem matrixNeZero_35 {K K' : Type} [Field K] [CharZero K] [Field K'] (j : K →+* K') {r : ℕ}
    (v : Fin r → Derivation ℚ K K) (f : Fin r → K) (h : matrixDet_2 v f ≠ 0) : ((matrixInProof_224 v f).map j).det ≠ 0 := by
  have e : ((matrixInProof_224 v f).map j).det = j (matrixInProof_224 v f).det := (RingHom.map_det j _).symm
  rw [e]
  exact (map_ne_zero j).2 h

theorem matrixIdentity_834 {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] (j : K →+* K') {r : ℕ}
    (v : Fin r → Derivation ℚ K K) (u : Derivation ℚ K' K') (c : Fin r → K')
    (hu : ∀ x, u (j x) = ∑ a, c a * j (v a x)) (f : Fin r → K) (k : Fin r) :
    u (j (f k)) / j (f k) = (c ᵥ* (matrixInProof_224 v f).map j) k := by
  simp only [hu, vecMul, dotProduct, Matrix.map_apply, matrixInProof_224, Matrix.of_apply, map_div₀, Finset.sum_div,
    mul_div_assoc]

theorem aevalEqMatrix_3 {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] (j : K →+* K') {r : ℕ}
    (v : Fin r → Derivation ℚ K K) (u : Derivation ℚ K' K') (c : Fin r → K')
    (hu : ∀ x, u (j x) = ∑ a, c a * j (v a x)) (f : Fin r → K) (h : Fin r → K') :
    aevalInProof_2 (fun k => j (f k)) h u = c ⬝ᵥ ((matrixInProof_224 v f).map j *ᵥ h) := by
  rw [dotProduct_mulVec, dotProduct_comm]
  show ∑ k, h k * (u (j (f k)) / j (f k)) = ∑ k, h k * (c ᵥ* (matrixInProof_224 v f).map j) k
  exact Finset.sum_congr rfl fun k _ => by rw [matrixIdentity_834 j v u c hu f k]

theorem cEqD {r : ℕ} (M : Matrix (Fin r) (Fin r) ℚ) (hM : M.det ≠ 0) (c d : Fin r → ℚ)
    (h : ∀ a, ∑ k, c k * M a k = ∑ k, M a k * d k) : c = d := by
  refine sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero hM (funext fun a => ?_))
  have e : ∑ k, M a k * (c k - d k) = ∑ k, c k * M a k - ∑ k, M a k * d k := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  show ∑ k, M a k * (c k - d k) = 0
  rw [e, h a, sub_self]

theorem existsInjInjective {𝒮 : UltrafilterTendstoTendstoCharZero} (X : FieldCharZeroCharZeroData 𝒮) (S : Finset X.K) :
    ∃ Φ : Finset X.K, X.CharZeroCondition_2 Φ ∧ ∀ f ∈ S, f ≠ 0 → f ∈ Φ := by
  classical
  have hT : ∀ i, X.T i ≠ 0 ∧ X.T i ≠ -1 := by
    intro i
    have h := X.basis.1.transcendental i
    refine ⟨fun h0 => h (h0 ▸ isAlgebraic_zero), fun h1 => h ?_⟩
    rw [h1]
    simpa using isAlgebraic_algebraMap (R := X.κ) (A := X.K) (-1)
  let Φ := (S ∪ Finset.univ.biUnion fun i => ({X.T i, 1 + X.T i, 1 + (X.T i)⁻¹} : Finset X.K)).filter (· ≠ 0)
  refine ⟨Φ, ⟨fun f hf => (Finset.mem_filter.1 hf).2, fun i => ?_⟩,
    fun f hf h0 => Finset.mem_filter.2 ⟨Finset.mem_union_left _ hf, h0⟩⟩
  have mem : ∀ y ∈ ({X.T i, 1 + X.T i, 1 + (X.T i)⁻¹} : Finset X.K), y ≠ 0 → y ∈ Φ := fun y hy h0 =>
    Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hy⟩), h0⟩
  obtain ⟨h0, h1⟩ := hT i
  refine ⟨mem _ (by simp) h0, mem _ (by simp) fun h => h1 (by linear_combination h), mem _ (by simp) fun h => h1 ?_⟩
  field_simp at h
  linear_combination h

end Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants.MatrixTranslateIsSymmPhaseCases

namespace Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants
open Module AbcStatement Filter Matrix Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants.MatrixTranslateIsSymmPhaseCases

theorem valuesAdjoin : BoundConditionCondition := by
  intro values adjoin schemeInProof_4 matrixCard matrixEqFinitePlace mvPolynomialInProof_4 𝒮 X Φ r v μ hΦ hvImpl ⟨θ, hθ, hEqInProof_42⟩
  classical
  obtain ⟨-, -, -, hValues_8, -, hValues_10, -, hValues_7⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : Fin r → X.K, matrixDet_2 v f₀ ≠ 0 := by
    obtain ⟨i, hi⟩ := hEqInProof_42.exists
    obtain ⟨f, -, -, hf, -⟩ := hi none
    exact ⟨f, hf⟩
  have hB₀ := matrixNeZero_35 X.ι v f₀ hf₀
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Fin r → 𝒮.𝔸.L, (matrixInProof_224 v f₀).map X.ι *ᵥ c₀ = θ :=
    ⟨((matrixInProof_224 v f₀).map X.ι)⁻¹ *ᵥ θ, by
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hB₀), one_mulVec]⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, c₀ i₀ ≠ 0 := by
    by_contra h
    push_neg at h
    exact hθ (by rw [← hc₀, show c₀ = 0 from funext h, mulVec_zero])
  obtain ⟨X', j, g, hj, hg, hgen⟩ := adjoin 𝒮 X (Fin r) fun k => c₀ k / c₀ i₀
  have hg₁ : g i₀ = 1 := X'.ι.injective (by rw [hg, map_one, div_self hi₀])
  have hMulNeZeroDistinct_2 : c₀ = c₀ i₀ • fun k => X'.ι (g k) := funext fun k => by
    show c₀ k = c₀ i₀ * X'.ι (g k)
    rw [hg]
    field_simp
  have hAlgebraMapEqAeval_6 : ∀ (f : Fin r → X.K) (h : Fin r → X'.K), (matrixInProof_224 v f).map X.ι *ᵥ (fun k => X'.ι (h k)) =
      fun a => X'.ι (((matrixInProof_224 v f).map j *ᵥ h) a) := by
    intro f h
    funext a
    simp only [mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, hj]
  obtain ⟨W, hW, hsurj, hinv⟩ := schemeInProof_4 𝒮 X X' j r v hj hvImpl.1
  have hA₀ := matrixNeZero_35 j v f₀ hf₀
  have carrierInProof_18 : ∀ y : Fin r → X'.K, ∃ u ∈ W, ∀ k, u (j (f₀ k)) / j (f₀ k) = y k := by
    intro y
    obtain ⟨u, hu, tendstoAtTop_26⟩ := hsurj (y ᵥ* ((matrixInProof_224 v f₀).map j)⁻¹)
    refine ⟨u, hu, fun k => ?_⟩
    rw [matrixIdentity_834 j v u _ tendstoAtTop_26, vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA₀), vecMul_one]
  have hsep : ∀ u ∈ W, (∀ k, u (j (f₀ k)) / j (f₀ k) = 0 ∧ u (g k) = 0) → u = 0 := by
    intro u hu h
    obtain ⟨-, c, hc⟩ := (hW.mem_iff u).1 hu
    have hc0 : c = 0 := eq_zero_of_vecMul_eq_zero hA₀ (funext fun k => by
      rw [← matrixIdentity_834 j v u c hc]
      exact (h k).1)
    exact hgen u (fun x => by simp [hc, hc0]) fun k => (h k).2
  obtain ⟨powIdentity_6, cn, b, hruImpl, hcnImpl, hb, hspanImpl, hArithmeticIdentity_5, hkerImpl, hform, hradImpl, hdetImpl⟩ :=
    matrixCard X'.K (Fin r) W (fun k => j (f₀ k)) g (hinv hvImpl) ⟨i₀, hg₁⟩ carrierInProof_18 hsep
  have hkill : ∀ u ∈ W, ∀ x ∈ X'.κ, u x = 0 := fun u hu => ((hW.mem_iff u).1 hu).1
  have hbW : ∀ x, b x ∈ W := fun x => hspanImpl ▸ Submodule.subset_span ⟨x, rfl⟩
  let e := Fintype.equivFin ((Fin powIdentity_6 ⊕ Fin cn) ⊕ Unit)
  have hspan' : Submodule.span X'.K (Set.range fun a => b (e.symm a)) = W := by
    rw [← hspanImpl]
    exact congrArg _ (e.symm.surjective.range_comp b)
  have hHkillIdentity : X'.LinearIndependentCondition fun a => b (e.symm a) := ⟨fun a => hkill _ (hbW _), hb.comp _ e.symm.injective⟩
  obtain ⟨good, hgood⟩ : ∃ good : Finset (Fin r → Φ), ∀ F, F ∈ good ↔ matrixDet_2 v (fun k => (F k : X.K)) ≠ 0 :=
    ⟨Finset.univ.filter fun F => matrixDet_2 v (fun k => (F k : X.K)) ≠ 0, fun F => by simp⟩
  obtain ⟨equivFinInProof, constantHImpl⟩ : ∃ equivFinInProof : (Fin r → Φ) → Fin r → X'.K, ∀ F ∈ good,
      (matrixInProof_224 v fun k => (F k : X.K)).map j *ᵥ equivFinInProof F = (matrixInProof_224 v f₀).map j *ᵥ g :=
    ⟨fun F => ((matrixInProof_224 v fun k => (F k : X.K)).map j)⁻¹ *ᵥ ((matrixInProof_224 v f₀).map j *ᵥ g), fun F hF => by
      dsimp only
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (matrixNeZero_35 j v _ ((hgood F).1 hF))),
        one_mulVec]⟩
  obtain ⟨𝒯, degreeEqSum_2⟩ : ∃ 𝒯 : Finset ((Fin r → X'.K) × (Fin r → X'.K)),
      ∀ p, p ∈ 𝒯 ↔ ∃ F ∈ good, ((fun k => j (F k : X.K)), equivFinInProof F) = p := ⟨good.image _, fun p => Finset.mem_image⟩
  obtain ⟨Φ', latticeInProof_18, hsub⟩ := existsInjInjective X' (Φ.image j ∪ 𝒯.biUnion fun p =>
    Finset.univ.biUnion fun kl : Fin r × Fin r => {p.2 kl.1 / p.2 kl.2, 1 + p.2 kl.1 / p.2 kl.2})
  have hGood : ∀ f ∈ Φ, j f ∈ Φ' := fun f hf =>
    hsub _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf)) ((map_ne_zero j).2 (hΦ.1 f hf))
  have hAevalIdentity_164 : ∀ p ∈ 𝒯, (∀ x, aevalInProof_2 p.1 p.2 (b x) = aevalInProof_2 (fun k => j (f₀ k)) g (b x)) ∧ ∀ k l,
      (p.2 k / p.2 l = 0 ∨ p.2 k / p.2 l ∈ Φ') ∧ (1 + p.2 k / p.2 l = 0 ∨ 1 + p.2 k / p.2 l ∈ Φ') := by
    intro p hp
    refine ⟨fun x => ?_, fun k l => ?_⟩
    · obtain ⟨F, hF, rfl⟩ := (degreeEqSum_2 p).1 hp
      obtain ⟨-, c, hc⟩ := (hW.mem_iff (b x)).1 (hbW x)
      exact (aevalEqMatrix_3 j v (b x) c hc _ (equivFinInProof F)).trans
        ((congrArg (c ⬝ᵥ ·) (constantHImpl F hF)).trans (aevalEqMatrix_3 j v (b x) c hc f₀ g).symm)
    · have mem : ∀ y ∈ ({p.2 k / p.2 l, 1 + p.2 k / p.2 l} : Finset X'.K), y = 0 ∨ y ∈ Φ' := fun y hy =>
        or_iff_not_imp_left.2 (hsub y (Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨p, hp, Finset.mem_biUnion.2 ⟨(k, l), Finset.mem_univ _, hy⟩⟩)))
      exact ⟨mem _ (by simp), mem _ (by simp)⟩
  have hframesInProof : ∀ᶠ i in 𝒮.U, ∀ F ∈ good, (∀ a, 𝒮.𝔸.val i (θ a) = ∑ k,
      𝒮.𝔸.val i (((matrixInProof_224 v fun k => (F k : X.K)).map X.ι) a k) * 𝒮.𝔸.val i (c₀ i₀ * X'.ι (equivFinInProof F k))) ∧
      ((((matrixInProof_224 v fun k => (F k : X.K)).map X.ι).map (𝒮.𝔸.val i)).det ≠ 0) := by
    refine (Filter.eventually_all_finset good).2 fun F hF => ?_
    have stdAddCharInProof_13 : θ = (matrixInProof_224 v fun k => (F k : X.K)).map X.ι *ᵥ (c₀ i₀ • fun k => X'.ι (equivFinInProof F k)) :=
      calc θ = (matrixInProof_224 v f₀).map X.ι *ᵥ c₀ := hc₀.symm
        _ = (matrixInProof_224 v f₀).map X.ι *ᵥ (c₀ i₀ • fun k => X'.ι (g k)) := congrArg _ hMulNeZeroDistinct_2
        _ = _ := by rw [mulVec_smul, mulVec_smul, hAlgebraMapEqAeval_6, hAlgebraMapEqAeval_6, constantHImpl F hF]
    obtain ⟨B, hB⟩ : ∃ B, B = (matrixInProof_224 v fun k => (F k : X.K)).map X.ι := ⟨_, rfl⟩
    rw [← hB] at stdAddCharInProof_13 ⊢
    have uniformPoints_4 : B.det ≠ 0 := hB ▸ matrixNeZero_35 X.ι v _ ((hgood F).1 hF)
    have iccEqW_2 : ∀ᶠ i in 𝒮.U, ∀ a, 𝒮.𝔸.val i (∑ k, B a k * (c₀ i₀ * X'.ι (equivFinInProof F k))) =
        ∑ k, 𝒮.𝔸.val i (B a k * (c₀ i₀ * X'.ι (equivFinInProof F k))) :=
      Filter.eventually_all.2 fun a => (hValues_10 (Fin r) Finset.univ fun k => B a k * (c₀ i₀ * X'.ι (equivFinInProof F k))).mono
        fun i h => h.1
    have toLinearMapRingHomInProof_2 : ∀ᶠ i in 𝒮.U, ∀ a k, 𝒮.𝔸.val i (B a k * (c₀ i₀ * X'.ι (equivFinInProof F k))) =
        𝒮.𝔸.val i (B a k) * 𝒮.𝔸.val i (c₀ i₀ * X'.ι (equivFinInProof F k)) :=
      Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun k => 𝒮.𝔸.val_mul _ _
    filter_upwards [iccEqW_2, toLinearMapRingHomInProof_2, hValues_7 (Fin r) B, hValues_8 _ uniformPoints_4] with i hs hm hd hn
    refine ⟨fun a => ?_, by rwa [← hd]⟩
    rw [stdAddCharInProof_13]
    show 𝒮.𝔸.val i (∑ k, B a k * (c₀ i₀ * X'.ι (equivFinInProof F k))) = _
    rw [hs a]
    exact Finset.sum_congr rfl fun k _ => hm a k
  have logHeightLeFinrank : ∀ᶠ i in 𝒮.U, ∀ w, ∃ p ∈ 𝒯, ∀ k, p.1 k ∈ Φ' ∧ X'.CharZeroCondition_4 i w (p.1 k) ∧
      elimPadicNorm w (𝒮.𝔸.val i (c₀ i₀ * X'.ι (p.2 k))) ≤ bound 𝒮 μ i w := by
    filter_upwards [hEqInProof_42, hframesInProof] with i hi hl w
    obtain ⟨f, c, hfc, hf, hPolynomialEqZero_3⟩ := hi w
    let F : Fin r → Φ := fun k => ⟨f k, (hfc k).1⟩
    have hF : F ∈ good := (hgood F).2 hf
    have hcd := cEqD _ (hl F hF).2 c (fun k => 𝒮.𝔸.val i (c₀ i₀ * X'.ι (equivFinInProof F k)))
      fun a => (hPolynomialEqZero_3 a).symm.trans ((hl F hF).1 a)
    refine ⟨((fun k => j (f k)), equivFinInProof F), (degreeEqSum_2 _).2 ⟨F, hF, rfl⟩, fun k => ⟨hGood _ (hfc k).1, ?_, ?_⟩⟩
    · intro q hq hE
      show elimPadicNorm w (𝒮.𝔸.val i (X'.ι (j (f k)))) = 1
      rw [hj]
      exact (hfc k).2.1 q hq hE
    · show elimPadicNorm w (𝒮.𝔸.val i (c₀ i₀ * X'.ι (equivFinInProof F k))) ≤ _
      calc _ = elimPadicNorm w (c k) := by rw [hcd]
        _ ≤ _ := (hfc k).2.2
  have hSphereMembership := mvPolynomialInProof_4 𝒮 X' Φ' r powIdentity_6 cn _ (fun k => j (f₀ k)) g b (fun a => b (e.symm a)) (c₀ i₀) μ 𝒯 latticeInProof_18
    ⟨fun a => hkill _ (hbW a), hb⟩ hHkillIdentity hi₀ (by rw [hspanImpl, hspan']) (by rw [hspanImpl]; exact hinv hvImpl) hkerImpl hform hradImpl
    hdetImpl hAevalIdentity_164 logHeightLeFinrank
  have hValueNonneg_35 := matrixEqFinitePlace 𝒮 X X' j Φ Φ' r _ v (fun a => b (e.symm a)) hΦ latticeInProof_18 hGood hvImpl.1 hHkillIdentity (by rw [hspan']; exact hW)
  refine ⟨X', Φ', powIdentity_6, fun a => b (.inl (.inl a)), by simpa using hruImpl, latticeInProof_18, ⟨⟨fun a => hkill _ (hbW _),
    hb.comp _ (Sum.inl_injective.comp Sum.inl_injective)⟩, fun a a' => hArithmeticIdentity_5 _ (Submodule.subset_span ⟨a, rfl⟩) _
      (Submodule.subset_span ⟨a', rfl⟩)⟩, ?_⟩
  have hn : ((cn : ℝ) + 2) ≤ 2 * r := by exact_mod_cast (by simpa using hcnImpl : cn + 2 ≤ 2 * r)
  have key : 2 * min μ (r * μ) ≤ (cn + 2) * μ := by
    rcases le_total 0 μ with h | h
    · have := min_le_left μ (r * μ)
      nlinarith [Nat.cast_nonneg (α := ℝ) cn]
    · have := min_le_right μ (r * μ)
      nlinarith
  unfold FieldCharZeroCharZeroData.integralIdentityCoeffIdentity at hValueNonneg_35 ⊢
  linarith

end Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants

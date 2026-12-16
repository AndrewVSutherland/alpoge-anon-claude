import P.MixedShimuraVarieties.MixedSiegelBounds.ProdIdentity
import P.MixedShimuraVarieties.MixedSiegelBounds.OneLeLam

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits
open Matrix Complex SiegelModularVarieties NumberField
variable {g r : ℕ}

lemma mulDivMulLeftEq {κ : Type} {x y : κ → ℂ} (h : IdealIndRenameBindData x y) : rtImpl y = rtImpl x := by
  obtain ⟨s, s0, rfl⟩ := h
  ext k; simp [rtImpl, mul_div_mul_left _ _ s0]
lemma simpAllOneNeZero {κ : Type} {x y : κ → ℂ} (hx : x ≠ 0) (h : rtImpl y = rtImpl x) : IdealIndRenameBindData x y := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
  have hj : x j ≠ 0 := hj
  have yj : y j ≠ 0 := fun c => by simpa [rtImpl, c, hj] using congrFun h (j, j)
  refine ⟨y j / x j, div_ne_zero yj hj, funext fun i => ?_⟩
  have : y i / y j = x i / x j := congrFun h (i, j)
  rw [div_eq_iff yj] at this
  rw [Pi.smul_apply, smul_eq_mul, this]; ring
lemma subNeIffGt {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {σ : ℂ ≃+* ℂ} {p p' : A} (h : F.ClosedConditionDimCondition_2 X θ σ p p') :
    rtImpl (θ p') = fun i => σ (rtImpl (θ p) i) := by
  rw [mulDivMulLeftEq h.2.2]; ext i; simp [rtImpl]
lemma neIffDegree {M : ℕ} {𝔲 : Sub r} (D : distLeAdd g r M 𝔲) {σ : ℂ ≃+* ℂ} {T T' : Pt (g + r)}
    (h : F.ClosedConditionDimCondition_2 (detEqUniv g r) (OptimalSubvarieties.co M) σ T T') : F.ClosedConditionDimCondition_2 (detEqUniv g r) D.θ σ T T' := by
  obtain ⟨h1, h2, s, s0, e⟩ := h
  obtain ⟨j, -⟩ := Function.ne_iff.1 (D.evalIffFilter h1)
  refine ⟨h1, h2, s ^ (D.α j).degree, pow_ne_zero _ s0, funext fun i => ?_⟩
  rw [(D.hom j i).1]
  simp only [distLeAdd.θ, optionEquivLeftEqZero, e, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, map_prod, map_pow, Finsupp.degree_apply]
lemma powEqMvPolynomial {M : ℕ} (h : 0 < M) : ex (1 / (2 * M ^ 2)) = ThetaGaloisOrbits.mvPolynomialInProof_7 M ^ (4 : ℤ) := by
  have : (M : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  rw [ThetaGaloisOrbits.mvPolynomialInProof_7, ← SiegelModularVarieties.hPowIdentity_8.mulEqPow]; congr 1; push_cast; field_simp; norm_num

def mvPolynomialGt (S : Pt r) (o : Ox r) : ℂ := (fun j => (inlIdentity o j : ℂ)) ⬝ᵥ S *ᵥ fun j => (inlIdentity o j : ℂ)
lemma idealSpanIdentity_20 (S : subalgebraInProof_3 r ℚ) (m : PrimrecConstCondition r) : mvPolynomialGt (S.map (Rat.cast : ℚ → ℂ)) (some m) = idealSpan_2 S m := by
  simp only [mvPolynomialGt, idealSpan_2, inlIdentity, Option.elim, dotProduct, mulVec, map_apply]; push_cast; rfl
lemma addIdentity_447 (S S' : Pt r) (o : Ox r) : mvPolynomialGt (S + S') o = mvPolynomialGt S o + mvPolynomialGt S' o := by simp [mvPolynomialGt, add_mulVec]
lemma mulIdentity_196 (c : ℂ) (S : Pt r) (o : Ox r) : mvPolynomialGt (c • S) o = c * mvPolynomialGt S o := by simp [mvPolynomialGt, smul_mulVec]
lemma valueEqZero_247 (S : Pt r) : mvPolynomialGt S none = 0 := by simp [mvPolynomialGt, inlIdentity, dotProduct]
lemma distBoundEqMul (l : submoduleFrame) (b1Impl : B1Impl) (M : ℕ) {𝔲 : Sub r} (hu : IsSymmSubCondition 𝔲) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) {S : Pt r}
    (hS : S ∈ submoduleMatrix_6 ℂ 𝔲) (k : elimAddCases g r M) : OptimalSubvarieties.co M (T + distBound_6 g S) k = OptimalSubvarieties.co M T k * ex (mvPolynomialGt S k.1 / 2) := by
  have subIsSymm : S.IsSymm := by
    induction hS using Submodule.span_induction with
    | mem x hx => obtain ⟨A, hA, rfl⟩ := hx; exact (hu A hA).map _
    | zero => exact isSymm_zero
    | add x y _ _ a b => exact a.add b
    | smul c x _ a => exact a.smul c
  obtain ⟨-, s, -, e⟩ := (l.extInProof_8 g r).1 T hT
  obtain ⟨m, e1, e2, e3Impl, -⟩ := (l.extInProof_8 g r).2.1 (rankLeMinpoly T) hT.2 (morGt T) _ (s.add subIsSymm)
  rw [e S, (((b1Impl g r).1 _ m).2.2.2 M k).1, (((b1Impl g r).1 _ hT).2.2.2 M k).1, e1, e2, e3Impl, mul_assoc, ← SiegelModularVarieties.hPowIdentity_8.addEqMul]
  congr 2
  rw [← add_div]; exact congrArg (· / 2) (addIdentity_447 _ _ _)
lemma injectiveIdealSpan {S : subalgebraInProof_3 r ℚ} (h : S.IsSymm) (z : ∀ m, idealSpan_2 S m = 0) : S = 0 := by
  have d : ∀ i, S i i = 0 := fun i => by
    have := z ⟨(i, i), le_rfl⟩
    simpa [idealSpan_2, dotProduct, mulVec] using this
  have o : ∀ i j, i < j → S i j = 0 := fun i j ijImpl => by
    have := z ⟨(i, j), ijImpl.le⟩
    have e : (fun k => if k = i ∨ k = j then (1 : ℚ) else 0) = Pi.single i 1 + Pi.single j 1 := by
      ext k
      by_cases a : k = i
      · subst a; simp [Pi.single_apply, ijImpl.ne]
      · by_cases b : k = j
        · subst b; simp [Pi.single_apply, a]
        · simp [Pi.single_apply, a, b]
    simp only [idealSpan_2, e, mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct, mulVec_single_one, col_apply, d,
      Pi.add_apply, h.apply i j] at this
    linarith
  ext i j
  rcases lt_trichotomy i j with c | rfl | c
  exacts [o i j c, d i, (h.apply j i).trans (o j i c)]
lemma bijectiveGtIdealSpan {𝔲 : Sub r} (hu : IsSymmSubCondition 𝔲) : ∃ s : Finset (PrimrecConstCondition r), Function.Bijective fun (S : 𝔲) (m : s) => idealSpan_2 S.1 m.1 := by
  classical
  let f : PrimrecConstCondition r → Module.Dual ℚ 𝔲 := fun m =>
    { toFun := fun S => idealSpan_2 S.1 m
      map_add' := fun a b => by simp [idealSpan_2, add_mulVec]
      map_smul' := fun c a => by simp [idealSpan_2, smul_mulVec] }
  obtain ⟨κ, a, algebraicIndependentElim, sp, li⟩ := exists_linearIndependent' ℚ f
  have : Fintype κ := Fintype.ofInjective a algebraicIndependentElim
  let s := Finset.univ.image a
  let Φ : 𝔲 →ₗ[ℚ] s → ℚ := LinearMap.pi fun m => f m.1
  have inj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun S h => Subtype.ext (injectiveIdealSpan (hu _ S.2) fun m => by
    have : Submodule.span ℚ (Set.range (f ∘ a)) ≤ LinearMap.ker (Module.Dual.eval ℚ 𝔲 S) := Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩; exact congrFun h ⟨a i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    rw [sp] at this
    exact this (Submodule.subset_span (Set.mem_range_self m)))
  refine ⟨s, inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Φ)
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective inj) ?_)).1 inj⟩
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_image_of_injective _ algebraicIndependentElim, ← Subspace.dual_finrank_eq]
  exact li.fintype_card_le_finrank

theorem isAlgebraicLeN (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (b : MvPolynomialSubringCondition_2) {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (toLexInProof g M))} (hg : ValuationCondition g M c 𝒯)
    {𝔲 : Sub r} (D : distLeAdd g r M 𝔲) : ∃ n : ℕ, ∀ p ∈ detEqUniv g r, ∃ T ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲) p, matrixInProof_2 M 𝔲 T ∧
      ∀ (k : snocLast) [NumberField k], ThetaGaloisOrbits.mvPolynomialInProof_7 M ∈ k → (∀ i, rtImpl (D.θ T) i ∈ k) →
        (∀ i, IsAlgebraic ℚ (rtImpl (OptimalSubvarieties.co M T) i)) ∧ (numberFieldHeight k (rtImpl (OptimalSubvarieties.co M T))).ncard ≤ n := by
  classical
  have hu : IsSymmSubCondition 𝔲 := D.symm
  have submoduleInProof_8 := b.extInProof_2 g r M c 𝒯 hg
  obtain ⟨s, hs⟩ := bijectiveGtIdealSpan hu
  choose e he using fun m : s => hs.2 (Pi.single m 1)
  have exp : ∀ S ∈ submoduleMatrix_6 ℂ 𝔲, ∀ m', mvPolynomialGt S (some m') = ∑ m : s, mvPolynomialGt S (some m.1) * idealSpan_2 (e m).1 m' := fun S hS m' => by
    induction hS using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      have lin : ∀ m', idealSpan_2 (∑ m : s, idealSpan_2 A m.1 • e m).1 m' = ∑ m : s, idealSpan_2 A m.1 * idealSpan_2 (e m).1 m' := fun m' => by
        simp [idealSpan_2, sum_mulVec, dotProduct_sum, smul_mulVec]
      have : (⟨A, hA⟩ : 𝔲) = ∑ m : s, idealSpan_2 A m.1 • e m := hs.1 (funext fun m => by
        simp only [lin, show ∀ a : s, idealSpan_2 (e a).1 m.1 = (Pi.single a 1 : s → ℚ) m from fun a => congrFun (he a) m]
        simp [Pi.single_apply])
      simp only [idealSpanIdentity_20]
      rw [← this] at lin
      exact_mod_cast lin m'
    | zero => simp [mvPolynomialGt]
    | add x y _ _ a b => simp only [addIdentity_447, add_mul, Finset.sum_add_distrib, ← a, ← b]
    | smul c x _ a => simp only [mulIdentity_196, mul_assoc, ← Finset.mul_sum, ← a]
  let q : ℕ := ∏ x : s × PrimrecConstCondition r, (idealSpan_2 (e x.1).1 x.2).den
  have q0 : 0 < q := Finset.prod_pos fun _ _ => Rat.den_pos _
  let Ω := Fintype.piFinset fun _ : Ox r => Polynomial.nthRootsFinset q (1 : ℂ)
  refine ⟨Ω.card, fun p hp => ?_⟩
  choose cc hc using (submoduleInProof_8.off p hp).2
  let t : s → ℂ := fun m => Complex.log (OptimalSubvarieties.co M p (none, cc none) / OptimalSubvarieties.co M p (some m.1, cc (some m.1))) / (Real.pi * I)
  let S : Pt r := ∑ m : s, t m • (e m).1.map (Rat.cast : ℚ → ℂ)
  have hS : S ∈ submoduleMatrix_6 ℂ 𝔲 := Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (e m).2, rfl⟩)
  have W : ∀ T ∈ detEqUniv g r, OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲) T = _ := fun T h => (((l.extInProof_3 g r).2.2 T h).2.2.2.2.2 𝔲 hu).2.2.2
  have addMembership : p + distBound_6 g S ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲) p := W p hp ▸ ⟨S, hS, rfl⟩
  have x0 : ex (0 / 2) = 1 := by simp [ex]
  have elimIff : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
  have n0 : OptimalSubvarieties.co M (p + distBound_6 g S) (none, cc none) ≠ 0 := by
    rw [distBoundEqMul l b.hB1 M hu hp hS, valueEqZero_247, x0, mul_one]; exact hc none
  have n1 : ∀ m ∈ s, OptimalSubvarieties.co M (p + distBound_6 g S) (some m, cc (some m)) = OptimalSubvarieties.co M (p + distBound_6 g S) (none, cc none) := fun m hm => by
    have : mvPolynomialGt S (some m) = t ⟨m, hm⟩ := by
      have : mvPolynomialGt S (some m) = ∑ a : s, t a * mvPolynomialGt ((e a).1.map (Rat.cast : ℚ → ℂ)) (some m) := by
        simp [S, mvPolynomialGt, sum_mulVec, dotProduct_sum, smul_mulVec]
      simp only [this, idealSpanIdentity_20, show ∀ a : s, idealSpan_2 (e a).1 m = (Pi.single a 1 : s → ℚ) ⟨m, hm⟩ from fun a => congrFun (he a) ⟨m, hm⟩]
      simp [Pi.single_apply, apply_ite]
    rw [distBoundEqMul l b.hB1 M hu hp hS, distBoundEqMul l b.hB1 M hu hp hS, valueEqZero_247, x0, mul_one, this, ex,
      show 2 * Real.pi * I * (t ⟨m, hm⟩ / 2) = t ⟨m, hm⟩ * (Real.pi * I) by ring, div_mul_cancel₀ _ elimIff,
      Complex.exp_log (div_ne_zero (hc _) (hc _)), mul_div_cancel₀ _ (hc _)]
  refine ⟨_, addMembership, ⟨s, cc, hs, n0, n1⟩, fun k _ hz hk => ?_⟩
  have hT := addMembership.1
  generalize p + distBound_6 g S = T at n0 n1 hk hT ⊢
  have sub : numberFieldHeight k (rtImpl (OptimalSubvarieties.co M T)) ⊆ (fun ω : Ox r → ℂ => rtImpl fun i : elimAddCases g r M => OptimalSubvarieties.co M T i * ω i.1) '' Ω := by
    rintro _ ⟨σ, hσ, rfl⟩
    obtain ⟨T', -, -, cjImpl⟩ := b.conjInProof g r M hg.maxIdentity.1 hg.overSpec σ (hσ _ (by rw [SiegelModularVarieties.mvPolynomialInProof_7, powEqMvPolynomial hg.maxIdentity.1]; exact zpow_mem hz _)) T hT
    obtain ⟨γ, hγ, T₁, h1, e1⟩ := (D.sep T hT T' cjImpl.2.1).1 (simpAllOneNeZero (D.evalIffFilter hT)
      ((subNeIffGt (neIffDegree D cjImpl)).trans (funext fun i => hσ _ (hk i))))
    have e2 := subNeIffGt cjImpl
    rw [e1, mulDivMulLeftEq (((submoduleInProof_8.mem γ).1 hγ).2 T₁ h1.1)] at e2
    obtain ⟨S', hS', rfl⟩ := W T hT ▸ h1
    rw [funext (distBoundEqMul l b.hB1 M hu hT hS')] at e2
    refine ⟨fun o => ex (mvPolynomialGt S' o / 2), Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun o => ?_), e2⟩
    rw [Polynomial.mem_nthRootsFinset q0]
    rcases o with _ | m'
    · rw [valueEqZero_247, x0, one_pow]
    have : ∀ m : s, ∃ z : ℤ, q * (mvPolynomialGt S' (some m.1) * idealSpan_2 (e m).1 m') = 2 * z := fun m => by
      have h := congrFun e2 ((some m.1, cc (some m.1)), (none, cc none))
      simp only [rtImpl, n1 _ m.2, valueEqZero_247, x0, mul_one, div_self n0, map_one, mul_div_cancel_left₀ _ n0] at h
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
      obtain ⟨w, hw⟩ : (idealSpan_2 (e m).1 m').den ∣ q := Finset.dvd_prod_of_mem (fun x : s × PrimrecConstCondition r => (idealSpan_2 (e x.1).1 x.2).den)
        (Finset.mem_univ (m, m'))
      have a : mvPolynomialGt S' (some m.1) = 2 * n := mul_left_cancel₀ elimIff (by linear_combination hn)
      have d : ((idealSpan_2 (e m).1 m' : ℚ) : ℂ) * (idealSpan_2 (e m).1 m').den = (idealSpan_2 (e m).1 m').num := by
        exact_mod_cast Rat.mul_den_eq_num (idealSpan_2 (e m).1 m')
      exact ⟨n * w * (idealSpan_2 (e m).1 m').num, by rw [a, hw]; push_cast; linear_combination 2 * n * w * d⟩
    choose z hz using this
    rw [ex, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨∑ m, z m, ?_⟩
    have : q * mvPolynomialGt S' (some m') = 2 * ∑ m, (z m : ℂ) := by
      rw [exp S' hS', Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => hz m
    push_cast
    linear_combination Real.pi * I * this
  have fin := (Ω.finite_toSet.image _).subset sub
  refine ⟨fun i => ?_, (Set.ncard_le_ncard sub (Ω.finite_toSet.image _)).trans
    ((Set.ncard_image_le Ω.finite_toSet).trans_eq (Set.ncard_coe_finset _))⟩
  have : IsAlgebraic k (rtImpl (OptimalSubvarieties.co M T) i) := (G.f.coeffX_4 k.toSubfield (SiegelModularVarieties.hPowIdentity_8.countableInProof_2 _ fun a h => SiegelModularVarieties.hPowIdentity_8.isAlgebraicInProof k h)).2.1 _
    ((fin.image fun x => x i).countable.mono (by rintro _ ⟨σ, h, rfl⟩; exact ⟨_, ⟨σ, h, rfl⟩, rfl⟩))
  exact this.restrictScalars ℚ
end OptimalSubvarieties.ThetaGaloisOrbits

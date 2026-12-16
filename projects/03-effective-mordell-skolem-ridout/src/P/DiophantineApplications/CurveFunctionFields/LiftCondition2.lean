module
public import P.DiophantineApplications.PlaneModelHeights.LiftCondition
import P.DiophantineApplications.CurveFunctionFields.HprimEval2
import P.DiophantineApplications.CurveFunctionFields.HprimResultant
import P.DiophantineApplications.CurveFunctionFields.HprimEval
import P.DiophantineApplications.CurveFunctionFields.ValuationSubringValuation

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement

private theorem valuationLtOne_72 {F K : Type} [Field F] [Field K] [Algebra F K]
    (O : pointsImpl F K) {f : K} (hf : f ∈ O.1) :
    O.1.valuation (f - algebraMap F K (valueImpl O f)) < 1 := by
  have e : valueImpl O f = (O.2.2 f hf).choose := by simp [valueImpl, hf]
  rw [e]
  exact (O.2.2 f hf).choose_spec

private theorem valueEqC_3 {F K : Type} [Field F] [Field K] [Algebra F K]
    (O : pointsImpl F K) {f : K} {c : F} (hf : f ∈ O.1) (h : O.1.valuation (f - algebraMap F K c) < 1) :
    valueImpl O f = c := by
  by_contra hNeInProof
  have e : algebraMap F K (valueImpl O f - c) =
      (f - algebraMap F K c) - (f - algebraMap F K (valueImpl O f)) := by rw [map_sub]; ring
  have hlt : O.1.valuation (algebraMap F K (valueImpl O f - c)) < 1 := by
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h (valuationLtOne_72 O hf))
  rw [Arithmetic.CurveFunctionFields.ArithmeticCondition_132.wEqOne O.2.1 (sub_ne_zero.2 hNeInProof)]
    at hlt
  exact lt_irrefl _ hlt

private theorem valueEqZero_933 {F K : Type} [Field F] [Field K] [Algebra F K]
    (O : pointsImpl F K) {f : K} (hf : f ∉ O.1) : valueImpl O f = 0 := by
  simp [valueImpl, hf]

private theorem specEqMapRingHom_3 {k F : Type} [Field k] [Field F] (z : PointImpl k F) (ι : k →+* F)
    (hz : ∀ c, z.val c = ι c) (G : k[X][X]) : spec z G = G.map (mapRingHom ι) := by
  have h1 : ∀ B : k[X], supportMonomial_8 z B = B.map ι := fun B => by
    ext n
    rw [supportMonomial_8, finsetSum_coeff, coeff_map]
    simp only [coeff_monomial, hz]
    rw [Finset.sum_ite_eq']
    split_ifs with hn
    · rfl
    · rw [notMem_support_iff.mp hn, map_zero]
  ext1 n
  rw [spec, finsetSum_coeff, coeff_map]
  simp only [coeff_monomial, h1]
  rw [Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · rw [notMem_support_iff.mp hn, coe_mapRingHom, Polynomial.map_zero]

private theorem encardLeCard_5 {α β : Type} (f : α → β) (T : Finset β) {m : ℕ∞}
    (hm : ∀ b, (f ⁻¹' {b}).encard ≤ m) : (f ⁻¹' (T : Set β)).encard ≤ (T.card : ℕ∞) * m := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert b T hb ih =>
    rw [Finset.coe_insert, Set.insert_eq, Set.preimage_union, Finset.card_insert_of_notMem hb]
    calc (f ⁻¹' {b} ∪ f ⁻¹' (T : Set β)).encard ≤ (f ⁻¹' {b}).encard + (f ⁻¹' (T : Set β)).encard :=
          Set.encard_union_le _ _
      _ ≤ m + (T.card : ℕ∞) * m := add_le_add (hm b) ih
      _ = ((T.card + 1 : ℕ) : ℕ∞) * m := by push_cast; ring

private theorem bLePow {G : ℕ → ℕ} (hG : ValuationCondition G) (k x : ℕ) : x ≤ G^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hx : x ≤ G x :=
      le_trans (le_trans (by omega : x ≤ x + 2) (Nat.le_self_pow (by omega) _)) (hG.2 x)
    exact le_trans hx (ih _)

private theorem finsuppLeCard (g : ℕ) : 2 * g * (1 + g + g ^ 2 * (2 * g - 1)) ≤ (g + 2) ^ (g + 2) := by
  rcases lt_or_ge g 3 with h | h
  · interval_cases g <;> norm_num
  · calc 2 * g * (1 + g + g ^ 2 * (2 * g - 1)) ≤ 2 * g * (1 + g + g ^ 2 * (2 * g)) := by
          gcongr; omega
      _ ≤ (g + 2) ^ 5 := by ring_nf; nlinarith [Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 5)]
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem primPartInProof {k K : Type} [Field k] [DecidableEq k] [Field K] [Algebra k K]
    {P : k[X][X]} {t y : K}
    (hM : IsModel P t y) : IsModel P.primPart t y := by
  have hP0 : P ≠ 0 := fun h => by simpa [h] using hM.natDegree_pos
  have hc : P.content ≠ 0 := fun h => hP0 (content_eq_zero_iff.1 h)
  have hdegImpl : P.primPart.natDegree = P.natDegree := natDegree_primPart P
  refine ⟨hM.transcendental, hM.adjoin_eq, ?_, hdegImpl ▸ hM.natDegree_pos, hdegImpl ▸ hM.natDegree_eq⟩
  have oneLeExpExp := hM.root
  rw [eq_C_content_mul_primPart P, eval₂_mul, eval₂_C] at oneLeExpExp
  refine (mul_eq_zero.1 oneLeExpExp).resolve_left fun h => hM.transcendental ⟨P.content, hc, ?_⟩
  simpa using h

private theorem degreeLePrimPart {k : Type} [Field k] [DecidableEq k] {P : k[X][X]} {g : ℕ}
    (hP0 : P ≠ 0) (hdegImpl : DegreeLe P g) : DegreeLe P.primPart g := by
  have hc : P.content ≠ 0 := fun h => hP0 (content_eq_zero_iff.1 h)
  refine ⟨(natDegree_primPart P).symm ▸ hdegImpl.1, fun i => ?_⟩
  by_cases hq : P.primPart.coeff i = 0
  · rw [hq, natDegree_zero]; exact Nat.zero_le _
  · have e : P.coeff i = P.content * P.primPart.coeff i := by
      conv_lhs => rw [eq_C_content_mul_primPart P]
      rw [coeff_C_mul]
    refine le_trans (natDegree_le_of_dvd (dvd_mul_left _ _) ?_) (e ▸ hdegImpl.2 i)
    exact mul_ne_zero hc hq

theorem liftCondition_165 : LiftCondition_87 := by
  classical
  intro hvalImpl hgcImpl hgen hMulMemAdjoin G G' hlift F₀ F K _ _ _ _ _ _ _ P t y g hC hdegImpl hM
  set ι := algebraMap F₀ F with hι
  let z : PointImpl F₀ F := ⟨⊤, ι.comp (⊤ : Subring F₀).subtype⟩
  have hz : ∀ c, z.val c = ι c := fun c => by
    simp only [PointImpl.val]
    split_ifs with h
    · rfl
    · exact absurd (Subring.mem_top c) h
  have hdefImpl : ∀ Γ, TendstoHeightPushCondition z Γ := fun Γ =>
    ⟨fun _ _ => Subring.mem_top _, fun _ => Subring.mem_top _⟩
  have hspec : spec z P = P.map (mapRingHom ι) := specEqMapRingHom_3 z ι hz P
  have cardInProof_128 : IsModel (spec z P) t y := hspec ▸ hM
  obtain ⟨K₀, _, _, t₀, y₀, hC₀, hOneBound_23⟩ :
      ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra F₀ K₀) (t₀ y₀ : K₀),
        IsCurveFunctionField F₀ K₀ ∧ IsModel P t₀ y₀ := by
    rcases hgcImpl F₀ P with h | ⟨Γ, hΓ⟩
    · exact h
    · exact absurd cardInProof_128 (hΓ F z (hdefImpl Γ) K t y hC)
  have hsmoothInProof : functionFieldGenus F K = functionFieldGenus F₀ K₀ := by
    obtain ⟨Γ, hΓ⟩ := hgen F₀ K₀ P t₀ y₀ hC₀ hOneBound_23
    exact hΓ F z (hdefImpl Γ) K t y cardInProof_128
  have hP0 : P ≠ 0 := fun h => by simpa [h] using hOneBound_23.natDegree_pos
  set Q := P.primPart with hQ
  have logInProof_165 : IsModel Q t₀ y₀ := primPartInProof hOneBound_23
  have hMvPolynomialIdentity_8 : DegreeLe Q g := degreeLePrimPart hP0 hdegImpl
  set MvPolynomialEvalCondition_17 := {p : F₀ × F₀ | Q.evalEval p.1 p.2 = 0 ∧ (derivative Q).evalEval p.1 p.2 = 0}
    with hSing
  have hEncardEqBy_4 : MvPolynomialEvalCondition_17.encard ≤ (g ^ 2 * (2 * g - 1) : ℕ) := by
    have := Arithmetic.CurveFunctionFields.hprimResultant F₀ K₀ Q t₀ y₀ g logInProof_165 hMvPolynomialIdentity_8 (isPrimitive_primPart P)
    exact_mod_cast this
  have hLeadingCoeffNeLeadingCoeffNeZero : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP0
  set S : Set F₀ := {0} ∪ {a | P.leadingCoeff.eval a = 0} ∪ Prod.fst '' MvPolynomialEvalCondition_17 with hS
  have hroots : {a | P.leadingCoeff.eval a = 0}.encard ≤ g := by
    have e : {a | P.leadingCoeff.eval a = 0} = (P.leadingCoeff.roots.toFinset : Set F₀) := by
      ext a; simp [mem_roots hLeadingCoeffNeLeadingCoeffNeZero]
    rw [e, Set.encard_coe_eq_coe_finsetCard]
    have h1 := (Multiset.toFinset_card_le P.leadingCoeff.roots).trans (card_roots' _)
    have h2 : P.leadingCoeff.natDegree ≤ g := hdegImpl.2 _
    exact_mod_cast h1.trans h2
  have hEncardEqBy_2 : S.encard ≤ (1 + g + g ^ 2 * (2 * g - 1) : ℕ) := by
    calc S.encard ≤ ({0} ∪ {a | P.leadingCoeff.eval a = 0} : Set F₀).encard +
          (Prod.fst '' MvPolynomialEvalCondition_17).encard :=
          Set.encard_union_le _ _
      _ ≤ (1 + g : ℕ∞) + (g ^ 2 * (2 * g - 1) : ℕ) := by
          gcongr
          · exact (Set.encard_union_le _ _).trans (by rw [Set.encard_singleton]; gcongr)
          · exact Set.encard_image_le _ _ |>.trans hEncardEqBy_4
      _ = (1 + g + g ^ 2 * (2 * g - 1) : ℕ) := by push_cast; ring
  have hSfinImpl : S.Finite := Set.finite_of_encard_le_coe hEncardEqBy_2
  have hnatImpl : (P.map (mapRingHom ι)).natDegree = P.natDegree :=
    natDegree_map_eq_of_injective (Polynomial.map_injective ι ι.injective) P
  have hfr : finrank F⟮t⟯ K = P.natDegree := by rw [← hM.natDegree_eq, hnatImpl]
  have hfin : FiniteDimensional F⟮t⟯ K :=
    Module.finite_of_finrank_pos (by rw [hfr, ← hnatImpl]; exact hM.natDegree_pos)
  have hFilterEqBy_3 : ∀ c : F,
      ((fun O : pointsImpl F K => valueImpl O t) ⁻¹' {c}).encard ≤ ((2 * g : ℕ) : ℕ∞) := by
    intro c
    refine ((hvalImpl F K).2 t hM.transcendental hfin c).trans ?_
    have : finrank F⟮t⟯ K ≤ g := hfr ▸ hdegImpl.1
    exact_mod_cast Nat.mul_le_mul_left 2 this
  set B : Set (pointsImpl F K) := (fun O : pointsImpl F K => valueImpl O t) ⁻¹' (ι '' S) with hB
  have hBle : B.encard ≤ G' g := by
    have hfin' : (ι '' S).Finite := hSfinImpl.image ι
    have e : ι '' S = (hfin'.toFinset : Set F) := (Set.Finite.coe_toFinset hfin').symm
    have h1 := encardLeCard_5 (fun O : pointsImpl F K => valueImpl O t) hfin'.toFinset hFilterEqBy_3
    rw [← e] at h1
    have h2 : (hfin'.toFinset.card : ℕ∞) ≤ (1 + g + g ^ 2 * (2 * g - 1) : ℕ) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, ← e]
      exact (Set.encard_image_le _ _).trans hEncardEqBy_2
    have h3 : 2 * g * (1 + g + g ^ 2 * (2 * g - 1)) ≤ G' g :=
      (finsuppLeCard g).trans ((hlift.1.2 g).trans ((bLePow hlift.1 98 (G g)).trans
        (by rw [← Function.iterate_succ_apply]; exact hlift.2 g)))
    calc B.encard ≤ (hfin'.toFinset.card : ℕ∞) * ((2 * g : ℕ) : ℕ∞) := h1
      _ ≤ ((1 + g + g ^ 2 * (2 * g - 1) : ℕ) : ℕ∞) * ((2 * g : ℕ) : ℕ∞) := by gcongr
      _ = ((2 * g * (1 + g + g ^ 2 * (2 * g - 1)) : ℕ) : ℕ∞) := by push_cast; ring
      _ ≤ G' g := by exact_mod_cast h3
  refine ⟨K₀, inferInstance, inferInstance, t₀, y₀, B, hC₀, hOneBound_23, hsmoothInProof.symm, hBle, ?_, ?_⟩
  · intro P' t' y' hM'
    obtain ⟨Γ, hΓ⟩ := hMulMemAdjoin F₀ P P' ⟨K₀, inferInstance, inferInstance, t₀, y₀, t', y', hOneBound_23, hM'⟩
    obtain ⟨t'', y'', h⟩ := hΓ F z (hdefImpl Γ) K t y cardInProof_128
    exact ⟨t'', y'', specEqMapRingHom_3 z ι hz P' ▸ h⟩
  · intro O hO a b ha hb
    have hmemB : ∀ c ∈ S, valueImpl O t = ι c → False := fun c hc he => hO ⟨c, hc, he.symm⟩
    have ht : t ∈ O.1 := by
      by_contra h
      exact hmemB 0 (by simp [hS]) (by rw [valueEqZero_933 O h, map_zero])
    have hlc : P.leadingCoeff.eval a ≠ 0 := fun h => hmemB a (by simp [hS, h]) ha.symm
    have addBoundCls : O.1.valuation (t - algebraMap F K (ι a)) < 1 := by
      rw [ha]; exact valuationLtOne_72 O ht
    have hPrimPart : ∀ c : F₀,
        (P.map (mapRingHom ι)).leadingCoeff.eval (ι c) = ι (P.leadingCoeff.eval c) := by
      intro c
      rw [leadingCoeff_map_of_injective (Polynomial.map_injective ι ι.injective), coe_mapRingHom,
        eval_map, eval₂_at_apply]
    have hy : y ∈ O.1 := by
      by_contra h
      have := Arithmetic.CurveFunctionFields.EffectiveCaseTorsionCondition.CharZeroDegreeLeCondition_2.leadingCoeffEqZero O.2 hM.root ht h addBoundCls
      rw [hPrimPart, map_eq_zero] at this
      exact hlc this
    have hyb : O.1.valuation (y - algebraMap F K (ι b)) < 1 := by
      rw [hb]; exact valuationLtOne_72 O hy
    have hSphereMembership_4 : P.evalEval a b = 0 := by
      have := Arithmetic.CurveFunctionFields.EffectiveCaseTorsionCondition.CharZeroDegreeLeCondition_2.evalEvalEqZero O.2 hM.root ht hy addBoundCls hyb
      rwa [map_mapRingHom_evalEval, map_eq_zero] at this
    have hcont : P.content.eval a ≠ 0 := by
      intro h
      apply hlc
      rw [eq_C_content_mul_primPart P, leadingCoeff_mul, leadingCoeff_C, eval_mul, h, zero_mul]
    have hEvalEvalIdentity : Q.evalEval a b = 0 := by
      rw [eq_C_content_mul_primPart P, evalEval_mul, evalEval_C] at hSphereMembership_4
      exact (mul_eq_zero.1 hSphereMembership_4).resolve_left hcont
    have hDerivativeDistinct_4 : (derivative Q).evalEval a b ≠ 0 := fun h =>
      hmemB a (Or.inr ⟨(a, b), ⟨hEvalEvalIdentity, h⟩, rfl⟩) ha.symm
    obtain ⟨valuationSubringRatFunc_4, hSubalgebraEqSubmodule, ht₀, hy₀, hArithmeticHprimEval, hArithmeticHprimEval_2⟩ := Arithmetic.CurveFunctionFields.hprimEval
      F₀ K₀ Q t₀ y₀ hC₀ logInProof_165 (isPrimitive_primPart P) a b hEvalEvalIdentity hDerivativeDistinct_4
    exact ⟨⟨valuationSubringRatFunc_4, hSubalgebraEqSubmodule⟩, valueEqC_3 _ ht₀ hArithmeticHprimEval,
      valueEqC_3 _ hy₀ hArithmeticHprimEval_2⟩

end Corollaries.Curves

module
public import P.DiophantineApplications.CurveDerivativeSizes.LiftConditionCondition

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Corollaries.ModelValuationSubringFieldAdjoinData

private lemma valueNonneg_2 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma degreeLe {k : Type} [Field k] {P : k[X][X]} {g₁ g₂ : ℕ} (h : DegreeLe P g₁)
    (hg : g₁ ≤ g₂) : DegreeLe P g₂ :=
  ⟨h.1.trans hg, fun i => (h.2 i).trans hg⟩

private lemma inlCondition {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K}
    {g₁ g₂ : ℕ} {H : ℝ} (h : InlCondition F t y g₁ H f) (hg : g₁ ≤ g₂) : InlCondition F t y g₂ H f := by
  obtain ⟨A, B, hB, hA, hBd, h1, h2, h3⟩ := h
  exact ⟨A, B, hB, degreeLe hA hg, hBd.trans hg, h1, h2, h3⟩

private lemma sizeInProof_2 {k F L M : Type} [Field k] [Field F] [NumberField F] [Field L]
    [Algebra k L] [Fintype M] {D : M → Derivation k L L} {z : PointImpl L F} {S : Finset L}
    {Ξ : M → Finset L} {E E' : ℝ}
    (h : MatrixDerivationCondition D z S Ξ E) (hE : E ≤ E') : MatrixDerivationCondition D z S Ξ E' :=
  fun a b ha hb hw => (h a b ha hb hw).trans hE

private lemma powBoundInProof_1828 {G : ℕ → ℕ} (hAlgebraMapIdentity_8 : ValuationConditionJumpCondition) (hG : ValuationCondition G) (g n : ℕ) :
    G^[40] g ≤ G^[99] g ∧ 2 * G^[40] g ≤ G^[99] g ∧
      G^[40] (g + G^[40] g + n) + G^[40] g ≤ G^[99] (g + n) := by
  obtain ⟨-, -, -, hmono, hHmonoArithmetic, -⟩ := hAlgebraMapIdentity_8 G hG
  have hsum : ∀ i b x y, x ≤ G^[i] b → y ≤ G^[i] b → x + y ≤ G^[i + 1] b :=
    fun i b x y hx hy => (hHmonoArithmetic i b x y hx hy).1
  refine ⟨hmono 40 99 g g (by norm_num) le_rfl, ?_, ?_⟩
  · calc 2 * G^[40] g = G^[40] g + G^[40] g := by ring
      _ ≤ G^[41] g := hsum 40 g _ _ le_rfl le_rfl
      _ ≤ G^[99] g := hmono 41 99 g g (by norm_num) le_rfl
  · have hb : g + n ≤ G^[40] (g + n) := hmono 0 40 (g + n) (g + n) (by norm_num) le_rfl
    have hgb : G^[40] g ≤ G^[40] (g + n) := hmono 40 40 g (g + n) le_rfl (by omega)
    have h1 : g + G^[40] g + n ≤ G^[41] (g + n) := by
      have : g + n + G^[40] g ≤ G^[41] (g + n) := hsum 40 (g + n) (g + n) (G^[40] g) hb hgb
      omega
    have h2 : G^[40] (g + G^[40] g + n) ≤ G^[81] (g + n) := by
      rw [show 81 = 40 + 41 from rfl, Function.iterate_add_apply]
      exact hmono 40 40 _ _ le_rfl h1
    have h3 : G^[40] g ≤ G^[81] (g + n) := hmono 40 81 g (g + n) (by norm_num) (by omega)
    exact (hsum 81 (g + n) _ _ h2 h3).trans (hmono 82 99 (g + n) (g + n) (by norm_num) le_rfl)

private lemma encardStrictBound_3 {α : Type} {T B : Set α} {a b c : ℕ} (hT : (a : ℕ∞) < T.encard)
    (hB : B.encard ≤ b) (h : c + b ≤ a) : (c : ℕ∞) < (T \ B).encard := by
  by_contra hc'
  have hc := not_lt.mp hc'
  have : T.encard ≤ (a : ℕ∞) :=
    calc T.encard ≤ (T \ B).encard + B.encard := Set.encard_le_encard_sdiff_add_encard T B
      _ ≤ c + b := add_le_add hc hB
      _ = ((c + b : ℕ) : ℕ∞) := by push_cast; rfl
      _ ≤ a := by exact_mod_cast h
  exact absurd hT (not_lt.mpr this)

private lemma heightLeMax_2 {ι κ F : Type} [Fintype ι] [Fintype κ] [Field F] [NumberField F]
    (c : ι → F) (p : κ → F) (a b : ℕ) (gp X e : ℝ) (hgp : 0 < gp) (hX : 0 ≤ X) (hab : 2 * a ≤ b)
    (hc : ∑ j, ht (c j) ≤ a * X) (hp : ∑ l, ht (p l) ≤ a * X) :
    ((1 / gp) * (∑ j, Height.logHeight₁ (c j) + ∑ l, Height.logHeight₁ (p l)) + e) / finrank ℚ F ≤
      b * X / gp + max 0 e := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have hd0Impl : (finrank ℚ F : ℝ) ≠ 0 := by positivity
  have differentiableOnEqExp : ∀ x : F, Height.logHeight₁ x = finrank ℚ F * ht x := by
    intro x
    unfold ht
    field_simp
  simp only [differentiableOnEqExp, ← Finset.mul_sum]
  have key : ((1 / gp) * (finrank ℚ F * ∑ j, ht (c j) + finrank ℚ F * ∑ l, ht (p l)) + e) /
      finrank ℚ F = (∑ j, ht (c j) + ∑ l, ht (p l)) / gp + e / finrank ℚ F := by
    field_simp
  rw [key]
  have hsum : ∑ j, ht (c j) + ∑ l, ht (p l) ≤ b * X :=
    calc ∑ j, ht (c j) + ∑ l, ht (p l) ≤ (2 * a : ℕ) * X := by push_cast; linarith
      _ ≤ b * X := mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hX
  refine add_le_add (div_le_div_of_nonneg_right hsum hgp.le) ?_
  rcases le_total 0 e with he | he
  · exact (div_le_self he hd).trans (le_max_right _ _)
  · exact (div_nonpos_of_nonpos_of_nonneg he (by linarith)).trans (le_max_left _ _)

theorem hGGErr : LiftConditionCondition_18 := by
  intro hAlgebraMapIdentity_8 hGG_6 hGG_5 familyInProof_3 hGG_3 hGG_4 hVMemL hEE conjHpreimageSub_2 G G' liftInProof_39 injectiveAlgebraMap_25
  obtain ⟨hG, hGG'⟩ := liftInProof_39
  have hBS := hGG_3 hVMemL hAlgebraMapIdentity_8 conjHpreimageSub_2 familyInProof_3 G hG injectiveAlgebraMap_25
  have sumCondition_5 := hGG_4 hVMemL hAlgebraMapIdentity_8 G hG injectiveAlgebraMap_25
  have hHGG_12 := hGG_5 hGG_6
  intro N Q err distCone F K _ _ _ _ P₀ t y D g g' H A M φ _ _ _ _ _ P q Φ 𝒰 S T hmodImpl hDt hdegImpl hFinrankIdentity hq
    hCard hΦ h𝒰 hS hg' hQ hT
  obtain ⟨Z, ν, _, _, _, ρ, c, co, 𝒲, B, hcard, hρ, hSc, hHcardHBcard_2, hHcardHBcard, defaultInProof_2, hBcard, hB, hAevalIdentity_6⟩ :=
    hBS F K P₀ t y D g H A M φ P q Φ 𝒰 S hmodImpl hDt hdegImpl hFinrankIdentity hCard hΦ h𝒰 hS
  obtain ⟨hOrderBound, h2, hcountImpl⟩ := powBoundInProof_1828 hAlgebraMapIdentity_8 hG g (N g')
  have hPowEqHGG : G^[40] g ≤ g' := hOrderBound.trans ((hGG' g).trans hg')
  set T' : Set ((M ⊕ ν → F) × (M → M ⊕ ν → F)) := {idealSpan | ∃ (x : M → pointsImpl F K) (z : PointImpl P.L F),
    (∀ i, x i ∈ T ∧ x i ∉ B) ∧ DerivationPointPointsErrData P z (Sum.elim q x) ∧ (∀ u ∈ 𝒰, u ∈ z.A ∧ z.val u ≠ 0) ∧
      EndCondition ρ c idealSpan.1 idealSpan.2 ∧ (∀ i, idealSpan.1 (.inl i) = valueImpl (x i) t) ∧
      (∀ u ∈ 𝒰, idealSpan.1 (.inr (co u)) = z.val u ∧
        ∀ s, idealSpan.2 s (.inr (co u)) = z.val (P.pd (.inr s) u)) ∧
      ∑ l, ht (idealSpan.1 l) ≤ G^[40] g * (1 + H + ∑ i, (ht (valueImpl (x i) t) + ht (valueImpl (x i) y)))}
  have hDense : OverValuationCondition_2 (N g') T' := by
    intro R hR0Impl hDegreeLeMul
    have hTB : (G^[40] (g + G^[40] g + N g') : ℕ∞) < (T \ B).encard :=
      encardStrictBound_3 hT hBcard (hcountImpl.trans (hGG' _))
    obtain ⟨x, hxTImpl, hHGG_19, hxR⟩ := sumCondition_5 F K P₀ t y D (g + G^[40] g) (N g') H A M φ P Φ 𝒲 R (T \ B) hmodImpl
      (degreeLe hdegImpl (Nat.le_add_right _ _)) (by omega)
      (fun f => inlCondition (hΦ f) (Nat.le_add_right _ _))
      (fun O hO => ⟨(hB O hO.2).1, (hB O hO.2).2.2.1⟩)
      (fun h hh => ⟨(defaultInProof_2 h hh).1.trans (Nat.le_add_left _ _), (defaultInProof_2 h hh).2⟩) hR0Impl hDegreeLeMul hTB
    have hstab : ∀ j, ∀ f ∈ (Sum.elim q x j).1, D f ∈ (Sum.elim q x j).1 := by
      rintro (j | i) f hf
      · exact hq j f hf
      · exact (hB (x i) (hxTImpl i).2).2.2.2 f hf
    obtain ⟨z, hz⟩ := hEE F K D (A ⊕ M) P (Sum.elim q x) hstab
    obtain ⟨hHGG_18, p, v, hV, hptImpl, hHGG_22, hHGG_25⟩ := hAevalIdentity_6 x z (fun i => (hxTImpl i).2) hz hHGG_19
    refine ⟨(p, v), ⟨x, z, fun i => ⟨(hxTImpl i).1, (hxTImpl i).2⟩, hz, hHGG_18, hV, hptImpl, hHGG_22, hHGG_25⟩, ?_⟩
    have hpx : (p ∘ Sum.inl) = fun i => valueImpl (x i) t := funext hptImpl
    change MvPolynomial.eval (p ∘ Sum.inl) R ≠ 0
    rw [hpx]
    exact hxR
  obtain ⟨⟨p, v⟩, hHcard_9, finsuppSingle_53⟩ := distCone g' Z M ν ρ (hcard.trans hPowEqHGG)
    (fun i => (conjHpreimageSub_2 (Z ⊕ M ⊕ ν) Empty (G^[40] g) g' (ρ i) 0).1 hPowEqHGG (hρ i)) F hQ c T'
    (fun idealSpan hpvImpl => by obtain ⟨x, z, -, -, -, hV, -⟩ := hpvImpl; exact hV) hDense
  obtain ⟨x, z, hHGG_26, hz, hHGG_18, -, hptImpl, hHGG_22, hHGG_25⟩ := hHcard_9
  refine ⟨x, z, fun i => ⟨(hHGG_26 i).1, (hB _ (hHGG_26 i).2).2.2.1, (hB _ (hHGG_26 i).2).2.2.2⟩, hz,
    fun u hu => (hHGG_18 u hu).2, ?_⟩
  intro Ξ hTypeInProof_8 powerSeriesCoeff_13
  have hU : ∀ u ∈ 𝒰, u ∈ z.A ∧ u⁻¹ ∈ z.A ∧ z.val u ≠ 0 ∧ p (.inr (co u)) = z.val u ∧
      ∀ s, (P.pd ∘ Sum.inr) s u ∈ z.A ∧ v s (.inr (co u)) = z.val ((P.pd ∘ Sum.inr) s u) :=
    fun u hu => ⟨(hHGG_18 u hu).1, hz.inv u (hHGG_18 u hu).1 (hHGG_18 u hu).2, (hHGG_18 u hu).2, (hHGG_22 u hu).1,
      fun s => ⟨hz.intermediateFieldAlgebraicNumbers (.inr s) u (hHGG_18 u hu).1, (hHGG_22 u hu).2 s⟩⟩
  have hSb : ∀ b ∈ S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩,
      z.val b ≠ 0 ∧ ∃ j, c j = z.val b := by
    intro b hb
    obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_map.mp hb
    change z.val (algebraMap F P.L c₀) ≠ 0 ∧ ∃ j, c j = z.val (algebraMap F P.L c₀)
    rw [(hz.const c₀).2]
    exact ⟨(hS c₀ hc₀).1, hSc c₀ hc₀⟩
  have hH : 0 ≤ H :=
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => valueNonneg_2 _).trans hFinrankIdentity
  have hX : 0 ≤ ∑ i, (ht (valueImpl (x i) t) + ht (valueImpl (x i) y)) :=
    Finset.sum_nonneg fun _ _ => add_nonneg (valueNonneg_2 _) (valueNonneg_2 _)
  refine sizeInProof_2
    (hHGG_12 F F P.L Z M ν (P.pd ∘ Sum.inr) z 𝒰 co _ Ξ c p v _ hU hSb hTypeInProof_8 powerSeriesCoeff_13 finsuppSingle_53) ?_
  refine heightLeMax_2 c p (G^[40] g) (G' g) _ _ _ (by positivity) (by linarith) (h2.trans (hGG' g))
    (hHcardHBcard_2.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))) hHGG_25

end Corollaries.Curves

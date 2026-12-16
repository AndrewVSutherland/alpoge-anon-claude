module
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Sized

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.Field
open AbcStatement NumberField Height MvPolynomial Module
open Fintype (card)

section Values
variable {K F : Type} [Field K] [Field F]

private theorem pointEq (z : PointImpl K F) {x : K} (h : x ∈ z.A) : z.val x = z.φ ⟨x, h⟩ := by
  unfold PointImpl.val; simp [h]

private theorem valueEqZero_2 (z : PointImpl K F) : z.val 0 = 0 := by
  rw [pointEq z (zero_mem _)]; exact map_zero z.φ

private theorem valuationEqOne (z : PointImpl K F) : z.val 1 = 1 := by
  rw [pointEq z (one_mem _)]; exact map_one z.φ

private theorem valuationNeZero (z : PointImpl K F) {x : K} (hx : x ≠ 0) (h : x ∈ z.A) (h' : x⁻¹ ∈ z.A) :
    z.val x ≠ 0 := by
  have key : z.φ ⟨x, h⟩ * z.φ ⟨x⁻¹, h'⟩ = 1 := by
    rw [← map_mul, ← map_one z.φ]; congr 1; exact Subtype.ext (mul_inv_cancel₀ hx)
  rw [pointEq z h]; exact left_ne_zero_of_mul_eq_one key

end Values

section Bounds
variable {G G' : ℕ → ℕ}

private theorem powBoundInProof_49 (hG : ValuationCondition G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem mulLePow_3 (hG : ValuationCondition G) (b : ℕ) : b ≤ G b := by
  nlinarith [powBoundInProof_49 hG b]

private theorem powBoundInProof_6 (hG : ValuationCondition G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  calc G^[i] b ≤ G^[i] b' := hG.1.iterate i hb
    _ ≤ G^[k] (G^[i] b') := Function.id_le_iterate_of_id_le (mulLePow_3 hG) k _
    _ = G^[i + k] b' := by rw [add_comm, Function.iterate_add_apply]

private theorem powBoundInProof_185 (hL : Lift G G') {k b b' : ℕ} (hk : k ≤ 99) (hb : b ≤ b') :
    G^[k] b ≤ G' b' :=
  (powBoundInProof_6 hL.1 hk hb).trans (hL.2 b')

private theorem addLeMax_3 (hG : ValuationCondition G) {x y i b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ 6 * x ≤ G^[i + 1] b := by
  have h := powBoundInProof_49 hG (G^[i] b)
  have hxy := Nat.mul_le_mul hx hy
  rw [Function.iterate_succ_apply']
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

end Bounds

section PairFilterLogUpdateCommData

private theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded g P) : Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, boundedDegree h hb, he⟩

private theorem sizedInProof {g g' : ℕ} {X : FieldCharZeroCharZeroContractionData} {τ γ ι : Type} [Fintype τ] [Fintype γ]
    [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (h : g ≤ g') (hS : SizedImpl g X y c w) :
    SizedImpl g' X y c w :=
  ⟨hS.indep, hS.base, hS.top, hS.card_le.trans h, fun j => algOfSize h (hS.size.1 j),
    fun l => algOfSize h (hS.size.2.1 l), fun i => algOfSize h (hS.size.2.2 i)⟩

private theorem cardLeCard {g : ℕ} {τ K : Type} [Field K] {y : τ → K} {S S' : Finset K}
    (h : FormsNcardCondition g y S) (hS : S' ⊆ S) : FormsNcardCondition g y S' :=
  ⟨(Finset.card_le_card hS).trans h.1, fun x hx => h.2 x (hS hx)⟩

private abbrev indepInProof_4 (X : FieldCharZeroCharZeroContractionData) {τ : Type} [Fintype τ] (y : τ → X.K)
    (h : AlgebraicIndependent ℚ y) : FieldCharZeroCharZeroQuotData where
  K := X.K
  τ := τ
  y := y
  indep := h

end PairFilterLogUpdateCommData

private theorem valueNeZero_36 {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    [DecidableEq ι] {d : ι → Derivation ℚ K K} {u : ι → K} (h : matrixDet_2 d u ≠ 0) (i : ι) :
    u i ≠ 0 := by
  intro hi
  apply h
  unfold matrixDet_2
  exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [hi]

private theorem arithmeticOne {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r : ℝ}
    {t : σ → F} (h : e ≤ e') (hr : MvPolynomialAevalCondition_2 e r t) : MvPolynomialAevalCondition_2 e' r t := by
  obtain ⟨H, h0, hd, hc, he⟩ := hr
  exact ⟨H, h0, hd.trans h, hc, he⟩

private theorem logNonneg_2 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F)))

private theorem valueNonneg_2 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x := by
  unfold ht; positivity

private abbrev MatrixDetCarrier (X : FieldCharZeroCharZeroContractionData) {K₀ B : Type} [Field K₀] (ι : K₀ →+* X.K) {n : ℕ}
    (u : B → Fin n → K₀) : Type :=
  {p : B × (Fin X.s → Fin n) // matrixDet_2 X.D (ι ∘ u p.1 ∘ p.2) ≠ 0}

section Arithmetic

private theorem mulLeAdd_60 {Λ J K t s n g : ℝ} (hJBound_5 : Λ ≤ J) (hΛ : 0 ≤ Λ) (hK : 0 ≤ K) (hn : n ≤ g)
    (hJImpl : 0 ≤ J) (ht : t ≤ K * (1 + s)) (hs : Λ * s ≤ n * J) : Λ * t ≤ K * (1 + g) * J := by
  have h1 := mul_le_mul_of_nonneg_left ht hΛ
  have h2 := mul_le_mul_of_nonneg_left
    (add_le_add hJBound_5 (hs.trans (mul_le_mul_of_nonneg_right hn hJImpl))) hK
  linarith

private theorem addBound_741 {Λ J N K s m : ℝ} (hJBound_5 : Λ ≤ J) (hN : 0 ≤ N) (hMulNonneg_4 : 0 ≤ K * J)
    (hm : m ≤ N) (hs : Λ * s ≤ m * (K * J)) : Λ * (N + s) ≤ (N + N * K) * J := by
  have h1 := mul_le_mul_of_nonneg_right hm hMulNonneg_4
  have h2 := mul_le_mul_of_nonneg_right hJBound_5 hN
  linarith

private theorem mulLeJ_8 {Λ J M A k : ℝ} (hΛ : 0 < Λ) (hk : 0 ≤ k) (hJImpl : 0 ≤ J)
    (hM : k * M ≤ Λ) (hA : Λ * A ≤ M * J) : k * A ≤ J := by
  refine le_of_mul_le_mul_left ?_ hΛ
  have h1 := mul_le_mul_of_nonneg_left hA hk
  have h2 := mul_le_mul_of_nonneg_right hM hJImpl
  linarith

private theorem mulBoundInProof_426 {d J k S S' A : ℝ} (hd : 0 < d) (hk : 0 < k) (h : d * J ≤ k * S)
    (h' : S ≤ S' + d * A) (hA : 2 * k * A ≤ J) : 1 / (2 * k) * d * J ≤ S' := by
  rw [mul_assoc, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  have h1 := mul_le_mul_of_nonneg_left h' hk.le
  have h2 := mul_le_mul_of_nonneg_left hA hd.le
  linarith

private theorem tLeAdd {t K s₁ s₂ a b g J : ℝ} (hK : 0 ≤ K) (hJImpl : 1 ≤ J)
    (ht : t ≤ K * (1 + (s₁ + s₂))) (h₁ : s₁ ≤ a * J) (h₂ : s₂ ≤ b * J) (hab : a + b ≤ g) :
    t ≤ K * (g + 1) * J := by
  have h3 := mul_le_mul_of_nonneg_right hab (by linarith : (0 : ℝ) ≤ J)
  have h4 := mul_le_mul_of_nonneg_left (by linarith : 1 + (s₁ + s₂) ≤ (g + 1) * J) hK
  linarith

end Arithmetic

private theorem mvPolynomialDistinct_11 {G : ℕ → ℕ} (hG : ValuationCondition G) (gate : SizedCardCondition G) (g : ℕ) (X : FieldCharZeroCharZeroContractionData)
    {τ γ ι : Type} [Fintype τ] [Fintype γ] [Fintype ι] (y : τ → X.K) (c : γ → X.K) (w : ι → X.K)
    (hS : SizedImpl g X y c w) (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K) (hB : card B ≤ g)
    (hξ : ∀ β i, AlgOfSize g y (ξ β i)) (hj : ∀ β, matrixDet_2 X.D (ξ β) ≠ 0) :
    ∃ 𝒢 : Finset X.K, FormsNcardCondition (G g) y 𝒢 ∧ ∀ (g₁ : ℕ) (δ C : ℝ), g ≤ g₁ → 1 ≤ g₁ * δ → C ≤ g₁ →
      ∀ (F : Type) [Field F] [NumberField F] (g₂ : ℕ) (r : ℝ), g₁ + finrank ℚ F ≤ g₂ → 1 ≤ g₂ * r →
        ∀ (z : PointImpl X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) →
          G g₂ * (1 + Real.log |(discr F : ℝ)|) ≤ J → (∀ j, G g₂ * ht (z.val (c j)) ≤ J) →
          (∀ f ∈ 𝒢, ht (z.val f) ≤ C * J) → ∀ a b, δ * finrank ℚ F * J ≤
            infinitePlaceMult (fun β => z.val (matrixDet_2 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          MvPolynomialAevalCondition_2 (G g₁) (r * J) fun i => z.val (X.T i) := by
  rcases Nat.eq_zero_or_pos X.s with hs | hs
  · refine ⟨∅, ⟨by simp, by simp⟩, ?_⟩
    intro g₁ δ C _ hδ _ F _ _ g₂ r _ _ z J _ hJImpl _ _ a b hle
    have : IsEmpty (Fin X.s) := by rw [hs]; infer_instance
    have h1 : (fun β => z.val (matrixDet_2 X.D (ξ β))) = fun _ => 1 := by
      funext β; rw [matrixDet_2, Matrix.det_isEmpty, valuationEqOne]
    rw [h1] at hle
    have h0 : infinitePlaceMult (fun _ : B => (1 : F)) (fun β i => z.val (ξ β i)) a b = 0 := by
      simp [infinitePlaceMult]
    have hValueNonneg : 0 < δ := by
      by_contra h; push Not at h; nlinarith [(Nat.cast_nonneg g₁ : (0 : ℝ) ≤ g₁)]
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
    have hG1Impl : (1 : ℝ) ≤ G g₂ := by exact_mod_cast (by nlinarith [powBoundInProof_49 hG g₂] : 1 ≤ G g₂)
    have hJ1 : 1 ≤ J := by nlinarith [logNonneg_2 F]
    rw [h0] at hle
    exact absurd hle (not_le.mpr (by positivity))
  · exact gate g X τ γ ι y c w hS hs B ξ hB hξ hj

theorem compareBGt : LiftEffectiveFormCondition_2 := by
  intro compare G G' hL bGt mvPolynomialDistinct contraction gate g X τ γ μ _ _ _ y c w hS K₀ _ _ hfg ι n aevalEqPolynomial
    T₀ hT B _ u hnB hu hjacImpl
  classical
  have hG := hL.1
  have hcard := hS.card_le
  have hg0 : g ≤ G g := mulLePow_3 hG g
  obtain ⟨ψ, Sc, hMemUnionLeft_11, hMemUnionLeft_15, hContractionNeZero, hMemUnionLeft_13, hcon⟩ :=
    contraction g X τ γ μ y c w hS K₀ hfg ι n aevalEqPolynomial T₀ hT B u hnB hu hjacImpl
  have hMaxEqMaxLe : card (MatrixDetCarrier X ι u) ≤ G g := by
    calc card (MatrixDetCarrier X ι u) ≤ card (B × (Fin X.s → Fin n)) := Fintype.card_subtype_le _
      _ = card B * n ^ X.s := by simp [Fintype.card_prod]
      _ ≤ (g + 2) * (g + 2) ^ (g + 1) :=
          Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (by omega) _).trans
            (Nat.pow_le_pow_right (by omega) (by omega)))
      _ = (g + 2) ^ (g + 2) := by ring
      _ ≤ G g := hG.2 g
  obtain ⟨hHgateGate, hHgateGate_2, hgate⟩ := mvPolynomialDistinct_11 hG gate (G g) X y c w (sizedInProof hg0 hS) (MatrixDetCarrier X ι u)
    (fun β => ι ∘ u β.1.1 ∘ β.1.2) hMaxEqMaxLe (fun β i => algOfSize hg0 (hu _ _)) fun β => β.2
  obtain ⟨hIndep_14, hIndep_20, hR1⟩ := mvPolynomialDistinct (indepInProof_4 X y hS.indep) (G g) γ c Sc
    ⟨show card τ ≤ _ by omega, by omega, fun j => algOfSize hg0 (hS.size.1 j)⟩
    (cardLeCard hMemUnionLeft_15 hMemUnionLeft_13) fun f hf => by have h := hContractionNeZero f hf; rw [hS.base] at h; exact h
  have hgg : g ≤ G (G g) := hg0.trans (mulLePow_3 hG _)
  obtain ⟨hIndepElim, hIndepElim_2, hR2Impl⟩ := mvPolynomialDistinct (indepInProof_4 X y hS.indep) (G (G g)) (γ ⊕ μ) (Sum.elim c w) hHgateGate
    ⟨show card τ ≤ _ by omega, by simp only [Fintype.card_sum]; omega,
      fun l => algOfSize hgg (l.rec (hS.size.1 ·) (hS.size.2.1 ·))⟩
    hHgateGate_2 fun f _ => by
      have h : f ∈ (⊤ : IntermediateField ℚ X.K) := IntermediateField.mem_top
      rw [← hS.top] at h; exact h
  obtain ⟨U, hUuImpl, hPullEqCover, hU, hUcard⟩ : ∃ U : Finset X.K, (∀ a i, ι (u a i) ∈ U) ∧
      (∀ a, ι (matrixDet_2 aevalEqPolynomial (u a)) ∈ U) ∧ (∀ x ∈ U, x ≠ 0 ∧ AlgOfSize g y x) ∧
      U.card ≤ g * g + g := by
    refine ⟨Finset.univ.image (fun q : B × Fin n => ι (u q.1 q.2)) ∪
      Finset.univ.image (fun a => ι (matrixDet_2 aevalEqPolynomial (u a))), fun a i => Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ (a, i))), fun a => Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ a)), ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨q, rfl⟩ | ⟨a, rfl⟩
      · exact ⟨(map_ne_zero ι).mpr (valueNeZero_36 (hjacImpl q.1).1 q.2), hu q.1 q.2⟩
      · exact ⟨(map_ne_zero ι).mpr (hjacImpl a).1, (hjacImpl a).2⟩
    · calc _ ≤ _ + _ := Finset.card_union_le _ _
        _ ≤ (Finset.univ : Finset (B × Fin n)).card + (Finset.univ : Finset B).card :=
            add_le_add Finset.card_image_le Finset.card_image_le
        _ = card B * n + card B := by simp
        _ ≤ g * g + g := by gcongr <;> omega
  have hi : ∀ i, 1 ≤ i → G g ≤ G^[i] g := fun i h1 =>
    powBoundInProof_6 (i := 1) hG h1 le_rfl
  have oneBound_20 : G g ≤ G (G g) := hi 2 (by norm_num)
  have cardBound_23 : G g ≤ G (G (G g)) := hi 3 (by norm_num)
  have mulLeSubmodule : G (G g) ≤ G (G (G g)) := powBoundInProof_6 (i := 2) (j := 3) hG (by norm_num) le_rfl
  have hAddEqLeTrans_9 : g * g + g ≤ G (G (G g)) := le_trans (by nlinarith [powBoundInProof_49 hG g]) cardBound_23
  have hg1 : 2 * (g + 1) ≤ G g := by nlinarith [powBoundInProof_49 hG g]
  refine ⟨hMemUnionLeft_11 ∪ hHgateGate ∪ hIndep_14 ∪ hIndepElim ∪ U ∪ U.image (·⁻¹), ⟨?_, ?_⟩, ?_⟩
  · calc _ ≤ hMemUnionLeft_11.card + hHgateGate.card + hIndep_14.card + hIndepElim.card + U.card + (U.image (·⁻¹)).card := by
          refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
          refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
          refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
          refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
          exact Finset.card_union_le _ _
      _ ≤ 6 * G (G (G g)) := by
          have := Finset.card_image_le (s := U) (f := (·⁻¹))
          have := hMemUnionLeft_15.1
          have := hHgateGate_2.1
          have := hIndep_20.1
          have := hIndepElim_2.1
          omega
      _ ≤ G^[4] g := (addLeMax_3 (i := 3) hG le_rfl le_rfl).2.2
      _ ≤ G' g := powBoundInProof_185 hL (by norm_num) le_rfl
  · intro x hx
    obtain hx | hx | hx | hx | hx | hx :
        x ∈ hMemUnionLeft_11 ∨ x ∈ hHgateGate ∨ x ∈ hIndep_14 ∨ x ∈ hIndepElim ∨ x ∈ U ∨ x ∈ U.image (·⁻¹) := by
      simpa only [Finset.mem_union, or_assoc] using hx
    · exact algOfSize (powBoundInProof_185 (k := 1) hL (by norm_num) le_rfl) (hMemUnionLeft_15.2 x hx)
    · exact algOfSize (powBoundInProof_185 (k := 2) hL (by norm_num) le_rfl) (hHgateGate_2.2 x hx)
    · exact algOfSize (powBoundInProof_185 (k := 2) hL (by norm_num) le_rfl) (hIndep_20.2 x hx)
    · exact algOfSize (powBoundInProof_185 (k := 3) hL (by norm_num) le_rfl) (hIndepElim_2.2 x hx)
    · exact algOfSize (powBoundInProof_185 (k := 0) hL (by norm_num) le_rfl) (hU x hx).2
    · obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
      exact algOfSize (powBoundInProof_185 (k := 1) hL (by norm_num) le_rfl)
        (bGt.1 (indepInProof_4 X y hS.indep) g x' x' (hU x' hx').2 (hU x' hx').2).2.2.2.1
  intro F _ _ g' r hg' hr z J h𝒢 hdisc hcJ hwJ a b hab
  have hzcImpl : ∀ f ∈ hMemUnionLeft_11, f ∈ z.A := fun f hf => h𝒢 f <| Finset.mem_union_left _ <|
    Finset.mem_union_left _ <| Finset.mem_union_left _ <| Finset.mem_union_left _ <|
      Finset.mem_union_left _ hf
  have hMulIdentity_13 : ∀ f ∈ hHgateGate, f ∈ z.A := fun f hf => h𝒢 f <| Finset.mem_union_left _ <|
    Finset.mem_union_left _ <| Finset.mem_union_left _ <| Finset.mem_union_left _ <|
      Finset.mem_union_right _ hf
  have hz1Impl : ∀ f ∈ hIndep_14, f ∈ z.A := fun f hf => h𝒢 f <| Finset.mem_union_left _ <|
    Finset.mem_union_left _ <| Finset.mem_union_left _ <| Finset.mem_union_right _ hf
  have hz2 : ∀ f ∈ hIndepElim, f ∈ z.A := fun f hf => h𝒢 f <| Finset.mem_union_left _ <|
    Finset.mem_union_left _ <| Finset.mem_union_right _ hf
  have hzUImpl : ∀ x ∈ U, z.val x ≠ 0 := fun x hx => valuationNeZero z (hU x hx).1
    (h𝒢 x (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
    (h𝒢 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, (G' g' : ℝ) = Λ := ⟨_, rfl⟩
  rw [hΛ] at hdisc hcJ
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have realInProof_47 : (1 : ℝ) ≤ Λ := by
    rw [← hΛ]
    exact_mod_cast le_trans (by nlinarith [powBoundInProof_49 hG g'] : 1 ≤ G g')
      (powBoundInProof_185 (k := 1) hL (by norm_num) le_rfl)
  have hJBound_5 : Λ ≤ J := by
    have := mul_le_mul_of_nonneg_left (by linarith [logNonneg_2 F] :
      (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|) (by linarith : (0 : ℝ) ≤ Λ)
    linarith
  have hJ1 : 1 ≤ J := realInProof_47.trans hJBound_5
  have hIdealIdentity_21 : ∀ j, ht (z.val (c j)) ≤ J := fun j =>
    le_trans (le_mul_of_one_le_left (valueNonneg_2 _) realInProof_47) (hcJ j)
  obtain ⟨hψ, hcon'⟩ := hcon F z hzcImpl
  obtain ⟨a', b', hab'⟩ := compare F B (MatrixDetCarrier X ι u) (Fin n) (Fin X.s) Sc
    (fun β => z.val (ι (matrixDet_2 aevalEqPolynomial (u β)))) (fun β i => z.val (ι (u β i)))
    (fun β => z.val (matrixDet_2 X.D (ι ∘ u β.1.1 ∘ β.1.2))) (fun β i => z.val ((ι ∘ u β.1.1 ∘ β.1.2) i))
    (fun k => z.val k) (z.val ψ) (G g) hψ (fun β => hzUImpl _ (hPullEqCover β)) (fun β i => hzUImpl _ (hUuImpl β i))
    (fun v m hm hk β => by
      obtain ⟨e, hNeInProof, h1, h2⟩ := hcon' v m hm (fun x hx => hk ⟨x, hx⟩) β
      exact ⟨⟨(β, e), fun h0 => hNeInProof ((congrArg z.val h0).trans (valueEqZero_2 z))⟩,
        fun i' => ⟨e i', rfl⟩, h1, h2⟩) a b
  have hγ : (card γ : ℝ) ≤ g := by exact_mod_cast (by omega : card γ ≤ g)
  have hscImpl : Λ * ∑ j, ht (z.val (c j)) ≤ card γ * J := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => hcJ j
      _ = card γ * J := by simp
  have hSc : Λ * ∑ k : Sc, ht (z.val k) ≤ Sc.card * (G (G g) * (1 + g) * J) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ _k : Sc, (G (G g) * (1 + g) * J : ℝ) := Finset.sum_le_sum fun k _ =>
          mulLeAdd_60 hJBound_5 (by linarith) (Nat.cast_nonneg _) hγ (by linarith)
            (hR1 F z hz1Impl k k.2) hscImpl
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hA := addBound_741 hJBound_5 (Nat.cast_nonneg (G g))
    (mul_nonneg (by positivity) (by linarith)) (by exact_mod_cast (cardLeCard hMemUnionLeft_15 hMemUnionLeft_13).1) hSc
  have hN1 : 2 * (g + 1) * (G g + G g * (G (G g) * (1 + g))) ≤ G' g' := by
    have q1Impl : G (G g) * (1 + g) ≤ G^[3] g :=
      (addLeMax_3 (i := 2) hG le_rfl ((by omega : 1 + g ≤ G g).trans oneBound_20)).2.1
    have q2Impl : G g * (G (G g) * (1 + g)) ≤ G^[4] g :=
      (addLeMax_3 (i := 3) hG (hi 3 (by norm_num)) q1Impl).2.1
    have q3Impl : G g + G g * (G (G g) * (1 + g)) ≤ G^[5] g :=
      (addLeMax_3 (i := 4) hG (hi 4 (by norm_num)) q2Impl).1
    have q4Impl : 2 * (g + 1) * (G g + G g * (G (G g) * (1 + g))) ≤ G^[6] g :=
      (addLeMax_3 (i := 5) hG (hg1.trans (hi 5 (by norm_num))) q3Impl).2.1
    exact q4Impl.trans (powBoundInProof_185 hL (by norm_num) (by omega))
  have hLogEqDivLeSelf : 2 * ((g : ℝ) + 1) * (G g + G g * (G (G g) * (1 + g))) ≤ Λ := by
    rw [← hΛ]; exact_mod_cast hN1
  have hA2 := mulLeJ_8 (by linarith) (by positivity) (by linarith) hLogEqDivLeSelf hA
  have expInProof_151 := mulBoundInProof_426 hd (by positivity) hab hab' hA2
  have hC : ∀ f ∈ hHgateGate, ht (z.val f) ≤ ((G (G (G g)) * (g + 1) : ℕ) : ℝ) * J := by
    intro f hf
    have h1 := hR2Impl F z hz2 f hf
    rw [Fintype.sum_sum_type] at h1
    have h2 : ∑ j, ht (z.val (c j)) ≤ card γ * J := by
      calc _ ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => hIdealIdentity_21 j
        _ = card γ * J := by simp
    have h3 : ∑ l, ht (z.val (w l)) ≤ card μ * J := by
      calc _ ≤ ∑ _l : μ, J := Finset.sum_le_sum fun l _ => hwJ l
        _ = card μ * J := by simp
    have hCardIdentity_23 : (card γ : ℝ) + card μ ≤ g := by exact_mod_cast (by omega : card γ + card μ ≤ g)
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    exact tLeAdd (Nat.cast_nonneg _) hJ1 h1 h2 h3 hCardIdentity_23
  have hPowBound_4 : G (G^[4] g + g') ≤ G' g' := by
    have h5 : G^[4] g + g' ≤ G^[5] g' := (addLeMax_3 (i := 4) hG
      (powBoundInProof_6 hG le_rfl (by omega))
      (powBoundInProof_6 (i := 0) hG (by norm_num) le_rfl)).1
    calc G (G^[4] g + g') ≤ G (G^[5] g') := hG.1 h5
      _ = G^[6] g' := (Function.iterate_succ_apply' G 5 g').symm
      _ ≤ G' g' := powBoundInProof_185 hL (by norm_num) le_rfl
  have hPowIdentity_912 : (G (G^[4] g + g') : ℝ) ≤ Λ := by rw [← hΛ]; exact_mod_cast hPowBound_4
  have hr0 : 0 ≤ r := by
    by_contra h
    push Not at h
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g' : (0 : ℝ) ≤ g') h.le]
  have hδ1 : (1 : ℝ) ≤ (G^[4] g : ℕ) * (1 / (2 * (g + 1 : ℝ))) := by
    rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast hg1.trans (hi 4 (by norm_num))
  have hcomapImpl : ((G (G (G g)) * (g + 1) : ℕ) : ℝ) ≤ (G^[4] g : ℕ) := by
    have h : G (G (G g)) * (g + 1) ≤ G^[4] g := (addLeMax_3 (i := 3) hG le_rfl
      ((by omega : g + 1 ≤ G g).trans (hi 3 (by norm_num)))).2.1
    exact_mod_cast h
  have hr1 : (1 : ℝ) ≤ ((G^[4] g + g' : ℕ) : ℝ) * r := by
    rw [Nat.cast_add, add_mul]
    linarith [mul_nonneg (Nat.cast_nonneg (G^[4] g) : (0 : ℝ) ≤ _) hr0]
  have hLogIdentity_116 : (G (G^[4] g + g') : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ J :=
    (mul_le_mul_of_nonneg_right hPowIdentity_912 (by linarith [logNonneg_2 F])).trans hdisc
  have hc1 : ∀ j, (G (G^[4] g + g') : ℝ) * ht (z.val (c j)) ≤ J := fun j =>
    (mul_le_mul_of_nonneg_right hPowIdentity_912 (valueNonneg_2 _)).trans (hcJ j)
  have hd' : G^[4] g + finrank ℚ F ≤ G^[4] g + g' := by omega
  have hrel := hgate (G^[4] g) (1 / (2 * (g + 1 : ℝ))) ((G (G (G g)) * (g + 1) : ℕ) : ℝ)
    (hi 4 (by norm_num)) hδ1 hcomapImpl F (G^[4] g + g') r hd' hr1 z J hMulIdentity_13 hLogIdentity_116 hc1 hC
    a' b' expInProof_151
  rw [← Function.iterate_succ_apply' G 4 g] at hrel
  exact arithmeticOne (powBoundInProof_185 hL (by norm_num) le_rfl) hrel

end Arithmetic.V.EffectiveForm.Field

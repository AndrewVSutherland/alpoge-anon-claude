module
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Sized

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.Field
open AbcStatement NumberField Height MvPolynomial Module
open Fintype (card)

section Bounds
variable {G : ℕ → ℕ}

private lemma addBound_4 (hG : ValuationCondition G) (b : ℕ) : b + 2 ≤ G b :=
  calc b + 2 = (b + 2) ^ 1 := (pow_one _).symm
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private lemma powBoundInProof_230 (hG : ValuationCondition G) (i b : ℕ) : G^[i] b ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have := addBound_4 hG (G^[i] b)
  omega

private lemma powLeSize (hG : ValuationCondition G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' :=
  ((hG.1.iterate i) hb).trans (monotone_nat_of_le_succ (fun k => powBoundInProof_230 hG k b') hij)

private lemma addLePow_108 (hG : ValuationCondition G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b ∧ G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  set m := G^[i] b
  have hpowImpl : x ^ y ≤ G m := calc
    x ^ y ≤ (m + 2) ^ y := Nat.pow_le_pow_left (by omega) y
    _ ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G m := hG.2 m
  have hsq : (m + 2) * (m + 2) ≤ G m := calc
    (m + 2) * (m + 2) = (m + 2) ^ 2 := (sq _).symm
    _ ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G m := hG.2 m
  exact ⟨by nlinarith, (Nat.mul_le_mul hx hy).trans (by nlinarith), hpowImpl, hG.1 hx⟩

private lemma xLePow_3 (hG : ValuationCondition G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) : x ≤ G^[j] b :=
  hx.trans (powLeSize hG hij le_rfl)

end Bounds

section PairFilterLogUpdateCommData

private lemma boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded g P) (hg : g ≤ g') :
    Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private lemma algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : AlgOfSize g y x)
    (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, h0, hb, hH⟩ := h
  exact ⟨H, h0, boundedDegree hb hg, hH⟩

private lemma unfoldInProof_3 {τ K : Type} [Field K] {y : τ → K} {S : Finset K} {g g' : ℕ} (h : FormsNcardCondition g y S) (hg : g ≤ g') :
    FormsNcardCondition g' y S :=
  ⟨h.1.trans hg, fun x hx => algOfSize (h.2 x hx) hg⟩

private lemma cardLeCard {τ K : Type} [Field K] {y : τ → K} {S T : Finset K} {g : ℕ} (h : FormsNcardCondition g y S) (hT : T ⊆ S) :
    FormsNcardCondition g y T :=
  ⟨(Finset.card_le_card hT).trans h.1, fun x hx => h.2 x (hT hx)⟩

private lemma cardUnionLeAddLeAdd {τ K : Type} [Field K] [DecidableEq K] {y : τ → K} {S T : Finset K} {g g' : ℕ}
    (hS : FormsNcardCondition g y S) (hT : FormsNcardCondition g' y T) : FormsNcardCondition (g + g') y (S ∪ T) := by
  refine ⟨(Finset.card_union_le _ _).trans (Nat.add_le_add hS.1 hT.1), fun x hx => ?_⟩
  rcases Finset.mem_union.1 hx with h | h
  exacts [algOfSize (hS.2 x h) (Nat.le_add_right _ _), algOfSize (hT.2 x h) (Nat.le_add_left _ _)]

private lemma sizedInProof {g g' : ℕ} {X : FieldCharZeroCharZeroContractionData} {τ γ ι : Type} [Fintype τ] [Fintype γ] [Fintype ι] {y : τ → X.K}
    {c : γ → X.K} {w : ι → X.K} (h : SizedImpl g X y c w) (hg : g ≤ g') : SizedImpl g' X y c w :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => algOfSize (h.size.1 j) hg,
    fun l => algOfSize (h.size.2.1 l) hg, fun i => algOfSize (h.size.2.2 i) hg⟩

private lemma arithmeticOne {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r : ℝ} {t : σ → F}
    (h : MvPolynomialAevalCondition_2 e r t) (he : e ≤ e') : MvPolynomialAevalCondition_2 e' r t := by
  obtain ⟨H, h0, hd, hc, hH⟩ := h
  exact ⟨H, h0, hd.trans he, hc, hH⟩

end PairFilterLogUpdateCommData

section Values
variable {K F : Type} [Field K] [Field F]

private lemma pointEq (z : PointImpl K F) {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  unfold PointImpl.val; simp [h]

private lemma valueEqZero_2 (z : PointImpl K F) : z.val 0 = 0 := by
  rw [pointEq z (zero_mem _)]; exact map_zero z.φ

private lemma valuationEqOne (z : PointImpl K F) : z.val 1 = 1 := by
  rw [pointEq z (one_mem _)]; exact map_one z.φ

private lemma valuationNeZero (z : PointImpl K F) {y : K} (hy : y ≠ 0) (h : y ∈ z.A) (h' : y⁻¹ ∈ z.A) : z.val y ≠ 0 := by
  have key : z.φ ⟨y, h⟩ * z.φ ⟨y⁻¹, h'⟩ = 1 := by
    rw [← map_mul, ← map_one z.φ]; congr 1; exact Subtype.ext (mul_inv_cancel₀ hy)
  rw [pointEq z h]; exact left_ne_zero_of_mul_eq_one key

end Values

private lemma valueNeZero_252 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    {d : ι → Derivation ℚ K K} {v : ι → K} (h : matrixDet_2 d v ≠ 0) (i : ι) : v i ≠ 0 := by
  intro hi
  apply h
  unfold matrixDet_2
  exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [hi]

private lemma valueNonneg_2 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma logNonneg_2 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F)))

private lemma mvPolynomialDistinct_11 {G : ℕ → ℕ} (hG : ValuationCondition G) (gate : SizedCardCondition G) {g : ℕ} {X : FieldCharZeroCharZeroContractionData} {τ γ μ : Type}
    [Fintype τ] [Fintype γ] [Fintype μ] {y : τ → X.K} {c : γ → X.K} {w : μ → X.K} (hS : SizedImpl g X y c w)
    (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K) (hB : card B ≤ g) (hξ : ∀ β i, AlgOfSize g y (ξ β i))
    (hNeInProof : ∀ β, matrixDet_2 X.D (ξ β) ≠ 0) :
    ∃ 𝒢 : Finset X.K, FormsNcardCondition (G g) y 𝒢 ∧ ∀ (g₁ : ℕ) (δ C : ℝ), g ≤ g₁ → 1 ≤ g₁ * δ → C ≤ g₁ →
      ∀ (F : Type) [Field F] [NumberField F] (g₂ : ℕ) (r : ℝ), g₁ + finrank ℚ F ≤ g₂ → 1 ≤ g₂ * r →
        ∀ (z : PointImpl X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) → G g₂ * (1 + Real.log |(discr F : ℝ)|) ≤ J →
          (∀ j, G g₂ * ht (z.val (c j)) ≤ J) → (∀ f ∈ 𝒢, ht (z.val f) ≤ C * J) → ∀ a b,
          δ * finrank ℚ F * J ≤ infinitePlaceMult (fun β => z.val (matrixDet_2 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          MvPolynomialAevalCondition_2 (G g₁) (r * J) fun i => z.val (X.T i) := by
  rcases Nat.eq_zero_or_pos X.s with hs | hs
  · refine ⟨∅, ⟨by simp, by simp⟩, ?_⟩
    intro g₁ δ C _ hδ _ F _ _ g₂ r _ _ z J _ hJImpl _ _ a b hle
    have : IsEmpty (Fin X.s) := by rw [hs]; infer_instance
    have h1 : (fun β => z.val (matrixDet_2 X.D (ξ β))) = fun _ => 1 := by
      funext β; rw [matrixDet_2, Matrix.det_isEmpty, valuationEqOne]
    have h0 : infinitePlaceMult (fun _ : B => (1 : F)) (fun β i => z.val (ξ β i)) a b = 0 := by simp [infinitePlaceMult]
    rw [h1, h0] at hle
    have hg₁ : (0 : ℝ) ≤ g₁ := Nat.cast_nonneg _
    have hValueNonneg : 0 < δ := by
      by_contra h
      have := mul_nonpos_of_nonneg_of_nonpos hg₁ (not_lt.1 h)
      linarith
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have hG2Impl : (2 : ℝ) ≤ G g₂ := by exact_mod_cast (by omega : 2 ≤ g₂ + 2).trans (addBound_4 hG g₂)
    have hJ0Impl : 0 < J := lt_of_lt_of_le (mul_pos (by linarith) (by linarith [logNonneg_2 F])) hJImpl
    have := mul_pos (mul_pos hValueNonneg hd) hJ0Impl
    linarith
  · exact gate g X τ γ μ y c w hS hs B ξ hB hξ hNeInProof

private lemma subgroupIffMatrix {G : ℕ → ℕ} (hG : ValuationCondition G) (g : ℕ) :
    (G g + G g * G (G g) * (g + 1)) * (2 * (g + 1)) ≤ G^[6] g ∧
    G g + G (G g) + G (g + g * (g + 1) ^ g) + G (G (g + g * (g + 1) ^ g)) + (2 * (g * g + g) + G g) ≤ G^[8] g ∧
    g + g * (g + 1) ^ g + 2 * (g + 1) + G (G (g + g * (g + 1) ^ g)) * (g + 1) ≤ G^[8] g := by
  have analyticAtInProof : ∀ k, g ≤ G^[k] g := fun k => xLePow_3 hG (i := 0) (le_refl g) (Nat.zero_le k)
  have l1 : g + 1 ≤ G^[1] g := by have := addBound_4 hG g; exact (by omega : g + 1 ≤ g + 2).trans this
  have hPowLeG : ∀ k, 1 ≤ k → G g ≤ G^[k] g := fun k hk => xLePow_3 hG (i := 1) (le_refl (G g)) hk
  have l2Impl : G (G g) ≤ G^[2] g := le_rfl
  have expLeNorm : g + g * (g + 1) ^ g ≤ G^[4] g :=
    (addLePow_108 hG (analyticAtInProof 3) (addLePow_108 hG (analyticAtInProof 2) (addLePow_108 hG l1 (analyticAtInProof 1)).2.2.1).2.1).1
  have logLeMul : G (G (g + g * (g + 1) ^ g)) ≤ G^[6] g := (addLePow_108 hG (addLePow_108 hG expLeNorm expLeNorm).2.2.2 (addLePow_108 hG expLeNorm expLeNorm).2.2.2).2.2.2
  refine ⟨?_, ?_, ?_⟩
  · have a2 := (addLePow_108 hG (addLePow_108 hG (hPowLeG 2 (by omega)) l2Impl).2.1 (xLePow_3 hG l1 (by omega : 1 ≤ 3))).2.1
    have a3 := (addLePow_108 hG (hPowLeG 4 (by omega)) a2).1
    have a4Impl := (addLePow_108 hG (xLePow_3 hG l1 (by omega : 1 ≤ 4)) (xLePow_3 hG l1 (by omega : 1 ≤ 4))).1
    have ackBound_2 := (addLePow_108 hG a3 a4Impl).2.1
    convert ackBound_2 using 2; ring
  · have a1 := (addLePow_108 hG (hPowLeG 2 (by omega)) l2Impl).1
    have a3 := (addLePow_108 hG (xLePow_3 hG a1 (by omega : 3 ≤ 5)) (addLePow_108 hG expLeNorm expLeNorm).2.2.2).1
    have a4Impl := (addLePow_108 hG a3 logLeMul).1
    have b2Impl := (addLePow_108 hG (addLePow_108 hG (analyticAtInProof 1) (analyticAtInProof 1)).2.1 (analyticAtInProof 2)).1
    have b4Impl := (addLePow_108 hG (addLePow_108 hG b2Impl b2Impl).1 (hPowLeG 4 (by omega))).1
    have c1 := (addLePow_108 hG a4Impl (xLePow_3 hG b4Impl (by omega : 5 ≤ 7))).1
    convert c1 using 2; ring
  · have a2 := (addLePow_108 hG (xLePow_3 hG expLeNorm (by omega : 4 ≤ 6)) (xLePow_3 hG (addLePow_108 hG l1 l1).1 (by omega : 2 ≤ 6))).1
    have a3 := (addLePow_108 hG logLeMul (xLePow_3 hG l1 (by omega : 1 ≤ 6))).2.1
    have a4Impl := (addLePow_108 hG a2 a3).1
    convert a4Impl using 2; ring

theorem compareBGt : LiftEffectiveFormCondition_2 := by
  intro compare G G' hL logHeightInProof_12 mvPolynomialDistinct contraction gate g X τ γ μ _ _ _ y c w hS K₀ _ _ hfg ι n aevalEqPolynomial T₀ hT B _ u
    hnB hu hj
  classical
  have hG := hL.1
  have hcard := hS.card_le
  have hDerivativeIdentity_2 : g + 2 ≤ G^[1] g := addBound_4 hG g
  let E : FieldCharZeroCharZeroQuotData := { K := X.K, τ := τ, y := y, indep := hS.indep }
  obtain ⟨ψ, S, hMemUnionLeft_11, hFc, hAbsoluteValue_5, hHinfty_2, hcon⟩ := contraction g X τ γ μ y c w hS K₀ hfg ι n aevalEqPolynomial T₀ hT B u hnB hu hj
  have flatAlgebraMap : FormsNcardCondition (G g) y S := cardLeCard hFc hHinfty_2
  obtain ⟨hIndep_14, hF1Impl, hR1⟩ := mvPolynomialDistinct E (G g) γ c S
    ⟨by change card τ ≤ G^[1] g; omega, by change card γ ≤ G^[1] g; omega,
      fun j => algOfSize (hS.size.1 j) (by change g ≤ G^[1] g; omega)⟩ flatAlgebraMap
    (fun f hf => hS.base ▸ hAbsoluteValue_5 f hf)
  let B' := {p : B × (Fin X.s → Fin n) // matrixDet_2 X.D (ι ∘ u p.1 ∘ p.2) ≠ 0}
  let ξ : B' → Fin X.s → X.K := fun p => ι ∘ u p.1.1 ∘ p.1.2
  have hlev := subgroupIffMatrix hG g
  set g0Impl := g + g * (g + 1) ^ g
  have hIdealDistinct_5 : g ≤ g0Impl := Nat.le_add_right _ _
  have hB' : card B' ≤ g0Impl := by
    refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have h1 : n ^ X.s ≤ (g + 1) ^ g := (Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : card B ≤ g := by omega
    calc card B * n ^ X.s ≤ g * (g + 1) ^ g := Nat.mul_le_mul h2 h1
      _ ≤ g0Impl := Nat.le_add_left _ _
  obtain ⟨hHgateGate, hFg, hgate⟩ := mvPolynomialDistinct_11 hG gate (sizedInProof hS hIdealDistinct_5) B' ξ hB'
    (fun β i => algOfSize (hu _ _) hIdealDistinct_5) (fun β => β.2)
  have hAddBoundIdentity_4 : g0Impl ≤ G g0Impl := by have := addBound_4 hG g0Impl; omega
  obtain ⟨hIndepElim, hMap_2, hR2Impl⟩ := mvPolynomialDistinct E (G g0Impl) (γ ⊕ μ) (Sum.elim c w) hHgateGate
    ⟨by change card τ ≤ G g0Impl; omega, by rw [Fintype.card_sum]; omega, fun l => by
      rcases l with j | l
      exacts [algOfSize (hS.size.1 j) (by omega), algOfSize (hS.size.2.1 l) (by omega)]⟩ hFg
    (fun f _ => by rw [hS.top]; exact IntermediateField.mem_top)
  let V : Finset X.K := Finset.univ.image (fun q : B × Fin n => ι (u q.1 q.2)) ∪
    Finset.univ.image (fun a => ι (matrixDet_2 aevalEqPolynomial (u a)))
  have hOneIdentity_15 : ∀ a i, ι (u a i) ∈ V := fun a i => Finset.mem_union_left _
    (Finset.mem_image_of_mem (fun q : B × Fin n => ι (u q.1 q.2)) (Finset.mem_univ (a, i)))
  have hVjImpl : ∀ a, ι (matrixDet_2 aevalEqPolynomial (u a)) ∈ V := fun a => Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun a => ι (matrixDet_2 aevalEqPolynomial (u a))) (Finset.mem_univ a))
  have hVa : ∀ x ∈ V, AlgOfSize g y x := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h <;> obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 h
    exacts [hu q.1 q.2, (hj q).2]
  have hVc : V.card ≤ g * g + g := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_image_le).trans ?_)
      ((Finset.card_image_le).trans ?_))
    · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      exact Nat.mul_le_mul (by omega) (by omega)
    · rw [Finset.card_univ]; omega
  have hFUImpl : FormsNcardCondition (2 * (g * g + g) + G g) y (V ∪ V.image (·⁻¹)) := by
    refine ⟨(Finset.card_union_le _ _).trans (by have := Finset.card_image_le (s := V) (f := (·⁻¹)); omega),
      fun x hx => ?_⟩
    rcases Finset.mem_union.1 hx with h | h
    · exact algOfSize (hVa x h) (by omega)
    · obtain ⟨x, hxV, rfl⟩ := Finset.mem_image.1 h
      exact algOfSize (logHeightInProof_12.1 E g x x (hVa x hxV) (hVa x hxV)).2.2.2.1 (by omega)
  set g₁ := g0Impl + 2 * (g + 1) + G (G g0Impl) * (g + 1)
  have naturalInProof_44 : G g + G (G g) + G g0Impl + G (G g0Impl) + (2 * (g * g + g) + G g) ≤ G' g :=
    hlev.2.1.trans ((powLeSize hG (by omega : 8 ≤ 99) le_rfl).trans (hL.2 g))
  have addBound_3 : g₁ ≤ G^[8] g := hlev.2.2
  have hG₁ : G g₁ ≤ G' g :=
    ((addLePow_108 hG addBound_3 addBound_3).2.2.2).trans ((powLeSize hG (by omega : 9 ≤ 99) le_rfl).trans (hL.2 g))
  refine ⟨hMemUnionLeft_11 ∪ hIndep_14 ∪ hHgateGate ∪ hIndepElim ∪ (V ∪ V.image (·⁻¹)),
    unfoldInProof_3 (cardUnionLeAddLeAdd (cardUnionLeAddLeAdd (cardUnionLeAddLeAdd (cardUnionLeAddLeAdd hFc hF1Impl) hFg) hMap_2) hFUImpl) naturalInProof_44, ?_⟩
  intro F _ _ g' r hg' hr z J hz hJImpl hcJ hwJ a b hab
  have hzcImpl : ∀ f ∈ hMemUnionLeft_11, f ∈ z.A := fun f h => hz f (by simp [h])
  have hz1Impl : ∀ f ∈ hIndep_14, f ∈ z.A := fun f h => hz f (by simp [h])
  have hMulIdentity_13 : ∀ f ∈ hHgateGate, f ∈ z.A := fun f h => hz f (by simp [h])
  have hz2 : ∀ f ∈ hIndepElim, f ∈ z.A := fun f h => hz f (by simp [h])
  have hzV : ∀ x ∈ V, x ∈ z.A ∧ x⁻¹ ∈ z.A := fun x hx =>
    ⟨hz x (Finset.mem_union_right _ (Finset.mem_union_left _ hx)),
      hz _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))⟩
  have hgg' : g ≤ g' := by omega
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have differentiableOnEqExp := logNonneg_2 F
  have hM2 : 2 ≤ G' g' := by
    have := addBound_4 hG g'
    exact (by omega : 2 ≤ g' + 2).trans (this.trans ((powLeSize hG (by omega : 1 ≤ 99) le_rfl).trans (hL.2 g')))
  set M : ℝ := (G' g' : ℝ) with hM
  have hM1 : (1 : ℝ) ≤ M := by rw [hM]; exact_mod_cast (by omega : 1 ≤ G' g')
  have hMJ : M ≤ J := calc
    M = M * 1 := (mul_one M).symm
    _ ≤ M * (1 + Real.log |(discr F : ℝ)|) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ ≤ J := hJImpl
  have hJ1 : 1 ≤ J := hM1.trans hMJ
  have hIdealIdentity_21 : ∀ j, ht (z.val (c j)) ≤ J := fun j =>
    (le_mul_of_one_le_left (valueNonneg_2 _) hM1).trans (hcJ j)
  have hIteratedPreimageMembership : M * ∑ j, ht (z.val (c j)) ≤ g * J := by
    rw [Finset.mul_sum]
    calc ∑ j, M * ht (z.val (c j)) ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => hcJ j
      _ = card γ * J := by simp
      _ ≤ g * J := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : card γ ≤ g)) (by linarith)
  have expInProof_149 : (0 : ℝ) ≤ G (G g) := Nat.cast_nonneg _
  have hRS : ∀ f ∈ S, M * ht (z.val f) ≤ G (G g) * (g + 1) * J := fun f hf => by
    have h := hR1 F z hz1Impl f hf
    calc M * ht (z.val f) ≤ M * (G (G g) * (1 + ∑ j, ht (z.val (c j)))) :=
          mul_le_mul_of_nonneg_left h (by linarith)
      _ = G (G g) * (M + M * ∑ j, ht (z.val (c j))) := by ring
      _ ≤ G (G g) * (J + g * J) := mul_le_mul_of_nonneg_left (by linarith) expInProof_149
      _ = G (G g) * (g + 1) * J := by ring
  have hFinitePlaceEqLog : M * ∑ k : S, ht (z.val k) ≤ G g * (G (G g) * (g + 1) * J) := by
    rw [Finset.mul_sum]
    calc ∑ k : S, M * ht (z.val k) ≤ ∑ _k : S, G (G g) * (g + 1) * J :=
          Finset.sum_le_sum fun k _ => hRS k k.2
      _ = S.card * (G (G g) * (g + 1) * J) := by simp
      _ ≤ G g * (G (G g) * (g + 1) * J) := mul_le_mul_of_nonneg_right (by exact_mod_cast flatAlgebraMap.1) (by positivity)
  have algebraMapInProof_176 : ((G g + G g * G (G g) * (g + 1)) * (2 * (g + 1)) : ℝ) ≤ M := by
    rw [hM]; exact_mod_cast hlev.1.trans ((powLeSize hG (by omega : 6 ≤ 99) hgg').trans (hL.2 g'))
  have finsuppSingle_53 : (G g + ∑ k : S, ht (z.val k)) * (2 * (g + 1)) ≤ J := by
    have hN : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
    have h1 : M * ((G g + ∑ k : S, ht (z.val k)) * (2 * (g + 1))) ≤ M * J := by
      calc M * ((G g + ∑ k : S, ht (z.val k)) * (2 * (g + 1)))
          = (M * G g + M * ∑ k : S, ht (z.val k)) * (2 * (g + 1)) := by ring
        _ ≤ (G g * J + G g * (G (G g) * (g + 1) * J)) * (2 * (g + 1)) := by
          have e1 : M * G g ≤ G g * J := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hMJ hN
          exact mul_le_mul_of_nonneg_right (add_le_add e1 hFinitePlaceEqLog) (by positivity)
        _ = (G g + G g * G (G g) * (g + 1)) * (2 * (g + 1)) * J := by ring
        _ ≤ M * J := mul_le_mul_of_nonneg_right algebraMapInProof_176 (by linarith)
    exact le_of_mul_le_mul_left h1 (by linarith)
  obtain ⟨a', b', hab'⟩ := compare F B B' (Fin n) (Fin X.s) S (fun β => z.val (ι (matrixDet_2 aevalEqPolynomial (u β))))
    (fun β i => z.val (ι (u β i))) (fun β => z.val (matrixDet_2 X.D (ξ β))) (fun β i => z.val (ξ β i))
    (fun k => z.val k) (z.val ψ) (G g) (hcon F z hzcImpl).1
    (fun β => valuationNeZero z ((map_ne_zero ι).mpr (hj β).1) (hzV _ (hVjImpl β)).1 (hzV _ (hVjImpl β)).2)
    (fun β i => valuationNeZero z ((map_ne_zero ι).mpr (valueNeZero_252 (hj β).1 i)) (hzV _ (hOneIdentity_15 β i)).1
      (hzV _ (hOneIdentity_15 β i)).2)
    (fun v m hm hk β => by
      obtain ⟨e, hNeInProof, h1, h2⟩ := (hcon F z hzcImpl).2 v m hm (fun x hx => hk ⟨x, hx⟩) β
      exact ⟨⟨(β, e), fun h0 => hNeInProof (by rw [show matrixDet_2 X.D (ι ∘ u β ∘ e) = 0 from h0, valueEqZero_2])⟩,
        fun i' => ⟨e i', rfl⟩, h1, h2⟩) a b
  set analyticAtNeSum := infinitePlaceMult (fun β => z.val (matrixDet_2 X.D (ξ β))) (fun β i => z.val (ξ β i)) a' b'
  have hfsImpl : 1 / (2 * ((g : ℝ) + 1)) * finrank ℚ F * J ≤ analyticAtNeSum := by
    have hg1 : (0 : ℝ) ≤ g + 1 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hab' hg1
    have h2 := mul_le_mul_of_nonneg_left finsuppSingle_53 hd.le
    have h3 : (finrank ℚ F : ℝ) * J ≤ 2 * (g + 1) * analyticAtNeSum := by linear_combination 2 * hab + 2 * h1 + h2
    rw [show 1 / (2 * ((g : ℝ) + 1)) * finrank ℚ F * J = finrank ℚ F * J / (2 * (g + 1)) by ring,
      div_le_iff₀ (by positivity)]
    linarith
  have hG₂ : G (g₁ + g') ≤ G' g' := by
    have a1 := (addLePow_108 hG (addBound_3.trans (powLeSize hG le_rfl hgg')) (xLePow_3 hG (le_refl g') (by omega : 0 ≤ 8))).1
    exact (addLePow_108 hG a1 a1).2.2.2.trans ((powLeSize hG (by omega : 10 ≤ 99) le_rfl).trans (hL.2 g'))
  have hAddIdentity_164 : (G (g₁ + g') : ℝ) ≤ M := by rw [hM]; exact_mod_cast hG₂
  have hr0 : 0 < r := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g' : (0 : ℝ) ≤ g') (not_lt.1 h)
    linarith
  have hrel := hgate g₁ (1 / (2 * ((g : ℝ) + 1))) ((G (G g0Impl) * (g + 1) : ℕ) : ℝ) (by omega)
    (by
      rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
      exact_mod_cast (by omega : 2 * (g + 1) ≤ g₁))
    (by exact_mod_cast (by omega : G (G g0Impl) * (g + 1) ≤ g₁))
    F (g₁ + g') r (by omega)
    (by push_cast; rw [add_mul]; linarith [mul_nonneg (Nat.cast_nonneg g₁ : (0 : ℝ) ≤ g₁) hr0.le])
    z J hMulIdentity_13
    (le_trans (mul_le_mul_of_nonneg_right hAddIdentity_164 (by linarith)) hJImpl)
    (fun j => le_trans (mul_le_mul_of_nonneg_right hAddIdentity_164 (valueNonneg_2 _)) (hcJ j))
    (fun f hf => by
      have h := hR2Impl F z hz2 f hf
      rw [Fintype.sum_sum_type] at h
      simp only [Sum.elim_inl, Sum.elim_inr] at h
      have hscImpl : ∑ j, ht (z.val (c j)) ≤ card γ * J := by
        calc ∑ j, ht (z.val (c j)) ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => hIdealIdentity_21 j
          _ = card γ * J := by simp
      have hMulMemAdjoin : ∑ l, ht (z.val (w l)) ≤ card μ * J := by
        calc ∑ l, ht (z.val (w l)) ≤ ∑ _l : μ, J := Finset.sum_le_sum fun l _ => hwJ l
          _ = card μ * J := by simp
      have hCardIdentity_23 : (card γ : ℝ) + card μ ≤ g := by exact_mod_cast (by omega : card γ + card μ ≤ g)
      have hH : (0 : ℝ) ≤ G (G g0Impl) := Nat.cast_nonneg _
      push_cast
      calc ht (z.val f) ≤ G (G g0Impl) * (1 + (∑ j, ht (z.val (c j)) + ∑ l, ht (z.val (w l)))) := h
        _ ≤ G (G g0Impl) * ((g + 1) * J) := by
          have h4 : ((card γ : ℝ) + card μ) * J ≤ g * J := mul_le_mul_of_nonneg_right hCardIdentity_23 (by linarith)
          exact mul_le_mul_of_nonneg_left (by linarith) hH
        _ = G (G g0Impl) * (g + 1) * J := by ring)
    a' b' hfsImpl
  exact arithmeticOne hrel hG₁

end Arithmetic.V.EffectiveForm.Field

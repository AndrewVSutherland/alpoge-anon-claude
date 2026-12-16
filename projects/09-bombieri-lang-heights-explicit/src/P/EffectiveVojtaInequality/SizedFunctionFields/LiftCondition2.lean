module
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Sized

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.Field
open MvPolynomial Module
open Fintype (card)

private lemma boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded g P) : Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private lemma algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, boundedDegree h hb, hz⟩

private lemma mulLePow_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private lemma powBoundInProof_6 {G : ℕ → ℕ} (hG : ValuationCondition G) {i j b b' : ℕ} (hij : i ≤ j)
    (hb : b ≤ b') : G^[i] b ≤ G^[j] b' :=
  (Function.monotone_iterate_of_id_le (mulLePow_3 hG) hij b).trans (hG.1.iterate j hb)

private lemma powBoundInProof_321 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : (b + 1) * (b + 2) ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  calc (b + 1) * (b + 2) ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private lemma coeffInjective {G : ℕ → ℕ} (hG : ValuationCondition G) {a b d M : ℕ} (ha : a ≤ b * M) (hb : b ≤ M)
    (hd : d ≤ M) : a + b + b + d + 2 ≤ G M := by
  have := powBoundInProof_321 hG M
  have : b * M ≤ M * M := Nat.mul_le_mul_right _ hb
  nlinarith

private lemma matrixDetIdentity_8 {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    [DecidableEq ι] (d : ι → Derivation ℚ K K) (u : ι → K) :
    matrixDet_2 d u = DerivationCharZeroTheory.matrixDet d u :=
  (Matrix.det_transpose _).symm

private lemma isTranscendenceBasisGen {K ι ι' : Type} [Field K] [CharZero K] {x : ι → K}
    {t : ι' → K} (h : IsTranscendenceBasis ℚ (Sum.elim x t)) : IsTranscendenceBasis (gen x) t := by
  rw [IntermediateField.isTranscendenceBasis_adjoin_iff]
  have hswap : Sum.elim x t ∘ Sum.swap = Sum.elim t x := by ext (_ | _) <;> rfl
  have hind : AlgebraicIndependent ℚ (Sum.elim t x) :=
    hswap ▸ h.1.comp _ Sum.swap_leftInverse.injective
  refine (AlgebraicIndependent.sumElim_iff.mp hind).2.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
  have := h.isAlgebraic
  rw [show Algebra.adjoin ℚ (Set.range (Sum.elim x t)) =
    (Algebra.adjoin (Algebra.adjoin ℚ (Set.range x)) (Set.range t)).restrictScalars ℚ by
      rw [Set.Sum.elim_range, Algebra.adjoin_union_eq_adjoin_adjoin]] at this
  exact this

private lemma intermediateFieldInProof_125 {K ι : Type} [Field K] [CharZero K] [Finite ι]
    (L : IntermediateField ℚ K) (v : ι → K) (hvImpl : gen v = ⊤) :
    (⊤ : IntermediateField L K).FG := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨Finset.univ.image v, eq_top_iff.mpr fun x _ => ?_⟩
  have hx : x ∈ gen v := hvImpl ▸ IntermediateField.mem_top
  have hle : gen v ≤
      (IntermediateField.adjoin L (↑(Finset.univ.image v) : Set K)).restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.mpr fun _ ⟨i, hi⟩ =>
      IntermediateField.subset_adjoin L _ (by simp [← hi])
  exact hle hx

private lemma eMemSubmodule_2 (ext : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3) (X : FieldCharZeroCharZeroContractionData)
    (E : Derivation ℚ X.K X.K) (hE : DerivationCharZeroTheory.ArithmeticCondition_24 X.κ E) :
    E ∈ Submodule.span X.K (Set.range X.D) := by
  have hsum : E = ∑ i, E (X.T i) • X.D i := by
    refine sub_eq_zero.mp (ext X.K X.κ X.K (Fin X.s) X.T X.basis _ ?_ ?_)
    · intro x hx
      simp [hE x hx, fun i => X.vertical i x hx]
    · intro i
      simp [X.dual]
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

section Point
variable {K F : Type} [Field K] [Field F] (z : PointImpl K F)

private lemma pointEq {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ :=
  dite_eq_left hx

private lemma algebraMapInProof_2 {x x' : K} (hx : x ∈ z.A) (hx' : x' ∈ z.A) :
    z.val (x * x') = z.val x * z.val x' := by
  rw [pointEq z hx, pointEq z hx', pointEq z (z.A.mul_mem hx hx'), ← map_mul]
  rfl

private lemma valuationEqOne : z.val 1 = 1 := by
  rw [pointEq z z.A.one_mem]
  exact map_one z.φ

private lemma valueEqZero_2 : z.val 0 = 0 := by
  rw [pointEq z z.A.zero_mem]
  exact map_zero z.φ

private lemma mulEqOne_92 {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) :
    z.val x⁻¹ * z.val x = 1 := by
  rw [← algebraMapInProof_2 z hx' hx, inv_mul_cancel₀ h0, valuationEqOne]

private lemma existsOfFiniteExistsMaxImage {β : Type} [Finite β] (v : AbsoluteValue F ℝ) (M : β → K)
    (hM : ∀ b, M b ∈ z.A ∧ (M b)⁻¹ ∈ z.A) {b₁ : β} (h₁ : M b₁ ≠ 0) :
    ∃ b₀, M b₀ ≠ 0 ∧ z.val (M b₀) ≠ 0 ∧ ∀ b, v (z.val (M b / M b₀)) ≤ 1 := by
  classical
  have := Fintype.ofFinite β
  obtain ⟨b₀, hb₀, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun b => M b ≠ 0)
    (fun b => v (z.val (M b))) ⟨b₁, by simpa using h₁⟩
  have h₀ : M b₀ ≠ 0 := (Finset.mem_filter.mp hb₀).2
  have hinv := mulEqOne_92 z (hM b₀).1 (hM b₀).2 h₀
  have hvImpl : z.val (M b₀) ≠ 0 := right_ne_zero_of_mul_eq_one hinv
  refine ⟨b₀, h₀, hvImpl, fun b => ?_⟩
  by_cases hb : M b = 0
  · simp [hb, valueEqZero_2]
  rw [div_eq_mul_inv, algebraMapInProof_2 z (hM b).1 (hM b₀).2, map_mul]
  have hle : v (z.val (M b)) ≤ v (z.val (M b₀)) := hmax b (by simpa using hb)
  have honeImpl : v (z.val (M b₀)⁻¹) * v (z.val (M b₀)) = 1 := by rw [← map_mul, hinv, map_one]
  nlinarith [v.nonneg (z.val (M b₀)⁻¹)]

end Point

private lemma existsGenPoint {G : ℕ → ℕ} (hR : FamAlgOfSizeCondition G) (E : FieldCharZeroCharZeroQuotData) (g : ℕ)
    {γ ι : Type} [Fintype γ] [Fintype ι] (c : γ → E.K) (y : ι → E.K) (ρ : E.K) (P : Prop)
    (hc : E.FamImpl g c) (hy : E.FamImpl g y) (hρ : AlgOfSize g E.y ρ)
    (h : P → IsIntegral (Algebra.adjoin (gen c) (Set.range y)) ρ) :
    ∃ S : Finset E.K, FormsNcardCondition (G g) E.y S ∧ (∀ a ∈ S, a ∈ gen c) ∧ ∀ (F : Type) [Field F]
      (z : PointImpl E.K F), (∀ a ∈ S, a ∈ z.A) → (∀ i, y i ∈ z.A) → ρ ∈ z.A →
      ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ a ∈ S, w (z.val a) ≤ μ) →
      (∀ i, w (z.val (y i)) ≤ 1) → P →
        w (z.val ρ) ≤ G g * μ ∧ (IsNonarchimedean w → w (z.val ρ) ≤ μ) := by
  by_cases hP : P
  · obtain ⟨S, hS, hSc, hb⟩ := hR E g γ ι c y ρ hc hy hρ (h hP)
    exact ⟨S, hS, hSc, fun F _ z hS hy hρ w μ hμ hw hy' _ => hb F z hS hy hρ w μ hμ hw hy'⟩
  · exact ⟨∅, ⟨by simp, by simp⟩, by simp, fun _ _ _ _ _ _ _ _ _ _ _ hp => absurd hp hP⟩

private lemma logBound_52 {K F β : Type} [Field K] [Field F] [Finite β] (z : PointImpl K F)
    (v : AbsoluteValue F ℝ) (N r : ℝ) (f : K) (M : β → K) (hM : ∀ b, M b ∈ z.A ∧ (M b)⁻¹ ∈ z.A)
    (hf : f ∈ z.A) {b₁ : β} (h₁ : M b₁ ≠ 0)
    (oneLeExpExp : ∀ b₀, M b₀ ≠ 0 → (∀ b, v (z.val (M b / M b₀)) ≤ 1) →
      v (z.val (f / M b₀)) ≤ N * r ∧ (IsNonarchimedean v → v (z.val (f / M b₀)) ≤ r)) :
    ∃ b₀, z.val (M b₀) ≠ 0 ∧ v (z.val f) ≤ N * r * v (z.val (M b₀)) ∧
      (IsNonarchimedean v → v (z.val f) ≤ r * v (z.val (M b₀))) := by
  obtain ⟨b₀, h0, hv0Impl, hle⟩ := existsOfFiniteExistsMaxImage z v M hM h₁
  obtain ⟨hb, hb'⟩ := oneLeExpExp b₀ h0 hle
  have hq : f / M b₀ ∈ z.A := by rw [div_eq_mul_inv]; exact z.A.mul_mem hf (hM b₀).2
  have hvalImpl : v (z.val f) = v (z.val (f / M b₀)) * v (z.val (M b₀)) := by
    rw [← map_mul, ← algebraMapInProof_2 z hq (hM b₀).1, div_mul_cancel₀ _ h0]
  refine ⟨b₀, hv0Impl, ?_, fun hna => ?_⟩
  · rw [hvalImpl]; exact mul_le_mul_of_nonneg_right hb (v.nonneg _)
  · rw [hvalImpl]; exact mul_le_mul_of_nonneg_right (hb' hna) (v.nonneg _)

private lemma algOfSize_20 {G : ℕ → ℕ} (hG : ValuationCondition G) (hS : SizeCalculus.ModelCondition G) (ofSymmApply : DerivationSizedCondition G)
    {g : ℕ} {X : FieldCharZeroCharZeroContractionData} {τ γ μ : Type} [Fintype τ] [Fintype γ] [Fintype μ] {y : τ → X.K}
    {c : γ → X.K} {w : μ → X.K} (hX : SizedImpl g X y c w) {m : ℕ} (j : Fin m → γ)
    (hbasis : IsTranscendenceBasis ℚ (Sum.elim (c ∘ j) X.T)) {x₀ : X.K} (hx₀ : AlgOfSize g y x₀)
    (d : Derivation ℚ X.K X.K) (hc : ∀ b, d (c (j b)) = 0 ∨ d (c (j b)) = 1)
    (argumentInProof : ∀ i, d (X.T i) = 0 ∨ d (X.T i) = 1) {x : X.K} (hx : AlgOfSize g y x) :
    AlgOfSize (G^[4] (2 * g)) y (d x / x) := by
  classical
  let E : FieldCharZeroCharZeroQuotData := { K := X.K, τ := τ, y := y, indep := hX.indep }
  have hg : ∀ i, g ≤ G^[i] (2 * g) := fun i =>
    (by omega : g ≤ 2 * g).trans (powBoundInProof_6 hG (Nat.zero_le i) le_rfl)
  have h01Impl : ∀ v : X.K, v = 0 ∨ v = 1 → AlgOfSize (G (2 * g)) y v := by
    have h₀ : AlgOfSize (2 * g) y x₀ := algOfSize (hg 0) hx₀
    have hq := (hS.1 E (2 * g) _ _ h₀ h₀).2.2.2.2.2
    rintro v (rfl | rfl)
    · simpa using hq 0 (by simp)
    · simpa using hq 1 (by simpa using Nat.one_le_two_pow)
  have hInjectiveEqToRingHom : Function.Injective j := fun a b h =>
    Sum.inl_injective (hbasis.1.injective (by simp [h]))
  have hm : m ≤ card γ := by simpa using Fintype.card_le_of_injective j hInjectiveEqToRingHom
  have hsub : gen (c ∘ j) ≤ X.κ := hX.base ▸
    IntermediateField.adjoin.mono ℚ _ _ (Set.range_comp_subset_range j c)
  let X' : FieldCharZeroCharZeroContractionData :=
    { K := X.K, κ := gen (c ∘ j), contractionInProof := ⟨Finset.univ.image (c ∘ j), by
        rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩,
      fg := intermediateFieldInProof_125 _ _ hX.top, s := X.s, T := X.T,
      basis := isTranscendenceBasisGen hbasis, D := X.D,
      vertical := fun i x hx => X.vertical i x (hsub hx), dual := X.dual }
  have hCardLeIdentity := hX.card_le
  have hupImpl : ∀ {x : X.K}, AlgOfSize g y x → AlgOfSize (G (2 * g)) y x := fun h =>
    algOfSize (hg 1) h
  have hX' : SizedImpl (G (2 * g)) X' y (c ∘ j) (Sum.elim c w) :=
    { indep := hX.indep, base := rfl
      top := by
        rw [eq_top_iff, ← hX.top]
        exact IntermediateField.adjoin.mono ℚ _ _ (by rintro _ ⟨l, rfl⟩; exact ⟨.inr l, rfl⟩)
      card_le := by
        have : 2 * g ≤ G^[1] (2 * g) := mulLePow_3 hG _
        simp only [Fintype.card_sum, Fintype.card_fin]
        change card τ + m + (card γ + card μ) + X.s ≤ G^[1] (2 * g)
        omega
      size := ⟨fun b => hupImpl (hX.size.1 (j b)), fun l => by
        cases l with
        | inl b => exact hupImpl (hX.size.1 b)
        | inr b => exact hupImpl (hX.size.2.1 b), fun i => hupImpl (hX.size.2.2 i)⟩ }
  have hd : AlgOfSize (G^[2] (2 * g)) y (d x) :=
    ofSymmApply (G (2 * g)) X' τ (Fin m) (γ ⊕ μ) y (c ∘ j) (Sum.elim c w) d hX'
      (fun b => h01Impl _ (hc b)) (fun i => h01Impl _ (argumentInProof i)) x (hupImpl hx)
  have hi : AlgOfSize (G^[3] (2 * g)) y x⁻¹ :=
    (hS.1 E (G^[2] (2 * g)) x x (algOfSize (hg 2) hx) (algOfSize (hg 2) hx)).2.2.2.1
  rw [div_eq_mul_inv]
  exact (hS.1 E (G^[3] (2 * g)) _ _ (algOfSize (powBoundInProof_6 hG (by norm_num) le_rfl)
    hd) hi).2.1

theorem liftCondition_7 : LiftCondition_56 := by
  classical
  intro hGG fullInProof_8 hx'UInProof_2 sumElimInProof_5 G G' hL hS ofSymmApply hR g X τ γ μ _ _ _ y c w hX K₀ _ _ hLowIdentity_8 ι n aevalEqPolynomial
    T₀ hT B _ u hcard hu hJImpl
  rcases isEmpty_or_nonempty B with hB | ⟨⟨a₀⟩⟩
  · exact ⟨1, ∅, ∅, ⟨by simp, by simp⟩, by simp, subset_rfl, fun F _ z _ =>
      ⟨by rw [valuationEqOne]; exact one_ne_zero, fun _ _ _ _ a => isEmptyElim a⟩⟩
  obtain ⟨k, m, e, δ, ψ, j, hψ, hbasis, hδ, hcon⟩ := hGG X γ c hX.base K₀ hLowIdentity_8 ι n aevalEqPolynomial T₀ hT
  have hG := hL.1
  set subMembership : ℕ → ℕ := fun i => G^[i] (2 * g)
  have subMembershipIdentity_3 : ∀ i, G (subMembership i) = subMembership (i + 1) := fun i =>
    (Function.iterate_succ_apply' G i _).symm
  have supportedBound : ∀ {i i'}, i ≤ i' → subMembership i ≤ subMembership i' := fun h => powBoundInProof_6 hG h le_rfl
  have two_le : 2 * g ≤ G g := by
    refine le_trans ?_ (hG.2 g)
    calc 2 * g ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have subMembershipEqZero : subMembership 0 = 2 * g := rfl
  have pow_le : (g + 2) ^ (g + 2) ≤ subMembership 1 :=
    (hG.2 g).trans ((hG.1 (by omega : g ≤ 2 * g)).trans_eq (Function.iterate_one G ▸ rfl))
  have subMembershipLePow : ∀ i ≤ 98, subMembership i ≤ G' g := fun i hi =>
    calc subMembership i = G^[i] (2 * g) := rfl
      _ ≤ G^[i] (G g) := hG.1.iterate i two_le
      _ = G^[i + 1] g := (Function.iterate_succ_apply G i g).symm
      _ ≤ G^[99] g := powBoundInProof_6 hG (by omega) le_rfl
      _ ≤ G' g := hL.2 g
  have hCardLeIdentity := hX.card_le
  have hs : X.s ≤ g := by omega
  have hng : n ≤ g := by omega
  have hgl : ∀ i, g ≤ subMembership i := fun i => (show g ≤ subMembership 0 by omega).trans (supportedBound (Nat.zero_le i))
  let E : FieldCharZeroCharZeroQuotData := { K := X.K, τ := τ, y := y, indep := hX.indep }
  have hupImpl : ∀ {i i' : ℕ} {x : X.K}, i ≤ i' → AlgOfSize (subMembership i) y x → AlgOfSize (subMembership i') y x :=
    fun h => algOfSize (supportedBound h)
  have hg : ∀ i {x : X.K}, AlgOfSize g y x → AlgOfSize (subMembership i) y x := fun i =>
    algOfSize (hgl i)
  have hmul : ∀ i {x x' : X.K}, AlgOfSize (subMembership i) y x → AlgOfSize (subMembership i) y x' →
      AlgOfSize (subMembership (i + 1)) y (x * x') := fun i {x x'} hx hx' => by
    rw [← subMembershipIdentity_3]; exact (hS.1 E (subMembership i) x x' hx hx').2.1
  have hinv : ∀ i {x : X.K}, AlgOfSize (subMembership i) y x → AlgOfSize (subMembership (i + 1)) y x⁻¹ :=
    fun i {x} hx => by rw [← subMembershipIdentity_3]; exact (hS.1 E (subMembership i) x x hx hx).2.2.2.1
  have hdetImpl : ∀ i {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι X.K), card ι ≤ subMembership i →
      (∀ a b, AlgOfSize (subMembership i) y (M a b)) → AlgOfSize (subMembership (i + 1)) y M.det :=
    fun i ι _ _ M hc hM => by rw [← subMembershipIdentity_3]; exact (hS.2.1 E (subMembership i) ι).2 M hc hM
  have hdx : ∀ d : Derivation ℚ X.K X.K, (∀ b, d (c (j b)) = 0 ∨ d (c (j b)) = 1) →
      (∀ i, d (X.T i) = 0 ∨ d (X.T i) = 1) → ∀ x, AlgOfSize g y x →
        AlgOfSize (subMembership 4) y (d x / x) := fun d hc argumentInProof x hx =>
    algOfSize_20 hG hS ofSymmApply hX j hbasis (hJImpl a₀).2 d hc argumentInProof hx
  have hallImpl : ∀ l : Fin k ⊕ Fin X.s,
      (∀ b, Sum.elim δ X.D l (c (j b)) = 0 ∨ Sum.elim δ X.D l (c (j b)) = 1) ∧
      ∀ i, Sum.elim δ X.D l (X.T i) = 0 ∨ Sum.elim δ X.D l (X.T i) = 1 := by
    rintro (a | i)
    · exact ⟨(hδ a).2.2, fun i => .inl ((hδ a).2.1 i)⟩
    · refine ⟨fun b => .inl (X.vertical i _ ?_), fun i' => ?_⟩
      · exact hX.base ▸ IntermediateField.subset_adjoin ℚ _ ⟨j b, rfl⟩
      · simp only [Sum.elim_inr, X.dual]
        split_ifs <;> simp
  let ξ : B → Fin k ⊕ Fin X.s → X.K := fun a => ι ∘ u a ∘ e
  let full : B → X.K := fun a => DerivationCharZeroTheory.matrixDet (Sum.elim δ X.D) (ξ a)
  let β := Fin X.s → Fin k ⊕ Fin X.s
  let singleMemSubmodule : B → β → X.K := fun a b => DerivationCharZeroTheory.matrixDet X.D (ξ a ∘ b)
  have hknImpl : card (Fin k ⊕ Fin X.s) = n := by simpa using Fintype.card_congr e
  have hfull : ∀ a, AlgOfSize (subMembership 5) y (full a) := fun a =>
    hdetImpl 4 _ (by rw [hknImpl]; exact hng.trans (hgl 4))
      fun i l => hdx _ (hallImpl l).1 (hallImpl l).2 _ (hu a (e i))
  have hAlgOfSizeIdentity_67 : ∀ a b, AlgOfSize (subMembership 5) y (singleMemSubmodule a b) := fun a b =>
    hdetImpl 4 _ (by simpa using hs.trans (hgl 4))
      fun i l => hdx _ (hallImpl (.inr l)).1 (hallImpl (.inr l)).2 _ (hu a (e (b i)))
  have hIndexNeSubgroup : ∀ a, ι (matrixDet_2 aevalEqPolynomial (u a)) ≠ 0 := fun a => (map_ne_zero ι).mpr (hJImpl a).1
  have hFullEqMatrixDet : ∀ a, full a = ψ * ι (matrixDet_2 aevalEqPolynomial (u a)) := fun a => by
    rw [matrixDetIdentity_8]; exact hcon (u a)
  have hψs : AlgOfSize (subMembership 6) y ψ := by
    have : ψ = full a₀ * (ι (matrixDet_2 aevalEqPolynomial (u a₀)))⁻¹ := by
      rw [hFullEqMatrixDet, mul_inv_cancel_right₀ (hIndexNeSubgroup a₀)]
    rw [this]
    exact hmul 5 (hfull a₀) (hinv 4 (hg 4 (hJImpl a₀).2))
  have injectiveInProof_268 : AlgOfSize (subMembership 7) y ψ⁻¹ := hinv 6 hψs
  have hquot : ∀ {x x' : X.K}, AlgOfSize (subMembership 5) y x → AlgOfSize (subMembership 5) y x' →
      AlgOfSize (subMembership 7) y (x / x') := fun hx hx' => by
    rw [div_eq_mul_inv]; exact hmul 6 (hupImpl (by norm_num) hx) (hinv 5 hx')
  have hβ : card β = n ^ X.s := by simp only [β, Fintype.card_fun, hknImpl, Fintype.card_fin]
  have hP : card (B × β) ≤ (g + 2) ^ (g + 2) := by
    rw [Fintype.card_prod, hβ]
    calc card B * n ^ X.s ≤ (g + 2) * (g + 2) ^ X.s :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
      _ = (g + 2) ^ (X.s + 1) := by ring
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have naturalInProof_35 : card (B × β) ≤ subMembership 7 := hP.trans (pow_le.trans (supportedBound (by norm_num)))
  have hCardEqCardLeOfSurjective : card β ≤ subMembership 7 := (Fintype.card_le_of_surjective Prod.snd
    fun b => ⟨(a₀, b), rfl⟩).trans naturalInProof_35
  have hcF : E.FamImpl (subMembership 7) c := ⟨(by omega : card τ ≤ g).trans (hgl 7),
    (by omega : card γ ≤ g).trans (hgl 7), fun l => hg 7 (hX.size.1 l)⟩
  choose Sf hSfLeMul hAbsoluteValue_5 hSb using fun p : B × β =>
    existsGenPoint hR E (subMembership 7) c (fun b => singleMemSubmodule p.1 b / singleMemSubmodule p.1 p.2) (full p.1 / singleMemSubmodule p.1 p.2)
      (singleMemSubmodule p.1 p.2 ≠ 0) hcF ⟨(by omega : card τ ≤ g).trans (hgl 7), hCardEqCardLeOfSurjective,
        fun b => hquot (hAlgOfSizeIdentity_67 p.1 b) (hAlgOfSizeIdentity_67 p.1 p.2)⟩ (hquot (hfull p.1) (hAlgOfSizeIdentity_67 p.1 p.2))
      fun h => hX.base ▸ fullInProof_8 X.K X.κ X.fg k X.s δ X.D (fun a => (hδ a).1)
        (eMemSubmodule_2 sumElimInProof_5 X) (ξ p.1) p.2 h
  let univBiUnion_4 : Finset X.K := Finset.univ.biUnion Sf
  let i₁ : Finset X.K := Finset.univ.image fun p : B × β => singleMemSubmodule p.1 p.2
  let i₂ : Finset X.K := Finset.univ.image fun p : B × β => (singleMemSubmodule p.1 p.2)⁻¹
  let i₃ : Finset X.K := Finset.univ.image fun a => ι (matrixDet_2 aevalEqPolynomial (u a))
  let 𝒢 : Finset X.K := univBiUnion_4 ∪ i₁ ∪ i₂ ∪ i₃ ∪ {ψ, ψ⁻¹}
  have hByIdentity_666 : ∀ x, x ∈ univBiUnion_4 ∨ x ∈ i₁ ∨ x ∈ i₂ ∨ x ∈ i₃ ∨ x = ψ ∨ x = ψ⁻¹ → x ∈ 𝒢 := by
    intro x hx
    simp only [𝒢, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  refine ⟨ψ, univBiUnion_4, 𝒢, ⟨?_, ?_⟩, ?_, fun x hx => hByIdentity_666 x (.inl hx), ?_⟩
  · have hCardEqBy_38 : univBiUnion_4.card ≤ card (B × β) * subMembership 8 := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ p, (Sf p).card ≤ ∑ _p : B × β, subMembership 8 :=
            Finset.sum_le_sum fun p _ => (subMembershipIdentity_3 7) ▸ (hSfLeMul p).1
        _ = card (B × β) * subMembership 8 := by simp
    have e₁ : 𝒢.card ≤ (univBiUnion_4 ∪ i₁ ∪ i₂ ∪ i₃).card + ({ψ, ψ⁻¹} : Finset X.K).card :=
      Finset.card_union_le _ _
    have e₂ := Finset.card_union_le (univBiUnion_4 ∪ i₁ ∪ i₂) i₃
    have e₃ := Finset.card_union_le (univBiUnion_4 ∪ i₁) i₂
    have e₄ := Finset.card_union_le univBiUnion_4 i₁
    have f₁ : i₁.card ≤ card (B × β) := Finset.card_image_le.trans (by simp)
    have f₂ : i₂.card ≤ card (B × β) := Finset.card_image_le.trans (by simp)
    have f₃ : i₃.card ≤ card B := Finset.card_image_le.trans (by simp)
    have f₄ : ({ψ, ψ⁻¹} : Finset X.K).card ≤ 2 := Finset.card_le_two
    have := coeffInjective hG hCardEqBy_38 (naturalInProof_35.trans (supportedBound (by norm_num)))
      ((by omega : card B ≤ g).trans (hgl 8))
    rw [subMembershipIdentity_3] at this
    exact (by omega : 𝒢.card ≤ subMembership (8 + 1)).trans (subMembershipLePow 9 (by norm_num))
  · intro x hx
    have h8Impl : ∀ {x : X.K}, AlgOfSize (subMembership 8) y x → AlgOfSize (G' g) y x :=
      algOfSize (subMembershipLePow 8 (by norm_num))
    rcases Finset.mem_union.mp hx with hx | hx
    rotate_left
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact h8Impl (hupImpl (by norm_num) hψs)
      · rw [Finset.mem_singleton.mp hx]; exact h8Impl (hupImpl (by norm_num) injectiveInProof_268)
    rcases Finset.mem_union.mp hx with hx | hx
    rotate_left
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
      exact h8Impl (hg 8 (hJImpl a).2)
    rcases Finset.mem_union.mp hx with hx | hx
    rotate_left
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
      exact h8Impl (hupImpl (by norm_num) (hinv 5 (hAlgOfSizeIdentity_67 p.1 p.2)))
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hx
      exact h8Impl (by rw [← subMembershipIdentity_3]; exact (hSfLeMul p).2 x hp)
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
      exact h8Impl (hupImpl (by norm_num) (hAlgOfSizeIdentity_67 p.1 p.2))
  · intro x hx
    obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hx
    exact hX.base ▸ hAbsoluteValue_5 p x hp
  intro F _ z h𝒢
  have hA : ∀ {x}, x ∈ univBiUnion_4 ∨ x ∈ i₁ ∨ x ∈ i₂ ∨ x ∈ i₃ ∨ x = ψ ∨ x = ψ⁻¹ → x ∈ z.A :=
    fun h => h𝒢 _ (hByIdentity_666 _ h)
  have hpEq : ψ ∈ z.A := hA (.inr (.inr (.inr (.inr (.inl rfl)))))
  have hInrIdentity_39 : ψ⁻¹ ∈ z.A := hA (.inr (.inr (.inr (.inr (.inr rfl)))))
  have hmAImpl : ∀ a b, singleMemSubmodule a b ∈ z.A ∧ (singleMemSubmodule a b)⁻¹ ∈ z.A := fun a b =>
    ⟨hA (.inr (.inl (Finset.mem_image_of_mem _ (Finset.mem_univ (a, b))))),
      hA (.inr (.inr (.inl (Finset.mem_image_of_mem _ (Finset.mem_univ (a, b))))))⟩
  have locInProof_63 : ∀ a, ι (matrixDet_2 aevalEqPolynomial (u a)) ∈ z.A := fun a =>
    hA (.inr (.inr (.inr (.inl (Finset.mem_image_of_mem _ (Finset.mem_univ a))))))
  refine ⟨right_ne_zero_of_mul_eq_one (mulEqOne_92 z hpEq hInrIdentity_39 hψ), fun v r hr hMatrixZModEqZMod a => ?_⟩
  have hNeInProof : full a ≠ 0 := by rw [hFullEqMatrixDet]; exact mul_ne_zero hψ (hIndexNeSubgroup a)
  obtain ⟨b₁, hb₁⟩ := hx'UInProof_2 X.K k X.s δ X.D (ξ a) hNeInProof
  have hfA : full a ∈ z.A := by rw [hFullEqMatrixDet]; exact z.A.mul_mem hpEq (locInProof_63 a)
  obtain ⟨b₀, hv0Impl, hb, hb'⟩ := logBound_52 z v (G (subMembership 7)) r (full a) (singleMemSubmodule a) (hmAImpl a) hfA hb₁
    fun b₀ h0 hle => hSb (a, b₀) F z
      (fun x hx => hA (.inl (Finset.mem_biUnion.mpr ⟨(a, b₀), Finset.mem_univ _, hx⟩)))
      (fun b => by rw [div_eq_mul_inv]; exact z.A.mul_mem (hmAImpl a b).1 (hmAImpl a b₀).2)
      (by rw [div_eq_mul_inv]; exact z.A.mul_mem hfA (hmAImpl a b₀).2) v r hr
      (fun x hx => hMatrixZModEqZMod x (Finset.mem_biUnion.mpr ⟨(a, b₀), Finset.mem_univ _, hx⟩)) hle h0
  have hvalImpl : z.val ψ * z.val (ι (matrixDet_2 aevalEqPolynomial (u a))) = z.val (full a) := by
    rw [← algebraMapInProof_2 z hpEq (locInProof_63 a), hFullEqMatrixDet]
  have hlj : matrixDet_2 X.D (ι ∘ u a ∘ (e ∘ b₀)) = singleMemSubmodule a b₀ := matrixDetIdentity_8 _ _
  have hMap_15 : (G (subMembership 7) : ℝ) ≤ G' g := by
    exact_mod_cast (subMembershipIdentity_3 7).trans_le (subMembershipLePow 8 (by norm_num))
  refine ⟨e ∘ b₀, by rw [hlj]; exact hv0Impl, ?_, fun hna => ?_⟩
  · rw [hlj, hvalImpl]
    exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMap_15 (by linarith))
      (v.nonneg _))
  · rw [hlj, hvalImpl]
    exact hb' hna

end Arithmetic.V.EffectiveForm.Field

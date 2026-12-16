import P.TranscendenceValuations.ProjectiveEndomorphisms.IsHomogeneousHomogeneousComponent2
import P.TranscendenceValuations.ProjectiveEndomorphisms.BindCondition
import P.TranscendenceValuations.ProjectiveEndomorphisms.LengthSingletonLengthAppend
import P.TranscendenceValuations.ProjectiveEndomorphisms.RepSubfield
import P.TranscendenceValuations.ProjectiveEndomorphisms.ArithmeticAction
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace DynamicalSmallPoints.ContainsSpecialLinearImpl
open ProjectiveDynamics MvPolynomial Module IntermediateField Filter ValuationHeightToolkit FunctionFieldHeights ENNReal
noncomputable section
variable {ν : ℕ}

structure snocLast : Type 1 where
  σ : UltrafilterTendstoAtTopRepData
  K : σ.I → modularFormCard
  neg : ∀ c : ℕ, (σ.mvPolynomialIffHyperfilter fun i => (finrank ℚ (K i).F : ℝ) ^ c * (1 + logNumberField (K i).F)) = 0
def snocLast.subalgebraInProof (F : snocLast) (a : F.σ.Q) : Prop := (∀ᶠ i in F.σ.U, F.σ.rep a i ∈ (F.K i).F) ∧ F.σ.gam ![1, a] ≠ ⊤
theorem snocLast.subalgebraIff_3 (F : snocLast) : ∃ E : Subfield F.σ.Q, ∀ a, a ∈ E ↔ F.subalgebraInProof a := by
  have k : ∀ {a b c g : F.σ.Q}, F.subalgebraInProof a → F.subalgebraInProof b → (∀ᶠ i in F.σ.U, F.σ.rep a i ∈ (F.K i).F → F.σ.rep b i ∈ (F.K i).F →
      F.σ.rep c i ∈ (F.K i).F) → g ≠ 0 → (∀ O : ValuationSubring F.σ.Q, O.valuation g * max 1 (O.valuation c) ≤
        max 1 (O.valuation a) * max 1 (O.valuation b)) → F.subalgebraInProof c := fun ha hb h g0Impl hvImpl =>
    ⟨by filter_upwards [ha.1, hb.1, h] with i h1 h2 h3 using h3 h1 h2,
      ne_top_of_le_ne_top (add_ne_top.2 ⟨ha.2, hb.2⟩) (F.σ.gamBound_4 g0Impl fun O _ => hvImpl O)⟩
  have c : ∀ q : ℤ, F.subalgebraInProof q := fun q => by
    rw [← map_intCast (algebraMap AlgebraicClosureCarrier F.σ.Q)]
    exact ⟨(F.σ.repEqC _).mono fun i h => h ▸ intCast_mem _ q, (F.σ.algebraMapInProof_34 _).2.2⟩
  have m : ∀ {a b}, F.subalgebraInProof a → F.subalgebraInProof b → F.subalgebraInProof (a * b) := fun ha hb =>
    k ha hb ((F.σ.repIdentity _ _).mono fun i h => h ▸ mul_mem) one_ne_zero fun O => by
      rw [map_one, one_mul, map_mul]
      exact max_le (one_le_mul (le_max_left _ _) (le_max_left _ _)) (mul_le_mul' (le_max_right _ _) (le_max_right _ _))
  refine ⟨{ carrier := {a | F.subalgebraInProof a}, mul_mem' := m, one_mem' := by simpa using c 1, zero_mem' := by simpa using c 0
            add_mem' := fun ha hb => ?_, neg_mem' := fun ha => by simpa using m (c (-1)) ha
            inv_mem' := fun a ha => ?_ }, fun _ => Iff.rfl⟩
  · refine k ha hb ((F.σ.repIdentity_2 _ _).mono fun i h => h ▸ add_mem) one_ne_zero fun O => ?_
    rw [map_one, one_mul]
    exact max_le (one_le_mul (le_max_left _ _) (le_max_left _ _)) ((O.valuation.map_add _ _).trans (max_le
      ((le_max_right _ _).trans (le_mul_of_one_le_right' (le_max_left _ _)))
      ((le_max_right _ _).trans (le_mul_of_one_le_left' (le_max_left _ _)))))
  · rcases eq_or_ne a 0 with rfl | a0
    · rw [_root_.inv_zero]; exact ha
    refine k ha ha ((F.σ.repIdentity_6 _).mono fun i h h1 _ => h ▸ inv_mem h1) a0 fun O => ?_
    refine le_trans ?_ (le_mul_of_one_le_right' (le_max_left _ _))
    rcases max_choice 1 (O.valuation a⁻¹) with e | e <;> rw [e]
    · rw [mul_one]; exact le_max_right _ _
    · rw [← map_mul, mul_inv_cancel₀ a0, map_one]; exact le_max_left _ _
theorem snocLast.gamNeTop_2 (F : snocLast) {ι : Type} [Fintype ι] (a : ι → F.σ.Q) (h : ∀ i, F.subalgebraInProof (a i)) : F.σ.gam a ≠ ⊤ := by
  rcases eq_or_ne a 0 with rfl | a0
  · exact (F.σ.gamEqZero 0).trans_ne zero_ne_top
  have := F.σ.multiplicativeIff a (fun o : Option ι => o.elim 1 a) a0 1 1 one_ne_zero fun O _ => by
    rw [map_one, one_mul, pow_one, pow_one]
    exact UltrafilterTendstoAtTopRepData.dBound O a id rfl fun i => UltrafilterTendstoAtTopRepData.valuationBound_26 O (fun o : Option ι => o.elim 1 a) (some i)
  rw [Nat.cast_one, one_mul, one_mul] at this
  exact ne_top_of_le_ne_top (F.σ.gamNeTop a fun j => (h j).2) this
theorem snocLast.frames (hV : DerivationIsAlgebraicCondition) (F : snocLast) (Ω : IntermediateField AlgebraicClosureCarrier F.σ.Q) {B : Type} [Fintype B] {n : ℕ}
    (D : Fin n → Derivation AlgebraicClosureCarrier Ω Ω) (y : Fin n → Ω) (hy : ∀ a b, D a (y b) = if a = b then 1 else 0) (u : B → Fin n → Ω)
    (hu : ∀ β, aevalInProof_3 D (u β) ≠ 0) (alg : ∀ β i, IsAlgebraic (adjoin AlgebraicClosureCarrier (Set.range y)) (u β i)) (h1 : ∀ a, F.subalgebraInProof (y a))
    (h2 : ∀ β i, F.subalgebraInProof (u β i)) : F.σ.RepMonoCondition (fun β => (aevalInProof_3 D (u β)).1) (fun β i => (u β i : F.σ.Q)) 0 := by
  obtain ⟨E, hE⟩ := F.subalgebraIff_3
  let z : Arithmetic.V.PointImpl Ω F.σ.Q := ⟨⊤, Ω.val.toRingHom.comp (Subring.subtype ⊤)⟩
  have toSubmoduleInProof : ∀ g : Ω, z.val g = g := fun g => dif_pos trivial
  have hp : ∀ o, F.subalgebraInProof (elimAlg y u o : Ω) := by
    rintro (_ | b | p)
    exacts [(hE _).1 E.one_mem, h1 b, h2 p.1 p.2]
  have hT : lamInProof F.σ F.K := fun C => by
    have := F.σ.eNNRealBound_3 (C := 0) (g := fun i => (finrank ℚ (F.K i).F : ℝ) ^ (C + 1) * (1 + logNumberField (F.K i).F))
      (f := fun i => C * (finrank ℚ (F.K i).F : ℝ) ^ (C + 1) * (1 + logNumberField (F.K i).F)) zero_le_one (Nat.cast_nonneg C)
      (.of_forall fun i => le_of_eq (by ring))
    rwa [F.neg, mul_zero, ofReal_one, one_mul, nonpos_iff_eq_zero] at this
  refine F.σ.wittVectorRep (F.gamNeTop_2 _ hp) fun ε hε => ?_
  obtain ⟨G, hG, h⟩ := ArithmeticUnivCondition.repGtAeval hV D y hy u hu alg ε hε
  simpa only [toSubmoduleInProof] using h F.σ z F.K hT (fun _ _ => trivial) ((eventually_all_finset G).2 fun g hg => by
    rw [toSubmoduleInProof]
    exact ((hE _).1 ((Subfield.closure_le (t := E.comap Ω.val.toRingHom)).2
      (Set.range_subset_iff.2 fun o => (hE _).2 (hp o)) (hG g hg))).1)

def AffineHeightSubfieldCondition (σ : UltrafilterTendstoAtTopRepData) (f : ∀ O : ValuationSubring σ.Q, O.ValueGroup) (c : ℝ≥0∞) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (b : ι → σ.Q), b ≠ 0 ∧ (∀ O, valueGroupInProof O b = f O) ∧ σ.gam b ≤ c
theorem valueGroupEqValuation {L ι ι' : Type} [Field L] [Fintype ι] [Fintype ι'] (O : ValuationSubring L) (a : ι → L) (b : ι' → L) :
    valueGroupInProof O (fun p : ι × ι' => a p.1 * b p.2) = valueGroupInProof O a * valueGroupInProof O b :=
  le_antisymm (Finset.sup_le fun p _ => (map_mul _ _ _).trans_le (mul_le_mul' (UltrafilterTendstoAtTopRepData.valuationBound_26 O a p.1) (UltrafilterTendstoAtTopRepData.valuationBound_26 O b p.2)))
    (UltrafilterTendstoAtTopRepData.dBound O a (· * valueGroupInProof O b) (zero_mul _) fun i => UltrafilterTendstoAtTopRepData.dBound O b (O.valuation (a i) * ·) (mul_zero _) fun j =>
      (map_mul _ _ _).ge.trans (UltrafilterTendstoAtTopRepData.valuationBound_26 O (fun p : ι × ι' => a p.1 * b p.2) (i, j)))
theorem mulNeZero_7 {L ι ι' : Type} [Field L] {a : ι → L} {b : ι' → L} (ha : a ≠ 0) (hb : b ≠ 0) :
    (fun p : ι × ι' => a p.1 * b p.2) ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hb
  exact fun e => mul_ne_zero hi hj (congrFun e (i, j))
theorem valueGroupDistinct_2 (σ : UltrafilterTendstoAtTopRepData) {ι : Type} {τ : ι → Type} [∀ i, Fintype (τ i)] (b : ∀ i, τ i → σ.Q) (h : ∀ i, b i ≠ 0)
    (s : Finset ι) : ∃ (κ : Type) (_ : Fintype κ) (a : κ → σ.Q), a ≠ 0 ∧ (∀ O, valueGroupInProof O a = ∏ i ∈ s, valueGroupInProof O (b i)) ∧
      σ.gam a = ∑ i ∈ s, σ.gam (b i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨Unit, inferInstance, fun _ => 1, fun e => one_ne_zero (congrFun e ()), fun O => by simp [valueGroupInProof],
      σ.gamEqZero 1⟩
  | cons i s hi ih =>
    obtain ⟨κ, _, a, h1, h2, h3⟩ := ih
    exact ⟨_, inferInstance, _, mulNeZero_7 (h i) h1, fun O => by rw [valueGroupEqValuation, h2, Finset.prod_cons], by
      rw [σ.gamIdentity_6 (h i) h1, h3, Finset.sum_cons]⟩
theorem AffineHeightSubfieldCondition.mul {σ : UltrafilterTendstoAtTopRepData} {f f' c c'} (h : AffineHeightSubfieldCondition σ f c) (h' : AffineHeightSubfieldCondition σ f' c') : AffineHeightSubfieldCondition σ (fun O => f O * f' O) (c + c') := by
  obtain ⟨ι, _, a, a1, a2, a3⟩ := h
  obtain ⟨ι', _, b, b1Impl, b2Impl, b3Impl⟩ := h'
  exact ⟨_, inferInstance, _, mulNeZero_7 a1 b1Impl, fun O => by rw [valueGroupEqValuation, a2, b2Impl], (σ.gamIdentity_6 a1 b1Impl).trans_le (add_le_add a3 b3Impl)⟩
theorem AffineHeightSubfieldCondition.pow {σ : UltrafilterTendstoAtTopRepData} {f c} (h : AffineHeightSubfieldCondition σ f c) (n : ℕ) : AffineHeightSubfieldCondition σ (fun O => f O ^ n) (n * c) := by
  obtain ⟨ι, _, a, a1, a2, a3⟩ := h
  obtain ⟨κ, _, b, b1Impl, b2Impl, b3Impl⟩ := valueGroupDistinct_2 σ (fun _ : Fin n => a) (fun _ => a1) Finset.univ
  exact ⟨κ, inferInstance, b, b1Impl, fun O => by simp [b2Impl, a2], by
    rw [b3Impl, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; exact mul_le_mul_right a3 _⟩
theorem AffineHeightSubfieldCondition.inlMemInr {σ : UltrafilterTendstoAtTopRepData} {ι : Type} [Fintype ι] {f : ι → ∀ O : ValuationSubring σ.Q, O.ValueGroup} {c}
    (h : ∀ i, AffineHeightSubfieldCondition σ (f i) c) : AffineHeightSubfieldCondition σ (fun O => ∏ i, f i O) (Fintype.card ι * c) := by
  choose τ _ a a1 a2 a3 using h
  obtain ⟨κ, _, b, b1Impl, b2Impl, b3Impl⟩ := valueGroupDistinct_2 σ a a1 Finset.univ
  exact ⟨κ, inferInstance, b, b1Impl, fun O => by simp [b2Impl, a2], b3Impl.trans_le ((Finset.sum_le_card_nsmul _ _ _ fun i _ => a3 i).trans_eq
    (nsmul_eq_mul _ _))⟩
theorem existsDerivation_23 {ι Φ : Type} [Field Φ] [Algebra AlgebraicClosureCarrier Φ] {t : ι → Φ} (hb : IsTranscendenceBasis AlgebraicClosureCarrier t) (x : ι → Φ) :
    ∃ D : Derivation AlgebraicClosureCarrier Φ Φ, ∀ i, D (t i) = x i := by
  let f : MvPolynomial ι AlgebraicClosureCarrier →ₐ[AlgebraicClosureCarrier] Φ := aeval t
  let g : MvPolynomial ι AlgebraicClosureCarrier →ₐ[AlgebraicClosureCarrier] TrivSqZeroExt Φ Φ := aeval fun s => .inl (t s) + .inr (x s)
  have hfg : (TrivSqZeroExt.fstHom AlgebraicClosureCarrier Φ Φ).comp g = f := MvPolynomial.algHom_ext fun s => by simp [f, g]
  let _ : Algebra (MvPolynomial ι AlgebraicClosureCarrier) Φ := f.toRingHom.toAlgebra
  let _ : Algebra (MvPolynomial ι AlgebraicClosureCarrier) (TrivSqZeroExt Φ Φ) := g.toRingHom.toAlgebra
  have : FaithfulSMul (MvPolynomial ι AlgebraicClosureCarrier) Φ := (faithfulSMul_iff_algebraMap_injective _ _).2 hb.1
  have : Algebra.IsAlgebraic (MvPolynomial ι AlgebraicClosureCarrier) Φ :=
    (Algebra.isAlgebraic_ringHom_iff_of_comp_eq hb.1.aevalEquiv (RingEquiv.refl Φ)
      (RingHom.ext fun p => hb.1.algebraMap_aevalEquiv p)).1 hb.isAlgebraic
  let _ := FractionRing.liftAlgebra (MvPolynomial ι AlgebraicClosureCarrier) Φ
  have : Algebra.IsAlgebraic (FractionRing (MvPolynomial ι AlgebraicClosureCarrier)) Φ :=
    (IsFractionRing.comap_isAlgebraic_iff (A := MvPolynomial ι AlgebraicClosureCarrier)).1 inferInstance
  have := Algebra.FormallyEtale.of_isSeparable (FractionRing (MvPolynomial ι AlgebraicClosureCarrier)) Φ
  have := Algebra.FormallySmooth.comp (MvPolynomial ι AlgebraicClosureCarrier) (FractionRing (MvPolynomial ι AlgebraicClosureCarrier)) Φ
  obtain ⟨φ, h1⟩ : ∃ φ : Φ →ₐ[MvPolynomial ι AlgebraicClosureCarrier] TrivSqZeroExt Φ Φ, ∀ x, (φ x).fst = x :=
    ⟨_, Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id _ Φ)
      ⟨(TrivSqZeroExt.fstHom AlgebraicClosureCarrier Φ Φ).toRingHom, AlgHom.congr_fun hfg⟩ (fun x => ⟨.inl x, rfl⟩)
      ⟨2, TrivSqZeroExt.kerIdeal_sq Φ Φ⟩⟩
  have h2 : ∀ p, φ (f p) = g p := φ.commutes
  refine ⟨Derivation.mk' ⟨⟨fun x => (φ x).snd, fun a b => by simp⟩, fun c x => ?_⟩ fun a b => by simp [h1, mul_comm],
    fun i => ?_⟩
  · have := h2 (algebraMap AlgebraicClosureCarrier _ c)
    rw [f.commutes, g.commutes] at this
    simp [Algebra.smul_def, this, TrivSqZeroExt.algebraMap_eq_inl']
  · change (φ (t i)).snd = x i
    simpa [f, g] using congrArg TrivSqZeroExt.snd (h2 (X i))


theorem snocLast.equivFinGt (hV : DerivationIsAlgebraicCondition) (F : snocLast) {B τ : Type} [Fintype B] [Fintype τ] [DecidableEq τ]
    (D : τ → Derivation AlgebraicClosureCarrier F.σ.Q F.σ.Q) (y : τ → F.σ.Q) (hy : ∀ a b, D a (y b) = if a = b then 1 else 0)
    (u : B → τ → F.σ.Q) (j : B → F.σ.Q) (hj : ∀ β, (Matrix.of fun a i => D a (u β i) / u β i).det = j β)
    (j0Impl : ∀ β, j β ≠ 0) (alg : ∀ β i, IsAlgebraic (adjoin AlgebraicClosureCarrier (Set.range y)) (u β i)) (h1 : ∀ a, F.subalgebraInProof (y a))
    (h2 : ∀ β i, F.subalgebraInProof (u β i)) : F.σ.RepMonoCondition j (fun β i => u β ((Fintype.equivFin τ).symm i)) 0 := by
  obtain ⟨E, hE⟩ := F.subalgebraIff_3
  generalize (Fintype.equivFin τ).symm = e
  let z : Arithmetic.V.PointImpl F.σ.Q F.σ.Q := ⟨⊤, Subring.subtype ⊤⟩
  have toSubmoduleInProof : ∀ g, z.val g = g := fun g => dif_pos trivial
  have hp : ∀ o, F.subalgebraInProof (elimAlg (y ∘ e) (fun β => u β ∘ e) o) := by
    rintro (_ | b | p)
    exacts [(hE _).1 E.one_mem, h1 _, h2 _ _]
  have hT : lamInProof F.σ F.K := fun C => by
    have := F.σ.eNNRealBound_3 (C := 0) (g := fun i => (finrank ℚ (F.K i).F : ℝ) ^ (C + 1) * (1 + logNumberField (F.K i).F))
      (f := fun i => C * (finrank ℚ (F.K i).F : ℝ) ^ (C + 1) * (1 + logNumberField (F.K i).F)) zero_le_one (Nat.cast_nonneg C)
      (.of_forall fun i => le_of_eq (by ring))
    rwa [F.neg, mul_zero, ofReal_one, one_mul, nonpos_iff_eq_zero] at this
  have e1 : ∀ β, aevalInProof_3 (D ∘ e) (u β ∘ e) = j β := fun β =>
    (Matrix.det_submatrix_equiv_self e (Matrix.of fun a i => D a (u β i) / u β i)).trans (hj β)
  refine F.σ.wittVectorRep (F.gamNeTop_2 _ hp) fun ε hε => ?_
  obtain ⟨G, hG, h⟩ := ArithmeticUnivCondition.repGtAeval hV (D ∘ e) (y ∘ e) (fun a b => (hy _ _).trans (by simp)) (fun β => u β ∘ e)
    (fun β => e1 β ▸ j0Impl β) (fun β i => by rw [e.surjective.range_comp]; exact alg β _) ε hε
  simpa only [toSubmoduleInProof, e1, Function.comp_apply] using h F.σ z F.K hT (fun _ _ => trivial)
    ((eventually_all_finset G).2 fun g hg => by
      rw [toSubmoduleInProof]
      exact ((hE _).1 (Subfield.closure_le.2 (Set.range_subset_iff.2 fun o => (hE _).2 (hp o)) (hG g hg))).1)

theorem adjoinInductionMemEq_2 {R Q ι : Type} [CommRing R] [Field Q] [Algebra R Q] {κ : Subfield Q} {y : ι → Q} (𝒟 : Derivation R Q Q)
    (D : Derivation κ (adjoin κ (Set.range y)) (adjoin κ (Set.range y))) (h0 : ∀ x ∈ κ, 𝒟 x = 0)
    (h1 : ∀ b, 𝒟 (y b) = D ⟨y b, subset_adjoin _ _ ⟨b, rfl⟩⟩) (w : adjoin κ (Set.range y)) : 𝒟 w = D w := by
  obtain ⟨w, hw⟩ := w
  induction hw using adjoin_induction with
  | mem x hx => obtain ⟨b, rfl⟩ := hx; exact h1 b
  | algebraMap x => exact (h0 x x.2).trans (congrArg Subtype.val (D.map_algebraMap x)).symm
  | add x y hx hy a b =>
    refine (𝒟.map_add x y).trans (Eq.trans ?_ (congrArg Subtype.val (D.map_add ⟨x, hx⟩ ⟨y, hy⟩)).symm)
    exact congrArg₂ (· + ·) a b
  | inv x hx a =>
    refine (𝒟.leibniz_inv x).trans (Eq.trans ?_ (congrArg Subtype.val (D.leibniz_inv ⟨x, hx⟩)).symm)
    exact congrArg (-x⁻¹ ^ 2 * ·) a
  | mul x y hx hy a b =>
    refine (𝒟.leibniz x y).trans (Eq.trans ?_ (congrArg Subtype.val (D.leibniz ⟨x, hx⟩ ⟨y, hy⟩)).symm)
    exact congrArg₂ (fun p q => x * p + y * q) b a

theorem valuationIdentity_116 {Q : Type} [Field Q] (O : ValuationSubring Q) {τ : Q} (h0 : τ ≠ 0) {m : O.ValueGroup} (h1 : 1 ≤ m)
    (h2 : O.valuation τ ≤ m) : ∃ k : Fin 3, O.valuation (![τ, 1 + τ, 1 + τ⁻¹] k) = 1 ∧
      1 ≤ O.valuation (![1, 1, -τ⁻¹ ^ 2] k / ![τ, 1 + τ, 1 + τ⁻¹] k) * m ^ 2 := by
  have k : ∀ w : Q, O.valuation w = 1 → O.valuation w = 1 ∧ 1 ≤ O.valuation (1 / w) * m ^ 2 := fun w h =>
    ⟨h, by rw [map_div₀, h, map_one, div_one, one_mul]; exact one_le_pow_of_one_le' h1 2⟩
  rcases lt_trichotomy (O.valuation τ) 1 with h | h | h
  · exact ⟨1, k _ (O.valuation.map_one_add_of_lt h)⟩
  · exact ⟨0, k _ h⟩
  · have e := O.valuation.map_one_add_of_lt (x := τ⁻¹) (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h)
    refine ⟨2, e, ?_⟩
    show 1 ≤ O.valuation (-τ⁻¹ ^ 2 / (1 + τ⁻¹)) * m ^ 2
    rw [map_div₀, e, div_one, Valuation.map_neg, map_pow, ← mul_pow]
    refine one_le_pow_of_one_le' (le_trans (le_of_eq ?_) (mul_le_mul' le_rfl h2)) 2
    rw [← map_mul, inv_mul_cancel₀ h0, map_one]

theorem snocLast.existsSubalgebraAlgebraicIndependent {ν : ℕ} (hV : DerivationIsAlgebraicCondition) (F : snocLast) (s : Finset F.σ.Q) (hs : ∀ a ∈ s, F.subalgebraInProof a) (κ : Subfield F.σ.Q)
    (hκ : κ = Subfield.closure s) : ∃ c₀ : ℝ≥0∞, c₀ ≠ ⊤ ∧ ∀ (n : ℕ) (y : Fin n → Fin ν → F.σ.Q), (∀ i a, F.subalgebraInProof (y i a)) →
    AlgebraicIndependent κ (fun p : Fin n × Fin ν => y p.1 p.2) →
    ∀ (D : ∀ i, Fin ν → Derivation κ (adjoin κ (Set.range (y i))) (adjoin κ (Set.range (y i))))
      (U : ∀ i, Finset (Fin ν → adjoin κ (Set.range (y i)))),
    (∀ i a b, D i a ⟨y i b, subset_adjoin _ _ ⟨b, rfl⟩⟩ = if a = b then 1 else 0) → (∀ i, ∀ u ∈ U i, aevalInProof_3 (D i) u ≠ 0) →
    ∀ (ι : Type) [Fintype ι] (a : ι → F.σ.Q) (g : Fin n → F.σ.Q) (p r : ℕ) (f : Fin n → ∀ O : ValuationSubring F.σ.Q, O.ValueGroup)
      (c : ℝ≥0∞), a ≠ 0 → (∀ i, g i ≠ 0 ∧ AffineHeightSubfieldCondition F.σ (f i) c) → (∀ O, Over AlgebraicClosureCarrier O → ∀ i, ∃ u ∈ U i,
        (∀ b, O.valuation (u b : F.σ.Q) = 1) ∧
          O.valuation (g i) * valueGroupInProof O a ^ p ≤ O.valuation (aevalInProof_3 (D i) u).1 ^ r * f i O) →
      n * (p * F.σ.gam a) ≤ n * c + r * c₀ := by
  classical
  obtain ⟨E, hE⟩ := F.subalgebraIff_3
  obtain ⟨t, -, hm⟩ := exists_maximal_algebraicIndependent (R := AlgebraicClosureCarrier) ∅ (s : Set F.σ.Q) (Set.empty_subset _)
    algebraicIndependent_empty
  haveI : Fintype t := (s.finite_toSet.subset hm.prop.2).fintype
  have tiImpl : AlgebraicIndependent AlgebraicClosureCarrier ((↑) : t → F.σ.Q) := hm.prop.1
  have hSubfieldIdentity_21 : ∀ l : t, l.1 ∈ κ := fun l => hκ ▸ Subfield.subset_closure (hm.prop.2 l.2)
  have hSubfieldIdentity_35 : κ ≤ E := hκ ▸ Subfield.closure_le.2 fun a ha => (hE a).2 (hs a ha)
  have halg : ∀ S, t ⊆ S → ∀ a ∈ κ, IsAlgebraic (adjoin AlgebraicClosureCarrier S) a := fun S hS a ha => by
    refine mem_algebraicClosure_iff.1 ((Subfield.closure_le
      (t := (algebraicClosure (adjoin AlgebraicClosureCarrier S) F.σ.Q).toSubfield)).2 (fun a ha => ?_) (hκ ▸ ha))
    refine mem_algebraicClosure_iff.2 (isAlgebraic_adjoin_iff.2 (IsAlgebraic.tower_top_of_subalgebra_le
      (Algebra.adjoin_mono ((Set.image_id t).trans_subset hS)) (by_contra fun hc => hc ?_)))
    exact isAlgebraic_algebraMap (⟨a, Algebra.subset_adjoin ⟨a, hm.le_of_ge ⟨hm.prop.1.insert hc,
      Set.insert_subset ha hm.prop.2⟩ (Set.subset_insert _ _) (Set.mem_insert _ _), rfl⟩⟩ : Algebra.adjoin AlgebraicClosureCarrier (id '' t))
  let T : Option t → F.σ.Q := fun o => o.elim 1 (↑)
  have hT : AffineHeightSubfieldCondition F.σ (fun O => valueGroupInProof O T) (F.σ.gam T) :=
    ⟨_, inferInstance, T, fun e => one_ne_zero (congrFun e none), fun _ => rfl, le_rfl⟩
  refine ⟨(2 * Fintype.card t : ℕ) * F.σ.gam T, mul_ne_top (natCast_ne_top _) (F.gamNeTop_2 T (by
    rintro (_ | l); exacts [(hE _).1 E.one_mem, (hE _).1 (hSubfieldIdentity_35 (hSubfieldIdentity_21 l))])),
    fun n y hy ind D U hD hU ι _ a g p r f c a0 hg loc => ?_⟩
  have hQ : ∀ c, algebraMap AlgebraicClosureCarrier F.σ.Q c ∈ (algebraicClosure κ F.σ.Q).toSubfield := fun c => mem_algebraicClosure_iff.2
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).ringHom_of_comp_eq (Rat.castHom κ) (algebraMap AlgebraicClosureCarrier F.σ.Q)
      (RingHom.injective _) (RingHom.ext_rat _ _))
  have hY := tiImpl.sumElim_of_tower (S := (algebraicClosure κ F.σ.Q).toSubfield.toIntermediateField hQ)
    (Set.range_subset_iff.2 fun l => ⟨⟨l, (algebraicClosure κ F.σ.Q).algebraMap_mem ⟨l, hSubfieldIdentity_21 l⟩⟩, rfl⟩)
    ind.algebraicClosure
  obtain ⟨Y, mvPolynomialInProof_12⟩ : ∃ Y, Y = Sum.elim (fun p : Fin n × Fin ν => y p.1 p.2) ((↑) : t → F.σ.Q) := ⟨_, rfl⟩
  rw [← mvPolynomialInProof_12] at hY
  have y1Impl : ∀ i b, y i b = Y (.inl (i, b)) := fun _ _ => mvPolynomialInProof_12 ▸ rfl
  have y2 : ∀ l : t, l.1 = Y (.inr l) := fun _ => mvPolynomialInProof_12 ▸ rfl
  obtain ⟨W, w1Impl, w2Impl⟩ := exists_isTranscendenceBasis_superset (R := AlgebraicClosureCarrier) (s := Set.range Y) hY.to_subtype_range
  choose 𝒟 hMinpolyIdentity_4 using fun q => existsDerivation_23 w2Impl fun w => if Y q = w then 1 else 0
  have dual : ∀ q q', 𝒟 q (Y q') = if q = q' then 1 else 0 := fun q q' =>
    (hMinpolyIdentity_4 q ⟨_, w1Impl ⟨q', rfl⟩⟩).trans (if_congr hY.injective.eq_iff rfl rfl)
  have k1Impl : ∀ q, ∀ x ∈ κ, 𝒟 (.inl q) x = 0 := fun q x hx => (Submodule.mem_bot _).1
    (supportedMembership_2 (𝒟 (.inl q)) t ⊤ (fun _ _ => mem_top) ⊥ (fun l hl => (Submodule.mem_bot _).2
      ((congrArg _ (y2 ⟨l, hl⟩)).trans ((dual _ _).trans (if_neg Sum.inl_ne_inr)))) mem_top (halg t le_rfl x hx))
  have k2Impl : ∀ i b (w : adjoin κ (Set.range (y i))), 𝒟 (.inl (i, b)) w = D i b w := fun i b =>
    adjoinInductionMemEq_2 _ _ (k1Impl _) fun b' => by
      rw [hD, y1Impl, dual]
      by_cases e : b = b' <;> simp [e]
  have k3 : ∀ i i' b, i ≠ i' → ∀ w : adjoin κ (Set.range (y i')), 𝒟 (.inl (i, b)) w = 0 := fun i i' b e =>
    adjoinInductionMemEq_2 _ 0 (k1Impl _) fun b' => by rw [Derivation.zero_apply, y1Impl, dual]; simp [e]
  have t0 : ∀ l : t, l.1 ≠ 0 := tiImpl.ne_zero
  have t1 : ∀ l : t, 1 + l.1 ≠ 0 := fun l e => tiImpl.transcendental l (by
    rw [eq_neg_of_add_eq_zero_right e]; exact isAlgebraic_one.neg)
  let w : Fin 3 → t → F.σ.Q := fun k l => ![l.1, 1 + l.1, 1 + l.1⁻¹] k
  let d : Fin 3 → t → F.σ.Q := fun k l => ![1, 1, -l.1⁻¹ ^ 2] k
  have hHyperfilter_4 : ∀ k l, w k l ∈ κ := fun k l => by
    fin_cases k
    exacts [hSubfieldIdentity_21 l, add_mem κ.one_mem (hSubfieldIdentity_21 l), add_mem κ.one_mem (inv_mem (hSubfieldIdentity_21 l))]
  have wd : ∀ q k l, 𝒟 q (w k l) = d k l * 𝒟 q l := fun q k l => by
    fin_cases k <;> simp [w, d, Derivation.leibniz_inv]
  have finsuppStrictBound : ∀ k l, d k l / w k l ≠ 0 := fun k l => by
    fin_cases k
    exacts [div_ne_zero one_ne_zero (t0 l), div_ne_zero one_ne_zero (t1 l),
      div_ne_zero (neg_ne_zero.2 (pow_ne_zero _ (inv_ne_zero (t0 l)))) fun e => t1 l (by
        have e' : 1 + l.1⁻¹ = 0 := e
        linear_combination l.1 * e' - mul_inv_cancel₀ (t0 l))]
  have sub : ∀ (L : Subfield F.σ.Q) (h : κ ≤ L) i, (∀ b, y i b ∈ L) → ∀ x : adjoin κ (Set.range (y i)), x.1 ∈ L :=
    fun L h i h' x => (adjoin_le_iff (T := L.toIntermediateField fun c => h c.2)).2 (Set.range_subset_iff.2 h') x.2
  have hb := F.equivFinGt hV (B := (∀ i, U i) × (t → Fin 3)) 𝒟 Y dual
    (fun β => Sum.elim (fun q => ((β.1 q.1).1 q.2).1) fun l => w (β.2 l) l)
    (fun β => (∏ i, (aevalInProof_3 (D i) (β.1 i).1).1) * ∏ l, d (β.2 l) l / w (β.2 l) l) (fun β => ?_)
    (fun β => mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ e => hU i _ (β.1 i).2 (Subtype.ext e))
      (Finset.prod_ne_zero_iff.2 fun l _ => finsuppStrictBound _ l)) ?_ ?_ ?_
  rotate_left
  · have fromBlocksIdentity : ∀ A : Matrix (Fin n × Fin ν ⊕ t) (Fin n × Fin ν ⊕ t) F.σ.Q, (∀ q l, A (.inl q) (.inr l) = 0) →
        A.det = A.toBlocks₁₁.det * A.toBlocks₂₂.det := fun A h => by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks A, show A.toBlocks₁₂ = 0 from Matrix.ext h]
      exact Matrix.det_fromBlocks_zero₁₂ _ _ _
    rw [fromBlocksIdentity _ fun q l => _root_.div_eq_zero_iff.2 (.inl (k1Impl q _ (hHyperfilter_4 (β.2 l) l))), ← Matrix.det_diagonal (n := t)]
    congr 1
    · have e : ∀ i, (aevalInProof_3 (D i) (β.1 i).1).1 =
          (Matrix.of fun b b' => (D i b ((β.1 i).1 b')).1 / ((β.1 i).1 b').1).det := fun i =>
        (adjoin κ (Set.range (y i))).val.toRingHom.map_det
          (Matrix.of fun b b' => D i b ((β.1 i).1 b') / (β.1 i).1 b')
      rw [Finset.prod_congr rfl fun i _ => e i, ← Matrix.det_blockDiagonal,
        ← Matrix.det_submatrix_equiv_self (Equiv.prodComm (Fin n) (Fin ν))]
      refine congrArg _ (Matrix.ext fun ⟨i, b⟩ ⟨i', b'⟩ => ?_)
      rw [Matrix.submatrix_apply, Equiv.prodComm_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, Prod.swap_prod_mk]
      show 𝒟 (.inl (i, b)) ((β.1 i').1 b').1 / ((β.1 i').1 b').1 = _
      by_cases h : i = i'
      · subst h
        rw [Matrix.blockDiagonal_apply_eq, k2Impl]; rfl
      · rw [Matrix.blockDiagonal_apply_ne _ _ _ h, k3 i i' b h, zero_div]
    · refine congrArg _ (Matrix.ext fun l l' => ?_)
      show 𝒟 (.inr l) (w (β.2 l') l') / w (β.2 l') l' = _
      rw [wd, show 𝒟 (.inr l) l' = _ from (congrArg _ (y2 l')).trans (dual _ _), Matrix.diagonal_apply]
      by_cases h : l = l' <;> simp [h]
  · have h1 := halg (Set.range Y) fun l hl => ⟨_, (y2 ⟨l, hl⟩).symm⟩
    rintro β (q | l)
    · exact mem_algebraicClosure_iff.1 (sub (algebraicClosure (adjoin AlgebraicClosureCarrier (Set.range Y)) F.σ.Q).toSubfield
        (fun x hx => mem_algebraicClosure_iff.2 (h1 x hx)) q.1 (fun b => IntermediateField.algebraMap_mem _
          (⟨y q.1 b, subset_adjoin _ _ ⟨_, (y1Impl _ b).symm⟩⟩ : adjoin AlgebraicClosureCarrier (Set.range Y))) _)
    · exact h1 _ (hHyperfilter_4 _ l)
  · rintro (q | l)
    exacts [y1Impl q.1 q.2 ▸ hy q.1 q.2, y2 l ▸ (hE _).1 (hSubfieldIdentity_35 (hSubfieldIdentity_21 l))]
  · rintro β (q | l)
    exacts [(hE _).1 (sub E hSubfieldIdentity_35 q.1 (fun b => (hE _).2 (hy _ b)) _), (hE _).1 (hSubfieldIdentity_35 (hHyperfilter_4 _ l))]
  obtain ⟨ι₁, _, b, -, b1Impl, b2Impl⟩ := (AffineHeightSubfieldCondition.inlMemInr fun i => (hg i).2).mul ((hT.pow (2 * Fintype.card t)).pow r)
  obtain ⟨ι₂, _, a', a1, a2, -⟩ := F.σ.affineHeightDistinct a (p * n)
  have key : ∀ O : ValuationSubring F.σ.Q, Over AlgebraicClosureCarrier O → ∃ β : (∀ i, U i) × (t → Fin 3),
      (∀ q, O.valuation (Sum.elim (fun q : Fin n × Fin ν => ((β.1 q.1).1 q.2).1) (fun l => w (β.2 l) l) q) = 1) ∧
      O.valuation (∏ i, g i) * valueGroupInProof O a' ≤
        O.valuation ((∏ i, (aevalInProof_3 (D i) (β.1 i).1).1) * ∏ l, d (β.2 l) l / w (β.2 l) l) ^ r * valueGroupInProof O b ^ 1 := by
    intro O hO
    choose u u1 primrecGtUnpair wittVector using loc O hO
    choose k c1 c2 using fun l : t => valuationIdentity_116 O (t0 l) (m := valueGroupInProof O T)
      ((map_one O.valuation).ge.trans (Finset.le_sup (f := fun o => O.valuation (T o)) (Finset.mem_univ none)))
      (Finset.le_sup (f := fun o => O.valuation (T o)) (Finset.mem_univ (some l)))
    refine ⟨(fun i => ⟨u i, u1 i⟩, k), by rintro (q | l); exacts [primrecGtUnpair _ _, c1 l], ?_⟩
    have h1 := Finset.prod_le_prod' fun i (_ : i ∈ Finset.univ) => wittVector i
    have h2 := one_le_pow_of_one_le' (Finset.one_le_prod' fun l (_ : l ∈ Finset.univ) => c2 l) r
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul] at h1 h2
    rw [Finset.prod_mul_distrib, Finset.prod_pow, Fintype.card_fin] at h1
    rw [a1, b1Impl, pow_one, map_mul, map_prod, map_prod, map_prod, mul_pow, mul_mul_mul_comm, ← mul_pow]
    exact h1.trans (le_mul_of_one_le_right' h2)
  have m1 := F.σ.gamBound_2 b (a2 a0) hb r 0 1 (Finset.prod_ne_zero_iff.2 fun i _ => (hg i).1) ∅ ∅
    (fun O h => (key O h).imp fun _ h => h.2) (fun q _ => (key _ (F.σ.overValuationSubring q)).imp fun _ h => ⟨fun _ => h.1 _, h.2⟩)
    fun _ h => h.elim
  have prodEqMul := F.σ.multiplicativeIff a a' a0 (p * n) 1 one_ne_zero fun O _ => by rw [map_one, one_mul, pow_one, a1]
  simp only [F.σ.matrixEqZero_67, mul_zero, add_zero, Nat.cast_one, one_mul] at m1 prodEqMul
  rw [Fintype.card_fin] at b2Impl
  rw [← mul_assoc, mul_comm (n : ℝ≥0∞), ← Nat.cast_mul]
  exact prodEqMul.trans (m1.trans b2Impl)


structure DataImpl (ν s : ℕ) (η : ℝ) extends snocLast where
  Φ : Fin (ν + 1) → ModelEmbZetaZetaData σ.Q ν
  hom : ∀ a, (Φ a).IsHomogeneous s
  wEqZero : ∀ x : MvPolynomialCarrier σ.Q ν, (∀ a, eval x (Φ a) = 0) → x = 0
  coef : ∀ a α, tosnocLast.subalgebraInProof ((Φ a).coeff α)
  pick : ∀ E : Subfield σ.Q, (E : Set σ.Q).Countable → (∀ a ∈ E, tosnocLast.subalgebraInProof a) → ∀ u : Matrix (Fin (ν + 1)) (Fin (ν + 1)) σ.Q,
    (∀ a b, u a b ∈ E) → u.det ≠ 0 → ∃ z : MvPolynomialCarrier σ.Q ν, z 0 = 1 ∧ (∀ a, tosnocLast.subalgebraInProof (z a)) ∧ IsHomogeneousCoeffCondition E z ∧ σ.gam z ≤ 1 ∧
      σ.gam (fun a => eval z (Φ a)) ≤ 1 ∧ ENNReal.ofReal η ≤ σ.gam (u.mulVec z)
theorem affineHeightIdentity_14 (K : Type) [Field K] [NumberField K] : ∃ (K' : modularFormCard) (ι : K →+* AlgebraicClosureCarrier), (∀ x, x ∈ K'.F ↔ ∃ y, ι y = x) ∧
    finrank ℚ K'.F = finrank ℚ K ∧ logNumberField K'.F = logNumberField K ∧
    ∀ (τ : Type) [Fintype τ] (x : τ → K), affineHeightImpl (fun j => ι (x j)) = varLocalHeight x := by
  let ι : K →ₐ[ℚ] AlgebraicClosureCarrier := IsAlgClosed.lift
  obtain ⟨K', e⟩ : ∃ K' : modularFormCard, Nonempty (K ≃ₐ[ℚ] K'.F) := ⟨⟨ι.fieldRange,
    (AlgEquiv.ofInjectiveField ι).toLinearEquiv.finiteDimensional⟩, ⟨AlgEquiv.ofInjectiveField ι⟩⟩
  obtain ⟨e⟩ := e
  refine ⟨K', K'.F.val.toRingHom.comp e.toRingEquiv.toRingHom, fun x => ⟨fun h => ⟨e.symm ⟨x, h⟩,
    congrArg Subtype.val (e.apply_symm_apply _)⟩, fun ⟨y, h⟩ => h ▸ (e y).2⟩, e.toLinearEquiv.finrank_eq.symm, ?_,
    fun τ _ x => ?_⟩
  · rw [logNumberField, logNumberField, NumberField.discr_eq_discr_of_algEquiv K e]
  · exact (affineHeightEqLogHeight_2 K' fun j => e (x j)).trans (divEqDivIffNeEq e.toRingEquiv.toRingHom x)

theorem mvPolynomialIdentity_339 {L : Type} [Field L] (f : ℚ →+* L) (N m : ℕ) (μ) : MvPolynomial.map f (aevalEqZero ℚ N m μ) = aevalEqZero L N m μ := by
  unfold aevalEqZero
  split_ifs <;> simp

theorem sumDistinct_17 {K : Type} [Field K] [NumberField K] {s : ℕ} (Φ : EncPrimrecCondition K ν s) {X Y : Set (MvPolynomialCarrier K ν)} {U : ℝ} (U0Impl : 0 ≤ U)
    (g : GeneralPositionImpl (2 * s) X) (h : Φ.IdealMvPolynomialBaseDenData X Y) (hX : SubmoduleCondition U X) (hY : SubmoduleCondition U Y) :
    ∃ (c : Fin (ν + 1) × (Fin (ν + 1) → Fin (s + 1)) → K) (r : K), r ≠ 0 ∧ (∀ i, ∑ μ, C (c (i, μ)) * aevalEqZero K ν s μ = C r * Φ.F i) ∧
      ∀ q, varLocalHeight ![1, c q] ≤ ((ν + 1) * (s + 1) ^ (ν + 1) * (1 + s)) * U + ((ν + 1) * (s + 1) ^ (ν + 1)) ^ 2 := by
  obtain ⟨c, r, tendstoGtAtTop, e, b⟩ := rel Φ (aevalEqZero K ν s) isHomogeneousInProof_5 (fun i => sumEqG_2 (Φ.hom i)) g (J := (1 + s) * U) (by positivity)
    fun x hx => by
      have := (evalLeMul (m := s) x (hX x hx).1).trans (mul_le_mul_of_nonneg_left (hX x hx).2 s.cast_nonneg)
      linarith [SubmoduleCondition.arithmeticActionImpl h hY x hx]
  obtain ⟨q₀, h0⟩ : ∃ q, c q ≠ 0 := by
    by_contra hc
    push Not at hc
    refine one_ne_zero ((eval_X (f := fun _ => (1 : K)) 0).symm.trans (Φ.mvPolynomialEqZero_3 (eval fun _ => 1) (fun i => ?_) 0))
    have := e i
    simp only [hc, zero_smul, Finset.sum_const_zero] at this
    rw [(mul_eq_zero.1 this.symm).resolve_left (C_ne_zero.2 tendstoGtAtTop), map_zero]
  refine ⟨(c q₀)⁻¹ • c, (c q₀)⁻¹ * r, mul_ne_zero (inv_ne_zero h0) tendstoGtAtTop, fun i => ?_, fun q => ?_⟩
  · rw [C_mul, mul_assoc, ← e i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => by rw [Pi.smul_apply, smul_eq_mul, C_mul, mul_assoc, smul_eq_C_mul]
  · refine (elimExactsLe (x := (c q₀)⁻¹ • c) fun a => .inr ?_).trans ((logHeightSmulEqLogHeightLogHeightEq c (inv_ne_zero h0)).trans_le (b.trans_eq ?_))
    · fin_cases a
      exacts [⟨q₀, .inl (inv_mul_cancel₀ h0).symm⟩, ⟨q, .inl rfl⟩]
    · simp only [Fintype.card_fun, Fintype.card_fin]
      push_cast; ring

theorem notNonemptyIffNumberField (h : ∀ η : ℝ, 0 < η → ∃ s₀, ∀ s ≥ s₀, IsEmpty (DataImpl ν s η)) : DynamicalSmallPoints.NumberFieldFinrankCondition_2 ν := by
  classical
  intro η hη
  obtain ⟨s₀, h⟩ := h η hη
  refine ⟨s₀, fun s hs => by_contra fun hc => not_nonempty_iff.2 (h s hs) ?_⟩
  have ex : ∀ b : ℕ, ∃ (K : Type) (_ : Field K) (_ : NumberField K) (Φ : EncPrimrecCondition K ν s) (X Y : Set (MvPolynomialCarrier K ν)) (U : ℝ),
      ((b + 2 * s : ℕ) : ℝ) * (finrank ℚ K : ℝ) ^ (b + 2 * s) * (1 + logNumberField K) ≤ U ∧ Φ.IdealMvPolynomialBaseDenData X Y ∧ SubmoduleCondition U X ∧ SubmoduleCondition U Y ∧
        ∀ u : GL (Fin (ν + 1)) K, ¬subalgebraMvPolynomial (b + 2 * s) X fun x => ht (u.1.mulVec x) ≤ η * U := fun b => by
    by_contra h1
    exact hc ⟨b + 2 * s, fun K _ _ Φ X Y U a1 a2 a3 a4Impl => by_contra fun h2 =>
      h1 ⟨K, _, inferInstance, Φ, X, Y, U, a1, a2, a3, a4Impl, fun u hu => h2 ⟨u, hu⟩⟩⟩
  choose K fractionRingMvPolynomial_13 iN Φ S Y U a1 a2 a3 a4Impl ackBound_2 using ex
  choose K' ι m1 prodEqMul maxLeMaxRightMap modelInProof using fun b => affineHeightIdentity_14 (K b)
  have factorialBound : ∀ c n b : ℕ, c ≤ b → n ≤ b → n * ((finrank ℚ (K b) : ℝ) ^ c * (1 + logNumberField (K b))) ≤ U b ∧ n ≤ U b :=
    fun c n b h1 h2 => by
    have d1 : (1 : ℝ) ≤ finrank ℚ (K b) := Nat.one_le_cast.2 finrank_pos
    have analyticAtInProof : 0 ≤ logNumberField (K b) := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero _))
    have k : n * ((finrank ℚ (K b) : ℝ) ^ c * (1 + logNumberField (K b))) ≤ U b := by
      refine le_trans ?_ (a1 b)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.2 (by omega)) (pow_le_pow_right₀ d1 (by omega))
        (by positivity) (by positivity)) (by linarith)
    exact ⟨k, (le_mul_of_one_le_right n.cast_nonneg
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ d1) (by linarith))).trans k⟩
  have ge : ∀ n : ℕ, ∀ᶠ b in (hyperfilter ℕ : Filter ℕ), n ≤ b := fun n =>
    Nat.hyperfilter_le_atTop (eventually_ge_atTop n)
  let σ : UltrafilterTendstoAtTopRepData := ⟨ℕ, hyperfilter ℕ, U, (tendsto_atTop_mono (fun b => (factorialBound 0 b b b.zero_le le_rfl).2)
    tendsto_natCast_atTop_atTop).mono_left Nat.hyperfilter_le_atTop⟩
  let F : snocLast := ⟨σ, K', fun c => by
    by_contra l
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt l ENNReal.one_ne_top
    have := σ.eNNRealBound_3 (f := fun i => (finrank ℚ (K' i).F : ℝ) ^ c * (1 + logNumberField (K' i).F)) (g := σ.J) (C := 0)
      n.cast_nonneg zero_le_one (((ge c).and (ge n)).mono fun b hb => by
        rw [prodEqMul, maxLeMaxRightMap, one_mul, add_zero]; exact (factorialBound c n b hb.1 hb.2).1)
    rw [σ.oneIdentity_32, ofReal_one, mul_one, ofReal_natCast] at this
    exact hn.not_ge this⟩
  obtain ⟨E₀, hE⟩ := F.subalgebraIff_3
  let ρ : (ℕ → AlgebraicClosureCarrier) →+* σ.Q := Germ.coeRingHom (σ.U : Filter ℕ)
  let ι' : (∀ b, K b) →+* ℕ → AlgebraicClosureCarrier := Pi.ringHom fun b => (ι b).comp (Pi.evalRingHom K b)
  let π : (∀ b, K b) →+* σ.Q := ρ.comp ι'
  have r1 : ∀ x, ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), σ.rep (π x) i = ι i (x i) := fun x => σ.repIdentity_4 (ι' x)
  have r2 : ∀ x, π x ≠ 0 ↔ ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), x i ≠ 0 := fun x =>
    (not_congr (Germ.coe_eq (f := ι' x) (g := 0))).trans (Ultrafilter.eventually_not.symm.trans
      (eventually_congr (.of_forall fun i => map_ne_zero (ι i))))
  have addBound : ∀ {τ : Type} [Fintype τ] (x : τ → ∀ b, K b), σ.gam (fun j => π (x j)) = σ.mvPolynomialIffHyperfilter fun i => varLocalHeight fun j => x j i :=
    fun x => σ.limsupCongrMonoEq ((eventually_all.2 fun j => r1 (x j)).mono fun i h => by rw [_root_.funext h, modelInProof])
  have zMod_4 : ∀ {τ : Type} [Fintype τ] (x : τ → ∀ b, K b) (p q : ℝ), 0 ≤ p →
      (∀ᶠ i in (hyperfilter ℕ : Filter ℕ), varLocalHeight (fun j => x j i) ≤ p * U i + q) →
      σ.gam (fun j => π (x j)) ≤ ENNReal.ofReal p := fun x p q p0 h => by
    have := σ.eNNRealBound_3 (f := fun i => varLocalHeight fun j => x j i) (g := σ.J) zero_le_one p0 (h.mono fun i h => (one_mul _).trans_le h)
    rwa [σ.oneIdentity_32, ofReal_one, one_mul, mul_one, ← addBound] at this
  have hboundaryEq : ∀ (x : ∀ b, K b) (p q : ℝ), 0 ≤ p → (∀ᶠ i in (hyperfilter ℕ : Filter ℕ), varLocalHeight ![1, x i] ≤ p * U i + q) →
      F.subalgebraInProof (π x) := fun x p q p0 h => ⟨(r1 x).mono fun i e => (m1 i _).2 ⟨_, e.symm⟩, by
    have := zMod_4 ![1, x] p q p0 (h.mono fun i h => le_trans (le_of_eq (congrArg varLocalHeight (by funext j; fin_cases j <;> rfl))) h)
    refine ne_top_of_le_ne_top ofReal_ne_top (le_trans (le_of_eq (congrArg σ.gam ?_)) this)
    funext j
    fin_cases j
    exacts [π.map_one.symm, rfl]⟩
  have hideal : ∀ a, F.subalgebraInProof a → ∃ x, π x = a := fun a ha => by
    have : ∀ i, ∃ y, σ.rep a i ∈ (K' i).F → ι i y = σ.rep a i := fun i => by
      by_cases h : σ.rep a i ∈ (K' i).F
      exacts [((m1 i _).1 h).imp fun _ e _ => e, ⟨0, fun h' => absurd h' h⟩]
    choose x hx using this
    exact ⟨x, (Germ.coe_eq.2 (ha.1.mono hx)).trans (σ.aIdentity_12 a)⟩
  have ev : ∀ {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : Fin (ν + 1) → A) (P : MvPolynomial (Fin (ν + 1)) A),
      eval (fun a => f (x a)) (MvPolynomial.map f P) = f (eval x P) := fun f x P => by
    rw [eval_map, eval₂_comp]; rfl
  choose c r c0 c1 c2 using fun b => sumDistinct_17 (Φ b) (by simpa using (factorialBound 0 0 b b.zero_le b.zero_le).2)
    (fun h => ackBound_2 b 1 (h.mono (Nat.le_add_left _ _) le_rfl fun _ _ h => h.elim)) (a2 b) (a3 b) (a4Impl b)
  let P : Fin (ν + 1) → MvPolynomial (Fin (ν + 1)) (∀ b, K b) := fun a =>
    ∑ μ, C (fun b => c b (a, μ)) * MvPolynomial.map (algebraMap ℚ _) (aevalEqZero ℚ ν s μ)
  have p1 : ∀ a i, MvPolynomial.map (Pi.evalRingHom K i) (P a) = C (r i) * (Φ i).F a := fun a i => by
    rw [← c1, map_sum]
    exact Finset.sum_congr rfl fun μ _ => by rw [map_mul, map_C, MvPolynomial.map_map, mvPolynomialIdentity_339]; rfl
  refine ⟨⟨F, fun a => MvPolynomial.map π (P a), fun a => IsHomogeneous.map
    (IsHomogeneous.sum _ _ _ fun μ _ => ((isHomogeneousInProof_5 μ).map _).C_mul _) _, fun x hx => ?_, fun a α => ?_,
    fun E subalgebraMatrixOfReal hBoundedDegreeIdentity_2 u hu u0 => ?_⟩⟩
  · have h1 : ∀ a, ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), eval₂Hom (ι i) (fun j => σ.rep (x j) i) ((Φ i).F a) = 0 := fun a => by
      have h2 := ev ρ (fun j => σ.rep (x j)) (MvPolynomial.map ι' (P a))
      rw [MvPolynomial.map_map, show (fun j => ρ (σ.rep (x j))) = x from _root_.funext fun j => σ.aIdentity_12 _] at h2
      refine (Germ.coe_eq.1 (h2.symm.trans (hx a))).mono fun i h3 => ?_
      have h4 := (ev (Pi.evalRingHom (fun _ => AlgebraicClosureCarrier) i) (fun j => σ.rep (x j)) (MvPolynomial.map ι' (P a))).trans h3
      rw [MvPolynomial.map_map, show (Pi.evalRingHom (fun _ => AlgebraicClosureCarrier) i).comp ι' = (ι i).comp (Pi.evalRingHom K i) from rfl,
        ← MvPolynomial.map_map, p1, map_mul, map_mul, map_C, eval_C, eval_map] at h4
      exact (mul_eq_zero.1 h4).resolve_left ((map_ne_zero _).2 (c0 i))
    funext j
    obtain ⟨i, h2, h3⟩ := ((eventually_all.2 h1).and (σ.repIff (x j))).exists
    exact h3.1 ((eval₂Hom_X' _ _ j).symm.trans ((Φ i).mvPolynomialEqZero_3 _ h2 j))
  · rw [← hE, coeff_map, coeff_sum, map_sum]
    refine sum_mem fun μ _ => ?_
    rw [coeff_C_mul, map_mul, coeff_map]
    refine mul_mem ((hE _).2 (hboundaryEq _ _ _ (by positivity) (.of_forall fun i => c2 i (a, μ)))) ?_
    rw [← RingHom.comp_apply, eq_ratCast]
    exact SubfieldClass.ratCast_mem _ _
  choose l hl using fun a : E => hideal a (hBoundedDegreeIdentity_2 a a.2)
  haveI : Countable E := subalgebraMatrixOfReal.to_subtype
  obtain ⟨en, residueEqZero_2⟩ := exists_surjective_nat (((Fin (ν + 1) →₀ ℕ) →₀ E) × ℕ)
  let G : ℕ → MvPolynomial (Fin (ν + 1)) (∀ b, K b) := fun k =>
    homogeneousComponent (en k).2 (∑ α ∈ (en k).1.support, monomial α (l ((en k).1 α)))
  let v : Matrix (Fin (ν + 1)) (Fin (ν + 1)) (∀ b, K b) := Matrix.of fun a b => l ⟨u a b, hu a b⟩
  have v1 : π.mapMatrix v = u := Matrix.ext fun a b => hl _
  obtain ⟨x, hx⟩ := σ.wittVector_3 (X := ∀ b, MvPolynomialCarrier (K b) ν) (fun n i x => (x i ∈ S i ∧ x i 0 ≠ 0 ∧
      η * U i < ht (((Pi.evalRingHom K i).mapMatrix v).mulVec (x i))) ∧ ∀ k ∈ Finset.range n,
        MvPolynomial.map (Pi.evalRingHom K i) (G k) ≠ 0 → eval (x i) (MvPolynomial.map (Pi.evalRingHom K i) (G k)) ≠ 0)
    (fun n n' i x le h => ⟨h.1, fun k hk => h.2 k (Finset.range_mono le hk)⟩) fun n => by
      filter_upwards [(r2 v.det).1 (by rw [π.map_det, v1]; exact u0),
        ge (1 + (Finset.range n).card * ∑ k ∈ Finset.range n, (en k).2)] with i h1 h2
      have oneMemPow : subalgebraMvPolynomial 1 (S i) fun x => x 0 ≠ 0 :=
        ⟨X 0, 1, X_ne_zero 0, isHomogeneous_X _ 0, le_rfl, fun x _ h => by rwa [eval_X] at h⟩
      have powBoundInProof := subalgebraMvPolynomial.all (X := S i) (k := ∑ k ∈ Finset.range n, (en k).2) (Finset.range n)
        (p := fun k x => MvPolynomial.map (Pi.evalRingHom K i) (G k) ≠ 0 →
          eval x (MvPolynomial.map (Pi.evalRingHom K i) (G k)) ≠ 0) fun k hk => by
          by_cases h : MvPolynomial.map (Pi.evalRingHom K i) (G k) = 0
          · exact oneNeZeroIsHomogeneousOne fun _ _ h' => absurd h h'
          · exact ⟨_, _, h, (homogeneousComponent_isHomogeneous _ _).map _,
              Finset.single_le_sum (f := fun k => (en k).2) (fun _ _ => Nat.zero_le _) hk, fun _ _ h' _ => h'⟩
      by_contra h3
      refine ackBound_2 i (Matrix.GeneralLinearGroup.mkOfDetNeZero ((Pi.evalRingHom K i).mapMatrix v)
        (by rw [← RingHom.map_det]; exact h1)) ((oneMemPow.depGt powBoundInProof).mono (h2.trans (Nat.le_add_right _ _)) le_rfl
          fun x h4 h5 => not_lt.1 fun h6Impl => h3 ⟨Pi.single i x, ?_⟩)
      rw [Pi.single_eq_same]
      exact ⟨⟨h4, h5.1, h6Impl⟩, h5.2⟩
  let z : Fin (ν + 1) → ∀ b, K b := fun a i => ((x i i 0)⁻¹ • x i i) a
  have z1Impl : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), z 0 i = 1 ∧ varLocalHeight (fun a => z a i) ≤ 1 * U i + 0 := (hx 0).mono fun i h =>
    ⟨inv_mul_cancel₀ h.1.2.1, (logHeightSmulEqLogHeightLogHeightEq _ (inv_ne_zero h.1.2.1)).trans_le (by
      rw [one_mul, add_zero]; exact (a3 i _ h.1.1).2)⟩
  have z2Impl : ∀ (Q : MvPolynomial (Fin (ν + 1)) (∀ b, K b)) i, eval z Q i =
      eval ((x i i 0)⁻¹ • x i i) (MvPolynomial.map (Pi.evalRingHom K i) Q) := fun Q i => (ev (Pi.evalRingHom K i) z Q).symm
  refine ⟨fun a => π (z a), Germ.coe_eq.2 (z1Impl.mono fun i h => (congrArg (ι i) h.1).trans (map_one _)),
    fun a => hboundaryEq _ 1 0 zero_le_one (z1Impl.mono fun i h => le_trans (elimExactsLe fun j => .inr ?_) h.2), fun Q m q1Impl q2Impl q3Impl => ?_,
    (zMod_4 z 1 0 zero_le_one (z1Impl.mono fun _ h => h.2)).trans_eq ofReal_one, ?_, ?_⟩
  · fin_cases j
    exacts [⟨0, .inl h.1.symm⟩, ⟨a, .inl rfl⟩]
  · obtain ⟨k, hk⟩ := residueEqZero_2 (⟨Q.support, fun α => ⟨_, q2Impl α⟩, fun α => by simp [Subtype.ext_iff]⟩, m)
    have e : MvPolynomial.map π (G k) = Q := by
      ext α
      rw [coeff_map, coeff_homogeneousComponent, hk, coeff_sum]
      simp only [coeff_monomial, Finset.sum_ite_eq']
      split_ifs with h1 h2
      exacts [hl _, (map_zero π).trans (notMem_support_iff.1 h2).symm, (map_zero π).trans (q1Impl.coeff_eq_zero h1).symm]
    by_contra q0
    obtain ⟨α, hα⟩ := ne_zero_iff.1 q0
    rw [← e, coeff_map] at hα
    rw [← e, ev] at q3Impl
    refine (r2 _).2 ?_ q3Impl
    filter_upwards [(r2 _).1 hα, hx (k + 1)] with i h1 h2
    rw [z2Impl, mvPolynomialIdentity_13 ((homogeneousComponent_isHomogeneous _ _).map _)]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h2.1.2.1)) (h2.2 k (Finset.self_mem_range_succ k)
      (ne_zero_iff.2 ⟨α, by rwa [coeff_map]⟩))
  · simp only [ev]
    refine (zMod_4 (fun a => eval z (P a)) 1 0 zero_le_one ((hx 0).mono fun i h => ?_)).trans_eq ofReal_one
    rw [show (fun a => eval z (P a) i) = (r i * (x i i 0)⁻¹ ^ s) • (Φ i).arithmeticActionImpl (x i i) from _root_.funext fun a => by
      rw [z2Impl, p1, map_mul, eval_C, mvPolynomialIdentity_13 ((Φ i).hom a), ← mul_assoc]; rfl,
      logHeightSmulEqLogHeightLogHeightEq _ (mul_ne_zero (c0 i) (pow_ne_zero _ (inv_ne_zero h.1.2.1))), one_mul, add_zero]
    exact SubmoduleCondition.arithmeticActionImpl (a2 i) (a4Impl i) _ h.1.1
  · have := σ.eNNRealBound_3 (f := σ.J) (g := fun i => varLocalHeight fun a => v.mulVec z a i) (C := 0) hη.le zero_le_one
      ((hx 0).mono fun i h => by
        rw [show (fun a => v.mulVec z a i) = (x i i 0)⁻¹ • ((Pi.evalRingHom K i).mapMatrix v).mulVec (x i i) from by
          rw [← Matrix.mulVec_smul]
          exact _root_.funext fun a => (Pi.evalRingHom K i).map_mulVec v z a,
          logHeightSmulEqLogHeightLogHeightEq _ (inv_ne_zero h.1.2.1), one_mul, add_zero]
        exact h.1.2.2.le)
    rw [σ.oneIdentity_32, mul_one, ofReal_one, one_mul, ← addBound] at this
    refine this.trans_eq (congrArg σ.gam (_root_.funext fun a => ?_))
    rw [← v1]
    exact π.map_mulVec v z a


end
end DynamicalSmallPoints.ContainsSpecialLinearImpl

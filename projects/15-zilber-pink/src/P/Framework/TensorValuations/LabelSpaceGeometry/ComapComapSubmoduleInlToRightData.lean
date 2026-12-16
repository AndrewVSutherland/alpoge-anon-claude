module

public import P.Framework.TensorValuations.LabelSpaceGeometry.ComapSubmodule
public import P.Framework.TensorValuations.LabelSpaceGeometry.SubMul

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework.SpaceAnalyticAtCondition

variable {P Z Ω : Type} [Fintype Ω]

noncomputable def eNNRealLeBall (F : TensorValuation P) (w : Ω → ℝ) (σ : Ω → Z → P) (x : LabelledTensor (P ⊕ Z)) : ℝ :=
  ∑ ω, w ω * (F.comapSubmodule (Sum.elim id (σ ω))).val x

variable (F : TensorValuation P) {w : Ω → ℝ} (σ : Ω → Z → P)

theorem valueNonneg_114 (hw : ∀ ω, 0 ≤ w ω) (x : LabelledTensor (P ⊕ Z)) : 0 ≤ eNNRealLeBall F w σ x :=
  sum_nonneg fun ω _ => mul_nonneg (hw ω) (TensorValuation.valueNonneg_3 _ x)

section finite
variable [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z]

theorem polynomialIdentity_20 (x : LabelledTensor (P ⊕ Z)) : eNNRealLeBall F w σ (labelledTensor (push x.y x.T) id) = eNNRealLeBall F w σ x := by
  simp only [eNNRealLeBall, TensorValuation.push']; rfl

theorem polynomialIdentity_32 {X Y : P ⊕ Z → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) :
    eNNRealLeBall F w σ (labelledTensor (tensorKroneckerProduct S T) id) = eNNRealLeBall F w σ (labelledTensor S id) + eNNRealLeBall F w σ (labelledTensor T id) := by
  simp only [eNNRealLeBall, ← sum_add_distrib, ← mul_add]
  exact sum_congr rfl fun ω _ => by rw [TensorValuation.mul _ S T id hS hT]

theorem valueEqZero_305 : eNNRealLeBall F w σ (labelledTensor (fun _ : P ⊕ Z → Unit => 1) id) = 0 := by
  have : (fun _ : P ⊕ Z → Unit => (1 : ℚ)) = equalityTensor (A := Unit) univ :=
    funext fun z => by simp [equalityTensor]
  simp [eNNRealLeBall, this, TensorValuation.mvPolynomialIdentity]

theorem polynomialBound_45 [Inhabited P] {X : Type} [Fintype X] (f : Z → X → ℚ) (W : (P ⊕ Z → X) → ℚ)
    (s : Z → P) : F.val (labelledTensor (valuationSubringInProof.cjImpl f W) id) ≤ F.val (labelledTensor W (Sum.elim id s)) :=
  (F.valueNonnegNeIffLe (Sum.elim id s) _ (valuationSubringInProof.natDegreeEqQ Z (valuationSubringInProof.cjImpl f W)) (fun _ _ => 1) (fun _ x => x)
    (fun z => by simp [valuationSubringInProof.natDegreeEqQ]) id).trans (F.finrankBound (elimEquiv f W) _)

def expPolynomial_2 (w : Ω → ℝ) (G : ℝ) : Set (MulUnusedSectionVarsTheory.DerivationConstLinOrdCases ℚ (P ⊕ Z) × ℝ) :=
  {b | 0 < b.2 ∧ (b.1.f ≠ 0 → Real.exp (eNNRealLeBall F w σ (labelledTensor b.1.f id) / G) ≤ b.2)}

theorem expExpPolynomial [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {G : ℝ} (hG : 0 < G) :
    PosMatrixSubData (F.expInProof_40 id G) (expPolynomial_2 F σ w G) where
  one := ⟨one_pos, fun _ => by
    show Real.exp (eNNRealLeBall F w σ (labelledTensor (fun _ : P ⊕ Z → Unit => (1 : ℚ)) id) / G) ≤ 1
    rw [valueEqZero_305, zero_div, Real.exp_zero]⟩
  mul a ha b hb := by
    refine ⟨mul_pos ha.1 hb.1, fun h => ?_⟩
    change MulUnusedSectionVarsTheory.kroneckerMapEqTrace a.1.f b.1.f ≠ 0 at h
    have h1 : a.1.f ≠ 0 := fun e => h (funext fun z => by simp [MulUnusedSectionVarsTheory.kroneckerMapEqTrace, e])
    have h2 : b.1.f ≠ 0 := fun e => h (funext fun z => by simp [MulUnusedSectionVarsTheory.kroneckerMapEqTrace, e])
    change Real.exp (eNNRealLeBall F w σ (labelledTensor (tensorKroneckerProduct a.1.f b.1.f) id) / G) ≤ a.2 * b.2
    rw [polynomialIdentity_32 F σ h1 h2, add_div, Real.exp_add]
    exact mul_le_mul (ha.2 h1) (hb.2 h2) (Real.exp_pos _).le ha.1.le
  pos b hb := hb.1
  le b hb f := by
    unfold TensorValuation.expInProof_40
    split_ifs with h0
    · exact hb.1.le
    have hW : b.1.f ≠ 0 := fun e => h0 (funext fun x => by simp [valuationSubringInProof.cjImpl, e])
    refine le_trans (Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hG.le)) (hb.2 hW)
    calc F.val (labelledTensor (valuationSubringInProof.cjImpl f b.1.f) id) = ∑ ω, w ω * F.val (labelledTensor (valuationSubringInProof.cjImpl f b.1.f) id) := by
          rw [← sum_mul, hw1, one_mul]
      _ ≤ eNNRealLeBall F w σ (labelledTensor b.1.f id) :=
          sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (polynomialBound_45 F f b.1.f (σ ω)) (hw ω)

omit [Fintype Z] [DecidableEq Z] in
theorem logIdentity_77 {G : ℝ} (hG : 0 < G) (x : LabelledTensor P) :
    G * Real.log (F.expInProof_40 id G (MulUnusedSectionVarsTheory.matrixInProof_26 (push x.y x.T))) = F.val x := by
  have e : F.val (labelledTensor (push x.y x.T) id) = F.val x := F.push' x.y x.T id
  unfold TensorValuation.expInProof_40
  split_ifs with h
  · change push x.y x.T = 0 at h
    rw [Real.log_zero, mul_zero, ← e, h, F.zero]
  · rw [Real.log_exp, mul_div_cancel₀ _ hG.ne']; exact e

theorem comapSubmoduleIdentity_20 [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) :
    ∃ G : TensorValuation (P ⊕ Z), G.comapSubmodule Sum.inl = F ∧ ∀ x, G.val x ≤ eNNRealLeBall F w σ x := by
  obtain ⟨s, hg, hs⟩ : ∃ s, F.g (id : P → P) ≤ s ∧ 0 < s :=
    ⟨_, le_add_of_nonneg_right zero_le_one, by linarith [F.valueNonneg_17 (id : P → P)]⟩
  obtain ⟨φ, h', hb, canonicalHeights_8⟩ := (expExpPolynomial F σ hw hw1 hs).existsExpMatrix (F.expInProof_38 id hg hs)
  obtain ⟨H, hH⟩ := TensorValuation.logIdentity_8 h'
  refine ⟨H.evalIff s hs.le, TensorValuation.ext (funext fun x => ?_), fun x => ?_⟩
  · show s * H.val _ = F.val x
    rw [hH]
    exact (congrArg (fun r => s * Real.log r) (canonicalHeights_8 (MulUnusedSectionVarsTheory.matrixInProof_26 (push x.y x.T)))).trans
      (logIdentity_77 F hs x)
  show s * H.val x ≤ _
  rw [hH x]
  by_cases hT : x.T = 0
  · have : push x.y x.T = 0 := funext fun z => by simp [push, hT]
    rw [this, h'.zero, Real.log_zero, mul_zero]
    exact valueNonneg_114 F σ hw x
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (pushNeZero hT x.y)
  have h1 := h'.logBound_2 _ t ht
  have := hb (MulUnusedSectionVarsTheory.matrixInProof_26 (push x.y x.T), Real.exp (eNNRealLeBall F w σ x / s))
    ⟨Real.exp_pos _, fun _ => (congrArg (fun m => Real.exp (m / s)) (polynomialIdentity_20 F σ x)).le⟩
  rw [← le_div_iff₀' hs, Real.log_le_iff_le_exp (by linarith)]
  exact this

end finite

structure ComapComapSubmoduleInlToRightData (w : Ω → ℝ) (𝒞 : ∀ {Q : Type}, TensorValuation Q → Prop) : Prop where
  comap : ∀ {Q Q' : Type} {F : TensorValuation Q} (f : Q' → Q), 𝒞 F → 𝒞 (F.comapSubmodule f)
  ext : ∀ {P Z : Type} [Fintype P] [DecidableEq P] [Inhabited P] [Fintype Z] [DecidableEq Z]
    (F : TensorValuation P) (σ : Ω → Z → P), 𝒞 F →
      ∃ G : TensorValuation (P ⊕ Z), 𝒞 G ∧ G.comapSubmodule Sum.inl = F ∧ ∀ x, G.val x ≤ eNNRealLeBall F w σ x

theorem ComapComapSubmoduleInlToRightData.zMemRange [Nonempty P] {𝒞 : ∀ {Q : Type}, TensorValuation Q → Prop} (h𝒞 : ComapComapSubmoduleInlToRightData w 𝒞)
    (hF : 𝒞 F) (s : Finset (P ⊕ Z)) : ∃ G : TensorValuation (P ⊕ Z), 𝒞 G ∧
      (∀ x : LabelledTensor P, (∀ v, .inl (x.y v) ∈ s) → (G.comapSubmodule Sum.inl).val x = F.val x) ∧
      ∀ x : LabelledTensor (P ⊕ Z), (∀ v, x.y v ∈ s) → G.val x ≤ eNNRealLeBall F w σ x := by
  classical
  let ρ : P → Option s.toLeft := fun p => if h : .inl p ∈ s then some ⟨p, mem_toLeft.2 h⟩ else none
  let ι : Option s.toLeft ⊕ Ω × s.toRight → P :=
    Sum.elim (fun o => o.elim (Classical.arbitrary P) (·.1)) fun q => σ q.1 q.2.1
  let τ : P ⊕ Z → (Option s.toLeft ⊕ Ω × s.toRight) ⊕ s.toRight :=
    Sum.elim (fun p => .inl (.inl (ρ p)))
    fun z => if h : .inr z ∈ s then .inr ⟨z, mem_toRight.2 h⟩ else .inl (.inl none)
  obtain ⟨G, hG, h1, h2⟩ := h𝒞.ext (F.comapSubmodule ι) (fun ω z => .inr (ω, z)) (h𝒞.comap ι hF)
  refine ⟨G.comapSubmodule τ, h𝒞.comap τ hG, fun x hx => ?_, fun x hx => ?_⟩
  · refine (congrArg (fun K : TensorValuation _ => K.val {x with y := fun v => .inl (ρ (x.y v))}) h1).trans
      (congrArg (fun y => F.val {x with y := y}) (funext fun v => ?_))
    simp [ι, ρ, hx v]
  refine (h2 _).trans_eq (sum_congr rfl fun ω _ =>
    congrArg (w ω * ·) (congrArg (fun y => F.val {x with y := y}) (funext fun v => ?_)))
  have := hx v
  dsimp only [Function.comp_apply]
  generalize x.y v = u at this ⊢
  cases u <;> simp [ι, ρ, τ, this]

theorem sMembership_22 {Q : Type} (x : LabelledTensor Q) : ∀ᶠ s : Finset Q in atTop, ∀ v, x.y v ∈ s := by
  classical
  exact (eventually_ge_atTop (univ.image x.y)).mono fun s hs v =>
    hs (mem_image_of_mem _ (mem_univ v))

theorem ComapComapSubmoduleInlToRightData.comapSubmoduleIdentity_7 [Nonempty P] {𝒞 : ∀ {Q : Type}, TensorValuation Q → Prop} (h𝒞 : ComapComapSubmoduleInlToRightData w 𝒞)
    (hmem : 𝒞 F) : ∃ G : TensorValuation (P ⊕ Z), (∀ O, (∀ H : TensorValuation (P ⊕ Z), 𝒞 H → H.distLeAdd O) → G.distLeAdd O) ∧
      G.comapSubmodule Sum.inl = F ∧ ∀ x, G.val x ≤ eNNRealLeBall F w σ x := by
  choose subgroupInProof_8 hC hA hB using h𝒞.zMemRange F σ hmem
  let 𝒰 := Ultrafilter.of (atTop : Filter (Finset (P ⊕ Z)))
  have logHeightLeFinrank : ∀ x : LabelledTensor (P ⊕ Z), ∀ᶠ s in (𝒰 : Filter (Finset (P ⊕ Z))), ∀ v, x.y v ∈ s :=
    fun x => Ultrafilter.of_le _ (sMembership_22 x)
  obtain ⟨G, hG, hMod⟩ := TensorValuation.existsTendstoFilter 𝒰 subgroupInProof_8 fun p q =>
    ⟨_, (logHeightLeFinrank (labelledTensor (equalityTensor (A := Bool) (univ : Finset (Fin 2))) ![p, q])).mono fun s hs =>
      div_le_div_of_nonneg_right (hB s _ hs) (Real.log_nonneg one_le_two)⟩
  refine ⟨G, fun O hO => hMod O (.of_forall fun i => hO _ (hC i)), TensorValuation.ext (funext fun x => ?_),
    fun x => le_of_tendsto (hG x) ((logHeightLeFinrank x).mono fun s hs => hB s x hs)⟩
  exact tendsto_nhds_unique (hG _)
    (tendsto_const_nhds.congr' ((logHeightLeFinrank {x with y := Sum.inl ∘ x.y}).mono fun s hs =>
      (hA s x hs).symm))

theorem comapSubmoduleIdentity_44 [Nonempty P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) :
    ∃ G : TensorValuation (P ⊕ Z), G.comapSubmodule Sum.inl = F ∧ ∀ x, G.val x ≤ eNNRealLeBall F w σ x :=
  let ⟨G, _, h⟩ := ComapComapSubmoduleInlToRightData.comapSubmoduleIdentity_7 (𝒞 := fun _ => True) F σ
    ⟨fun _ _ => trivial, fun F σ _ => (comapSubmoduleIdentity_20 F σ hw hw1).imp fun _ h => ⟨trivial, h⟩⟩ trivial
  ⟨G, h⟩

theorem comapSubmoduleIdentity_33 [IsEmpty P] (hw1 : ∑ ω, w ω = 1) : ∃ G : TensorValuation (P ⊕ Z),
    (∀ O, F.distLeAdd O → G.distLeAdd O) ∧ G.comapSubmodule Sum.inl = F ∧ ∀ x, G.val x ≤ eNNRealLeBall F w σ x := by
  obtain ⟨dimInProof_29, -, -⟩ := exists_ne_zero_of_sum_ne_zero (hw1.trans_ne one_ne_zero)
  have key : ∀ (f g : P ⊕ Z → P) x, (F.comapSubmodule f).val x = (F.comapSubmodule g).val x :=
    fun f g x => congrArg (fun y => F.val {x with y := y}) (Subsingleton.elim _ _)
  refine ⟨F.comapSubmodule (Sum.elim id (σ dimInProof_29)), fun O h => h.comapSubmodule _,
    TensorValuation.ext (funext fun x => congrArg (fun y => F.val {x with y := y}) (Subsingleton.elim _ _)),
    fun x => ?_⟩
  rw [eNNRealLeBall, ← one_mul ((F.comapSubmodule _).val x), ← hw1, sum_mul]
  exact (sum_congr rfl fun ω _ => congrArg (w ω * ·) (key _ _ x)).le

theorem comapSubmoduleIdentity_32 [IsEmpty P] (hw1 : ∑ ω, w ω = 1) :
    ∃ G : TensorValuation (P ⊕ Z), G.comapSubmodule Sum.inl = F ∧ ∀ x, G.val x ≤ eNNRealLeBall F w σ x :=
  (comapSubmoduleIdentity_33 F σ hw1).imp fun _ h => h.2

end ArithmeticProofFramework.SpaceAnalyticAtCondition

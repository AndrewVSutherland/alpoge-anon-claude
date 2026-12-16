import Mathlib
set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.B.toLexInProof
open Set Pointwise

variable {G A : Type} [Group G] [MulAction G A]
section
variable (C S : Set A → Prop) (K : ℕ → Set A → Prop)
def CoeffConstantZeroCondition (W : Set A) : Prop := C W ∧ W.Nonempty ∧ ∀ Y Z, C Y → C Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z
def subMemSubmodule (W : Set A) : Set ℕ := {m | ∃ c : Fin (m + 1) → Set A, StrictMono c ∧ ∀ i, CoeffConstantZeroCondition C (c i) ∧ c i ⊆ W}
def differentiableOnGtEval (W : Set A) : ℤ := (sInf {m | ∃ Y, S Y ∧ W ⊆ Y ∧ sSup (subMemSubmodule C Y) = m} : ℕ) - ((sSup (subMemSubmodule C W) : ℕ) : ℤ)
def submoduleInProof_28 (V W : Set A) : Prop := CoeffConstantZeroCondition C W ∧ W ⊆ V ∧ ∀ W', CoeffConstantZeroCondition C W' → W ⊂ W' → W' ⊆ V → differentiableOnGtEval C S W < differentiableOnGtEval C S W'
def SubmoduleNcardCondition (F : ℕ → ℕ) : Prop := ∀ V, C V → (∃ δ, K δ V) ∧ ∀ δ, K δ V → {W | submoduleInProof_28 C S V W}.Finite ∧ {W | submoduleInProof_28 C S V W}.ncard ≤ F δ ∧
  ∀ W, submoduleInProof_28 C S V W → ∃ Z, K (F δ) Z ∧ Maximal (fun Y => CoeffConstantZeroCondition C Y ∧ Y ⊆ Z) W
structure MvPolynomialTotalDegreeCondition : Prop where
  toSubringInProof : ∀ {δ V}, K δ V → C V
  matrixInProof_23 : ∀ {V}, C V → ∃ δ, K δ V
  km : ∀ {δ δ' V}, δ ≤ δ' → K δ V → K δ' V
end
def rangeLeStar (Λ : Subgroup G) (W : Set A) : Set A := {y | ∃ γ ∈ Λ, ∃ y' ∈ W, y = γ • y'}
structure intermediateFieldInProof_8 (Λ : Subgroup G) (T : Finset G) (j : ℕ) (C C' S S' : Set A → Prop) (K K' : ℕ → Set A → Prop) : Prop where
  c : MvPolynomialTotalDegreeCondition C K
  c' : MvPolynomialTotalDegreeCondition C' K'
  emp : C ∅
  un : ∀ Y Z, C Y → C Z → C (Y ∪ Z)
  wf : ∀ 𝒞 : Set (Set A), 𝒞.Nonempty → (∀ Y ∈ 𝒞, C Y) → ∃ Y, Minimal (· ∈ 𝒞) Y
  t : ∀ t ∈ T, t ∈ Λ
  fin : ∀ γ ∈ Λ, ∃ t ∈ T, ∀ Y, C Y → γ • Y = t • Y
  kkImpl : ∀ {δ V}, K' δ V → K δ V
  condInrFilterGt : ∀ {δ} {𝒱 : Set (Set A)}, 𝒱.Nonempty → (∀ V ∈ 𝒱, K δ V) → K δ (⋂₀ 𝒱)
  isNonarchimedeanFactorial : ∀ {δ V}, K δ V → (∀ γ ∈ Λ, K δ (γ • V)) ∧ K' (j * δ) (rangeLeStar Λ V)
  inv : ∀ {V}, C' V → rangeLeStar Λ V ⊆ V
  sp : ∀ Y, S' Y ↔ ∃ Y₀, S Y₀ ∧ Y = rangeLeStar Λ Y₀
  mulBoundInProof : ∀ {Y}, S Y → C Y ∧ ∀ γ ∈ Λ, S (γ • Y)
variable {Λ : Subgroup G} {T : Finset G} {j δ : ℕ} {C C' S S' : Set A → Prop} {K K' : ℕ → Set A → Prop} {V W W' Y Z : Set A} {γ : G} {F F' : ℕ → ℕ}
theorem SubmoduleNcardCondition.mono (c : MvPolynomialTotalDegreeCondition C K) (h : SubmoduleNcardCondition C S K F) (l : ∀ δ, F δ ≤ F' δ) : SubmoduleNcardCondition C S K F' := fun V a => ⟨(h V a).1, fun δ b =>
  have := (h V a).2 δ b; ⟨this.1, this.2.1.trans (l δ), fun W o => (this.2.2 W o).imp fun _ z => ⟨c.km (l δ) z.1, z.2⟩⟩⟩
theorem wInclusion_2 : W ⊆ rangeLeStar Λ W := fun x h => ⟨1, one_mem _, x, h, (one_smul _ _).symm⟩
theorem subsetAntisymmSubset (h : W ⊆ Y) : rangeLeStar Λ W ⊆ rangeLeStar Λ Y := fun _ ⟨γ, a, y, b, e⟩ => ⟨γ, a, y, h b, e⟩
theorem mulMemMulSmulMem (g : γ ∈ Λ) : rangeLeStar Λ (γ • W) = rangeLeStar Λ W := Subset.antisymm (by
  rintro _ ⟨μ, a, _, ⟨y, b, rfl⟩, rfl⟩; exact ⟨μ * γ, mul_mem a g, y, b, (mul_smul _ _ _).symm⟩) (by
  rintro _ ⟨μ, a, y, b, rfl⟩; exact ⟨μ * γ⁻¹, mul_mem a (inv_mem g), _, smul_mem_smul_set b, by simp [mul_smul]⟩)
theorem smulEqMatrix {t : G} (e : rangeLeStar Λ Y ⊆ Y) (u : t⁻¹ * γ ∈ Λ) : γ • Y = t • Y := by
  rw [← mul_inv_cancel_left t γ, mul_smul]
  exact congrArg _ (((wInclusion_2.trans_eq (mulMemMulSmulMem u)).trans e).antisymm (subset_smul_set_iff.2 ((wInclusion_2.trans_eq (mulMemMulSmulMem (inv_mem u))).trans e)))
namespace intermediateFieldInProof_8
variable (q : intermediateFieldInProof_8 Λ T j C C' S S' K K')
include q
theorem caImpl (g : γ ∈ Λ) (h : C Y) : C (γ • Y) := (q.c.matrixInProof_23 h).elim fun _ k => q.c.toSubringInProof ((q.isNonarchimedeanFactorial k).1 γ g)
theorem co (h : C Y) : C' (rangeLeStar Λ Y) := (q.c.matrixInProof_23 h).elim fun _ k => q.c'.toSubringInProof (q.isNonarchimedeanFactorial k).2
theorem comapIdentity (h : C' Y) : C Y := (q.c'.matrixInProof_23 h).elim fun _ k => q.c.toSubringInProof (q.kkImpl k)
theorem ofRealEqOne (h : C Y) (k : C Z) : C (Y ∩ Z) := by
  obtain ⟨a, h⟩ := q.c.matrixInProof_23 h
  obtain ⟨b, k⟩ := q.c.matrixInProof_23 k
  rw [← sInter_pair]
  exact q.c.toSubringInProof (q.condInrFilterGt (δ := max a b) (insert_nonempty _ _) (by
    rintro _ (rfl | rfl); exacts [q.c.km (le_max_left a b) h, q.c.km (le_max_right a b) k]))
theorem selImpl (w : CoeffConstantZeroCondition C W) (h : C Y) (l : W ⊆ rangeLeStar Λ Y) : ∃ t ∈ T, W ⊆ t • Y := by
  classical
  have : ∀ s ⊆ T, C (⋃ t ∈ s, t • Y) ∧ (W ⊆ ⋃ t ∈ s, t • Y → ∃ t ∈ T, W ⊆ t • Y) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using ⟨q.emp, fun e => (w.2.1.ne_empty e).elim⟩
    | insert a s _ ih =>
      intro m
      rw [Finset.insert_subset_iff] at m
      rw [Finset.set_biUnion_insert]
      have c := q.caImpl (q.t a m.1) h
      exact ⟨q.un _ _ c (ih m.2).1, fun l => (w.2.2 _ _ c (ih m.2).1 l).elim (fun l => ⟨a, m.1, l⟩) (ih m.2).2⟩
  refine (this T subset_rfl).2 (l.trans ?_)
  rintro _ ⟨γ, g, y, b, rfl⟩
  obtain ⟨t, m, e⟩ := q.fin γ g
  exact mem_biUnion m (e Y h ▸ smul_mem_smul_set b)
theorem distIdentity_6 (g : γ ∈ Λ) (h : C Y) (l : Y ⊆ γ • Y) : γ • Y ⊆ Y := by
  obtain ⟨_, ⟨μ, m, rfl⟩, k⟩ := q.wf ((· • Y) '' (Λ : Set G)) ⟨_, γ, g, rfl⟩ (by rintro _ ⟨μ, m, rfl⟩; exact q.caImpl m h)
  have := k ⟨μ * γ⁻¹, mul_mem m (inv_mem g), mul_smul _ _ _⟩ (smul_set_mono (subset_smul_set_iff.1 l))
  exact smul_set_subset_iff_subset_inv_smul_set.2 (smul_set_subset_smul_set_iff.1 this)
theorem smulSetSmulSetSubsetIffSubsetInv (g : γ ∈ Λ) (w : CoeffConstantZeroCondition C W) : CoeffConstantZeroCondition C (γ • W) := ⟨q.caImpl g w.1, w.2.1.smul_set, fun Y Z a b l => by
  simp only [smul_set_subset_iff_subset_inv_smul_set, smul_set_union] at l ⊢
  exact w.2.2 _ _ (q.caImpl (inv_mem g) a) (q.caImpl (inv_mem g) b) l⟩
theorem sbo (w : CoeffConstantZeroCondition C W) : CoeffConstantZeroCondition C' (rangeLeStar Λ W) := ⟨q.co w.1, w.2.1.mono wInclusion_2, fun _ _ a b l =>
  (w.2.2 _ _ (q.comapIdentity a) (q.comapIdentity b) (wInclusion_2.trans l)).imp (fun l => (subsetAntisymmSubset l).trans (q.inv a)) fun l => (subsetAntisymmSubset l).trans (q.inv b)⟩
theorem inj (w : CoeffConstantZeroCondition C W') (h : C W) (l : W ⊆ W') (o : rangeLeStar Λ W' ⊆ rangeLeStar Λ W) : W' ⊆ W :=
  (q.selImpl w h (wInclusion_2.trans o)).elim fun t k => k.2.trans (q.distIdentity_6 (q.t t k.1) h (l.trans k.2))
theorem valuationStrictBound_2 (w : CoeffConstantZeroCondition C W') (h : C W) (l : W ⊂ W') : rangeLeStar Λ W ⊂ rangeLeStar Λ W' := ⟨subsetAntisymmSubset l.1, fun o => l.2 (q.inj w h l.1 o)⟩
theorem aevalIdentity_5 (w : CoeffConstantZeroCondition C' W) : ∃ Y, CoeffConstantZeroCondition C Y ∧ rangeLeStar Λ Y = W := by
  obtain ⟨Y, ⟨a, rfl⟩, m⟩ := q.wf {Y | C Y ∧ rangeLeStar Λ Y = W} ⟨W, q.comapIdentity w.1, (q.inv w.1).antisymm wInclusion_2⟩ fun _ => And.left
  have k : ∀ Z, C Z → rangeLeStar Λ Y ⊆ rangeLeStar Λ (Y ∩ Z) → Y ⊆ Z := fun Z c l =>
    (m ⟨q.ofRealEqOne a c, (subsetAntisymmSubset inter_subset_left).antisymm l⟩ inter_subset_left).trans inter_subset_right
  refine ⟨Y, ⟨a, w.2.1.elim fun _ ⟨_, _, y, b, _⟩ => ⟨y, b⟩, fun Z Z' c c' l =>
    (w.2.2 _ _ (q.co (q.ofRealEqOne a c)) (q.co (q.ofRealEqOne a c')) ?_).imp (k Z c) (k Z' c')⟩, rfl⟩
  exact fun _ ⟨γ, g, y, b, e⟩ => (l b).imp (fun z => ⟨γ, g, y, ⟨b, z⟩, e⟩) fun z => ⟨γ, g, y, ⟨b, z⟩, e⟩
theorem totalDegreeIffEval (w : CoeffConstantZeroCondition C' W) (h : C Y) (l : W ⊆ rangeLeStar Λ Y) : ∃ y, CoeffConstantZeroCondition C y ∧ y ⊆ Y ∧ rangeLeStar Λ y = W := by
  obtain ⟨y, a, rfl⟩ := q.aevalIdentity_5 w
  obtain ⟨t, m, b⟩ := q.selImpl a h (wInclusion_2.trans l)
  exact ⟨_, q.smulSetSmulSetSubsetIffSubsetInv (inv_mem (q.t t m)) a, subset_smul_set_iff.1 b, mulMemMulSmulMem (inv_mem (q.t t m))⟩
theorem subIdentity_35 (h : C Y) : subMemSubmodule C' (rangeLeStar Λ Y) = subMemSubmodule C Y := by
  have : ∀ n (d : Fin n → Set A) Y, C Y → Monotone d → (∀ i, CoeffConstantZeroCondition C' (d i) ∧ d i ⊆ rangeLeStar Λ Y) →
      ∃ c : Fin n → Set A, Monotone c ∧ ∀ i, (CoeffConstantZeroCondition C (c i) ∧ c i ⊆ Y) ∧ rangeLeStar Λ (c i) = d i := fun n => by
    induction n with
    | zero => exact fun d _ _ m _ => ⟨d, m, fun i => i.elim0⟩
    | succ n ih =>
      intro d Y h m s
      obtain ⟨y, a, b, e⟩ := q.totalDegreeIffEval (s (.last n)).1 h (s _).2
      obtain ⟨c, c1, c2⟩ := ih (d ∘ Fin.castSucc) y a.1 (m.comp Fin.strictMono_castSucc.monotone) fun i => ⟨(s _).1, e ▸ m (Fin.le_last _)⟩
      refine ⟨Fin.snoc c y, fun i l k => ?_, fun i => ?_⟩
      · induction l using Fin.lastCases <;> induction i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exacts [le_rfl, (c2 _).1.2, absurd k (Fin.castSucc_lt_last _).not_ge, c1 (Fin.castSucc_le_castSucc_iff.1 k)]
      · induction i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exacts [⟨⟨a, b⟩, e⟩, ⟨⟨(c2 _).1.1, (c2 _).1.2.trans b⟩, (c2 _).2⟩]
  refine Subset.antisymm (fun m ⟨d, a, b⟩ => ?_) fun m ⟨c, a, b⟩ =>
    ⟨fun i => rangeLeStar Λ (c i), fun i l k => q.valuationStrictBound_2 (b l).1 (b i).1.1 (a k), fun i => ⟨q.sbo (b i).1, subsetAntisymmSubset (b i).2⟩⟩
  obtain ⟨c, c1, c2⟩ := this _ d Y h a.monotone b
  exact ⟨c, c1.strictMono_of_injective fun i l e => a.injective (by rw [← (c2 i).2, e, (c2 l).2]), fun i => (c2 i).1⟩
theorem dimIdentity (w : CoeffConstantZeroCondition C W) : differentiableOnGtEval C' S' (rangeLeStar Λ W) = differentiableOnGtEval C S W := by
  rw [differentiableOnGtEval, differentiableOnGtEval, q.subIdentity_35 w.1]
  congr 3
  refine Subset.antisymm ?_ fun m ⟨Y, a, b, e⟩ => ⟨_, (q.sp _).2 ⟨Y, a, rfl⟩, subsetAntisymmSubset b, by rwa [q.subIdentity_35 (q.mulBoundInProof a).1]⟩
  rintro _ ⟨_, a', b, rfl⟩
  obtain ⟨Y, a, rfl⟩ := (q.sp _).1 a'
  obtain ⟨t, m, b⟩ := q.selImpl w (q.mulBoundInProof a).1 (wInclusion_2.trans b)
  exact ⟨_, (q.mulBoundInProof a).2 t (q.t t m), b, by rw [← q.subIdentity_35 (q.caImpl (q.t t m) (q.mulBoundInProof a).1), mulMemMulSmulMem (q.t t m)]⟩
theorem cardFactorial (k : K δ V) {B : Finset G} (l : B ⊆ T) (n : B.Nonempty) : K δ (⋂₀ ((· • V) '' (B : Set G))) :=
  q.condInrFilterGt (n.to_set.image _) (by rintro _ ⟨t, m, rfl⟩; exact (q.isNonarchimedeanFactorial k).1 t (q.t t (l m)))
theorem centerInvariant (k : K δ V) (w : CoeffConstantZeroCondition C W) (l : W ⊆ V) : ∃ B ⊆ T, B.Nonempty ∧ W ⊆ ⋂₀ ((· • V) '' (B : Set G)) ∧
    ∀ Y, CoeffConstantZeroCondition C' Y → rangeLeStar Λ W ⊆ Y → Y ⊆ rangeLeStar Λ (⋂₀ ((· • V) '' (B : Set G))) → ∃ y, CoeffConstantZeroCondition C y ∧ W ⊆ y ∧ y ⊆ V ∧ rangeLeStar Λ y = Y := by
  classical
  have a : ∀ γ ∈ Λ, W ⊆ γ • V → γ • V ∈ (· • V) '' (T.filter (W ⊆ · • V) : Set G) := fun γ g l => (q.fin γ g).elim fun t m =>
    ⟨t, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨m.1, m.2 V (q.c.toSubringInProof k) ▸ l⟩), (m.2 V (q.c.toSubringInProof k)).symm⟩
  have o := a 1 (one_mem _) (by rwa [one_smul])
  have n : (T.filter (W ⊆ · • V)).Nonempty := o.imp fun _ => And.left
  have c := q.c.toSubringInProof (q.cardFactorial k (Finset.filter_subset _ _) n)
  refine ⟨_, Finset.filter_subset _ _, n, subset_sInter (by rintro _ ⟨t, m, rfl⟩; exact (Finset.mem_filter.1 m).2), fun Y s b d => ?_⟩
  obtain ⟨y, y1Impl, rfl⟩ := q.aevalIdentity_5 s
  obtain ⟨t, m, e⟩ := q.selImpl w y1Impl.1 (wInclusion_2.trans b)
  obtain ⟨μ, m', e'⟩ := q.selImpl (q.smulSetSmulSetSubsetIffSubsetInv (q.t t m) y1Impl) c (wInclusion_2.trans ((mulMemMulSmulMem (q.t t m)).trans_subset d))
  refine ⟨_, q.smulSetSmulSetSubsetIffSubsetInv (q.t t m) y1Impl, e, e'.trans ((q.distIdentity_6 (q.t μ m') c (subset_smul_set_iff.2 (subset_sInter ?_))).trans
    ((sInter_subset_of_mem o).trans_eq (one_smul _ _))), mulMemMulSmulMem (q.t t m)⟩
  rintro _ ⟨u, z, rfl⟩
  rw [← subset_smul_set_iff, ← mul_smul]
  exact sInter_subset_of_mem (a _ (mul_mem (q.t μ m') (q.t u (Finset.mem_filter.1 z).1))
    (((e.trans e').trans (smul_set_mono (sInter_subset_of_mem ⟨u, z, rfl⟩))).trans_eq (mul_smul _ _ _).symm))
theorem up (j1Impl : 0 < j) (h : SubmoduleNcardCondition C S K F) : SubmoduleNcardCondition C' S' K' fun δ => j * F δ := fun V v => ⟨q.c'.matrixInProof_23 v, fun δ k => by
  obtain ⟨h1, h2, h3⟩ := (h V (q.comapIdentity v)).2 δ (q.kkImpl k)
  have l : {W | submoduleInProof_28 C' S' V W} ⊆ rangeLeStar Λ '' {W | submoduleInProof_28 C S V W} := fun W o => by
    obtain ⟨y, a, rfl⟩ := q.aevalIdentity_5 o.1
    exact ⟨y, ⟨a, wInclusion_2.trans o.2.1, fun W' b c d => q.dimIdentity a ▸ q.dimIdentity b ▸ o.2.2 _ (q.sbo b) (q.valuationStrictBound_2 b a.1 c) ((subsetAntisymmSubset d).trans (q.inv v))⟩, rfl⟩
  refine ⟨(h1.image _).subset l, (((ncard_le_ncard l (h1.image _)).trans (ncard_image_le h1)).trans h2).trans (Nat.le_mul_of_pos_left _ j1Impl),
    fun W o => ?_⟩
  obtain ⟨y, a, rfl⟩ := l o
  obtain ⟨Z, z, m⟩ := h3 y a
  obtain ⟨B, b1Impl, b2Impl, b3Impl, b4Impl⟩ := q.centerInvariant z a.1 m.1.2
  refine ⟨_, (q.isNonarchimedeanFactorial (q.cardFactorial z b1Impl b2Impl)).2, ⟨o.1, subsetAntisymmSubset b3Impl⟩, fun Y c d => ?_⟩
  obtain ⟨u, u1, primrecGtUnpair, wittVector, rfl⟩ := b4Impl Y c.1 d c.2
  exact subsetAntisymmSubset (m.2 ⟨u1, wittVector⟩ primrecGtUnpair)⟩
theorem transitionMapImpl (h : SubmoduleNcardCondition C' S' K' F) : SubmoduleNcardCondition C S K fun δ => 2 ^ T.card * (T.card * F (j * δ)) := fun V v => ⟨q.c.matrixInProof_23 v, fun δ k => by
  classical
  have H := fun B l n => have := (q.isNonarchimedeanFactorial (q.cardFactorial (B := B) k l n)).2; (h _ (q.c'.toSubringInProof this)).2 _ this
  have a : ∀ W, submoduleInProof_28 C S V W → ∃ B ⊆ T, B.Nonempty ∧ submoduleInProof_28 C' S' (rangeLeStar Λ (⋂₀ ((· • V) '' (B : Set G)))) (rangeLeStar Λ W) := fun W o => by
    obtain ⟨B, b1Impl, b2Impl, b3Impl, b4Impl⟩ := q.centerInvariant k o.1 o.2.1
    refine ⟨B, b1Impl, b2Impl, q.sbo o.1, subsetAntisymmSubset b3Impl, fun Y c d e => ?_⟩
    obtain ⟨u, u1, primrecGtUnpair, wittVector, rfl⟩ := b4Impl Y c d.1 e
    rw [q.dimIdentity o.1, q.dimIdentity u1]
    exact o.2.2 u u1 ⟨primrecGtUnpair, fun z => d.2 (subsetAntisymmSubset z)⟩ wittVector
  choose! f f1 f2 using fun W => q.aevalIdentity_5 (W := W)
  choose! s hs using fun B l n => (H B l n).1.exists_finset_coe
  have l : {W | submoduleInProof_28 C S V W} ⊆ (T.powerset.filter (·.Nonempty)).biUnion fun B => T.image₂ (fun t W => t • f W) (s B) := fun W o => by
    obtain ⟨B, b1Impl, b2Impl, b3Impl⟩ := a W o
    obtain ⟨t, m, e⟩ := q.selImpl o.1 (f1 _ b3Impl.1).1 (wInclusion_2.trans_eq (f2 _ b3Impl.1).symm)
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨B, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 b1Impl, b2Impl⟩, Finset.mem_image₂.2 ⟨t, m, _,
      (hs B b1Impl b2Impl).ge b3Impl, (q.inj (q.smulSetSmulSetSubsetIffSubsetInv (q.t t m) (f1 _ b3Impl.1)) o.1.1 e ((mulMemMulSmulMem (q.t t m)).trans (f2 _ b3Impl.1)).subset).antisymm e⟩⟩)
  refine ⟨(Finset.finite_toSet _).subset l, ((ncard_le_ncard l).trans_eq (ncard_coe_finset _)).trans ((Finset.card_biUnion_le_card_mul _ _ _ fun B m =>
    (Finset.card_image₂_le _ _ _).trans (Nat.mul_le_mul_left _ ?_)).trans (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans_eq
      (Finset.card_powerset T)))), fun W o => ?_⟩
  · rw [Finset.mem_filter, Finset.mem_powerset] at m
    rw [← ncard_coe_finset, hs B m.1 m.2]
    exact (H B m.1 m.2).2.1
  obtain ⟨B, b1Impl, b2Impl, b3Impl⟩ := a W o
  obtain ⟨Z, z, m⟩ := (H B b1Impl b2Impl).2.2 _ b3Impl
  exact ⟨Z, q.c.km ((Nat.le_mul_of_pos_left _ (b2Impl.mono b1Impl).card_pos).trans (Nat.le_mul_of_pos_left _ (by positivity))) (q.kkImpl z),
    ⟨o.1, wInclusion_2.trans m.1.2⟩, fun Y c d => q.inj c.1 o.1.1 d (m.2 ⟨q.sbo c.1, (subsetAntisymmSubset c.2).trans (q.inv (q.c'.toSubringInProof z))⟩ (subsetAntisymmSubset d))⟩⟩
end intermediateFieldInProof_8

theorem sMemEval {H Γ Λ : Subgroup G} {T T' : Finset G} (h : ∀ γ ∈ H, ∃ t ∈ T, t⁻¹ * γ ∈ Γ) (h' : ∀ γ ∈ H, ∃ t ∈ T', t⁻¹ * γ ∈ Λ) :
    ∃ (N : Subgroup G) (U : Finset G), N ≤ Γ ∧ N ≤ Λ ∧ (∀ γ ∈ H, ∀ β ∈ N, γ * β * γ⁻¹ ∈ N) ∧ U.card ≤ (T.card * T'.card).factorial ∧
      ∀ γ ∈ H, ∃ t ∈ U, t⁻¹ * γ ∈ N := by
  classical
  let P := (Γ ⊓ Λ).subgroupOf H
  choose! r r1 r2 using h
  choose! r' hOfRealEqDet hOfRealEqDet_2 using h'
  have i : Function.Injective fun x : H ⧸ P => ((⟨_, r1 _ x.out.2⟩, ⟨_, hOfRealEqDet _ x.out.2⟩) : T × T') := fun x y e => by
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at e
    rw [← x.out_eq', ← y.out_eq', QuotientGroup.eq]
    exact ⟨by simpa [e.1, mul_assoc] using mul_mem (inv_mem (r2 _ x.out.2)) (r2 _ y.out.2),
      by simpa [e.2, mul_assoc] using mul_mem (inv_mem (hOfRealEqDet_2 _ x.out.2)) (hOfRealEqDet_2 _ y.out.2)⟩
  have := Fintype.ofInjective _ i
  let φ := MulAction.toPermHom H (H ⧸ P)
  have l : φ.ker.map H.subtype ≤ Γ ⊓ Λ := Subgroup.map_le_iff_le_comap.2 (P.normalCore_eq_ker ▸ P.normalCore_le)
  refine ⟨_, Finset.univ.image fun σ => (Function.invFun φ σ).1, l.trans inf_le_left, l.trans inf_le_right, ?_, Finset.card_image_le.trans ?_,
    fun γ g => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (φ ⟨γ, g⟩)), (Function.invFun φ (φ ⟨γ, g⟩))⁻¹ * ⟨γ, g⟩, ?_, rfl⟩⟩
  · rintro γ g _ ⟨β, b, rfl⟩
    exact ⟨_, φ.normal_ker.conj_mem β b ⟨γ, g⟩, rfl⟩
  · rw [Finset.card_univ, Fintype.card_perm]
    exact Nat.factorial_le (by simpa using Fintype.card_le_of_injective _ i)
  · show φ _ = 1
    rw [map_mul, map_inv, Function.invFun_eq (f := φ) ⟨_, rfl⟩, inv_mul_cancel]
end PureShimuraBounds.B.toLexInProof

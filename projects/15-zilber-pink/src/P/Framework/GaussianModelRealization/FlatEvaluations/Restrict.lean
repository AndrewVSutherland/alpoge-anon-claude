module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.ExpMulReflTransGen

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.PropDecidableFlatTheory
open Flat (Vleft)

variable {S : Type} [Fintype S] {μ : S → ℚ} {a b : kroneckerMapTraceEnd} {φ : S → ∀ v, a.X v} {ψ : S → ∀ v, b.X v}

def HaveIPropDecidableCondition (a : kroneckerMapTraceEnd) (μ : S → ℚ) (φ : S → ∀ v, a.X v) : Prop :=
  ∀ x, a.T x = ∑ s, haveI := Classical.propDecidable (x = φ s); if x = φ s then μ s else 0

def LabCondition (a : kroneckerMapTraceEnd) (φ : S → ∀ v, a.X v) (p : EuclideanPlane) {M : Type} (lab : S → M) : Prop :=
  ∀ s s', (∀ v, a.y v = p → φ s v = φ s' v) → lab s = lab s'

theorem HaveIPropDecidableCondition.submatrixIdentity_5 (h : HaveIPropDecidableCondition a μ φ) {x} (hx : a.T x ≠ 0) : ∃ s, x = φ s := by
  by_contra! hNeInProof
  exact hx <| (h x).trans <| sum_eq_zero fun s _ => ite_eq_right (hNeInProof s)

theorem sumEqSingleIteEqRight (hφ : Function.Injective φ) (h1 : ∀ s, a.T (φ s) = μ s)
    (h0 : ∀ x, a.T x ≠ 0 → ∃ s, x = φ s) : HaveIPropDecidableCondition a μ φ := by
  intro x
  by_cases hx : ∃ s, x = φ s
  · obtain ⟨s, rfl⟩ := hx
    rw [h1, sum_eq_single s (fun t _ ht => ite_eq_right fun e => ht (hφ e).symm) (by simp),
      ite_eq_left rfl]
  · rw [sum_eq_zero fun s _ => ite_eq_right fun e => hx ⟨s, e⟩]
    by_contra h2
    exact hx (h0 x h2)

theorem HaveIPropDecidableCondition.up (h : HaveIPropDecidableCondition a μ φ) (c : ℝ) : HaveIPropDecidableCondition (a.up c) μ φ :=
  h

theorem HaveIPropDecidableCondition.reindexImpl {S' : Type} [Fintype S'] (h : HaveIPropDecidableCondition a μ φ) (e : S' ≃ S) :
    HaveIPropDecidableCondition a (μ ∘ e) (φ ∘ e) :=
  fun x => (h x).trans (e.sum_comp _).symm

theorem HaveIPropDecidableCondition.restrictImpl {S' : Type} [Fintype S'] (h : HaveIPropDecidableCondition a μ φ) {f : S' → S}
    (hf : Function.Injective f) (h0 : ∀ s ∉ Set.range f, μ s = 0) : HaveIPropDecidableCondition a (μ ∘ f) (φ ∘ f) :=
  fun x => (h x).trans
    (Fintype.sum_of_injective f hf _ _ (fun s hs => by simp [h0 s hs]) fun _ => rfl).symm

theorem HaveIPropDecidableCondition.valueEqZero_414 [IsEmpty S] (h : HaveIPropDecidableCondition a μ φ) (F : Flat) (G : ℝ) : a.ex F G = 0 :=
  kroneckerMapTraceEnd.valueEqZero_147 F G <| funext fun x => by simp [h x]

theorem addIdentity_55 (a : kroneckerMapTraceEnd) (c : ℝ) (x) : (a.up c).supportLeUniv x = a.supportLeUniv x + c :=
  (add_assoc _ _ _).symm

open Classical in
def univImage_10 (a b : kroneckerMapTraceEnd) (φ : S → ∀ v, a.X v) (ψ : S → ∀ v, b.X v) : ZModPlaceHpRecData ℚ a.X b.X a.y b.y where
  Z := (univ.image a.y ∪ univ.image b.y : Finset EuclideanPlane)
  place z := z
  p v := ⟨a.y v, by simp⟩
  p' v := ⟨b.y v, by simp⟩
  hp _ := rfl
  hp' _ := rfl
  A z x x' := if ∃ s, (∀ v, a.y v = z → x v = φ s v) ∧ ∀ v, b.y v = z → x' v = ψ s v then 1 else 0
  loc z x₁ x₂ x₁' x₂' h h' := by
    refine if_congr (exists_congr fun s => and_congr ?_ ?_) rfl rfl
    · exact forall_congr' fun v => forall_congr' fun hvImpl => by rw [h v (Subtype.ext hvImpl)]
    · exact forall_congr' fun v => forall_congr' fun hvImpl => by rw [h' v (Subtype.ext hvImpl)]

theorem xIdentity_129 (hk : ∀ v, LabCondition b ψ (a.y v) fun s => φ s v) {x} {s : S}
    (h : ∀ z, (univImage_10 a b φ ψ).A z x (ψ s) ≠ 0) : x = φ s := by
  funext v
  have := h ((univImage_10 a b φ ψ).p v)
  simp only [univImage_10, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at this
  obtain ⟨t, hx, hψ⟩ := this
  rw [hx v rfl]
  exact hk v t s fun u hu => (hψ u hu).symm

open Classical in
theorem univImageIdentity (hk : ∀ v, LabCondition b ψ (a.y v) fun s => φ s v) (x) (s : S) :
    ∏ z, (univImage_10 a b φ ψ).A z x (ψ s) = if x = φ s then 1 else 0 := by
  split_ifs with hxs
  · subst hxs
    exact prod_eq_one fun z _ => ite_eq_left ⟨s, fun _ _ => rfl, fun _ _ => rfl⟩
  · rw [prod_eq_zero_iff]
    by_contra! hNeInProof
    exact hxs (xIdentity_129 hk fun z => hNeInProof z (mem_univ z))

theorem HaveIPropDecidableCondition.evalDistinct (ha : HaveIPropDecidableCondition a μ φ) (hb : HaveIPropDecidableCondition b μ ψ)
    (hk : ∀ v, LabCondition b ψ (a.y v) fun s => φ s v)
    (hw : ∀ s, a.supportLeUniv (φ s) ≤ b.supportLeUniv (ψ s)) : a.ZXCondition b := by
  have hb' : ∀ x, b.T x = _ := hb
  refine kroneckerMapTraceEnd.MatrixTranslateIsSymmPhaseCases.evalDistinct ⟨univImage_10 a b φ ψ, fun x => ?_, fun x x' hx' hA => ?_⟩
  · simp_rw [ha x, hb', mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_eq_single (ψ s) (fun x' _ hx' => by rw [ite_eq_right hx', mul_zero]) (by simp),
      ite_eq_left rfl, univImageIdentity hk]
    split_ifs <;> simp
  · obtain ⟨s, rfl⟩ := hb.submatrixIdentity_5 hx'
    rw [xIdentity_129 hk hA]
    exact hw s

theorem HaveIPropDecidableCondition.sumLeCard (ha : HaveIPropDecidableCondition a μ φ) (hb : HaveIPropDecidableCondition b μ ψ)
    (hk : ∀ v, LabCondition b ψ (a.y v) fun s => φ s v) {c : ℝ}
    (hw : ∀ s, a.supportLeUniv (φ s) ≤ b.supportLeUniv (ψ s) + c) (F : Flat) {G : ℝ} (hG : 0 < G) :
    a.ex F G ≤ Real.exp (c / G) * b.ex F G := by
  rw [← kroneckerMapTraceEnd.expIdentity_8 F b c]
  exact (ha.evalDistinct (hb.up c) hk fun s => (hw s).trans_eq (addIdentity_55 b c _).symm).sumLeCard F hG

def recInProof_8 {S' : Type} (a b : kroneckerMapTraceEnd) (φ : S → ∀ v, a.X v) (ψ : S' → ∀ v, b.X v) (s : S × S') :
    ∀ v, (a.mul b).X v :=
  Sum.rec (φ s.1) (ψ s.2)

theorem HaveIPropDecidableCondition.mul {S' : Type} [Fintype S'] {ν : S' → ℚ} {ψ : S' → ∀ v, b.X v} (ha : HaveIPropDecidableCondition a μ φ)
    (hb : HaveIPropDecidableCondition b ν ψ) : HaveIPropDecidableCondition (a.mul b) (fun s => μ s.1 * ν s.2) (recInProof_8 a b φ ψ) := by
  intro x
  refine (congrArg₂ (· * ·) (ha _) (hb _)).trans ?_
  rw [sum_mul_sum, ← univ_product_univ, sum_product]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  have key : x = recInProof_8 a b φ ψ (s, t) ↔
      (fun v => x (.inl v)) = φ s ∧ (fun v => x (.inr v)) = ψ t :=
    ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => funext <| Sum.rec (congrFun h1) (congrFun h2)⟩
  split_ifs <;> first | rfl | (exfalso; tauto) | simp

theorem mGt {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (M : Type) [Fintype M]
    (y : V → EuclideanPlane) :
    HaveIPropDecidableCondition (kroneckerMapTraceEnd.mvPolynomialIdentity M y) (fun _ : M => 1) fun m _ => m := by
  refine sumEqSingleIteEqRight (fun m m' h => congrFun h (Classical.arbitrary V))
    (fun m => ite_eq_left fun _ _ => rfl) fun x hx => ?_
  have : ∀ u v, x u = x v := by_contra fun h => hx (ite_eq_right h)
  exact ⟨x (Classical.arbitrary V), funext fun u => this _ _⟩

variable {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q]

open Classical in
def ext (a : kroneckerMapTraceEnd) (μ : S → ℚ) (φ : S → ∀ v, a.X v) (lab : S → M) (q : Q → EuclideanPlane) : kroneckerMapTraceEnd where
  V := a.V ⊕ Q
  X := Sum.rec a.X fun _ => M
  hFinitePlaceIdentity := Sum.rec a.hFinitePlaceIdentity fun _ => inferInstance
  T x := ∑ s, haveI := Classical.propDecidable (x = Sum.rec (φ s) fun _ => lab s)
    if x = Sum.rec (φ s) (fun _ => lab s) then μ s else 0
  y := Sum.elim a.y q
  wt := Sum.rec a.wt fun _ _ => 0
  finsuppStrictBound := a.finsuppStrictBound

def lab_6 (a : kroneckerMapTraceEnd) (μ : S → ℚ) (φ : S → ∀ v, a.X v) (lab : S → M) (q : Q → EuclideanPlane) (s : S) :
    ∀ v, (ext a μ φ lab q).X v := Sum.rec (φ s) fun _ => lab s

theorem lab_4 (lab : S → M) (q : Q → EuclideanPlane) : HaveIPropDecidableCondition (ext a μ φ lab q) μ (lab_6 a μ φ lab q) :=
  fun _ => rfl

theorem labIdentity_6 (lab : S → M) (q : Q → EuclideanPlane) (s : S) :
    (ext a μ φ lab q).supportLeUniv (lab_6 a μ φ lab q s) = a.supportLeUniv (φ s) := by
  change ∑ v : a.V ⊕ Q, _ + a.finsuppStrictBound = _
  rw [Fintype.sum_sum_type]
  simp [kroneckerMapTraceEnd.supportLeUniv, ext, lab_6]

theorem LabCondition.ext {p : EuclideanPlane} {N : Type} {l : S → N} (h : LabCondition a φ p l) (lab : S → M)
    (q : Q → EuclideanPlane) :
    LabCondition (ext a μ φ lab q) (lab_6 a μ φ lab q) p l :=
  fun s s' hs => h s s' fun v hvImpl => hs (.inl v) hvImpl

theorem labConditionLab (lab : S → M) (q : Q → EuclideanPlane) (p : Q) :
    LabCondition (ext a μ φ lab q) (lab_6 a μ φ lab q) (q p) lab :=
  fun _ _ hs => hs (.inr p) rfl

omit [Fintype S] in
theorem labConditionGt (v : a.V) : LabCondition a φ (a.y v) fun s => φ s v :=
  fun _ _ hs => hs v rfl

omit [Fintype S] in
theorem LabCondition.mono {p : EuclideanPlane} {N N' : Type} {l : S → N} {l' : S → N'} (h : LabCondition a φ p l)
    (hl : ∀ s s', l s = l s' → l' s = l' s') : LabCondition a φ p l' :=
  fun s s' hs => hl s s' (h s s' hs)

def recGt_8 (a : kroneckerMapTraceEnd) (φ : S → ∀ v, a.X v) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → EuclideanPlane) (s : S) :
    ∀ v, (a.recGt v₀ c q).X v := Sum.rec (φ s) fun _ => c (φ s v₀)

theorem HaveIPropDecidableCondition.recGt (h : HaveIPropDecidableCondition a μ φ) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → EuclideanPlane) :
    HaveIPropDecidableCondition (a.recGt v₀ c q) μ (recGt_8 a φ v₀ c q) := by
  classical
  intro z
  dsimp only [kroneckerMapTraceEnd.recGt]
  split_ifs with hz
  · refine (h _).trans <| sum_congr rfl fun s _ =>
      if_congr ⟨fun e => funext fun v => ?_, fun e => ?_⟩ rfl rfl
    · cases v with
      | inl v => exact congrFun e v
      | inr p => rw [hz p]; exact congrArg c (congrFun e v₀)
    · subst e
      rfl
  · refine (sum_eq_zero fun s _ => ite_eq_right ?_).symm
    rintro rfl
    exact hz fun _ => rfl

omit [Fintype S] in
theorem inlIdentity_6 (v₀ : a.V) (c : a.X v₀ → M) (q : Q → EuclideanPlane) (s : S) :
    (a.recGt v₀ c q).supportLeUniv (recGt_8 a φ v₀ c q s) = a.supportLeUniv (φ s) := by
  change ∑ v : a.V ⊕ Q, _ + a.finsuppStrictBound = _
  rw [Fintype.sum_sum_type]
  simp [kroneckerMapTraceEnd.supportLeUniv, kroneckerMapTraceEnd.recGt, recGt_8]

end ArithmeticProofFramework.FlatRealization.PropDecidableFlatTheory

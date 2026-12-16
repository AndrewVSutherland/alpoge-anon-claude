module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.ExpMulReflTransGen

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

open Classical in
def aevalIdentity_3 (p : Prop) : ℚ := if p then 1 else 0

theorem aevalIdentityEqOne {p : Prop} (h : p) : aevalIdentity_3 p = 1 := by simp [aevalIdentity_3, h]
theorem aevalIdentityEqZero_3 {p : Prop} (h : ¬p) : aevalIdentity_3 p = 0 := by simp [aevalIdentity_3, h]
theorem aevalIdentityIffP {p : Prop} : aevalIdentity_3 p ≠ 0 ↔ p := by
  by_cases h : p <;> simp [aevalIdentity_3, h]
theorem aevalIdentityIdentity_5 {p : Prop} {_ : Decidable p} (c : ℚ) :
    (if p then c else 0) = aevalIdentity_3 p * c := by
  by_cases h : p <;> simp [aevalIdentity_3, h]
theorem aevalIdentityIdentity_4 (p q : Prop) : aevalIdentity_3 (p ∧ q) = aevalIdentity_3 p * aevalIdentity_3 q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [aevalIdentity_3, hp, hq]
theorem aevalIdentityIdentity_16 {J : Type} [Fintype J] (p : J → Prop) : aevalIdentity_3 (∀ j, p j) = ∏ j, aevalIdentity_3 (p j) := by
  by_cases h : ∀ j, p j
  · simp [aevalIdentityEqOne h, aevalIdentityEqOne (h _)]
  · obtain ⟨j, hj⟩ := not_forall.1 h
    rw [aevalIdentityEqZero_3 h, Finset.prod_eq_zero (mem_univ j) (aevalIdentityEqZero_3 hj)]
theorem aevalIdentityIdentity_8 {J : Type} {_ : Fintype J} (a : J) (f : J → ℚ) :
    ∑ j, aevalIdentity_3 (j = a) * f j = f a := by
  rw [Finset.sum_eq_single a (fun j _ hj => by rw [aevalIdentityEqZero_3 hj, zero_mul]) (by simp),
    aevalIdentityEqOne rfl, one_mul]
theorem aevalIdentityIdentity_7 {J : Type} {_ : Fintype J} (a : J) (f : J → ℚ) :
    ∑ j, aevalIdentity_3 (a = j) * f j = f a := by
  rw [Finset.sum_eq_single a (fun j _ hj => by rw [aevalIdentityEqZero_3 (Ne.symm hj), zero_mul]) (by simp),
    aevalIdentityEqOne rfl, one_mul]

section kernels
variable {V V' W W' C : Type} {X : V → Type} {X' : V' → Type} {Y : W → Type} {Y' : W' → Type}
  {y : V → EuclideanPlane} {y' : V' → EuclideanPlane}

def ProdCoeSortCondition (y : V → EuclideanPlane) (y' : V' → EuclideanPlane) (z : EuclideanPlane) (K : (∀ v, X v) → (∀ v, X' v) → C) : Prop :=
  ∀ x₁ x₂ x₁' x₂', (∀ v, y v = z → x₁ v = x₂ v) → (∀ v, y' v = z → x₁' v = x₂' v) →
    K x₁ x₁' = K x₂ x₂'

def submonoidInProof_11 (X : V → Type) (X' : V' → Type) (y : V → EuclideanPlane) (y' : V' → EuclideanPlane) :
    Submonoid ((∀ v, X v) → (∀ v, X' v) → ℚ) := Submonoid.closure {K | ∃ z, ProdCoeSortCondition y y' z K}

theorem ProdCoeSortCondition.zModIff {z : EuclideanPlane} {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : ProdCoeSortCondition y y' z K) :
    K ∈ submonoidInProof_11 X X' y y' :=
  Submonoid.subset_closure ⟨z, h⟩

theorem mulMemSubmonoid {K K' : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ submonoidInProof_11 X X' y y')
    (h' : K' ∈ submonoidInProof_11 X X' y y') : (fun x x' => K x x' * K' x x') ∈ submonoidInProof_11 X X' y y' :=
  Submonoid.mul_mem _ h h'

theorem prodMemSubmonoid {J : Type} (s : Finset J) {K : J → (∀ v, X v) → (∀ v, X' v) → ℚ}
    (h : ∀ j ∈ s, K j ∈ submonoidInProof_11 X X' y y') : (fun x x' => ∏ j ∈ s, K j x x') ∈ submonoidInProof_11 X X' y y' := by
  rw [show (fun x x' => ∏ j ∈ s, K j x x') = ∏ j ∈ s, K j by funext; simp [Finset.prod_apply]]
  exact Submonoid.prod_mem _ h

theorem submonoidMembership (c : ℚ) : (fun _ _ => c) ∈ submonoidInProof_11 X X' y y' :=
  ProdCoeSortCondition.zModIff (z := 0) fun _ _ _ _ _ _ => rfl

theorem aevalIdentityMemSubmonoid {J : Type} [Finite J] (z : J → EuclideanPlane) (R : J → (∀ v, X v) → (∀ v, X' v) → Prop)
    (h : ∀ j, ProdCoeSortCondition y y' (z j) (R j)) {P : (∀ v, X v) → (∀ v, X' v) → Prop}
    (hP : ∀ x x', P x x' ↔ ∀ j, R j x x') : (fun x x' => aevalIdentity_3 (P x x')) ∈ submonoidInProof_11 X X' y y' := by
  have := Fintype.ofFinite J
  rw [show (fun x x' => aevalIdentity_3 (P x x')) = fun x x' => ∏ j ∈ univ, aevalIdentity_3 (R j x x') by
    funext x x'; rw [← aevalIdentityIdentity_16, hP]]
  exact prodMemSubmonoid _ fun j _ =>
    ProdCoeSortCondition.zModIff fun x₁ x₂ x₁' x₂' h₁ h₂ => congrArg aevalIdentity_3 (h j x₁ x₂ x₁' x₂' h₁ h₂)

theorem submonoidMembership_2 {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ submonoidInProof_11 X X' y y')
    {w : W → EuclideanPlane} {w' : W' → EuclideanPlane}
    (σ : EuclideanPlane → EuclideanPlane) (φ : (∀ v, Y v) → ∀ v, X v) (φ' : (∀ v, Y' v) → ∀ v, X' v)
    (hφ : ∀ v x₁ x₂, (∀ u, w u = σ (y v) → x₁ u = x₂ u) → φ x₁ v = φ x₂ v)
    (hφ' : ∀ v x₁ x₂, (∀ u, w' u = σ (y' v) → x₁ u = x₂ u) → φ' x₁ v = φ' x₂ v) :
    (fun x x' => K (φ x) (φ' x')) ∈ submonoidInProof_11 Y Y' w w' := by
  unfold submonoidInProof_11 at h
  induction h using Submonoid.closure_induction with
  | mem K hK =>
    obtain ⟨z, hz⟩ := hK
    exact ProdCoeSortCondition.zModIff (z := σ z) fun x₁ x₂ x₁' x₂' h₁ h₂ => hz _ _ _ _
      (fun v hvImpl => hφ v x₁ x₂ fun u hu => h₁ u (by rw [hu, hvImpl]))
      (fun v hvImpl => hφ' v x₁' x₂' fun u hu => h₂ u (by rw [hu, hvImpl]))
  | one => exact submonoidMembership 1
  | mul K K' _ _ ih ih' => exact mulMemSubmonoid ih ih'

theorem submonoidMembership_3 {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ submonoidInProof_11 X X' y y') :
    (fun x' x => K x x') ∈ submonoidInProof_11 X' X y' y := by
  unfold submonoidInProof_11 at h
  induction h using Submonoid.closure_induction with
  | mem K hK =>
    obtain ⟨z, hz⟩ := hK
    exact ProdCoeSortCondition.zModIff (z := z) fun x₁ x₂ x₁' x₂' h₁ h₂ => hz _ _ _ _ h₂ h₁
  | one => exact submonoidMembership 1
  | mul K K' _ _ ih ih' => exact mulMemSubmonoid ih ih'

theorem prodIdentity_27 {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ submonoidInProof_11 X X' y y')
    (Z : Finset EuclideanPlane) {z₀ : EuclideanPlane} (h₀ : z₀ ∈ Z) (hy : ∀ v, y v ∈ Z) (hy' : ∀ v, y' v ∈ Z) :
    ∃ A : EuclideanPlane → (∀ v, X v) → (∀ v, X' v) → ℚ, (∀ z, ProdCoeSortCondition y y' z (A z)) ∧
      ∀ x x', K x x' = ∏ z ∈ Z, A z x x' := by
  classical
  unfold submonoidInProof_11 at h
  induction h using Submonoid.closure_induction with
  | mem K hK =>
    obtain ⟨z, hz⟩ := hK
    obtain ⟨z₁, hz₁, hK⟩ : ∃ z₁ ∈ Z, ProdCoeSortCondition y y' z₁ K := by
      by_cases hzZ : z ∈ Z
      · exact ⟨z, hzZ, hz⟩
      · exact ⟨z₀, h₀, fun _ _ _ _ _ _ => hz _ _ _ _ (fun v hvImpl => absurd (hvImpl ▸ hy v) hzZ)
          fun v hvImpl => absurd (hvImpl ▸ hy' v) hzZ⟩
    refine ⟨fun z x x' => if z = z₁ then K x x' else 1, fun z => ?_, fun x x' => ?_⟩
    · by_cases e : z = z₁
      · subst e
        exact fun x₁ x₂ x₁' x₂' h₁ h₂ => by simpa using hK _ _ _ _ h₁ h₂
      · exact fun _ _ _ _ _ _ => by simp [e]
    · simp [Finset.prod_ite_eq', hz₁]
  | one => exact ⟨fun _ _ _ => 1, fun _ _ _ _ _ _ _ => rfl, fun _ _ => by simp⟩
  | mul K K' _ _ ih ih' =>
    obtain ⟨A, hA, hK⟩ := ih
    obtain ⟨A', hA', hK'⟩ := ih'
    refine ⟨fun z x x' => A z x x' * A' z x x', fun z x₁ x₂ x₁' x₂' h₁ h₂ => ?_, fun x x' => ?_⟩
    · simp only [hA z _ _ _ _ h₁ h₂, hA' z _ _ _ _ h₁ h₂]
    · simp [hK, hK', Finset.prod_mul_distrib]

theorem submonoidIffProd [Fintype V] [Fintype V'] {K : (∀ v, X v) → (∀ v, X' v) → ℚ} :
    K ∈ submonoidInProof_11 X X' y y' ↔ ∃ S : ZModPlaceHpRecData ℚ X X' y y', ∀ x x', K x x' = ∏ z, S.A z x x' := by
  classical
  constructor
  · intro h
    set ZsImpl : Finset EuclideanPlane := insert 0 (univ.image y ∪ univ.image y')
    obtain ⟨A, hA, hK⟩ := prodIdentity_27 h ZsImpl (mem_insert_self _ _) (fun v => by simp [ZsImpl])
      (fun v => by simp [ZsImpl])
    refine ⟨ZModPlaceHpRecData.mk {z // z ∈ ZsImpl} Subtype.val (fun v => ⟨y v, by simp [ZsImpl]⟩)
      (fun v => ⟨y' v, by simp [ZsImpl]⟩) (fun _ => rfl) (fun _ => rfl) (fun z => A z.1)
      (fun z x₁ x₂ x₁' x₂' h₁ h₂ => hA z.1 _ _ _ _ (fun v hvImpl => h₁ v (Subtype.ext hvImpl))
        (fun v hvImpl => h₂ v (Subtype.ext hvImpl))), fun x x' => ?_⟩
    rw [hK x x', ← Finset.prod_coe_sort]
  · rintro ⟨S, hS⟩
    rw [show K = fun x x' => ∏ z ∈ univ, S.A z x x' from funext₂ hS]
    exact prodMemSubmonoid _ fun z _ => ProdCoeSortCondition.zModIff (z := S.place z) fun x₁ x₂ x₁' x₂' h₁ h₂ =>
      S.loc z _ _ _ _ (fun v hvImpl => h₁ v ((S.hp v).trans (congrArg S.place hvImpl)))
        (fun v hvImpl => h₂ v ((S.hp' v).trans (congrArg S.place hvImpl)))

theorem iffSubmonoid_2 [Fintype V] [Fintype V'] [Fintype (∀ v, X' v)] {A : Type}
    (T : A → (∀ v, X v) → ℚ) (T' : A → (∀ v, X' v) → ℚ) (P : (∀ v, X v) → (∀ v, X' v) → Prop) :
    (∃ S : ZModPlaceHpRecData ℚ X X' y y', (∀ ω x, T ω x = ∑ x', (∏ z, S.A z x x') * T' ω x') ∧
      ∀ ω x x', T' ω x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → P x x') ↔
    ∃ K ∈ submonoidInProof_11 X X' y y', (∀ ω x, T ω x = ∑ x', K x x' * T' ω x') ∧
      ∀ ω x x', T' ω x' ≠ 0 → K x x' ≠ 0 → P x x' := by
  constructor
  · rintro ⟨S, hT, hw⟩
    exact ⟨fun x x' => ∏ z, S.A z x x', submonoidIffProd.2 ⟨S, fun _ _ => rfl⟩, hT,
      fun ω x x' h0 hK => hw ω x x' h0 fun z => Finset.prod_ne_zero_iff.1 hK z (mem_univ z)⟩
  · rintro ⟨K, hK, hT, hw⟩
    obtain ⟨S, hS⟩ := submonoidIffProd.1 hK
    refine ⟨S, fun ω x => by rw [hT]; simp only [hS], fun ω x x' h0 hA => hw ω x x' h0 ?_⟩
    rw [hS]
    exact Finset.prod_ne_zero_iff.2 fun z _ => hA z

end kernels

theorem kroneckerMapTraceEnd.iffSubmonoid {a b : kroneckerMapTraceEnd} {K : (∀ v, a.X v) → (∀ v, b.X v) → ℚ}
    (hK : K ∈ submonoidInProof_11 a.X b.X a.y b.y) (hT : ∀ x, a.T x = ∑ x', K x x' * b.T x')
    (hw : ∀ x x', b.T x' ≠ 0 → K x x' ≠ 0 → a.supportLeUniv x ≤ b.supportLeUniv x') : a.MatrixTranslateIsSymmPhaseCases b := by
  obtain ⟨S, hS, hw'⟩ := (iffSubmonoid_2 (A := Unit) (fun _ => a.T) (fun _ => b.T)
    fun x x' => a.supportLeUniv x ≤ b.supportLeUniv x').2 ⟨K, hK, fun _ => hT, fun _ => hw⟩
  exact ⟨S, hS (), hw' ()⟩

theorem kroneckerMapTraceEnd.ZXCondition.lamNeZero {a b : kroneckerMapTraceEnd} (h : a.ZXCondition b) (h0 : a.T ≠ 0) : b.T ≠ 0 := by
  change Relation.ReflTransGen kroneckerMapTraceEnd.MatrixTranslateIsSymmPhaseCases a b at h
  induction h with
  | refl => exact h0
  | tail _ hs ih =>
    obtain ⟨S, hS, -⟩ := hs
    intro hc
    apply ih
    funext x
    simp [hS x, hc]

theorem kroneckerMapTraceEnd.notNotIteTrueEq (F : Flat) (G : ℝ) {a b : kroneckerMapTraceEnd} (h : a.ZXCondition b) (h' : b.ZXCondition a) :
    a.ex F G = b.ex F G := by
  by_cases h0 : a.T = 0
  · have hb : b.T = 0 := by_contra fun hb => h'.lamNeZero hb h0
    simp [kroneckerMapTraceEnd.ex, h0, hb]
  · have hb := h.lamNeZero h0
    simp [kroneckerMapTraceEnd.ex, h0, hb, le_antisymm (kroneckerMapTraceEnd.ZXCondition.zModBound F h h0) (kroneckerMapTraceEnd.ZXCondition.zModBound F h' hb)]

theorem relationGt_2 {P : Type} [Finite P] {α : P → Type 1} {r : ∀ p, α p → α p → Prop}
    (hr : ∀ p a, r p a a) {a b : ∀ p, α p} (h : ∀ p, Relation.ReflTransGen (r p) (a p) (b p)) :
    Relation.ReflTransGen (fun a b : ∀ p, α p => ∀ p, r p (a p) (b p)) a b := by
  classical
  have := Fintype.ofFinite P
  suffices H : ∀ s : Finset P, Relation.ReflTransGen (fun a b : ∀ p, α p => ∀ p, r p (a p) (b p))
      a (s.piecewise b a) by simpa using H univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using Relation.ReflTransGen.refl
  | @insert p s hp ih =>
    rw [Finset.piecewise_insert]
    refine ih.trans ?_
    have hc : s.piecewise b a p = a p := Finset.piecewise_eq_of_notMem _ _ _ hp
    have key : ∀ t, Relation.ReflTransGen (r p) (a p) t → Relation.ReflTransGen
        (fun a b : ∀ p, α p => ∀ p, r p (a p) (b p)) (s.piecewise b a)
        (Function.update (s.piecewise b a) p t) := by
      intro t ht
      induction ht with
      | refl => rw [← hc, Function.update_eq_self]
      | tail _ hst ih =>
        refine ih.tail fun q => ?_
        by_cases hq : q = p
        · subst hq; simpa using hst
        · simpa [Function.update_of_ne hq] using hr q _
    exact key _ (h p)

end ArithmeticProofFramework.FlatRealization

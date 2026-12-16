module

public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.NodeMulSingle

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TensorFamilyValuation
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)] [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V']
  [∀ v, Fintype (X' v)] {G : ℝ}
variable {P₀ J : Type} [Fintype J]

def toLexIdentity (p₀ : P₀) (y : V → P₀ ⊕ J) (v : V) : P₀ := (y v).elim id fun _ => p₀

theorem pIdentity_36 (p₀ : P₀) {y : V → P₀ ⊕ J} {v : V} {p : P₀} (h : y v = .inl p) :
    toLexIdentity p₀ y v = p := by
  simp [toLexIdentity, h]

open Classical in
theorem prodIdentity_73 (y : V → P₀ ⊕ J) (φ : J → (∀ v, X v) → ℚ) (S : (∀ v, X v) → ℚ) :
    isLeftInProof_2 y φ S =
      detIdentity_4 (fun x x' => (∏ v, if (y v).isLeft → x' v = x v then 1 else 0) * ∏ j, φ j x') S := by
  funext x
  simp only [isLeftInProof_2, detIdentity_4, prod_ite_zero, prod_const_one, mem_univ, forall_const]
  refine sum_congr rfl fun x' _ => ?_
  split_ifs <;> simp

theorem zXConditionFam_7 (p₀ : P₀) {y : V → P₀ ⊕ J} {φ : J → (∀ v, X v) → ℚ} (hφ : InrCondition y φ)
    (S : (∀ v, X v) → ℚ) :
    ZXCondition (FamImpl.famInProof_6 B (isLeftInProof_2 y φ S)) (Sum.inl ∘ toLexIdentity p₀ y) (FamImpl.famInProof_6 B S) y := by
  classical
  rw [prodIdentity_73]
  refine ZXCondition.zXConditionKerRange (T := FamImpl.famInProof_6 B S) (Loc.mul (Loc.inlMemInr univ fun v _ =>
    ProdCoeSortCondition.detLog (p := y v) fun a a' b b' ha hb => ?_) (Loc.inlMemInr univ fun j _ =>
    ProdCoeSortCondition.detLog (p := .inr j) fun _ _ b b' _ => hφ j b b'))
  rcases hvImpl : y v with p | j
  · simp [hvImpl, ha v (by simp [toLexIdentity, hvImpl]), hb v rfl]
  · simp [hvImpl]

theorem locEqDetIdentity (p₀ : P₀) {y' : V' → P₀} {y : V → P₀ ⊕ J} {K : (∀ v, X' v) → (∀ v, X v) → ℚ}
    (hK : Loc (Sum.inl ∘ y') y K) (a₀ : ∀ v, X' v) (x₀ : ∀ v, X v) :
    ∃ φ K', InrCondition y φ ∧ Loc y' (toLexIdentity p₀ y) K' ∧ ∀ S, detIdentity_4 K S = detIdentity_4 K' (isLeftInProof_2 y φ S) := by
  classical
  obtain ⟨s, k, htsImpl, hk, hK'⟩ := hK.prodIdentity_19 (univ.image Sum.inr)
  refine ⟨fun j => k (.inr j) a₀, fun a b => (∏ p ∈ s.toLeft, k (.inl p) a b) *
    if ∀ v, (y v).isRight → b v = x₀ v then 1 else 0, fun j b b' => hk _ a₀ a₀ b b' fun _ _ => rfl,
    Loc.mul (Loc.inlMemInr _ fun p _ => ProdCoeSortCondition.detLog (p := p) fun a a' b b' ha hb =>
      hk _ a a' b b' (fun u hu => ha u (Sum.inl_injective hu)) fun v hvImpl => hb v (pIdentity_36 p₀ hvImpl))
    (ProdCoeSortCondition.detLog (p := p₀) fun a a' b b' _ hb => if_congr (forall_congr' fun v =>
      imp_congr_right fun hvImpl => by
        obtain ⟨j, hj⟩ := Sum.isRight_iff.1 hvImpl; rw [hb v (by simp [toLexIdentity, hj])]) rfl rfl),
    fun S => funext fun a => ?_⟩
  simp only [detIdentity_4, isLeftInProof_2, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x' _ => ?_
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ∀ v, X v, ∀ v, b₀ v = if (y v).isLeft then x' v else x₀ v :=
    ⟨_, fun _ => rfl⟩
  rw [Fintype.sum_eq_single b₀ fun b hb => ?_]
  · have hc : ∀ v, (y v).isLeft → x' v = b₀ v := fun v hvImpl => by simp [hb₀, hvImpl]
    have hx : ∀ v, (y v).isRight → b₀ v = x₀ v := fun v hvImpl => by
      simp [hb₀, Sum.not_isLeft.2 hvImpl]
    rw [if_pos hc, if_pos hx, hK' s subset_rfl, prod_sum_eq_prod_toLeft_mul_prod_toRight,
      eq_univ_of_forall fun j => mem_toRight.2 (htsImpl (by simp))]
    simp only [fun p => hk (.inl p) a a b₀ x' (fun _ _ => rfl) fun v hvImpl => by simp [hb₀, hvImpl],
      fun j => hk (.inr j) a₀ a x' x' (fun u hu => by simp at hu) fun _ _ => rfl]
    ring
  beta_reduce
  split_ifs with h₁ h₂ <;> try simp only [mul_zero, zero_mul]
  refine absurd (funext fun v => ?_) hb
  rw [hb₀]; split_ifs with hl
  exacts [(h₂ v hl).symm, h₁ v (by simpa using hl)]

theorem polynomialDistinct_5 (F : TensorValuation P₀) (p₀ : P₀) {R : (∀ v, X' v) → ℚ} {y' : V' → P₀} {T : FamImpl B Z W V X}
    {y : V → P₀ ⊕ J} (h : ZXCondition (FamImpl.famInProof_6 B R) (Sum.inl ∘ y') T y) (h0 : R ≠ 0) :
    ∃ u θ φ, InrCondition y φ ∧ isLeftInProof_2 y φ (T.fderivEqMul u θ) ≠ 0 ∧
      F.val (labelledTensor R y') ≤ F.val (labelledTensor (isLeftInProof_2 y φ (T.fderivEqMul u θ)) (toLexIdentity p₀ y)) := by
  obtain ⟨f, κ, c, K, hK, hR⟩ := h.resolve_left (famIff.2 h0)
  have hR' := congrFun (congrFun hR 1) 1
  simp only [FamImpl.famInProof_6, kerRange, famZEqFam] at hR'
  subst hR'
  obtain ⟨a₀, ha⟩ := Function.ne_iff.1 h0
  obtain ⟨x₀, -⟩ := exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨φ, K', hφ, hK', hKInclusion⟩ := locEqDetIdentity p₀ hK a₀ x₀
  rw [hKInclusion] at h0 ⊢
  exact ⟨_, _, φ, hφ, fun h => h0 (by rw [h, valueEqZero_179]), polynomialBound_3 F hK' _⟩

theorem elimEqSingleIdentity {unitGt : V' → P₀} {y : V → P₀ ⊕ J} {φ : J → (∀ p, setoidMembership X' X p) → ℚ}
    (hφ : InrCondition (Sum.elim (Sum.inl ∘ unitGt) y) φ) (a₀ : ∀ v, X' v) (U : (∀ v, X' v) → ℚ)
    (S : (∀ v, X v) → ℚ) : isLeftInProof_2 (Sum.elim (Sum.inl ∘ unitGt) y) φ (singleIdentity_2 U S) =
      singleIdentity_2 U (isLeftInProof_2 y (fun j x => φ j (linearIndependentIdentity a₀ x)) S) := by
  funext x
  simp only [isLeftInProof_2, singleIdentity_2]
  rw [sumIdentity_168, Fintype.sum_eq_single (fun v => x (.inl v)) fun a ha => ?_, mul_sum]
  · refine sum_congr rfl fun b _ => ?_
    have hφ' : ∀ j, φ j (linearIndependentIdentity (fun v => x (.inl v)) b) = φ j (linearIndependentIdentity a₀ b) := fun j =>
      hφ j _ _ fun | .inl _, hp => by simp at hp | .inr _, _ => rfl
    split_ifs with h₁ h₂ h₂
    · simp only [inlIdentity_19, inrIdentity_9, hφ']; ring
    · exact (h₂ fun v => h₁ (.inr v)).elim
    · exact (h₁ fun | .inl _, _ => rfl | .inr v, hp => h₂ v hp).elim
    · simp
  · exact sum_eq_zero fun b _ => if_neg fun h => ha (funext fun v => h (.inl v) rfl)

theorem polynomialIdentity_29 (F : TensorValuation P) {S : (∀ v, X v) → ℚ} {T : (∀ v, X' v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0)
    (y : V → P) (y' : V' → P) :
    F.val (labelledTensor (singleIdentity_2 S T) (Sum.elim y y')) = F.val (labelledTensor S y) + F.val (labelledTensor T y') := by
  exact F.inlIdentity_21 (W := setoidMembership X X') S T hS hT (fun _ => .refl _) (fun _ => .refl _) (Sum.elim y y')

theorem zXConditionDistinct (F : TensorValuation P₀) (p₀ : P₀) {E : Type} {Y : E → Type} [Fintype E] [DecidableEq E]
    [∀ v, Fintype (Y v)] {R : (∀ v, Y v) → ℚ} {yR : E → P₀} {U : (∀ v, X' v) → ℚ} {unitGt : V' → P₀}
    {T : FamImpl B Z W V X} {y : V → P₀ ⊕ J}
    (h : ZXCondition (FamImpl.famInProof_6 B R) (Sum.inl ∘ yR) (famInProof_8 (FamImpl.famInProof_6 B U) T) (Sum.elim (Sum.inl ∘ unitGt) y))
    (h0 : R ≠ 0) :
    ∃ R' : (∀ v, X v) → ℚ, R' ≠ 0 ∧ ZXCondition (FamImpl.famInProof_6 B R') (Sum.inl ∘ toLexIdentity p₀ y) T y ∧
      F.val (labelledTensor R yR) ≤ F.val (labelledTensor U unitGt) + F.val (labelledTensor R' (toLexIdentity p₀ y)) := by
  have h1 := h.trans (ZXCondition.zXConditionY (T := fun z w => singleIdentity_2 U (T z w)) (Equiv.punitProd Z) Prod.snd
    (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)
  obtain ⟨z, w, x, hx⟩ := iffNeIffZeroApply.1 (h1.lamNeZero (famIff.2 h0))
  have hU : U ≠ 0 := fun hU => hx (by simp [singleIdentity_2, hU])
  obtain ⟨u, θ, φ, hφ, hE, hle⟩ := polynomialDistinct_5 F p₀ h1 h0
  have hc : FamImpl.fderivEqMul (fun z w => singleIdentity_2 U (T z w)) u θ = singleIdentity_2 U (T.fderivEqMul u θ) := by
    funext x; simp only [FamImpl.fderivEqMul, singleIdentity_2, mul_sum, mul_left_comm]
  rw [hc, elimEqSingleIdentity hφ (fun v => x (.inl v))] at hE hle
  have hR : isLeftInProof_2 y (fun j x' => φ j (linearIndependentIdentity (fun v => x (.inl v)) x')) (T.fderivEqMul u θ) ≠ 0 :=
    fun h => hE (by rw [h]; funext; simp [singleIdentity_2])
  refine ⟨_, hR, (zXConditionFam_7 p₀ (fun j a b hab => hφ j _ _ fun
    | .inl _, _ => rfl | .inr v, hp => hab v hp) _).trans (ZXCondition.fderivEqMul u θ), ?_⟩
  rw [← polynomialIdentity_29 F hU hR]
  convert hle using 3
  ext (_ | _) <;> rfl

end ArithmeticProofFramework.FlatRealization.TensorFamilyValuation

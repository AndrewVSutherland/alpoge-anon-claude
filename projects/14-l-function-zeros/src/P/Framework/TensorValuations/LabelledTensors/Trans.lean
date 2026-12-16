module

public import P.Framework.TensorValuations.LabelledTensors.ComapSubmodule
public import P.Framework.TensorValuations.LabelledTensors.ProdCoeSortLoc

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TensorFamilyValuation
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' Z'' W'' V'' : Type} {X : V → Type} {X' : V' → Type} {X'' : V'' → Type}

def linearIndependentIdentity (a : ∀ v, X v) (b : ∀ v, X' v) : ∀ p, setoidMembership X X' p
  | .inl v => a v
  | .inr v => b v

@[simp] theorem inlIdentity_19 (a : ∀ v, X v) (b : ∀ v, X' v) (v : V) : linearIndependentIdentity a b (.inl v) = a v := rfl
@[simp] theorem inrIdentity_9 (a : ∀ v, X v) (b : ∀ v, X' v) (v : V') : linearIndependentIdentity a b (.inr v) = b v := rfl

def equivSumPiEquivProdPi (X : V → Type) (X' : V' → Type) : (∀ v, X v) × (∀ v, X' v) ≃ ∀ p, setoidMembership X X' p where
  toFun a := linearIndependentIdentity a.1 a.2
  invFun x := (fun v => x (.inl v), fun v => x (.inr v))
  left_inv _ := rfl
  right_inv x := by funext p; cases p <;> rfl

theorem sumIdentity_168 {R : Type} [AddCommMonoid R] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] (H : (∀ p, setoidMembership X X' p) → R) :
    ∑ x, H x = ∑ a, ∑ b, H (linearIndependentIdentity a b) := by
  rw [← (equivSumPiEquivProdPi X X').sum_comp, Fintype.sum_prod_type]; rfl

def singleIdentity_2 (S : (∀ v, X v) → ℚ) (T : (∀ v, X' v) → ℚ) (x : ∀ p, setoidMembership X X' p) : ℚ :=
  S (fun v => x (.inl v)) * T fun v => x (.inr v)

def famInProof_8 (S : FamImpl B Z W V X) (T : FamImpl B Z' W' V' X') : FamImpl B (Z × Z') (W × W') (V ⊕ V')
    (setoidMembership X X') :=
  fun z w => singleIdentity_2 (S (fun b => (z b).1) fun b => (w b).1) (T (fun b => (z b).2) fun b => (w b).2)

theorem iffNeIffZeroApply {T : FamImpl B Z W V X} : T ≠ 0 ↔ ∃ z w x, T z w x ≠ 0 := by
  simp only [ne_eq, funext_iff, Pi.zero_apply, not_forall]

theorem singleIdentityNeZero {S : (∀ v, X v) → ℚ} {T : (∀ v, X' v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) :
    singleIdentity_2 S T ≠ 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hS
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨linearIndependentIdentity a b, mul_ne_zero ha hb⟩

theorem famNeZero {S : FamImpl B Z W V X} {T : FamImpl B Z' W' V' X'} (hS : S ≠ 0) (hT : T ≠ 0) :
    famInProof_8 S T ≠ 0 := by
  obtain ⟨z, w, x, h⟩ := iffNeIffZeroApply.1 hS
  obtain ⟨z', w', x', h'⟩ := iffNeIffZeroApply.1 hT
  exact iffNeIffZeroApply.2 ⟨fun b => (z b, z' b), fun b => (w b, w' b), linearIndependentIdentity x x', mul_ne_zero h h'⟩

theorem famIff {T : (∀ v, X v) → ℚ} : FamImpl.famInProof_6 B T ≠ 0 ↔ T ≠ 0 := by
  exact ⟨fun h h0 => h (by subst h0; rfl),
    fun h h0 => h (congrFun (congrFun h0 fun _ => ()) fun _ => ())⟩

theorem valueEqZero_198 : FamImpl.famInProof_6 B (0 : (∀ v, X v) → ℚ) = 0 := rfl

variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype Z'] [Fintype Z'']

def famZ (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : FamImpl B Z W V X) :
    FamImpl B Z'' W' V X := fun z' w' x => open Classical in
  ∑ z : B → Z, if ∀ b, f b (z b) = z' b then
    (∏ b, c b (z b) (w' b)) * T z (fun b => κ b (z b) (w' b)) x else 0

omit [Fintype Z''] in
theorem famZ_2 (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (T : FamImpl B Z W V X) :
    (famZ f κ c T).MatrixTranslateIsSymmPhaseCases T := by
  exact ⟨f, κ, c, fun _ _ _ => rfl⟩

omit [Fintype Z''] in
theorem locIff {S : FamImpl B Z'' W' V X} {T : FamImpl B Z W V X} : S.MatrixTranslateIsSymmPhaseCases T ↔ ∃ f κ c, S =
    famZ f κ c T := by
  refine ⟨fun ⟨f, κ, c, h⟩ => ⟨f, κ, c, funext₃ h⟩, ?_⟩
  rintro ⟨f, κ, c, rfl⟩
  exact famZ_2 f κ c T

omit [Fintype Z''] in
theorem famZIdentity_2 (f' : B → Z' → Z'') (κ' : B → Z' → W'' → W') (c' : B → Z' → W'' → ℚ)
    (f : B → Z → Z')
    (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : FamImpl B Z W V X) :
    famZ f' κ' c' (famZ f κ c T) = famZ (fun b z => f' b (f b z))
      (fun b z w => κ b z (κ' b (f b z) w))
      (fun b z w => c' b (f b z) w * c b z (κ' b (f b z) w)) T := by
  funext kInProof_2 w'' x
  have e (p : Prop) [Decidable p] (g : (B → Z) → ℚ) :
      (if p then ∑ z, g z else 0) = ∑ z, if p then g z else 0 := by
    split_ifs <;> simp
  simp only [famZ, mul_sum, mul_ite, mul_zero, e]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_eq_single fun b => f b (z b)]
  · simp [prod_mul_distrib, mul_assoc]
  · simp only [ite_eq_right_iff]
    exact fun z' hz _ h => absurd (funext h).symm hz

omit [Fintype Z''] in
theorem famZEqProd (e : B → Z'' ≃ Z) (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (T : FamImpl B Z W V X) (z w x) :
    famZ (fun b => (e b).symm) κ c T z w x =
      (∏ b, c b (e b (z b)) (w b)) * T (fun b => e b (z b)) (fun b => κ b (e b (z b)) (w b)) x := by
  simp only [famZ]
  rw [Fintype.sum_eq_single fun b => e b (z b)]
  · simp
  · exact fun z₀ h => if_neg fun H => h (funext fun b => (e b).symm_apply_eq.1 (H b))

omit [Fintype Z''] in
theorem famZIdentity (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (S T : FamImpl B Z W V X) :
    famZ f κ c (S + T) = famZ f κ c S + famZ f κ c T := by
  funext z' w' x
  simp only [famZ, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun z _ => by split_ifs <;> ring

omit [Fintype Z''] in
theorem famZEqZero (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) :
    famZ f κ c (0 : FamImpl B Z W V X) = 0 := by
  funext z w x
  simp [famZ]

theorem famZEqFam (f : B → Z → Unit) (κ : B → Z → Unit → W) (c : B → Z → Unit → ℚ)
    (T : FamImpl B Z W V X) :
    famZ f κ c T = FamImpl.famInProof_6 B (T.fderivEqMul (fun b z => κ b z ()) fun b z => c b z ()) := by
  funext z' w' x
  simp only [famZ, FamImpl.famInProof_6, FamImpl.fderivEqMul]
  exact sum_congr rfl fun z _ => if_pos fun _ => trivial

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype V'] [DecidableEq V']
    [∀ v, Fintype (X' v)]

def kerRange (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : FamImpl B Z W V X) : FamImpl B Z W V'' X'' := fun z w =>
    detIdentity_4 K (T z w)

omit [Fintype Z''] in
theorem famZEqKerRange (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : FamImpl B Z W V X) :
    famZ f κ c (kerRange K T) = kerRange K (famZ f κ c T) := by
  funext z' w' a
  simp only [famZ, kerRange, detIdentity_4, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => by split_ifs <;> simp [mul_left_comm]

def ZXCondition (S : FamImpl B Z'' W' V'' X'') (y' : V'' → P) (T : FamImpl B Z W V X) (y : V → P) : Prop :=
  S = 0 ∨ ∃ (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (K : (∀ v, X'' v) → (∀ v, X v) → ℚ),
    Loc y' y K ∧ S = kerRange K (famZ f κ c T)

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem kerRangeEqZero (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) : kerRange K (0 : FamImpl B Z W V X) = 0 := by
  funext z w
  exact valueEqZero_179 K

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem kerRangeIdentity (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (S T : FamImpl B Z W V X) :
    kerRange K (S + T) = kerRange K S + kerRange K T := by
  funext z w
  exact detIdentityIdentity_2 K _ _

omit [Fintype Z''] in
theorem famEqFamZ {U : FamImpl B Z' W'' V'' X''} (f : B → Z → Z'') (κ : B → Z → W' → W)
    (c : B → Z → W' → ℚ)
    (T : FamImpl B Z W V X) : famInProof_8 U (famZ f κ c T) = famZ (fun b z => (z.1, f b z.2))
      (fun b z w => (w.1, κ b z.2 w.2)) (fun b z w => c b z.2 w.2) (famInProof_8 U T) := by
  funext zzImpl ww x
  simp only [famInProof_8, singleIdentity_2, famZ, mul_sum, mul_ite, mul_zero]
  rw [← (Equiv.arrowProdEquivProdArrow B (fun _ => Z') fun _ => Z).symm.sum_comp,
    Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_eq_single fun b => (zzImpl b).1]
  · congr 1
    · exact propext ⟨fun H b => Prod.ext rfl (H b), fun H b => congrArg Prod.snd (H b)⟩
    · exact mul_left_comm _ _ _
  · exact fun z₁ h => if_neg fun H => h (funext fun b => congrArg Prod.fst (H b))

open Classical in
theorem singleIdentityEqX (U : (∀ v, X' v) → ℚ) (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : (∀ v, X v) → ℚ) :
    singleIdentity_2 U (detIdentity_4 K T) = detIdentity_4 (fun (a : ∀ p, setoidMembership X' X'' p) (b : ∀ p, setoidMembership X' X p) =>
      (if (fun v => b (.inl v)) = fun v => a (.inl v) then 1 else 0) * K
        (fun v => a (.inr v)) fun v => b (.inr v))
      (singleIdentity_2 U T) := by
  funext a
  simp only [singleIdentity_2, detIdentity_4, mul_sum]
  rw [sumIdentity_168, sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_eq_single fun v => a (.inl v)]
  · simp only [inlIdentity_19, inrIdentity_9, eq_self_iff_true, if_true, one_mul]
    ring
  · exact fun a' h => mul_eq_zero_of_left (mul_eq_zero_of_left
      (if_neg fun H => h (funext fun v => congrFun H v)) _) _

namespace ZXCondition
variable {S : FamImpl B Z'' W'' V'' X''} {T : FamImpl B Z W V X} {U : FamImpl B Z' W' V' X'} {y'' : V'' → P}
    {y : V → P}
  {y' : V' → P}
omit [Fintype Z'']

theorem aevalIff : ZXCondition (0 : FamImpl B Z'' W'' V'' X'') y'' T y := by
  exact Or.inl rfl

theorem lamNeZero (h : ZXCondition S y'' T y) (h0 : S ≠ 0) : T ≠ 0 := by
  rintro rfl
  rcases h with h | ⟨f, κ, c, K, -, rfl⟩
  exacts [h0 h, h0 (by rw [famZEqZero, kerRangeEqZero])]

theorem trans (h : ZXCondition S y'' T y) (h' : ZXCondition T y U y') : ZXCondition S y'' U y' := by
  rcases h with rfl | ⟨f, κ, c, K, hK, rfl⟩
  · exact aevalIff
  obtain rfl | hT := eq_or_ne T 0
  · exact Or.inl (by rw [famZEqZero, kerRangeEqZero])
  obtain ⟨-, -, x₀, -⟩ := iffNeIffZeroApply.1 hT
  rcases h' with rfl | ⟨f', κ', c', K', hK', rfl⟩
  · exact absurd rfl hT
  exact Or.inr ⟨_, _, _, _, hK.comp hK' x₀, by
    rw [famZEqKerRange, famZIdentity_2]; exact funext₂ fun z w => detIdentityIdentity K K' _⟩

theorem zXConditionY_2 (e : B → Z'' ≃ Z) (κ : B → Z → W'' → W) (c : B → Z → W'' → ℚ) {K} (hK : Loc y'' y K)
    (h : ∀ z w x, S z w x = (∏ b, c b (e b (z b)) (w b)) *
      detIdentity_4 K (T (fun b => e b (z b)) fun b => κ b (e b (z b)) (w b)) x) : ZXCondition S y'' T y := by
  refine Or.inr ⟨fun b => (e b).symm, κ, c, K, hK, funext₃ fun z w x => ?_⟩
  simp only [h, kerRange, detIdentity_4, famZEqProd, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem zXConditionY (e : Z'' ≃ Z) (κ : W'' → W) {g : (∀ v, X'' v) → ∀ v, X v} (hg : ProdCoeSortCondition_2 y'' y g)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => κ (w b)) (g x)) : ZXCondition S y'' T y := by
  exact zXConditionY_2 (fun _ => e) (fun _ _ => κ) (fun _ _ _ => 1) (Loc.subst hg) fun z w x => by
    simp [h, detIdentity_4]

theorem zXConditionKerRange {K : (∀ v, X'' v) → (∀ v, X v) → ℚ} (hK : Loc y'' y K) : ZXCondition (kerRange K T) y'' T y :=
    by
  exact zXConditionY_2 (fun _ => Equiv.refl Z) (fun _ _ => id) (fun _ _ _ => 1) hK fun z w x => by
    simp [kerRange]

theorem zXCondition_6 {S : FamImpl B Z'' W'' V X} (h : S.MatrixTranslateIsSymmPhaseCases T) : ZXCondition S y T y := by
  obtain ⟨f, κ, c, rfl⟩ := locIff.1 h
  refine Or.inr ⟨f, κ, c, _, Loc.subst (g := id) fun v a a' H => H v rfl, funext₃ fun z w x => ?_⟩
  simp [kerRange, detIdentity_4]

theorem zXCondition_2 {Y : V → Type} {S : FamImpl B Z W V Y} (h : S.MeasureSubgroupEquivCondition T) : ZXCondition S y T y := by
  obtain ⟨L, hL⟩ := h
  exact zXConditionY_2 (fun _ => Equiv.refl Z) (fun _ _ => id) (fun _ _ _ => 1) (Loc.inlGtEqToX y L)
    fun z w x => by simp [hL, detIdentity_4, ArithmeticProofFramework.applyTensorMaps]

theorem zXConditionFam_5 {Y : V → Type} {S : (∀ v, Y v) → ℚ} {T : (∀ v, X v) → ℚ} (h : ArithmeticProofFramework.IsRationalTensorRestriction S T) :
    ZXCondition (FamImpl.famInProof_6 B S) y (FamImpl.famInProof_6 B T) y := by
  exact zXCondition_2 (h.imp fun A hA _ _ => hA)

theorem fderivEqMul (u : B → Z → W) (θ : B → Z → ℚ) : ZXCondition (FamImpl.famInProof_6 B (T.fderivEqMul u θ)) y T y := by
  have := zXCondition_6 (y := y) (famZ_2 (fun _ _ => ()) (fun b z (_ : Unit) => u b z)
    (fun b z (_ : Unit) => θ b z) T)
  rwa [famZEqFam] at this

theorem sEqZXCondition {T' : FamImpl B Z W V X} (h : ZXCondition S y'' (T + T') y) :
    ∃ R R', S = R + R' ∧ ZXCondition R y'' T y ∧ ZXCondition R' y'' T' y := by
  rcases h with rfl | ⟨f, κ, c, K, hK, rfl⟩
  · exact ⟨0, 0, (add_zero 0).symm, aevalIff, aevalIff⟩
  exact ⟨_, _, by rw [famZIdentity, kerRangeIdentity], Or.inr ⟨f, κ, c, K, hK, rfl⟩,
    Or.inr ⟨f, κ, c, K, hK, rfl⟩⟩

theorem mulEqSupport_2 {ι : Type} (s : Finset ι) {T : ι → FamImpl B Z W V X}
    (h : ZXCondition S y'' (∑ i ∈ s, T i) y) :
    ∃ R : ι → FamImpl B Z'' W'' V'' X'', S = ∑ i ∈ s, R i ∧ ∀ i, ZXCondition (R i) y'' (T i) y := by
  classical
  rcases h with rfl | ⟨f, κ, c, K, hK, rfl⟩
  · exact ⟨0, by simp, fun _ => aevalIff⟩
  refine ⟨fun i => kerRange K (famZ f κ c (T i)), ?_, fun i => Or.inr ⟨f, κ, c, K, hK, rfl⟩⟩
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, famZEqZero, kerRangeEqZero]
  | @insert a s ha ih => rw [sum_insert ha, sum_insert ha, famZIdentity, kerRangeIdentity, ih]

theorem zXConditionFam_2 (h : ZXCondition S y'' T y) : ZXCondition (famInProof_8 U S) (Sum.elim y' y'') (famInProof_8 U T)
    (Sum.elim y' y) := by
  rcases h with rfl | ⟨f, κ, c, K, hK, rfl⟩
  · exact Or.inl (by funext z w x; simp [famInProof_8, singleIdentity_2])
  rw [show famInProof_8 U (kerRange K (famZ f κ c T)) = kerRange _ (famInProof_8 U (famZ f κ c T)) from
    funext₂ fun z w => singleIdentityEqX _ K _, famEqFamZ]
  exact Or.inr ⟨_, _, _, _, ((Loc.subst (g := id) fun v a a' H => H v rfl).locGt_6
    (fun v a a' H => H (.inl v) rfl) (fun v a a' H => H (.inl v) rfl)).mul
    (hK.locGt_6 (fun v a a' H => H (.inr v) rfl) fun v a a' H => H (.inr v) rfl), rfl⟩

theorem zXConditionFam_6 : ZXCondition (famInProof_8 T U) (Sum.elim y y') (famInProof_8 U T) (Sum.elim y' y) := by
  exact zXConditionY (Equiv.prodComm _ _) Prod.swap
    (g := fun x => linearIndependentIdentity (fun v => x (.inr v)) fun v => x (.inl v))
    (by rintro (v | v) a a' H; exacts [H (.inr v) rfl, H (.inl v) rfl]) fun _ _ _ => mul_comm _ _

theorem zXConditionFam [Fintype W'] (h : ZXCondition S y'' T y) [Fintype Z''] [Fintype V''] [DecidableEq V'']
    [∀ v, Fintype (X'' v)] : ZXCondition (famInProof_8 S U) (Sum.elim y'' y') (famInProof_8 T U) (Sum.elim y y') := by
  exact ZXCondition.trans zXConditionFam_6 (ZXCondition.trans (zXConditionFam_2 h) zXConditionFam_6)

end ZXCondition

end ArithmeticProofFramework.FlatRealization.TensorFamilyValuation

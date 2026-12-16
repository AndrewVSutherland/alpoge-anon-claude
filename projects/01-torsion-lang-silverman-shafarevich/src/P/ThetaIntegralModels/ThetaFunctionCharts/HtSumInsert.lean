module
public import P.ThetaIntegralModels.ThetaFunctionCharts.InjectiveInjectiveAlgebraMapMinor
public import P.ThetaIntegralModels.ThetaFunctionCharts.SubalgebraOpens

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic.MatrixConditionSubmonoidSingleData

def OpensInrCondition (m : ℕ) (F : subalgebraOpens_11 g) : Prop :=
  ∀ x x' : opensInProof_3 g, (∀ t, t ≠ .inr none → x.1 t = x'.1 t) →
    x'.1 (.inr none) ^ m * F.1 x = x.1 (.inr none) ^ m * F.1 x'

theorem OpensInrCondition.add {m : ℕ} {F G : subalgebraOpens_11 g} (hF : OpensInrCondition m F)
    (hG : OpensInrCondition m G) : OpensInrCondition m (F + G) := fun x x' h => by
  show _ * (F.1 x + G.1 x) = _ * (F.1 x' + G.1 x')
  rw [mul_add, mul_add, hF x x' h, hG x x' h]

theorem OpensInrCondition.mul {m n : ℕ} {F G : subalgebraOpens_11 g} (hF : OpensInrCondition m F)
    (hG : OpensInrCondition n G) : OpensInrCondition (m + n) (F * G) := fun x x' h => by
  show _ * (F.1 x * G.1 x) = _ * (F.1 x' * G.1 x')
  linear_combination (x'.1 (.inr none) ^ n * G.1 x) * hF x x' h + (x.1 (.inr none) ^ m * F.1 x') * hG x x' h

theorem subalgebraOpens_30 (m : ℕ) : OpensInrCondition m (0 : subalgebraOpens_11 g) := fun x x' _ => by
  show _ * 0 = _ * 0
  simp

theorem subalgebraOpens_35 (F : subalgebraOpens g) : OpensInrCondition 0 (subalgebraOpens_12 g F) := by
  intro x x' h
  have e : (⟨fun s => x.1 (.inl s), x.2⟩ : opensInProof g) = ⟨fun s => x'.1 (.inl s), x'.2⟩ :=
    Subtype.ext (funext fun s => h (.inl s) (by simp))
  show _ * F.1 ⟨fun s => x.1 (.inl s), x.2⟩ = _ * F.1 ⟨fun s => x'.1 (.inl s), x'.2⟩
  rw [e, pow_zero, pow_zero]

theorem subalgebraOpens_34 (M : ℕ) (c : CharZeroDerivationRankGermData g M) :
    OpensInrCondition 1 (subalgebraOpens_2 (g := g) M c) := by
  intro x x' h
  have e1 : (fun t => x.1 (.inl t)) = fun t => x'.1 (.inl t) := funext fun t => h _ (by simp)
  have e2 : (fun j => x.1 (.inr (some j))) = fun j => x'.1 (.inr (some j)) := funext fun j => h _ (by simp)
  show x'.1 (.inr none) ^ 1 * (x.1 (.inr none) * prodCexp 0 M (matrixInProof_68 fun t => x.1 (.inl t))
      ((1 : ℂ) • fun j => x.1 (.inr (some j))) c) = x.1 (.inr none) ^ 1 * (x'.1 (.inr none) *
      prodCexp 0 M (matrixInProof_68 fun t => x'.1 (.inl t)) ((1 : ℂ) • fun j => x'.1 (.inr (some j))) c)
  rw [e1, e2]
  ring

theorem cardMembership_22 {ι : Type} (s : Finset ι) (f : ι → subalgebraOpens_11 g)
    (hf : ∀ i, OpensInrCondition 1 (f i)) : OpensInrCondition s.card (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using subalgebraOpens_35 (g := g) 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
    exact (hf a).mul ih

abbrev subfieldInProof_86 (g : ℕ) : Subfield (SubalgebraOpensCarrier g) := (fractionRingSubalgebraOpens g).fieldRange

theorem algebraMapIdentity_291 (F : subalgebraOpens g) :
    fractionRingSubalgebraOpens g (algebraMap (subalgebraOpens g) (FractionRing (subalgebraOpens g)) F) = subalgebraOpens_7 g F :=
  IsFractionRing.lift_algebraMap (g := (subalgebraOpens_7 g).toRingHom) injectiveSubalgebraOpens F

theorem algebraMapIdentity_198 (F : subalgebraOpens g) :
    algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g) (subalgebraOpens_12 g F) = subalgebraOpens_7 g F := rfl

theorem subfieldMembership_5 (F : subalgebraOpens g) : subalgebraOpens_7 g F ∈ subfieldInProof_86 g :=
  ⟨_, algebraMapIdentity_291 F⟩

theorem valueNeZero_328 {F : subalgebraOpens g} (hF : F ≠ 0) : subalgebraOpens_7 g F ≠ 0 := fun h =>
  hF (injectiveSubalgebraOpens (h.trans (map_zero (subalgebraOpens_7 g)).symm))

theorem bNeMul_3 {r : SubalgebraOpensCarrier g} (hr : r ∈ subfieldInProof_86 g) :
    ∃ a b : subalgebraOpens g, b ≠ 0 ∧ r * subalgebraOpens_7 g b = subalgebraOpens_7 g a := by
  obtain ⟨z, rfl⟩ := hr
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := subalgebraOpens g) z
  refine ⟨a, b, nonZeroDivisors.ne_zero hb, ?_⟩
  rw [map_div₀, algebraMapIdentity_291, algebraMapIdentity_291,
    div_mul_cancel₀ (subalgebraOpens_7 g a) (valueNeZero_328 (nonZeroDivisors.ne_zero hb))]

def SubalgebraOpensAlgebraMapCondition_2 (x : SubalgebraOpensCarrier g) : Prop :=
  ∃ F t : subalgebraOpens_11 g, subalgebraOpens_23 g t ≠ 0 ∧
    x * algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g) t = algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g) F

def subringInProof_207 (g : ℕ) : Subring (SubalgebraOpensCarrier g) where
  carrier := {x | SubalgebraOpensAlgebraMapCondition_2 x}
  mul_mem' := by
    rintro x x' ⟨F, t, ht, h⟩ ⟨F', t', ht', h'⟩
    refine ⟨F * F', t * t', by rw [map_mul]; exact mul_ne_zero ht ht', ?_⟩
    rw [map_mul, map_mul, ← h, ← h']
    ring
  one_mem' := ⟨1, 1, by rw [map_one]; exact one_ne_zero, by simp⟩
  add_mem' := by
    rintro x x' ⟨F, t, ht, h⟩ ⟨F', t', ht', h'⟩
    refine ⟨F * t' + F' * t, t * t', by rw [map_mul]; exact mul_ne_zero ht ht', ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, ← h, ← h']
    ring
  zero_mem' := ⟨0, 1, by rw [map_one]; exact one_ne_zero, by simp⟩
  neg_mem' := by
    rintro x ⟨F, t, ht, h⟩
    exact ⟨-F, t, ht, by rw [map_neg, ← h]; ring⟩

open Classical in
def subalgebraOpens_32 (x : SubalgebraOpensCarrier g) : SubalgebraOpensCarrier g :=
  if h : SubalgebraOpensAlgebraMapCondition_2 x then
    subalgebraOpens_7 g (subalgebraOpens_23 g h.choose) / subalgebraOpens_7 g (subalgebraOpens_23 g h.choose_spec.choose)
  else 0

theorem divEqDivIffHtEq {x : SubalgebraOpensCarrier g} {F t F' t' : subalgebraOpens_11 g} (ht : subalgebraOpens_23 g t ≠ 0)
    (ht' : subalgebraOpens_23 g t' ≠ 0)
    (h : x * algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g) t = algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g) F)
    (h' : x * algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g) t' = algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g) F') :
    subalgebraOpens_7 g (subalgebraOpens_23 g F) / subalgebraOpens_7 g (subalgebraOpens_23 g t) =
      subalgebraOpens_7 g (subalgebraOpens_23 g F') / subalgebraOpens_7 g (subalgebraOpens_23 g t') := by
  rw [div_eq_div_iff (valueNeZero_328 (g := g) ht) (valueNeZero_328 (g := g) ht')]
  have key : F * t' = F' * t := by
    apply IsFractionRing.injective (subalgebraOpens_11 g) (SubalgebraOpensCarrier g)
    rw [map_mul, map_mul, ← h, ← h']
    ring
  simpa only [map_mul] using congrArg (fun u => subalgebraOpens_7 g (subalgebraOpens_23 g u)) key

theorem diteEqLeftEq_8 {x : SubalgebraOpensCarrier g} {F t : subalgebraOpens_11 g} (ht : subalgebraOpens_23 g t ≠ 0)
    (h : x * algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g) t = algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g) F) :
    subalgebraOpens_32 x = subalgebraOpens_7 g (subalgebraOpens_23 g F) / subalgebraOpens_7 g (subalgebraOpens_23 g t) := by
  have hx : SubalgebraOpensAlgebraMapCondition_2 x := ⟨F, t, ht, h⟩
  rw [subalgebraOpens_32, dite_eq_left hx]
  exact divEqDivIffHtEq hx.choose_spec.choose_spec.1 ht hx.choose_spec.choose_spec.2 h

theorem algebraMapMemSubring_4 (F : subalgebraOpens_11 g) : algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g) F ∈ subringInProof_207 g :=
  ⟨F, 1, by rw [map_one]; exact one_ne_zero, by simp⟩

theorem algebraMapIdentity_249 (F : subalgebraOpens_11 g) :
    subalgebraOpens_32 (algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g) F) = subalgebraOpens_7 g (subalgebraOpens_23 g F) := by
  rw [diteEqLeftEq_8 (F := F) (t := 1) (by rw [map_one]; exact one_ne_zero) (by rw [map_one, mul_one]), map_one,
    map_one, div_one]

theorem addIdentity_403 {x x' : SubalgebraOpensCarrier g} (hx : x ∈ subringInProof_207 g) (hx' : x' ∈ subringInProof_207 g) :
    subalgebraOpens_32 (x + x') = subalgebraOpens_32 x + subalgebraOpens_32 x' := by
  obtain ⟨F, t, ht, h⟩ := hx
  obtain ⟨F', t', ht', h'⟩ := hx'
  rw [diteEqLeftEq_8 ht h, diteEqLeftEq_8 ht' h', diteEqLeftEq_8 (F := F * t' + F' * t)
    (by rw [map_mul]; exact mul_ne_zero ht ht') (by rw [map_add, map_mul, map_mul, map_mul, ← h, ← h']; ring)]
  have h1 := valueNeZero_328 ht
  have h2 := valueNeZero_328 ht'
  simp only [map_add, map_mul]
  field_simp

theorem mulIdentity_648 {x x' : SubalgebraOpensCarrier g} (hx : x ∈ subringInProof_207 g) (hx' : x' ∈ subringInProof_207 g) :
    subalgebraOpens_32 (x * x') = subalgebraOpens_32 x * subalgebraOpens_32 x' := by
  obtain ⟨F, t, ht, h⟩ := hx
  obtain ⟨F', t', ht', h'⟩ := hx'
  rw [diteEqLeftEq_8 ht h, diteEqLeftEq_8 ht' h', diteEqLeftEq_8 (F := F * F') (by rw [map_mul]; exact mul_ne_zero ht ht')
    (by rw [map_mul, map_mul, ← h, ← h']; ring), map_mul, map_mul, map_mul, map_mul, mul_div_mul_comm]

theorem sumIdentity_379 {ι : Type} (s : Finset ι) (f : ι → SubalgebraOpensCarrier g) (hf : ∀ i ∈ s, f i ∈ subringInProof_207 g) :
    subalgebraOpens_32 (∑ i ∈ s, f i) = ∑ i ∈ s, subalgebraOpens_32 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using algebraMapIdentity_249 (g := g) 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, addIdentity_403 (hf a (Finset.mem_insert_self a s))
      (sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)), ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem subringEqR {r : SubalgebraOpensCarrier g} (hr : r ∈ subfieldInProof_86 g) :
    r ∈ subringInProof_207 g ∧ subalgebraOpens_32 r = r := by
  obtain ⟨a, b, hb, hab⟩ := bNeMul_3 hr
  have hb' : subalgebraOpens_23 g (subalgebraOpens_12 g b) ≠ 0 := by rwa [subalgebraOpensEqF]
  refine ⟨⟨subalgebraOpens_12 g a, subalgebraOpens_12 g b, hb', hab⟩, ?_⟩
  rw [diteEqLeftEq_8 (F := subalgebraOpens_12 g a) hb' hab, subalgebraOpensEqF, subalgebraOpensEqF, ← hab,
    mul_div_cancel_right₀ r (valueNeZero_328 hb)]

theorem subringMembership_67 (j : Fin g) {x : SubalgebraOpensCarrier g} (hx : x ∈ subringInProof_207 g) :
    derivationInProof_9 j x ∈ subringInProof_207 g := by
  obtain ⟨F, t, ht, h⟩ := hx
  refine ⟨t * derivationSubalgebraOpens j F - F * derivationSubalgebraOpens j t, t * t, by rw [map_mul]; exact mul_ne_zero ht ht, ?_⟩
  have hd := congrArg (derivationInProof_9 j) h
  simp only [Derivation.leibniz, algebraMapIdentity_59, smul_eq_mul] at hd
  rw [map_sub, map_mul, map_mul, map_mul, ← h]
  linear_combination (algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g) t) * hd

theorem detMemS_3 {K : Type} [Field K] (S : Subfield K) {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n K) (hA : ∀ i j, A i j ∈ S) : A.det ∈ S := by
  rw [Matrix.det_apply]
  exact sum_mem fun σ _ => by rw [Units.smul_def]; exact zsmul_mem (prod_mem fun i _ => hA _ _) _

def foldrInProof_6 (l : List (Fin g)) (x : SubalgebraOpensCarrier g) : SubalgebraOpensCarrier g :=
  l.foldr (fun j h => derivationInProof_9 j h) x

theorem foldrIdentity_24 (l : List (Fin g)) (j : Fin g) (x : SubalgebraOpensCarrier g) :
    foldrInProof_6 (l ++ [j]) x = foldrInProof_6 l (derivationInProof_9 j x) := by
  simp [foldrInProof_6, List.foldr_append]

theorem foldrIdentity_23 (l : List (Fin g)) (x x' : SubalgebraOpensCarrier g) :
    foldrInProof_6 l (x + x') = foldrInProof_6 l x + foldrInProof_6 l x' := by
  induction l with
  | nil => rfl
  | cons j l ih => exact (congrArg (derivationInProof_9 j) ih).trans (map_add _ _ _)

theorem foldrEqAlgebraMap (l : List (Fin g)) (F : subalgebraOpens_11 g) :
    foldrInProof_6 l (algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g) F) =
      algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g) (l.foldr (fun j G => derivationSubalgebraOpens j G) F) := by
  induction l with
  | nil => rfl
  | cons j l ih => exact (congrArg (derivationInProof_9 j) ih).trans (algebraMapIdentity_59 _ _)

theorem foldrMemSubring (l : List (Fin g)) {x : SubalgebraOpensCarrier g} (hx : x ∈ subringInProof_207 g) :
    foldrInProof_6 l x ∈ subringInProof_207 g := by
  induction l with
  | nil => exact hx
  | cons j l ih => exact subringMembership_67 j ih

theorem foldrEqZero_3 {a h : SubalgebraOpensCarrier g} (ha : a ∈ subringInProof_207 g) (hh : h ∈ subringInProof_207 g)
    (hJImpl : ∀ l, subalgebraOpens_32 (foldrInProof_6 l h) = 0) (l : List (Fin g)) : subalgebraOpens_32 (foldrInProof_6 l (a * h)) = 0 := by
  induction l using List.reverseRecOn generalizing a h with
  | nil => exact (mulIdentity_648 ha hh).trans (by rw [show subalgebraOpens_32 h = 0 from hJImpl [], mul_zero])
  | append_singleton l j ih =>
    have hDenLeH := subringMembership_67 j hh
    have hda := subringMembership_67 j ha
    rw [foldrIdentity_24, Derivation.leibniz, smul_eq_mul, smul_eq_mul, foldrIdentity_23,
      addIdentity_403 (foldrMemSubring l (mul_mem ha hDenLeH)) (foldrMemSubring l (mul_mem hh hda)),
      ih ha hDenLeH (fun l' => by rw [← foldrIdentity_24]; exact hJImpl _), mul_comm h, ih hda hh hJImpl, add_zero]

theorem sumEqZero_25 {A L ι Λ : Type} [CommRing A] [IsDomain A] [Field L] [Algebra A L]
    (hA : Function.Injective (algebraMap A L)) [DecidableEq ι] (s : Finset ι) (w : ι → Λ → A) (c : ι → L)
    (hc : ∃ i ∈ s, c i ≠ 0) (h : ∀ p, ∑ i ∈ s, c i * algebraMap A L (w i p) = 0) :
    ∃ b : ι → A, (∃ i ∈ s, b i ≠ 0) ∧ ∀ p, ∑ i ∈ s, b i * w i p = 0 := by
  induction s using Finset.induction_on generalizing w c with
  | empty => simp at hc
  | insert j s hj ih =>
    have hNeInProof : ∀ i ∈ s, i ≠ j := fun i hi => ne_of_mem_of_not_mem hi hj
    by_cases hw : ∀ p, w j p = 0
    · refine ⟨Pi.single j 1, ⟨j, Finset.mem_insert_self j s, by simp⟩, fun p => ?_⟩
      rw [Finset.sum_insert hj, hw p, mul_zero, zero_add]
      exact Finset.sum_eq_zero fun i hi => by rw [Pi.single_eq_of_ne (hNeInProof i hi), zero_mul]
    push Not at hw
    obtain ⟨p₀, ha⟩ := hw
    by_cases hcs : ∃ i ∈ s, c i ≠ 0
    · obtain ⟨b', ⟨i₀, hi₀, hb'⟩, hrel⟩ := ih (fun i p => w j p₀ * w i p - w j p * w i p₀) c hcs fun p => by
        have e1 := h p
        have e0 := h p₀
        rw [Finset.sum_insert hj] at e1 e0
        simp only [map_sub, map_mul, mul_sub, Finset.sum_sub_distrib, mul_left_comm (c _), ← Finset.mul_sum]
        linear_combination (algebraMap A L (w j p₀)) * e1 - (algebraMap A L (w j p)) * e0
      refine ⟨fun i => if i = j then -∑ k ∈ s, b' k * w k p₀ else w j p₀ * b' i,
        ⟨i₀, Finset.mem_insert_of_mem hi₀, by simp only [ite_eq_right (hNeInProof i₀ hi₀)]; exact mul_ne_zero ha hb'⟩, fun p => ?_⟩
      have e := hrel p
      simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm (b' _), ← Finset.mul_sum] at e
      have s3Impl : ∑ i ∈ s, (if i = j then -∑ k ∈ s, b' k * w k p₀ else w j p₀ * b' i) * w i p =
          w j p₀ * ∑ i ∈ s, b' i * w i p := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_right (hNeInProof i hi), mul_assoc]
      dsimp only
      rw [Finset.sum_insert hj, ite_eq_left rfl, s3Impl]
      linear_combination e
    · push Not at hcs
      obtain ⟨i, hi, hci⟩ := hc
      obtain rfl : i = j := (Finset.mem_insert.1 hi).resolve_right fun h' => hci (hcs i h')
      have e0 := h p₀
      rw [Finset.sum_insert hj, Finset.sum_eq_zero fun k hk => by rw [hcs k hk, zero_mul], add_zero] at e0
      exact absurd e0 (mul_ne_zero hci fun h0 => ha (hA (h0.trans (map_zero _).symm)))


end Arithmetic.AbelianHeights

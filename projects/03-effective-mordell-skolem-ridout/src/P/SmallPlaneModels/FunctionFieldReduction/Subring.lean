module
public import P.SmallPlaneModels.FunctionFieldReduction.GenusIdentityEqTopIff

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open AlgebraicFunctionFields.V FunctionFieldDifferentials IntermediateField Module Polynomial

variable {k L cardFactorial FrameCondition : Type} [Field k] [Field L] [Algebra k L] [Field cardFactorial] [Field FrameCondition] [Algebra cardFactorial FrameCondition]

section Construction

variable {A : Subring L} (ρ : A →+* FrameCondition)

def subringInProof_334 : Subring L where
  carrier := {f | ∃ b : A, ρ b ≠ 0 ∧ f * b ∈ A}
  mul_mem' := by
    rintro f g ⟨b, hb, hfb⟩ ⟨c, hc, hgcImpl⟩
    refine ⟨b * c, by rw [map_mul]; exact mul_ne_zero hb hc, ?_⟩
    have e : f * g * ((b * c : A) : L) = (f * b) * (g * c) := by push_cast; ring
    rw [e]
    exact mul_mem hfb hgcImpl
  one_mem' := ⟨1, by simp, by simp⟩
  add_mem' := by
    rintro f g ⟨b, hb, hfb⟩ ⟨c, hc, hgcImpl⟩
    refine ⟨b * c, by rw [map_mul]; exact mul_ne_zero hb hc, ?_⟩
    have e : (f + g) * ((b * c : A) : L) = (f * b) * c + (g * c) * b := by push_cast; ring
    rw [e]
    exact add_mem (mul_mem hfb c.2) (mul_mem hgcImpl b.2)
  zero_mem' := ⟨1, by simp, by simp⟩
  neg_mem' := by
    rintro f ⟨b, hb, hfb⟩
    exact ⟨b, hb, by rw [neg_mul]; exact neg_mem hfb⟩

theorem subringIffMul_3 {f : L} : f ∈ subringInProof_334 ρ ↔ ∃ b : A, ρ b ≠ 0 ∧ f * b ∈ A :=
  Iff.rfl

def frameCondition_5 (f : subringInProof_334 ρ) : FrameCondition :=
  ρ ⟨f * (subringIffMul_3 ρ |>.1 f.2).choose, (subringIffMul_3 ρ |>.1 f.2).choose_spec.2⟩ /
    ρ (subringIffMul_3 ρ |>.1 f.2).choose

theorem mulIdentity_1521 (f : subringInProof_334 ρ) (b : A) (hb : ρ b ≠ 0) (h : (f : L) * b ∈ A) :
    frameCondition_5 ρ f = ρ ⟨f * b, h⟩ / ρ b := by
  obtain ⟨hb₀, h₀⟩ := (subringIffMul_3 ρ |>.1 f.2).choose_spec
  set b₀ := (subringIffMul_3 ρ |>.1 f.2).choose
  have e : (⟨f * b₀, h₀⟩ : A) * b = ⟨f * b, h⟩ * b₀ := Subtype.ext (by push_cast; ring)
  have e' := congrArg ρ e
  rw [map_mul, map_mul] at e'
  rw [frameCondition_5, div_eq_div_iff hb₀ hb, e']

def subringInProof_481 : subringInProof_334 ρ →+* FrameCondition where
  toFun := frameCondition_5 ρ
  map_one' := by
    rw [mulIdentity_1521 ρ 1 1 (by simp) (by simp)]
    have e : (⟨((1 : subringInProof_334 ρ) : L) * ((1 : A) : L), by simp⟩ : A) = 1 := Subtype.ext (by simp)
    rw [e, map_one, div_one]
  map_mul' := by
    intro f g
    obtain ⟨b, hb, hfb⟩ := (subringIffMul_3 ρ).1 f.2
    obtain ⟨c, hc, hgcImpl⟩ := (subringIffMul_3 ρ).1 g.2
    have hbc : ρ (b * c) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hc
    have e : ((f * g : subringInProof_334 ρ) : L) * ((b * c : A) : L) = (f * b) * (g * c) := by
      push_cast; ring
    have hm : ((f * g : subringInProof_334 ρ) : L) * ((b * c : A) : L) ∈ A := e ▸ mul_mem hfb hgcImpl
    rw [mulIdentity_1521 ρ _ _ hbc hm, mulIdentity_1521 ρ f b hb hfb, mulIdentity_1521 ρ g c hc hgcImpl,
      show (⟨_, hm⟩ : A) = ⟨_, hfb⟩ * ⟨_, hgcImpl⟩ from Subtype.ext e, map_mul, map_mul, mul_div_mul_comm]
  map_zero' := by
    rw [mulIdentity_1521 ρ 0 1 (by simp) (by simp)]
    have e : (⟨((0 : subringInProof_334 ρ) : L) * ((1 : A) : L), by simp⟩ : A) = 0 := Subtype.ext (by simp)
    rw [e, map_zero, zero_div]
  map_add' := by
    intro f g
    obtain ⟨b, hb, hfb⟩ := (subringIffMul_3 ρ).1 f.2
    obtain ⟨c, hc, hgcImpl⟩ := (subringIffMul_3 ρ).1 g.2
    have hbc : ρ (b * c) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hc
    have e : ((f + g : subringInProof_334 ρ) : L) * ((b * c : A) : L) = (f * b) * c + b * (g * c) := by
      push_cast; ring
    have hm : ((f + g : subringInProof_334 ρ) : L) * ((b * c : A) : L) ∈ A :=
      e ▸ add_mem (mul_mem hfb c.2) (mul_mem b.2 hgcImpl)
    rw [mulIdentity_1521 ρ _ _ hbc hm, mulIdentity_1521 ρ f b hb hfb, mulIdentity_1521 ρ g c hc hgcImpl,
      show (⟨_, hm⟩ : A) = ⟨_, hfb⟩ * c + b * ⟨_, hgcImpl⟩ from Subtype.ext e, map_add, map_mul, map_mul,
      map_mul, div_add_div _ _ hb hc]

end Construction

theorem existsCardFactorial_2 (V : ValuationSubring k) (r : V →+* cardFactorial) (hr : Function.Surjective r)
    (hr₀ : ∀ a : V, r a = 0 ↔ V.valuation (a : k) < 1) (A : Subring L) (ρ : A →+* FrameCondition)
    (hAlgebraMapMemA : ∀ a : V, algebraMap k L a ∈ A) (hρ : ∀ a : V, ρ ⟨algebraMap k L a, hAlgebraMapMemA a⟩ = algebraMap cardFactorial FrameCondition (r a))
    (hL : ∀ f : L, f ≠ 0 → ∃ (c : k) (a b : A), ρ a ≠ 0 ∧ ρ b ≠ 0 ∧ f = algebraMap k L c * a / b)
    (hLbImpl : ∀ g : FrameCondition, ∃ a b : A, ρ b ≠ 0 ∧ g = ρ a / ρ b) :
    ∃ R : NumberFieldFinrankCondition k L cardFactorial FrameCondition, R.valuationSubringInProof_11 = V ∧ (∀ a : V, R.cardFactorial_5 a = r a) ∧
      ∀ a : A, (a : L) ∈ R.W ∧ R.existsPresheafStalk a = ρ a := by
  classical
  have mvPolynomialNeZero_2 : ∀ {b : A}, ρ b ≠ 0 → (b : L) ≠ 0 := fun {b} hb h => hb (by
    rw [show b = 0 from Subtype.ext h, map_zero])
  let W : ValuationSubring L :=
    { toSubring := subringInProof_334 ρ
      mem_or_inv_mem' := by
        intro f
        by_cases hf : f = 0
        · left
          rw [hf]
          exact (subringInProof_334 ρ).zero_mem
        obtain ⟨c, a, b, ha, hb, rfl⟩ := hL f hf
        have hc0 : c ≠ 0 := by rintro rfl; simp at hf
        rcases V.mem_or_inv_mem c with hc | hc
        · left
          refine ⟨b, hb, ?_⟩
          have e : algebraMap k L c * a / b * b = algebraMap k L ((⟨c, hc⟩ : V) : k) * a := by
            rw [div_mul_cancel₀ _ (mvPolynomialNeZero_2 hb)]
          rw [e]
          exact mul_mem (hAlgebraMapMemA _) a.2
        · right
          refine ⟨a, ha, ?_⟩
          have e : (algebraMap k L c * a / b)⁻¹ * a = algebraMap k L ((⟨c⁻¹, hc⟩ : V) : k) * b := by
            have := mvPolynomialNeZero_2 ha
            have : algebraMap k L c ≠ 0 := (_root_.map_ne_zero _).2 hc0
            simp only [map_inv₀]
            field_simp
          rw [e]
          exact mul_mem (hAlgebraMapMemA _) b.2 }
  have hSubmoduleIdentity_19 : ∀ {f : L}, f ∈ W ↔ ∃ b : A, ρ b ≠ 0 ∧ f * b ∈ A := Iff.rfl
  have hSubmoduleEqValuationSubring : W.comap (algebraMap k L) = V := by
    ext c
    rw [ValuationSubring.mem_comap]
    constructor
    · rintro ⟨b, hb, hcb⟩
      by_contra hc
      have hc0 : c ≠ 0 := by rintro rfl; exact hc (zero_mem V)
      have hci : c⁻¹ ∈ V := (V.mem_or_inv_mem c).resolve_left hc
      have hr0 : r ⟨c⁻¹, hci⟩ = 0 := (hr₀ _).2 ((V.valuation.one_lt_val_iff hc0).1
        (lt_of_not_ge (fun h => hc ((V.valuation_le_one_iff c).1 h))))
      apply hb
      have e : b = (⟨algebraMap k L ((⟨c⁻¹, hci⟩ : V) : k), hAlgebraMapMemA _⟩ : A) * ⟨_, hcb⟩ := Subtype.ext (by
        have : algebraMap k L c ≠ 0 := (_root_.map_ne_zero _).2 hc0
        simp only [Subring.coe_mul, map_inv₀]
        field_simp)
      rw [e, map_mul, hρ, hr0, map_zero, zero_mul]
    · intro hc
      exact ⟨1, by simp, by simpa using hAlgebraMapMemA ⟨c, hc⟩⟩
  have hAlgebraMapIdentity_143 : ∀ (a : A) (h : (a : L) ∈ W), subringInProof_481 ρ ⟨a, h⟩ = ρ a := by
    intro a h
    change frameCondition_5 ρ ⟨a, h⟩ = ρ a
    rw [mulIdentity_1521 ρ _ 1 (by simp) (by simp), map_one, div_one]
    congr 1
    exact Subtype.ext (by simp)
  let R : NumberFieldFinrankCondition k L cardFactorial FrameCondition :=
    { W := W
      zMod_39 := subringInProof_481 ρ
      integerInProof_4 := r.comp (ValuationSubring.inclusion _ _ hSubmoduleEqValuationSubring.le)
      surjectiveZMod := by
        intro g
        obtain ⟨a, b, hb, rfl⟩ := hLbImpl g
        have hm : (a : L) / b * b ∈ A := by rw [div_mul_cancel₀ _ (mvPolynomialNeZero_2 hb)]; exact a.2
        refine ⟨⟨(a : L) / b, b, hb, hm⟩, ?_⟩
        change frameCondition_5 ρ ⟨(a : L) / b, b, hb, hm⟩ = _
        rw [mulIdentity_1521 ρ _ b hb hm]
        congr 2
        exact Subtype.ext (div_mul_cancel₀ _ (mvPolynomialNeZero_2 hb))
      hZModIffValuation := by
        intro f
        rw [← ValuationSubring.valuation_lt_one_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        constructor
        · intro h hu
          exact (hu.map (subringInProof_481 ρ)).ne_zero h
        · intro hu
          by_contra h
          obtain ⟨b, hb, hfb⟩ := (hSubmoduleIdentity_19).1 f.2
          change frameCondition_5 ρ f ≠ 0 at h
          rw [mulIdentity_1521 ρ f b hb hfb] at h
          have ha : ρ ⟨_, hfb⟩ ≠ 0 := fun h' => h (by rw [h', zero_div])
          have rEqZero : (f : L) ≠ 0 := fun h' => ha (by
            rw [show (⟨_, hfb⟩ : A) = 0 from Subtype.ext (by simp [h']), map_zero])
          have hinv : (f : L)⁻¹ ∈ W := ⟨⟨_, hfb⟩, ha, by
            rw [show (f : L)⁻¹ * (((⟨_, hfb⟩ : A)) : L) = b by
              simp only; rw [← mul_assoc, inv_mul_cancel₀ rEqZero, one_mul]]
            exact b.2⟩
          exact hu (isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ rEqZero)⟩)
      surjectiveInteger := by
        intro y
        obtain ⟨x, rfl⟩ := hr y
        exact ⟨⟨x, hSubmoduleEqValuationSubring.ge x.2⟩, rfl⟩
      comapAlgebraMap_5 := by
        intro a
        change subringInProof_481 ρ ⟨_, _⟩ = algebraMap cardFactorial FrameCondition (r ⟨a, _⟩)
        rw [← hρ ⟨a, hSubmoduleEqValuationSubring.le a.2⟩]
        exact hAlgebraMapIdentity_143 ⟨_, hAlgebraMapMemA ⟨a, hSubmoduleEqValuationSubring.le a.2⟩⟩ _ }
  refine ⟨R, hSubmoduleEqValuationSubring, fun a => ?_, fun a => ?_⟩
  · have h : (a : k) ∈ R.valuationSubringInProof_11 := hSubmoduleEqValuationSubring.ge a.2
    exact NumberFieldFinrankCondition.integerIdentity (R := R) ⟨(a : k), h⟩
  · have h : (a : L) ∈ R.W := ⟨1, by simp, by simp⟩
    refine ⟨h, ?_⟩
    rw [show (a : L) = ((⟨a, h⟩ : R.W) : L) from rfl, NumberFieldFinrankCondition.zModIdentity_43]
    exact hAlgebraMapIdentity_143 a h

end Arithmetic.CurveReduction

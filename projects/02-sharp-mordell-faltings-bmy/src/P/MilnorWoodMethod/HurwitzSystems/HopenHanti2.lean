import P.MilnorWoodMethod.HurwitzSystems.OrderAndNormalFormInputs

noncomputable section

open Filter Equiv

namespace Arithmetic.MilnorWood.MarkedCurves.TranspositionSystemsProof
open Arithmetic.MilnorWood.Order Arithmetic.MilnorWood.TranspositionSystems

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

section Walk
variable (hw : ForAllDataGenCondition) (ε : Fin (d + 2) → Sym2 V)
include hw

private theorem vIdentity_8 (v : V) : subalgebraMatrixInl ε v 1 = v := (hw d V ε v).2.1

private theorem mulIdentity_121 (v : V) (g h : Order.DualNumberInProof (d + 2)) : subalgebraMatrixInl ε v (g * h) = subalgebraMatrixInl ε (subalgebraMatrixInl ε v g) h :=
  (((hw d V ε v).2.2.2.2 g).1 h).1

private theorem mulEqAdd_8 (v : V) (g h : Order.DualNumberInProof (d + 2)) :
    endInProof_2 ε v (g * h) = endInProof_2 ε v g * endInProof_2 ε (subalgebraMatrixInl ε v g) h :=
  (((hw d V ε v).2.2.2.2 g).1 h).2

private theorem arithmeticEq_3 (v : V) (g : Order.DualNumberInProof (d + 2)) : subalgebraMatrixInl ε v (endInProof_2 ε v g) = subalgebraMatrixInl ε v g :=
  ((hw d V ε v).2.2.2.2 g).2.1

private theorem arithmeticEq_4 (v : V) (g : Order.DualNumberInProof (d + 2)) : endInProof_2 ε v (endInProof_2 ε v g) = endInProof_2 ε v g :=
  ((hw d V ε v).2.2.2.2 g).2.2.1

private theorem uIdentity_12 {v : V} {A : Order.DualNumberInProof (d + 2)} (hA : subalgebraMatrixInl ε v A = v) : subalgebraMatrixInl ε v A⁻¹ = v := by
  have h := mulIdentity_121 hw ε v A A⁻¹
  rwa [mul_inv_cancel, vIdentity_8 hw, hA, eq_comm] at h

private theorem powEqV_2 {v : V} {B : Order.DualNumberInProof (d + 2)} (hB : subalgebraMatrixInl ε v B = v) (n : ℤ) :
    subalgebraMatrixInl ε v (B ^ n) = v := by
  induction n using Int.induction_on with
  | zero => simpa using vIdentity_8 hw ε v
  | succ n ih => rw [zpow_add_one, mulIdentity_121 hw, ih, hB]
  | pred n ih => rw [zpow_sub_one, mulIdentity_121 hw, ih, uIdentity_12 hw ε hB]

private theorem mulIdentity_723 {v : V} {A : Order.DualNumberInProof (d + 2)} (hA : subalgebraMatrixInl ε v A = v) (x : Order.DualNumberInProof (d + 2)) :
    endInProof_2 ε v (A⁻¹ * endInProof_2 ε v x * A) = endInProof_2 ε v (A⁻¹ * x * A) := by
  have hA' := uIdentity_12 hw ε hA
  rw [mulEqAdd_8 hw, mulEqAdd_8 hw, mulIdentity_121 hw, hA', arithmeticEq_4 hw, arithmeticEq_3 hw,
    mulEqAdd_8 hw, mulEqAdd_8 hw, mulIdentity_121 hw, hA']

end Walk

private theorem univIdentity_33 (hw : ForAllDataGenCondition) (ε : Fin (d + 2) → Sym2 V) (w : V) (n : ℕ) :
    subalgebraMatrixInl ε w (cardLeAdd .univ ^ n) = (fun u => subalgebraMatrixInl ε u (cardLeAdd .univ))^[n] w := by
  induction n with
  | zero => simpa using vIdentity_8 hw ε w
  | succ n ih => rw [pow_succ, mulIdentity_121 hw, ih, Function.iterate_succ_apply']

private theorem univEqW_3 (hw : ForAllDataGenCondition) {ε : Fin (d + 2) → Sym2 V} (hε : UnivCondition_3 ε) (w : V) :
    subalgebraMatrixInl ε w (cardLeAdd .univ ^ Fintype.card V) = w := by
  set f : V → V := fun u => subalgebraMatrixInl ε u (cardLeAdd .univ)
  have hitImpl : ∀ a b, ∃ n : ℕ, f^[n] a = b := fun a b => by
    obtain ⟨n, hn⟩ := hε a b
    exact ⟨n, (univIdentity_33 hw ε a n).symm.trans hn⟩
  have hper : w ∈ Function.periodicPts f := by
    obtain ⟨n, hn⟩ := hitImpl (f w) w
    exact Function.mk_mem_periodicPts n.succ_pos (by
      show f^[n + 1] w = w
      rwa [Function.iterate_succ_apply])
  have hbij : Function.Bijective fun k : Fin (Function.minimalPeriod f w) => f^[k] w := by
    refine ⟨fun a b hab => Fin.ext (Function.iterate_injOn_Iio_minimalPeriod a.2 b.2 hab), fun b => ?_⟩
    obtain ⟨n, hn⟩ := hitImpl w b
    exact ⟨⟨n % Function.minimalPeriod f w,
      Nat.mod_lt _ (Function.minimalPeriod_pos_of_mem_periodicPts hper)⟩,
      Function.iterate_mod_minimalPeriod_eq.trans hn⟩
  have hcard : Fintype.card V = Function.minimalPeriod f w := by
    rw [← Fintype.card_of_bijective hbij, Fintype.card_fin]
  rw [univIdentity_33 hw ε w, hcard]
  exact Function.iterate_minimalPeriod


private theorem univEqW_4 (hw : ForAllDataGenCondition) {ε : Fin (d + 2) → Sym2 V} (hε : UnivCondition_3 ε) (w : V) (n : ℤ) :
    subalgebraMatrixInl ε w ((cardLeAdd .univ ^ Fintype.card V) ^ n) = w :=
  powEqV_2 hw ε (univEqW_3 hw hε w) n

private theorem univCard_3 (hw : ForAllDataGenCondition) {ε : Fin (d + 2) → Sym2 V} (hε : UnivCondition_3 ε) {v : V}
    {y : Order.DualNumberInProof (d + 2)} (hy : subalgebraMvPolynomial ε .univ v y) (n : ℤ) :
    subalgebraMvPolynomial ε .univ v (((cardLeAdd .univ ^ Fintype.card V) ^ n)⁻¹ * y * (cardLeAdd .univ ^ Fintype.card V) ^ n) := by
  set A := (cardLeAdd (d := d + 2) .univ ^ Fintype.card V) ^ n
  intro m hm
  apply hy m
  have hA' : subalgebraMatrixInl ε v A⁻¹ = v := by
    rw [← zpow_neg]; exact univEqW_4 hw hε v (-n)
  have hc : Commute A (cardLeAdd .univ ^ m) := by
    simp only [A, ← zpow_natCast, ← zpow_mul]; exact Commute.zpow_zpow_self _ _ _
  have e1 := mulIdentity_723 hw ε hA' (A⁻¹ * y * A)
  have e2 := mulIdentity_723 hw ε hA' (cardLeAdd .univ ^ m)
  rw [hm, e2, inv_inv, hc.eq, mul_assoc, mul_inv_cancel, mul_one] at e1
  rw [e1]; congr 1; group

section orderInProof_39
variable {Γ : Type} [Group Γ] {W : Γ → ℤ}

private theorem mulInvRevInvInvEq (hinv : ∀ g, W g⁻¹ = -W g) (x y : Γ) : cardIdentity_7 W y x = -cardIdentity_7 W x y := by
  unfold cardIdentity_7
  have : y⁻¹ * x = (x⁻¹ * y)⁻¹ := by group
  rw [this, hinv]; ring

private theorem valueEqZero_132 (hinv : ∀ g, W g⁻¹ = -W g) (x : Γ) : cardIdentity_7 W x x = 0 := by
  have h1 : W 1 = 0 := by have := hinv 1; rw [inv_one] at this; linarith
  unfold cardIdentity_7; rw [inv_mul_cancel, h1]; ring

private theorem addEqMul_9 (x y z : Γ) :
    cardIdentity_7 W x z = cardIdentity_7 W x y + cardIdentity_7 W y z - cardIdentity_7 W (x⁻¹ * y) (x⁻¹ * z) := by
  unfold cardIdentity_7
  have : (x⁻¹ * y)⁻¹ * (x⁻¹ * z) = y⁻¹ * z := by group
  rw [this]; ring

private theorem orderEqOne {δ : Γ} (hW : UnitCardIdentityLeastMulAutData W δ) {x y z : Γ} (hx : x ≠ 1) (hy : y ≠ 1) (hz : z ≠ 1)
    (hxy : cardIdentity_7 W x y = 1) (hyz : cardIdentity_7 W y z = 1) : cardIdentity_7 W x z = 1 := by
  rcases eq_or_ne x y with rfl | hxy'
  · rw [valueEqZero_132 hW.inv] at hxy; exact absurd hxy (by norm_num)
  rcases eq_or_ne y z with rfl | hYDistinct
  · rw [valueEqZero_132 hW.inv] at hyz; exact absurd hyz (by norm_num)
  rcases eq_or_ne x z with rfl | hxz
  · rw [mulInvRevInvInvEq hW.inv, hxy] at hyz; exact absurd hyz (by norm_num)
  · have h1 := hW.unit x z hx hz hxz
    have h2 := hW.unit (x⁻¹ * y) (x⁻¹ * z) (by rwa [Ne, inv_mul_eq_one]) (by rwa [Ne, inv_mul_eq_one])
      (fun e => hYDistinct (mul_left_cancel e))
    have := addEqMul_9 (W := W) x y z
    omega

end orderInProof_39

omit [Fintype V] in
private theorem orderDualNumber (encardEuclideanGeometry : EpsilonUnivCondition) {ε : Fin (d + 2) → Sym2 V}
    {φ : MulAut (Order.DualNumberInProof (d + 2))} (hφ : NullCondition φ ε ε) {n : ℕ} (hn : 0 < n) (h : ArithmeticAbelianHeightsCondition_2 (φ ^ n) ε) :
    ArithmeticAbelianHeightsCondition_2 φ ε := by
  intro w g
  have hW := encardEuclideanGeometry d
  let x : ℕ → Order.DualNumberInProof (d + 2) := fun k => endInProof_2 ε w ((φ ^ k) g)
  have hsucc : ∀ k, (φ ^ (k + 1)) g = φ ((φ ^ k) g) := fun k => by rw [pow_succ', MulAut.mul_apply]
  have honeImpl : ∀ k, x k = 1 ↔ x 0 = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => show endInProof_2 ε w ((φ ^ (k + 1)) g) = 1 ↔ _; rw [hsucc, (hφ.2 w _).2.1]; exact ih
  have hstepImpl : ∀ k, cardIdentity_7 epsilonInProof (x (k + 1)) (x (k + 2)) = cardIdentity_7 epsilonInProof (x k) (x (k + 1)) := by
    intro k
    show cardIdentity_7 epsilonInProof (endInProof_2 ε w ((φ ^ (k + 1)) g)) (endInProof_2 ε w ((φ ^ (k + 1 + 1)) g)) =
      cardIdentity_7 epsilonInProof (endInProof_2 ε w ((φ ^ k) g)) (endInProof_2 ε w ((φ ^ (k + 1)) g))
    rw [hsucc (k + 1), hsucc k]
    exact (hφ.2 w _).2.2 _
  have hper : x n = x 0 := by
    show endInProof_2 ε w ((φ ^ n) g) = endInProof_2 ε w ((φ ^ 0) g)
    rw [pow_zero]; exact h w g
  by_contra hNeInProof
  have h1 : x 1 ≠ x 0 := by
    show endInProof_2 ε w ((φ ^ 1) g) ≠ endInProof_2 ε w ((φ ^ 0) g)
    rwa [pow_one, pow_zero]
  by_cases h0 : x 0 = 1
  · exact h1 (((honeImpl 1).2 h0).trans h0.symm)
  have hne1 : ∀ k, x k ≠ 1 := fun k hk => h0 ((honeImpl k).1 hk)
  have hconst : ∀ k, cardIdentity_7 epsilonInProof (x k) (x (k + 1)) = cardIdentity_7 epsilonInProof (x 0) (x 1) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [hstepImpl, ih]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases hW.unit (x 0) (x 1) (hne1 0) (hne1 1) h1.symm with hs | hs
  · have key : ∀ k, cardIdentity_7 epsilonInProof (x 0) (x (k + 1)) = 1 := by
      intro k
      induction k with
      | zero => exact hs
      | succ k ih => exact orderEqOne hW (hne1 0) (hne1 _) (hne1 _) ih ((hconst _).trans hs)
    have := key m
    rw [hper, valueEqZero_132 hW.inv] at this
    exact absurd this (by norm_num)
  · have key : ∀ k, cardIdentity_7 epsilonInProof (x (k + 1)) (x 0) = 1 := by
      intro k
      induction k with
      | zero => rw [mulInvRevInvInvEq hW.inv, hs]; rfl
      | succ k ih =>
        exact orderEqOne hW (hne1 _) (hne1 _) (hne1 0) (by rw [mulInvRevInvInvEq hW.inv, hconst, hs]; rfl) ih
    have := key m
    rw [hper, valueEqZero_132 hW.inv] at this
    exact absurd this (by norm_num)


section Carry
variable (hc : PrimeDepCondition_2) {ε ε' ε'' : Fin (d + 2) → Sym2 V} {φ ψ : MulAut (Order.DualNumberInProof (d + 2))}
include hc

private theorem nullCondition_11 (h : NullCondition φ ε ε') : NullCondition φ⁻¹ ε' ε := ((hc d V ε).2.1 φ ε' h).1

private theorem nullCondition_2 (h : NullCondition φ ε ε') (h' : NullCondition ψ ε' ε'') : NullCondition (ψ * φ) ε ε'' :=
  ((hc d V ε).2.1 φ ε' h).2.1 ψ ε'' h'

private theorem iffArithmetic (h : NullCondition φ ε ε') (w : V) (a b : Order.DualNumberInProof (d + 2)) :
    endInProof_2 ε' w (φ a) = endInProof_2 ε' w (φ b) ↔ endInProof_2 ε w a = endInProof_2 ε w b :=
  (((hc d V ε).2.1 φ ε' h).2.2 w a).1 b

private theorem univIff_2 (h : NullCondition φ ε ε') (w : V) (g : Order.DualNumberInProof (d + 2)) :
    subalgebraMvPolynomial ε' .univ w (φ g) ↔ subalgebraMvPolynomial ε .univ w g :=
  (((hc d V ε).2.1 φ ε' h).2.2 w g).2

private theorem mulIff_34 (hβ : NullCondition ψ ε' ε) : ArithmeticAbelianHeightsCondition_2 (ψ * (φ * ψ⁻¹)) ε ↔ ArithmeticAbelianHeightsCondition_2 φ ε' := by
  constructor
  · intro h w y
    have := h w (ψ y)
    simp only [MulAut.mul_apply, MulAut.inv_apply_self] at this
    exact (iffArithmetic hc hβ w _ _).1 this
  · intro h w x
    have := (iffArithmetic hc hβ w (φ (ψ⁻¹ x)) (ψ⁻¹ x)).2 (h w _)
    simpa [MulAut.mul_apply] using this

end Carry

private def subgroupMulAut (hc : PrimeDepCondition_2) (ε : Fin (d + 2) → Sym2 V) : Subgroup (MulAut (Order.DualNumberInProof (d + 2))) where
  carrier := {φ | NullCondition φ ε ε}
  one_mem' := (hc d V ε).1
  mul_mem' ha hb := nullCondition_2 hc hb ha
  inv_mem' ha := nullCondition_11 hc ha

open Classical in
private def idealSpan_9 (ε₀ ε : Fin (d + 2) → Sym2 V) : MulAut (Order.DualNumberInProof (d + 2)) :=
  if h : ∃ β, NullCondition β ε ε₀ then h.choose else 1

omit [Fintype V] in
private theorem nullConditionIdealSpan {ε₀ ε : Fin (d + 2) → Sym2 V} (h : ∃ β, NullCondition β ε ε₀) :
    NullCondition (idealSpan_9 ε₀ ε) ε ε₀ := by
  unfold idealSpan_9
  split_ifs
  exact h.choose_spec

private theorem nullCondition_10 (hc : PrimeDepCondition_2) {ε₀ ε ε' : Fin (d + 2) → Sym2 V} {φ : MulAut (Order.DualNumberInProof (d + 2))}
    (h : ∃ β, NullCondition β ε ε₀) (hφ : NullCondition φ ε ε') :
    idealSpan_9 ε₀ ε' * (φ * (idealSpan_9 ε₀ ε)⁻¹) ∈ subgroupMulAut hc ε₀ :=
  nullCondition_2 hc (nullCondition_2 hc (nullCondition_11 hc (nullConditionIdealSpan h)) hφ)
    (nullConditionIdealSpan ⟨_, nullCondition_2 hc (nullCondition_11 hc hφ) (nullConditionIdealSpan h)⟩)

private abbrev OrderDualNumberCarrier (ε : Fin (d + 2) → Sym2 V) (v : V) : Type :=
  {t : Order.DualNumberInProof (d + 2) // endInProof_2 ε v t = t ∧ subalgebraMvPolynomial ε .univ v t}

private def arithmeticEq_16 (hw : ForAllDataGenCondition) (ε : Fin (d + 2) → Sym2 V) (v : V) (g : Order.DualNumberInProof (d + 2))
    (hg : subalgebraMvPolynomial ε .univ v g) : OrderDualNumberCarrier ε v :=
  ⟨endInProof_2 ε v g, arithmeticEq_4 hw ε v g, fun n => by rw [arithmeticEq_4 hw]; exact hg n⟩

private def univIff_4 (hw : ForAllDataGenCondition) (hc : PrimeDepCondition_2) (ε : Fin (d + 2) → Sym2 V) (v : V)
    (φ : subgroupMulAut hc ε) (t : OrderDualNumberCarrier ε v) : OrderDualNumberCarrier ε v :=
  arithmeticEq_16 hw ε v (φ.1 t.1) ((univIff_2 hc φ.2 v t.1).2 t.2.2)

private theorem univIffIdentity (hw : ForAllDataGenCondition) (hc : PrimeDepCondition_2) (ε : Fin (d + 2) → Sym2 V) (v : V)
    (φ ψ : subgroupMulAut hc ε) (t : OrderDualNumberCarrier ε v) :
    univIff_4 hw hc ε v (φ * ψ) t = univIff_4 hw hc ε v φ (univIff_4 hw hc ε v ψ t) := by
  apply Subtype.ext
  show endInProof_2 ε v ((φ.1 * ψ.1) t.1) = endInProof_2 ε v (φ.1 (endInProof_2 ε v (ψ.1 t.1)))
  rw [MulAut.mul_apply]
  exact (iffArithmetic hc φ.2 v _ _).2 (arithmeticEq_4 hw ε v _).symm

private theorem univIffEqT (hw : ForAllDataGenCondition) (hc : PrimeDepCondition_2) (ε : Fin (d + 2) → Sym2 V) (v : V)
    (t : OrderDualNumberCarrier ε v) : univIff_4 hw hc ε v 1 t = t :=
  Subtype.ext t.2.1

private def permInProof_5 (hw : ForAllDataGenCondition) (hc : PrimeDepCondition_2) (ε : Fin (d + 2) → Sym2 V) (v : V) :
    subgroupMulAut hc ε →* Perm (OrderDualNumberCarrier ε v) where
  toFun φ :=
    { toFun := univIff_4 hw hc ε v φ
      invFun := univIff_4 hw hc ε v φ⁻¹
      left_inv := fun t => by rw [← univIffIdentity, inv_mul_cancel, univIffEqT]
      right_inv := fun t => by rw [← univIffIdentity, mul_inv_cancel, univIffEqT] }
  map_one' := Equiv.ext fun t => univIffEqT hw hc ε v t
  map_mul' φ ψ := Equiv.ext fun t => univIffIdentity hw hc ε v φ ψ t

private theorem addIdentity_438 (hw : ForAllDataGenCondition) {ε : Fin (d + 2) → Sym2 V} (hε : UnivCondition_3 ε) {v : V}
    {c : OrderDualNumberCarrier ε v → OrderDualNumberCarrier ε v → ℝ}
    (hshift : ∀ s t t' : OrderDualNumberCarrier ε v, t'.1 = endInProof_2 ε v ((cardLeAdd .univ ^ Fintype.card V)⁻¹ * t.1 *
      cardLeAdd .univ ^ Fintype.card V) → c s t' = c s t + 1)
    (s t₁ : OrderDualNumberCarrier ε v) (n : ℤ) (t : OrderDualNumberCarrier ε v)
    (ht : t.1 = endInProof_2 ε v (((cardLeAdd .univ ^ Fintype.card V) ^ n)⁻¹ * t₁.1 *
      (cardLeAdd .univ ^ Fintype.card V) ^ n)) :
    c s t = c s t₁ + n := by
  set B := cardLeAdd (d := d + 2) .univ ^ Fintype.card V
  have hB : subalgebraMatrixInl ε v B = v := univEqW_3 hw hε v
  let u : ℤ → OrderDualNumberCarrier ε v := fun k => arithmeticEq_16 hw ε v ((B ^ k)⁻¹ * t₁.1 * B ^ k) (univCard_3 hw hε t₁.2.2 k)
  have hu : ∀ k : ℤ, endInProof_2 ε v ((B ^ (k + 1))⁻¹ * t₁.1 * B ^ (k + 1)) = endInProof_2 ε v (B⁻¹ * (u k).1 * B) := by
    intro k
    show _ = endInProof_2 ε v (B⁻¹ * endInProof_2 ε v ((B ^ k)⁻¹ * t₁.1 * B ^ k) * B)
    rw [mulIdentity_723 hw ε hB]
    congr 1; rw [zpow_add_one]; group
  induction n using Int.induction_on generalizing t with
  | zero =>
    have : t = t₁ := Subtype.ext (by simpa [t₁.2.1] using ht)
    simp [this]
  | succ k ih =>
    have h1 := ih (u k) rfl
    have h2 := hshift s (u k) t (ht.trans (hu k))
    rw [h2, h1]; push_cast; ring
  | pred k ih =>
    have h1 := ih (u (-k)) rfl
    have h2 := hshift s t (u (-k)) (by
      have := hu (-k - 1)
      rw [sub_add_cancel] at this
      show endInProof_2 ε v ((B ^ (-(k : ℤ)))⁻¹ * t₁.1 * B ^ (-(k : ℤ))) = _
      rw [this, ht]; rfl)
    have : c s t = c s (u (-k)) - 1 := by linarith
    rw [this, h1]; push_cast; ring

theorem hopenHanti_2 : CMFieldPropertiesCondition_4 := by
  intro uniformMordellCountSharpEqRoot hoff hAevalEqPow d V _ _ ε v hEdgesIdentity hopen
  have encardEuclideanGeometry := uniformMordellCountSharpEqRoot.normalFormInProof_3
  have hw := uniformMordellCountSharpEqRoot.arithmeticCondition_4
  have hc := uniformMordellCountSharpEqRoot.arithmeticCondition_13
  have hres := uniformMordellCountSharpEqRoot.arithmeticCondition_22
  classical
  set H := subgroupMulAut hc ε
  obtain ⟨N, hanti, hN, hfix⟩ := hres d V ε H fun _ h => h
  obtain ⟨c, hLinearIndependentEqBy_2, hshift, hinv⟩ := hAevalEqPow d V ε v hEdgesIdentity
  obtain ⟨g₀, -, hg₀⟩ := hoff d V ε .univ v hopen
  set K : Subgroup H := ⨅ j, N j
  have hK : ∀ φ : H, φ ∈ K ↔ ArithmeticAbelianHeightsCondition_2 φ.1 ε := fun φ => by
    rw [Subgroup.mem_iInf, hfix]
  have : K.Normal := Subgroup.normal_iInf_normal fun j => (hN j).1
  have hKN : ∀ j, K ≤ N j := fun j => iInf_le _ j
  have hkerImpl : K ≤ (permInProof_5 hw hc ε v).ker := fun φ hφ =>
    (MonoidHom.mem_ker).2 <| Equiv.ext fun t => Subtype.ext <| ((hK φ).1 hφ v t.1).trans t.2.1
  set ρ := QuotientGroup.lift K (permInProof_5 hw hc ε v) hkerImpl
  let t₀ : OrderDualNumberCarrier ε v := arithmeticEq_16 hw ε v g₀ hg₀
  have hmem : ∀ (φ : H) j, (φ : H ⧸ K) ∈ (N j).map (QuotientGroup.mk' K) ↔ φ ∈ N j := by
    intro φ j
    refine ⟨fun ⟨ψ, hψ, he⟩ => ?_, fun h => ⟨φ, h, rfl⟩⟩
    have h1 : ψ⁻¹ * φ ∈ N j := hKN j (QuotientGroup.eq.1 he)
    simpa using (N j).mul_mem hψ h1
  refine ⟨{
    G := H ⧸ K
    N := fun j => (N j).map (QuotientGroup.mk' K)
    residual := ⟨fun j => ⟨(hN j).1.map _ (QuotientGroup.mk'_surjective K), ?_⟩, ?_⟩
    anti := fun i j hij => Subgroup.map_mono (hanti hij)
    free := ?_
    T := OrderDualNumberCarrier ε v
    act := MulAction.compHom _ ρ
    c := c
    isDiag := hLinearIndependentEqBy_2
    matrixCastMulEq := ?_
    κ := fun ε₁ φ ε₂ => if h : (∃ β, NullCondition β ε₁ ε) ∧ NullCondition φ ε₁ ε₂ then
      ((⟨_, nullCondition_10 hc h.1 h.2⟩ : H) : H ⧸ K) else 1
    pt := fun ε₁ g => if h : (∃ β, NullCondition β ε₁ ε) ∧ subalgebraMvPolynomial ε₁ .univ v g then
      arithmeticEq_16 hw ε v (idealSpan_9 ε ε₁ g) ((univIff_2 hc (nullConditionIdealSpan h.1) v g).2 h.2) else t₀
    bGt := ?_ }⟩
  · have := (hN j).2
    exact Subgroup.FiniteIndex.map_of_surjective _ (QuotientGroup.mk'_surjective K)
  · intro g hg
    obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective g
    have hφ : ¬ArithmeticAbelianHeightsCondition_2 φ.1 ε := fun hf => hg ((QuotientGroup.eq_one_iff φ).2 ((hK φ).2 hf))
    rw [hfix] at hφ
    push Not at hφ
    obtain ⟨j₀, hMulLeAdd⟩ := hφ
    exact eventually_atTop.2 ⟨j₀, fun j hj hm => hMulLeAdd (hanti hj ((hmem φ j).1 hm))⟩
  · intro g n hn hgn
    obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective g
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, hK] at hgn
    rw [QuotientGroup.eq_one_iff, hK]
    exact orderDualNumber encardEuclideanGeometry φ.2 hn (by simpa using hgn)
  · intro g s t
    obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective g
    exact hinv φ.1 φ.2 s t _ _ rfl rfl
  · intro ε₁ h₁
    refine ⟨fun φ ε₂ hφ => ⟨fun ψ ε₃ hψ => ?_, fun g hg => ?_⟩, fun φ hφ => ?_, fun g hg n s => ?_⟩
    · have h₂ : ∃ β, NullCondition β ε₂ ε := ⟨_, nullCondition_2 hc (nullCondition_11 hc hφ) (nullConditionIdealSpan h₁)⟩
      have h₃ : NullCondition (ψ * φ) ε₁ ε₃ := nullCondition_2 hc hφ hψ
      simp only [h₁, hφ, h₂, hψ, h₃, and_self, ↓reduceDIte]
      rw [← QuotientGroup.mk_mul]
      congr 1
      apply Subtype.ext
      simp only [Subgroup.coe_mul]
      group
    · have h₂ : ∃ β, NullCondition β ε₂ ε := ⟨_, nullCondition_2 hc (nullCondition_11 hc hφ) (nullConditionIdealSpan h₁)⟩
      have hg₂ : subalgebraMvPolynomial ε₂ .univ v (φ g) := (univIff_2 hc hφ v g).2 hg
      simp only [h₁, hφ, h₂, hg, hg₂, and_self, ↓reduceDIte]
      apply Subtype.ext
      show endInProof_2 ε v ((idealSpan_9 ε ε₂ * (φ * (idealSpan_9 ε ε₁)⁻¹)) (endInProof_2 ε v (idealSpan_9 ε ε₁ g))) =
        endInProof_2 ε v (idealSpan_9 ε ε₂ (φ g))
      rw [(iffArithmetic hc (nullCondition_10 hc h₁ hφ) v _ _).2 (arithmeticEq_4 hw ε v _)]
      simp only [MulAut.mul_apply, MulAut.inv_apply_self]
    · simp only [h₁, hφ, and_self, ↓reduceDIte]
      rw [QuotientGroup.eq_one_iff, hK]
      exact mulIff_34 hc (nullConditionIdealSpan h₁)
    · have hβ := nullConditionIdealSpan h₁
      set β := idealSpan_9 ε ε₁
      set B := cardLeAdd (d := d + 2) .univ ^ Fintype.card V
      have hpowImpl : cardLeAdd (d := d + 2) .univ ^ ((Fintype.card V : ℤ) * n) = B ^ n := by
        rw [zpow_mul, zpow_natCast]
      have hy : subalgebraMvPolynomial ε .univ v (β g) := (univIff_2 hc hβ v g).2 hg
      have hCStrictBound : β ((B ^ n)⁻¹ * g * B ^ n) = (B ^ n)⁻¹ * β g * B ^ n := by
        simp only [B, map_mul, map_inv, map_zpow, map_pow, hβ.1]
      have hUnivIdentity_16 : subalgebraMvPolynomial ε₁ .univ v ((B ^ n)⁻¹ * g * B ^ n) :=
        (univIff_2 hc hβ v _).1 (by rw [hCStrictBound]; exact univCard_3 hw hEdgesIdentity hy n)
      rw [hpowImpl]
      simp only [h₁, hg, hUnivIdentity_16, and_self, ↓reduceDIte]
      refine addIdentity_438 hw hEdgesIdentity hshift s _ n _ ?_
      show endInProof_2 ε v (β ((B ^ n)⁻¹ * g * B ^ n)) = _
      rw [hCStrictBound, ← mulIdentity_723 hw ε (univEqW_4 hw hEdgesIdentity v n)]
      rfl

end Arithmetic.MilnorWood.MarkedCurves.TranspositionSystemsProof

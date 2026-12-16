import P.TranscendenceValuations.ValuationHeightBounds.DetLogIff

set_option autoImplicit false
noncomputable section
namespace UniformPoints.MemSetOfEqOfInjectiveTheory
open FunctionFieldHeights
variable {k E ν : Type} [Field k] [Field E] [Algebra k E]

theorem xEqY_43 {v : PlaceImpl k E} {a : E} {x y : k} (h : v.WithTopCondition (a - algebraMap k E x) 1) (h' : v.WithTopCondition (a - algebraMap k E y) 1) : x = y := by
  have := h'.intermediateFieldGt h
  rw [sub_sub_sub_cancel_left, ← map_sub] at this
  exact sub_eq_zero.1 (v.algebraMapIff_6.1 this)

theorem algebraMapInProof_2 {v : PlaceImpl k E} {a b : E} {x y : k} (h : v.WithTopCondition (a - algebraMap k E x) 1) (h' : v.WithTopCondition (b - algebraMap k E y) 1) :
    v.WithTopCondition (a * b - algebraMap k E (x * y)) 1 := by
  have b0Impl : v.WithTopCondition b 0 := by simpa using (h'.mono zero_le_one).add (v.algebraMapInProof_4 y)
  have := (h.mul b0Impl).add ((v.algebraMapInProof_4 x).mul h')
  rw [add_zero] at this
  convert this using 1
  rw [map_mul]; ring

theorem tIdentity_24 {v : PlaceImpl k E} {α : ν → E} {e : E} {T t : ν → k} (h : ∀ j, v.WithTopCondition (α j - algebraMap k E (T j)) 1) (h' : ∀ j, v.WithTopCondition ((e • α) j - algebraMap k E (t j)) 1)
    (powerSeries : T ≠ 0) (t0 : t ≠ 0) : ∃ c ≠ (0 : k), t = c • T := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 powerSeries
  have q : t = (t j / T j) • T := funext fun l => by
    have a := algebraMapInProof_2 (h j) (h' l)
    rw [show α j * (e • α) l = α l * (e • α) j by simp only [Pi.smul_apply, smul_eq_mul]; ring] at a
    have b := xEqY_43 a (algebraMapInProof_2 (h l) (h' j))
    have hj' : T j ≠ 0 := hj
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination b
  exact ⟨_, fun z => t0 (by rw [q, z, zero_smul]), q⟩

open MvPolynomial in
theorem aevalIdentity_346 {τ : Type} (β : ν → MvPolynomial τ E) (c : k) (R : MvPolynomial (Option ν) k) :
    aeval (fun o : Option τ => o.elim (C (algebraMap k E c)) X) (aeval (fun o : Option ν => o.elim (X none) fun l => rename some (β l)) R : MvPolynomial (Option τ) E) =
      aeval β (aeval (fun o : Option ν => o.elim (C c) X) R : MvPolynomial ν k) := by
  have e (f : MvPolynomial τ E) : aeval (fun o : Option τ => o.elim (C (algebraMap k E c)) X) (rename some f) = f := (aeval_rename _ _ _).trans (aeval_X_left_apply f)
  induction R using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_apply]
  | add P Q p q => simp only [map_add, p, q]
  | mul_X P o p =>
    simp only [map_mul, p, aeval_X]
    cases o
    · simp [MvPolynomial.algebraMap_apply]
    · exact congrArg _ ((e _).trans (aeval_X β _).symm)

variable [IsAlgClosed k] [CharZero k] [IrreducibleSubmoduleCondition k E]

theorem infinitePlaceInProof_26 {v : PlaceImpl k E} {ζ : E} (h : v.valuationIdentity ζ < 0) : Infinite (PlaceImpl k E) := by
  have z (c : k) : ∃ w : PlaceImpl k E, w.WithTopCondition (ζ - algebraMap k E c) 1 := by
    by_contra! n
    have o (w : PlaceImpl k E) : w.valuationIdentity (ζ - algebraMap k E c) ≤ 0 := by
      by_contra! p
      exact n w ((w.valuationIdentity_16 _).mono p)
    have s := (placeIdentity (k := k) (ζ - algebraMap k E c)).trans (placeIdentity_2 _).symm
    simp only [fun w => max_eq_right (o w), finsum_zero] at s
    have l := single_le_finsum v (hasFiniteSupportGtMax (ζ - algebraMap k E c)) fun _ => le_max_right _ _
    rw [s] at l
    have g : v.WithTopCondition (ζ - algebraMap k E c) 0 := (v.valuationIdentity_16 _).mono (by have := le_max_left (-v.valuationIdentity (ζ - algebraMap k E c)) 0; omega)
    have g' : v.WithTopCondition ζ 0 := by simpa using g.add (v.algebraMapInProof_4 c)
    rcases v.valuationIdentityIff_4.1 g' with e | e
    · simp [e] at h
    · omega
  choose w hw using z
  exact .of_injective w fun c c' e => xEqY_43 (hw c) (e ▸ hw c')

theorem aevalIdentity_3 {g : ℕ} (prodLeSum : ∀ D D' : PlaceImpl k E →₀ ℕ, g + D'.degree ≤ D.degree → ∃ f ≠ (0 : E), ∀ v : PlaceImpl k E, v.WithTopCondition f (D' v - D v))
    (P : PlaceImpl k E) (Z : Finset (PlaceImpl k E)) (ne : Z.Nonempty) (hP : P ∉ Z) : ∃ χ : E, Transcendental k χ ∧ asIdealEqP k χ ≤ g + Z.card ∧
      (∀ w : PlaceImpl k E, w.WithTopCondition (χ - algebraMap k E 0) 1 → w = P) ∧ ∀ w ∈ Z, w.WithTopCondition (χ - algebraMap k E 1) 1 := by
  classical
  obtain ⟨ψ, castAddEqEval, h⟩ := prodLeSum (.single P (g + Z.card)) (∑ w ∈ Z, .single w 1) (by simp [map_sum])
  have hZImpl (w) (hw : w ∈ Z) : w.val ψ < 1 := by
    have n : P ≠ w := fun e => hP (e ▸ hw)
    refine w.algebraMapIff_3.1 ((h w).mono ?_)
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply, hw, n]
  have h0 (w) (n : w ≠ P) : w.WithTopCondition (1 + ψ) 0 := w.nonunitsIff.add ((h w).mono (by simp [Finsupp.single_apply, n.symm]; positivity))
  have h1 : P.WithTopCondition (1 + ψ) (-((g + Z.card : ℕ) : ℤ)) := (P.nonunitsIff.mono (by omega)).add ((h P).mono (by rw [Finsupp.single_eq_same]; omega))
  have u1 (w) (hw : w ∈ Z) : w.val (1 + ψ) = 1 := w.val.map_one_add_of_lt (hZImpl w hw)
  obtain ⟨finsuppStrictBound, hw0⟩ := ne
  have u0 : 1 + ψ ≠ 0 := fun e => by simpa [e] using u1 finsuppStrictBound hw0
  have e1 : (1 + ψ)⁻¹ - algebraMap k E 1 = -ψ * (1 + ψ)⁻¹ := by rw [map_one]; field_simp; ring
  have f1 (w) (hw : w ∈ Z) : w.WithTopCondition ((1 + ψ)⁻¹ - algebraMap k E 1) 1 := by
    rw [e1, w.algebraMapIff_3, map_mul, map_inv₀, u1 w hw, Valuation.map_neg]; simpa using hZImpl w hw
  have pairIdentity (w : PlaceImpl k E) (hw : w.WithTopCondition (1 + ψ)⁻¹ 1) : w = P := by
    by_contra n
    have := (h0 w n).mul hw
    rw [mul_inv_cancel₀ u0, zero_add, w.algebraMapIff_3] at this
    simp at this
  refine ⟨(1 + ψ)⁻¹, FunctionFieldHeights.transcendentalIffAlgebraMap.2 fun c e => ?_, ?_, fun w hw => pairIdentity w (by simpa using hw), f1⟩
  · have c1 : c = 1 := xEqY_43 (v := finsuppStrictBound) (a := (1 + ψ)⁻¹) (by simp [e]) (f1 finsuppStrictBound hw0)
    subst c1
    exact mul_ne_zero (neg_ne_zero.2 castAddEqEval) (inv_ne_zero u0) (e1.symm.trans (by simp [e]))
  · obtain ⟨T, t1, t2⟩ := xMemZ (k := k) (1 + ψ)⁻¹
    have := (P.valuationIdentityIff_4.1 h1).resolve_left u0
    rcases Finset.subset_singleton_iff.1 (fun w hw => Finset.mem_singleton.2 (pairIdentity w ((w.valuationIdentity_16 _).mono ((t1 w).1 hw))) : T ⊆ {P}) with e | e
    · rw [e, Finset.sum_empty] at t2; omega
    · rw [e, Finset.sum_singleton, PlaceImpl.orderIdentity] at t2; omega

theorem placeAlgebraMap [Finite ν] (α : ν → E) : {w : PlaceImpl k E | ¬ ∃ t : ν → k, ∀ j, w.WithTopCondition (α j - algebraMap k E (t j)) 1}.Finite := by
  refine (Set.finite_iUnion fun j => placeDistinct_2 (k := k) (α j)).subset fun w hw => ?_
  by_contra n
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_not] at n
  choose t ht using fun j => w.bNeMvPolynomial (n j ▸ w.valuationIdentity_16 (α j))
  exact hw ⟨t, ht⟩

end UniformPoints.MemSetOfEqOfInjectiveTheory

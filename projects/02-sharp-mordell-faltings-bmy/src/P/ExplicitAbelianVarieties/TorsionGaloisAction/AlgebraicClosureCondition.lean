import Mathlib.Data.Rat.Star
import P.ExplicitAbelianVarieties.ThetaFunctions.ExistsRingAutAlgebraicClosure
import P.ExplicitAbelianVarieties.TorsionGaloisAction.AlgebraicClosure
import P.ExplicitAbelianVarieties.TorsionGaloisAction.PosRangeIdentityDecAltData
import P.ExplicitAbelianVarieties.ThetaFunctions.ExpValuationInteger
import P.ExplicitAbelianVarieties.ThetaFunctions.MatrixAdjPosConstrData

section

section
open ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.ThetaFunctions

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : intermediateFieldAlgebraicClosure_2} [NumberField M] {E : ℚ →
    algebraicClosureInProof} {θ : ExplicitBoundsCarrier n → algebraicClosureInProof}
  {Φ : algebraicClosureInProof_2 M →* AddMonoid.End (ExplicitBoundsCarrier n ⧸ submoduleInProof_55 n)} {e : algebraicClosureInProof →+* ℂ}
    {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (ExplicitBoundsCarrier n)} {R : Finset (ExplicitBoundsCarrier n)} {F : FinInProof n → ℂ}

theorem mulIff_29 (t : ℚ) : expInProof_3 (2 * t : ℚ) = 1 ↔ ∃ z : ℤ, t = z := by
  rw [expInProof_3, Complex.exp_eq_one_iff]
  refine exists_congr fun z => ?_
  have : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [← Rat.cast_inj (α := ℂ)]
  push_cast
  exact ⟨fun h => mul_right_cancel₀ this (by linear_combination h),
    fun h => by linear_combination (2 * Real.pi * Complex.I : ℂ) * h⟩

noncomputable def linearMapInProof_3 (n : Type) [Fintype n] : ExplicitBoundsCarrier n →ₗ[ℚ] ExplicitBoundsCarrier n →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ explicitBounds_7 (fun _ _ _ => by simp [explicitBounds_7]; ring) (fun _ _ _ => by
    simp [explicitBounds_7]; ring)
    (fun _ _ _ => by simp [explicitBounds_7]; ring) (fun _ _ _ => by simp [explicitBounds_7]; ring)

omit [DecidableEq n] in
theorem linearMapIdentity_9 (a b : ExplicitBoundsCarrier n) : explicitBounds_7 a b = linearMapInProof_3 n a b := rfl

theorem aMemSubmodule_7 {a : ExplicitBoundsCarrier n} (h : ∀ b ∈ submoduleInProof_55 n,
    ∃ z : ℤ, explicitBounds_7 a b = z) : a ∈ submoduleInProof_55 n := by
  have o : ∀ i j : n, ∃ z : ℤ, (Pi.single i 1 : n → ℚ) j = z := fun i j =>
    ⟨if j = i then 1 else 0, by simp [Pi.single_apply]⟩
  refine submoduleIff_26.2 ⟨fun i => ?_, fun i => ?_⟩
  · simpa [explicitBounds_7] using h (0, Pi.single i 1) (submoduleIff_26.2 ⟨fun _ =>
      ⟨0, by simp⟩, o i⟩)
  · obtain ⟨z, hz⟩ :=
      h (Pi.single i 1, 0) (submoduleIff_26.2 ⟨o i, fun _ => ⟨0, by simp⟩⟩)
    exact ⟨-z, by simpa [explicitBounds_7, neg_eq_iff_eq_neg] using hz⟩

end ExplicitBounds.ThetaFunctions

end

section
open ExplicitBounds.RingAutContinuousTheory ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.ThetaFunctions

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : intermediateFieldAlgebraicClosure_2} [NumberField M] {E : ℚ →
    algebraicClosureInProof} {θ : ExplicitBoundsCarrier n → algebraicClosureInProof}
  {Φ : algebraicClosureInProof_2 M →* AddMonoid.End (ExplicitBoundsCarrier n ⧸ submoduleInProof_55 n)} {e : algebraicClosureInProof →+* ℂ}
    {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (ExplicitBoundsCarrier n)} {R : Finset (ExplicitBoundsCarrier n)} {F : FinInProof n → ℂ}
section
variable {W κ : Type} [AddCommGroup W] [Module ℚ W] {β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ} {Λ : AddSubgroup W}
  [Fintype κ] [DecidableEq κ] {u v : κ → W}

structure AddSubgroupMorGtMatrixAltData_2 (β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ) (Λ : AddSubgroup W) (u v : κ → W) : Prop where
  mvPolynomialEqDet : ∀ i j, β (u i) (u j) = 0
  morGt : ∀ i j, β (v i) (v j) = 0
  matrixInProof_113 : ∀ i j, β (u i) (v j) = if i = j then 1 else 0
  mem : ∀ i, u i ∈ Λ ∧ v i ∈ Λ

theorem AddSubgroupMorGtMatrixAltData_2.linearIndependentGtPow (altInProof : ∀ x y,
    β x y = -β y x) (G : AddSubgroupMorGtMatrixAltData_2 β Λ u v) :
    LinearIndependent ℚ (Sum.elim u v) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  rw [Fintype.sum_sum_type] at ha
  rcases i with i | i
  · simpa [LinearMap.sum_apply, G.morGt, G.matrixInProof_113] using congrArg (fun x => β x (v i)) ha
  · simpa [G.mvPolynomialEqDet, G.matrixInProof_113] using congrArg (β (u i)) ha

theorem AddSubgroupMorGtMatrixAltData_2.existsValuationIffAlt (alt : ∀ x y, β x y = -β y x) (nd : ∀ x,
    (∀ y ∈ Λ, β x y = 0) → x = 0)
    (du : ∀ a, a ∈ Λ ↔ ∀ b ∈ Λ, ∃ z : ℤ, β a b = z) (G : AddSubgroupMorGtMatrixAltData_2 β Λ u v) {w : W}
      (hΛ : w ∈ Λ)
    (hw : explicitBounds_77 β u v w ≠ 0) :
      ∃ u' v' : Option κ → W, AddSubgroupMorGtMatrixAltData_2 β Λ u' v' := by
  have valuationIff_5 : ∀ i j, β (v i) (u j) = if j = i then -1 else 0 := fun i j => by
    rw [alt, G.matrixInProof_113]; split_ifs <;> simp
  have supportIdentity : ∀ w j, β (explicitBounds_77 β u v w) (u j) = 0 ∧
    β (explicitBounds_77 β u v w) (v j) = 0 := fun w j => by
    constructor <;> simp [explicitBounds_77, LinearMap.sum_apply, G.mvPolynomialEqDet, G.morGt, G.matrixInProof_113, valuationIff_5]
  have smImpl : ∀ {a b c}, a ∈ Λ → b ∈ Λ → c ∈ Λ → β a b • c ∈ Λ := fun ha hb hc => by
    obtain ⟨z, hz⟩ := (du _).1 ha _ hb
    rw [hz, Int.cast_smul_eq_zsmul]
    exact zsmul_mem hc z
  have mem : ∀ w ∈ Λ, explicitBounds_77 β u v w ∈ Λ := fun w hw => sub_mem hw (sub_mem
    (sum_mem fun i _ => smImpl hw (G.mem i).2 (G.mem i).1)
    (sum_mem fun i _ => smImpl hw (G.mem i).1 (G.mem i).2))
  have hx := supportIdentity w
  have hx' := mem w hΛ
  generalize explicitBounds_77 β u v w = x at hw hx hx'
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic
    ((Λ.map (β x).toAddMonoidHom).comap (Int.castAddHom ℚ))
  have k : ∀ b ∈ Λ, ∃ z : ℤ, β x b = z * d := fun b hb => by
    obtain ⟨z, hz⟩ := (du _).1 hx' b hb
    obtain ⟨t, rfl⟩ := AddSubgroup.mem_closure_singleton.1 (hd.le (show z ∈ _ from ⟨b, hb, hz⟩))
    exact ⟨t, by simpa using hz⟩
  have d0 : (d : ℚ) ≠ 0 := fun e => hw (nd x fun y hy => by simpa [e] using k y hy)
  obtain ⟨y, y1Impl, y2⟩ := hd.ge (AddSubgroup.mem_closure_singleton_self d)
  replace y2 : β x y = d := y2
  have hy := supportIdentity y
  have a : β x (explicitBounds_77 β u v y) = d := by simp [explicitBounds_77, hx, y2]
  have hy' := mem y y1Impl
  generalize explicitBounds_77 β u v y = y at hy a hy'
  have z0 : ∀ x, β x x = 0 := fun x => by have := alt x x; linarith
  have equivPerm : ∀ {x}, (∀ j, β x (u j) = 0 ∧ β x (v j) = 0) → ∀ j, β (u j) x = 0 ∧ β (v j) x = 0 :=
    fun h j => by rw [alt (u j), alt (v j)]; simp [h]
  refine ⟨fun i => i.elim ((d : ℚ)⁻¹ • x) u, fun i => i.elim y v, ?_, ?_, ?_, ?_⟩
  · rintro (_ | i) (_ | j) <;> simp [z0, hx, equivPerm hx, G.mvPolynomialEqDet]
  · rintro (_ | i) (_ | j) <;> simp [z0, hy, equivPerm hy, G.morGt]
  · rintro (_ | i) (_ | j) <;> simp [a, d0, hx, equivPerm hy, G.matrixInProof_113]
  · rintro (_ | i)
    · refine ⟨(du _).2 fun b hb => (k b hb).imp fun z hz => ?_, hy'⟩
      simp [hz, mul_comm (z : ℚ), d0]
    · exact G.mem i

theorem valueEqZero_949 [Module.Finite ℚ W] (alt : ∀ x y, β x y = -β y x)
    (nd : ∀ x, (∀ y ∈ Λ, β x y = 0) → x = 0)
    (du : ∀ a, a ∈ Λ ↔ ∀ b ∈ Λ, ∃ z : ℤ, β a b = z) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (u v : κ → W),
      AddSubgroupMorGtMatrixAltData_2 β Λ u v ∧ ∀ w ∈ Λ, explicitBounds_77 β u v w = 0 := by
  by_contra! h
  have key : ∀ n : ℕ, ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (u v : κ → W),
      AddSubgroupMorGtMatrixAltData_2 β Λ u v ∧ n ≤ Fintype.card κ := fun n => by
    induction n with
    | zero => exact ⟨Empty, inferInstance, inferInstance, Empty.elim, Empty.elim,
        ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim⟩, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨κ, _, _, u, v, G, hn⟩ := ih
      obtain ⟨w, h1, h2⟩ := h κ _ _ u v G
      obtain ⟨u', v', G'⟩ := G.existsValuationIffAlt alt nd du h1 h2
      exact ⟨_, inferInstance, inferInstance, u', v', G', by simpa using hn⟩
  obtain ⟨κ, _, _, u, v, G, hn⟩ := key (Module.finrank ℚ W + 1)
  have := (G.linearIndependentGtPow alt).fintype_card_le_finrank
  rw [Fintype.card_sum] at this
  omega

end

noncomputable def basisInProof_9 (n : Type) [Fintype n] : Module.Basis (n ⊕ n) ℚ (ExplicitBoundsCarrier n) :=
  (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)

def linearMapBilinForm_4 (n : Type) [Fintype n] : LinearMap.BilinForm ℚ (ExplicitBoundsCarrier n) :=
  LinearMap.mk₂ ℚ explicitBounds_7 (fun _ _ _ => by simp [explicitBounds_7]; ring) (fun _ _ _ => by
    simp [explicitBounds_7]; ring)
    (fun _ _ _ => by simp [explicitBounds_7]; ring) fun _ _ _ => by simp [explicitBounds_7]; ring

omit [DecidableEq n] in
theorem basisEqElim_2 (a : ExplicitBoundsCarrier n) :
    ∀ i, (basisInProof_9 n).repr a i = Sum.elim a.1 a.2 i := by
  rintro (i | i) <;> simp [basisInProof_9]

theorem basisIdentity_9 (a : ExplicitBoundsCarrier n) (i : n) :
    explicitBounds_7 a (basisInProof_9 n (.inr i)) = a.1 i ∧
      explicitBounds_7 a (basisInProof_9 n (.inl i)) = -a.2 i := by
  simp [basisInProof_9, explicitBounds_7, Module.Basis.prod_apply]

omit [DecidableEq n] in
theorem dotProductCommEq_7 (a b : ExplicitBoundsCarrier n) :
    linearMapBilinForm_4 n a b = -linearMapBilinForm_4 n b a := by
  simp [linearMapBilinForm_4, explicitBounds_7, dotProduct_comm]

omit [DecidableEq n] in
theorem submoduleIffBasis_2 {a : ExplicitBoundsCarrier n} :
    a ∈ submoduleInProof_55 n ↔ ∀ i, ∃ z : ℤ, (basisInProof_9 n).repr a i = z := by
  simp [submoduleInProof_55, AddSubgroup.mem_prod, AddSubgroup.mem_pi, AddSubgroup.mem_zmultiples_iff,
    basisEqElim_2,
    eq_comm]

theorem basisMemSubmodule (i) : basisInProof_9 n i ∈ submoduleInProof_55 n :=
    submoduleIffBasis_2.2 fun j => ⟨if i = j then 1 else 0, by
  simp [Finsupp.single_apply]⟩

omit [DecidableEq n] in
theorem zIdentity_21 {a b : ExplicitBoundsCarrier n}
    (ha : a ∈ submoduleInProof_55 n) (hb : b ∈ submoduleInProof_55 n) : ∃ z : ℤ, explicitBounds_7 a b = z := by
  choose x hx using submoduleIffBasis_2.1 ha
  choose y hy using submoduleIffBasis_2.1 hb
  simp only [basisEqElim_2] at hx hy
  refine ⟨∑ i, x (.inl i) * y (.inr i) - ∑ i, x (.inr i) * y (.inl i), ?_⟩
  simp [explicitBounds_7, dotProduct, ← hx, ← hy]

theorem aEqZero_50 {ι : Type} (v : Module.Basis ι ℚ (ExplicitBoundsCarrier n))
    {a : ExplicitBoundsCarrier n} (h : ∀ i, explicitBounds_7 (v i) a = 0) :
    a = 0 := by
  have : (linearMapBilinForm_4 n).flip a = 0 := v.ext h
  have k := fun i => (dotProductCommEq_7 a (basisInProof_9 n i)).trans
    (congrArg Neg.neg (LinearMap.congr_fun this _))
  refine Prod.ext (funext fun i => (basisIdentity_9 a i).1.symm.trans
    ((k _).trans neg_zero))
    (funext fun i =>
      neg_eq_zero.1 ((basisIdentity_9 a i).2.symm.trans ((k _).trans neg_zero)))

end ExplicitBounds.ThetaFunctions

end

section
open ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.ThetaFunctions

open Matrix
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {M : intermediateFieldAlgebraicClosure_2} [NumberField M]
  {E : ℚ → algebraicClosureInProof} {θ : ExplicitBoundsCarrier n → algebraicClosureInProof} {Φ : algebraicClosureInProof_2 M →* AddMonoid.End
    (ExplicitBoundsCarrier n ⧸ submoduleInProof_55 n)} {θ' : ExplicitBoundsCarrier n' → algebraicClosureInProof}
  {Φ' : algebraicClosureInProof_2 M →* AddMonoid.End (ExplicitBoundsCarrier n' ⧸ submoduleInProof_55 n')} {e : algebraicClosureInProof →+* ℂ}
    {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ}
  {c c' : ℂ}

omit [DecidableEq n] in
theorem dotProductCommEq_11 (a b : ExplicitBoundsCarrier n) :
    explicitBounds_7 a b = -explicitBounds_7 b a := by simp [explicitBounds_7, dotProduct_comm]

theorem xMemQ {l : ℕ} (analyticAtInProof : l ≠ 0) {Q : AddSubgroup (ExplicitBoundsCarrier n)}
    (h : submoduleInProof_55 n ≤ Q) {x : ExplicitBoundsCarrier n}
    (hx : l • x ∈ submoduleInProof_55 n) (k : ∀ b ∈ submoduleInProof_55 n,
      (∀ y ∈ Q, l • y ∈ submoduleInProof_55 n → ∃ z : ℤ, explicitBounds_7 b y = z) →
      ∃ z : ℤ, explicitBounds_7 x b = z) : x ∈ Q := by
  by_contra c
  obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (mt (QuotientAddGroup.eq_zero_iff x).1 c)
  let f : ExplicitBoundsCarrier n →+ AddCircle (1 : ℚ) := AddMonoidHom.comp χ (QuotientAddGroup.mk' Q)
  choose s hs using fun i => QuotientAddGroup.mk_surjective (f (Pi.single i (l : ℚ)⁻¹, 0))
  choose t ht using fun i => QuotientAddGroup.mk_surjective (f (0, Pi.single i (l : ℚ)⁻¹))
  have l1 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 analyticAtInProof
  have key : ∀ y : ExplicitBoundsCarrier n, l • y ∈ submoduleInProof_55 n →
    (f y = 0 ↔ ∃ z : ℤ, explicitBounds_7 y (-(l • t), l • s) = z) := fun y hy => by
    obtain ⟨h1, h2⟩ := submoduleIff_26.1 hy
    choose u hu using h1
    choose v hvImpl using h2
    replace hu : ∀ i, l * y.1 i = u i := fun i => (nsmul_eq_mul _ _).symm.trans (hu i)
    replace hvImpl : ∀ i, l * y.2 i = v i := fun i => (nsmul_eq_mul _ _).symm.trans (hvImpl i)
    have e : y = ∑ i, u i • ((Pi.single i (l : ℚ)⁻¹, 0) : ExplicitBoundsCarrier n) +
        ∑ i, v i • ((0, Pi.single i (l : ℚ)⁻¹) : ExplicitBoundsCarrier n) := by
      ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, ← hu, ← hvImpl] <;>
        field_simp
    have e' : explicitBounds_7 y (-(l • t), l • s) = ∑ i, u i • s i + ∑ i, v i • t i := by
      simp [explicitBounds_7, dotProduct, ← hu, ← hvImpl, mul_assoc, mul_left_comm]
    have : f y = (explicitBounds_7 y (-(l • t), l • s) : ℚ) := by
      rw [e']
      conv_lhs => rw [e]
      simp only [map_add, map_sum, map_zsmul, ← hs, ← ht]
      simp only [← QuotientAddGroup.mk'_apply, map_add, map_sum, map_zsmul]
    rw [this, AddCircle.coe_eq_zero_iff]
    simp [eq_comm]
  have q : ∀ y ∈ Q, l • y ∈ submoduleInProof_55 n → ∃ z : ℤ, explicitBounds_7 (-(l • t), l • s) y = z :=
    fun y a b =>
    ((key y b).1 ((congrArg χ ((QuotientAddGroup.eq_zero_iff y).2 a)).trans (map_zero χ))).elim
      fun z e => ⟨-z, by rw [dotProductCommEq_11, e, Int.cast_neg]⟩
  exact hχ ((key x hx).2 (k _ (aMemSubmodule_7 fun y a =>
    q y (h a) (nsmul_mem a l)) q))

end ExplicitBounds.ThetaFunctions

end

end

section

section
open ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.NumberFieldFinrankCondition_18
open Module Matrix

open scoped InnerProductSpace
noncomputable section
namespace ExplicitBounds.ThetaFunctions

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : intermediateFieldAlgebraicClosure_2} [NumberField M] {e : algebraicClosureInProof_8 →+* ℂ} {ε : ℚ →
    algebraicClosureInProof_8}

structure AddMonoidEndSubmoduleAltData (M : intermediateFieldAlgebraicClosure_2) (e : algebraicClosureInProof_8 →+* ℂ) (ε : ℚ →
    algebraicClosureInProof_8) (n : Type) [Fintype n] [DecidableEq n] where
  θ : ExplicitBoundsCarrier n → algebraicClosureInProof_8
  Φ : algebraicClosureInProof_2 M →* AddMonoid.End (ExplicitBoundsCarrier n ⧸ submoduleInProof_55 n)
  Ω : Matrix n n ℂ
  c : ℂ
  avImpl : AlgebraicClosureAddMonoidEndConstr ε θ Φ
  minpolyIdentity : AlgebraicClosureMatrixExpConstrData e Ω c ε θ

omit [Fintype n] [DecidableEq n] in
theorem explicitBoundsEq_3 (t : ℚ) (a : ExplicitBoundsCarrier n) :
    explicitBounds_6 (t • a) = (t : ℝ) • explicitBounds_6 a := by ext <;> simp [explicitBounds_6]

structure AddMonoidEndSubmoduleAltData_2 (Φ : algebraicClosureInProof_2 M →* AddMonoid.End (ExplicitBoundsCarrier n ⧸ submoduleInProof_55 n))
    (l : ℕ) (L : AddSubgroup (ExplicitBoundsCarrier n)) :
    Prop where
  ne : l ≠ 0
  dual : ∀ a, a ∈ L ↔ ∀ b ∈ L, ∃ z : ℤ, explicitBounds_7 a b = z
  le : ∀ a ∈ L, l • a ∈ submoduleInProof_55 n
  adjoinLeSubmodule : ∀ g (a a' : ExplicitBoundsCarrier n), Φ g a = a' → l • a ∈ L → l • a' ∈ L

end ExplicitBounds.ThetaFunctions

end

end

section
open ExplicitBounds.GroundNumberFieldCondition
open Module Matrix
noncomputable section
namespace ExplicitBounds.ThetaFunctions.CompletionCondition

theorem existsXIdentity (e : algebraicClosureInProof →+* ℂ) :
    ∃ E : ℚ → algebraicClosureInProof, ∀ t, e (E t) = expInProof_3 t := by
  choose E hE using fun t : ℚ => xIdentity_10 e (isAlgebraicExp t)
  exact ⟨E, hE⟩

end ExplicitBounds.ThetaFunctions.CompletionCondition

end

end

section
open ExplicitBounds.GroundNumberFieldCondition
open Module Matrix
open scoped InnerProductSpace
noncomputable section
namespace ExplicitBounds.ThetaFunctions

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : intermediateFieldAlgebraicClosure_2} [NumberField M] {e : algebraicClosureInProof →+* ℂ} {ε : ℚ →
    algebraicClosureInProof}

theorem linearMapInProof_4 : MatrixCondition_23 Ω Ω (LinearMap.id : ExplicitBoundsCarrier n →ₗ[ℚ] ExplicitBoundsCarrier n) :=
  ⟨1, fun _ => (one_mulVec _).symm⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem linearMapCompApply_2 {m : Type} [Fintype m] [DecidableEq m] {W : Matrix m m ℂ}
    {φ : ExplicitBoundsCarrier n →ₗ[ℚ] ExplicitBoundsCarrier n'}
    {ψ : ExplicitBoundsCarrier n' →ₗ[ℚ] ExplicitBoundsCarrier m} (k : MatrixCondition_23 Ω Ω' φ)
      (k' : MatrixCondition_23 Ω' W ψ) : MatrixCondition_23 Ω W (ψ ∘ₗ φ) := by
  obtain ⟨A, p⟩ := k
  obtain ⟨B, q⟩ := k'
  exact ⟨B * A, fun a => by rw [LinearMap.comp_apply, q, p, mulVec_mulVec]⟩

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → Type} [∀ i, Fintype (m i)]
  [∀ i, DecidableEq (m i)] {W : ∀ i, Matrix (m i) (m i) ℂ}

def toFunSingle (i : ι) : ExplicitBoundsCarrier (m i) →ₗ[ℚ] ExplicitBoundsCarrier (Σ i, m i) where
  toFun a := explicitBounds_34 (Pi.single i a)
  map_add' a b := by rw [Pi.single_add]; rfl
  map_smul' c a := by rw [Pi.single_smul]; rfl

theorem singleIdentity_44 (i j : ι) (a : ExplicitBoundsCarrier (m j)) :
    linearMapFunLeft i (toFunSingle j a) = Pi.single (M := fun i => ExplicitBoundsCarrier (m i)) j a i :=
  rfl

theorem blockDiagonalInProof_4 (i : ι) :
    MatrixCondition_23 (blockDiagonal' W) (W i) (linearMapFunLeft i) :=
  ⟨LinearMap.toMatrix' (LinearMap.funLeft ℂ ℂ (Sigma.mk i)), fun a => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (blockDiagonalIdentity_5 (explicitBounds_6 a) i).symm⟩

theorem blockDiagonalInProof_5 (i : ι) :
    MatrixCondition_23 (W i) (blockDiagonal' W) (toFunSingle i) :=
  ⟨LinearMap.toMatrix' (LinearMap.pi fun x : Σ i, m i => LinearMap.proj x.2 ∘ₗ
    LinearMap.proj (φ := fun i => m i → ℂ) x.1 ∘ₗ LinearMap.single ℂ (fun i => m i → ℂ) i),
      fun a => by
    rw [LinearMap.toMatrix'_mulVec]
    funext ⟨j, x⟩
    refine (congrFun (blockDiagonalIdentity_5 (Ω := W) (explicitBounds_6 (toFunSingle i a)) j) x).trans
      ?_
    exact congrFun (Pi.apply_single (fun j => additiveInProof_2 (W j)) (fun _ => map_zero _) i a j) x⟩

theorem explicitBoundsEq_2 (y : ∀ i, ExplicitBoundsCarrier (m i) →ₗ[ℚ] ExplicitBoundsCarrier (m i)) (i a) :
    linearMapFunLeft i (linearMapProdMap y a) = y i (linearMapFunLeft i a) := rfl

end

end ExplicitBounds.ThetaFunctions

end

end

section
open ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.NumberFieldFinrankCondition_18
open Module Matrix

open scoped InnerProductSpace
noncomputable section
namespace ExplicitBounds.ThetaFunctions

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : intermediateFieldAlgebraicClosure_2} [NumberField M] {e : algebraicClosureInProof_8 →+* ℂ} {ε : ℚ →
    algebraicClosureInProof_8}

theorem AddMonoidEndSubmoduleAltData_2.lMembership {Φ : algebraicClosureInProof_2 M →* AddMonoid.End
    (ExplicitBoundsCarrier n ⧸ submoduleInProof_55 n)} {l : ℕ} {L : AddSubgroup (ExplicitBoundsCarrier n)}
    (h : AddMonoidEndSubmoduleAltData_2 Φ l L) {a : ExplicitBoundsCarrier n} (ha : a ∈ submoduleInProof_55 n) : l • a ∈ L :=
      (h.dual _).2 fun b hb => by
  obtain ⟨z, hz⟩ := zIdentity_21 ha (h.le b hb)
  refine ⟨z, hz ▸ ?_⟩
  change linearMapBilinForm_4 n _ _ = linearMapBilinForm_4 n _ _
  rw [map_nsmul, map_nsmul, LinearMap.smul_apply]

theorem AddMonoidEndSubmoduleAltData_2.submoduleIff_36 {Φ : algebraicClosureInProof_2 M →* AddMonoid.End
    (ExplicitBoundsCarrier n ⧸ submoduleInProof_55 n)} {l : ℕ} {L : AddSubgroup (ExplicitBoundsCarrier n)}
    (h : AddMonoidEndSubmoduleAltData_2 Φ l L) : ∃ T : ExplicitBoundsCarrier n ≃ₗ[ℚ] ExplicitBoundsCarrier n,
      (∀ a b, explicitBounds_7 (T a) (T b) = explicitBounds_7 a b) ∧ ∀ a, T a ∈ L ↔
        a ∈ submoduleInProof_55 n := by
  have hl := h.ne
  have analyticAtInProof : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hl
  have m : ∀ a ∈ submoduleInProof_55 n, l • a ∈ L := fun _ => h.lMembership
  obtain ⟨κ, _, _, u, v, G, hG⟩ :=
    valueEqZero_949 (β := linearMapBilinForm_4 n) (Λ := L) dotProductCommEq_7
    (fun x hx =>
    aEqZero_50 (basisInProof_9 n) fun i => by
      have := hx _ (m _ (basisMemSubmodule i))
      rw [map_nsmul, dotProductCommEq_7] at this
      exact neg_eq_zero.1 ((nsmul_eq_zero_iff.1 this).resolve_right hl)) h.dual
  have sp : ⊤ ≤ Submodule.span ℚ (Set.range (Sum.elim u v)) := by
    rw [← (basisInProof_9 n).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ analyticAtInProof, Nat.cast_smul_eq_nsmul,
      sub_eq_zero.1 (hG _ (m _ (basisMemSubmodule i)))]
    exact sub_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl i, rfl⟩))
      (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr i, rfl⟩))
  let B := Module.Basis.mk (G.linearIndependentGtPow dotProductCommEq_7) sp
  have c := Fintype.card_congr ((basisInProof_9 n).indexEquiv B)
  simp only [Fintype.card_sum] at c
  let σ : n ≃ κ := Fintype.equivOfCardEq (by omega)
  let T := (basisInProof_9 n).equiv B (σ.sumCongr σ)
  have t1 : ∀ i, T (basisInProof_9 n (.inl i)) = u (σ i) := fun i => by simp [T, B]
  have t2 : ∀ i, T (basisInProof_9 n (.inr i)) = v (σ i) := fun i => by simp [T, B]
  have k : (linearMapBilinForm_4 n).comp T T = linearMapBilinForm_4 n :=
    LinearMap.BilinForm.ext_basis (basisInProof_9 n) (by
    rintro (i | i) (j | j) <;> rw [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe]
    · rw [t1, t1, G.mvPolynomialEqDet]
      simp [linearMapBilinForm_4, basisInProof_9, explicitBounds_7]
    · rw [t1, t2, G.matrixInProof_113]
      simp [linearMapBilinForm_4, basisInProof_9, explicitBounds_7, Pi.single_apply, eq_comm]
    · rw [t2, t1, dotProductCommEq_7, G.matrixInProof_113]
      simp [linearMapBilinForm_4, basisInProof_9, explicitBounds_7, Pi.single_apply, eq_comm]
    · rw [t2, t2, G.morGt]
      simp [linearMapBilinForm_4, basisInProof_9, explicitBounds_7])
  replace k : ∀ a b, explicitBounds_7 (T a) (T b) = explicitBounds_7 a b :=
    fun a b => LinearMap.congr_fun₂ k a b
  refine ⟨T, k, fun a => ⟨fun ha => submoduleIffBasis_2.2 ?_, fun ha => ?_⟩⟩
  · rintro (i | i)
    · rw [basisEqElim_2, Sum.elim_inl, ← (basisIdentity_9 a i).1, ← k, t2]
      exact (h.dual _).1 ha _ (G.mem _).2
    · obtain ⟨z, hz⟩ := (h.dual _).1 ha _ (G.mem (σ i)).1
      rw [← t1, k, (basisIdentity_9 a i).2] at hz
      exact ⟨-z, by rw [basisEqElim_2, Sum.elim_inr, Int.cast_neg, ← hz, neg_neg]⟩
  · rw [← (basisInProof_9 n).sum_repr a, map_sum]
    refine sum_mem fun i _ => ?_
    obtain ⟨z, hz⟩ := submoduleIffBasis_2.1 ha i
    rw [hz, map_smul, Int.cast_smul_eq_zsmul]
    refine zsmul_mem ?_ z
    rcases i with i | i
    exacts [t1 i ▸ (G.mem _).1, t2 i ▸ (G.mem _).2]

end ExplicitBounds.ThetaFunctions

end

end

section
open ExplicitBounds.GroundNumberFieldCondition
open Module Matrix
noncomputable section
namespace ExplicitBounds.ThetaFunctions.CompletionCondition

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ}

abbrev addMonoidEndInProof_8 (L : intermediateFieldAlgebraicClosure_2) (n : Type) :=
  algebraicClosureInProof_2 L →* AddMonoid.End (ExplicitBoundsCarrier n ⧸ submoduleInProof_55 n)

def AlgebraicClosureCondition_4 {L : intermediateFieldAlgebraicClosure_2} (E : ℚ → algebraicClosureInProof) (θ : ExplicitBoundsCarrier n →
    algebraicClosureInProof) (Φ : addMonoidEndInProof_8 L n) : Prop :=
  ∀ τ (a a' : ExplicitBoundsCarrier n), Φ τ a = a' → ∃ c : algebraicClosureInProof, c ≠ 0 ∧
    (fun b => τ.1 (explicitBounds_24 4 E θ a b)) = c • explicitBounds_24 4 E θ a'

end ExplicitBounds.ThetaFunctions.CompletionCondition

end

end

section
open ExplicitBounds.AbelianVarietyImpl ExplicitBounds.GroundNumberFieldCondition
open Matrix Module
noncomputable section
namespace ExplicitBounds.ThetaFunctions

variable {K M L : intermediateFieldAlgebraicClosure_2} [NumberField K] [NumberField M] [NumberField L] {A : IrredInlCondition K}
    {e : algebraicClosureInProof →+* ℂ}
  {ε : ℚ → algebraicClosureInProof} {g l : ℕ} {π : ExplicitBoundsCarrier (Fin g) →+ AlgebraMapCarrier A} {n ι : Type}
    [Fintype n] [DecidableEq n]
  [Fintype ι] {W : Matrix n n ℂ} {φ : ι → ExplicitBoundsCarrier n →ₗ[ℚ] ExplicitBoundsCarrier (Fin g)}

theorem submoduleLePow_8 {N g : ℕ} (inlInr_2 : N ≠ 0) :
    {y : ExplicitBoundsCarrier (Fin g) ⧸ submoduleInProof_55 (Fin g) | N • y = 0}.Finite ∧
    {y : ExplicitBoundsCarrier (Fin g) ⧸ submoduleInProof_55 (Fin g) | N • y = 0}.ncard ≤ N ^ (2 * g) := by
  have s : {y : ExplicitBoundsCarrier (Fin g) ⧸ submoduleInProof_55 (Fin g) | N • y = 0} ⊆
      Set.range fun b : FactorialCarrier (Fin g) N =>
        (explicitBounds_9 b : ExplicitBoundsCarrier (Fin g) ⧸ submoduleInProof_55 (Fin g)) := fun y q => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨b, k⟩ := subMemSubmodule_3 inlInr_2 ((QuotientAddGroup.eq_zero_iff (N • a)).1 q)
    exact ⟨b, (QuotientAddGroup.eq_iff_sub_mem.2 k).symm⟩
  refine ⟨(Set.finite_range _).subset s, (Set.ncard_le_ncard s).trans ?_⟩
  rw [← Set.image_univ]
  refine (Set.ncard_image_le).trans_eq ?_
  simp [Set.ncard_univ, two_mul, pow_add]

end ExplicitBounds.ThetaFunctions

end

end

end

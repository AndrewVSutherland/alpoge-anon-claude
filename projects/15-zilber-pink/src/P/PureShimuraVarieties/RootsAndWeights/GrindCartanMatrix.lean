import P.PureShimuraVarieties.RootsAndWeights.MvPolynomial
import P.PureShimuraVarieties.RootsAndWeights.MatchScalarsSmulRight
import P.PureShimuraVarieties.RootsAndWeights.InrInlCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.MinusculeWeights
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : submoduleZMod_13 r} {s : Finset (submoduleZMod_13 r)} {col I : Finset (Fin r)} {i : Fin r}
variable {n : ℕ} {g : Fin n → Fin r} {a b k : Fin (n + 1)} {p q : s}

variable (g) in
def derivationMvPolynomial (k : Fin (n + 1)) : submoduleZMod_13 r := ∑ i with i.1 < k.1, Pi.single (g i) 1
variable (A ϖ g) in
def subMemSubmodule (m : submoduleZMod_13 r) : Finset (Fin (n + 1)) := {k | ∃ l, derivationMvPolynomial g k ⬝ᵥ wt A ϖ m < derivationMvPolynomial g l ⬝ᵥ wt A ϖ m}
variable (s g) in
def mulIdentity (a b : Fin (n + 1)) : PrimrecConstCondition s := of fun p q => if q.1 = p.1 + (derivationMvPolynomial g b - derivationMvPolynomial g a) then 1 else 0
variable (s g) in
def matrixInProof_20 (m : submoduleZMod_13 r) : Matrix s (Fin (n + 1)) ℂ := of fun p k => if p.1 = m + derivationMvPolynomial g k then 1 else 0
variable (A ϖ s g) in
def matrixInProof_9 {R : Type} [CommRing R] (x : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Matrix s s R := of fun p q =>
  if ∀ j ∉ univ.image g, p.1 j = q.1 j then aevalEqZero x (subMemSubmodule A ϖ g p) (subMemSubmodule A ϖ g q) else 0
theorem valueEqZero_434 : derivationMvPolynomial g 0 = 0 := by simp [derivationMvPolynomial]
theorem succEqSingle (i : Fin n) : derivationMvPolynomial g i.succ - derivationMvPolynomial g i.castSucc = Pi.single (g i) 1 := by
  rw [derivationMvPolynomial, derivationMvPolynomial, show univ.filter (fun j : Fin n => j.1 < i.succ.1) = insert i (univ.filter fun j => j.1 < i.castSucc.1) from
    Finset.ext fun j => by simp [Fin.ext_iff]; omega, sum_insert (by simp), add_sub_cancel_right]
theorem subEqZero_13 : ∀ j ∉ univ.image g, (derivationMvPolynomial g b - derivationMvPolynomial g a) j = 0 := fun j h => by
  simp [derivationMvPolynomial, Pi.single_eq_of_ne fun e : j = g _ => h (e ▸ mem_image_of_mem g (mem_univ _))]
theorem sumDotProductSingleDotProductEq {m m' : submoduleZMod_13 r} (h : ∀ i, wt A ϖ m (g i) = wt A ϖ m' (g i)) : subMemSubmodule A ϖ g m = subMemSubmodule A ϖ g m' := by
  simp only [subMemSubmodule, derivationMvPolynomial, sum_dotProduct, single_dotProduct, h]
theorem mulIdentityIdentity : (mulIdentity s g a b)ᵀ = mulIdentity s g b a := Matrix.ext fun p q => if_congr (by grind) rfl rfl
theorem mulIdentityEqDiagonal {d d' : s → ℂ} (h : ∀ p q : s, q.1 = p.1 + (derivationMvPolynomial g b - derivationMvPolynomial g a) → d q = d' p) :
    mulIdentity s g a b * diagonal d = diagonal d' * mulIdentity s g a b := diagonalIdentity_2 fun p q n => h p q (ite_ne_right_iff.1 n).1

variable (w : submoduleInProof_90 A ϖ s col) (c : A.submatrix g g = CartanMatrix.A n)
include w
theorem submoduleZModEqMulIdentity (i : Fin n) : submoduleZMod_4 A ϖ s col (Pi.single (g i) 1) = mulIdentity s g i.castSucc i.succ := Matrix.ext fun p q => by
  rw [w.submoduleZModEqSingle, mulIdentity, succEqSingle]; rfl
theorem mulIdentityEqZero (h : InrInlCondition_2 a b) : mulIdentity s g a b ∈ ofRealIdentity_4 A ϖ s col (univ.image g) ∧ mulIdentity s g a b * mulIdentity s g a b = 0 := by
  have e := fun i => w.singleInProof_3 (mem_image_of_mem g (mem_univ i))
  rcases h with h | h
  · obtain ⟨i, rfl, rfl⟩ : ∃ i : Fin n, i.castSucc = a ∧ i.succ = b := ⟨⟨a, by omega⟩, rfl, Fin.ext h⟩
    exact submoduleZModEqMulIdentity w i ▸ ⟨idealMembership_3 (e i), (w.submoduleZModIdentity_11 (e i)).2.2⟩
  · obtain ⟨i, rfl, rfl⟩ : ∃ i : Fin n, i.castSucc = b ∧ i.succ = a := ⟨⟨b, by omega⟩, rfl, Fin.ext h⟩
    rw [← mulIdentityIdentity, ← transpose_mul, ← submoduleZModEqMulIdentity w i, (w.submoduleZModIdentity_11 (e i)).2.2]
    exact ⟨w.submoduleZModMemCol (e i), rfl⟩
theorem subgroupEquivCol {C : PrimrecConstCondition s} (h : ∀ a b, a ≠ b → C * mulIdentity s g a b = mulIdentity s g a b * C) : subgroupEquiv_3 (ofRealIdentity_4 A ϖ s col (univ.image g)) C := fun _ m =>
  sub_eq_zero.1 (mem_lowerBounds.1 w.natDegreeEqZeroLocus.2 (evalEqSuccAbove C ⊥) ⟨fun _ u _ v => have := And.intro (sub_eq_zero.1 u) (sub_eq_zero.1 v)
    sub_eq_zero.2 (Commute.sub_right (.mul_right this.1 this.2) (.mul_right this.2 this.1)), forall_mem_image.2 fun i _ => by
      rw [submoduleZModEqMulIdentity w, mulIdentityIdentity]
      exact ⟨sub_eq_zero.2 (h _ _ i.castSucc_lt_succ.ne), sub_eq_zero.2 (h _ _ i.castSucc_lt_succ.ne')⟩⟩ m)
include c
theorem addIdentity_1188 (k l : Fin (n + 1)) : derivationMvPolynomial g k ⬝ᵥ A *ᵥ derivationMvPolynomial g l =
    1 - (if k = 0 then 1 else 0) - (if l = 0 then 1 else 0) + if k = l then 1 else 0 := by
  induction k using Fin.induction with
  | zero => simp [valueEqZero_434, eq_comm]
  | succ i ih =>
    rw [eq_add_of_sub_eq (succEqSingle i), add_dotProduct, ih, w.supportEqUpdate]
    clear ih
    induction l using Fin.induction with
    | zero => simp [valueEqZero_434]
    | succ j ih =>
      rw [eq_add_of_sub_eq (succEqSingle j), add_dotProduct, show Pi.single (g j) 1 ⬝ᵥ A *ᵥ Pi.single (g i) 1 = CartanMatrix.A n j i by
        simp [← c]]
      simp only [CartanMatrix.A, of_apply, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc, Fin.val_zero] at ih ⊢
      grind
theorem univImage_34 (h : a ≠ b) : SubmoduleMatrixCondition A (univ.image g) (derivationMvPolynomial g b - derivationMvPolynomial g a) :=
  ⟨by simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, addIdentity_1188 w c]; grind, subEqZero_13⟩
theorem subIdentity_35 (h : m ∈ s) (a b : Fin (n + 1)) : derivationMvPolynomial g b ⬝ᵥ wt A ϖ m - derivationMvPolynomial g a ⬝ᵥ wt A ϖ m =
    (if a ∈ subMemSubmodule A ϖ g m then 1 else 0) - if b ∈ subMemSubmodule A ϖ g m then 1 else 0 := by
  have k : ∀ a b, derivationMvPolynomial g b ⬝ᵥ wt A ϖ m - derivationMvPolynomial g a ⬝ᵥ wt A ϖ m ≤ 1 := fun a b => (eq_or_ne a b).elim (by simp [·])
    fun e => (sub_dotProduct _ _ _).symm.trans_le (w.up (univImage_34 w c e) h).2.2
  simp only [subMemSubmodule, mem_filter, mem_univ, true_and]
  split_ifs with u v v
  · obtain ⟨⟨x, u⟩, y, v⟩ := And.intro u v
    linarith [k a y, k b x]
  · obtain ⟨x, u⟩ := u
    linarith [k a b, not_lt.1 (not_exists.1 v x)]
  · obtain ⟨x, v⟩ := v
    linarith [k b a, not_lt.1 (not_exists.1 u x)]
  · linarith [not_lt.1 (not_exists.1 u b), not_lt.1 (not_exists.1 v a)]
theorem castSuccIdentity_2 (h : m ∈ s) (i : Fin n) : wt A ϖ m (g i) =
    (if i.castSucc ∈ subMemSubmodule A ϖ g m then 1 else 0) - if i.succ ∈ subMemSubmodule A ϖ g m then 1 else 0 := by
  rw [← subIdentity_35 w c h, ← sub_dotProduct, succEqSingle, single_dotProduct, one_mul]
theorem addIff_12 (h : m ∈ s) (e : a ≠ b) : m + (derivationMvPolynomial g b - derivationMvPolynomial g a) ∈ s ↔ a ∈ subMemSubmodule A ϖ g m ∧ b ∉ subMemSubmodule A ϖ g m := by
  rw [(w.up (univImage_34 w c e) h).1, sub_dotProduct, subIdentity_35 w c h]
  grind
theorem addEqInsert (h : m ∈ s) (e : a ≠ b) (h' : m + (derivationMvPolynomial g b - derivationMvPolynomial g a) ∈ s) :
    subMemSubmodule A ϖ g (m + (derivationMvPolynomial g b - derivationMvPolynomial g a)) = insert b ((subMemSubmodule A ϖ g m).erase a) := Finset.ext fun k => by
  have a1 := (addIff_12 w c h e).1 h'
  have a2 := (addIff_12 w c h' e.symm).1 (by simpa [add_assoc] using h)
  have a3 := subIdentity_35 w c h' k a
  have a4Impl := subIdentity_35 w c h k a
  simp only [w.expInProof_15, mulVec_sub, dotProduct_sub, addIdentity_1188 w c] at a3
  grind
theorem addIdentity_305 (h : m ∈ s) (e : subMemSubmodule A ϖ g m = {a}) (b : Fin (n + 1)) :
    m + (derivationMvPolynomial g b - derivationMvPolynomial g a) ∈ s ∧ subMemSubmodule A ϖ g (m + (derivationMvPolynomial g b - derivationMvPolynomial g a)) = {b} := by
  by_cases q : a = b
  · simpa [← q] using ⟨h, e⟩
  have := (addIff_12 w c h q).2 (by simp [e, Ne.symm q])
  exact ⟨this, by simp [addEqInsert w c h q this, e]⟩
theorem matrixEqOne_53 : matrixInProof_9 A ϖ s g (1 : Matrix _ _ ℂ) = 1 := Matrix.ext fun p q => by
  rw [matrixInProof_9, of_apply, finsuppEqProd_2, ← ite_and, one_apply]
  refine if_congr ⟨fun h => Subtype.ext (sub_eq_zero.1 (w.detEqZero (fun j u => sub_eq_zero.2 (h.1 j u)) (forall_mem_image.2 fun i _ => ?_))),
    fun h => h ▸ ⟨fun _ _ => rfl, rfl⟩⟩ rfl rfl
  simpa [castSuccIdentity_2 w c p.2, castSuccIdentity_2 w c q.2, h.2] using (w.derivMemW (v := Pi.single (g i) 1) q p).symm
theorem matrixIdentity_641 (h : InrInlCondition_2 a b) (x : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (t : ℂ) :
    matrixInProof_9 A ϖ s g (x * transvection a b t) = matrixInProof_9 A ϖ s g x * (1 + t • mulIdentity s g a b) := Matrix.ext fun p q => by
  have e : b ≠ a := by rintro rfl; simp [InrInlCondition_2] at h
  rw [mul_add, mul_one, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, ← mulIdentityIdentity, mul_apply]
  simp only [matrixInProof_9, of_apply, transvectionEqInsert h, ← addIff_12 w c q.2 e, transpose_apply, mulIdentity]
  by_cases u : q.1 + (derivationMvPolynomial g a - derivationMvPolynomial g b) ∈ s
  · rw [sum_eq_single ⟨_, u⟩ (fun k _ n => by rw [if_neg (mt Subtype.ext n), mul_zero]) (by simp), addEqInsert w c q.2 e u]
    simp +contextual only [u, Pi.add_apply, subEqZero_13, if_true, add_zero, not_false_eq_true]
    split_ifs <;> simp
  · rw [sum_eq_zero fun k _ => by rw [if_neg (ne_of_mem_of_not_mem k.2 u), mul_zero]]
    simp [u]
variable (h : m ∈ s) (e : subMemSubmodule A ϖ g m = {0})
include h e
theorem powIdentity_2 (k : Fin (n + 1)) : m + derivationMvPolynomial g k ∈ s ∧ subMemSubmodule A ϖ g (m + derivationMvPolynomial g k) = {k} := by simpa [valueEqZero_434] using addIdentity_305 w c h e k
theorem mBImpl {κ : Type} (M : Matrix κ s ℂ) (i : κ) (k : Fin (n + 1)) : (M * matrixInProof_20 s g m) i k = M i ⟨_, (powIdentity_2 w c h e k).1⟩ := by
  rw [mul_apply, sum_eq_single ⟨_, (powIdentity_2 w c h e k).1⟩ (fun k _ n => by simp [matrixInProof_20, mt Subtype.ext n]) (by simp)]
  simp [matrixInProof_20]
theorem intermediateFieldPowerSeries : (matrixInProof_20 s g m)ᵀ * matrixInProof_20 s g m = 1 := Matrix.ext fun k l => (mBImpl w c h e _ k l).trans (if_congr ⟨fun u => singleton_injective
  ((powIdentity_2 w c h e k).2.symm.trans ((congrArg _ u.symm).trans (powIdentity_2 w c h e l).2)), fun u => u ▸ rfl⟩ rfl rfl)
theorem mulIdentityEqMatrix (u : a ≠ b) : mulIdentity s g a b * matrixInProof_20 s g m = matrixInProof_20 s g m * single a b (1 : ℂ) := Matrix.ext fun p l => by
  rw [mBImpl w c h e, mulIdentity, of_apply]
  by_cases v : l = b
  · rw [v, mul_single_apply_same, mul_one]
    exact if_congr (by grind) rfl rfl
  · rw [mul_single_apply_of_ne _ _ _ _ _ v]
    refine if_neg fun z => v (mem_singleton.1 ((powIdentity_2 w c h e l).2 ▸ ((addIff_12 w c (powIdentity_2 w c h e l).1 u.symm).1 ?_).1)).symm
    simp [show m + derivationMvPolynomial g l = _ from z, add_assoc]

end PureShimura.MinusculeWeights

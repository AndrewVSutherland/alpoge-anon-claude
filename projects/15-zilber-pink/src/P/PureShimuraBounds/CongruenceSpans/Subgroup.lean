import Mathlib
import P.PureShimuraBounds.CongruenceSpans.GeneralPosition

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M.CongruenceGeneration
open Matrix

section zetaInProof_13
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sumLeCard_39 {κ : Type} [Fintype κ] (a b : κ → ℤ) (B : ℕ) (ha : ∀ k, |a k| ≤ B)
    (hb : ∀ k, |b k| ≤ B) : |∑ k, a k * b k| ≤ ((Fintype.card κ * B * B : ℕ) : ℤ) := by
  calc |∑ k, a k * b k| ≤ ∑ k, |a k * b k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : κ, ((B : ℤ) * B) := by
        apply Finset.sum_le_sum; intro k _; rw [abs_mul]
        exact mul_le_mul (ha k) (hb k) (abs_nonneg _) (by positivity)
    _ = ((Fintype.card κ * B * B : ℕ) : ℤ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; push_cast; ring

def matrixInProof_715 (v : ι → Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n × Fin n) ι ℤ := fun natDegreeEqEval i => v i natDegreeEqEval.1 natDegreeEqEval.2

def ackInProof_21 (T : Matrix (Fin n) (Fin n) ℤ) : Fin n × Fin n → ℤ := fun natDegreeEqEval => T natDegreeEqEval.1 natDegreeEqEval.2

theorem castInProof_69 {α β : Type} [Fintype β] (M : Matrix α β ℤ) (w : β → ℤ) :
    M.map (Int.cast : ℤ → ℚ) *ᵥ (fun i => (w i : ℚ)) = fun i => ((M *ᵥ w) i : ℚ) := by
  funext i
  simp [mulVec, dotProduct]

theorem existsCardFactorial_4 (v : ι → Matrix (Fin n) (Fin n) ℤ) (T : Matrix (Fin n) (Fin n) ℤ) (B : ℕ)
    (hvImpl : ∀ i p q, |v i p q| ≤ B) (hT : ∀ p q, |T p q| ≤ B)
    (hli : LinearIndependent ℚ fun i => (v i).map (Int.cast : ℤ → ℚ))
    (hmem : T.map (Int.cast : ℤ → ℚ) ∈ Submodule.span ℚ (Set.range fun i => (v i).map (Int.cast : ℤ → ℚ))) :
    ∃ (d : ℤ) (N : ι → ℤ), d ≠ 0 ∧
      |d| ≤ (((Fintype.card ι).factorial * (n * n * B * B) ^ Fintype.card ι : ℕ) : ℤ) ∧
      (∀ i, |N i| ≤ (((Fintype.card ι).factorial * (n * n * B * B) ^ Fintype.card ι : ℕ) : ℤ)) ∧
      T.map (Int.cast : ℤ → ℚ) = ∑ i, ((N i : ℚ) / d) • (v i).map (Int.cast : ℤ → ℚ) := by
  classical
  set A : Matrix (Fin n × Fin n) ι ℤ := matrixInProof_715 v with hA
  set G : Matrix ι ι ℤ := Aᵀ * A with hG
  set y : ι → ℤ := Aᵀ *ᵥ ackInProof_21 T with hy
  set subalgebraInProof_20 : Matrix (Fin n × Fin n) ι ℚ := A.map (Int.cast : ℤ → ℚ) with hALeAdd
  set SubringAlgebraMapCondition : Matrix ι ι ℚ := G.map (Int.cast : ℤ → ℚ) with hGLeMul_2
  have encodeInProof_10 : SubringAlgebraMapCondition = subalgebraInProof_20ᵀ * subalgebraInProof_20 := by
    rw [hGLeMul_2, hG, hALeAdd]
    ext i j
    simp [Matrix.mul_apply]
  obtain ⟨x₀, hx₀⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hmem
  have hSubalgebraIdentity_42 : subalgebraInProof_20 *ᵥ x₀ = fun natDegreeEqEval => (ackInProof_21 T natDegreeEqEval : ℚ) := by
    funext natDegreeEqEval
    have := congrFun (congrFun hx₀ natDegreeEqEval.1) natDegreeEqEval.2
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at this
    rw [show ((ackInProof_21 T natDegreeEqEval : ℤ) : ℚ) = ((T natDegreeEqEval.1 natDegreeEqEval.2 : ℤ) : ℚ) from rfl, ← this]
    simp [hALeAdd, hA, matrixInProof_715, mulVec, dotProduct, mul_comm]
  have hInjectiveEqIsLocalization : ∀ x : ι → ℚ, subalgebraInProof_20 *ᵥ x = 0 → x = 0 := by
    intro x hx
    have h0 : ∑ i, x i • (v i).map (Int.cast : ℤ → ℚ) = 0 := by
      ext p q
      have := congrFun hx (p, q)
      simpa [hALeAdd, hA, matrixInProof_715, mulVec, dotProduct, Matrix.sum_apply, mul_comm] using this
    funext i
    exact (Fintype.linearIndependent_iff.1 hli) x h0 i
  have hInjectiveIdentity_27 : ∀ x : ι → ℚ, SubringAlgebraMapCondition *ᵥ x = 0 → x = 0 := by
    intro x hx
    apply hInjectiveEqIsLocalization
    have h1 : x ⬝ᵥ (SubringAlgebraMapCondition *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
    rw [encodeInProof_10, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at h1
    exact dotProduct_self_eq_zero.1 h1
  have hDLtQ : SubringAlgebraMapCondition.det = ((G.det : ℤ) : ℚ) := by
    rw [hGLeMul_2]
    exact (RingHom.map_det (Int.castRingHom ℚ) G).symm
  have hd : G.det ≠ 0 := by
    intro h0
    have : SubringAlgebraMapCondition.det = 0 := by rw [hDLtQ, h0, Int.cast_zero]
    obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 this
    exact hx0 (hInjectiveIdentity_27 x hx)
  have hBaseMembership : ∀ i j, |G i j| ≤ ((n * n * B * B : ℕ) : ℤ) := by
    intro i j
    have h := sumLeCard_39 (fun natDegreeEqEval : Fin n × Fin n => A natDegreeEqEval i) (fun natDegreeEqEval => A natDegreeEqEval j) B
      (fun natDegreeEqEval => hvImpl i natDegreeEqEval.1 natDegreeEqEval.2) (fun natDegreeEqEval => hvImpl j natDegreeEqEval.1 natDegreeEqEval.2)
    have e : G i j = ∑ natDegreeEqEval : Fin n × Fin n, A natDegreeEqEval i * A natDegreeEqEval j := by simp [hG, Matrix.mul_apply]
    rw [e]; refine h.trans (le_of_eq ?_); simp [Fintype.card_prod, Fintype.card_fin]
  have hyb : ∀ i, |y i| ≤ ((n * n * B * B : ℕ) : ℤ) := by
    intro i
    have h := sumLeCard_39 (fun natDegreeEqEval : Fin n × Fin n => A natDegreeEqEval i) (fun natDegreeEqEval => ackInProof_21 T natDegreeEqEval) B
      (fun natDegreeEqEval => hvImpl i natDegreeEqEval.1 natDegreeEqEval.2) (fun natDegreeEqEval => hT natDegreeEqEval.1 natDegreeEqEval.2)
    have e : y i = ∑ natDegreeEqEval : Fin n × Fin n, A natDegreeEqEval i * ackInProof_21 T natDegreeEqEval := by simp [hy, mulVec, dotProduct]
    rw [e]; refine h.trans (le_of_eq ?_); simp [Fintype.card_prod, Fintype.card_fin]
  have hdetImpl : ∀ M : Matrix ι ι ℤ, (∀ i j, |M i j| ≤ ((n * n * B * B : ℕ) : ℤ)) →
      |M.det| ≤ (((Fintype.card ι).factorial * (n * n * B * B) ^ Fintype.card ι : ℕ) : ℤ) := by
    intro M hM
    have h := Matrix.det_le (abv := AbsoluteValue.abs) hM
    simp only [AbsoluteValue.abs_apply, nsmul_eq_mul] at h
    refine h.trans (le_of_eq ?_); push_cast; ring
  have hAck_2 : SubringAlgebraMapCondition *ᵥ x₀ = fun i => (y i : ℚ) := by
    rw [encodeInProof_10, ← mulVec_mulVec, hSubalgebraIdentity_42, hy, ← castInProof_69, hALeAdd, Matrix.transpose_map]
  have hcrImpl : SubringAlgebraMapCondition *ᵥ (fun i => (cramer G y i : ℚ)) = (G.det : ℚ) • fun i => (y i : ℚ) := by
    rw [hGLeMul_2, castInProof_69, mulVec_cramer]
    funext i; simp
  have aevalElim_16 : (fun i => (cramer G y i : ℚ)) = (G.det : ℚ) • x₀ := by
    have h : SubringAlgebraMapCondition *ᵥ ((fun i => (cramer G y i : ℚ)) - (G.det : ℚ) • x₀) = 0 := by
      rw [mulVec_sub, mulVec_smul, hcrImpl, hAck_2, sub_self]
    exact sub_eq_zero.1 (hInjectiveIdentity_27 _ h)
  have hd' : (G.det : ℚ) ≠ 0 := by exact_mod_cast hd
  have hx : ∀ i, x₀ i = (cramer G y i : ℚ) / G.det := by
    intro i
    have h := congrFun aevalElim_16 i
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [eq_div_iff hd', h]; ring
  refine ⟨G.det, cramer G y, hd, hdetImpl G hBaseMembership, ?_, ?_⟩
  · intro i
    rw [cramer_apply]
    apply hdetImpl
    intro a b
    rw [updateCol_apply]
    split_ifs
    · exact hyb a
    · exact hBaseMembership a b
  · rw [← hx₀]
    exact Finset.sum_congr rfl fun i _ => by rw [hx i]

end zetaInProof_13

section CMFieldPropertiesImpl
variable {n : ℕ}

def matrixInProof_766 (γ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℚ := γ.1.map (Int.cast : ℤ → ℚ)

theorem matrixIdentity_1095 (a b : GL (Fin n) ℤ) : matrixInProof_766 (a * b) = matrixInProof_766 a * matrixInProof_766 b := by
  ext i j
  simp [matrixInProof_766, Units.val_mul, Matrix.mul_apply]

theorem matrixEqOne_129 : matrixInProof_766 (1 : GL (Fin n) ℤ) = 1 := by
  simp [matrixInProof_766]

theorem injectiveMatrix_32 : Function.Injective (matrixInProof_766 (n := n)) := by
  intro a b h
  apply Units.ext
  ext i j
  have := congrFun (congrFun h i) j
  simpa [matrixInProof_766] using this

def prodInProof_10 (EvalEvalCondition : Set (GL (Fin n) ℤ)) (k : ℕ) : Set (GL (Fin n) ℤ) :=
  {γ | ∃ l : List (GL (Fin n) ℤ), (∀ g ∈ l, g ∈ EvalEvalCondition) ∧ l.length ≤ k ∧ l.prod = γ}

def submoduleMatrix_213 (EvalEvalCondition : Set (GL (Fin n) ℤ)) (k : ℕ) : Submodule ℚ (Matrix (Fin n) (Fin n) ℚ) :=
  Submodule.span ℚ (matrixInProof_766 '' prodInProof_10 EvalEvalCondition k)

variable (EvalEvalCondition : Set (GL (Fin n) ℤ))

theorem prodInclusion {k k' : ℕ} (h : k ≤ k') : prodInProof_10 EvalEvalCondition k ⊆ prodInProof_10 EvalEvalCondition k' := by
  rintro γ ⟨l, hl, hlen, rfl⟩
  exact ⟨l, hl, hlen.trans h, rfl⟩

theorem monotoneSubmoduleMatrix : Monotone (submoduleMatrix_213 EvalEvalCondition) := fun _ _ h =>
  Submodule.span_mono (Set.image_mono (prodInclusion EvalEvalCondition h))

theorem submoduleMatrixBound_6 {g : GL (Fin n) ℤ} (hg : g ∈ EvalEvalCondition) (k : ℕ) :
    submoduleMatrix_213 EvalEvalCondition k ≤ (submoduleMatrix_213 EvalEvalCondition (k + 1)).comap (LinearMap.mulLeft ℚ (matrixInProof_766 g)) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨γ, ⟨l, hl, hlen, rfl⟩, rfl⟩
  show matrixInProof_766 g * matrixInProof_766 l.prod ∈ submoduleMatrix_213 EvalEvalCondition (k + 1)
  rw [← matrixIdentity_1095]
  refine Submodule.subset_span ⟨g * l.prod, ⟨g :: l, ?_, by simpa using hlen, by simp⟩, rfl⟩
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact hg
  · exact hl x hx

theorem submoduleMatrixBound_9 (k : ℕ) (h : submoduleMatrix_213 EvalEvalCondition (k + 1) ≤ submoduleMatrix_213 EvalEvalCondition k) : submoduleMatrix_213 EvalEvalCondition (k + 2) ≤ submoduleMatrix_213 EvalEvalCondition (k + 1) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨γ, ⟨l, hl, hlen, rfl⟩, rfl⟩
  cases l with
  | nil => exact Submodule.subset_span ⟨1, ⟨[], by simp, by simp, rfl⟩, rfl⟩
  | cons g l' =>
    have hg : g ∈ EvalEvalCondition := hl g (List.mem_cons_self ..)
    have hl' : ∀ x ∈ l', x ∈ EvalEvalCondition := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hlen' : l'.length ≤ k + 1 := by simpa using hlen
    have hm : matrixInProof_766 l'.prod ∈ submoduleMatrix_213 EvalEvalCondition k := h (Submodule.subset_span ⟨l'.prod, ⟨l', hl', hlen', rfl⟩, rfl⟩)
    have := submoduleMatrixBound_6 EvalEvalCondition hg k hm
    simpa [List.prod_cons, matrixIdentity_1095] using this

theorem submoduleMatrixBound_11 (j : ℕ) (h : submoduleMatrix_213 EvalEvalCondition (j + 1) ≤ submoduleMatrix_213 EvalEvalCondition j) : ∀ m, j ≤ m → submoduleMatrix_213 EvalEvalCondition m ≤ submoduleMatrix_213 EvalEvalCondition j := by
  have hs : ∀ m, j ≤ m → submoduleMatrix_213 EvalEvalCondition (m + 1) ≤ submoduleMatrix_213 EvalEvalCondition m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact h
    | succ m _ ih => exact submoduleMatrixBound_9 EvalEvalCondition m ih
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact (hs m hm).trans ih

theorem submoduleMatrixBound_7 : ∃ j ≤ n * n, submoduleMatrix_213 EvalEvalCondition (j + 1) ≤ submoduleMatrix_213 EvalEvalCondition j := by
  by_contra hc
  push_neg at hc
  have key : ∀ j, j ≤ n * n + 1 → j ≤ Module.finrank ℚ (submoduleMatrix_213 EvalEvalCondition j) := by
    intro j
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih =>
      intro hj
      have hlt : submoduleMatrix_213 EvalEvalCondition j < submoduleMatrix_213 EvalEvalCondition (j + 1) :=
        lt_of_le_not_ge (monotoneSubmoduleMatrix EvalEvalCondition (Nat.le_succ j)) (hc j (by omega))
      have := Submodule.finrank_lt_finrank_of_lt hlt
      have := ih (by omega)
      omega
  have h1 := key (n * n + 1) le_rfl
  have h2 : Module.finrank ℚ (submoduleMatrix_213 EvalEvalCondition (n * n + 1)) ≤ n * n := by
    have := Submodule.finrank_le (submoduleMatrix_213 EvalEvalCondition (n * n + 1))
    simpa [Module.finrank_matrix] using this
  omega

theorem submoduleMatrixBound_12 (m : ℕ) : submoduleMatrix_213 EvalEvalCondition m ≤ submoduleMatrix_213 EvalEvalCondition (n * n) := by
  obtain ⟨j, hj, h⟩ := submoduleMatrixBound_7 EvalEvalCondition
  rcases le_total m (n * n) with hm | hm
  · exact monotoneSubmoduleMatrix EvalEvalCondition hm
  · exact (submoduleMatrixBound_11 EvalEvalCondition j h m (hj.trans hm)).trans (monotoneSubmoduleMatrix EvalEvalCondition hj)

def subgroupInProof_100 (hs : ∀ g ∈ EvalEvalCondition, g⁻¹ ∈ EvalEvalCondition) : Subgroup (GL (Fin n) ℤ) where
  carrier := {γ | ∃ l : List (GL (Fin n) ℤ), (∀ g ∈ l, g ∈ EvalEvalCondition) ∧ l.prod = γ}
  mul_mem' := by
    rintro _ _ ⟨l, hl, rfl⟩ ⟨l', hl', rfl⟩
    refine ⟨l ++ l', ?_, by simp⟩
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hl x hx
    · exact hl' x hx
  one_mem' := ⟨[], by simp, rfl⟩
  inv_mem' := by
    rintro _ ⟨l, hl, rfl⟩
    refine ⟨(l.map (·⁻¹)).reverse, ?_, by simp [List.prod_inv_reverse]⟩
    intro x hx
    simp only [List.mem_reverse, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hs y (hl y hy)

theorem submoduleLeSubmoduleMatrix_2 (hs : ∀ g ∈ EvalEvalCondition, g⁻¹ ∈ EvalEvalCondition) :
    Submodule.span ℚ (matrixInProof_766 '' (Subgroup.closure EvalEvalCondition : Set (GL (Fin n) ℤ))) ≤ submoduleMatrix_213 EvalEvalCondition (n * n) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨γ, hγ, rfl⟩
  have hc : Subgroup.closure EvalEvalCondition ≤ subgroupInProof_100 EvalEvalCondition hs :=
    (Subgroup.closure_le _).2 fun g hg => ⟨[g], by simpa using hg, by simp⟩
  obtain ⟨l, hl, rfl⟩ := hc hγ
  exact submoduleMatrixBound_12 EvalEvalCondition l.length (Submodule.subset_span ⟨l.prod, ⟨l, hl, le_rfl, rfl⟩, rfl⟩)

theorem prodLePow_14 (b : ℕ) (l : List (GL (Fin n) ℤ)) (hl : ∀ g ∈ l, ∀ i j, |g.1 i j| ≤ b) :
    ∀ i j, |l.prod.1 i j| ≤ (((n * b + 1) ^ l.length : ℕ) : ℤ) := by
  induction l with
  | nil =>
    intro i j
    by_cases h : i = j <;> simp [h]
  | cons g l ih =>
    intro i j
    have ih' := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hg := hl g (List.mem_cons_self ..)
    rw [List.prod_cons, Units.val_mul, Matrix.mul_apply]
    calc |∑ r, g.1 i r * l.prod.1 r j| ≤ ∑ r, |g.1 i r * l.prod.1 r j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r : Fin n, ((b : ℤ) * (((n * b + 1) ^ l.length : ℕ) : ℤ)) := by
          apply Finset.sum_le_sum; intro r _; rw [abs_mul]
          exact mul_le_mul (hg i r) (ih' r j) (abs_nonneg _) (by positivity)
      _ ≤ (((n * b + 1) ^ (g :: l).length : ℕ) : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, List.length_cons, pow_succ]
          push_cast
          have : (0 : ℤ) ≤ ((n : ℤ) * b + 1) ^ l.length := by positivity
          nlinarith

end CMFieldPropertiesImpl

section Core
variable {n : ℕ}

theorem prodNeFactorial (EvalEvalCondition : Set (GL (Fin n) ℤ)) (hs : ∀ g ∈ EvalEvalCondition, g⁻¹ ∈ EvalEvalCondition) (b : ℕ)
    (hb : ∀ g ∈ EvalEvalCondition, ∀ i j, |g.1 i j| ≤ b) (T : Matrix (Fin n) (Fin n) ℤ) (B : ℕ)
    (hT : ∀ i j, |T i j| ≤ B) (hB : (n * b + 1) ^ (n * n) ≤ B)
    (hmem : T.map (Int.cast : ℤ → ℚ) ∈
      Submodule.span ℚ (matrixInProof_766 '' (Subgroup.closure EvalEvalCondition : Set (GL (Fin n) ℤ)))) :
    ∃ (s : Finset (GL (Fin n) ℤ)) (c : GL (Fin n) ℤ → ℚ), (∀ γ ∈ s, γ ∈ prodInProof_10 EvalEvalCondition (n * n) ∧
      ∃ d N : ℤ, d ≠ 0 ∧ |d| ≤ (((n * n).factorial * (n * n * B * B + 1) ^ (n * n) : ℕ) : ℤ) ∧
        |N| ≤ (((n * n).factorial * (n * n * B * B + 1) ^ (n * n) : ℕ) : ℤ) ∧ c γ = (N : ℚ) / d) ∧
      T.map (Int.cast : ℤ → ℚ) = ∑ γ ∈ s, c γ • matrixInProof_766 γ := by
  classical
  have hW : T.map (Int.cast : ℤ → ℚ) ∈ submoduleMatrix_213 EvalEvalCondition (n * n) := submoduleLeSubmoduleMatrix_2 EvalEvalCondition hs hmem
  obtain ⟨bs, hbs, hspanImpl, hli⟩ := exists_linearIndependent ℚ (matrixInProof_766 '' prodInProof_10 EvalEvalCondition (n * n))
  haveI : Finite bs := hli.finite
  letI : Fintype bs := Fintype.ofFinite bs
  have hch : ∀ m : bs, ∃ γ, γ ∈ prodInProof_10 EvalEvalCondition (n * n) ∧ matrixInProof_766 γ = m.1 := fun m => hbs m.2
  choose e he1 he2Impl using hch
  have hInjectiveEqToRingHom_2 : Function.Injective e := by
    intro m m' h
    apply Subtype.ext
    rw [← he2Impl m, ← he2Impl m', h]
  set v : bs → Matrix (Fin n) (Fin n) ℤ := fun m => (e m).1 with hvImpl
  have polynomialAeval_26 : (fun m => (v m).map (Int.cast : ℤ → ℚ)) = ((↑) : bs → Matrix (Fin n) (Fin n) ℚ) := by
    funext m; exact he2Impl m
  have hLinearIndependentCast : LinearIndependent ℚ fun m => (v m).map (Int.cast : ℤ → ℚ) := by rw [polynomialAeval_26]; exact hli
  have hByIdentity_63 : T.map (Int.cast : ℤ → ℚ) ∈ Submodule.span ℚ (Set.range fun m => (v m).map (Int.cast : ℤ → ℚ)) := by
    rw [polynomialAeval_26, Subtype.range_coe, hspanImpl]; exact hW
  have hvb : ∀ m p q, |v m p q| ≤ B := by
    intro m p q
    obtain ⟨l, hl, hlen, hle⟩ := he1 m
    have h1 := prodLePow_14 b l (fun g hg => hb g (hl g hg)) p q
    rw [hle] at h1
    have h2 : (n * b + 1) ^ l.length ≤ (n * b + 1) ^ (n * n) := Nat.pow_le_pow_right (by omega) hlen
    calc |v m p q| ≤ (((n * b + 1) ^ l.length : ℕ) : ℤ) := h1
      _ ≤ (B : ℤ) := by exact_mod_cast h2.trans hB
  obtain ⟨d, N, hd, hdb, hMulIdentityEqSqrt, hrep⟩ := existsCardFactorial_4 v T B hvb hT hLinearIndependentCast hByIdentity_63
  have hk : Fintype.card bs ≤ n * n := by
    have := hli.fintype_card_le_finrank
    simpa [Module.finrank_matrix] using this
  have hH : (Fintype.card bs).factorial * (n * n * B * B) ^ Fintype.card bs ≤
      (n * n).factorial * (n * n * B * B + 1) ^ (n * n) := by
    apply Nat.mul_le_mul (Nat.factorial_le hk)
    calc (n * n * B * B) ^ Fintype.card bs ≤ (n * n * B * B + 1) ^ Fintype.card bs :=
          Nat.pow_le_pow_left (Nat.le_succ _) _
      _ ≤ (n * n * B * B + 1) ^ (n * n) := Nat.pow_le_pow_right (Nat.succ_pos _) hk
  have hHImpl : (((Fintype.card bs).factorial * (n * n * B * B) ^ Fintype.card bs : ℕ) : ℤ) ≤
      (((n * n).factorial * (n * n * B * B + 1) ^ (n * n) : ℕ) : ℤ) := by exact_mod_cast hH
  let c : GL (Fin n) ℤ → ℚ := fun γ => if h : ∃ m, e m = γ then (N h.choose : ℚ) / d else 0
  have hce : ∀ m, c (e m) = (N m : ℚ) / d := by
    intro m
    have h : ∃ m', e m' = e m := ⟨m, rfl⟩
    simp only [c, dif_pos h]
    rw [hInjectiveEqToRingHom_2 h.choose_spec]
  refine ⟨Finset.univ.image e, c, ?_, ?_⟩
  · intro γ hγ
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.1 hγ
    exact ⟨he1 m, d, N m, hd, hdb.trans hHImpl, (hMulIdentityEqSqrt m).trans hHImpl, hce m⟩
  · rw [Finset.sum_image fun x _ y _ h => hInjectiveEqToRingHom_2 h, hrep]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hce m, show (v m).map (Int.cast : ℤ → ℚ) = matrixInProof_766 (e m) from rfl]

end Core

section Num

theorem powLeAck_15 (z : ℕ) : 2 ^ z ≤ ack 3 z := by
  rw [ack_three]
  have h1 : 2 ^ (z + 3) = 8 * 2 ^ z := by ring
  have h2 : 1 ≤ 2 ^ z := Nat.one_le_two_pow
  omega

theorem addLePow_192 (x : ℕ) (hx : 10 ≤ x) : 3 * (x * x + 1) + 2 ≤ 2 ^ x := by
  induction x, hx using Nat.le_induction with
  | base => norm_num
  | succ x hx ih =>
    rw [pow_succ]
    nlinarith

theorem factorialLeAck_3 (x : ℕ) (hx : 10 ≤ x) :
    (x * x).factorial * (x * x * ((x * x + 1) ^ (x * x)) * ((x * x + 1) ^ (x * x)) + 1) ^ (x * x) ≤
      ack 3 (ack 3 (ack 3 x)) := by
  set y := x * x + 1 with hy
  set B := y ^ (x * x) with hB
  have hy1 : 1 ≤ y := by omega
  have hxy : x * x ≤ y := by omega
  have hB1 : 1 ≤ B := Nat.one_le_pow _ _ hy1
  have hBy : B ≤ y ^ y := Nat.pow_le_pow_right hy1 hxy
  have h1 : x * x * B * B + 1 ≤ y ^ (2 * y + 1) := by
    have : x * x * B * B + 1 ≤ y * B * B := by
      have : 1 ≤ B * B := Nat.one_le_iff_ne_zero.2 (by positivity)
      nlinarith
    calc x * x * B * B + 1 ≤ y * B * B := this
      _ ≤ y * y ^ y * y ^ y := by gcongr
      _ = y ^ (2 * y + 1) := by ring
  have h2 : (x * x * B * B + 1) ^ (x * x) ≤ y ^ ((2 * y + 1) * y) := by
    calc (x * x * B * B + 1) ^ (x * x) ≤ (y ^ (2 * y + 1)) ^ (x * x) := Nat.pow_le_pow_left h1 _
      _ ≤ (y ^ (2 * y + 1)) ^ y := Nat.pow_le_pow_right (Nat.one_le_pow _ _ hy1) hxy
      _ = y ^ ((2 * y + 1) * y) := by rw [← pow_mul]
  have h3 : (x * x).factorial ≤ y ^ y :=
    (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left hxy _).trans (Nat.pow_le_pow_right hy1 hxy))
  have h4 : (x * x).factorial * (x * x * B * B + 1) ^ (x * x) ≤ y ^ (y + (2 * y + 1) * y) := by
    rw [pow_add]; exact Nat.mul_le_mul h3 h2
  have h5 : y ^ (y + (2 * y + 1) * y) ≤ 2 ^ (y * (y + (2 * y + 1) * y)) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
  have h6Impl : y * (y + (2 * y + 1) * y) ≤ 2 ^ (3 * y + 2) := by
    have hyyImpl : y ≤ 2 ^ y := (Nat.lt_two_pow_self).le
    have : y * (y + (2 * y + 1) * y) ≤ 4 * (y * y * y) := by nlinarith
    calc y * (y + (2 * y + 1) * y) ≤ 4 * (y * y * y) := this
      _ ≤ 4 * (2 ^ y * 2 ^ y * 2 ^ y) := by gcongr
      _ = 2 ^ (3 * y + 2) := by ring
  have h7 : 3 * y + 2 ≤ 2 ^ x := addLePow_192 x hx
  calc (x * x).factorial * (x * x * B * B + 1) ^ (x * x) ≤ 2 ^ (y * (y + (2 * y + 1) * y)) := h4.trans h5
    _ ≤ 2 ^ (2 ^ (2 ^ x)) := Nat.pow_le_pow_right (by norm_num)
        (h6Impl.trans (Nat.pow_le_pow_right (by norm_num) h7))
    _ ≤ ack 3 (ack 3 (ack 3 x)) := by
        refine (powLeAck_15 _).trans (ack_mono_right 3 ?_)
        refine (Nat.pow_le_pow_right (by norm_num) (powLeAck_15 x)).trans ?_
        exact powLeAck_15 _

end Num

section Final

theorem polynomialCoeff_8 (K : ℕ) (d N : ℤ) (hd : d ≠ 0) (hFinrankLeFactorial : |d| ≤ K) (extInProof_15 : |N| ≤ K) (hK : 1 ≤ K) :
    IsAlgebraicSubringCondition K ((N : ℚ) / d) := by
  refine ⟨Polynomial.C d * Polynomial.X - Polynomial.C N, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun P => Polynomial.coeff P 1) h
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_zero] at h1
    simp at h1
    exact hd h1
  · have : (Polynomial.C d * Polynomial.X - Polynomial.C N).natDegree ≤ 1 := by compute_degree
    omega
  · intro i
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    split_ifs with h1 h0
    · exact absurd (h1.symm.trans h0) (by norm_num)
    · simpa using hFinrankLeFactorial
    · simpa using extInProof_15
    · simp
  · have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
    rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C]
    simp only [algebraMap_int_eq, eq_intCast]
    field_simp
    simp

theorem ackBound_53 (x : ℕ) : ack 3 (ack 3 (ack 3 x)) ≤ A 9 x := by
  have hidImpl : id ≤ ack 6 := fun y => (lt_ack_right 6 y).le
  have hm : Monotone (ack 6) := ack_mono_right 6
  have h3 : ack 3 (ack 3 (ack 3 x)) ≤ (ack 6)^[3] x := by
    show ack 3 (ack 3 (ack 3 x)) ≤ ack 6 (ack 6 (ack 6 x))
    calc ack 3 (ack 3 (ack 3 x)) ≤ ack 6 (ack 3 (ack 3 x)) := ack_mono_left _ (by norm_num)
      _ ≤ ack 6 (ack 6 (ack 3 x)) := hm (ack_mono_left _ (by norm_num))
      _ ≤ ack 6 (ack 6 (ack 6 x)) := hm (hm (ack_mono_left _ (by norm_num)))
  have e : (ack 6)^[9] x = (ack 6)^[3] ((ack 6)^[6] x) := by rw [← Function.iterate_add_apply]
  unfold A; rw [e]
  exact h3.trans (hm.iterate 3 (Function.id_le_iterate_of_id_le hidImpl 6 x))

theorem yBound_8 {F : ℕ → ℕ} (g : submoduleCompletion F) (y : ℕ) : y ≤ F y := by
  have hidImpl : id ≤ ack 6 := fun y => (lt_ack_right 6 y).le
  exact (Function.id_le_iterate_of_id_le hidImpl 9 y).trans (g.le y)

theorem yBoundIterateAddApplyLe {F : ℕ → ℕ} (g : submoduleCompletion F) (R : ℕ) : F (F R) ≤ casesZero F R := by
  have hidImpl : id ≤ F := fun y => yBound_8 g y
  have e : F^[99] R = F^[97] (F^[2] R) := by rw [← Function.iterate_add_apply]
  unfold casesZero; rw [e]
  exact Function.id_le_iterate_of_id_le hidImpl 97 _

theorem genRed (F G : ℕ → ℕ) (g : submoduleCompletion F) (hG : ∀ R, casesZero F R ≤ G R) (red : SubmoduleIsHomogeneousCondition F)
    (toLexIdentity : PureShimura.IntegralExpansions.ValuationPrimesSubmoduleCondition) : ValuationPrimesSubmoduleCondition G := by
  intro D M R hSd basisInProof_18 hTi i
  obtain ⟨containsSpecialLinearLog, argumentInProof_2, hy⟩ := hSd
  obtain ⟨hn, hc⟩ := argumentInProof_2
  have gen := (red D R ⟨containsSpecialLinearLog, ⟨hn, hc⟩, hy⟩).2.2 M basisInProof_18.1 basisInProof_18.2.2
  have castAddInProof_7 : R ≤ F R := yBound_8 g R
  have hPowLeS_5 : 10 ≤ F R := by unfold ContainsSpecialLinearImpl at containsSpecialLinearLog; omega
  have hnx : D.n ≤ F R := hn.trans castAddInProof_7
  let EvalEvalCondition : Set (PureShimura.memPts D.n) := {γ | γ ∈ D.subMembership M ∧ subringMvPolynomial (F R) γ}
  have hs : ∀ g ∈ EvalEvalCondition, g⁻¹ ∈ EvalEvalCondition := fun g hg =>
    ⟨inv_mem hg.1, fun a b => ⟨(hg.2 a b).2, by simpa using (hg.2 a b).1⟩⟩
  have hb : ∀ g ∈ EvalEvalCondition, ∀ a b, |g.1 a b| ≤ F R := fun g hg a b => (hg.2 a b).1
  have hT' : PureShimura.ad D.L ℚ (Pi.single i 1) = (D.L.c i).map (Int.cast : ℤ → ℚ) := by
    first
    | simp [PureShimura.ad, Pi.single_apply]
    | (unfold PureShimura.ad; simp [Pi.single_apply])
  have hmem : (D.L.c i).map (Int.cast : ℤ → ℚ) ∈
      Submodule.span ℚ (matrixInProof_766 '' (Subgroup.closure EvalEvalCondition : Set (PureShimura.memPts D.n))) := by
    rw [← hT']
    refine Submodule.span_mono ?_ (toLexIdentity D M basisInProof_18.1 basisInProof_18.2.1 hTi (Pi.single i 1))
    first
    | exact Set.image_mono fun γ hγ => gen.1 hγ
    | (rintro _ ⟨γ, hγ, rfl⟩; exact ⟨γ, gen.1 hγ, rfl⟩)
  have hxx : F R ≤ F R * F R + 1 := by nlinarith
  have hAevalIdentity_71 : F R * F R + 1 ≤ (F R * F R + 1) ^ (F R * F R) :=
    Nat.le_self_pow (by positivity) _
  have hEqInProof_35 : ∀ p q, |D.L.c i p q| ≤ (((F R * F R + 1) ^ (F R * F R) : ℕ) : ℤ) := by
    intro p q
    have h1 : R ≤ (F R * F R + 1) ^ (F R * F R) := castAddInProof_7.trans (hxx.trans hAevalIdentity_71)
    exact (hc i p q).trans (by exact_mod_cast h1)
  have hBBound_6 : (D.n * F R + 1) ^ (D.n * D.n) ≤ (F R * F R + 1) ^ (F R * F R) := by
    have h1 : D.n * F R + 1 ≤ F R * F R + 1 := by have := Nat.mul_le_mul_right (F R) hnx; omega
    have h2 : D.n * D.n ≤ F R * F R := Nat.mul_le_mul hnx hnx
    exact (Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right (by omega) h2)
  obtain ⟨s, c, hscImpl, heq⟩ := prodNeFactorial EvalEvalCondition hs (F R) hb (D.L.c i) _ hEqInProof_35 hBBound_6 hmem
  set submoduleInProof_39 := (F R * F R + 1) ^ (F R * F R) with submoduleInProof_716
  have hH : (D.n * D.n).factorial * (D.n * D.n * submoduleInProof_39 * submoduleInProof_39 + 1) ^ (D.n * D.n) ≤ G R := by
    have h2 : D.n * D.n ≤ F R * F R := Nat.mul_le_mul hnx hnx
    have h3 : D.n * D.n * submoduleInProof_39 * submoduleInProof_39 + 1 ≤ F R * F R * submoduleInProof_39 * submoduleInProof_39 + 1 := by
      have := Nat.mul_le_mul_right submoduleInProof_39 (Nat.mul_le_mul_right submoduleInProof_39 h2); omega
    calc (D.n * D.n).factorial * (D.n * D.n * submoduleInProof_39 * submoduleInProof_39 + 1) ^ (D.n * D.n)
        ≤ (F R * F R).factorial * (F R * F R * submoduleInProof_39 * submoduleInProof_39 + 1) ^ (F R * F R) :=
          Nat.mul_le_mul (Nat.factorial_le h2)
            ((Nat.pow_le_pow_left h3 _).trans (Nat.pow_le_pow_right (by omega) h2))
      _ ≤ ack 3 (ack 3 (ack 3 (F R))) := factorialLeAck_3 (F R) hPowLeS_5
      _ ≤ A 9 (F R) := ackBound_53 (F R)
      _ ≤ F (F R) := g.le (F R)
      _ ≤ casesZero F R := yBoundIterateAddApplyLe g R
      _ ≤ G R := hG R
  have expInProof_149 : 1 ≤ (D.n * D.n).factorial * (D.n * D.n * submoduleInProof_39 * submoduleInProof_39 + 1) ^ (D.n * D.n) :=
    Nat.mul_pos (Nat.factorial_pos _) (pow_pos (Nat.succ_pos _) _)
  refine ⟨s, c, fun γ hγ => ?_, ?_⟩
  · obtain ⟨⟨l, hl, _, rfl⟩, d, N, hd, hdb, hMulIdentityEqSqrt, hSBound_12⟩ := hscImpl γ hγ
    refine ⟨(D.subMembership M).list_prod_mem fun g hg => (hl g hg).1, ?_⟩
    rw [hSBound_12]
    have cardFinset : ((((D.n * D.n).factorial * (D.n * D.n * submoduleInProof_39 * submoduleInProof_39 + 1) ^ (D.n * D.n) : ℕ) : ℤ)) ≤ (G R : ℤ) := by
      exact_mod_cast hH
    exact polynomialCoeff_8 (G R) d N hd (hdb.trans cardFinset) (hMulIdentityEqSqrt.trans cardFinset) (expInProof_149.trans hH)
  · rw [hT', heq]
    rfl

theorem genRedLeRfl (F : ℕ → ℕ) (g : submoduleCompletion F) (red : SubmoduleIsHomogeneousCondition F) (toLexIdentity : PureShimura.IntegralExpansions.ValuationPrimesSubmoduleCondition) : ValuationPrimesSubmoduleCondition (casesZero F) :=
  genRed F (casesZero F) g (fun _ => le_rfl) red toLexIdentity

end Final

end PureShimuraBounds.M.CongruenceGeneration

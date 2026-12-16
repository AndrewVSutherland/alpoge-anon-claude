import P.AbcPolynomialMethod.SubspaceTheoremEstimates.Kappa38
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic Arithmetic.Roth.Subspace
open _root_.NumberField Matrix Function

namespace MapUpdateAddMapUpdateSmulTheory

variable {K : Type} [Field K] {n k m : ℕ}

def finSumFinEquivFinCongr_3 (h : k + m = n) : Fin k ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr h)

def elimInProof_95 {X : Type} (h : k + m = n) (f : Fin k → X) (g : Fin m → X) : Fin n → X :=
  fun i => Sum.elim f g ((finSumFinEquivFinCongr_3 h).symm i)

theorem elimIdentity_49 {X : Type} (h : k + m = n) (f : Fin k → X) (g : Fin m → X) (a : Fin k) :
    elimInProof_95 h f g (finSumFinEquivFinCongr_3 h (Sum.inl a)) = f a := by
  simp [elimInProof_95]

theorem elimIdentity_59 {X : Type} (h : k + m = n) (f : Fin k → X) (g : Fin m → X) (a : Fin m) :
    elimInProof_95 h f g (finSumFinEquivFinCongr_3 h (Sum.inr a)) = g a := by
  simp [elimInProof_95]

theorem elimEqUpdate_2 {X : Type} [DecidableEq (Fin m)] (h : k + m = n) (f : Fin k → X)
    (g : Fin m → X) (j : Fin m) (x : X) :
    elimInProof_95 h f (update g j x) = update (elimInProof_95 h f g) (finSumFinEquivFinCongr_3 h (Sum.inr j)) x := by
  funext i
  obtain ⟨t, rfl⟩ := (finSumFinEquivFinCongr_3 h).surjective i
  rcases t with a | a
  · rw [elimIdentity_49, update_of_ne (by simp), elimIdentity_49]
  · rw [elimIdentity_59]
    by_cases ha : a = j
    · subst ha
      simp
    · rw [update_of_ne ha, update_of_ne (by simpa using ha), elimIdentity_59]

theorem injectiveElim_2 {X : Type} (h : k + m = n) {f : Fin k → X} {g : Fin m → X}
    (hf : Injective f) (hg : Injective g) (hfg : ∀ a b, f a ≠ g b) : Injective (elimInProof_95 h f g) := by
  intro i j hij
  obtain ⟨x, rfl⟩ := (finSumFinEquivFinCongr_3 h).surjective i
  obtain ⟨y, rfl⟩ := (finSumFinEquivFinCongr_3 h).surjective j
  congr 1
  rcases x with a | a <;> rcases y with b | b <;>
    simp only [elimIdentity_49, elimIdentity_59] at hij
  · rw [hf hij]
  · exact absurd hij (hfg a b)
  · exact absurd hij.symm (hfg b a)
  · rw [hg hij]

theorem notInjectiveElim {X : Type} (h : k + m = n) {f : Fin k → X} {g : Fin m → X}
    (a : Fin k) (b : Fin m) (hab : f a = g b) : ¬ Injective (elimInProof_95 h f g) := fun hinj =>
  Sum.inl_ne_inr ((finSumFinEquivFinCongr_3 h).injective (hinj (by rw [elimIdentity_49, elimIdentity_59, hab])))

theorem matrixEqZero_90 (u : Fin n → Fin n → K) {γ : Fin n → Fin n} (hγ : ¬ Injective γ) :
    (Matrix.of (u ∘ γ)).det = 0 := by
  obtain ⟨i, j, hij, hNeInProof⟩ : ∃ i j, γ i = γ j ∧ i ≠ j := by
    by_contra hc
    push Not at hc
    exact hγ hc
  exact det_zero_of_row_eq hNeInProof (by funext l; simp [hij])

theorem matrixNeZero_37 {u : Fin n → Fin n → K} (hu : LinearIndependent K u) {γ : Fin n → Fin n}
    (hγ : Injective γ) : (Matrix.of (u ∘ γ)).det ≠ 0 := by
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective γ (Finite.injective_iff_bijective.mp hγ)
  have hM : Matrix.of (u ∘ γ) = (Matrix.of u).submatrix σ id := rfl
  have hunit : IsUnit (Matrix.of u) := Matrix.linearIndependent_rows_iff_isUnit.mp hu
  rw [hM, det_permute]
  refine mul_ne_zero ?_ ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]

def matrixElim_10 (h : k + m = n) (w : Fin k → Fin n → K) (v : Fin m → Fin n → K) : K :=
  (Matrix.of (elimInProof_95 h w v)).det

theorem matrixElimEqUpdateRow [DecidableEq (Fin m)] (h : k + m = n) (w : Fin k → Fin n → K)
    (v : Fin m → Fin n → K) (j : Fin m) (x : Fin n → K) :
    matrixElim_10 h w (update v j x) =
      (updateRow (Matrix.of (elimInProof_95 h w v)) (finSumFinEquivFinCongr_3 h (Sum.inr j)) x).det := by
  rw [matrixElim_10, elimEqUpdate_2]
  rfl

def toFunMatrixElim (h : k + m = n) (w : Fin k → Fin n → K) : (Fin n → K) [⋀^Fin m]→ₗ[K] K where
  toFun v := matrixElim_10 h w v
  map_update_add' v j x y := by
    rw [matrixElimEqUpdateRow, matrixElimEqUpdateRow, matrixElimEqUpdateRow, det_updateRow_add]
  map_update_smul' v j c x := by
    rw [matrixElimEqUpdateRow, matrixElimEqUpdateRow, det_updateRow_smul, smul_eq_mul]
  map_eq_zero_of_eq' v i j hvImpl hij := by
    refine det_zero_of_row_eq (i := finSumFinEquivFinCongr_3 h (Sum.inr i)) (j := finSumFinEquivFinCongr_3 h (Sum.inr j))
      (by simpa using hij) ?_
    show elimInProof_95 h w v _ = elimInProof_95 h w v _
    rw [elimIdentity_59, elimIdentity_59, hvImpl]

theorem matrixElimEqMatrix (h : k + m = n) (u : Fin n → Fin n → K) (α : Fin k → Fin n)
    (β : Fin m → Fin n) :
    matrixElim_10 h (fun a => u (α a)) (fun b => u (β b)) = (Matrix.of (u ∘ elimInProof_95 h α β)).det := by
  unfold matrixElim_10
  congr 1
  ext i j
  obtain ⟨t, rfl⟩ := (finSumFinEquivFinCongr_3 h).surjective i
  rcases t with a | a <;> simp [Matrix.of_apply, elimIdentity_49, elimIdentity_59]

theorem matrixElimEqZero (h : k + m = n) (u : Fin n → Fin n → K) {α : Fin k → Fin n}
    {β : Fin m → Fin n} (a : Fin k) (b : Fin m) (hab : α a = β b) :
    matrixElim_10 h (fun a => u (α a)) (fun b => u (β b)) = 0 := by
  rw [matrixElimEqMatrix]
  exact matrixEqZero_90 u (notInjectiveElim h a b hab)

theorem matrixElimNeZero (h : k + m = n) {u : Fin n → Fin n → K} (hu : LinearIndependent K u)
    {α : Fin k → Fin n} {β : Fin m → Fin n} (hα : Injective α) (hβ : Injective β)
    (hαβ : ∀ a b, α a ≠ β b) : matrixElim_10 h (fun a => u (α a)) (fun b => u (β b)) ≠ 0 := by
  rw [matrixElimEqMatrix]
  exact matrixNeZero_37 hu (injectiveElim_2 h hα hβ hαβ)

theorem injectiveInProof_58 {s : ℕ} (I : Fin (n.choose s)) : Injective (cardOrderEmbOfFin n s I) := by
  unfold cardOrderEmbOfFin
  exact (Finset.orderEmbOfFin _ _).injective

theorem rangeEqCard_2 {s : ℕ} (I : Fin (n.choose s)) :
    Set.range (cardOrderEmbOfFin n s I) = ↑((cardInProof_11 n s).symm I).1 := by
  unfold cardOrderEmbOfFin
  exact Finset.range_orderEmbOfFin _ _

theorem iEqJ_13 {s : ℕ} {I J : Fin (n.choose s)}
    (hIJ : ∀ c, cardOrderEmbOfFin n s I c ∈ Set.range (cardOrderEmbOfFin n s J)) : I = J := by
  have hsub : ((cardInProof_11 n s).symm I).1 ⊆ ((cardInProof_11 n s).symm J).1 := by
    intro x hx
    have hx' : x ∈ Set.range (cardOrderEmbOfFin n s I) := by
      rw [rangeEqCard_2]
      exact Finset.mem_coe.mpr hx
    obtain ⟨c, rfl⟩ := hx'
    have hc := hIJ c
    rw [rangeEqCard_2] at hc
    exact Finset.mem_coe.mp hc
  have heq := Finset.eq_of_subset_of_card_le hsub
    (by rw [((cardInProof_11 n s).symm I).2, ((cardInProof_11 n s).symm J).2])
  exact (cardInProof_11 n s).symm.injective (Subtype.ext heq)

theorem existsEquivPerm_7 {b : Fin m → Fin n} (hb : Injective b) :
    ∃ (I : Fin (n.choose m)) (σ : Equiv.Perm (Fin m)), ∀ c, b c = cardOrderEmbOfFin n m I (σ c) := by
  classical
  let S : cardInProof_27 n m := ⟨Finset.univ.image b, by
    rw [Finset.card_image_of_injective _ hb, Finset.card_univ, Fintype.card_fin]⟩
  have hr : Set.range (cardOrderEmbOfFin n m (cardInProof_11 n m S)) = Set.range b := by
    rw [rangeEqCard_2, Equiv.symm_apply_apply]
    simp [S]
  have hmem : ∀ c, ∃ d, cardOrderEmbOfFin n m (cardInProof_11 n m S) d = b c := fun c => by
    have hc : b c ∈ Set.range (cardOrderEmbOfFin n m (cardInProof_11 n m S)) := hr ▸ Set.mem_range_self c
    exact hc
  choose σ₀ hValuationGt using hmem
  have hinj : Injective σ₀ := fun c c' hcc => hb (by rw [← hValuationGt c, ← hValuationGt c', hcc])
  exact ⟨cardInProof_11 n m S, Equiv.ofBijective σ₀ (Finite.injective_iff_bijective.mp hinj),
    fun c => (hValuationGt c).symm⟩

theorem singleIdentity_84 (I : Fin (n.choose m)) :
    dimInProof_4 (fun c => (Pi.single (cardOrderEmbOfFin n m I c) 1 : Fin n → K)) = Pi.single I 1 := by
  classical
  funext J
  by_cases hJImpl : J = I
  · subst hJImpl
    have h1 : (Matrix.of fun a b => (Pi.single (cardOrderEmbOfFin n m J b) (1 : K) : Fin n → K)
        (cardOrderEmbOfFin n m J a)) = 1 := by
      ext a b
      by_cases hab : a = b
      · subst hab
        simp
      · simp [Pi.single_apply, (injectiveInProof_58 J).eq_iff, hab, Ne.symm hab]
    simp only [dimInProof_4, h1, det_one, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hJImpl]
    obtain ⟨c, hc⟩ : ∃ c, cardOrderEmbOfFin n m I c ∉ Set.range (cardOrderEmbOfFin n m J) := by
      by_contra hcon
      push Not at hcon
      exact hJImpl (iEqJ_13 hcon).symm
    exact det_eq_zero_of_column_eq_zero c fun a =>
      Pi.single_eq_of_ne (fun hac => hc ⟨a, hac⟩) _

def matrixElimSingle (h : k + m = n) (w : Fin k → Fin n → K) : Fin (n.choose m) → K :=
  fun J => matrixElim_10 h w fun a => Pi.single (cardOrderEmbOfFin n m J a) 1

def matrixDetRowAlternating_4 (I : Fin (n.choose m)) : (Fin n → K) [⋀^Fin m]→ₗ[K] K :=
  (Matrix.detRowAlternating : (Fin m → K) [⋀^Fin m]→ₗ[K] K).compLinearMap
    (LinearMap.funLeft K K (cardOrderEmbOfFin n m I))

theorem dimIdentity_33 (I : Fin (n.choose m)) (v : Fin m → Fin n → K) :
    matrixDetRowAlternating_4 I v = dimInProof_4 v I := by
  rw [dimInProof_4, ← det_transpose]
  rfl

theorem sumIdentity_339 {ι : Type} (s : Finset ι) (f : ι → (Fin n → K) [⋀^Fin m]→ₗ[K] K)
    (v : Fin m → Fin n → K) : (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, AlternatingMap.add_apply, ih]

theorem dimEqMatrixElim (h : k + m = n) (w : Fin k → Fin n → K) (v : Fin m → Fin n → K) :
    matrixElimSingle h w ⬝ᵥ dimInProof_4 v = matrixElim_10 h w v := by
  classical
  have key : (∑ I, matrixElimSingle h w I • matrixDetRowAlternating_4 I) = toFunMatrixElim h w := by
    refine (Pi.basisFun K (Fin n)).ext_alternating fun b hb => ?_
    simp only [Pi.basisFun_apply]
    obtain ⟨I, σ, hσ⟩ := existsEquivPerm_7 hb
    have hvImpl : (fun c => (Pi.single (b c) (1 : K) : Fin n → K)) =
        (fun c => (Pi.single (cardOrderEmbOfFin n m I c) (1 : K) : Fin n → K)) ∘ σ := by
      funext c
      simp [hσ]
    rw [hvImpl, AlternatingMap.map_perm, AlternatingMap.map_perm]
    congr 1
    rw [sumIdentity_339]
    simp only [AlternatingMap.smul_apply, dimIdentity_33, singleIdentity_84, smul_eq_mul,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  have hvImpl := congrArg (fun f : (Fin n → K) [⋀^Fin m]→ₗ[K] K => f v) key
  simp only [sumIdentity_339, AlternatingMap.smul_apply, dimIdentity_33, smul_eq_mul] at hvImpl
  exact hvImpl

def cardInProof_72 (h : k + m = n) : cardInProof_27 n m ≃ cardInProof_27 n k where
  toFun S := ⟨S.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, S.2]; omega⟩
  invFun S := ⟨S.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, S.2]; omega⟩
  left_inv S := Subtype.ext (compl_compl _)
  right_inv S := Subtype.ext (compl_compl _)

def cardInProof_83 (h : k + m = n) : Fin (n.choose m) ≃ Fin (n.choose k) :=
  (cardInProof_11 n m).symm.trans ((cardInProof_72 h).trans (cardInProof_11 n k))

theorem rangeIdentity_122 (h : k + m = n) (J : Fin (n.choose m)) :
    Set.range (cardOrderEmbOfFin n k (cardInProof_83 h J)) = (Set.range (cardOrderEmbOfFin n m J))ᶜ := by
  rw [rangeEqCard_2, rangeEqCard_2]
  simp [cardInProof_83, cardInProof_72]

theorem dimIdentity_20 (h : k + m = n) (w : Fin k → Fin n → K) (J : Fin (n.choose m)) :
    ∃ ε : K, (ε = 1 ∨ ε = -1) ∧ matrixElimSingle h w J = ε * dimInProof_4 w (cardInProof_83 h J) := by
  classical
  have hdisj : ∀ a b, cardOrderEmbOfFin n k (cardInProof_83 h J) a ≠ cardOrderEmbOfFin n m J b := by
    intro a b hab
    have h1 : cardOrderEmbOfFin n k (cardInProof_83 h J) a ∈ (Set.range (cardOrderEmbOfFin n m J))ᶜ := by
      rw [← rangeIdentity_122 h]
      exact ⟨a, rfl⟩
    exact h1 ⟨b, hab.symm⟩
  have hinj : Injective (elimInProof_95 h (cardOrderEmbOfFin n k (cardInProof_83 h J)) (cardOrderEmbOfFin n m J)) :=
    injectiveElim_2 h (injectiveInProof_58 _) (injectiveInProof_58 _) hdisj
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)
  let M : Matrix (Fin n) (Fin n) K :=
    Matrix.of (elimInProof_95 h w fun a => Pi.single (cardOrderEmbOfFin n m J a) 1)
  have hAddBound_18 : (M.submatrix id τ).submatrix (finSumFinEquivFinCongr_3 h) (finSumFinEquivFinCongr_3 h) =
      Matrix.fromBlocks (Matrix.of fun a b => w a (cardOrderEmbOfFin n k (cardInProof_83 h J) b))
        (Matrix.of fun a b => w a (cardOrderEmbOfFin n m J b)) 0 1 := by
    ext (a | a) (b | b)
    · simp [M, τ, elimIdentity_49]
    · simp [M, τ, elimIdentity_49, elimIdentity_59]
    · simp [M, τ, elimIdentity_49, elimIdentity_59, Pi.single_apply, hdisj b a]
    · by_cases hab : a = b
      · subst hab
        simp [M, τ, elimIdentity_59]
      · simp [M, τ, elimIdentity_59, Pi.single_apply, (injectiveInProof_58 J).eq_iff, hab,
          Ne.symm hab, Matrix.one_apply]
  have hdetImpl : ((Equiv.Perm.sign τ : ℤ) : K) * M.det = dimInProof_4 w (cardInProof_83 h J) := by
    rw [← det_permute', ← det_submatrix_equiv_self (finSumFinEquivFinCongr_3 h), hAddBound_18, det_fromBlocks_zero₂₁,
      det_one, mul_one, dimInProof_4, ← det_transpose]
    rfl
  have hsq : ((Equiv.Perm.sign τ : ℤ) : K) * ((Equiv.Perm.sign τ : ℤ) : K) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  refine ⟨((Equiv.Perm.sign τ : ℤ) : K), ?_, ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> simp [hs]
  · rw [← hdetImpl, ← mul_assoc, hsq, one_mul]
    rfl

section Height
variable [NumberField K]

theorem affineHeightIdentity_10 {a b : ℕ} (c : Fin a ≃ Fin b) (ε : Fin a → K)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (x : Fin b → K) :
    affineHeight (fun i => ε i * x (c i)) = affineHeight x := by
  have habs : ∀ (f : AbsoluteValue K ℝ) i, f (ε i * x (c i)) = f (x (c i)) := by
    intro f i
    rcases hε i with he | he <;> simp [he, AbsoluteValue.map_neg]
  have h1 : ∀ w : InfinitePlace K, infiniteNorm w (fun i => ε i * x (c i)) = infiniteNorm w x := by
    intro w
    unfold infiniteNorm
    simp only [InfinitePlace.coe_apply, habs]
    exact c.iSup_comp (g := fun j => w.1 (x j))
  have h2 : ∀ v : FinitePlace K, finiteNorm v (fun i => ε i * x (c i)) = finiteNorm v x := by
    intro v
    unfold finiteNorm
    simp only [FinitePlace.coe_apply, habs]
    exact c.iSup_comp (g := fun j => v.val (x j))
  simp only [affineHeight, relativeLogHeight, h1, h2]

end Height

theorem univEqSub (n k : ℕ) :
    (Finset.univ.filter fun i : Fin n => k ≤ i.val).card = n - k := by
  have hmapImpl : (Finset.univ.filter fun i : Fin n => k ≤ i.val).map Fin.valEmbedding =
      Finset.Ico k n := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hi, i.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨x, h2⟩, h1, rfl⟩
  rw [← Finset.card_map, hmapImpl, Nat.card_Ico]

theorem linearIndependentGtDim (h : k + m = n) {u : Fin n → Fin n → K}
    (hu : LinearIndependent K u) :
    LinearIndependent K (fun J : cardInProof_27 n m => dimInProof_4 fun a => u (J.1.orderEmbOfFin J.2 a)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg S
  have hφ := congrArg (fun z => matrixElimSingle h (fun a => u ((cardInProof_72 h S).1.orderEmbOfFin
    (cardInProof_72 h S).2 a)) ⬝ᵥ z) hg
  simp only [dotProduct_sum, dotProduct_smul, dotProduct_zero, dimEqMatrixElim,
    smul_eq_mul] at hφ
  have hcSImpl : ∀ x, x ∈ (cardInProof_72 h S).1 ↔ x ∉ S.1 := fun x => Finset.mem_compl
  rw [Finset.sum_eq_single S] at hφ
  · refine (mul_eq_zero.mp hφ).resolve_right (matrixElimNeZero h hu
      (Finset.orderEmbOfFin _ _).injective (Finset.orderEmbOfFin _ _).injective fun a b hab => ?_)
    have ha := (hcSImpl _).mp
      (Finset.orderEmbOfFin_mem (cardInProof_72 h S).1 (cardInProof_72 h S).2 a)
    exact ha (by rw [hab]; exact Finset.orderEmbOfFin_mem S.1 S.2 b)
  · intro T _ hTS
    obtain ⟨t, htT, htS⟩ : ∃ t ∈ T.1, t ∉ S.1 := by
      by_contra hcon
      push Not at hcon
      exact hTS (Subtype.ext (Finset.eq_of_subset_of_card_le hcon (by rw [S.2, T.2])))
    have ht1Impl : t ∈ Set.range ((cardInProof_72 h S).1.orderEmbOfFin (cardInProof_72 h S).2) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr ((hcSImpl t).mpr htS)
    have ht2Impl : t ∈ Set.range (T.1.orderEmbOfFin T.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr htT
    obtain ⟨a, ha⟩ := ht1Impl
    obtain ⟨b, hb⟩ := ht2Impl
    rw [matrixElimEqZero h u a b (ha.trans hb.symm), mul_zero]
  · intro hS
    exact absurd (Finset.mem_univ S) hS

end MapUpdateAddMapUpdateSmulTheory

open MapUpdateAddMapUpdateSmulTheory in
theorem cardUniv : NumberFieldLinearIndependent := by
  intro K _ _ n k hk u hu
  classical
  have h : k + (n - k) = n := by omega
  obtain ⟨J₀, hJ₀⟩ : ∃ J₀ : cardInProof_27 n (n - k),
      J₀.1 = Finset.univ.filter fun i : Fin n => k ≤ i.val :=
    ⟨⟨_, univEqSub n k⟩, rfl⟩
  let P : Finset (cardInProof_27 n (n - k)) := Finset.univ.filter fun J => ∃ i ∈ J.1, i.val < k
  have hP : P = Finset.univ.erase J₀ := by
    ext J
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨i, hi, hik⟩ hJImpl
      rw [hJImpl, hJ₀, Finset.mem_filter] at hi
      omega
    · intro hNeInProof
      by_contra hcon
      push Not at hcon
      refine hNeInProof (Subtype.ext (Finset.eq_of_subset_of_card_le (fun i hi => ?_)
        (by rw [J.2, J₀.2])))
      rw [hJ₀, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hcon i hi⟩
  have hcard : P.card = n.choose (n - k) - 1 := by
    rw [hP, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_finset_len, Fintype.card_fin]
  let e : Fin (n.choose (n - k) - 1) ≃ P := (Finset.equivFinOfCardEq hcard).symm
  have rangeInProof_117 : ∀ c, ∃ i ∈ (e c).1.1, i.val < k := fun c => (Finset.mem_filter.mp (e c).2).2
  refine ⟨matrixElimSingle h (castLEInProof u k hk.le),
    fun c => dimInProof_4 fun a => u ((e c).1.1.orderEmbOfFin (e c).1.2 a), ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro h0
    have hNeInProof := matrixElimNeZero h hu (α := Fin.castLE hk.le)
      (β := J₀.1.orderEmbOfFin J₀.2) (Fin.castLE_injective _) (Finset.orderEmbOfFin _ _).injective
      fun a b hab => by
        have hmem : ∀ x ∈ J₀.1, k ≤ x.val := fun x hx => by
          rw [hJ₀, Finset.mem_filter] at hx
          exact hx.2
        have hb := hmem _ (Finset.orderEmbOfFin_mem J₀.1 J₀.2 b)
        rw [← hab] at hb
        simp only [Fin.coe_castLE] at hb
        omega
    apply hNeInProof
    have hd := dimEqMatrixElim h (castLEInProof u k hk.le)
      (fun a => u (J₀.1.orderEmbOfFin J₀.2 a))
    rw [h0, zero_dotProduct] at hd
    exact hd.symm
  ·
    choose ε hε hξ using dimIdentity_20 h (castLEInProof u k hk.le)
    rw [show matrixElimSingle h (castLEInProof u k hk.le) =
      fun J => ε J * dimInProof_4 (castLEInProof u k hk.le) (cardInProof_83 h J) from funext hξ]
    exact affineHeightIdentity_10 (cardInProof_83 h) ε hε _
  ·
    exact (linearIndependentGtDim h hu).comp (fun c => (e c).1)
      fun c c' hcc => e.injective (Subtype.ext hcc)
  ·
    intro c
    refine (dimEqMatrixElim h _ _).trans ?_
    obtain ⟨i, hIMemRange, hik⟩ := rangeInProof_117 c
    have hi : i ∈ Set.range ((e c).1.1.orderEmbOfFin (e c).1.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr hIMemRange
    obtain ⟨b, hb⟩ := hi
    exact matrixElimEqZero h u (α := Fin.castLE hk.le) ⟨i.val, hik⟩ b
      (by rw [hb]; exact Fin.ext rfl)
  · intro c
    exact ⟨(e c).1.1, (e c).1.2, rangeInProof_117 c, rfl⟩

end ExplicitBounds.SubspaceTheorem

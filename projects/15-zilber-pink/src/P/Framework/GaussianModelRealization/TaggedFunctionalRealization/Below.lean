module
public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.ShiftPreorder

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PreorderWithTopTheory
variable {T : Type} [Preorder T] (τ : PreorderMonotoneMonotoneShiftData T) {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem matrixNonpos_9 (φ : ℝ) (l : κ → T) : τ.r φ (0 : Matrix ρ κ ℤ) l ≤ 0 := by
  have h := τ.mulBoundInProof_37 φ (0 : Matrix ρ (Fin 0) ℤ) Fin.elim0 (0 : Matrix (Fin 0) κ ℤ) l fun i => i.elim0
  rwa [Matrix.zero_mul, τ.valueEqZero_86 φ (0 : Matrix ρ (Fin 0) ℤ) Fin.elim0] at h

theorem valueNonneg_86 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) : 0 ≤ τ.r φ v l := by
  have h := τ.mulBoundInProof_37 φ v l (0 : Matrix κ (Fin 0) ℤ) Fin.elim0 fun _ i => i.elim0
  rwa [τ.valueEqZero_86 φ (v * (0 : Matrix κ (Fin 0) ℤ)) Fin.elim0] at h

theorem submatrixBound_3 (φ : ℝ) (v : Matrix ρ κ ℤ) {l : κ → T} {l' : κ' → T} (f : κ' → κ)
    (h : ∀ i, l' i ≤ l (f i)) :
    τ.r φ (v.submatrix id f) l' ≤ τ.r φ v l := by
  classical
  have e : v * (1 : Matrix κ κ ℤ).submatrix id f = v.submatrix id f := by
    ext i j; simp [Matrix.mul_apply, Matrix.one_apply]
  rw [← e]
  refine τ.mulBoundInProof_37 φ v l _ l' fun k i hk => ?_
  obtain rfl : k = f i := by_contra fun hNeInProof => hk (Matrix.one_apply_ne hNeInProof)
  exact h i

theorem submatrixIdentity_31 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) {f : κ' → κ} (hf : Function.Surjective f) :
    τ.r φ (v.submatrix id f) (l ∘ f) = τ.r φ v l := by
  refine le_antisymm (submatrixBound_3 τ φ v (l := l) (l' := l ∘ f) f fun _ => le_rfl) ?_
  have key := submatrixBound_3 τ φ (v.submatrix id f) (l := l ∘ f) (l' := l) (Function.surjInv hf)
    fun k => (congrArg l (Function.surjInv_eq hf k)).ge
  have e : (v.submatrix id f).submatrix id (Function.surjInv hf) = v := by
    ext i k; simp [Function.surjInv_eq hf]
  rwa [e] at key

def BelowInProof (𝓛 : Finset T) (s : WithTop T) : Prop := ∃ m : 𝓛, s ≤ (m.1 : WithTop T)

open Classical in
def belowUntopD (𝓛 : Finset T) (s : WithTop T) (m : 𝓛) : T := if BelowInProof 𝓛 s then s.untopD m.1 else m.1

variable {𝓛 : Finset T}

theorem lIdentity_13 {l : T} (h : BelowInProof 𝓛 l) (m : 𝓛) : belowUntopD 𝓛 l m = l := by
  simp [belowUntopD, h]

theorem iteEqRightEq_2 {s : WithTop T} (h : ¬ BelowInProof 𝓛 s) (m : 𝓛) : belowUntopD 𝓛 s m = m.1 := by
  simp [belowUntopD, h]

theorem BelowInProof.sEqL {s : WithTop T} (h : BelowInProof 𝓛 s) : ∃ l : T, s = l := by
  obtain ⟨m, hm⟩ := h
  rcases s with _ | l
  · exact absurd hm (WithTop.not_top_le_coe _)
  · exact ⟨l, rfl⟩

theorem existsBelowImp {s s' : WithTop T} (h : s ≤ s') (m : 𝓛) :
    ∃ m', belowUntopD 𝓛 s m ≤ belowUntopD 𝓛 s' m' := by
  by_cases hb : BelowInProof 𝓛 s'
  ·
    have ha : BelowInProof 𝓛 s := let ⟨m₀, hm₀⟩ := hb; ⟨m₀, h.trans hm₀⟩
    obtain ⟨x, rfl⟩ := ha.sEqL
    obtain ⟨y, rfl⟩ := hb.sEqL
    exact ⟨m, by rw [lIdentity_13 ha, lIdentity_13 hb]; exact WithTop.coe_le_coe.1 h⟩
  by_cases ha : BelowInProof 𝓛 s
  ·
    obtain ⟨x, rfl⟩ := ha.sEqL
    obtain ⟨m₀, hm₀⟩ := id ha
    exact ⟨m₀, by rw [lIdentity_13 ha, iteEqRightEq_2 hb]; exact WithTop.coe_le_coe.1 hm₀⟩
  exact ⟨m, (iteEqRightEq_2 ha m).trans_le (iteEqRightEq_2 hb m).ge⟩

def uNeFinrank (𝓛 : Finset T) (φ : ℝ) (a : κ → WithTop T) (t : Matrix ρ κ ℤ) : ℝ :=
  τ.r φ (t.submatrix id (Prod.fst : κ × 𝓛 → κ)) fun p => belowUntopD 𝓛 (a p.1) p.2

variable (𝓛) (φ : ℝ)

theorem rankNonneg (a : κ → WithTop T) (t : Matrix ρ κ ℤ) : 0 ≤ uNeFinrank τ 𝓛 φ a t := valueNonneg_86 τ φ _ _

theorem matrixEqZero_70 (a : κ → WithTop T) : uNeFinrank τ 𝓛 φ a (0 : Matrix ρ κ ℤ) = 0 := by
  refine le_antisymm ?_ (rankNonneg τ 𝓛 φ a 0)
  rw [uNeFinrank, Matrix.submatrix_zero]
  exact matrixNonpos_9 τ φ _

theorem mulBoundInProof_136 {μ : Type} [Fintype μ] (a : κ → WithTop T) (s : Matrix μ ρ ℤ) (t : Matrix ρ κ ℤ) :
    uNeFinrank τ 𝓛 φ a (s * t) ≤ uNeFinrank τ 𝓛 φ a t := τ.mulBoundInProof_36 φ s (t.submatrix id Prod.fst) _

theorem mulBoundInProof_135 (b : κ → WithTop T) (a : κ' → WithTop T) (s : Matrix ρ κ ℤ) (t : Matrix κ κ' ℤ)
    (h : ∀ k i, t k i ≠ 0 → a i ≤ b k) : uNeFinrank τ 𝓛 φ a (s * t) ≤ uNeFinrank τ 𝓛 φ b s := by
  classical
  let g : κ → κ' → 𝓛 → 𝓛 := fun k i m' =>
    if hki : a i ≤ b k then (existsBelowImp hki m').choose else m'
  let q : Matrix (κ × 𝓛) (κ' × 𝓛) ℤ := Matrix.of fun p p' =>
    if p.2 = g p.1 p'.1 p'.2 then t p.1 p'.1 else 0
  unfold uNeFinrank
  refine Eq.trans_le ?_ (τ.mulBoundInProof_37 φ (s.submatrix id Prod.fst) _ q (fun p => belowUntopD 𝓛 (a p.1) p.2)
    fun ⟨k, m⟩ ⟨i, m'⟩ hq => ?_)
  · congr 1
    refine Matrix.ext fun r ⟨i, m'⟩ => ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [q, Matrix.mul_apply]
  have hki : t k i ≠ 0 := fun h0 => hq (by simp [q, h0])
  have hm : m = g k i m' := by_contra fun hm => hq (by simp [q, hm])
  rw [hm]
  simp only [g, h k i hki, ↓reduceDIte]
  exact (existsBelowImp (h k i hki) m').choose_spec

theorem submatrixGt_2 {ρ' : Type} [Fintype ρ'] (a : κ → WithTop T) (a' : κ' → WithTop T) (t : Matrix ρ κ ℤ)
    (w : Matrix ρ κ' ℤ) (t' : Matrix ρ' κ' ℤ) :
    uNeFinrank τ 𝓛 φ (Sum.elim a a') (Matrix.fromBlocks t w 0 t') =
      τ.r φ (Matrix.fromBlocks (t.submatrix id (Prod.fst : κ × 𝓛 → κ)) (w.submatrix id (Prod.fst : κ' × 𝓛 → κ')) 0
        (t'.submatrix id Prod.fst))
        (Sum.elim (fun p => belowUntopD 𝓛 (a p.1) p.2) fun p => belowUntopD 𝓛 (a' p.1) p.2) := by
  unfold uNeFinrank
  rw [← submatrixIdentity_31 τ φ _ _ (Equiv.sumProdDistrib κ κ' 𝓛).symm.surjective]
  congr 1
  · ext (r | r) (⟨k, m⟩ | ⟨k, m⟩) <;> rfl
  · funext p; rcases p with ⟨k, m⟩ | ⟨k, m⟩ <;> rfl

def withTopInProof : PreorderMatrixRankBoundElimLamData ℤ (WithTop T) where
  rk _ a t := ⟨uNeFinrank τ 𝓛 φ a t, rankNonneg τ 𝓛 φ a t⟩
  eRkIffIsAlgebraic _ a := NNReal.eq (matrixEqZero_70 τ 𝓛 φ a)
  rankBound_3 _ b a s t _ h := ⟨mulBoundInProof_135 τ 𝓛 φ b a s t h, mulBoundInProof_136 τ 𝓛 φ a s t⟩
  hMap_53 _ _ a a' t t' w _ _ _ :=
    ⟨NNReal.eq ((submatrixGt_2 τ 𝓛 φ a a' t 0 t').trans (τ.matrixEqAdd_7 φ _ _ _ _)),
      (τ.addLeMatrix_3 φ _ _ _ _ _).trans (submatrixGt_2 τ 𝓛 φ a a' t w t').ge⟩

theorem coeSortSubmatrixIdentityGt (sumAssocInProof : 𝓛.Nonempty) {l : κ → T} (hl : ∀ i, BelowInProof 𝓛 (l i)) (v : Matrix ρ κ ℤ) :
    uNeFinrank τ 𝓛 φ (fun i => l i) v = τ.r φ v l := by
  have := sumAssocInProof.to_subtype
  unfold uNeFinrank
  rw [← submatrixIdentity_31 τ φ v l (Prod.fst_surjective (β := 𝓛))]
  congr 1
  funext p
  exact lIdentity_13 (hl p.1) p.2

end ArithmeticProofFramework.PreorderWithTopTheory
